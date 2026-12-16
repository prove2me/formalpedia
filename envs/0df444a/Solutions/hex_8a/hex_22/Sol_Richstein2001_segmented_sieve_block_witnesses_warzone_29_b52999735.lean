-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999735
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:24.44915+00:00
-- url     : https://prove2.me/submissions/ef33a68c-7d8b-4275-91ab-01cc18b226e4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999735. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0xd71cb8004202bcc4000a08001b744b9e080141f0418001202513c000a080c22f00114080080804c57039710803008091bb003b5080460805c0f0074ac801a02da3000360801aad0019e4806007744c005495a45400a0082ec2d0003cc8098080f485002b34804608006d900834085d0080281f00a9e0802c08001c900c158801208021c703ab74802a42efb0003a08016e1097d4c8002091775b0000388012b308e400480803085004b34804c072774002c0cecb4007e0840d4500003880d808110e30009288060080004f0468e8803a08fae400143acccc003c08016e500290c801608223af001248804a080b867002a8c804c0801dd7006d74801206af98005a080e6b70032f480a4b047dc003a0801bbf0db3a8802663d504001e0817ffb0002c08006084ce4d00004480100802287005f64803c0800cc700378c80b608004cdd8b470802e080909b000444808c0800ce3032a5c807c08001f30bca249526,
  0x331628006c08009e302d160805213ad0c000e23afe0000a08002dd00ff54807408016af2a28248042081d7910008208016081a24500104480501d896c003a1537e00008080005303e9f080c40804e1d019f988018b0a3a80098080089b005e8882aa0800287031dac8002080064d04edf0802488e84800400800b4714efc8803216fd9c005a1974d001b4080006b148728809e08007c3001ec483340806899000b4c80e0055454000ca869a40054080a693007534800c08001f7080082700b505000a0e5f380086080084100280480102623d4003608005770bc46080060800a6f98a59480620800655002bf0800408006fb2d5ef8803c0800a7f0029108006080022308d1ec80240285fc00260800f31002fb080d208033830024dc801008001b1080025f00a14d031208155930004f8826a08157b700026480a208067bd013710802c022828001e08011f513712c8022020268005a0802cad00114c804e3956e80008,
  0x4ff6b801740800d55001a90805839ea6000aa0847d43000314807e0ad53000ae08078dd005f54801e08f3a7900006880160804b0b0004ec805006791c00a2080027700ad188042081970f0001dc802a049b10008e049e9c002413d82c00840400ec009608175850012488032080248500a4ec80663f1eb800ba023a2c00100d9e240042080008b044f708078080440b00b40080b4726ac8007808030b9000e888014189980000a93dadc0014047914009a0800ec302dab08012080010708006d900ffcd00ba08002bd08002e300a219011a08008cb0da30480900800035080085104d3f5001a0806781002ad08036045cbc000a080283d0036908032080010d0184cc80ba2d39080058077b9804820804847003d6c8070b824a400320806df700842080042b52e8003e0800a9700661c8046160350002c1398f800c4048f30026c0803925024428804008027c50006788050,
  0x80018d00ed6880040801835018cc0803c0809cbf00019880ae06222c001201a56800360a2b94018217f9f80022080606500716480300800dcd2432dc80301757dc001808001eb9ad25c802c12cbbc00a608001f307c980801e0fa41c0006083a2bb00043880080800101080014b0d3689000c080024b08006f1007f3100a0080028d06ccf0800c0801f0100d0c880020ae6740030080fc73000d4c810e08028670207f8801c0800061127500855e02064c007e0218b8005c08053ef0046d080060827fc500068c8036533998001c0800017080049d0ab7210030081b7db000d80806e080545f0115dc80dc08027b904ee4c80c008092e70042cc804e27927000360817d49000234802065dfa4003c080baa1003b3c800602eea000540800d3d00870880040dc7100074263bd80022290d0c006e4ca8b800060b42ec00120823fb1000178802e080478300d59c800e022e400150025ca000b4,
  0x8050290005988016085bf3700015c800e08010930039708006032e6c003c0435f4001c080098f003cfc807808019b1012a44801e058e7800381ec86800361060ac00b2080181300c46880080831e8b0000b8801005e9680012d7676c00b608024dd0f342881980dccb8009423bd100018c92f400012080201d0081b4801208001250d4b98806601e35400c80812e690016cc83580f6d5c003c08001c100a41c83864711e800120806d73000cf4803408000253fb7cc80081e9f34003404a7540008b67b440004080c02f0040448014083b875000124801c257d6c004a080043f14d7188028080035b12f8588006784e0c004e064b60000c03e328002c080046975fa90803a08009ad01b21c80aa6eac98008a080012506b7ec8030089549b000034807023a1a4007a025e200132080177b24d08482a0165364013e080175d0679c0827c,
  0x80214f01250c801608007c99d7dc0801408008a500f788806008001c900bd5880902e8cf8002e0801169004e548014097444005e08f6580032066c5c00161ef198000639d80c006e0807dfb018b0080221006ec0024080bd6700909c848208012d1104470844a073b1400102376b4001e080055d00cd808020080c1e7001040806439424800083d7fd800880a7298000807bd2800100800c73008358803603552c000608000e91565708024681cd800620bf676f0000048010080085d00264c800e05a4a80012080ecc90007e4800a08006cd026d90800c08aec970000188078050dd8005608443650000f4800c08033a10006f4802808002930060548002140cf0003a2045f4003c080b04700030c812e080a6030091588088080003d042528815e084644015408008bf013b84819208041f900069081082050e002ae64d264004e277e980018,
  0x1d74a40002089ee6f000028804001a598003c08046b1001ce0800e03cc040022083fb090002408006081f2d7000a5c802408001af0bc34c804a0808609000a88802407973000be08052c9003864801e08457b10000a88056080166d0028648046846660000e081110b00131c801c09ec82700000c803c080004308001d33c2d9d01920bba700038080003d0463c0807c58213801b20800067080025902c4a500c4080003b0e889c81e60808461013fb080c008081df0120908032a76aec00100d035c000201dc6800300905a80042688bdc002e080019119eb28801208000e36a620c801e080033b00f5e8805c080144d0b0b30802a1eb63c0048087899b000074804c085a5f90000b4827e151b0800b408028db003d7083f6088d1750000ec81548ae04c000c08004d50dc914801e080497301d838809e115054001c08002d70085d4802a0804627000f60801e0803af300123c803e080051b417ae8800a081bf3d0004448074,
  0x8001eb01795880444369400040100007116b240c0600800083080015103e28100e0166f40001017fe20000e084d90f0000a48052027660000ed1ecac000608013f337a188803c167bc00006a1089c00d607204800c80806b950068c88522afe5140246095783d0000288094080004f0800295103e01002a08005c9011f1c8018508f7400120812f050008888030076458002637370c00360800ec30bf14080100800c5b67f4a0802a080040f056e8c802a080028d6c9a688024439830000e0c148c002a6f2b400076093074d00000c80083e7254003445c5c4001a11ab78002408000530800251032121002e33e6f400540dc8e4013e080095f0ef160809c33985800920801a87052a8482920800a674d57a0844c0800445310ce8801e01cba4004203c6c8000602a1cc004208006bb164e7880300801b41004618803c08003c7069ce08066080019907a314801c,
  0x8006790332808004030fa80008324628000c05a3b0003c08d0a41000058806c3000002080008bccfa25401608d15c00620806c3100163080220801d8901463480688facd4007c91fd64000208065ad001a00804e08000d3018634804c03d44c01aa74aca805960860fcb00004c80360807e6b006aa080640800e6b0109f8802408083b1000390801201a73c0012080029301d53880260804135001e7c801e08045e30010008048080051b2aa5d0802a080030100ba44806c1e2864001608020c5008e9880440800f4f0032f0811aa2c044001e080ac150002e08030035fc0005a080129701cdcc807208ccc8002e1479540066080001d088800807e080005908000d306fd45001815c7bc002a124c8000503f5ce0002806c03000240801eef000d98809003e9580648149658003008000c108003550424c900143540d00030ce50700016080094d0cab0c800e081231f0024c88010,
  0x6ca69c00b80ccd140096080044330e5b080382b048000b80802903004ad08062080038f005bfc80de0b2370034e08007bb0030d4803402c46c003c08285a70001d480060d8df800540803e4102c160802a08016cf00777c80ba08075a7003e5880ae0438cc00a40844fcb00034c80900c42961000004803408013570023ac801e149df0000e04295c002844a5c400ec0804771002b6c8058257afc00d808388a500018c800e02acd0008e085ca790001748056080011b05f7f880d60978a4700000c8030031c1400200810ec1000bec8042080077937ac08801c080032b080048b00be210054080337307a3e8806c28c9e0012640800c006c0803f3d0005c4814004c9c40156026d5000ae492854017e08001331b0cd881c209cb940036080002907fb18c012080a0d9000a74803208000a7021b0081020801337009a2480760800b9b022410805603aba4005808003f101bf0c801a,
  0x8007bb005e5c80e003bdac0372c2396800220800e1d004a348018092e5c003c359a9c000c0801933068574802c23ddac0028080025902daa4802c08000ad5afa9c80462075b80054080122900a2f080780800059080026b03600100244befb8003e08001b100995c803008044d700e104802426cf9c018a08058d5001f8081a604b1540046293ad800d408026f5016a00813601e17402181ffdcc013002de7c006c7c9c140050080e9170008d4800486e8b40086051c08005e08009d9001b5480440800bcba6895c8052080072722fd108002080715f0162f48036094702900002080100800bb9001800801408023ad00b5d8809a03f95400ce0801f0f00498882220809b6f00c404804008052a500ab9c804a08050fb0121d0800a08004631ca7e480180804ed7001524805aa19fb8001255710c003008296bd000714800e08005fb0e77d8800c06fa0000940812f790003188026,
  0x80035f00a134801a48bd80003c2ff4e801a40806b2d01ebc081420806da500920480185b1b44003268ae380028080099b008448809e081a0b9001d4480701f0fbc00260a4c50002e01dd3c004208000590800151066571005608007cd0046b480180800ffd1463b480044bdb3c0006080045d02b3208018080210d004890805a080044f020e5c8032b412f8003c080e5210001a080ca08000b301476c80d46d290400e202d2a002c0355960014a08547f10000bc820e83a4b000360800dbd24d44c804e0800b2d7afaa8802c0982900024080dc49000118800a08037ab00209480260801d71001778800a0c15cc001a08003cb0327a0802ecdce5400540ab80400304cf5e400260d48f0004608002bd01f0a481220878e2f0000a082640800e3b0011c8802808051c1036168803867c2b8001008007451f68188078319578010404a0c000a608002411520348054,
  0x22e94002803a44c000c09c87e100000c8078080027700b19c804e6c0e8800380a91c9d0000088036080098f005174806a0801da7002ce8800e0831faf0006d4802408082150013b4800ca0d1c4004608001eb16a0d0804a080002508000a307453d002e23a780000217fbf40006044f500022080227500a3748096080003d0800047085e01001a080035592dd24802a081d9b30002a8805802e2a80090098542300001880200800a49001c78809c080017b080087100d1b1007c08010c915af0880620800c2f00151480e808024f701440c824c08069df005d3c8038080025936cd0c8022136608003258dd5c00245b3d140022080051103cd08806e080139d00c43c806c097d51b000014801e0d0b380030080975b000298825e0c1cfc01980802cef001d8c81000ade5c004805544c000808139d50000ec808e080010f021390803e085903900002c802437665400220802f6f0005b88024080047f8e2120800c20d528002a,
  0x80017b080064900f3490036080c8ef000264800659c130006c02338800240802b3d005fd0806808007cd002b00800a097cd2900000c8074085eca300029c83960804bb301e2c8804c0800cbb0c4440800c25a7d80026080b76d000b44802ed2288000a808007e10106b080081248a00342080e68300013c800408000ef0160d480181e708c0006080027701ad1880900800e590041b8801e027144004e0801e01009ba080442d12c8007205bd6c002e85d538003608009852c172c8048082983f00015c80080800409003c4c801c080ddfb0035ac800244dc10001c40a08800480803b390015a8807408136bd0029608016270eac003c08095810007bc80484a592c003008068ff01de5c80200800e1d17f02c803415fbc400263341f800420807bf1003a9c80160800301042108813e56a06c001a0802969055d0880a6661494045e080752500cef0807c02eed802401aef38000e,
  0x3a8050004c8e309801ac08067e5000260804259e6cc008208005ab00bd48803e080766300062c801e0802287060c20803608c9cbf00004c801008023c90a0884803c0800d69026214802a08003df1b8a48801a0802203009124801e08001cfc7848881ea0623c401820f100000460d949400c63c943800240800e756d8ea0806808011f50272508060268990002e08008331c63a480300803029007df4805a08030d70008a08062080016108001c9089ef500cc08029e300e2ac80a00801ee31729d4803c0800185080029300b0650012080127d0989288038c01fa8002e1ac96400088a9734004e080064d002350802808041bf000960804e080249b001b9c80aa10811003d8081e9df00010080d808015f70938b080165472fc00a8d7d33c0006080109105fe68808a2979cc001e0800359080037301ccf90024080266f0096308018080085300f60080260806305000f14801e082951b0002f880183f2b8801e0aca3180010,
  0xc5d0c003008005a700f8ac8002460a20000a0801a69030564807e8eb2d0000c08138110017e880540caa1000a808000f1013d40805c4ff83804e608001a31fce34807208019b1032ea88246080ad65004bac803a04da78003801bef8001004cfc8006008000df04882880080800e9b02b6e8800a065dfc002a080148d1754d0800c0833edd0001f88012086316f0000b480085fcc5c000401d52c00425899c8003c08009eb003e408132088cec003c0800c9503c9e480180bf1cc005a0800b5d7401008024080009d3a5a3880440522500006080e2bb00129480700801855000c6c802a080a6930001b08050489dd00030413110012c5b3858021608061b500716c80760805a9d000d80801a0680140010080010f00eb2c80240802e19060b1c805a0800abd004dd0801808002ab060f00808617d8cc00ac080f7cf00083481100c99b2900000482aadb8e98002c,
  0x63c93c0002824080006c275e480168155068005a9e005c015c080836f000554811249f758001e080032903e31c8024089b381000054800eb168a8000c0803f650005908028080dee300024080120809c010002f480ba0801609019f3880b608000890528dc80dc94d0f40068080058f01060c8040080786d0008dc802c09f0bc022221e4e801c8081790f000ad8801c08007ed02f610803c0800bb9012d388044080003504e070802203e1b400241f56e400780802329003534804a088074f0000408010198a20005408011a700100880540e0fd0032008001a502f3908084080006d742b888004025e0000e6080103d30478c800a0554a0004e081830b0003248008080003d0800101051965003409b7b4001e05bbf0001e08003ad01f3148012080d1410078f0802a226674004408008210045ec800a0802821008e80800e029e7c00b429c02c00040397bc0018,
  0x80004f04f4708012354b4c0060b4ea84002c177ca4000a01f0800002b7299c001c18ff6c008432247c0026985130000a08021c107a55c80140800a7500263c805208000df080017b08589101221a3524001c0803e6300204c80b419ba8c020a03d518019808023450037f8806067411801020800b6f01dd548030080008302f88c808a074af000d8080263f042600801208b994d00006c8030299ab400c6080161503e970803e084ddc50002e480361ed088004206244400664f8ab8002408000fb15ab508090080274d000b308238080051b49b7e08008080576d003d1080063082e400a00800ceb0078e4801a080017f01531080220800a6f004824802608011e701fc40818c085fb4b0000b8829e0df02c00360802a6d0153008008112e7000180801ad706934080060801675000e9c803c080207d00265c807002cebc00420820533000198800c0e7cc0001e,
  0xfe9a8005e080211300357c801202faa800020a25cc001205ee7000161e5dcc00300802a2f0a691481260808cc5000df8827e0523c4004e08006df0aea60840602ab3401160805243001318804c0801a870317d080ae085547700018c80360d288800564bf1b40024080025f96cebc80400809fdf0001bc800c08002bd08006230061bd000c080cc0d00039c801208014bd001e0080320808edb004d6c804808fbf2d00001c801008007ed217344801e6f06900056220c640018b1e594003608005e7030e788030166b380034040da0003c0802bfd06532880fc08016eb171f308032080004f02f02c809c080025701e06481bc08400070001b48460080535d00132c80380a6d740022042b88013408004e100f5c0804e08000c101776480de080060d004d98801613962c00180843c2d00005480020800a1f001d38801c01d0d0001a0802ce100659c801c0809feb00510c8074080085105bd5c8016,
  0x8153fd00010c80f4080177b00264c8212080d945007d9883f00803c53061e6880a8056f98002e0ce454001208e6971000048802a214e9c00120807b17003090809c08047fb00349880320fd904004052cc5c003e08007570035f8801c08006170f4a40803c023a48002a01c3d400e03b821400060389a8004c08000a70b04f0805c080064717bc7880fa0800761002ed480bc3c4c7c001201cb28003c17d37000ca0800989004434824208008f500749883240800455026e1080a02da1d00014084c3f7000148810c89c010000c080047f07174880420800139080035f02577d002a080001308001010d2001401e3c4d1c005008006850080fc803c02289400400a918a700000c803c080023308d8648006080003d08001190463990008080fae7000ce8801ea27094004208022a302432880120800107080078b016755003c081188d002a7c8058080025103b48480123a747800480dfdb8001e10e7440062,
  0xa0138006a08acc4500003c80361b89e800267a0644001cc0ff6c014c080035b018014803c12146c00f0173f44029a9cbb60014411f138009c4282a00034c21ca8002a080040704abd4804e0803857013308800e08001990176fc8028080023b080044f008ff500804e5104002a080007f41afe880a80962d800300b9c0800dc0801a350500a0808a04119c000605b800002c1ee618002e1173b4000e2026d0002a374e3402d4083616300054c807e29af18020c08004d50084e081cc2b9758000e08029a709adec801e102730009ccc3218007801ac1800040800ef9008a00801e92d4ec0032080098923f26080460812f970030e480600802e01001bb4819e5cabb800660fdb9c002008000ef0eb7a480ee08bdd00068080095f021b20800408005813a0b1880020807f5b00044c800408038d70393e480a4,
  0x121cbc000c089733100003c801e022740001e0803533000ce4802a1388100020080038f0210508006080292300265c805402fbdc004c080005908000e90b886d002a080092b010170801a080026b396044800a08008c300346880140800da3065b60807e4a3f7401ea11ead000065329ec001e0800683039af880a8081f65b0004c88024080035f0150f0835a03782402be081424b00018080380800df301d830803a0833ceb0000fc80021c0ef8000442e4900018080013d080015109e3a100ec087de1b0000388004032580003808028ed000bf08024042248000c3210b0000a0800de7005184805a01c4e800140802fdd019fc080c4bff808006808310130008a8803008007ebd7d5988028080009508005d5027fd9007a0211e4002e03e388008c04eb90000c0800e2100354880480bdea8002a0b8a8c00900bfbf400360800d1f00243880780a42d800420800107080031d070f4d0006,
  0x801b0500a10880c4080005905b1a080e6080035906a2c4806639c308000c15a33000600500300082080006b024a8c80560ce440004c01e7f80048c8b0c80048080074b0101e880120800377080038b01e42d000244666000120807ea70014d48010020a24000208004d501079880dc11c2e002d801e2f0040c080582b001788802c0800097031e408010843420000e0801e07026d5c8054089a0b700001c802809c92a300000c803e0803bf5031390806c0804cf1033e98804c082da0000c0334c8001e08013bb30168c805c15b26400100800a4902d354800c080421f005d84803008033c1001e9c803e82eb000004adadc8007e087042900003c8020058ccc00960808e750016f0800c0801ca30128d8809002a7e8005e08035ef0219cc802a2fa5b8028408000ad16244085160800133080018514bd9d0066080123105201880a2080144d002d5c808208007c303540080080800265039370802e,
  0x810ae9000308800cabf9a000120800b99306b74804808016253061dc800a08030c700acf88002082422d0003a4801e503e1800160803b9f00381c809608023c9001080800608026810078b480a20818c9b0021f0803c0800265007c08812c0602a002600801bbf0972208226080e431000654831e080cb05003858808c08004490e530080100802051000c60800608006a308c33480500800d21279c64800c337834000623a890001008026ad10731080680b0ba00006080d5b500010c8078069f9400186a4d7c000404470c0024080c1e1000264800208000590fcee0806402f508005c08050e3007fa0800a0800827084edc800c049fa400380801f510060f4801c08092d5003dec80d406073400041bdb6c010409eca4005a080015d08001af025d21006a082ca730007bc800e0831a0f0001108018b090c0005a080ed11001fac80880804f7503ce0483980b18e400b8080015100cfb4802c080028700f524810e,
  0x8003290221088006046b04000a08131a1001158800808008db001e9880169f63fc00020803c6b0006f880f038387800482425b800420807225007b348036080d40f0077a8802e01cf5c00501b565c0198080016f03aa9c807e175000003c081df75000f08806c080017b00fdd081e08f49b0012a0675840084045294005caacc2c00e412492401567ec32800f606e2940076080009d08001c1186211000606324c007e08002b30138a8800c0228f000300800d8d003cf080260801f99002e248022080d315004080803826e4f0002215cedc001e0806c7d000db08020080069d23be10803a063c2400420a20d8013a1928bc0364080026908ff34801808c686f000024801e08005d50116d08030a70730003051e1900026138704006408026830038c4804808069b3000294816a0801cc90018b8810608003a10eec74810e1c9a70002c,
  0x80010d080038b00f309001808004cf01be3880a27f2ee40024080425503154c80540810fd90002fc80040800ffb0017048048080031386289c803e080441700193080ca08cc4c000e08002a1015be0802e0805873001254822a08040430026f08534081509100039880281000013303b58800c0800a315e9aa0803008000973aee40802c0805f63028ef880d0080619d018c48801ab607440046080028d08002f90134b9000c08001391e11d0802a8a04d40006086b65f00003080141818580028080183b003fd8812c08001cf9444c080200800c89057d008018084055900053080460fe7e4006e041b88000a044664006c0c555c00da0800bcb046348815408006530ffd2081204240e0050a029094001a02a448001e2060540018080629b00dd3c80403bfbd4009608000590800061d91881004808000c501e150801e08008238b548c8024087239b0000b4803c08009f501ef3c800c080aaef002e448012148cc8006208001cd08003e502720d0006,
  0x1401ec0012081082f0006b8805a79d024000408ab67d00005480060801d090a7d00800e259c2400460801ddb10333880ce08349c900058c84000934d400180800c8302b20c80540801f7b001164800205996001202fd4a0003a080051111f184805c1e0b44004608022e502cf28803c08018490023108048080028708003550146a10038080289f002f308066080647500493c800a080b3e1000ed0808008006b9079450802a38977c003c0f944c0076081ec3b000708805a08238c30000b480121c5600003e22bab40036273fb8000613b9ec003c1279c40022557af001520800f0d0011d480fa08059e9001218834a080e3d1000284821a48f1b0001a0848d43000034805a0810051001d08802ad65e84002a0b9060003c041f08000c080a12f003fb08010080004908000a7031a11002c0568480004080189b0eceb0800c2e54c800a8080733d00b178801808331150000a88038,
  0x80095901afe880203f8228001c02a540006e7de7bc001008001cf39e5bc801a0e48f000be0296c40116080074b76557881a201b864013408087170123dc809c155884005e0ee038003801b0e80058080332b007248802a0802f8301932c800e1e8be8000a133c2c002a08003d11da8d08072080026b006ef4804408107f900016c81aa043cd0036c63f2f80006127d8400127885780022071c7c0078083eec006cda882400840805c4b028d1c800c0948fc00560bdd30001e1440ec00580758ac000c0800bb735721c80124670e800240800b2900ccc0805630337400120800359025bb080169867b4002a080018d01e1b0804408002390071488078090316b000028801c0240c0000c180001128b2e8803003274800180800bfb55bc78802a13893c00240814d400120d4ce80176,
  0x80006d08002e302df49000e380494004666ab60001816fbf0007a080ec210008448012080015b02ba788012080d34b00049c805e0800f47003a68808027cde8003c851d40004c08033f10004c880140800b9b08f080800a08016af0023c48042080019105cce8805a2d44dc008c2e60cc002e080486b0003c080c2080024b0090ac81fe103cc0057c0802ec30369088034080002506306080140801bf7002be8800a01e99c00020800623044da0804c0803f8b0119588038080c9170009c8801c0638a0000c080013d023e9880360bd14400c8081649b00101c8034080102504d79c80200800ffd0159048016080047f003d0880060804109000564803608003ad027000802c02f9c8005e0587f4001a186e48019c1e9d8000300257a0003c5422380060080036d10c3388054080425b0024c0801453c588007c08006df5633a082060800f4f01304c8102080122309f25080a2d28aac00ca,
  0x8018b9005e18800c23daa0001c080074f034a28802008013eb0200188012080582b0004fc80480207d4006a08045a30041a08090081a1070000c0802602cb6c000a08002770377a081920803623002fdc810a0800cfb2df75880520c3e04009806509c0166080038f011b3880745c0e6002bc0800c6d135ca880b6080052700b1bc802208000c108001d31d9059003c0c9c00000808231d30011508030080006b0fb45080be03960c00089a6e4400781ba57c000a081cc79000900805008008837ea5a0807009df80002a080004f08001990a6d3500800800dd5078c1c802808023830022ec803e080e07b000da08034080570b027e88801808003c763244880500800c952192a880c00802ce100570882aa08e1c25000024804eb0c778003c494940004808000b303ff9082f6080008b01eba480540801051013294826a08000a3080016104e659009408002bda190a0803008733f90000c080360b487c000208000ef01be50803c7d3ba80028,
  0x3800002080004fa7d6e1404806c8b0001c08004b1010ab8801e080013708001fd01854d000e0e6060004c954048000e08053ff00040480b8a38bac000c0800b650740f4828aa65590027a0800b2300aaac815e4faa2000180800e59004db080520801fff11385c802a080004f407418800208db8c900003480360809cfd000ff88096080486d00091c818c080013301460c8028080011908003d10185050062092cc4700001080ac08001af00c6a880080800e9b001b68801c4caa900048080004308000951676410030080105101cf208036041b140018080b377000e048002c8ce4000121df6e4000a08007d3008a78803c08001cd06a050805c0802beb001658802a08002ab00757c80280800fd1090e4c800803f05c003a01c050001808108950003008012087795f00003c80de081675d000ae080b0084a65300004084b4344da801c808002570283088006080017f06836480140850b9d000224800a1fb48000060cd9ec0032261a10000c,
  0x1e13c00040a1481d00000c8014350b0c00640808ec7000ccc8048080008309b2bc802a0801ea100b7d8804408000ad8669608018094ee23000010801c080f58d000af880061979640002080741500048880c60807beb0010b4807c080017b01adb481e6080110b0656e881e2080010f080013d05f3d500402611a40036082f5010006d880060802f7501686c80602416d40002080022d080023301a0a90028036c48002a0617f400500827b590000d480240800ffb0012ac804e0800097080074b018f71004808616af0000a0803408008f500d30881827e694c00060a29879000008801c10d3100062044cb40064080950900675c80200e6554002ab2771000ea39bbf4001812b3fc00d8090f2c014a6388b8015a093edc021208001d30bbcd0801c0805efd001f388182039cd400224021500024080020900b4a88066080017b0fb7fc801e01d6a0000e088aa49000044804008001eb6225e48002,
  0x802773001ba880de22224c003e021290017808001df43d28080260b57cc00700808baf000834806eb1ec480022080012519662c805a080006707458080ba0801e3d15aaf48020bb1e9c0028080032914a24c80080825bcd000064801e08029e901ecd0804e0805e57000484805a280a2000480bf45000b8080019118372080f0c0960000b06e14a001266a109c0012352510000a08001f7abc7bc803008c33fb00003c80022cd118004208012c10484248070080279d005f6482005b639c046628c39800600695e8001223333400060f50e8005602eef40006080002f080026b3ef6210016080bcd50002c4805c0507c400ea08004fd0a7948804202d48400600d14340004080892d00621c8006083ffa10002d080de2775240038192d4c006a37017000622b6f94004c1362cc00320816f9d0002f0812408004e101dcb88482,
  0x58204c003408046a900489c8072027210004a6ac78400700804f87000fcc802c081fea9000dc48082080112d255180805603892c003008004a900616480100223ec001401f9fc002e082dd91000090801e08022a3001d04801a08084f1000e608012238454003c01de04011e03c2880012b188a4004e08000650599e8803c080003b12bb508002080da1d000854818c6473bc002e08035bf00088880060800f6b30d91480360800eef022aa0803603e64c002c08018a7001b4c807e0803c43004b2080842681a8004e08002a59eb67c834008006df3e7f2480120255d800720816b49000504807e0803a790004f8802408bc50003008040eb00d4708026023c44001e086dab900011880a808001cf08f28880f411a69000080cfd0000180805b25002b308054425468000608003970129c4805e084ba8b000120801e08007511cdc6480020804d4100c62080b8080184d011af08204,
  0x801b83009c48800808090af007f18802a0802195008be48012081f47100016080060801d35003ea480101b5064003c2bc4f400360802ba30230708066284664008a040a70011c3521d8008a088edc0028323dcc0012c9b7f000b608083210084bc8040049314035608020690052e881bc08000ad03596080dc08533801107613780004081354d000240806657509400260800463065db88052080016104464c802a0686d0000608323f900060c80140855a830000f4810e0813d510014e08034068268000c94b5a000081ccaf0002a080161300c5ec8076080163d0467d080203113b0010c060018008602dd54011e08003a1bb97708048176d6005f6084f4c0006082c1800e4027520005208001a504b9b480aa62f84800288f81b8000808001d302d41880280781f80024082c9210007b080328728540018,
  0x7783b4030406e8740006163e78002c080085d303500802805b7d000e4044c2800620802e01000aac8082d79760007a09f32e900001481ba0801f75002b688056c950d40162080132d04e0b8800a93ae6c001a08024d9096d00800a081984100144c8014070414002a080061f013f1080824fc9140086940d60003008000ef080029504580100700ab4e0002408253630008e8801e08012cd441f9c803c084498700003c802a080003b0800125132331007a02a89c01020235b803907fd6980360080cd670006288028c456d800060800bf50031a48006a62cf0000c08002c501a7d8800609cabc001e20e0b0002c08742ff000098802e56a69c001e4485c001580801e710d717080767a6a0c006607d598001e080a9d90031bc800807ed4c004e08007c9005f90802a29f66c0054080630d003874801c0e8e6c0012080035bd6eb888018,
  0x4a5ab400883eb23c02ba0802a9d028f48801008009fd1c0d58800608021fb0ce25c800808040db008554804808000a30f3b74801e0fe65000ca081962d0013a4800213ce98003aad9a3c010a1479b000ac080006704a448823c081afc500068081ce080e42b001754803c4f8af4000a0800f590096a880243752d0002608010a53274fc8034081d773000744809ed214600028080300d058530803608008e91577f48080080136d005c448052081397b0002408060028b0000840800a6101e43881e20808641002924801608139690001c8800e08004d500eb9c80666cc820003c47ed48002a02512400ac08064db007cd4802c080763f0062e4807008000e589e734812008000ad06a404801e01f2d8011c0802f4b0009d0804e1735cc005a01f04000540ff0f8001c0655200030205f80003208005fb004394801c080153d00e0dc803615f94800d80800dbd16bb58812e,
  0x896a750000f480160c9ae00062022ae400a097a6dc015e0802e37017c6080180800b47006c10800ca1945800780800a9f03a32881aa08fe7530000148274080032b1bd5fc80b00844b0d0001b480763a66e000060801b470a667480180531cc000208003c71833e0801202bec4001e08483c1000340800a0c477c001a029d28001008003050095e8807e081548d0000b48062080016fb15f1880880802b69000948800604ddb4007a44274800580803eb9000438816a08155e3000694807808331750001b482e208027d105933080180811bf1002f208010080a0790016808156293c4c01880803571002a2c81c8080275f02989c809427eed4000608003f50624008050080072708a860800a01a97c0012087914b0000a8801262d7d4005c81ca84001e066d700034080093505ebd88078db9528006eac8ebc00540e39bc000408020c30037d4804e0eca90004a,
  0x8054910136f0801c0899e2f00001880860801b3716f5ec808e088650002c080009724b6d880060b8b44000a1f0a2800180748c8001808d04800b60651d400a8080fc59002294810202ab480016059f64003201ce2800580801d3f000e88806806f6c800e208474b500003c804e08000d3126fa88090080008b0a95488020249b9801d20801777193df4809e08000c7328fa880ba0800cbb00209c822008003ad05ec5c8018150bf4004437a26c00cc08003d701db248010080033b00acbc82600ee4a40028080115f0011f480140801421002ce480b819c2b4002a080303701267880500a5b78000a080170f018a2c80780802b33023b74802612d49800ca080c4610017c480cc0800b8d9dc494800e07b05000340801b7f01495880080a63089000008801c080006157bca080980cdd50006008002952bcbd080dc080015103361881aa0996fc001e0887187000108800e,
  0x8013d500a438800a080258100675c8072348ed001440805dc100d488821e160e7c023e01eed000440538d8001c057f30002c0808ac70008f8803c122ba002d60800577006b6c8016065e680006083c4df0004d4800e62d320008e08b9755000024801e0803f5f0011e88006080007f0215ac801e02904000264c65ec0054069734009608032d103e9208058022bf00032335d4c002a086836f00008880d008010f10c56e88078080063d0a2af8800208003d10ebcfc8012108100008a0819211000134804808011fb0045c480522f2cf8022808002ef45c3a881020800293008d3c8120080e1ad00074483240652bc00bc08001af05c3e4806c080011b012d54802a3c42e8002808223150000d8801219eb64007a0800223010cd0801e0800a7500289480106d6ac4000208029f3001270801808225490001c0803c085b0b5000058808a06e5f40010440a540002,
  0x2121d400c408049e1003a44802a080a48002c0801633209330802e080dc3100029481024320f000240800a99003d98801e080271700186c8042b37888001808012bf001968802c0aaae000060800ae50b7c04800408036d1021aa480141821740046031548002492a7b00012083d4990000548014080220f00626c8084080c0f100155c807c069eac02a8080795d00040481cc0428dc007e3b65e000080800f5300e11081c20806f790004e4808ab98d18003008002d7010c18802aa256fc00128ab020006a080118d03801c8056080560f034760803603d09c000409a6b5d00000c80540879ad7000024806c0808563003624803608089b3001200811c09c2517000008806a1d537400d208004bd19887080b0041a5000180800bf5005cc080040b6778003e0804223027754804608001751b30f080200bb0f0001c0a6518005a080076d00765c80121aa7e0005c,
  0x80580d001b50807ea39cac00ba0befa00076081da7d000a74803e0877a8004e521cd400160800185866cd080ae5f5aac0008bfca7c0042080118d000d408016080586f00c0e4802a15b4c0003806d3f0019008365f300009082e85050e0002008005db013d20813008029d70018c081460813c75003964803002b1bc001e0801297009908806c08017cb002bc0807c0800a8106994880380499a800289d1e080084080015b75000080080b7bb0005e02c6f4003801dd94000a08420d30000f080de080002f080004305ae95006c080035f00dfd48002341be80016080026909f6cc801a01f4c800845009f0008e0891b4004445b1440048080af9f00023c80ba08001d3080020b0156f902640d6640018c1c5b7800fc1969f0005808003b93eb0808200080023b00c080801cda6d18006e089f0df00003480160b07c0002a08000c5ae9f9c8014,
  0x7667c0028080110500162c82f615f5e0008a080022300e3cc808e08004b13fce10809ec4464400a20803209002710800c0801565005f488030080c41f0002f880040801ba71418d080241e0e8800360800265030abc806008016d925d58c807a0802077040e5881fc0202b000080df64000ae020164002e08004bd003fa880180969780024080303b0925b080d28242bc00d4082b2710000dc80460302280090292b1800bc0633e0003c4d4e08004c842cd0000c0800f5b000f78805008070ff0106a88034080027711f970805c0800883058a18801c080071333930080380800fa7001970817219515c00d40f71d400640815bb10007bc8020084f2c001e0802a970005c0806008000fb01a6008046ddea7c002408008210b0604810408fccc0004080118301c95c81ce08000490800071c2538100ea080b9ad0002ac806e091da5700001080f6080078b02c95c8064067d040026,
  0x8007450077b480160775b000500801505061df08016032f9400060800a57005ad8800e08058c1005e34804604215000f2080b713000284808824cb4c00260800257080057700637100160966cc000e080095f007f88800408002ef005220801a0807f3100bca4805807c0bc000608204290012f080921db9840022896bc800960802eeb000e7c801a0803a87001ee8800a0814e670012b48012080aeb9005f10802608097930002bc802a0800b2d845db083ca080051576e36c857808001c1080037700d40d004204577800220280ec00200cc514004c080299b0a8a5c8002088042f000058803408000b52f0b80801e04d61c00240800e352dc1d480020810c03003dd880060803929004f3480160800ed1288fc0808c08002d702519880940862800032080004908000e3c20c0d002e0800a3d219fc080380802d4900d5708018b290a000540982e80022080121f37b90c827e464fd8016c08009070046e080062dda34005c,
  0x804adb01bd98802a81191401dc133db403ac08110d70010a48090080353b00e19c804ea7242800020800355423a3c80b24b441000060800c115908a4800e0801a11007618803008022750012e880402fe1b80030082e25b0002b880d214e11c0074080023b2ff7a48072084ef0500009880a2019ef4000408010b122edbc8002231bf800780803d1f000758804e0803109000c74809c08035810589fc82e202db20013c54250802c6080d2a70004fc802e080018d00c5408026081d071000184802e09e2ccf000018806808199070002488046679974009c276c9c00b60801dc5175868801673793400440ac454000a081929b0000f0800e1b0e8c003c0801ab11e16b480c699b3f0001008006c5003090800c080005908001d304c339003c080001d08c280802a03bb74001a4b4f18008e56ca0c0050080d6d900024480526ca7e801ac503d40033615f19c027c,
  0x3c06b8005e0804337014994805408466f300018c8056085c27f000068800a0816727000d74800e29a148005208003ad01656c800e3b7a48001008006490499f8802a08059bd00039c806e08000e9016ec88024080725500556080540800e4b004228800a080fa51000f9c8056029f7800720800d3f1efd94807e748d780342080215f00576482e20801e3d0a2e908004080163d03a9c88092080008b080019101f505002a3f1bb0002e08007cf080094802c0802fcf00d54c80a8080108709572c801202ddb8000a08008e994404c80780801e4900762c800e0802c59001868808408150df000b00803a080ecc9004fbc805a026328000608017e106dcbc805a080c3c70041e8802a08001c1054eac800808006492520048036084c8df0000f88046080cf5f00018c803c080b1b30023c4804227a140000608030cb00de3c801e27d5480054080056508007730035110024052b78003657807c001e300ea00066034404003c3a8fcc00a2,
  0x2b22b401ec08023f9014b9c81264260a00040080004f04e4208012517d0400260806187000770805275858c0002118f1800060d0d44003c0803899003f648010080028d033aec8024076fd400a20803dcf04045880500a227030000088246080422900241c824a08002f90507a8800c080003d1f26c080141d3408002e0fbbec007e0806e9f00024080187548f0002a0804a23017cdc804e0800cb30932a08204022098018c0806f9b016080803c0839ceb000708803279b0bc000c089cddf00009480164c632000080875dd500007080d806b0e00018416c300016083626f0006b48018cc087c001a0801a3f0b9ea0801808017232b99f080520803b7b00a17c8014080011902be1c80de081590100083881d201c17c007a6ff310004e5b48c400700801a7b06291c81440800923013e3c827c080d3970017ac8098080f5d100023c81186ea504002a08009890038a08074,
  0x8010c12659f8801204746c000c16173c003e20c000002a0bd1cc006c0f01dc002a080155f01cd80805e0801b051e3504801e0800683029b6880360854b3500014480800cfb5c00de080022d00ad6080de0456c4033c22a1c400a217f5b8000404c260002408022bd01c758804208000471913c481100800c89007ba4808a24b26002ee100003517e6ac807c08f27f50000248008080095907eee48042074b7800343480f000120a9ddc001a2657080054bc71300016080030501b3b48008cacf54005e0213480006080f03500054c8126080009d08c0408060080000746e000825208001910101c481ac6d3d8c003033eb64002e080035f022788803816a468000408000590e08508026074e2400be0837fdf0000d88008100002544f138802808053f5008c28804a08171950016dc80421fd6500076040ecc01041c133c00cc,
  0x3a89c004e08000e573002080b00800907003440805a053dac006005aa24001c0266dc00020800ae700329080a0a577d00080091812f00001080e8080387d04488082d60800d690b2d04803e0b38f63000008840e0845f1d000334800c080028700598c80160400080006080040f00387c80080800ab501728480a00eeddc0078080f93b0001ec800e08f21000520806df7001134802c0801acf03f49c801007d2ec00a4029a14004208036af00128880d6080045d014124808624f91000100819517000090803211af2c000408018df019d9480022f03600006091113f000014805aa5dca000340800d8b00d2488038cd5f580018480a1800280800e5d0b67a88080080158f2e9d4880b208009c700350480324e3280007008018d101086083000803d9d001da0801e0804b7700066c801408346870002d4800c039ae400be080894d003228805c2ebf5000121d932c000a,
  0x8006412a723080180aa580002609cacc0004035844009e0800fbb005390805212cabc0014a3b734000614f39800640800b5d033f9080124fd39400fe0571f0014a02d58400a623913002400801ad517b710813208108af00021c8062040208003408002ef1bf6c082b4080015108001df01a879002a0800a7501720c8030074254001002873400140a17640046080262701cbf0802a080026b248f4c80c2468a58004c080018502b3e0800c08002a1a5b5f8807a221f540004062a9c003e08008e128a4108070047610003803830001ea3c294c0302c2eee800224650cc00060ff4c8002a0816ba10000b480180802a6d002eec803c0d49c400380800a3d13ae0c8070389e140008080710500cb5c80228a8778000e18fee4008e5a2d00003602e7c400141260dc00c6d67d200052,
  0xcf61000240255580096080109300ce2c8136079590033e2cf8e400780cb444002202ece0004a08089fb0003ec816e0807fed0047b081780801f0102940080540800ed10ee158800e0bf884001e2ed30000b408002f900ecd8800a08002570194ac80502d5bc4001605c058003c080033bb91540801e08006df047f0480120800409006f60807e080357d00138c8014080005902ba44803a03f0a8002a15675c00260800949093638811a0804625007dcc80460842a850001c88030116c58001e0dfd1c006e08026290011b0803a4ee6ac013408049970174ec85280c400c002a08026f5079630803a053f1c000c1b02c40012550bc0009601ca040024083260500096c803804013c0016080160900e0d08014469138006a08000830392ac8006057b8800b0774fe800040800af10c9e4080440e4b78007608003f554a9d4804e,
  0x81b8330018a8806e32791400244fae8400160800dc900904880628cbe14006c69f7f40070080007f08001a501d6dd0012085637b00013880ea08029d700510c81d408000e501278c803e08009e301d93083900800c9102b2d0822659585400bc08021f100460480420820e610001a8804c080079f009390801e080004703315c8056085e58001e0801a690836e48018ccbf74007203d028001604ba8c00300816c670013a48024170484000840b704003a0800eed1766a08030081c0d50000c080ae0941cd300000c8128080063d00380c8042094790006a0802351001a7c80a808002a102138480843eebe404620800d130d266080440803bd7003bd880d208009ef18914c80465c53c800260800e6b006bb480460802be70206d080540809c5f000228800c0804739001170807808002f9469aa08042080002508002c506f41500680f010c000605f000007c0811cc5000978802cc2e030001e080137b08a8448042,
  0x8044590144848020080f4a900626c809c080374f02380c829e27d008003e01dabc00840802a9701a884807e0ca7d800340802773000750800216b64400280800c77018d2c803c4d1dbc000e34cb68003c020390002808401f3000240808401ee8800120805f3b00039c80020800a670180b080160800029107e5c80800d663c00ee08837b9000048802caa3230007e08ed5bd00001c800a182a60005a080a837002ff4803c9c9abc00a201aa9000bc080417701697880de198bec017a080013308001c1112e0905640358c00010080064701bba0806008007bb01c7a0800c0800d0f3cd9c880a80802c930017e880680e4d280004080078d5fc5208084c3fca8000c13fc80000208021af0075ec803a5b06c8000205e784003a08004b11c9e30803e15f1cc002e1115e800360855ccd00027c801208000976dd928801e0803b59000e04801e01c170000c,
  0x1674d4009027e0a40040080f7910001bc80f00802011116b5c821811311c00240933a510000148022c71f58001802bc9802fc0800bdd0016c0802a082655500013480040800a3133dd64802c38acbc006c34d83400961c923801cc08008f903633080020800f2900452c8064100007f11a54c8012108600005a06264c000e0572f000ba02cac400340800925012384802008018eb000914802808022b7047f9481260ac30801880845b2100020880ca10169400ec0800b8900c91c82d40810b2500375c800807808c00168a4d5800380800a211eea28802e080009508000fb038665004464862c00c60840049000208802a08017ff001724803a14c490002a807dec002008017e11410748082080010d02827880180802285001f38802c0801c55006c50800c96a0a800b80c08580444080042db13b4080840c4bd80038083e987000088800a0801bd101635c8054,
  0x7b3b280006080618701d1e48036092e20000c16c038009e665c5400102c2ddc0018309bf400360802897005010801e0c0a74000c080069d03e91c80302aae0c0078080058f00e01c801202a8280014080017f0530208136da712c0020050324006408019810244ec802a7df8080044080067908f0f080e80802d1f08748080b0080273501e6e0805208012af00152480320a0ac23000008801e0800eef0110cc81fe3e65a001921b0d4c00d60d14f0001e7d892c002a080025f054d80801808028750046b080240800c6d1611d881e0080009d133d28806808080230002c88076080dcd5000c54800608001370b0580801e3f17ac008c0766fc008219e1980032088b4a100007c81ce080011b19e038808eccc654000c112f5c005a159fc0000e0800a3d00916c8010231f3c004e02ca78000c1502d0000608001510430bc8050,
  0x800b9b0738f080080810c810001408054da1f08004e113c5c00780fcbec004608002c52f2080807e1471ec0060957384003608005299f9258802c0c3700004e0800905c8323c80820800b230180608476080097705f66c801c0800ad916a904801802133c000e50f770001e080018500a45c80282156dc002c085eeb900019c80120806ebf001658800408009c7044fa0803c08064f70076c880300800b5d0149e8814c08064f100cf5081ae08005b300c21c8132348a5000120ab4d4003e08294590007d0801210affc000608000c1012e608028230850003c08001fd01c608803007c84800da0801a2f00709480a208044bd0004408150088c2f90000208354082187d00156880841058f0006c06ebb8002208000ef2e7bbc8006080cf6d0055c880260815d6300059c802e05922000060802a6b013074801208006f1040950805a0e77140066080010f028d70804e1802dc001e,
  0x1e6b7400120801d350c8138807846a4b8002e22c0bc01100800bb90163dc801e080010f02dfa0801c02a228004a08029e3000cd4801008001b70469a480020800e2100721080460801525008d548078adcc1c00a86a3d4c002a080121f25cfb0804a08aa1d900002c80060804ed7001bd080040800b2d001998801a2bf82c0048080351d0724dc802a0877003000070807239328c0016080141b1be040803e080033d049574806c0727f400160800b65001d40804e08000e3016a9480e60815b410004d88036087b22700012480a8d10734013e3a5ca005ee5f87a400220825f81000180801a0b0134002e04fa700018080021d080067f007ec1000629667c001a080029549e58080640285780048080024110a9b880060811a23003f3c805609e6f49000010802e080b0cf000c6c802a100003d1c77c0803c080364d03544880240800095080017527b40100685e463000b406756800dc2a6a5001e0,
  0x80595d00818480722c8728003059aa38004e01f41c0192689a4803745ea050028e0801ab1004a1480160802b7b000528805a0952a4000c08018851ae0a4804e032640007a03901400c608034e105ec4080d004ba200002080c9530057bc807208051a30032388054097700d000010804c23dcd8001e04fa94001e1e1b00001a05503c0022037308000e0825bc000637c42000540800577004ce8802e08000ef02eb24808c0800bcf40885480d03a3e6c000c0800b890144b48006443b800096080153d0b769c802a08029ed000900803c09f37800a8080050b119bf8828204112401020801afb00ba90842608016a9211a1c800808000e93630bc804e08aebb3000098805e2eccec001208002511ec37880080805c6f0058288084080009508000c103124100300804847039f20802408722e90000e88012080169f02a8448006c49dc8005208025cd00189c802c,
  0xb6a07c02ec113ea400303311ac0014182414000415ce6400420801b73008ac0800803d4b0005214fd840002080028100b4588042080f3c1003bd4806003094c001202c8a0001e04828c006408008e900543c80ce023b0000480802ea300113081028683c4018c18442c00d00801d710011ac817408067cd0024fc8012272d18003084c2b8001808002f9006cd880440845f9500025080460800d2b48e85c81c4080a39700254c82340ac784005208002e72baf7080d44a52e8000a08008410112a48026080387d007af88058080102b01cab88066165fe4002c080746b01369c8040083d1c300063c805618ede800240802b8d052b20821c08de91100002880a2031874007e0800bf503d7d880160b31b400200806713006fd4808427b85400540800e3b0e6eac80180812d510002d48016083e49d000090803008011c30d335080b6080092b0770a48004,
  0x8016b5001ee080100dcf800006a31b1400200e231c0508067df4004a0802209001010804c2ffc8800a4080db1d0016f080060972d8100001480220bbf20002640237c002e1dfa18009608003474823dc800e3a0c90000a4c59fc000808b27c0040080004f049d4c803c0805d0b004adc8032b256d000300800ed510cc90806a07986c001e08022a3004f808296862784000a5c2740002c084813300003880b80801e4d098e38802008a95800366e290c01980804bbb0007ac8318080040f14761480ba08a0c370000288030080bdef008558800a052e24004208056710045008012d3a67c002035e9dc0046091dd000240802e3f0739388002080230b0062248052080050300e3a080060b92440012080043f0042f08048853860015e1602ec0058079134006030732c029460911401a408006ad098fc4808c,
  0x8056d50029d8800aa64b44000c080809500360c806208a068020a080247d005954818402483401e237b148001010cbd80032c256dc00461bb958000e08000890271f48030080153d0142ac805808001fd03fbc4806225ef9800180818ca10000b880301a8768003a08000974635b4800c0803a13000c6c8020516b6c006a6f685800320d12b40024080106901edcc80b80393cc002c0354a4023a0a0ab001ba08001df117bac848218f4a80022584acc000c0813f49001e248072080091d07984880180c74b800420800287010524803208010af14be20800c732d28000a0816d350000b4808002db9c0060080040900383c800408005bf0038dc801a0644f8000408006cd524f10800c08008530115088050080441702d6b8803611d1fc003013402c002a080020902c408802808009ef4659788030080224f03aab882727d796400d2,
  0x80038f00d90c804608002f502710880d20802be700302481041035a400040801a17003c0c8018094e84d00000c8006081cab7000b58800e080055718431c801e080017b08002cf02a7410048bcdaf0010208012fd02698c80ba104eb801241a1210004821e2e0001e08003a95bd51480060800199096738802408016150038d080c2b447440016c40fe001b2080059f002df482ec15afd4000c31c22400540805bf30278f4807a080549d001f908076080129735c034801e084fe0b000048800c08003c735601080266ca9fc0036081a785001598806c080169700352080300802a7301e800802403875800549f06d0019c080049d2deda881520a55e4000a080042d14b560802cc58658003a080821f0004ec8018080008b03755480060800c830191b88026080413b01e6ec8036080079d095c20800a0803d370013a4830c296e4401c40b3104001808004cf0035cc8010047064002c087419d00014c8036,
  0x2e910c000c74c7dc005402d37c001203956000a20800d792240b480040d6a9400143dfeec0004089dd7b000054808c0b52c4006c0800d8b00c274808e08011694105f8801202cfc4001e0ca0f80018080a15300049880063aa4e4002a08000df0c8568819a0808b0700eb34806408005097f4604801a0803ae50164d88066100b94037808018d1057554814a170558004817cd98006c080041b02b780800408016c300d9988048083bb1b000198804207a1fc0026080090531da68800aa33e24005c0800e5701723c8090080181d09abf48010080673f005e748032080026b00d318804608040a3038b4480a8080065500a9a4804226dc78005a0804393009324803c08072170068f4812003be74007a319c180042080642100797c80be080137b002aa8808c1c6510002808012c100d98083d454ddc8008402cff000a00313b0003c0801d210122b88002,
  0x3ba8d8012608909ef00004c8076475a400026098829300001c8066085fba5000028803601b7fc00120830b1d00008880b208000d30400748036080059957571880120810a0f00014480c0156b4c03f627ce8800540809133000ed0801a3ee95400700c20c4005a080831b0007f8801e08020b1000d5c80081c87940022052818009808008cb0033f8811808029110c9b88826a7a4f9c001418448400240809c35000a7c806608010e707adc88036080013908003ad012c75001202b5b8004808394a3000388809602adf400d60c6030002a81f72c01580801ef7002bdc800a0ece9800320234f400b40804ea1003454800a9e7f1800740f217000640800053325848803e0879e950001648100283ecc004a064748004c08af0000200800241090ec0800c01c108003c16d9300064ac4778006e0801c450015d4803a81a3f803aa,
  0x621b4004e080009d0f9c908054080bc03006d98800e4617f4017e0815cf10004b0803618c684007e0804c57005a7880180807d090003a8803c082c3a500006080360800a8129ae4c8074080568d0030948022c3a12800385dfb68004c08ca0000fc3a1b08041c6951500006080022d027434806c48aff4002a1ece18001872473800cc082bcf10006b08004b1f2e80026039ecc001c08904c00660800047080057706e8990018046f98011486d8a0005c08004bd54c3588034080c803002400803808151ed000410808e08000610800455058ac500780802ba50733a480440800509005ce48052080002b270d98811410c410041a2cc574004a08023950098d8801e06c37400160c1500000e0801af30009dc8082337320000208003d100adfc801802e5ac002e08002ef3c9ab080020801ad703ddb4804e7c105000540801d690136d8804c0800281011c1080bc,
  0x3e4b28008031a0f800d8069f38018c0800a572538508348082d3ef0000e0803a084dd4004808033a106d41c8044080b65900409480462b97e8002accddf40008080a5c5000274804c9442140090080314300284480060801a7b00252080660b0e8c001e0800c413e37a8806e0800a931b68cc80583d60a40176080071312d8e0806008000f1044860c0482ccdb0004ed214a4005408b471f00002c8070080078b014cac809c080824f00ad34802a080040f003ae080300800083035e80801e087414d0000b4810804d84400380803d9703532c817208168df0014a080cc0f01f8017a0381fc00140805e45002d448058083ba170001a480262cafd000460800cb53d7b8c8086219808000c58e9800042255b8400a008077350052bc813a08066b5000c8880060840d8d00017c819808bf53d000074813c5538e4008c0fb8cc016e346a2000960800955001f048034,
  0x87813d000078800803501800060809ac30006c4805e0802acd006990807a08243e900006480520801b9d006bb88020981718003c0802e9d0107e080300802e5b000d00802403c36800240353b000ee08001f734cfd480ec530734001e0800ec3039680806008005276793c0804c0827580050080535d0016a8802a0212e4002a080ffd9000da0802e1cfaac00200804eb500093480420800f950028c080de509c54020a082214d0009d08034100011b13efa8834e08003f1003f0c810208053830007988006080963b001cbc801a085db09000028800a15219c009008016090077948008c5468c003008000f100f2bc800c0312bc001002d60c001e464fd0002a0802821043b848086a8a0f0004e28480c027402aa44001e07a490000e0803e0900205c802e03b9e800541eeeb000140803215003dd880040800359006de08020082715d00082080d20800a99003a348022,
  0x80035b02732c8072d7b778001008018eb1232b8803e08007737d1d4c82020365b8004e0803a15028b0c80060803f59004da0803c0804e530005888020080118d0f101880640806a75013ce080b408011ab0045d880480801d3f002da881405683880396080585b00be6481c62a987000c808049730035608006c5f56c003608079b7009d78806a08002330816b480480801979002a54806e754598001628a25c00680817fa50005d4805a08022db091fb8801e0803161000acc80ca08086a7000438800e2409a4004e0800061993850803c06a2f80030080025913ad58801201c57c002208009f500c9f0803008f7f00048086234d0000c080da0804679007364805289f1d800244021e0003606060c00d20216f0049e12b94c002c0a1ce40072080370701748880060806dc100c86c8004bba7540012886da000021264e4008e0817c75001440801a4b9e840082,
  0x1a6320004c0802d07004608806e08004cd09a6e4801c0db00c000603a84800320802a6b00307480420807603007dc08054080fd31000248813c14aba000ec0805ddd01745880fa01ea8c00620801fa5003950804c08004c70044b88194080279d001d9081440e26780084051c400082080065500903c808609b16ff000010801808320b700008080283df89000067f49040048051a2c001408009a3117844802894cd3400120485e80014083a8a3000110807e08013df05942c805808018771de2fc80660800a3d4a329880920a713401120800d790214b0827e126f3401b66f4bb8012c0800e1700875080760744e4003608003290bb278806c08035710010e0802a097e0c005c1f2c7c00ea08005090186408028028950001a0803e81016edc806a08031f7029ec88048099798005008533ad00014880464b0054006008000a3080014b028375001808002ab09b07c8038,
  0x800665002a68801c080f35b0000f0803e080394d0041d48006096d28002408052730031a0802837539000b0080dc7b000410801e14a3d4008208a93000620807a1500041c838e6e01f0015602178c00509d06fc00f0080101f03767c803c08006231afcd480b40800bcb00139c80a2b452c0000604501400100af38c00420800d2d0096f0800c059478002008001af025d18801c0800a7b05a30080c608010b1002d3c808cba11d4000a0800dcd008d1880180800989006b2880180c40980078080059f15d548803850fdc8009a0811cf9001d3480c2091bd001fe08561250000348106d19118009c6dad3000321ba9f40004087c8400060800d1f02b9f880f2080050b206ca480be414648009c080026bd8dc8080ae217c74021208007b5007400801cb4868800a8080012533eb988024080001f19adf080080809a0f00242080480c2b700018,
  0x3c668002a0805921003e5c803008f3bd10000148022080b74700648080185d6e10003c0800a39016548807208015f7003324801e0848be100022881f2080058114ab0480eab9a90004820800dd5155e0c802e2f1120004a0800833061e1c809c088a93100005c801208004931bb63080243dd7c80070d5aea800722b63d400720806217005940800e08001512155c48052080206303d80080380805ba30156d080300807af5010d90807e08040bd000a0c804c080ba61003c3c803203f368007008003fb1698488008080037132b108801201aa3400520800683003480805401d3e80036435da4000c33f0cc00180844ad10000e480c80223ac0040080eea3000144849208135a900063081460302ec006465f48400da0800161116df881480d95a8006c080002b08000c71ab381004a0801c130017a48048828f140042080fb1b000b6880360800dc7457e2c80100800a8107542c80720801ca306a0c88080,
  0x80041954742880e008004fd00c4a8803a08016250083dc80427ee61000240acf38003c0801c5507eb108030080285105f2b08168083395300024080020854d8d000284802e08000bf03336080e6080096b00547480221b29d0003601c47c004204c6e000380800fb504baf08054151988003c23c3900004201858001e635514005a092230500004881a60800e7d00ad5c8012195ba80024080254f0e5d6080062d670c007608374090002e8801808001cfd97a78811007928805e20849f400700a0768500000c80240800679069ccc800608041f9000ea08030080229f0de1808008688030001808000f10800347011841005808509b7000030805c08060370024f88012195e440006034978008408000b349ba60800c03c788002e03222c0054148314000c117b94008061ff6400c4021e34004208111350002a0801a08038c50005b4801634e0000044,
  0x126d8003cc264df80366084ab1b0002348006080058f006ed0803c0805f5d0006d880200746f8001875ffb80028070ea80044126fd000160ac2cc700000c8014080027708003df00a90d0024080059929b33c803c08003b9110594804e0801a1700a9a0801e3a081c00180c3b899000004809608003d10a7d08802e0814b7b0000e4816808231d900035480aa01aa58002e057fb400500443e400105de54400b408001df00e0c4800220f900009c4908e8001e0809e17000e5c80e846c56c00aa08056830016a88090568a18013e2e08dc0060082a665000134811a12bb28019e035b5400042ecf74000c080112d06929480020806997004408804808005a7518938801c0bff100042081a479001b54805a06bad8001415a0700034080085f0145c8804a09b6ec007e080a2b3000d4882642e309000162c01840072080056505ad80800c,
  0x43a1400060802267005d08801008011e7000c78803808005bf0d5c28808403c650000a082a4cf00015c809e0802ddf0236e081ea44f91c00bc080f1550029b480660b91b8004808087bb00687880880818cc50000a8802a0acc740030080037100978c8032082f07d000070804c020bc8000e08164ad0002b48022080c307006738805608019fd006d0c805208da8150000788002080122b114a4c80fa0800133080018d05103100480cc18000260b711c008408201710001ac807e039c1005e608a87c004a0845d7900017080240805707027538804e0804a0f0075ac80040803cc700042c8012291e400014080292300183880540800c9500b4d0822c080029300f8e880c008039cd000b5880240290d0000e080842300376c801608002f9008148800e2c378c0010082f44300015c800e0881dc700017080160839c1d00030c80120850e0000e080417b00465480480800137165eb4801e0a38c8009c0bc84000a0,
  0x8016db000fec80160800f072d4a88808cc8bdb00016100006d02730c80300801d41000fb4802a196830002a080b96300015c803208000470e241880060637cc000a080cfc5000168800e080035908003f5008fb500360896ccd0000708054080f8590002688048246e38003a0801f7503414c807a08009850019d0803a1bf6e4002a0b77f8003c060990003610c4f401b8bc75cc022c16ee4c00740b91040034080575f0062048066080abfd007920805008022f7084500807c08024050a7a48800233fdc4000c0887d990000f480766ced0000260802a4f07faec80240801cc9001244803c257714005a0800e5d0020c081e4169458021c0802c93028d40800c080d9510008e880c05671980032080035f394804808208009a3046bc0800c9e0718001e13cb84003208017e900c8f880d20d5f0400d0080010f01151482d8093a1c00484f09cc001c08000170a8624805c,
  0x5de704011e08013d9004db881a60803a670003d4806c080064d6b41b480e20803991000d50802408008f984c85880180839ab100004880ce96e0740078080c455008bc48036080090581688080760803f8b001e6c802408007cd00240c80328e674800060f5b9c001c76a16c00060800101020e08801e0803fd301c3bc800e080a30900074080ba080eab300020c801608000611519e0800e08687c00d80803dab0004c4869a0800335212460804a081ce970016648004080202700c57c802a4b2850000808003550079a0804208006fb7522ac805801cbb4020adbe8f800600800c95002c88802a080d523000a5c80020ab8c000180801b41019f3080460431f4003e0802ccf020468801c0817c8f000ab0803608019a3017a24801409403c002a0806943002ba8807203d75400468cbb18005608001e70d1a34819608001152ae9a080aa08002650800277008df5028808006f116d7a482ac238f0401a20805b870014a08026,
  0x805c1d002f08801208070390014cc800a080220f00e310803808001cf3f2060856208000b33ed2ac803c08042d30031448050080151f0f8ccc80660c842801f00803611000ac88032266e84000a080480700186080b60856c23000034801c0807993008afc803e032d400030080006d08000f1158561001c08007450243a8803608002590394bc8048080058f036d5c8026086bfff0000e0804c460ae8003808017cb0058b880d60806b41003294808608000e35d422081c20651f402a00800b510045f4801c08003a1295a94802a053a30004e080207d009dd4803808c0dd900001c80ba0804297010a3082021ad0b400140800649027f8c80d84260dc003a79fb0000b4d4d798004887c3a8001a056c0c006652f178001c0800a4994d8b0801e080082700783c800c57fc6c004893e6f400b008004c700367480c6080095f065800804c090683b00001880a408000c12afaa0811408024c5000c3881b408001f7024810803e,
  0xa22e000de509e4c003c0ca0a2f000004803a080175d0209e880068f0814001a17364800c408002f52539b0806808a7d71000020804221e7c4002a0844c1b0000b8800637388c0096b27350004c08e575f0000488086ceaba4003c025f5400de0d1b28013608655a500003c80c208185870004e880b208000a301b1448002080029308006bb00b1a1004608046e5006f3c80380804e8b0247848004106c2c02a80803ec900700482a40801357000c6c8012339de0000606489c00080809de70003c48042081b331000340800a080f8a10004d4809208060df000bc880f421c660000e26c2f4009608058730089c8800a0800409b335a4807803768c001208031910006908018080074b125a008056080177700213480a8080015d02485c8028594aa4004805759401020800eb904da60800e08003d1004e64800608005ad0052d8804c12e8e0002c08039b3002bd8802a080289f00ac1c8096,
  0x8010a3008b6880a40e6420001c080012502afa880480329b801880a1ee61000008804e08722110000f4802e080b0ed001230805408018df002658807843a688001219aab4002c0805c090005ec81ae0809ce3000de081520800977004c3c806c080033701133c804627b5c8002a01d3f4004e0801a7b025c38802629e1ec0066044750004e33b734012c0801993002794821610853001500802831062ef080064cec8c0024080d8730021d480401c6104002c662354008e0800a3d58d478808c08039dd007490809676d734007001ad84002a08002090321f0805408001d32843b8805a054cb4002ac50ee0003c0802eeb000ca8800808028510162e88024b39d1000460d232400721c4a60000c14f0280144354240023a0800067028e54c042080028708002b301114901e271c614011e305178016808006a3010f08801e08006fd00570c800e,
  0x2b6fc8000808024f50006088076053cdc002a2d814800d22c18f400080800f4d067dcc807039c534000808000253fa0ac80484bfb4400c405285404460c0be0006a08036af0289bc801e02bb900006053184004e0a9ed8003e0800b1b001754801c08029ab010404805c01c604001e0802fd10061c0803a080032901c6a4801a080a35500027880a6a4be3c00180ec58c01c2084fb250000d88014172db000060802cef011f1480a00808f3f00c3848012071400003802fa7000fc0587780016064c14002608026690ff32080162c166c00145c3abc00caa559e801c808005a7016e18819e0287ac01be08069010084d0801c082a7e1000288800c13f1a0004a61abc4007208006170088e8805406d580006608204110000bc806a12246000e61c6f4c019e63b108006a15a554004e,
  0x8beb4c0048074a3c00124a11e0005c08187c900009880947b0fc000541de7e80446080068512ed34800c0320b40012080434f04427080160800eb7071bec803c090e34000e080017b482350800408086f500e418802a0804d050016bc80029ab49000300450100084c068c8003a080544902c5ec800c0808eb1000324800c0800449766aac8036080aa95004cc8802c150f20001c08029e3026958800c0801d3506ea90801e08008c30b05d4801204227000961fdc0400720de420001a090d11f0000148082084c96f00007882fc4f4d50010802566000f06f9e00020a28508c003013ea240016226320008c905d5800460452f4000c08057070074c4808aa009b00096083ff40014b6c27c007803a2dc00760808d2300fa2080480800cc74d8410801e092ef8d00003c80540954a65000024803c0b96dc001e,
  0x8004c102c0748016080246b00081080060800a57044eec8036080083305ff58801208003ad003d2c80360453d800a42c93c001f01ca6a002c0084a5f700026081d84e9b7000300800e3500c870800c0801f1b00a938800208010211378e480780800a99010abc80a608001a3072ca881a60828ba700080c805408084650103b4800408009ad00ea3c8020080009708002830185ed008e08010bb002460801e080c55f000bac8008bcbb64001e0830191000578803604506400460804339002e2080120801279000c3c806e05c7a0007608008db0069b480180809a2500153c804e0801c1304c788801209d9a4004a081f2b5000a708432080f499000674813808cbe8d000064800c080312701706c80160784f8001808e030b00001880e6080361100ae1480822f22d801a00800b6f0e17e8805a0800ef92e5afc802208020e709726080e609800c002a0801c55059ec08004080029500ac68804a16803400ac0801aa71c587c801e080a651000c30801e,
  0x8015bb046efc80420801df5003b8880484318f8017c234e500382729ffc00780806b5f000a14801408571d3000064803612ab08005a02b09c00c4b7ad04010208000710501d88014081ef670018e080ca0619a400026da04800120800d79248524803a02a0f0002c220b080066080243d0020748018080351d000a04805204a8f80030080232f045bb8805a0296c400b608046d5006bf8812610a4f4009a0804a8700b688824e089dbb30000ec817442eb04001e080099b00192880fa0819f4f0000b480b4db33b4004e080018517ce8080480800f3113b0f080200899500034080037716c848803c080b417009690803003699000560804f7b00097c81681d97a40084080023b160fe4801c08002397eeae48084cbdc0c001e04be10003e0dbd04004c0801b6b001b0c8038082809300022c801208399af00021880580c6c7800140802113012250805a,
  0x3fb63c0054a9981c006a7df7300030080757700615080020800ffd09aa748022033bb8000e6c163400d81e16cc0028080015d1803fc801e6b01f000362f601c001818c7bc003c0800b7b4aae94801e08001eb577a4080300801a2100726080201481200082a42a4c000c9c19bc000e1e80d8006a02e6ec003c08014e311ddbc806001db14000c080013901806c8024080214f00afbc803e0807a4b008200801c891ca801e20ae70404da10d630010202cccc0028c978cc000c086df27000054801a0800b9300419080161e1dc4004e08011f50013088006cce9f400a8c24ce400140800fb51514b48016080008b02f808800686da4400441b6334003408001f7071fac805a8e5918000208005270085c4801c08003fb0ca1ac8030080009d08000c110bfb50066557b2000a40825a63000c988060c1f138005e,
  0x26013002c616c6fc00940800067080006d03fe1d029402943c0044080267b002bdc80041cf2840032080ac8b0006808064080558500bc588002080094f0039ec80540825b7700070480460804c5501bd80801e08008150b3a6c80380800fbb01a1f480640801c1910d274801a033ec8001c08006d30110a080868039e4007e02a5c8008246626c016a08000290800137d30f41001e10606c0054a54ea400b8023fac01b808003fb2a1564834c080010f0800239023de50002080944b003da080280803eff02b650804a692b1c000a0800089020da88018110268001208006df2c6154801e0825417000f788072539b2c0050089f51d00001c8018065bdc00880428dc00c8aa8d4400126cc520004c08015cd001758801a3c36dc001c080c6350031a4800c0d5024002438511c0014076f84002a08002f9005180802e0804fff03a9ec81460800c0b00645880180804aef0012b8876e,
  0x8014b70560d081dabb26e400380802add0038ec801208032e900f8f880881625e800060800b23008ea4801408003fd03739c80300801a2109631c802837653c0042080055d0ac9b080b00801139010b7080be0801a7d021e0481b264ae9000820834691000144804a22d6d8014202bc2c00c20811c9b0001d0812c2dc4a800b8080a0db0028688002080061f015b0c802e08f778005008002bd08f138805278ba3c008008000830800233048a1d019808009fd01271c80dc7951a4017c096704000c08292b50001548004b7b6ac001a0801cf91997908052098d24000c0800cf700801c807e0828d050001688014307a5000528e5dd400ba0800425312528800cda4a80002c08038ff018dd8801808018f5000b98804884adc800967d281400480802ed3001a2480fa0800a67001c08800808064c700b108803c08042cb0007d0801c08006530242888002080083f002c74801c824cc40036,
  0x780e8002e0812f9100015c8066080262701bc6081da0803ebf0003b480f8080bfe1000bec81e608053b9001d90804610000110800095beaa85007e045f18009c19947000360800cf100143480060322f800c008004b115fe8880f2087b15d00013c80a60800b51562548805408039b30046e080d2088813900005480d8087fdd100003c80440800e6b00803c800c0800fe9016ae4801e0800abd00a370803018be3000420801a2d0008cc8006079180007008017e10016e080020800a9300f89c806c3773cc00fc95d1e403845ca0d40004080125f014784807a03f3b800280801ddb0063d8806e19300c004608016e1220bf08008b7e50000522fb5fc00980287d40042bc82280004080002b7f1e20803c4da07800a808006471568288084080c4bb000d5080da4a43a400b80ccdec006e09139f300001080a0081810001e080282100441c803c04edbc000e13ad400178,
  0x1d064c0006da526000ba0a3f14002c08004fd014b9c802403e46400a6080205104254083a208504b300030c800808a404003c0800e350029e480042139840038094684001e08029e30c4940802806fff0007208000a708004810392ad00127722480008080fe4b000bc8802a0800dff0017fc805443fe140006080006b070a30802a080085d013da4802e278220005608006070a935480120816d27002410808805f1c0005008006d9003860800433c2b8003c08ad9e70000608014080868700131880061f89ec00ae1d2af00102033ff4004e75d3d000780800bf500238082d09679a000fc08022250183088058601f680096080187f0012e4801e01a67000cc08008831d54b880621cc47400a2148190002a082bded0001dc80220800e3b006df8800ccb2c8000180800ed11f5c90800e412d44000c0800223080044300a475001c0349ec000e,
  0x14c914000a0914535000018801a08066950084ac809c0af294016c8848ec022e0f400804440805a2901c38080500db7a000300804f49008a80800c0805e45002f78803603fa240006117ef000a60800da300891c807208002090eb2c08044041c9800160351fc00060813801000f00800e13b304002e080002908002dd08af490044380000278f7a0c064258fd80054056070002001d7b000242e97f800405434c8001a080f2b1003cdc8012bae810001e080d18100023c80d60803f3d020208805c1917d000226384fc003859a01c007e08061b5003b6081bc064df800b2080003b04a274818608002f593df98812825f1f80006084840100007c80060874bd900005080486dea00001e084d33500040c80ee0800d871db2a880020a32c4002e16531800840827d9700078080f2097e2c02b008122ab000a14803608012b5013e908012,
  0x8001c10d717c80b208000e502a6a8800e15065c0084080536300f47c8342080063d4b4b7083cc0801e0700c1e88058080097102a8b8803e080028708002dd00777500122a74780016080014b920004806c36aa040042081eea7000ae0808a0800c7728df948026c1a5c0004008001fd030cc0806e04b85400100dd5a4002a080109d001530802a08b85a300009c801808002b300791480682523f4002e12cfc00048080025f08003470087f100144673c800520805d050004a4805601eab801c802bbe8047a0cb2dc019c89382c016a08008230030c8800a04083c00240800829004ac4800e0802351001250802208c93730000248024082c0a700006c806001dde4000c080109301f8fc806e080759d007570803c0800b93001438803a4fd3640096080aa8300ceb8800c081731b0000c0801a08268190005bc8072080a5970011c8800626c7d4002a08154d50001b88040664c38002c08002dd125b30805a,
  0x800cfb0186ac80cc08007bb00a2ac82ec0800c9d023d848138106d94002a080001d1b318080500800f1700ede08054043628002a0bfa04004608003f1012f48802608011f5475a74802408001f70943248042080059f0481c0801809c7db9000010807c5408e80050257f6800c007db18005a058b740072080280700b7a0804607581c00240205bc002a0800dab00e0288060080010703f2e8802cc0d8a0001c080011b08001f70284890780080003d1c7e3880181313b8003c082556b000540801206324c0026080ed0000c2e4bd8003c0801b050593c080a228cdec00181085fc0016080303b07bde080260c2014000406b12400020829101000088801c201270009c08006ad012ee88002080025100669480d04a91e40014080094d001e1c8078081cafb000e5c800ccc590c000c08e190d00001c800a03a8a8000258a5b400941acb5c0008,
  0x3a7e00003a01c2b4000208040870003f880461fee1c000807c72c003a080db110001388018080754d001e18801a0c6e2400961f7ff8023421e78001d408026dd000fc8804e3872a4000a0803bcb012438802408004450485a080300801d39001380802408001255adb78802a080013302bfd4802a33e3d00056057ebc000c081e0b300008c803a5e96c800484b1e78004e197b8c002a08000f1156648803008099530001c8802a1ef744005a01e2d002c0080179f006c10807208043b50043648160080035f03d55480c2028c28002e08009adaf33a480b60824000034080661d001638802c08001b7096940802220271c022801ba8c004e080a29500cff080240800e2f0a1a78801a0881cf500004c801c5bfd640008084fd630001f4802203bd48007225659c000608000970d84f880aa0f1d140054080827b0016c48024080562f00307c8090,
  0x802c59088e9c801a603088007208003b9260a0480100800a7b531dbc804e08030a3021ac8800e0802a730005cc80060548e0006a080bea9006bf480960df86001a008057470083e080ac0814a0100253880060801613024a4480321064f800b80802db300079880300809e0b001c9880321cdb9400527557c0053a080009701f20c80540800065028f74803208044a5015dc0802408138470022888022067f1400900869ed500017480320523d000220277bc00201368f4003c0a363c00120806d270003108052080035b02661c810e080024b00c9f0807e08004a92caf24800e38bec8000ad0fb6c011602dea8001e0808dd30005a4801e08000dfac9f00803a0801f9104f614802608696a10000408040080035f04d7c0807a0267f4006c9e4944028208004a3008b30800a43e5ac00ae5740800002097edc003a080399500e928806608005b30783848116081caf90002b08108,
  0x800dfd069ca8803c07b0c0003008006cd008d60806e080064109e984800a080013904eab08138083953b00078083a2080087101764c807a08021f1001aa8804608007c901137c802006475400180801aff00976c8024076b14007e08053ff026e5880703fb8680020080016778b818804c08012d12463f080080871c0002208301c00380851b4b000274800606508000ee3bf424000208006a104b5e080300802209000940804cb3d5b8001a08002a101f4d4807208003d1d24690800408000a7016db88038080017b16b578802a08212770001f48052080281b0151208014d3b808001e08025f70014ec80100800cf1106a4c800e080007108002ab11e58100060509bc00660ad4f8029808007b50c25988362080013d0357dc801c080169705a4bc800e080dc93003fe0803a08001c166c5c4802c13ce7c0042230f50002a080327b0011d4801c08004d5069b7c8096236dd8003e080723b01ced4813e080094309eb608022,
  0x1dedc0024080337f0029ec813208e7680004080028701f170802c0a60a95000008802408017e10047f0801808003d7226a808016080016f853704803009582c00080319840028353bbc00020801fe1000850801208bf7b50000148054025a14000a04a130005008016eb0009d080229eeb240036080158f1a136080f001de80024e0dcd4400783e3c2c003c0800af30795ac808e25bba000245acdc8001408001fd26af70810808014e70032e080120801feb0aa6ec81ba712b78008a080139d2149d4817c02dd240012081d1110011f88028032f28000e08009491c39e480b2163308001408d2977000020803a883d94004a0800d6915701880240803037016850804e080d21f0031648010080022d01578c807208001a30a245080023080a4017a059578009a3f63240174bfe524000e0801c2706b500802408005510d3c88809402a690006c,
  0x8007e1019da480a60800313104838801437f5d0002204611c0032608bb8004808185f90002c880360806d25000c048040084ecd1000114800802572404f0080955f0114b480240835c09000474804e0817d2900037880a20b007c0212417530013820000073d5020800c08000650385a88012c24074004601ae08003c08001370368a08030068c40008a080038b0ebf748020080008b0ad0d48030020c8c00280800d690063e4801a08009f7050f488054659b60009c08e95c1000068801c08001670800241024391005608095e90009d4800a080363b000ab08018080015b01b1808066326afc0024080469d03ad7c826008012df08f614841a08009a30018e8806a08000e52301e4801e0801b050aa8c8803671c43c0006027d500108080009d0f0060800e08031b100ed74804608094e7002fe8802a0813c7f002cf4803c0803a310013d48054080202902046c801a09af341000010807c068f58002c0805035000440801e,
  0x90480006c0808023002e68802009eaf8001608005d100e514803c080819b00044481b294f1e002e808e215100001080a608048cd0014ac802a080006122f0b08044089cc1f0000f880642323e00140080283d00caa08060080028d5f3060800a39b3c4004208000f118f76880121d5f5c0020527b3c00760a4aa8005408003fd008d308024080024105e698801e0aae86d00000c801a83df68000a08006a31a3dfc80380800ab50049fc8022080072709db90809c76c0c8003e022d5c002808003d7013464829c2815040340080059f8ec3ec80420800b3f0074708036080013904a61c800cb9b4c4001a0808c4700039880040807aed012c9080540bc628001a082658100056c808a08962050000208168032a1000ba08002e700d40c802e0805455012b4080540802e19001ed880020801bd90b5b1c80360800cb50012288018547e58004692e854009608005bf0042c0800c0e4f480002,
  0x8001371c4ac0804e0822933000504810e080001d08002d7091ba902a60800e2101a7fc801208004a329d52880380abcc80012081e973000134802a08000670352108004083398b000198802c25dcb0002401dc3800220800905004e9c80380dc0540006023ae800246cf200001c6ef9e8001408040b100a4e080f40801a9305eae881a008004bd02580883a8108bf800300800d87214ad8800605df04000a08062ad004c98804208001fd19287c807e08007374991e8802608281990002d48174084cc5500035c801c35619c005a080089f002ce880320ab33400ea08001cf79d9f0801c080084101f7e8803602a6e4000e0800c7702b730800c3148b8001c9e07c0005a08017bf1ba62c812608007730504c080d81b6ff0006608007093fd2fc802a038d90002630c85c02700801ae316243c80c408073c1000294805006b15c0018080a2070006bc804c08415db00003c800c08007450029ac801e,
  0x2eb490052001bcf0001e099dcc900000c80246e4e4c002008033eb00071c8004080850900147c8006abe02800180542880012080026507655480200808d0d0016348042080055d0062c08030095ff370000208064184ab8002a1a6bd400ae7eacf80012081242d0008dc801208278810005a0800e0a68140042557300000c2b10a8000608009e3019c3480723d3748000a08062210018b48002288760004e0800a63006c74839a029df0014635a7dc01da26cb30016e1532a4008a0801d9f013fa080b40813eef000568802ac8d6c4000a0800167057f308018080b20100162080120804f85002d548024255bdc004a0680e0000625534c00460811d0d000558803208023b1017a048016a4adf80078080004908001b7525559005c059ef0001003fdb0039e0fda2c001c132e0400240800e95226efc809c33792c001e,
  0x80010f0d8a6880300801b730051a8803208014e7002bb4801e080006108003fb0a89690006080044f1c42048012481fa8001c028410005408007ed02623880ae0800101080013334b2f5001e080b8750001b0807808019510049e0804a01d2ac001e0931155000010813e080064701b1ac818608001fd0800233047ba9000408000b50dba808054b6c38800540806e75000390805008181010006d0802e910c14002c080035f00e3cc80167133700008036b20004e08001c9214594857c0eb69c001042d59c00300800d2d00b91c801a0816f1b00012880123d646c00420802b33006250801608003f5031254801e080018d08f958802a0800c250175748038022f840028d95edc0032ad44f0005210728c005c0800e4b3f9cac804c080078d832be48024426f84001a08987230000a0801c0813bdf000918806008009a900b328803611d324002c080138b136fcc800a080219507abb08026020c9c00227e1b000308,
  0x805243000698800a36cdbc004e130d580032081ed670002bc801208828000d20fdaa4001808287fb0007fc804c0809acf00125480380801d6900245c8012080d15d000e80812c776f08001c083437f0000f08072036bf4002408000e3216aec81160aa6b27000008820ac900040022080232f05e8c0825e080023303348c817c0800859001bbc80520800a13005298803273e1f4008896522c0002080097710e5f0803408029c30067c880080f51b800be3d011c00123de4c8001801a4a8001a05d7cc0004080363102469c80b40d4afc002a0b2410004208010870134ac80a401a74400182f526400c4a080e401700e9dbc004e11a0d0001c08508f10000a880ae2d402c00443137ec00cc0800329005324810e08012d1029f608010082bf670003c0803208001e701195480ca08009eb009a08803e083441b00007c840c9cc264001e,
  0x634ae80090645b2800180804a2300e32880360800bfb00615c801e081265300018080844f123801a0270bc80234064fd00010080009d03fcf0803c081fe5300025880a20763bc04943243a40022089898003608003fd09e934800c08000f1096d4480180800bb9235cd4807208006a3105ed080141431f800760800a99015dec803208009230329d8803cdb2e00000a100001308001072786ad0026080094f03a0a0805e0801b9d00240c801e080021d007c08802a08131a100414c8018147eac0056a5c2480064080010f0800329037dd1001420ed68002e083a7cf0003fc80c03756840030502fbc00800b257c018a0694f8000c080e5370031e0804a03223c001801d6a4007e0818ebd001b208034080ed5b00016880780232f805a0080016f01c278808a08013d9000c24801a08060ad004a808004080079f004728801a09013b100001c80720992fcd000020803406fa680020,
  0x3cfed000662edd6c06720808f530001e08012097097500000c80200800d4f0089bc80041fde2c001e096f48003812c2f800180804be30029d8803a01d19c003e0835dfb0000b8805a035dec0036080060d03c0088048a8bd0800e408000c1253970800a37e4ec00905cca5400262882500072080360504ec1c809608ba1090000208190080017501920080061ccf1400200f635c002e6d504800aa0800a6f00236c80361d1298002808000470e449880c6080127d00378c80f0085bf1b00012c82c003fc740030080392500619c8028089c12500005480c6080064700a6e08026349c3c002482de6400f4080023b0b0a6c80b60968ee100002880f012554800fa0800e2f00830480680a2cac00782426bc002402af9400301eb344000410ed440050dc939c0006c702e800186350a8008e08036cd05b50c8042,
  0x80010102dc44800a1978c80096083676f000474821e01e5e002c47391c8003a081542b000b1c807e0802a830135a8800e080810d00220c802a080011b0be5c8808e08002332f8dc4801adc5008006028616800c60c3cdab000004804e08010fd0125c0801680ff7c003c44cea4004874ce7400e0358f1c001608007270a82a0806c080033b033d08802a01b51c003c08002099a716c8014097dec02ce01ebe8026c0f11e00096654db4002a88d1a000465b712400fe067fb800286d65d8006c08001cf0310508008080050b08005a7007ee100c00821c610006a0804802fab0002405d188005e3389f400120dc1e80012023dfc001836c744000608001c9034e1880720802cff002ba48030d56f3c002a1126b00074080c8f9000cf88090953ab800b408019a30b22808010080003d080018d073aa1000e0801609255e44809a,
  0x80157f0258908042150e94007208026dd08b0088018be27c8000221044c0010080112703b934800c02e0ec002ab25b58006e081686d000194806c08045d9001d8c80120c67f0007008035dd00a71080240814c1d00055880481f53d8002038c2880034080078d0039908042179bd4002003761c001c0800463050c94804e4e96a8011c080cc6100092080a61310f401be0802fdb004be8803c08000ad0162e0800a631d940060081eaf70012fc801e08012710ca3508044080004918ccf8804c08002dd2061f080a408010031f7fc88144234b60043008000c708002330363c10032080099bb1ea9480220801867010038807a144fec001c0af764002a08001c1080035f00fac900440800bb70074b08048080058f351100807c0800d0f0024a880600804f2500052881d0029998001c08104990001b0803e08037a9003cc4800408003d700414c80d4080010d423a9c80660809c230011788030080d9390002f8801e,
  0x3f2a30007408001250800161062db90160080045d02b4b8810a0805d1901dfb48052100004328a730800803c04000160ea894006808016f90179ec8030080064706a24c801608012af00118880180804d8d010c08802a08010030170ac809e857c38007008038a706f798805001b788001608564b30000fc801208034a500eda8802c026ab0008808012cd1da9c0804e0806c7d018da480680fcb6c003a08013ed07f620828a37d50c047e051f90006622b90c008c080069d002dac80120aef38007c0805aef00e8b0800e081f3e500016480100542dc00244d4b94002a21a3f80026681ab400224ca2f8006008012531e91c8805434410000680875c770000d0800c08027af0d55488022ba2de400263c1ca80094070620005008001b708003a90420410040080163901aac0800e0442fc01a40856c8100002c80280800335009324855a08000ad08006d90171e900340843e5f0000f08030,
  0x8002951605d8847c0801da7004fa0803008005cb9a11408034081500d0032e8804808008330e89c8808a099504010a08040670003a08222210334002e1e4380002008025d9023a40802e087bce9000054800e05393800063b0d74000c08003e52d9434800c0807ebb001f2480a808007bb1efdfc801ed70500000a08009490332ac8020035ef400c008d19c00c408406390004ec805a0a0d70007a080283d000a7c83300806139002aa4803c08006bb0026ec802e028ba800144ad8e0000408010390e8de8800e0806fcb000454809603bc30002812150000144bc428001c0800fd300186080200f8fe00052106a7c004e1486e0002a1ff3a4004e081eb1500111080b46ad9b8000617609402a20ec458003408012df00fe70807e0801f7500074480de08096a1000498801a0801a050ec29c807208000671a29408042082c63500050c803c3471ac024a,
  0x2dac8004a080078d029df4805a19a20000100804c4b01f0e0803008249d100018080681f4470000a08005030594b4805c0801aad0008bc800401de4400420800f67004158804e0802605003e04803e5dca4000a00805261000300804e08003f18b800c8014089653b000034803c081c675000bbc802a0801979000b5080964c5b5c032e080035f024ca883920800a850045d4800608051df0056f88016569424002a080024b053c588002164ac4005a0801d5300d7808022037674000c061a9400260824ec50001488004046dd001202793900014080033d51e25880042172600090699e40008c912d18007264a1c4001c08083d7014ab480441d942c006408004430ebe848056025ed000180889989000020800ab427b400600deb9400d208006d9030fa8801808005290048d8805a09ba54000c08012b30c2664801408016bd007184809608001512e56588040,
  0x8092d50102b880062208f40034081c54000c080163300ffe480803759ec002a6268d8001c1e1680001408004b10083188090080cedd004dc8806c081c8f50003e0810e02656c0052080132d002220801a8441e400e80808c7b00336c80980800d21039e5c804021c9840092080089f0a590881140dd360037827f05001a808000e908005ab02e321001215b4cc0026081cfe50004708034080d387002e68803008007d3019a888048080472f0016f8802608015c5001b5c803c08039bf00890c800a08014e701e9c0800e0801e2b010bf4803408168890000cc802601ac90006cce6af80030041e18001608c9e0300003c80a82e1b4400d2080152b00a158832616091c004003648c003e0801bd7031f108078080144d0b31a0801c08943790000a880200dabd80036029cbc000a080b0cb006168804e080e6c50005c4844c0805a1f005a0480120800e2f654eb0800c0cf9880058,
  0x8019a90015bc801e1fa5a000224060ec00665097f0008c024c28006c1e6ce000342cbe48002608006bb002e3c803a1fa5680036204984003206332800060800f0b2e9c1c801e08000a708001910271a1000a080fa3f0006cc8048080092304e18c80206b126c000a0800233089658800608000e51650e4800808686e70000448016286fe00044080628d0017c8804208150910007fc823a23d62001c808137cf0025d081b0032bd0002819e9600030080017f031ec080660ab652500000c80080e5984001605749800380cb8e800240800649341500803608035bf00efcc801e08005c9c13138807c16cfe0005a080c8dd00180c803e080e363003f50806a08000670617c4801e0803af300f1e083f0025d4000920800dfd277514802881f0e4016ea43490026408016b5206ce8803c13b750000208009eb00e1ec804208001990ca288801c0801b37005a30802c,
  0x86cf0001c0a4f88000202b744001c08050e30041dc802001d38c00122e2188001608002dd1aa954803002d3fc000c2e659c00140804919001f948034307a94004208001b706afe0826c032bb8021c08000df080022d027831053408753800160806b2d0081fc806808040df007fb4801e0a0af79000010803408001f727c5b8804a080044f00bfec801c020a3c0062035d6800167a1924001e09393000020801051049a44800408167350001d4800668ae88000608026ad000ce4800e0803eb9002630800a53a324003c0800eb709cfe4801a048670000491d05800320800c730015c48058080018d471e1c806c194b8c009608144250002d080669f13ec00505d18340058032244002a0800ac101ae808132080dfb500042c81563b5dd000360eeadc004409540f900001c812a0370c8019808001b73b71688410166bf8001e,
  0x77bbc0006469cf8001a11ef040052080002b08000950dce01000608003ad00759c802c192514004e08009ad915500803c082e380094081c08b000120803e0816c370001548022036960000ebf1034001808219eb0003f480580806283004fec804808027a704d334803c0743dc004458c9c4005208074b7000990802a2fe08c001e01c0e0009c08051110035e8806e33967c0028080fb170026ac80980cb98a5000004813e1369100360082e6c30004f080dc140598007408061570005f0800404036800962101a4009e08015c100710080160851e6300005480560800185c4fdd880160f788400ce080b39300aae080540805363006d48801208008f500233c800a080030101ab8080904ea620001e071e8c0092080001f124300801c08b4f01000018809828fca800043f09900006080036d77efd4800c080012501f35c809e204a90003408f418008c,
  0xcf9ef400180a5277300000c806e080023303af78809a08016cf08e23c800c0846099000144804e2a8d000030080035f959ca08084080098f6007f8802a0801cb5000d2c803808019fd0009c4804008018fd002e5c803cd2581400720e9748005608008f9003acc801c05538c00300801d89000a8c800e0b19f5d00000880a6607d7c00020a0f88006408012d11a89808114061428021e07b2b40078a6b7c4005e0a96b0001808030d700eac0800e080d315002b5480600505fc00540804d8d00d63480640800e3b0db75c802024353c000408000f108001eb01862500481932b4004e0819907000480807a12b4340036080067f00a4208036a03b6401ba08205570003c0808601aadc00ae27b8b8000a2ea2a4002a02d6900032080059fdb928c8022080c1db000318805493546000a25f993401e808045af010d5c84982b3ba400040b3db40078,
  0x1fc2fc003c07b324005a08215d10001b0806e5961ec00424d623000300807fb50002b08012d21f7c000c080153d20e58c8030096eec00a208003fb04765082a6080004708000c78a6c2d005e09972a50000188086a83364004608007cf005df08078080107b19392080d2b34bac00380803e230046ac80ea0800b51024e68800408050a1003bd08030080314500e010803208007131645cc80160820c8f0000c080140bfff8004c080009d08000a302c40102460fa5b4006e93ee28003c035b6000660b862f9000004804e0800829006f68800a0800061080009d033fcd004818db240060725d9c007e08041bf007ab880184c13e800320c6d06500000480fc02137c00b410403c0054127274002408074dd0150a4823a0804a6b00050080ea095139700002c801cda7804003c17093400ce0800bfb0058a0811a0800923025ef4817402f57c003a564ff0007208005ab28e48c803c,
  0x3b0950001e0805747006aac807e02156800040815da9001f5080ba4bb67c002a0e6118000e0222ac00e4080240b0111dc801e080349100a4a8829208005bf105414803cb377d400480203c4002608001253e7d3080180800a750017e0805a0838f0f00016480580a998c00ce0803979001120805482db7800be0416c40128080067900b9248358080161b2d28d4803608019b11dacf080061875fc0008bb70b4006a0800f6b0040208018080002f080003d05e3b1004208002955e1fac800e08008a5014090803a080518f000ec4800e0258400010079c20006202a67c000c08246bf00008c81260808baf000268800a01dfdc0050080179b045f6480540800a635d47d480960819501001f708066042c5c009a2fe2f001c888392000681f8190010008035bf0458d0800808006b92490808016080013d080016702097d019e03f468021008001bb010cf8800808003550613788076,
  0x800595056c7880401e6ee803d40805ddd002180815c0800dd501c95880040812961000fc0804a0d129400f60801b550022c080403615c0002a0804d0f00218480081baf64002e02e80000500fbba0001008007790281408050bcce6000040fad5800180800b7b03442880060800e87011c1c802608002f53152b08046080eb3f002124805a033b10027e080020900724c80b8d78cd4002484e784001e1483e0000808020690045d080d608e8840096618df80042080121f1eb5ec80380803cf1001064809a0804a1d0007b080182b9020021801b4f000f00806d7b001330815a03c264006e0802c090841008012080011b08002e30215cd003c0814b010001c4800c71d854008a0802383000a88801e021c94000a08006c5018a68806c0801e070101d080ea0c012c02fc0804fb70153d4807008000c5018eac80480811f39000264801e08082d5001038800c19d5800008,
  0x800ed1100950800e1fbc2c0058080422301b2648056080614b0058188208080029309eb0880f00876bbb00004882ae0803161008cd480040803599004a04800e08060bb0016b88030276f28001e0800407d84ba48012066268005e05762400b608240fd0000e080540805c77000d58800c0805671004ba08070341f40001a0800c315d0ecc803c08000c504d39c805e20dee800420804d41000da4800c080002908000890a008d005402c2bc00060852eb500007880540804ac5001620815e6248a4001208011ef365c0087066491dc00de08004d50035b8817a19b05400329fa420001e1daca4001c070a64001e0800bb959301080180803481009000802009172b1000040807e08000650ee19c801208000d3033f208024090678100003880044073d000a2080008308002e302ee3d000803af5400181ce79400120ab478009a0913bc0026080056500c65880dc0d3cb000321b26d40132,
  0x8014cb001e84803608108ad000240800c08037a3011208800e038fe40004080def100039c80022e5080001e08013bb0113cc809408019ed098a9c8012080006d20bae8806608106c700023480f2080a4ed001288801e08001b10546c48010080003d051504801408003051d6bcc8030138e84005408060530003c4803c59c97400520c7aa0009208015490033048288080665b003c5c8072aceb98006408003a110a1c08048080ed790005d08056080123111bc3c801c07bcfc001e080293f054030802a109a64003008001d3080043f01065d002aa5e8f80072080010d169494809c08014a102063480180802cef006ce4801a0744c800580800abd0e5278800c048e40006208002230104e48016027e7000680800a9f06880080b808000710403b0803c0801b83002988808408004e107f53080680b3d400046143a6c0044081bc7100016c800c8891b4004c0800f4f001464807208013450aa3b8826c626cc00088,
  0x8003d7031bbc863606620800281c6728006c08001eb008160805a7a21dc0014083940300026c800a08000e90800283030cf1003c080011b0c712880080819783002398802808003d7aefc78800218642400b81961dc001208001cd7b348081a008031270572c08006080083f002efc80300837c07000484802809885c900000c8026328d680022082bced0000e480060825ad1000528805001d30800580f7a8800020bd074005a0803b9f003b608046080060d00efc48044053e0c00345aae24003008000e900f6e480020800071408800800a0b00040012080193312b20880c0080470f0026e8803c0801433003b1080d408018d7003ce8801c080029321e2b0836801ae60049c0b03b800080805b1f0012e88016080008b021ef48020080e43b003824807e080110501919080180810a83000340804c08187390002588014631780003a08000df045da4800241eda8001803b87800422726bc0094,
  0x836b71000090816808051a10006c0801803dad0000264e4cc0022080e7170017888006026f4c000e080217d000920807206b00c0006080017b0133f0802a080ce51007a6c80de08018770063e0806c0803feb018448808205be3c000e4037c80036080c07d000e14800a034ab8003c080112d07e210804a23ccbc01c00800cb3024b94805c08004455a562485dc080122b05167c803a0d2618004e05987400027e68c80004890a9000180813747001ce0802a08005cbc5547c801418d1fc000402031c007408006c500dfac810c01ac04000e080139f1f4bc0801202245c003008009eb001d54805a0802ce1001418800c0803b2300875080040e96e800542e9440007808000df1535d0806e05aca400160800f5b0032288054236ee000142537480006069b2c005a1c2758000a080020924bae48008080444b00047c8082080089f0189f0800e,
  0x804fbb007170802c0808159009a588046080006102c37c80243f94a40050080c46f001d24803408001c90095dc80200802db500068c80422e5ec80028080023b080048100a1b901108e7cd800a2039004009a0825c39000b708032079fe4003c1a473400dc0604d4037a080014b0108f881f007e708000608024430008ac8086ac9570005a0814765001b7c807808043af00095c804c420fcc0030047d84002020667400280805d550013ec803e0815eef00014880340807357019ec0801201be1c00300896ac100003c8066080014b00c0f0801208002c50c90cc8008081dc21001294802e0e39a00024080bd1d0039a8805a3a247400c208066e3000620800a08005f300f2f4806208022b700f4e8802e9397ec003e08d3b83000050806c022028066407929000740dc8e8001c036ed0002a08002a5080036d010a7d001808001e7185cac803805a67c002801cfd4004e,
  0x321d000301f8c50001c0800b8d0047b8803e080291100934c80161cc110000608001a5080028300a53d00360819e770001f8811c04df000028080080f003c308024080247f0023b8802402f76001400800107080023903fca100b491d72805040807bb30043f080e404f648002808009594e58c880306d3ff8000c2b5ae000260ea59c0076307ab8000e08057a101e32c800a034368005a08029bf0282fc801272a92000e016ca2000e42b98680010795ee8000c8b8120000c0802417004548800c2ecad00050080051b38fe7080ae0800f4300109c81a46c0574002ea698900090080130702817080360e337c001a2a41b0000c08005092265c8805806ae18007208002b301209c802a0804b25021030800817920003b80800425008c7080300807a9300171080de0cb6dc007808000d306603c818217228000163cd9140012,
  0x41795400500203b4000a067ea8005cb47d20002806aa1000c0081e0cb0008d083c808004430040c080a083e980010e08001e70e58cc813408009a903dedc812c08adcc004e08006cd010a988100027d38001804f6f8003e08010255be2e480becc25e000020800b7b00c73c801c087284d00003c801e0800a7f0237a8801408030e5024f40800a3709ec00200800ae701a30c8052080396b04d62880440803d7b031e40806008087590007008006082015500061480ee141a98000c03a500007e0901d2f00003c807a0804ea102d6b084980800fb302d5608004080002908000f106f379006e080c24b00070480160d3fb0001e08005cb009924808a0801c4502e380812e08046d3032ccc81360ca8180092475d9c003a080006d5431e0800c8b0d58005c08033a10009d08042b4df7c002857c5040036080268f00897080f20801b2301e7ac800a19b4080012c932ac0002,
  0xfa304004201e69800100a7328015c080005908004cd04ee41000208006d902777c8072093bbe3000038801e5f311c00d0080202700843c816814f88c00b008001f3080064901361d02820485a800e4080038b10750080160800c258d7c1480201c33b4001608001df00ba788008084006d0000b8802e7f779c0054be86e400c6020b98002c083ba59000070821601b3040028080c253002e44807208001f70164d080020801a350ad0b4802811c4e40018080230b119a0c80d4080285b000a64836008370930003748240080098f001cac8004101ab400c608007c900d770806043d7f000aa0c4b7400cc080119b003cbc8010197f64000208008a50049c08028080010d00f2d0803e0800251080070900ac3d0012080224f000730800a8d0144002a08f992b000018804e0804be901c9bc802a07c9080026083ecd7000064804008267d1000a4480ce01a1d0002a01b7cc00066010700052,
  0x81641700116880240803a4b001b20800a0801bc500ac2c80740828dd500008c8034080b69f00015c80ba0800757002568805a3b535c017608029830008d8801e02818c03368b9a8002bca732980006080094d0070bc80121aebd8007812b8c80024080170f004fe0802408023331127b8801408002e3031510801602ac84009e080006b1c8a1880648dbd00005a0802a2f013c2c80320277b8000c080202901da508042afcc94009615ffa000164e4ddc0152019f70006a0802e0304e63c806208014b70035a8802a16b044004c0800f290276b4803211d3e801129b1eac0248087896b00014c8066568588005e080024b0484d481c808022f70a57bc80360802f27012ff08008a2b96000c60800029080028d0a742d021a71b7a0000e082ac9d0000ec8010080fb3f00225c8018343d94005008065f3006b8c80480801bd90a8e548004080020b046464801e080065b0040808032,
  0x802b31005e6c80700800a97001c5c817c8c684c020a0232600246028504003c2a9f5c022c08133bd0008ac805c080220f0a91cc801008002c508003e501695d00065600a000380815a91000730801608000e90800509018e1d00120800427003de0803c4c81c8000c0800a1304983080146be9a8000c1c8bb0009a037944001e075ea000b6701e940052081d45300039080c814e28000420800a5700b5fc80e20800a63949d888032080191500098c80820802beb00075080080824ab10002c0852008001d30085808012bf5704000808dd14f000014800a06db7800024cd4f400941d487c00a269955801e21011dc002208006110302408018080cb050002108014714c6800062f978c000a08963c7000018803e08264130000648022080146b05d018801a0801dd700440c8012abb4b000180801433002f00808887fbd000140c3f6800ca0800bb90048e48026,
  0x3a6c40058080332f001704801808092d700c30c804450fce40040080303b0057b48014080538702f84c80182cc65c005a06c8200036080026524eaa48012a6ab30009ac169bc00ce394180000408001cd92e12880140801de104f570800608023ad0146a4803c0800bf50929b480400829203000084801e0515100132080bcd5006cfc8002348bd800588682d800629a5d0400960803b9b00a658802e09d620700000c80f608036e3000b4080685959300100080019975c330803008004a9022530809808011d702cf60848609ef3c00060800d1f018d28803a08011fb3e2e5480021339d000580355e00008080014bdc84d0805a080004f0b40dc800a0800c11171678804e080a0db00bbec80420e8428006c0802011001830803805e520002a08056d5009b3c800a4f64880012110154001e08090c50003788024430770001a080136900139c807008000490800493035d6d0038,
  0x80ede3001014801808013eb00249c8002081badb0004b8801212763c004e1861b8002a080079d015b24801c0801021014154805c0e434c001c05fd0c0026039880000634e37c005a080052f0f02c081542921b800aa08017090223648268071a0c00bc02ff8c00400250d4000608007ed8c1f3080060eda8c0062a4b660002425c73800a231a9fc001e2f9068008a0c272bb00000480406203ac01ac0a0e7400de0903b31000010801c029ce800c0606a38002010000d3106a98807c080026951c240816a080024b02a36480040bd9240032089be1900008080280808e1f001170801e0a6f13100000c809c080008b08001070fb1e5011a08001c1009dc882c40800083080077302c101003e60961c0010b7bba400142dee54001e209200004089688000260806d39014884805202b3b0003e08000490375ec82560803899006ca881ca,
  0x8006850023ac80320802fcf088a7880640801567002f4080960801b050eaf6c800608001b11c1808801e027d44008c08000710f8d7c815c080029302af2c803608019a3021470803a2362d400c050217c02cc0800d0100dd4484b01dddac0016080143b2e3128800c0805cdd00eca0803c2a9348001a0801b47001624802403716c002e0800c6109d530801e08181ab0004748018081daeb0000fc801e6c625800b0080364d04b7588004c81d8000aa3b54b400040803533001a34801810dd3c004808053f30013bc80244902b40002080006d08000f1b6b479001c185a600072528f6c0024080036d00a794800208002391025b080100803775016b9080b408001c92dc1f8801e50403c0036080105116c980803e08002770194a4801c3f1d7c00da05caf8040608002830ef2a480264b0940000a0712bc00546efe440002080036d02920080224193640042103878037e,
  0x2b72f0005e092b5c002a0800751008a608038080005308001cd0e4431000c0fdca8006c080023b22ab008046073e9c0012080eb9d001110806008007370a9c508008095180006603600403e208011ab000ed0817c726c680016d0b36c003c080015b0a5e4c80cc11d02400d808004d5003534814a0822387000bb8801e0800b5168b08c80082347dc00060fc1a00004080fd970002b880aa260d74004001bf24000c3428c400540803a270072b4805608180cb00024880240800011080025fd5d631001e08080ad000adc801c38f0640086080094f001af0804e1a516c00c6080135d005ea8819e08000a701a5dc80b4080048100694c819608003372e48c8825a08034f1002fe48276080d2a30024b8800c0802f4506ac60804608040b70293f48038312fbc004c475a4c001208006fd1b1c98806c080116f16d370800c026448001405b2b0000c08087170012588022080492b004b6c8024,
  0xb94741000004802804dcdc00560800a310b6b70800c08045130016d8809408038e300087081340803f3d00ea28813c091915f000030801408026dd0688288010dbd5a8005c01dcb00190080232901ad30816a08025cf001024814a910e28001c0dcd1000246b6d78007a08042f1003df48030044644009c099e8401269810d000de08006df0d40e4803c0baaf4001c38259c004208006497f21e08060044160001e0499440044069fa4004c0803cbf02327480060cda2800e4081e0e9000270803608002f900b57482ba083a57700037082460ae47c001c0817bd90015cc80300800e8704d7b480480994bc002a0800e3b006078802a08007e103e7cc8006144d0800200829ebb00015880d20465040070154f2c005410dd9c002a04198800680b6b780024aaf69000d2ac411c0084041dc400705ed574004a,
  0x7a704001e038e48002a07dd2c00103b4d2c006208006bb007be08036b09984001e08091f10083a8800a8b485c001a08133e700403080480800859ab1ee0801801ca9000400801607035af0800208011d10270c4801c080080f01457480604c587c0030080147100ea84800605f0b800540800b475a6060803c0205380114080128f0068408038080068524d5d0833a84464403b608032cf000f50803c20a698004803605800060474f400220802aeb0b7af8801408bfd0004e080871d00026c80780802ddf0020bc802a0800f4f00d870801e083143f00032c800c080da0500136c80249617d4000c04bfd40064057fb4000c2a6ef40008470dbc001c08003a91708a4802a080489b000f608006c6aadc002a08006f1c96a80832a08002650174e4807274b248000eb68d2c001804293400d008024dd0089948054080637700393c8014,
  0x88d9c10000b080480800eef07a2a0801008001cd7e54008030080c9df000de0807ed590cc00e4080016f302004808c08003c7004bd4800a0352b0003e08009f700e8b4802801acc400140807d1d013594800a2f3568001a0800dcd012df4805806c38400960809cc1000468809c6319e0006e087258700007486ae02cac8013c2d0c30004a0855d6f000274807805ad640018080013d01a294802208be2d30000188006080dfb7002ff48014080057700dc94801808001f7028144800a30e4c000d808009490a0470800c080061f00c828801e69c42c00120807879000d688036081b4a500015c8030080105100b8ec801e080de9d003390800207ff9c001206d58800a20800b29001e2c801e0800a8102ccd880100801993023bf8807e0224c403ce09cbbab00001081300800c950ebe9083fe49e524004c080141b017304802c3091dc001873b1f400100801073001df4803c1bab9c0044,
  0x8051e3000f8480e4049f7401e042780c035a1bf1200002082bd0500023c803408024410144cc804490928400120800cc7003598801804f3d8000a094e7c500000c8038152e940018080013900bcbc801e0800097103598807205fe54002a0805435028cd0805408016cf222058806c0800cb96be2d080a802c5600036393b8c003a080041b377dc080440800d7902ca3880040801a17004e90809c080249b00967881203ff618004202106c012c08001af08001eb00867d026c2511a401e60800a9f0202d8806408005ad028b90802c08038c900e7f8813c0803a13000d208012028fd4002a08008bd084be880cca15e9000c20800ae53c23d481744da79c004808e6db500004480060294b80022284fac0008d70b7c004608019a31a0b08800e18e6e4002e08929810000f0800c0807a59000dc880140e1010005208027190007a480ae0803749013b3080782d82800068,
  0x80004f0b6db4801e1a24d0005477245800963db024001819b63c00060800a61809dc080300296a0003c0844f5d0000a8803c6728100042152d9c0036782b8000068f35440048080099b02d12c80360800e1d27c4988038081f8a90016a8805290963c0026080d687001b08810c08017e100a800800c0807bd3007788801407db400048085970002808002a113e42081164fdf6c004e0805aa30022b88246080184300e43482160800a1f00ad6080460804be3000b1c806007d24400804d7afc007c0f7c2c0006dc9d70001803a26001100800dbd0230c0811842b7f000b01b4a90000c01b47800420809947000214807008081af0004ec800e0806295001378802873d7d800da08003b90afffc804608053450294a8801408001a38b982080300812d8700028080220814d0b0006b480cc0815ddf0002ac8042080070902a7e0817a080443b0060248048,
  0x2ba9400140813bbf0000ec8018d99b8c000c54418401500800923015b44807209097c90000108046250e9c004208000290800683064321006294174400a003a6a400560804291003df0808806bb2003c2080e61d0005548082080397d001b78800c08000c706954080308bb120000803da9000540808df700065880a00e4438003c11d810001808001e719584080e0080047f07880081380a5430025e08001150800151024e15005803e94c0018080524300303c800c0800493030d5c800e08004e127eec08052080765500ce0480320808c9f00318880220800f170093b4800803eb3c004c277f7401dc0802be70007ac80cca3c42c01aa839a38002e7b663c0018080004306222c800816f3ac0028080f2ed00204c80120800b5d2b108880325977ac00460800bfb9d000880480800283011628801224921c004e09d75800064f82f4003008003d70289148030,
  0x80003d080007f2c394d006e27d6a8007c08001a36e9df081d42d5b680032080028d008f84801c056f4c0014080163904f3b480480c03dc0028080024b0aa94c809004bf9c009e08004250387088516080ca090002a480180812f010001fc802808008410045fc80140800acf01526c80045f5254003e0818a9d00155080300801db7014c90808e0800a7521972c80960905e8001e289dc400124dd04800020807d8f00d66c800a081dcad000150809e050ccc007e080085f06ec6880167f8ec4005c0834a8d00063480300800b030328348082080161909e250803c08515e3000078811608097b70005a4801803b8fc000a080015d1f9c688084022140013e03150c02820800905008640831e06a05c00920324a00072080f88100126480d008047170331bc800e080008308000951e5d41004008056ad009cc0803208002f9009794801853b3c4002e080788500dad08032160834000404fa340060,
  0x8019cf09dad8801208579ad000244805408022630061cc80180800c25077c5c801808020fb05f98c802e0805cbf0263a0806008001cf01b36080b00993400090210ee00018080650b0002b0801808ae7ff000040800a48c084000804e854005a7551e80004082afd1000ae0808a0802c59008784806c401ab40066080001f080025725b0d9019a2f2124004604234800b036d9480040080039700850882a8286cd803d0098a1800240800097026eb0800608032cb01d844803c07119c0080080a29100063480a246d278001e6ac28c000c038dbc002408023dd00ef54801608009f5005dc08036731d6c010a085bbeb000140806c08017a5076c8880880b7a68009e02b9ac000a08044ad0042a880080803701006bf8800a7fc8e40032476f8000285f9d3000360800617011604800e040258000a0802e0d015564802a080026b8c9c40802a04b39c0024,
  0x80095f002ac08108090b100042080d5f500071480c014c5bc000c0801c270158dc807a01c22000241798280036034304008a100009d46a218806c04f100000a080360500b5a4800847a614002e080040f007680817c0801bd1000c98804c8f29b000bc080eb0700032881f69804cc012607b2400140080d2e30001c0800608b33a10000148016080b26d0011b8804203b1e4002c08006fb13f24480b41bd6e4002a050d500046084ed3d000114802613f2e8017a080483102496480940413c4001821ebbc0026818080000a0731f40008127a74000a080010d012fa880429fdbe401b2086c6000ac0800e950133f880a20378e4007e08004a9c1edf880020569140034080362300afa48038086194900007c811a0802597001b58801cc79f80009627c774006809e744015a4c281003724b0dd40002,
  0x800ed500a8cc8092080708d0002c081740801ec10679a880b2080038b00e364808c0801a930a20f48028076c440036592b6000a208000110eb074806c1a1edc01520801f4b0078a084b00800bb7006680801204aa2c005224a518000201de7c000a4d8b6000302b23c000180797d00026083e95d00007c801e080a76f0029d88058080005308001c1061c39002c080018508002ef01a9810102080034700a31c81c008015b500416480a219b61800060800d130082748042c1e10800360917455000024802408000df65aabc80240800d79003e94800e08029650015d0807e080947b002d148040025ac4007e0800b230016f880660800e270011dc83a208017b9001968813e080d66100828c80140800b5104ca548070831dd40008080186700d3048030555a94003c0b3b7c000c4d289400185a5c24001008002770134ac802c020c3c0006081507300037080820804e1d015504805c2903a4006a,
  0x857230001e228f940016310c38004827f3d8002c080011502e28080a0080094d01aac082f41cb5b801a0186b68006c990440000609362c0010080135d4037c4800e03b5e8004e1b04c4002a0807ca30102c8804607977c00ec08026dd0161fc8072080240500134080426aea3c012c0803ba700042480cc082218d0001fc80b2cc4de800060cbb14001408042e30098d480720803bb701d5f080160800101020a0c80181c8d5c002a08001852851e0806601ca64006c08005ad05f9c4808003a34c017e199380000c051e8800660582cc00bc0542ec03dc28ee3401d02d2efc003608000530fb2608036035d7400240800dd54a9f9c80180800f0b36fb2c804c063534001e0d94280054080064717f400802a080473900039c80302e62b4002a06217800380934cb300002880280233e8002a,
  0x896b990000808090b5de60019203f2b403d2092beab000038815608b46bb00001480780805a2900d804810e0801393007760800a48c89400120812641000a088054080061737710080243eb968000c0800e5d2b34a080020800c8901f7148016080f7bd00441080300800d1f004b90801a08079d5000c64805460af0c00100805f65000eac80fe18e858000617e25c0004b2d0dc001e02bc98003c08007eb018e10806c08002e3060798819408001b789029083940d5408001808008ef0f6258802408000d3bdf15080445cf888000a87228c003608197b10005b8801e08000610800097042ffd006c08018d100567c81740a347c002a081cd2d0003a88044be2d90004e078ba40012080107b002290800c0349b8003c08032d100b180800a0a3fd400202e711400a608029ed00126080201e9ce0005a250bd400040804b65000d7480ec08cfb4001c081c9190002048002,
  0x8003a1097590809e0ad894004c3a5eac03b0080008b6b3174825c13cdac007e8b2be8001a36d28c001c080157f2f526c804408002e300d28c801208032090033708096080539f0039a480220800151073f2080067e4efc001a081b593001d20804608041bd000d8c80320800269024350801e85c2ac004c080073720b23c80020800c953e23b880103fd5d800a20802ccb0039e4811c0807f8700388c809c0a46b400900b29cc007e0c8708049c0801b2503e850805c1dff780172080033500da1c8012545d3000362747f400c608009f5431178807e080012504869c80140793b4000a3afc8000240803509001ff8803008f22910000188038080bc8f002a88800a0837b65000264800e02387800460804723002de4809c080036d2067fc802a180000b1d7ae0c014080a85f0002f8801c0846a890000c080321441240006080015b01b4d080401794300020080057702ec708108,
  0x81077d004bf880460800e570bc8148044020e840030301de4000c0b7b3c00100800a8105859c801801b7140066c11160007201f97400320800115157be88028080068500da5880b608003770168148004027ce40012865c50000608002e301869c8002617ce000ac0801ca5047d788042033d14005a088b6e7000030805c0800e2f00b068800c01a20000822aaaf400420800d0f001938805c3ce24000dc10ee88007a081f2dd0000ac83f47aadd400e4080612d0202148042100003d1b68a080420260f400080ee67c00a20dbab800400df998000c08317ff0000f08068027be00054959788002a1954c400300f03640018080673101201c804e08024bb0020088058093dae50000188014080008308001b7171c210066080079d009b8c80960809953006ab880826ccd5c000899c93400640807e7d01374c806e72a9300070,
  0x27177c0006080020b05bc20813450b4d8000608000d308001c1013a5d4144085131d00032c805201e3c0008c080043fb6316880220e66dc008c01a3a40046080040700684082a6080065b0ebf5c80d4082382b0002cc820408005d10030d4801c0803e0500057c807e08003fd2332b0808c08003b906657880400811e150006a880180802b7b000b288084d4f7c00018834ed000020800a85082fdc805a0800a2100edf880a008003b30156a88044138d70007c05a828003c048d200140080016f0edf20800a01c4dc00260802b2705dd4080180800727024230803a080045d01ca1c8024080545f000aa480d80fe874006008011fb01f02c8012474fc0004a0800233007ff4807e01b7700096080051104a40480701308e400a2080012502f160800cd70328001a802fb4008e080a7d1002b688074762b300034080016f21a63880f20800dff0038b4802a03365004e00942ad10000108174,
  0x46d8b8002a6c85e40102080013701eaa0801e75899c002a066e50010c133ff8008006eb8801da0a123c00de080313900cf2880189dfc28000408001cd9fc2d08002080107303e0fc801c02958c006008012d102205c80020a9c90003a0b549400980805029000b2c823e08016db00d830801a049624002a081eff1000818800c08ebfe70000108010080000733e9108012080ca9f00177c807e08000493532b0817a40d61c00c0080016104739481980e5a7c00f013a424001e13d9d0014c085fd97000158801c0c348001040538e8004808013c31f78888024080008b0800199034761000c08260470002388034080052f02c2208030c0a5c000200800281080042700808100405bc500000c0800377078528804a08012c100381480960b6c48007c08fcd000de05b6bc0008080c34f000ed4807cb08d4c00260809b5900a1e0802a5e6ed40070,
  0x80848300027c80f608431ad00024081f2754fd400840220a4005608001f307d078800c08f450004803758000969f4bf4009a92cbe0003212239c0048080009d50e18c803c1c1aec002a0815aa5000160803a05265c012e080518900cd1081f208000c50c1a0c803a20683800a2021ffc00080bebe6100000480be0316f800020807de900094c800408e3e15000024804ead36400078080118100183082c4096528017a060f0c003c084137d00048c800208a81800220800469014a84804a08000e30cf500801e08004258b62148042080025f0262c080d20802d4d00794c800aa01c5800ce08005170127b4802821c654007209957330000188038022a38010e96107c0022080020b01fea8804e08002393c327c80026ccc880090798c08002408000d385eaa0803c1fbde8005a8f50e40042c372100018081e2f50001008024,
  0x81e45d00083c800c0801181001b1c803002dde4006a736ce000c6080619d00822c800808001a300dc648012a3b5200018a571f00058080061f03cf00803208013f900251c800c0c56e4001208032a7074c208018080048b0f00b0804e078bec002a08001f7148c40801c4ae9c800b0080028700e1b882682182380108198b5800241d208000862a341c0040b0aa440026085a13d0001b8803608465b3000284811804d40c02c0023074007c0a17b1900000c80560800305008e7880600820d670005988082080082300c78c8008c7f6e4000c48c83c001c4006ec002402f82c00660801e0b020a3080e6080e58500017c80c05e0a3c005808019db1087a4804ad2fb600018026a50001e080db730003048052080102b016710807a080143b02139482260800c070a3f5080740801a8701a468805e080ee1900534c808c0af69c010c083a48900038480a8,
  0x1f92fc0032080058f4b518080880800a85037d70809e080008908001250ea85502be036f88007008043cf0072188008080008906f0b8805e080045d01a4e4812c0800335005544809204619003f0d9d570002208001df1268648024080201b016c2c80420824c3d0002a0800e0807901013064804208000df05f900803a080d217000264801e0802c17000e70802a08525250002f480060805441014550800c893508003202333c004608058c70049c880061f3a640056082d6f7000bf0802215528c001e2dc4b0000e0813333000524801012fb94004a8ef6600046080033d00749480122557b0004a03e4bc00a0080667d00d1f480320801253015118801c21b1c0002630ec7400ac12624c01aa0803c010004f8860006d1b8009c08008270c87308078080b3ed0001e0803c080075500bbf8800e0800f17035824801e0985059000010800a08001c108001f3026e750050082ab9b000544801008000490800107035a850008,
  0x30dce0004810323002880801297001440804808d150002606659c004808f66c006a080018d012480801e08075b5002904804a0804459000f7082f2084a94500009c825a08020ab002ff8805210e7a4008a080121d3849608084080011508004690139f900140806dc10035308024080021d016028800a080028316149c8002bd2770000c0829093000b98809c801c80006008027190032c0802e0d032c00781b9e64001408006831efadc8064080002f09caa480c20802d650752008024080114503cde8808294965c00d4d804340336339d60032e0bd8c4003c08004d501ad54803210e638001008140fb002538803808709730001b8807001bd3800020806b27008af4805a080144d00d5408018318310001808017a5015f20804e08006fb02acec800408054e901acdc80500800f0700971c804608023c5001ad08012080094f00de248002026ac80046160bcc001a0800137080014b0c7ad90022,
  0x80046300f80480621f50e8032205f1e402ca080103f2c1900803e11eedc000c35f204001e08d0b0001e56b444002a08007132f3a208028111870001a0801cb7058f8481ae53afc0004a69d7cc003c080040f005e04807c5620bc000208005cb1563c8801c08004b1093780804814db10012e0800f4f024ebc801c05c97c002601ba100048080033500f2808070031aa0006e61b6f4005a5cef10004606876c006008006f101ad8480060bee180194080103d0062b08118080037700e2208068068950003c0e2fe8002e5f208c001e080b34500018080ba081bd9d00009c804a080038b00e2d88096029d14034806242c004802a79c004839e7ec009608014bd001bb080100800359362b50800c0802a890018d8802a28479c00420800aed0109e0807e08458e1000354803808a37c0058080204d010f148072,
  0x8065ff000fa4807e019fd8004203f46400c608101ed00054881aa08002575d464c82aa3ddb50001207a19c000c08006fd005ab4800e17c69800120800f43006424802e0801c99000b58805408a7b000b001d270002430b0a8011e080f971003714800c116364009e02b5e8001cc0a0e0001a08073ab0002cc803a080035f32cad8803831a108004c0806037008a90801414ea0802d6080309107f10c83ea080333501c8c880a81e64280022080c47300072c80420803079016350801e080013d01395c800c6c04a400065a19b000143b3de8000a3265ec002a080064d02b5c080909619e0005a0e684400e00241f400100c4ecc001a753d48006631489400c40801ef701490480b4080321d0064a480de080005908001cd0286e10012080134500ad64805cd58054003008004bd007c64805424071c004601bdb0002a,
  0x177420004e080468d0005648032305de0001208017c90027d4801819ac9c007e34a050003606563c002a080181d000bb080ba08005a701516c803a657a08001e039bc4001e05b41000188b77000002080011b049dfc806c08016bd0017bc808208013eb00486081160800edb00867480d208005db011d508040080013724fc90800608093a7001284802a0815eb7002d30801e080d687001494830208003d73352f082220827b950005e4802204d4d80024080c3470092a080140807b3b0041088114080c857002dd0817208002230c34a480360824cb30000c08020080285d02cd8080dc080035b014988805c06475000c408245830004f8800c0f04b0006e08002390085fc80ee1b8f5800480800dff048918800c08006b913f2f08026080501b003f5c8012080044939f560800a88ee1c007208000ad05d2e8805608014e72196bc809a02572800aa39a00c000a0818d9d000de081c20801369011154808c,
  0x31413c023408001150155dc82960804efb0004d880120804723044f24804808000e5080017f0173a5003a0803469000fc080060800061be73348026136be8002806bbf800060800f07152b448074107c6c00420801f010105e0800a0802a5f00a17c8078081a605000a1480140a597400781b0f94001209982000540e4328003a5286cc002006620c003c080022301027c8046082800008c0395c8000a08002871ec18c822814b524013208000d316206082de1b5b5401ae24fdc8008a2646b4007e08008c300a5d88050080f121000fe8800618adb400060800241010540801c048678000e0800239632c1480420802e3700ffb880460b5b84001408000e90cfc94805e5ac588005c0800d810d61c08006a12a840078080676f00152c8016084364b000558803ed892ec000608fe3000820802ab9000654869eb86fd0002804c5000030,
  0x800097366c58805e5ad91400c26348c8004608f1540054080046935efd4801e080010f01e1f8803808247150005a880360801f9701ae9c800c046d8c00303c4ab40028080017f06f0fc806e022388001225f36400160801fb50b55d8803c0808321003450806c0811129000438803204d86400ac0802ba300bd8480140814b19001d3c81907c919402d2080acf7000250804012f0f001dc0800e270025e880461f9044008008125ad00274480844b7874001206cb00001079fce0002cc156980046080127344814c80424e0078007e511adc000608000c5dc09b0804e25785c00181e885c008c0ad204007e0a1c391000010802208005652b0a948008080010106d31c8030109de40048045f74011a74c0a8002808014cb028908802614731400d202d1180070080c313005568803847b80800c40800985094b0081c2,
  0x8008f50057bc801cca71fc00187dc3c4006e462a00001c080931100106880629c761c002e04a4a8007e0804e3500099c807202ed28007408054e901b260824c03249801540c2be0003c080009701b43880680ce1e8011e08044a50023ac8002080118d0161988064080509f00285080621f8f140214b9ff640014080356f0063c480120808143008ba8805e080048107a6dc8008621d94000a0822883000078801208001eb04454480a203aa70003c0801697001518802614b7b40036d71e60008a080950900062c8106080393d05a18081040297080010090c6490000188020080010d06e348802a11830400120e2d60001c08002e7026da880740807bd3000380803a0800a211ec63c801e0804799014670807a9c5e0c00601e6e14044a7efff80178080020908002590433f90114080008b08000e94b8d91001408010f3002918801e08033670227548058080010100e37c807a,
  0x37e8f4005c080020b0230d4832808017c91f725c80ce080108700e4b8802e497cf40050a8f00401960803e810168008168080009508000a7ddd8d100020800551bc4eb480100b8fbc003c12ec34001808015c1000bc4802608000c148aa08807608008e908199c805a0956473000018803e083b63b00035c804e08003a90068e0801808005650f671080f602e22c00a60805c050215b880bc080558500308080247cc07803480df80800780416f8024408000bf08003fb02835100060804813001e5480b003befc002208000b54b558080385f9a100016080027708006a10092dd003e08002a1056218801008000ad02ed888018081ccd9000378801872afc80048100006d0f9fd88012080017500a374802a0800641011ee0800c3fa1e8001ad03b14000adae980003205bafc00520800d87249ca8801e08d7d400320967a8008208001b702d7448032080026577975080400266d00038081165d000280801e,
  0x803cdd0511a8803c080013727628080226a01ac0056048df0018003181001623e9d1402461d77c0002808000d3017d90801843fec00014225ef8009c080092f015d6080460a0d3400120316b0001815288000846254b8004490a0d0006a08004e10033fc80420d0ba80006080340f00099c80180c30540026027a30003006f8b000220827d7f00027c803c082dc4003608001a500c13880a22000005468c0c804a08018350027508162080103f1956448432080556f000c38801c0802ec1001ef0804808004c700c84080564327ac000a5040000018bf0d30005a0309240020080b25b00aebc8028029d0c00d808001cf0486fc802a080032b0800679007c99000656073c007eaf098000080812521001c908006080be7f00064c80a2148520004008000b325f860806c0808a23001db880022a5b9c00d608053b901fb788126,
  0x7e39c00201e0e84002801ce0c00264b7850004606ae3c000e3a5848001c08006fbaf08f080309d6890008a080031d009ad4800c16fcec001484907c0028053a0c002a08001750800251009a9900fc08a16c500006080325788540012080e0d500069880b4081297f0005b0804c0805411006948800e0819033001fb481000f324c00860be270004e08002e700e8e4811a0b46a003fa08bfae300003c803210f10800221f776c006c08002d77780d481b808058a9000d248082080247f07696880080800d2b00d1d8801641be0c004217fc88000608001c9080091d00942d00600801afb04068c80080b9d2c005a1e36280010d6a92800068dcf84000c080035b5f7f3c80c6080b11f000168805c7ba820006008726001d80ccab0007a1d056400100217bc000610000713ad55080186744600066220254006e,
  0x9723c010408268870006948078080038f011f54824405994c001243ac40000808001af00c350801c08031030023e8800e0800ac109b174800608003cb0070f08024697768002807cf68006012fb88001e08004630034bc8566082c43700013080240800db70f461880040802983058860802a08014cb0015e480ce18641000e80214e0001401a9980066278af4000a12c0a800ba0802c170114cc801408022310c3b5480123770380088080848b002a788104080015160e600805e03c6b4000c908814000208004bd140b58804e0ccd6c00120a4e88004c0819469000090804e1d709c001a08033ad016100803c0249e800180817983000418800c080009515dac0801e08266b3000ddc80a6076bd8002603ac240286080031308004a9005d6101d00801a2d14b4c08372080972b00143c80581485cc004208023450333a88026b11a6c0030080985100076c8028,
  0x80210d0206e8809e08937401f61ea8c000e60801c33002224846c8c220c01ca0801efd0d9b9880300802a83001b68800408000ad0901e08006080010d0a2a8c800c08024a1100a7c800e0a552000a8118bd0001e7f3de4002a0801541007a0080100a51e00044080061103756880101a8458009c07bc00001408000b3028c5880360c8d940006092fe0008e9d9434000609b1871000018804808025730008e8803608000f101dd848012080169f0094f8830e02c4bc00220801849039d0880322e1164001e08001f31a42d8804813ba280040a606c800a408015650c6ec0802a6bb624004008002ef01968c81a00807ded0018ec82928129e80068080567101a3a88094855ed00002080121d002edc80060800655010a8080346379c80030072e580086080044306f59c802e25c9b0005c08097250034a880300865ed3000158804208042970037048028,
  0x4e4e00068082e3f90000d080400f7770006e0808d3700034c803c32a61402d0081546d00089c812c29d914005a050ab0001008db7000326f61f4003402853c005a7db590001813ea80001ad1ce6400047582d4001e563c580008080238f004288826208007d30289bc81a6080045d0041a88058080227f120af8802401a790003e080b40d001b1c800a08001c900d0208032027f4c003a080022d0d4538802a44f7b400780800d3d002ae4803c08007ed00a5b48018084633d000084800608000ad0473108008022780001608029f3000b0480087599740052080c34f0001e0802c080035b0194a882c408003130a0540806a026694000208001b700cd28803a080563f00ba848024080138b3732848024074bbc0008027b24000c080004909d904800caff9e4009c239624001604efc00054081b8cb0000d8805a0a91c4007e,
  0x82b04f0004e08002080c39d00029c800a08017bf0ca2188026100003573c90c801c08005cb05c5bc80c6080059508006c5004e19004a0802b7b03f964801613be580072080904001e2691d8001808002f503d5788020086670f000068803a0810f7b00336c819808022030038f4803e4632b800ca08001f3025a64800608001991ca8688090080008b0728e880620800be1091844813801b3ac0022293070004aad55c40070025b6c006c0801b311900d480143935ec000a19d0b8005c0800b150018508006081a9ab00026c802a08936290000b0810e04a9bc0136080c1cd00385880242996a00294067518026c7d39200022052c2c00060c0f90001808b45fb00006080840800a9300259880242764b00036797244003808004b1062e94803c08018d107de24802a022318003a027ccc00320be190001ec5303c0022026130004e549a74002a,
  0x809d61003ec085340801df5000e4880182abca8002805b1880018b7c198003e02680c003c080207d0129ec80a808035bf001034805854b244004a0815ddf0000e0802808026dd05dbd08062335674001c01d13c003e357d58004c024b4000841326a8000c08000e9080015b0d22a1002a08000df087d2c800608001bb0549c0802a0800f4f005a6c80600809581000c9c801eb44890000e080d4ab00016480e49dd53c0054080164f000df48166080197919c6688024084d5f70001b0812841ae00000a080016f0251dc803c70eccc007e03fc78005a1504140090080bdd1004fa4800e0a44f1b000008816005c508017085887801b0a317b800e408165b90014c08174c8ed08001c0877e0000e0800425dcb55c805a1469b00118,
]

theorem S0 : RSFrame.seg 52999735000000 52999735998692 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014414414510510500555554555155554515450515514115555555155555115555414514515514515514515510454514554514555114555554551555555515514555551555555554515555555555555555555515555555554555555555455555514554514555554555555555555555511555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999734991808 0x0 D0 8030 = true := by decide +kernel

theorem F : RSFrame.finOK 52999735000000 52999736000000 52999735998692 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014414414510510500555554555155554515450515514115555555155555115555414514515514515514515510454514554514555114555554551555555515514555551555555554515555555555555555555515555555554555555555455555514554514555554555555555555555511555555555555554555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999735 * 1000000 ≤ n → n < 52999736 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999735000000 52999734991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999735 <= b) (hhi : b < 52999736) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999735 52999736 RSData.cov b hb hlo hhi
