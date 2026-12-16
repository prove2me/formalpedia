-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999835
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:23.010724+00:00
-- url     : https://prove2.me/submissions/1d5a3438-93b9-4d6c-a619-d8b46262a789

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999835. Every even n in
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
  0x800199080081500c5dd00fc0801a21031c5c80d802ee3c014c05490400102ab4fc001a0d076800360804c9900938c802a0800a9f004948805208025bd0b03dc80600800acf0205ec8014080040f03821c80163b2e0000a8083f5b3000210817c10e518031808001e7314c7882ee086a2f500008c805e081162900081080300800df300c27080f668f3ac00200800eed000fdc8028080e6cb0042cc805a534c60004408026650015c880165f292c002c727c7c0010080004908000a7617b8d002074c15c001e087db1f000058805a0817c5700041c801c080079d005e7480440829543000304801003858c000e031bf80016080b4e500146480360de810004e0801fbb001aac80020800dbd02377080300800259ce3d70809405db88000e3b97bc0172d29ca800126db51c001e20a7c800085166e8004003bd78001e080a7bf00192c80902ca4740018080184300807c962a,
  0x8000ef08005170335410036080139f00a2b4803808003a9370c9482b008002b30800737008f1d000c5b3344001408673c900017c804e04d7f80024080010f00d36080280826369000570803603354c001e08003f1051468809c061590009608005090f5f34817c0806f6100da248508193b0c001a21d258001e029eac003601ada0002a190bac001c080032b166404800208003df0b9530804608005db00a6148042dab380002c0aa10800188e0df8004c08002770350a0806008004bdbe91a081681b69300152082c8190000bc80360848bb7000040800a081577b000c9c800808010f30231a480127423a8003608026ef001b5c8024081bec3000344805e6ab1080044080033703958080a8086780d0000b080f406205801e20805a7700115c803c080802100110c8196080215f007260812e08008e17e02bc81a204bb400036033f9c001e325608000e0800e27003bcc80840800b8988b10c8034,
  0x8002d7080058f005e6100340801b05002bf880120800aa9002bd4800e080229f001268807cce40c000782d651000ce5398f4012608708770000f880460b93dc0176070610007e08025e100596c809a06a5c0003c05dbe800de080144d00ab0c809266b81800a208016db098654801677f41800720801d09194e2c805008974e900002c83040800b1b01f20c8014080127106c55c808e446f28003208011ef0144f4811e6ec62800ec0609d0003603e4dc00160810999003048802c087794b000040802e0800cb30e400c804808043c7027ad480840815bb900291c81e60804efb008e80800c0f7998003204af0c002a0805f9501e43080240800be14b8f98800417bb600032080157f00511c8018024b3c00b846719c05f60e0db000340d6a8800029c260c002a04a050001e080ca550008cc8042080346903499080480816aff0009a080426bc1c4008e,
  0x801ca30f96bc802aca300000046f1c68003008005510800761003799001e08000a346761c802608000ad83239080480804553005d8080820802a2f000d448012093af800140800101080049d014051005e0801c2b00930c803c080166d089d2480780800f43001254806801bdcc01d20587e801f408010c900d79082f208000e9016554801a0275080054160630002e29e2fc0042080041b00807080140800d690012e8808e057aa40030080cd09005244808c080088301fa2c801208019ed00473080600ba830001c0836a690000a88026039d64007008044d7001df4805a0804e0500175881b63595bc016a0810693002608801e1aef7c000c0801871079c3c804e031b58002408fc3e50000208082080377502657480b6080006d09d0d0808e0800b150ce10c8146da6168007e6de34c00be080083300a8308248533b4000181db61000ac0cb4d8003808000830496d88094080a3fd002ca08020,
  0x800fa3003180802606d574000cc7161400300800dd500d1ec804006492c002c0802e7f0039a4809608051cb001418806408001f303e4f0803c08002b3c80b0880a486b49000461ad7740728080193308a49c80549e640400100800d69014e448006080060d007f808018081761d000150803c080068316bb5880420800d0300120c800e137d08004608a279f000054801a031bc8003c08002c5209e0081201916c000340803d7b0128b880e6082c70b000adc807c0801c8b02a744803001fe6c000808018e518241480041de77c00140b9bb3f00000480d2080028d01ed3080880800257062ac080360800f170029ac80ea187500000260b06c003a39a668000c08000df02751080089639a00040081ec430002a0806e03ad24050808006f70aeaec81c4081dfcb0005e4803c6a4e640028020154004e788958000c21fdb0004208125090008c480420803f0b015138804a,
  0x80102500578c801e08e510001005e5f0006e08000e902f84c813c08018b90035ac811a080000d47a6d8803e1ddde4001802cf54004610000a316b0908024025b78002608021b30d822c802426fb7c00720764f001c210b8bc00a0081f0390004a4834a08014cb022838802e08010e70014dc801808414a900020480320800923002a88805e080038f00b604801e9ecd30000208031ed03aa8480121e35f8001ec80134016c08001a501fb0c80f608000495bfd5880960a1994002c13d2b4004e080055d00381880401c690800381fa1580004082aae5000090809c0332e8003c0802b6d050dc082ba01c4ec0090a4ecac00d808002ef005a34814208002d70fb568802008029d706a3e8801c08003b34e2280821e08004ff231c7c801006284400200800683003214801e47bc88003a08007cd013c5c800e080222b000e68807604a0c4011a20000077024c8803c,
  0x2e9ac8001208039010077548088080275f003c84801208000fb080016f07317100062116bc000e453598003c084085b0001f080300db790000a08005f3088734803c080151f007cec808c2f65fc00460800fa7541c8080204da8c0006c08013ff34406880820800175599fac805c0ee40c0034080c3010001d48366137e0800c2626e4c006a2ddfe0045c04f5d80066385e2400780804291006e04802407140c0032080003d096100800608030670069048004daa6e4003c08015bb0ccb0480c2290210001e14f64400421abeb000248b92e8000a4ee70c0080d7f0540024080040904b694804804045c00a20a17280142095a38700000c859a080003b05c700800208007db00215c800a68f2680032080b07b0001f4800a08011a70654f080200800b3f0578b08030082386d000370800408018671a824880263b1e2c003c08005f3009824809c,
  0x25de40132c0b930064208014e309fa1c8006080039737cbe0800a08043f100084c803675c2a0001208000b50dab74800c0806e17007e9c80023d01e0001808016070011908034086514f000168803c235410008408001bb040a5880da03e8dc002208011a5002e508072080049d1eb754803608002dd094ec0801a0815601000efc800409ebbf100000c8140080017501972c808a3d1f3000280803f5903eb20847408002cf16b5e8822e08206990000e4802c048284000c080023b13b54480361c268000364e0e8c001608027530010988038101f08000c0a54a00016080ea71001b24803808ebd4009a080243d000b70804a08005a70186f48060023d74007e0818bdd0008c080b28ae334003801ab240006046fa0003c088cc1b0000288052d17c24009208025cf015b2080180801b31016f90802e15006c00cc0811be100252c83f8080cea50005d4807e082abe70001108204,
  0x3e43801fc0893c370000f0806c085e675000138801a0804273056714805a0805deb00f2908028244200001a1a91a40016080008908000c10296a1001a1dbc7c004c080019901fa948152d571b0012c081889f000278803401b510000e080024106c49c8064080bfad00284481b27212980028080a10b000b2880608c11680092080039700686c8006b39cc8006408007bb0983a08030080021d0081c08048080003d1583d0805003b29002da0800cb50e0b8c80e6080959f00889080b24e71dc012207cd4802040d3960001003e940000cac570800140800e17020b00800a08000e506c2048026ad16a00028036150001402cb7800be4732a4005022ab6401c008005775fc70c808c38608c000a0809b93000360800e0f14ec002a08e18c900001080180801c99002fc0805203e5bc0030bddc8c000c080acab000b7c801e08027e3012048804a,
  0x875b40012020b58006a080bd6b0099e4807408018eb0e626c803412ea2401100818f6b000f048022080fd2b00090080de08090250062ac81d608028f7029428814208aef4014c1e29fc00ae09716a100002080e8080ff0d000690800c08017f5183708801e08004e16cd95c801a0800329007e28802e08032f30035f4803c0800a1304dc1c801a0800c2f013c40802a08000710800125074d1500fc083a85f00014c800a08000a7016ce080420800b890015cc810e08001ebc97d4082580800fb35b473081040800397978038801601d97c000c0514bc006223d100005216f3d400cc384bac00e6998228002e08005fb0cd77c80500b7f2d7000004802201c608024e033e84004c0240e400fe5802e8000c08024fb048c108012085c67d0000c4802208382c9000468803e0800dcd0c4574801e4f0f30001c2636b800440802ccb000eb080220506ac0038080004908002a51fbe55010c0801ec700123c82de,
  0x8067c1004efc800c0817995002b2c8020099514002293d380006608014990024cc802a08089b300066080240801a5100493880720800a3d0058bc808408053f3008904809c3cc77401a42bcf14019e08005d10028b080f0080b9990014708186080694f002124803808792af00008c800a02a300001408053630002f880361ec9740022086606b0000d88038050248004602f22c0008afebec00ee01be4000020800f0726048c800cd37e0c001819cc54006a06582000440816853002c7881de3a668c0270080199716e6b4831e08054550006c0805a0803c5b01da0c806c045d44000c18c6cc011a080089f015348803c066810002c127388000c0802c2f035200800a08010a30a878c807a0808d230073e8810008419bd0000a88002cac844006c080050911b15c8072080051b0e7b988060464818001e080002b08002bd49cedd000408045ef000dec8002080112d0040708042,
  0x80051b0aef54808468a65400323207380012085b9d30000a480120800b7b004a60818085d260036048fca000c0080d1d500032083220c9ccc00da0800fb5003688802a235954000a0804f250006008066080005308000df0f3b65003c080040704739480600e26bc00200800eb1141ca480420374f8004608002090121d480560803daf000e00805e080080f01b45c802432361c006c080009d016b3c800c080a2c5000354804a0818055000748806a11d42c001203bb8000020807e410091c4801879bee4003c0807dfb003acc80640801cb5001fec810a080029308002b3014519051c0b21c00198080211304c130827619065400160ef478000c287160002c08003a90190d8800a08117d1001f1480020803b81049430801808027550016c08058080191b026190800c0801d690199c88026080f881001a14801e056c30002a72b9b4001c14d11400482d01bc0012080170f0877b0808a,
  0x8055b100fc1880844eafb0000808003370f3a40804811c2f0001808000c7012a008040083955f000180801e080158f04f404801a2ea71004ec2da49800de1771cc006408000890286a4803008400f300018c802c0804a8100a634805a0800c5f01f53880640a0980000803da9000043def180072179c34011075bf5c00b4081cc1300116c81445266f400300c65ec00640853e3100009c8012080cc23004c688048b64378002a0688a40024037e9c00200614d400580642e40102080f5d1000138811408013af02e7a084b808054a9000470801608003e50bc094801a0800a7b03abb0800497e5580008753448002e0801597024f9c800e080006d08000f11dd8810046080ed5500024c8042080325d000f90800230d75c0012a5533800960810dcb000c3480ac0800cf183e974806c080233300282c801e3f91b0002a08001cf0800277066a45005415a8fc0030,
  0x817c5d00022c80180cb98400ac080215b007aac80441e3814010e03aac80132080454900079c8022179cd005a608004eb02f844801a629f9000100800d69021390800e08018a7001c1c802208000c1084750802a08004cf13a844802a080015104258880c00b1588004408006ad03a4c0806022a080001e08ed92b00001c800c0970f4000c08c70400240801aff00113c829a230db800ba0361dc00400808eab00fc2480181a24f4009001dd0c00c6622cf8002008c9547000088803c0877da90000d0802a086eef3000044801c4479b40012a5d020002a0834d4d00009c801e08030c7000b708008080050b0e1640808a08018b900290c8462c800780282082ed5d00046c80420f706000040806d93000978802408007570144f0800c38d948003c080001f2adc80800ec003a4003c0803bcb01db54824408005ad8a786c80780800b6537d844801808073e70076748036,
  0x805b0f001ef48010044b1400260806c55002ac88076081d70b000b048194083672b00004c815a13be10000c0802947020e98816439faf000240b3a5cd000008802250e38c002a0cf5d000b4080002f4bd09880141e3e8000a20800287019aec832208cd057000018811410f1d00116028edc002a7cf97000165cf91c00140ecfd4001247e1680018080033b0066c8805a0cd18401d4823834004c0801efd0007d4800202e630001687510c00560aa878000402e470001a90700c0142080adff00016882a2122dec009408736430000cc81ac1245440004109df402760801105226860801e0801d3f0017648008084d8e70000a4806608000b31ce568805e094f0f300000c802a091fc800c8082e1b9000488804612f2dc003eaf5760001c080035b009c18808c3f02f0005201f1c4001a5a52e8005a,
  0xe0808004a3f7c9c003a080007148ecd080380803cbf00176081ce039a1c008e521718000608002cf06d974802a08011a50331f880360800305016524804e747a80001a46f46c000a0800883004c98805a0a9df40036080b43d000be8801e06261c0030703a64000c08000b301f53c85c04d7aac00420800685010ae08054645418000a7bfabc000e082457d00006880162cab64001817b554001208011e7002ce880920df744001675d2a8000c080ba250055e080563a238c00607a38b40012032c900070394230002408013f3005898800c080006d08000df020f71000208012970024dc80ee0809ef500a17081160800fd300841c8166080044f006828811c08001cf0333408034080543b00bd48808636868c0006080028330b6c0802870983000060808425004c2c80b608057ef003128802a3d9a840040096282f00000c800e4ee4280042,
  0x57e5c00120b4b080028080006b08001cf033c19001e08137e70000e480060813e9b000330803273b44c003c79720400640a5c39100000c8014080c8a1000b5c80283da814001e2cb00800d807bc18008c9fa870007e0804c0d003124801801d78c000403486c006618bcd000121daad4002a0370c800300800595014d188042080023901af94802408050450249b480300801bbf004ecc806065ba34005408004e116f6a4814c0800b5d012b2481620401a80030090518027c2d33b003728832f4002808009f7005d8480180dbbac00121cde08000c0800f530065d080122c760c006080726400200829105000154802842cda4000e0ff160002e0d8324006c082d3ef000a74803818379400946a0d340026080100f0030988034080136d005220802a069bc4002c01e1c4002829daa40066,
  0x81f89100126880ca08000c508003df060f85002c08023630088fc800641e4f000880801723001a40837e0a289400744c19a4045412de0c0032083c4730000b08028080427d000480802cc88ca8001e080377f002894803c03119c00160800aab06e778801a0804f910059ec801c0734f4007448aec40072045e5000400800eb101d6d080482019000014c7bbf8000a0800c5b00c92480a808018b901655480140803cf10013848006395d4000100800257008b2080120803085000aa48032bfcc3800520801163001b8480140815af300020c8018080245f004f0c80a2397fd8008408008832eb77080760688bc00360a5a38003207d77c00241ddecc00460802353002940800e0802ab901cf3c80364cd84800f00c6ec80412080010f032154805408010c131f47c80260436400012085b4c00ca08047bf0007688146081762d000a4c819208048130160588126,
  0x8001fd01607480bc03fb3c0232080041b33f8d0828a2ef6f4001c080341b0098ac81dc080009d01f604800a09e15bf000018801e0801b9d00f14480480803f0b00585c8008080fcc000c0b075c003c0801f91001874804692c34000500801ef7000be080a00809a0f00492080e053e1e00024080003d08000611939590046d7a924004e080aa57006c30801485f198004621c87c00b408011c30279b48002ce2070006602c2340010080395b0007a4801e7740d8000e08001b700930480162ad9e000500807525001d00816e20cac40082080025f0097e081040b7fe802ca04006c046e142c58004c147270002c0b610c1000008801606c0fc0002080013d83d878807008033a30004988014080417b02d0808004dbdab8005a0782640036082a8750000a88006080164f1dedac802a0a4358000c080064902cee080380803ff1003650801808148a30001c0803c,
  0x166a84005203dc68008008193fd0002f881560800d8d0428e4801008016f9001f8c803c6ed9fc002a08000b3080064701f0e10086157e040018080d933007a2c802208002770cbd60800c093c0eb00001880080814e090001a8804c085c57f000060802a02bc1400860851c5300004080100800821c242a0802a06f9fc001e080184900879080420981de900000c80561c6660017208006ad004b8485b417fb6401f008264e5000564807a9eb6400010080107308b9e0803e4520cc00520803d73034680800c0872979000048807408014213347808016080b3c500098480740268b4000c08f78c00660804c0f000728806c08030cb08b5b0801c3ec89800020cc8e4008408013d517f834801c083d34f00021c802a7c0f20001e080087101233c800c080133727407480800803dcf00072481b4070c5c00140810aa500013c80780801c130b314c8022b3bd2800b408004bd0235208050082bb6b0001c080ca,
  0x80006108001b140f091003c0a5d60b00000880160800d130612248078080b47700335480201bd844001c08005f3080074b0040ed003208000671ba4e0804e080260f00245c813c08b08c00d8080a6cd000654838c44ccb400241ff72400b408424bd000224800a080031304e780801e08007c913b24c806c080cac300591c803c0800f0b67adb4802008003fd00971c805a0802c5907dc00803c031a48006cda891003660800cf1359894800c0800fd90015148022080ade7001368801a080026b0096d4805eb8096800060802b130026f48074080042d080058100454d00581bd3bc000608000c70db738801a104d340052baacb000080800065080008b1d380100520482dc00300800c6100a9ec80142c1f8c000c348214070e03d6a0005234b444000e54d5e0006a08012cd11090480300803a5b013494801a032098007679cd4c0048153a4400060806fe30011d08008080016f00bd208084461888001e,
  0x8017b915fe94800606efb800a4dbebf00190080139d022b30818c080025f029898809c10aa60001a854d64001e0802485007f30802a080177b000e2c802e0801e07001080803e08174d10007e48184080320900702c811c0e2a14001203f3e0001c0eb128005408004fd020dc08008080467b0338b0809608031090388c4805e3beab800180801163021b28809806f388001c7db53000540807b190055f8807a08023830016ac801803d8340084080025100814c80308c04dc00160800da3012cf08008081683b001e408052069564007a02691800468e98e400923bdc6801bc080094d014300819604853400b60802add00f5c8808a1ec66400221a499000120297fc00302768c402a8058d9c005e080137b0a1e80808c02e348028c080004308001190353d10026081a16b000b3c801c23cd3c004a600368000a080017b2dbcc4804a,
  0xbba4c001a3742a80010ba4ed8009608004fd0388ec801e080020908003fd02e4a1002a89d804000c01e45c006067eabc00360817cf30003a8802c282d30000c08112b7000a7880788b1348000a100001d7b9bac8002021f10003098c830003a3b14d4000202d7580076192b4c00b6080023b0280a08186080094f07042c81ae080015d080023905c7d901ee0800eb90106348420080017f20c07480040803e11001c8c8018080033b00cbf48056080ab5b004aa8802eaae8e4000cac869c006e725cf80058b9890800120a1fac002a0800b991287c080260852aed00007480367dd718000c84d1f00004021dc8001e080b70d0018cc80360804f85030240801a20384c00d63686a0006e029084015005ad4c00c42ca14400624745a801ec08004690092c0805e084ce2f000054800c0809c6500021c802a08002ef021888805a,
  0x80100f07a8308034080015b1280b8800e0801a2f059824809001cfb4004c3335ac01400ce26c002e08003550a2be8801e080003b05b98c801807089c001208007370a687880b00807aed007ce8838a05708c00c4080050b02097c81200806db100105c81220800481089638800408099ad0004808156d8b784005a08003d730096080da08019a9000cc480160802ccb0204c080606e02800032080139f23bc0c803c0807669000a6480720800bf517eac0800a080158f008a9c800e081c2250000b0802808007bb374940804210c08c0012080163d000fd8808c08be80003002fc60004668ee6c000c0953c4002008113390020fc807e15f2c002be0800e2124ceb485be039ea8000c230810000a852bdc001e0b71e000326ab32c000483352c0020080f305000dfc804008038e3001104805a0cb1000024080ebed001518801e080187708811c80123584e8001e,
  0x8001c919fa7c81641895140028081e1cd0000e4801e0211f8005c2a9fe000be08000fb017124839201e980001e030ca4004008000a3bb3a34800e66aa9800480800c5f001268802802caa8002c08001675293f0801008012bf01f290817a01f05c019208070e50069a8802c0c392000247586480022080957500026480485d2244012e06a9d80010acdce8008c08042610082d0804c2c8de80008080078d16bb68800a829d34002a080700f008a608080080384700f160806a086a3c00b46394ec01c20800293067fe0808c0805d13000338801830ce68000c0800265248800803051a5a00070081bc710000c08248502070003608202a500104c8198080045d0df44480fc3463c4004262dc380004081890500027080120800053080027704d88d0012275e680006080010d08d9548042081a9ab001c98800c08418cd00006080200801d9906a4208018,
  0x80e68d001144803608028d9000b8080306f6be00066142eac005a0779e0002e080137b09f204804a09435a3000010806a243dbc006c080033d925adc811c08a913f00001c80fc0800f0d009a1c811e0802c57059538800c321a80004e38511c003e083a9800760800071080010108f55d00620a704ab0000088130080085f0f7cc8836207f0640064080550d00348c80e0080022d1bbd5c801211e018002a080457f000a84803c06810400480803d370053bc8064081300f0000cc80540817ee1001d1c800e0801105006a0080300809e3b00172080cc043138001008001b7022218802acba45c0066080010d051618800608009356621b4815e080004908002bd11f801000a080112d0161ac805a029bf8000c844da000b00e9cc000242d1ef8001c08003775ae3408006080013d42f3fc829a080011b65a00080800800305088d00807608000ef2414f48002083cfc50000708006c56b1c007c14ec1400f0,
  0x370a0002a0fad740052108ac800c808357df0000f88024028870002208030df03765c82f4c5e91400442877dc0028088c44004a081495d000698801e100003d19fbbc80b21987c803f23c04c40052080487900891081c208005fb013fbc802618ad80000408f83ad000018801e1a4e7c001a0802803000938801e080095f0d6934801c08038d700045c806008002839f89c4800e08002bd57f988807c1d73c000324ea1a400c4080cf370086f48074080821f00258480ae0801433154790805a01cea4020e080011901bb4080081064f000280800de703762080380800469376250801095ed70000608002bd011e2c809e0807d770003288022082ad0100054c81be08000832d4bb880060801d4b00ab44809405cb7401a6080169f0e456883460804a0302e92c800c05484c004408000a708001f309b81d00422bdfd8002804d568007808012d1002f88809c08003f1068820801a,
  0x498ac0000a229ac4004e0935daf00003080140527f8001ea19a4400a6080017f401d60813208000e50800295013aad028807cb24008a05002801da0882a530000548074428eac0022146f880024128e500050080060733919080b401bd78006401b12000025477a4003a08007ebbf083880a40807e91012fa0803020854000de02627c0006080dcbd002a08801e0802033011f6c805814889c0032081a97500009880220801b2f0169d48074080694f00122c807e02db0000d00801505029fa081aa01b4d400140e42a4002e080b3e1000a98800e1c864c00d80827d790009a480369b2870013024a17004ec100009501ce18800603975c004a08cd1d5000068801eb945540048080026501030480040800fd100a434808421242400ea0a76b8001e0916bc001408005950214ac802408052a5003dcc80180df9cc0006,
  0x2780403542eded401b6080021d00ca20803617499c003202d8300034031c380044080071f00b8a0808a089bb91000064804e080067f00c130806008001a50de230806c25dfa80046080027700b42482761531e0001a080015b00c8e4802e0801ef70026d0801e11f8bc0008086d45300014c80123f16a00036080159b176384803a080028100ffc080980865f7100007080121b73fc006c2e21c4002215e0100044a0e578002a36d36c04de08001df07dc58802c033e2000120496b4003c8625ac002e080de290006a8801408006850061c080640b99b8000c0808a6d0001e08050080202d174bc0812a0f330c003e712cd0000c0a4138006c08006830b8600804015f78000ce08070c701723c8048080056504691c8046080e70d0004f880245c7480001e08110c500011480240392f400c8080a5d300022c802208098b90008588074,
  0x80588d02aa98802c081a995000e308034080019944fb08800e084794003c1a5bf400100819991000204818c080c9190003fc8120080062f003144819217ee180062139fb4006408023b10116c4810e0fb010000608016d3000e34803808e06bf000014804008004192e15d4800e08005c9a640d88018072238006c080059f055a50800c01bc98006614f25400280801da5004b9c801e080194900372080bc08027c100dfa881b6035a5c0030b6306c001e21a7e001564c60940144bc845400d808033c100323c807208127bb002d88804e0806d4f01789480a007725c004e0800529024ea080ae09d39ab00000c800601df88003c2c22c00144080008b1a0088802c931ba0000425f1880006b3a684001a0b4b3800420819f7b0021ac8030081627d000254803c2aa1e400161133700054080009d080014b03e4d9001a08061f100044c80be52f2d80102,
  0x8001cd024750807e0242640042080457f015090800808007ed03788080487a201002a6080939500ef8c809a0802b1300c870819208000c103b49c80420805701024c48800e726a7c000408058a900078c80380a7b4c00588d52ec00060981780002988f3c000453b1c40056b56e40004805e190000a13e45c00a808012b900855c806c0800a3105421c80060803161001128802c028e50003c96c95800fc0a6ea00264044888005846480800a408208c90007a086480b2310006008145df001990800a0802b3f003114802a0801fff014118802c0321100010080348b000c30803c0800377004218800e077084000a0408d8000e0810a830022f480108f97cc00242987f400444e62fc0010081ba3d00009c80b40817b3100054c80b00803ffd047504814202a51001aa0a956c003804cffc001c47b77c0006,
  0x180e74000a91b570001a080074f6ab63480b20800761a0db0880ea080946300f42c81b647407800020804db30015bc801201de7000180800a850043c08060080028110ae00807208014bd002b1c820e87a50000c8080017504e9d0801c081cab30001f8800c0800551039c60802c0807ded0063f880422a31f4003c080871f00094c803a0800665005178804208004bd01ddfc8014455c140060080064d08006f700413d01da65a41802ac08002dd072c20801e0800abd00235480ca08065ff001590800c0467280006080224b00195c803c0801003021294803c6c9bc40140102f8c00c008017cb00611c803c08004090d046c8034080070917e164802ab72e080036025b54000e080d6bd0064408024082ebdd0004a88010895cf800ae0804555001704800608005150582308030345ed00006049a9400d40801f9d002ecc830009a274011460d2d4004cb045dc00780800a8508c8d4804e,
  0xacdd0004a080d08500201480160800dc9003750807a08001df00d21c80061627100006081e33500014c80f6046a7800b216e654003202fbd0003c08bf773000038807c082e3b1000180800808005f3b0261080ae14c64402880808ce300657480341bd65c000603a4d00014080082937a668801e080004708000a339d2bd0046080037100456080b4259518004e08025e110ee9480380809e5f000d7c80a608001190ae060828208006ad0023c4818e0800e1d31f2408004082252b000b8880140809f89000c508010080011b08001a3055f5100500f5f50001e0ebb2c00a80803db50053a48010080438b0007ec8102037da000669da7b4001e0800c5b0acfc88026724964029230103801380800107080013714bff900600801eef0bcb6880381027e8001e0802a65054ddc801e08009f50033508018075160001008030370006c0802c3b3978003408044fb016f80813808005579e28f08344080006708000fb6a94790042,
  0x80092b3e033c803c0800515161f5c8036080fb930004f0800a08537bb0002c480247537bc002602336800520411cc02f6d87fa800548eec1000660802659046a24802e08001af1bbe08800e0802c81002a6480180c95b11000004802263fca800e408033f106f4508026be087c03c604b21800fa45618c002c2c7aac0052080085f00e9e8801408033d300dc008040080732b008580800608143c300099c80660944b150000188020048c5800120802807000674804206634000220800d13001a648020080080f187114802808003711071fc80300b7c2400ce4ec2b0008808000c702c52080742fb5980084080310900383080c4080065508eb7880fc3c807000fc0800df304e19880a8080023903022881c2080031326a69c805408047a50008dc80800275fc000c2cfb1c002e0642a800320ab20c00de08004d50040e880240801b31001de080fa020334025e,
  0x82008300060c8078080bb1f000234804e0350d00044080035f024478806c08007550887f0809a0aaed4012c03ccb402dc1eebbc00b4080020b1be064801e081564d00097880266865fc00120801d7500f6b8801608b97400b00813e8f0005d480242f4c04001208046b1001ba0800c077c7801260801a2303edec806608000e90b6f30809429c50802c0080405d01c148801211ba0c003606e3f8001008000c70227b8803c08008530488a0802c08023590088d880100800b11001d88801408010c1547f408036070e14037008267310002ac80120836adb0001b0809601af34004824e6940014080736101bd4c8010080824500495c80080f8bfc00180941cb300003480e48f1704000a0812f5b0000f080320575e4003003376402f2111738008c29357001960802d070006e480ea0b14b000300804787000a50802a08c40ab0000248008081a0e7000c44803c,
  0xaccb4002a081825f000488866a04c31400122e7070002608bd7f700002c80183ffb5c002e0eb3f8009c080009508000ad0496210018382fb0005608019a90180f48012c52d6000820803ae105bbfc8012080005906ce58807208006ad0cf714802c0812653003a9c802acce408002a02431c0006145dd800822800003772e0cc07e062118004a04e1e400840e04340018080033d01f444800608010930239b0801607d30400121b1020000e24c6dc001c080064d013f8c80140c9a0b300000480240801ead004274803c070214005e08018a7116f8887b00d4b98000e36886c0036580000281ea7cc00c08018d70067e8802205e5540012080086911e080802a0820a2500129c800e0801bd1002090815608006650dfda48016095f73d000018805c2a99800028031590009e080026500a09480463a13e8004408000d30235a0801817c450000a,
  0x6465a800080cb5d8003a08000bf080029508f0ad00121a9520007203222c001209f3a8003c922b60000c290688000208034370004b4808808001190ccd448026159838002860e088004824f888006c0800f7f0092108066778314000802dd24008208009c70055b0800202024c02463d2b000034080db25003498802c08010e718acc0801008006a30118e0802c0804511000bf8807c0c8670000c56afd8003008084230042a880440800eb1369890801c9d5258001e08021490055ec8018080033b0a2714800c0802b6d09d98c8012503970004e6203f40018455b5c004e081bded001998801e12ad3400960505e0003239611c004c3d194c003c6a905c002a080075506bf58801209b88e100000c80360808a4100694881340d106000644bcdc800bc0ecde0004006ed600030080128f112ec08062,
  0x2a108c00240817ff90005ac800e05be10000a02b3bc000e08016cf0025c0800c0800685004b08801008014752479f8804a08ba4401140800b1b0dd41481f814922404ae5d07800146089e3ab00001c8022487f500066080082906900c801222e24000560bafd4000461fa040006291c00002a0812fb300030c801208007ed004d28800ec256f40064080094308009850018e500060801ba7017f2880420800827dbbbd4801a0819d27000be0801e684dcc000c08015110052b48094222e640012080062f00f0c0803601f50c0050082b5670003dc801c08017bf05913c8078180001165142c804e0802185002eb08006037cec001e2fd8b8001408004ff00df008090c8e4600042059b4c0102081bae700017881ce080f8ef00153487080810e7f004094800408001010abbac803208011271099c0804073dc40005a389e8c00621dbac8003c0801f7b0025308004,
  0xa771a40006073fc80002080467b000df4801c080049d074e8c803e08040f701574083dc08013f9002508801808040a900256880120805227000b64805086da24003408041f902a414802640b5e00024117fc8002e137cf4006c080954b001c8c802a08045c702fd3080260fd894001c080119b0ca8b4806c33aac400140801cb7000c04802e0809acf00027080560c461c0034080edd900063c803e0802acd0122208004563328005c080fd970055a08022082c72b0003cc802c0ca48c0064437acc00c00805c4b023d84802c5f1d6c0078bdea04009a40c5000150a7b32003f80802e03000f50816c0801d4b0c46c8824c0804dcf00150080607e3fc00002136a8c001c08203b3001014802c05f4dc002a01a938003618808c000a08036bb06460880020801999000974801608014b7258c4880206adbe800e20800ddb00d58480a20801145000de08006,
  0x7c7fe4022001e234013a080103f002df8803a080045500a44c800e080010f27e7e8809c4845e0009a02523c009203e968000408001611407c0801208193a50014ac8026082697d000190806c0800c830285688318080a351007dc880a87bf338013211eaec000408d45c000c080139f0b5644806e08037ab000a2880acd64dc0000c0806863000738800632670c000e23e280001c0806cb30003d88074080502900f9a08016032ab4004e080058f006a3880e613d9440246084d08900014082c4045d78004003b1a800200806727001aa8806a080007f080020b086f4d0012196b000038128b90000408002691fe4c88074413e60005808004ff05511080480803bd7022e608018604a7000d418cf680004847c80007e1bd35c008a08900c50000308056053eac00403aee64001e3004380006080160900165c800608006830c87308036,
  0xeedc4001e08002a500840080b409d1b800320a430c00ee080033dbd6798816e08104bd00014480060801c2704ff50805ace8d7c000817fdd40066024a60003c0800161133978802808016e100433881c20802d3b0264fc81ac61573c010001b0b402a80800071079684804008748c00140800f0d3a265c802818c54c0006080739f001c68802c080efb30002f0802a2aed8c0046088e8ad000030804208005d1004344800c08bb8cb00006c8002080d6ed0082d080060c9d9c012c08002d706ea8c80ac0800b8d1089e48020080cae5001b7c80763bfbf80152080189d000c9480b2082004d0004e0813808013d502ffd083c2485a5c001208467dd000118803add2dc400360811461000888805a080ecad00123c801a10000834cb04080a008062dd0024008020080024b6eb540806c08002bd08005d100a3b900060db49c003608001eb2b1090801008ae7190000908060080006719b63080620802d4d04747480d8,
  0x842845000410801e5984cc0064080002908000e90c6ffd00480802e03001c14802408002c5011e44801e5d63d8003c08025cd00108087a4999c780006089874300003c80140962e4001e0801aad1345e8800c0c0e30008208018ad15f6fc803c0816c0f00105c805c04c7240012080164f0088e8800c0298c000120834d400520809c9d008238800e0800b29390d54804c023c7c00060801d890c7308803c080025f043bc0808a08112a500027c806808447f1000074813862227404b6080006b26b880835a0805bfd0003748004263c1c001208015f7000d20806c0800bb7022cf8802a0b5f2c004a080026b080028d02ab61002830c2700014080062b023e48801c08000df10ed5080960800151080055d01a4550014080051b0e212c80300db524001608022630038d08008080074f9f95c0800a084b487000384806c080011501f35c803c851a8400ae080326b000d80801e075744003208011ab001ee0801c0800017d9f0f88036,
  0x16d038019628d55c00ae0800bcb02f4f0800608001c125694480081797f4000a08106bd0017a0803808007c90098b0813008547000f008008e10a2450807e01bdd4005a080db550075c0800e08507770000d4802a33dc90003a080050900942c80140e74940064086dcf7000054800eb024b00064085b147000108805c36d570004e1be9a400062ba4e8002e0800a573ace0c81860801039018840800e0829d0700005c804802662400485299f4002808002934c167c806257337000220808df50013d483b008002951642e482c209baa80056080468d000cbc801c082acc700018c804a18383001aa1603cc002a0800989002eb88016204e7c00320807dfb000b0880100807a050008b8800e0816ac30025c480160805bc901fbf0801208ea0a30000248008036a4c001c08000fb01704c8002080032b05b54080580800c41044850802c5224b801cc3e44200008,
  0x800fa112c0bc80a6080009d64b42081fa08009057b908c80580801aad1ecfb4807a047a9800900801f01007588802e0803fe902b56c8056080030100cb2080221195bc001e418aa0004e080b2f900414c8044037a8c003c082e4c003c08222250005b48022080ace10003a8800809194800125ddaa400340801223006354804e080061741a690803c0801feb0017e8833206c57402b20783b00010069210001e0800815078e6480720221700018100000bd9aca080120805cc30087b480cc080094da08dec8038080166d003ee4800a0800133030de080ae050cac008a14667000fc080382100049880a419945000060ea2e400600803f8b002044801823c16400b208010f31a41b080145c9938016604a1b4004e08001af0a1c4080200800509006680802216554c008c0800e6b0c485c8046080026b17dbe880c805daa8001005395800126e50740236,
  0xa1a84011408001c90132cc80840800b2302becc80260813c0d001540803c09119c7000028807c14fa30001403cfe8000627e7dc00160800a63006c30804e08008531f4d848122080281302b9d081420d95cc0044c5e9dc009a27fdb000cc08001d300cb2880ec0800c255ef3a080d20805945023ddc80780807a2700bf8c8060373fac00729066f80190080136d1dbb78800805c4c800d00816a75000438800c24f3c0005c0e0ca800dc080002f0bac908068080003b06cc80807c19c9f8003808001af025fd8827c0806b8700986080a80f9310000a0801669000a448032080da0b0024888096080247f00f49480ac081177f000c24801208003b30800449008b51001a4cd4a400e80802fdd09504c80080802b31038d2c804c0f1d34004e080139f0032e8802404f8600014b97b78006409039000de08910c02c42c2dac01d608000b32ea240800c2ecd6800de,
  0xa69bf00080080017f023a5080762b680c00e6a8215800ea08008150020ec801e8f99c8001e0b39b400f60b76e0027c083519b0001a880a60800e8f0062ac802003a4ec004c08173110005f48006d3624800440800139056d7080581098c0005a087163f00012c801208189b3000378806e0800683003bd480ac0800419006cfc81101ed3e401d208007d305a510820a08000ef2d68c4801e0804283006ea08012080061f0032ac800e080c9af000e208012080019108cdac800c0b87203000004800c0aa59400060800af3012e808034174e2800380811933000148801008055a90048d8801263474c004895126400ea08003cb20220083540cb3b8002c083321700010080044e89b8006e0f648400d24bf3c8004c0886165000120801408035a100117881c20802ddf00210480cc0ba0c4001008049e5024ef480260800923ddb4f080b2080007f08000df02f72500bc0805b9701148c804c,
  0x83b86100019880320800b2920f26c802e026778002c0800053030280805a08001f7080079f008465002808000b305046c80429afd58000208024af0fc9bc8082069d5000240800641002598801e0801c19004bcc8014080033d008104804008c9aed00005480d2080300d0080a0836607e42c00263f6808005808026ad014da880fc08000ef327c6080660820e6100027c8006083f6fd00010880020c50bc001208006cd006260801620de4c04ce0804273000d988002082a34300022c800c59d244003c080b03f000b0c80062190f8002206329400147b3544003693ce6000780800e1d004550801e1e425c000c02a3dc004808001751cbc1480060800137080e40800c0bc8b80018081e7430000e88004080544100ea3080cca4fd7800660800fa3191c4c80c8082c941000be48126080358d017b70822c061bd800180805c89000e58802a0803209042c84801e08002a1007d28805c3d15a00028,
  0x813139000aa4807a080007106ef00806c0567b80016493284004e07ad6000c008001f31b6de080540808b130033d88012278b4400240800871003564801e0c03300014080387d0030f8802208006851c1d0c806e080e171000a8881380b22f8003608178f100073481860800469023920804008009f70182a080600d7a60004808018a7136f5081200819f001f80800161080028d01962102d0828240002a0800ceb065eec800608006df01d6a0800208032b300074c804e1282c00004967a28001e08004e13c93fc806899248c00780800f0b00736c802408002b303444480240804963000a6480960800fd9016d008078a0f370004e080006b056cb4805208017d5053610800e05b4cc00e43aa39c00b408089ff00487480e20802c570c2940801a08001190dae34804e0809da5000e308058c54540002c77c468022001bb28045202f55400a8530d4400243062b4006a,
  0x2ac8b4000a08005990092d080243065e800261267c4006c080025900b02c801230b140010832d790002e052c2c007208002232fa33080a209f9a8100000c801a0953f802ec08015412ecaa082840800c89069bf8800c338080007e080044900b0a4802808000fb080015b07335d001e0800dd305ce68800c080014b0a4ee08002029e240004080833f002ed4816e08105d90002e8802408032cb0020d0801e0809e510080ac80120800209080037303b071004296330c008c0801e070038e4801008381cd000474802c0803dbb0005fc804c0834e470000b4817c08069710010f4802203b5c800864916e4001821b9ec000a08004eb010a28802604dc9c005402e2bc00d2a7068000a8042550069c1fcda8000a455ab40026021fb8001cc649e000260806cb300483480160801e2f0695288014a61e40004eafc7b4009a0800da30a88708026080de97001e8c8058,
  0xc12b10008005beb000f028b25000c60911995000014801608029e904045880a808000fb0800191019399020a0800f53005484802a01bd200014080dac30008a88004080011b01221080201d6a5000520801b830016ec806201d038009604f5c4003008162550000ec82280879cc100010481440804df9003eb48012026b40001c080064d1312f880661401e4002638ae500174081645d000748834e0805d31001c9c80180808777000f2c806410000e501e93c80e40801091017cdc80260827ed70000e0803407a32800180256380006080015112f8f4803008028030065ac80426c9b580012028a940006080154903c3d8800661922400360807fcd004d708054080074f019b78801e0803feb003d4480200871e130001948006080002908000c716670101ea08012af00daac810e36ebb0000208ccb4000a080a9b1004e18800c1894e0001e080023906afd4803c080629b00171c806e0800407003af08036,
  0x800b7b058fd8803008004070143d88034bc21d00018080955700e52081a4174bb8005c08259c90000a0837c08003a100eb38803204c424004808002810175dc8072080009d080033d06ba71001e0c8f54002e12f16800a4080ebd50002f0802a08029e300849480121b69c800aed56cd4001608000a71bb9108018080025f258a80802a0802f2900fa14801806a76400060803b39015db0802608091db0005cc8130082619d00009c80b00802b6d002f3c8126080bc7700027881cc080ad650036008038080008b080088301ba91002e02a234000608002870679f8803019ab38008408000bf26034082a808003c77f7a10805e02b20c00262302b8001c0801b37063150804a022bf40208d845fc003253b378002e9540840018084717f0003e4807408001d317535480280801b65066f6c8012085568d00024080380801459000e508060080078d00325080347dcf8800d405b300007c02e878018c,
  0x8a610010c0e9178013208b6905000084812609b579b000018801425070004620a34bc01fc091f2c00cc1ac8ec002608002bd0053208066a1d284001e080156b063388800c0c25400018071ff00084080268303dfb88004080023901c800802408000494039688072afcb3c00240800bc303bfc480020730a8004e08000293424fc802235b54800600800199008d1880621e55f402b208954000880805a0d00c8d0817aabd8b404e8081f2cb000b5c802a02e658003c0800b1b039b20803408005f3726d68801208102830001a48068200000b4ef71c80120801ec702d0e0803a0800377085df4800c080615b01812c802016d944009608037df007df880400800371007de8800649b804001401d29c001e08182a5000448802206bb44005409aef5700000c801205ad9800180aced8001205520c008c0800eb90b996c8118081aa4d0012b4825a,
  0x81a1b90000c0800e08135fd0006ec806c28558c001e08010e7003e30808a029f3c000c61c9ac00460526980020081f9bd000098801e08001af080043f01f15d00280c79bc0020080041910f5d48018065aac00040801b911a496c8012229c5000140808acb002b48801608000f11083cc80a2080141b29a0a88068237bc800220800a99005b14805008005510da2f4800608005950502e880220804bd900651c804e0219a8002a4a1e940014080005982679c8046080006d02a2d0802a080f26900014482ae0800515008480838e1e120c0246433c3800aa0800869012f04807e0b0925d000008802a06872c000a0800779021de0810e0802755004c2c80320800a852f9860801e081d8730018ec80122405c0002202d954000205fe1800540804b0b0440f0802a0808ad70031c4800497b7a400360809df1004c3880720809c2f0038348042080015b2ba6a080560a5fec000408004ff008454803e,
  0x8001fd038e38838a07950c0038080269f00699480060803b11032258806c0800955022b808070020ee000320918ac00ac019efc003e08f2177000058801c0b769000ce0801e8f00077c800c0800257039b0c801809fddc00240848eb900008c804608163c90003488068080017b03a328833408000a708000e30270c100266935bc001e4b74c8002a08052190028c4806a0802a6b0103b0802608005db00901c80100817fb30001ec807808000a301b2348060030714005009923c00be23494800bc2a202002f204400400f6092bcc500003080f60803f5901ba5c804408331db000184801008018b9001614803208006b903cb08800c137900005a07ae7c000a08040450009d8800e083f0530000c480121efb98000c08009d900392080241f5dd800a00820bc1001608801e08161270000b4802a18d18800081a6c38007808007eb002eb880840cadc001d2a93a4c06ae,
  0x810fb5001360803008029ab009ac080160800e71001b6c80021644700010055e30000cdb1938001e0800815008b7480440813f07000484809c4f92c4001208012cd001648804e2ef874001e757e20001808092d500d150805a08096fb003b5480ee1b0de0008c08001cfa657b880700862495000138806e0d61bc001208035c30006988094080013312b10080e4540b88005408d5d000380800125011660804608005096d461c807827ec4c001808d56401680801d1b001f5c8192080152b08cb80855a080933b002ce480241438040046474f7800140801475002350801895ba20000608002c5007ef4800cd9a174001e08007cd00a0c0801e080077300970c8010080064100a7348024080337f000c848032080062f0030b881080919a80016086577900003c8020080ea19001084804208000a301c41880ac08004c70196e0803008016b506be80806608003d708a78c803e0800ad992d2088028,
  0x800ac107e21c803208010690158008094087adf7000168808008001dfb73ef883c0081067500042880040800b996da250801a04a944003406aeb400200800139028484810c0800dff0155f48140c6a3cc00b21559b8000602442c000e0800101022810808801e8400014272ff8004e0847c6f00047c8046080075708355080120800eb900b5a4806e0873b73000050801c0800d1309f738807e63d23c00d20801c09000a08801a0801997000dac81ea06bdf002c6080395b0093448048961f4c0046083d7b9000408802a05f004001a08008f500f8208016a65e94003e08070c7006f388030082051f00083880f65c29dc00f606a100016c9cc018007e85ab140018080035500bb5c81382239a40018224c4c002c56f3a4003c08248d10002d4805411ddc4002e0831b8900022881a008e08803e2045bc4000c69102c00c00800f17009c848026,
  0x8002695c35c0801e01fc6400a2080ca69002ec081020802a6b0085f4800a08001a30ad65881be0223fc0024080827b000544802809ef07700000c805408004d500c21c801ec22dd000020520e40016080076101500080209dbf40015c021a7800880800d0f08d73880488d6378000218047c01000806fd700147c8480d71a2c00300816d8d001854802a08002931a5d10802a0a6104001e0801b65000f6080c604dcc40014080e72f0046b4803035e36c0054065e84005a0801b9d00a9f08084080134507fb68802408022ed1212e0818a081d567001344829408f1477000054801e0802c590008588024080122b024720802c08001c1039488800618b3fc000a080e875002aa8802019f8b800480801025001cd88036196e7c00160804fa50300c08002080dbcd005f44801205c28800d240013c00ae080014b154a08804c04740000a4103fa8009408000f150e5308096,
  0x80eb090007bc80202b67bc000608003370709e880360802b3f003b3c82ee08007cf0152008366080144501ef5c8042088ca130000d0800408016c309388880140806c050099808042081e58300019c80280800bdd4008cc801e08001d3022410801a049d2400040807735000954803610000a7d798688020ba33e800a608001c90b7c3c800c08a3f9f00006c804809558c3000024828e25a658011a084ef0d0000b4809e1246a800040522000042c5472c008c0801127198f7480405d7b24003e43dbd8005809f8e65000018803c08002ef0b1840801e080e807000edc802028d71c007c02124c03740260bc006c11fbac001e203a5000643fa278005c080102b1854b080281659000014191de8002a36802c0010088a04005042575c0118a477d40036080221b027018808c08020ab02ced0800602f38c003c080568d00358480341868dc0032,
  0x5e53fc001a080074b090f10801806938000040855373000048801e08002330b9d6c802408004e100545481162e10d8021408006c58c286081080800175080018d016b31028e35967c00320802185005710800a08032f30044c48048534ccc001a09449fd000028800408024cb000e70804a0800fa10014a4800a070038002c080a3a50003d080a6080017f2ee27c802004fb8c00160800167c6a878800c0a8120000e08001a303400c8084080009708fad4820a080430700da388006155d94008e080093504ec008242097fb402160a58f00192081724001008006fb1abcec80965c8aa0001808b08ed000030807e080009d08003050dfc15004e08000b50753a880b4356c10003c08007130b74688066080321d000d5c800e080397d000df0800a094a7c000808005030283e480c41966740066080526d01e07881920800a1f03335480929aa53000d208018eb0b40ec805a280198002a0804b590017fc8028,
  0xb6b7280018686da800360806485003864803806524c000601a590001e0807be90001f48022080022d0800283007471002c087893500003881180800581045c4880aa0801ab1001f3c800c08002dd3e8bf4803c07d12c001e1baaa8000404212000aa3fc4ac0076084c609000420805c0800a8b002168818c08006834e6470802a02d70c001e080187d000940803408000890259c8815c0800923027c608092670b5c000c080c2d50012ac8300081b34700055c805e0a6bd80020219748004608011630f6c5480180be3a400906ff8ac009608003a10040e0806c0bbe1800cc0805f330003f08012144c3c001e5dd0b000260785b4005808022ed001b9c805ca9d74c006605c1500048080005305a40080040861d800540800dff0052508012080007f080013d09bc1d003c67e06c001e0a1bf8015e080299b01dd94804e3caa60002808000531a0af080f6,
  0x80065500c4e0801408034c90048f8801c0e6940002408002f508004c100a609004a08005cb7b0e5480400287f400ec08466690001e480d84ddc7401080801f8500d414804608000490b8140801e08018490098f4805608003f1391bf880f4025dd001c808000b502aa2083aa0c0de9300000480460800593009c00800c080003b0c7518800e077324000c080564b001784800a080214911562080301ed8c0000ea025d400a20800aab00bda0805808022e5010a70806e01dd2c00106955a4003c082ad7900009c800c08016930103ec800c034d9400de4263300008040f40004239d504007c0804e53002514803806cc44000a0801d39004140802a08c16eb00003c80e409d8fc00023462a000180811081000f70802e0c95040026080c031001208809008002a1017dc8815008328310005d881a85a2ec803c623d51c0156080015b02b980801e07b264003e06053800d0,
  0x20db600046081741d0000fc80184ca91c003c416fc400481c3be4002c41a3a4008a08440230001d0800c0800185ca5758821603d6c402460801acf002620801c08001fd007ed8804a0c305c000a080035f00c000803008000d30203a0808028dce0003408006070c028880660379bc012c0801b31002b148038502f34002e0ea528005a12d8e40086085325d0000388084080cf5f00028081f8057130000a0800a85042dd4807208000df0975d880a408089d1012130804c074268000c0800eef1b01208018064fb00038400000294e530c01c080095505a3188056080cb6300037c80460313b000da022f7c002e08001eb00c780826608018ad00803c8142831ff0011601e0ac001c564294002a080551b00409880260458bc00400ac3ec0140d3768400c40807f1300038480e0a750b40010080021d1a13b4808c080ce8f0006048046,
  0x1a7c4400460800745009c30801e962dfc002031e994005e0813e6500010880da080043f08e39c81fe5658c801f2080058f029194801602e038006008015370399a881040807db7000fb080100801f0f00399080365bbf24002a51f9f0005008009d970b2508046080011512b7cc800e0292280006423074004608005b3422610804442c448003c0727d001360802beb00422482e8044d9c0264084920100005482880a17dbf00000c801a0c2ae80042153784001c96f2ac004e08146990000f0800808043eb000ee0802a0565f4001208003730880488006080110500149c8024080089b0204a4800a080010dce9dc0801405a11800220800a6706687c80080801cb507409c800619efc8003c8f35c000160800233011a6c805c05be4c016608091db001770840a080d939006ddc80040800bfb00b76c801e0824cb30000d880480837d1d000168808c7115b00018,
  0xc499e000200800e5905daa0800608028c105ce7c80120800581048b30800a0804511030c54805c5443cc0030d0fc4c0004080b60900158480b6080247d0096b0810008001c91475d0820604e71c03b80805cc9007f4483ec0800af37771ac800404d70c00200805bf100ccec802a0213a000160704ac006c33339c004434333400220800f5908265080300801aff0672308002170c6c00040441fc009c0800bcf002f3480245e653c0008080267b005344804208011810023b080d069b3d000747b29080088086d18009208002f500f85c80700805c1d00275481d608028d5000818812c0804d0f02c590800608013d900ff5c802e080017f095478801a04be9c0034080092f0eb59c818803fb6c014a11beb800ae90f94c0040080064132b2b4803008016c3022ca48030051c240282080001d0a7f5881b803437800160ffb64000c08cd24002c,
  0x10000490bc86882e808005950b5668805a09264c012275b510001c0814e4300055880920655fc006a0800101526fe0803608880c009808132e90003ac819e1c28c800ea42bb540196080149f000ee88006578b2c0080080762d006fac80220736380026080100314210c804e180000b2a7610804808000710d4f80808208002cf04c3ec802c02e87c002408012b302cd1c80760813af50001b0807a08007f705279c802a08003ad5cb46880c6cdd78c0012081d65d000ba880be08000ad021d14801e08052930015c082aea77bbc001c081ca8d00033c801293bfe800140805dd300352080460801da70134ac802008387b500004480100803b9b044394802a080064d053520847608195a30000ac804e036998001608020b10090b4816e080183516df7080c02b0890000e648484000608001fd262118805421c7c00010c6a02000120801c13001b548054080eb5b002fdc8032051a300028,
  0x1bfbc005a114d10000c044e4800760800fb3004fec8050080411100b32480b491984400660ade7800520801e130011dc802c08036ad00725c80ca0801231001428800e33406c001208001b71f8968800a38882400241f2fb4007e5f6cd00180175470002c080061104ab5880a00806ef300f55880240646b002ae026fcc037e068e58006408035bf0700b0802c0802291013c88801c55faa000021bbf9c008a080040fd340788048082b38019808079f700557880160ed2f40012161e08000c08001af0253e080446b3488002a08091c10003c4803c13cb7c00120800b291fd5d8803408000891de2c0809c2a41e800e008008271cc9b8806a08d594002a0a6fe0008c080298f0c54b88016080018505ced480080803af30664cc803a080ab0b001e48803808b01b50000588060080006d08001a3270bc9007c01b750005a02de340132,
  0x80032b02f4908068080040900526080040800a973f87d8816e057474000808001a50f12c480063f482000360802b6f00151c80108f652c0096c4f96800660818e870000b4801e081542b0001e0811052e740064c08002dd059bf8808608000c10fe99c80d808165b5000314801e080006d080022d069d91003c4bf15800185b9418004c5bcbf00032080ff5b000e54803a0916e5b0000188008080c4a50090888030242c980078080031d008c48809a09ea49b00000c80480a0669f00000c80300800c1100a43480240802969003c6c8048080026b0f594c80d29913f800260800bc30a1a3480180825c63000ea4802e0800e871e9cc0800608004c101fecc804e6427f800420781bc0020080131902af1c804e07ef380040080170f03b02885a8085202d000208809408003b90129c0808408037c9000438806c01c0e0004201edec006204f5c800dc08c041500006080120800097080017502e4dd002009045ab00001c806c,
  0xafb0c001e080094f06b2e0806008000470ab720802a080166d00285c802608003c708750080220811f890002ac80ea8d784805c00800089ce268882f80805a850171d8806c080026944a120803623be540032052430001c06f3d8004458dcf0000c0802239032528801c1529400032080a4ff00460480160804c61017430800c0803c530059288032082349b0005fc80100800b5704bdec80380800a6101c924803c080215b000a6c80104812b4000c08047a500e06480261685c8002a08167cb002dac804808a710500001c801e08006f1018e7880460800bfb014f7c801a0c1ef8010c08003f1007d7080d401f1f8004e081363300176c85be062210000c080065307a69880160e9c1c001e080093509651080240b1f78000e02e76c00065c9d80004c08000e906ade8809c080043f00555080ae080127901da0c803c10000252bd814803c080c3a7005c3480600776640002d2c8600058,
  0x5c5b4800a808005277e250880f207687c01f802a2b402880804789021ae4804c040f1400240825fbd0006e4801a08001fd498b808004080dc7b0039d8801e026e5c0024080991f00030c808a1dd5a0002c1f4ba800b40806efb0003a080120a0334001c085464f0002f480561829f8002e035afc008608001c104f9908030080121d0538d0800a084075d00006c801e081d6ed00180080260806593000604803a5a9b40004a88244c02bc0808f9f000b1c85a80800b9347246c800c05110c001c080860900fce4806218ae50007e082da0900056c8024aaa1040174038c9c0010097fbc00480f549c00020801ce10029b0800a080571300063c803807882c002e2cf430000e08003a909affc801001d76c0068080055d01cd44806a2717100038080061f09de4080460825d3500029480321aa6d000341a07a8005c08dead9000010800a,
  0x9c1a34003c0800a49240c3c80fc18f54c00cc0801bbf17619c805408009fd4f8e4c807208206d10000c08060080116941c100811434d358004a6aa1ac00100c50ac003808f815f000014800a0800049051ae08008080f0f70043f080160c62dc002608004bd099a18809609f90400900800a39ccb804801c08006a3617844810208004430042308132153a5c00920820e8500084880e408001150a88c0841265ccdc006832979400ba208f2801d808010c1002868801e080f23b000594809202f6780004081f609000e408042022284001846b1ec007416aadc00280647ac000c0801915000bf480623d5cc8002402f810005a082a02500040480be080063d3ba480808c0809d31004af8820803b868000e0802e79092b54800cd3c8f400120395000028080c3b50008d0807eaf4a54006808021c70302bc8042080001f07826080040800e4b0e1d388048,
  0x5c229800400800bc3ab3cd880061250640024080006d08fdcc8014080850900213480ae1e1ab0009a037f5c046208005d50f5118811c08002f92e6280804c0802173001c988054080114500fe40804e05022c005a090c0b500003080d20803a67000b1c811a0235f80038197f08001e1a21ec008a0408980022080db1700018c801414d40c006464b63c0006053a78005618f244001812308c0004368f34003808003470e1b5c800c080475d000974801e0453d000fa564d5c00da0802e0d054b1882fa14a80c0282097febb00001080940800b5706df38806808000ef12e938800a080149922c80c801e0800409013518803011d4c8003208044090152bc80520800301038520805408002d7251268800208005db01309c803a0805117019e00808c0800a810026a881320804c55000bec81fe0800773289658802e080031330ef1c805abca318000208378230000448010,
  0x105b7c000c08000e9c57eac8036087264d000150804a1b56b40118083d6550001d4815edbc6700006045df4009a0831d770008108086c3502401860801021001b98849c08018eb264ea080301000005b20d4080140885af900002880360805b4b000ee4802408001f3126d1c801c5ac444000e77fb3000a20856f4b00004c80460817185000240801e0c48b4004208006c50c468080121c60bc003202fba80004863910001ea0e21c001408003d701a8fc801608002830bc9a080120843253000114807a08066cd01e908805e080df670006b48024cb2d940042080006d0fdd408084080023b080033d01408902464075d4019a1fb178026808031d501ee8881f408084a900064080d20872f4f0000dc8018081d1fd000fac801e08486190001d0805e18966c001a0800d0f00394080900804dfb03d120801608000618b0bb4801408001b708001fd02194500640800883025cec808c03d84c0016035f40005c,
  0x800161031c4c807078d52401460847f2f0000a08036081ab01001e1c80220800cf700369080140808ba90004a8807c0279f00056266914005e08002772cc5c8827e092eb4028e0a7bd0003608018b92730a4806408001d3027c24806677097000266903a4000a080019100fb108006088dfb500002480360800623004068808608002e3005a94803c0809373000214801e08036bb000598803c0803ca7001fc080de080094d004ef4804608004cf330b288042080150b006aa4808408002cf01a4e48012080006b080007f0263b9003cdc61d000480800dc90c324080260439cc005a0800f0d00154081f802a4f0051c01f9d8004608125e700060c80802ebea4000409aaf4001a4f2b30001c080076d5d778880020925c83000014800a0205800066080015108002d7046bfd0044033824004608004ff00aaa0802606a3fc00e822bd5c000e080d1590002988022080a5e30002ac805c4e9ae4001c,
  0x40109800825674740060080019100bb44800837f844002a08ba86300005080fc080335f066ce8802a0810edd0013dc801e15fa78001e0800b930013e4801208076f1003898806c080015d08001d30118f1000cd9d698000a08013af031cd4802a0e9910000e080204d00102480420a6956d00001080047de96800061161e4004408000493d4e5480a826710400f4080003d24167481c80800059044304802c068f2c000a1d91c0000608005cb0ef5ec806e035b88000475ad70003201b44c001e177df000180800503982000806408718910000a88014060070000c141068002a2e813401369417a8019a046b7403047a27dc006061209c00f008001f3064794805a080047f005988808408009490121e080d408003fd00fe48803c0801d2300098080240868a800d201a5f40016023e68000806b46800480801c45001618801e,
  0x2b7938000c0801f1b010640804e09b9ac3000014808e62b24802a00a63c800540800713130fe08068081216d0000d0807e08069bb0010fc802419b6f4001e85e6d0003608005a7006c2c811e027eb801820800fe902bda48144081422500031c8088080beb700092480080821ae500029c800a3cb8680066080022300ec04805a6bd7080012080016100d8848018092ed4008c04fb9402d008081c700666480c08e58cc00c608001fdc18f1080340802a73095988802408001e708002e7007da1000808036e901e6108006abd384005806798c00305d30cc001e0800bb718cf1880fe08048970004948040080103d02bddc803e0b0cc0039a6f8eec01b0080868700653480cc2ba3640048b00964020a0800283532590815cd2ceb800020801d95011dec800c3d631c007e080025903fb60800413c818001a0800ceb174724800c0800af31472cc8042083a3c30005d880d8,
  0x801e2b003738807411693001800800cb3001a50837e0278d400040802a4f01a64c804804130400428b80a800360803899001f4480140815f6700185c801294a6c000c427aae8006e08d184000a085d58002c01e4d0001208259870003ac802808029c30146f4806882bba4004201ee380004080398b0065a080120a695c00300800427d80a2c800c07ed5c00140800c61001a6c85160801e8f0bc290818040337001b4347568002c080b52d0030b080040d14a800485ae478006207def4011e0f1c08000c03ad400032034cc40058080582b00039c800e02f8d0001c082d5e9000348800c0801837000cc0800c1ba368008c0803c290191b0803c08019b1002c68804608505f10000fc806208006bb0056d880100748c8005c08000c50800125019a510058080022302d9c08068080215f0020f08094080095f024b5881b002b6c80008,
  0x487aac002008009e3001e8c80404569e4002408018c70bf2d48002092a88005205dbac002cc07724006608096d300aff0803408093e50071888012026f3400149bb5f400ee080009702d0c08018351f9000420305c401321644d8001808009a9012ca8807406a2d000060800281006c5c808407cbd402260800f29493470826c0800d1f07f7f8801c033360002a2ec614001a01afc80034024810006c2b82280068080017f3b8bb88196080477d00f84c81c40441c400ee6f4308001a14ea4400220211800020080bb9100a640801c5a616800060cb43c002408000490c7a4c80120800c3106b790800227338c0012066518002ec1b924002c1bf964002a0801a9307e5e08004c4b13800181d60e8009c104a900038175e80007c0801a2f00334881763229dc01d2,
  0x80a59700836c806c080177b0015c4801e08260a1000238800c08040f9046850800a01d52c001e080da15000c608024118fc800f8131c680048080022da22498802a911d2c00b2080009708002511474e1020c357b3800d6080064d081f6c800e08006df00328080940803379000ca88122081ecaf00008c837e5e84580028080280300b4d880e608007eb0b191c800a7a554800080800251810748804c02f640006e52c6ac003c08066f5024ddc8136081773b000180805c08000970800985018bc900162d5e5c001a846008002419a6200004080015d03a1e880921a59cc001c083496100027c801208001b1884898803e08f93b500002c8016102b7000da08d70400b20805999021d68812608008f5129624836e0fb7d0034e22546c00346193ec00140800d010a4f248034080017b00ef34803e080092f4eb4e0805acf7354014e08007eb05fdf080240454f8001408008a502fde0805e,
  0x1022a0005408009071c4c28809e0801efd005f9c80060715d001180d1340036208055b700d09480b40842a1f00005c80280801b9100876c8074087617d00008c80300809581000b3c80520800eb72582588030a171c801f808047fb0020b8829648c9040004255e64000e080048b7c34c880060800be101b0ec801e075d10006a08000ad080072701c8e5003c049efc000e08042230110d8803408004d507cce0802a080d9d3006bac809e080031331e89080180800065026c208030028c00005a069274002408457430000ec80160801087000d9880180aa388004a058c54001808fdd4003c483994004e4d8730005a88285401cc160e5402702e206c04f20800d690693c0800228f70c001608005ab0b2950800e08325c90001dc808208006c535dd50805a02b3ec000e025ba000300314c0001208005c903815c80043b343c00567224f80006,
  0x1532700036093f393000024800e08001d308002570092a9003c080148d0031d0801c080014b05b9c8802a2691b4001a083311b0000d0804c08008db37a3b8800e0825949000994802e08002e3080032900f42100180598500006082943100036c8044080080f009274809c0325cc004654712800020800727015ff480401ecaa400146cfca4001e7d3830001c04924800200800f0d0010e8801814ba98000a080e43b00035481500811f33003ef48042080080507fcb0808008002ab009370809a080895700decc8014080c827002a148006336bd8003c8926d000160801b2f074f7c801810e53401a0592a5402dc080e1970052fc822c186ef400243890ac02f6031d50002a08222a30001ac8024088d740004080017f01d09480800801f91002da4804c1fd274000c666ffc0062227cc800248d3490000404b2e8000c081198d0000f080482a39c00030,
  0x445240052080172700b2e08024080aa1500016880480801d71001bd88030063498002a77fbbc01b81dacbc008842ac14002c026f9c000a08011ef005ad880480800ddb0015a880ae0ab2ef900000c822804c89c02840804291000ee481081848ec0016080163905d40880680885eb500005880e408002410088f08012080f7e700058c803a0801a93005c28802408017a500ce10807408000e902cb28801e92ae3c002208005d101e1f8801a671a74001608045110003d88078ce5db8009829c6c8004e0800b510e8ed480462759a000080e80d0002201d1e4000e02aa70004c613158003c08000d313dca0805a08079cf001ee48008dd314c00120804fa90101a880460314ac002a0800da361f90880240b0070002c9cb308026a44adcc001602b398076205bc4400080801253006d248072084a00001c0bee78000c,
  0x80013d2118fc801a3296000034091748700001880c8080503f001d18808823d288002c369ce0007e1224f4000408008db001b248056ad81f001a40879280180080792b000c98805808000a708001cd0ac789001204766400b4080658d01df9482120801aab00398880ca081ad3b001e3c82a008009430498b4800608000f10207a88002080025788e104803c08003c7091f64805228e7f8000c0801d69041df0801e080147100612c8056080409100084880720802e0d01efec802208000b308001c116302100320b7fc4005255b3d8006c0802f0900a2c0800c030f4800200802807000628800c08239ef000070807e080006b0871cc803608115b10035a880588f91a8021829cdf801e662ffec03060800e71004bd08088044a6000e008000679d39a080a208007db09af4c805808016b50dd4cc80723cd8d8001244262c001418608c001e0800a6325cd80808e1cf8fc001a0840f7f0000708036,
  0x2eecb400b408179e10002c4801a0cc6f8002803295800322eb4b4004208067cd000df0804e080ca25000184800a08001df0a3800804e14f9c4001e0801871005d488080286708015608332bd0005b4817a08001bb080033500b30900e81cb858026a024024000c080007f08000c103d3ed005c080a31f005fbc808e01c0380090197ec8016a06b2240036080009714cf38805e05ea1c002038caac00300b7e11f0000048036093010000c0f5918006408005bf2d1470805406ba4800560bbcfad000004801826507c005208022250009d880545f7ea000c80805e1302929080060802e370b61d480d6042d080036129f9c01440802b1301245c80c80ef0cc000608000470449d8801008001b100e2c8800e82b86c026e08007c900af50817c0ec6a800400bec3800680a389f1000008800c0836a2500005080280800101080010d025f8100a45003780082,
  0x80dc9f001148801c08000e908003e505aa51002c0814a8000a0802ea500255c801a0370f0001640965c000208006f119300080940869fc50000a880426d52ac007e08006a30060a8800e081bceb0001ac804208014b70026a8851c4461800292080110505de9480120830f7d0006788066080358f03e79c802a080002508fbc8802a1ead1c0024080085f1913c480ae080003d25cc2080900810cb7000900803e083345b00044c8016080079fbe9fc88026080013302849c801c561e94005a080e749006de0800e080b0e100a6c4801c08001072f810480540a4003500000c804408009a300bb648030266254002a1a79b8006a0f51e4003e171b7800dc080103f1e4920804a0800ef900178c809c08f354001801d324010008006558009948188751f7c02c808009e32fc1fc806201b8800010082533d000060825407d0680012140ee40016917928003801c4a8010ed3a37400ac,
  0x5e6130004c0531d800082c2ac8003649dcbc003402786400ec080a58b00017c807c0e8ac40314081ff0d0005a4802e0801ae3000ba0801e08077810002ac801e080084101a4a88074283cc0001c20d0d800327d7e84006a48f1b000385bb3e001780800107353310800c02e3f8002042075800be05d2ac022e084dec10000c08080080135d0f8d4080840d841800120801391009efc8046084db51000078800e080045d6ba694805a0b373801b666377c03b808012b9010b248018080009506ab5480020803d9d001ec8800a080748901818c800c0806253000324803815dc9400b40800469014714801608052eb00052880020477c4003008016bd006824802802c93400303b28cc001a2025d000a008000d30a845081c80802f5100c4e0811601de3c01181efbac001a9e96f000b2080017b02ab1c8026098260000c,
  0x1fc04004e0803841022060803439ec88001205a6cc000c08dabc00146efb6c0024574c6400720815133001fa88046080517100b7e480ec080044f00d74480c4080262903534c81ca080151f047848802e025ca400ce08089fb00e3f0803008f928d00001081b60800e9500114480b2080664700c540801a087de990000448010d439c400200bc974013ea8e7b0028e08008bf007da4806a080015b0387c0804e080963b00b73c806009c313900000c801808082250042b4802a0800c5b06e0a0803c08cc9b5000078800c0801da70081f0801208033eb00ba54801e8f70f000bc06d4c8009c3c964001c00800067080014b0e4b41000c094083700001880680800527005df8808e0805d5b002f1c800c77d8f400260823a71000118802a08914ef00001c80060804d83001948802e049dac02a82ba1f400a60800e6b005a008032080dde900042480226b5218006008005e709ce288072084cdb70001748122,
  0x8001f30d0674800c0840f2d0000fc81340800a8b26986480220800db70335d080500ce890003c08280fd0000e880220808b5d001c7480860817279000178802a082920100007c802408002c500e2f48004059b740006080029301966880687bc6c8006c023e3000ee08048e504833c820004830403d208003970aa6908216312d3c009a08002cf00711080140aa3d800a2238cb4007882a88400280e9ebc00304d93f40048080ef9500012c80201e42ac000a080653f000240800808027c1031e70801c080010d023ce880480802b99095da880020801cf30cd27c8010080102b004a648014080144500dcc4807008003df02cc0480ae0802cdb08eaa080f004ed8000a40321e800e2098e7402e20812ddf0003f08084079ed80254080001d08000c5724c010012080006508000b3067cf50084c3cdb400825e353000e408016bd01af8880326684d4000c081bb0900017c80401019ac0008,
  0x8003a93c40a88046080058f0217a4801a0800409062498808208001f700c9b4805008004070174348066080547101a888801c080c27b008640801a0805bb1003d1c803c08001d306a4cc800a047d0000323943ac00d208264a900024880f0067298004e13ace4002e080da5f0004208024057a3800300800115018e8880a20948fc005008e4aab00001c809002afc40034080663b008b74803601d460003801bfd000e83956a0012e08002e301ec14819608006c53062b880c2080353b0092ec81f8241afc001608063770008e88084080024101af7080d208003f5654e1c80060800d8700318080247c46b800b4080366d0014d0818c080269f00ceb8800208021f50029bc804208024df002510800611a30400ae0814ea300035880403e31780044080a39f0067c0817e0825f51000354836c08005c984963c808c09e504004808039cd00503c80460800a97026868800808006d90edd588024020d2000a6,
  0x55cd400060a4220007e080ae9b0001748012080238f003300803008000971eae60805c08092f3009c388046081ec9b0006b4801208003b9055938800e08074150003bc80760931e9f00003080b4080093554cac88012081077d00012c802a080045d028ad0800cc2f118001e0801bc502679c834821e2bc01d60800ce301624080e2080055110d5ec800e0861cd50000e080100558c0000e08085d500b24c80120803bd1004a80804608001370154748012080675b0002d0806602037c00420800ed50040808018080025f017130802610000894222dc8064ad889c01ca08004e11621d880de020e5400fc0802c170014848120080258d000adc816605aaf8004808000470360d8804a6a6f5400421133c000580804ffd025230800c96dae8002a0800c5b011484801e047c280042084a4f500006c801e0806a070044b8800c08010930528f0800c080a3e10011b8801e01dfdc0020908a4c0100d59fe4052a,
  0x63e20c001eb9e8a000160e9d3c00140808893001ed48006080002508000d30a0b41001c0800265142bd8802c0801b59000ad0803c01de28028870d0780288103bf802c815cb8800da0800fe9000eb4804201dbd0001c080040f0070c880060802f4d0006fc800c08001390fbacc8012080028701371080ae08014991d6694808c0800cb90018a4806c0806f7900024480dc6c9f6c0078936624000801a5dc0006a0a740003c1ffbe800460a344c300000c801e281880003008322d9000060808a032c94011a0802ccf0176e8802635e2ec01540861f150000b481ca0807e71001570823a0a7b5401264537d0000a0830fbf00006c8008080009702cbdc807c08013431d841c803c46037400540801d2304eccc806e080a243000a4880101d99e8002602350c00a8070b340054d9bb540198051ea4004c68b32c008c0804e85001a9c8004,
  0xc46f4021c0a99e4046e080df37001be8801003148800300801ce100475880321a2b940016536478001e082f9d500018c8018325a0400ae0800c771f9d40804206f36c003e080040708004e1004c410138049c7000c60800b9b02b8f4803c080d5b500026c800a080052901ee888036080709101e8048038080151f01205c807001ca7c003c0800f95085524801e12f888000c0801faf00093080720802d490030b4803204578800240802063001a20806a0ae7a4003e17b2700016080006b080008b28b6fd00b402229c004e029be002be4f695c02e2080bee50008a0801a0423f400361727c00064080003d3fa4b8805a080e58b00123c80bc0800f0d01a98c8012084e853000128805208000fb021bc480d4040d5c007015567c011c083916d0002d480160b164801227df12c001c0800bfb29d15c806608002f50f1950803e0801d390794e4801619f3380026,
  0x80307901c1f080480911200018084d68f000110803c0803c5b018fb8801608005f31fbe048054266e2c006808e09d500004c80040805e0d0004bc804e3c31b0000c7dc748001a08069a301af0c800c2e142c00400800ae5004c448006179d00006e04f4d4004605e3f8005a08003131ba134804e08002090ed018802a080299b000f3c8026040598009008002950065f887aaab67040030062d14002a08002dd00e780803603937c005448bbb400b2031a88002a06cedc001408008ef02bc048046441300003014da20003002fdc000380408b0008808000dfa170c0800c08005d1061c0880024f16b400120800455003880802e080478900507c805c08034450019b480848a169400be08003d7013278805a03bdb40008b6cca4001c0800067041d9c803e676c90000a0801d9f1bd01480a22b5d98009e085637d00008c8018,
  0x80220f150198803e0805f6500534480400814a2b001b848036086fd37000030813e2ad08c000e0814d730025b8800608007cd0067fc802875c45c0032080100f15b28880282532a8000818870800780b83b802b60802089000aec81400831d40016046a70000608052a502ed4c80900810d9300357c800605638800140716b0001c08052bb01ffc8836c08081b3001980813201ca3400021947f800123c81c4004e08005e70528e880240800ac100ab508072091e54700001c804808c12d3000014805208003c700d7e88012b70f0c00143ba95c012c080463d00788c801608009430957d880301430e80036080012502a39c8320c4379c001201c168006c08044db050320801208028d502386480160802a1300d890804408009490025e88064022c8000f27fd44c017a0801aad002068800a08007570983ac835410edd4000808554b900018480340800c8308c0dc8002,
  0x3534800100c7a88006e0805d550003348048036d3c001e1ef6a0002e080061107ad8480420800aab03b64080120803bb900123c80140849ebb0000ec80a233e51000d811198005d012202000540810f19000188802e07dd240006039e70001408017cb00564880100800a8500afc8802c081e2650002f080586ab180002a238e9c001e0802beb0079b0801e08000c1080035b0141e5000e170018004c029a00000e08058f9021cc48004208254003c080009d08000ad0c88bd018e0800425137ab880b2038e7400504f6c3c001608001c9087168804e08018d9026bd4805004b7c4006608034810029908160080065b0026d081c220cd24006c080001108000473a28ad015e035a98015408003b30112b0801e296d3c007a0800b1b001e20800c0800277008068800a2c9c4c0062083c815000530807e08001c102591c807208188c50000d0810208000531dca7c819208001250800427037e090028,
  0x105e0c04ec08005770e1b74817e080004f08b6508032080071f0020e4801c0805f63004d6480a2a180b0003608007c900546c8014081b6cb0001ac801207ec08004c0800e09012cc0803c080edd9000af8802c7ca690005215456c00ba07d4d8023a08020e704bb7c80140803661000c1c8072031bf8001808007cd1356f88022081164100483c80420b0a60002045b960001608003130071dc86f2080431f006b308048097a000010082caad00012080560806b390085dc801808161210002fc8016049458002051c4d8006008000d301f4d88010086be150000a88014082027b00029080040783a8001e0903fc00780800b5700474c8104058114001e04c1d80028080048b17548880c0080025101d9e88054089025f0000608042080063d02358c824c081854d00153c8330080024b6b783480060800a6703e6e8802c0802ce30082c080280800097024b108050080351d001df0809009a62e10000108024,
  0x967ff500001c8048080507700e354812a080042700408080380c5950007c08042430003d8836e2462ec00de041f8000460801f390019d4803e3823e80036080095901f3cc816208014bd1586a881d2130bfc00861dd598002a04e44c00b4080024b200764805e08649e5000060803808024d705b61080100802969000690801808000d3070aa08006080003d06f7d4801ed57ed8004808002cf02fc58815c080030100a05081b80804f8100122081b608008ef002ac480220800bf57428308096080386f01ce848024021a2c00920802db3000548806c0761c00010080001d080033b0b1ae1002a0800af113c55480140bc8f402f208019b10627c08042ab17c4002c0803307000b84803c040e1c0018bff8dc007808000d301110480040811fa50006e4804201c7400054127ab8001e08a206b000024801208000651311188072082fb3d00017480260c97b80106088175b000024805046240c00cc,
  0x80051b01dd2480060800d3f0025e080060808243008934801a080b9f900b0e0801803c490001262d97c01f608007d304c9e083f0080010103a68082fad91bd4001a080edd7000488805a080377f02af44804e0308f80052086f7030000b4800808007ed118c4c8016220f38002c052330001c1522080024080041901c77080480495c000120800bcf08817c803c022404004a0800095080015d4ff55100c03ef9b00012080a22f005bc4800602216000160800bdd13d90480f00800511080052900b00500a4023cb400c60800397770e0080c40262f800de9f81fc006e03e62002be2090d402ce0803c6b000438806c08137510001b080f03483f000de0806df70013ec802c0808a490005cc803a083e1a900019880200a1399d00000880240253000082080120d0521ac800c0805917005ea4806e045008003001d5d8006cb7d990001008008ef004b90801402f1f80012,
  0x6393c00a8cc414c002c080139d000bec81da0822e3b000110807208ecf4001c080856300b96480180830dc00500800d1f058b8c8054075dcc00520801307089d7881c2080009708001bb249475000e0800dbd033e188022928b540024080020b00746480620e1b78003408000c1016860801e09464d100000c80087a4604000c080b10500656c803c08002a1161f54801208002cf007d6080a60b0994008c01b46c016002c5ec00c001c3d4007e288b40048e0803e65001364803008f75c003008045d900b8c480041fe6e400ae080032986430080240800935002f88805a09f174003808005772da0648108539d4c00c608a03b700008880580800061093af880020816c99001904800a243b70001a0800dc9726184806a6436f800b408019fd00bc40802c4f773800a2c742dc003c08002a51063b4805e0801e250760b080060fb96400620c3ca0009a,
  0x80004728f27880440afaf0003008006c5004fd0800a0841b8500006c807803fb340024437f1c000e0803121072e18809c0800cbb2301d0817a0cb988d000004822e0352a002e6080008308002d70ebac500240c459c000e0a2d7000a8037be0004e3710e400280e26ec000c0801c4f0c833480120800a7f020118807808000c709334881dc0db0d000ba080109d07e2fc801609d590003c080094f0069488012080509f009dbc8084080072710a1b4803808032350068bc802896ed9c006608006231a7480800ca69d58003c08003fbd0a8b080082d4420005401aee800d203ad1400b2102c30002a0806d4f0083c480142b687401ea080e35700072080f00800a853f15008044134e78001c080002908001251647c1003003b8200032749534008e0800053223260803e0325240222a5b1a0023e081d6470002648062668d20005208013431d81648078,
  0x802e37002df080a408122ad000518807608073df0062dc831401c1740094081da050000fc80741c308400067104580022033864002444db9400480836467000624817001cb74001613ce9000260801369065b6c80044b45e400186a4ebc002a08006a1018768815861a1b800360a69c400be0e2d40001448260800101bbd480044080a2a900653080e2080efe100525c819403094c01421936800144024228010a080267b011c0c806c8ab1ac001c1c6164000812b0cc004812122c004608000ad15e208805c08b309500007080c00911f00112080356f00bfdc82de080006d080008b80c6310016cdf0a400a8085170d0000e480080802ff5002fbc80706c7ca4001a08002650db410802e08003a10115ec801a2e0720023430f6c8013e0800329953644803a54b5c800201ec358001608035710005c48012,
  0xce6f40003824c89000e40801bd1008168806a0dc92c003006acbc01be0800151064e28802202ba1c0008080118300664480280801f49037d34803008004fd071cac803602590800080800be900561880f408013f303f6308008080280d018be0808408037c907d4f8800a030f5400140288a402560802af10035d0808a087579300003c82ee080001f0d5c0080c20e1e5c0112035aa8002408001bbcab0f08014743108003011ce58008a080007f08000a3029c5d0034080191b0079d4806216a28801ba083c7c001402a394002a08001b1010c58804008014b1005fb8800c080007108008ad025441003202ea5400480801223004264802e08c4ad5000030801a08016691c44ec80f615e05000120977bed00001c800aacb3a8002c19ffc000a20c671c01000805d190003fc801e0802d4d05fdc08072080275f0690fc804a030c380126086a8ef00011c821a0800b29005028803c,
  0x2ac70003c08cbc6f000068801208075250028fc800c03877c005a08009ef04c3b880ae08018fd00cd24800a08001f308002a50427090048080098900dbd880485c22d8002a0ad01a300000c803c0608340006080018500f000803c150d38009e08051cb00bbdc805e08005c9002cd0808008004190230f0804008001070205b0801a08012293a1c548064036114003008008cbc88a64806e01df180010b36748001e0854dc30000848006032190001211b824000c080015100c33c804a08018a7185620808808094e1000690844601a7ec04360885f9900004880204f9a38002408002f92eb710802a17420c00c626bf10003602abb4000a407c1000060800f291f5054803c0808af100164480a40803ebd02baa4800a0801247319dd08078136560001208bc4400120800191072a3880441c2dd00010080de4d000930801a09ca98300001480042deab400ec0802b3d03ff34814e,
  0x802795000b64800e83cd980058cbad68004408004bd0288e0804608155110001ec81ce69e178002a08005a73c69248008080047f00bb1c803a080007108000b5460b61003e081061f0017fc808a1cd3f000960467fc00ba08038d70335b0800a080257300357c8018137cc40038129c5c000a08002a108002e700a5d90008080031300558880d29c2fe400ac080085d02b29c850a1745e8010a080145900edbc806c5bca2c0082083e249000198819208185ff0000b4806208013271e6550803401b0a8004a0801633044aec803c0a000c001c070e84001a537d10000a0e0b44002008001a5080041b01ef65002217f658002608029050014cc8012080020b0110a8800a092cbe300003c806c08007cf01323c80020805c290184e8802202247c00c61d24580038080079f0037a880a00800e350c2b9880e05be6f800782a071806a00816c910001f880140800b3f01138080d62420c40002,
  0x8014cb00bb28801c0805fcf00d050804408001750b489880520800d2b002dfc80da0801f1b01bad0802a3e6a1c020408017230018048144d795e4008838b674001808006a3002934804e05a690003238d8e40034034ac400660801d9500b5c881a4080006d080023902e051008a39ac4403d208014450036d88014083b711000190808a0824583000de480220800133080022d0128590008694da8001e08014712950cc80280803701032c1c80662783d000242e327800f60d035c004a3ed7e800665cfcec000c08001cf00863c800608023e3000878802405bf70006443864802c6254384004c0802a6b00477c802a2c9f10003274b3fc0006080046389bba0808e1c1a9c00080b53fc00249c9344003c6d2aac0024082fdc7000424800a080001315cd6880020803e2900a1bc808a02cd8001a40814e75000578832e0802063001a1c801e6960600036,
  0x10634800d80800a631516e880760800f4319c34480cc0ae264035cb7580c00824a31d800300380b8003c08148d50033908020080509f0008508034080082932f62880560801ba70011e4803c08005b30071fc802808088f30032dc805a050a0000500800029080010d0ceae100160806b0f005d54800607a298003c054b10008c08225e5000358804010e2b800961cc7f40014080071f006e2c8010080099b005b5c80069db258005a6f02c40060081790f0001a480a40800925001eec80e43b431400ba241ca0031808003b3007670820808010c912336080a4080094f18500882bc0827fbb000060800807b7300016080e2af005e5c8030b726ac005a08000e90a36508042080017f00d4dc807a28f2f800280800c0b0579188002080082900ffbc80640801e6d01e3e4805a08005999225d8802408000df08001330428410036080057701c194801a3e8d600022084f0c0012080032b0057a88068,
  0x80577700900c80140807aa100037c802e08043cf00b6d080685ff860006c0815d63000d78806097d318019e9c1ad4007e069a700280080020b05c730808c08013ed000ff88010080c659005568804e1ce48c009608027d10a1550804e0802d890215348020080055709e02c802a46346000400801271009360801e08005ab003eac8014080285d03218c807e0ca34000c40800d0f34f3c8832c0800a39007720806c08002690800617009449000c0803599001d5080128d0e3c00360800f17011e6080b2028eb4002408001cd0f3bdc810802e77c00d25c220000420816b1d000984823c1344bc001e0801a05105bf8800a32fa3c00080804db30005fc8070080062b35370c800e080136d002ea88036c546c400789efec40004079cbc016a128a50000608551150002e48016080872b00454880120426e4001e080156b000ca880140801e95089990803a08003a9195bc4818208007eb1738e882d0,
  0x80157d1f3c6880840458a000260ad4440058087688f000024808408001b10eaf24801408015110dbe8480400815dc0006081b9fd0007f8803008033c10216a8801828a1a800422f9ea400c0080336700198c803c080335b074acc80b6034bd001d808006ad129c00821277283400e2080065300ebc8800205ef1c002e08018eb13bee881da1bbcac0300a4abdc001208001f3162720800c080259d04b9d880a4080017f0126808006265a5c0016095fb80014080095513aa20800c0818f9d00063880120800c95002984804c081903d0001ec800c080089f04c6bc80082db1ac000a200000362937080020800b150037b4800408184f30000e48036080c6eb001d58805ca74860001e081943b00071c813608004077db6f883b602c77c0022083cf9500004880320864f61000214801e08286030005388040080143301f2a88078468738000608068c500077480140d24fc0024080c757000e9c8004,
  0x83c03400d41ffa3c00300800a39045ac480300e2604020e041a9004b808084830031a0802808015c108109080303d4eb0003c179c880032cdccc400285dca140048086a11d0000cc803e08001c9007fb88030022bf8000c08001f302434080b83f0a5000984917e00018081de21000290801203e2fc009608003ad63652080064cb60400645db604011417817c0072033b40001e080005916d364800e08044ad00090880100ec08801b208004d51e64fc806c131dac00e4080094d001bf4802e12352802ea0800101100ff480720a108e300001084b02c2e700064080250100ea48800608123e900012c8008032e84001808029a70551e480060801147003d10804008003350549f080140811e1b000808801608075f500252c80240819ecd00047480080802303004354800408012733280a4801e11a240002a07c8cc0038cfcfec000a,
  0xa425c001e06d2d80038100002b958e88801e020a7c004208003fb071e5883ac08010a30053708458019fc000340800095023a48806c08007f790d500802008002ef017bc08054080177700d388803c073760008e0805cbf0003848068080374904960c80300382cc000a0800d4f01c8c080061ce7bc0054080f8b3002d248012732fa8004a05fb9400044f4ae4001808005cf496df480ce573800003c08021c7002b1880221d9d0c000c0800223006e1c80420800335017958800c09567000080800815002a80804e08005db00be3481aa02a890066608001df06221c8094081d185000ec4800c081d85500008480242b2aa400180800b897b0e648032026d2800300804eb3006ab880040b634000d802c3d000360800935a92534803c0bb17c00560800013145000804e08044db000374800408001cd00b0dc803c08002f9039ccc802a18da700024080017f08001df0325c9005a,
  0x80060d0024ec80100812e8700441c800e08007bb01311880100efd7800c0080001f70e6a8800c032c700164bc4088011e096a440080080585d00c6f4818c0801c99029cec81cc610a64007e080006d26a9c081400841ac70001c0802e02a60c0026080377f00081880180b414a100000880bab296dc004608188a7002178800c14fcd0001e080534500083480020b7530006c08000430d5688803a3d01c4008433831c0068083d70f00005c80780a62dc011e0800301022ec0814a080013308003f50148d50090c9afec027e06de10000a08003b300b18480aa152e8801ae0800c833ae71481c21086d8002a0800e3b0493bc8014080143b00460c80300804c15004f1c80a608006a1024f60801ec508a400860995780042080058103fcd4800c080033d00808480340800151023fc4801408016b501a06c808a0801a170174f8800a0323ac00680801b59011744803a08000e51d30408006,
  0x8031c700a3c4804801ea0c004e5cb780005a0800841019fe4803ca1d694003a054f6000500800b5d0071c0800a0800b8d001eb4802a080030102899880a208004c10357e4801ea9fc38003c02016000628568f401aa08356d7000058801808010a5002ea880280800cfb00bc88801208003f11f935c800c099b8170000248030aef63c000e080b8550006b0801c244218007e08141b900041480b608008bd00ccb0819c0800e8f00190881220803c4f000cf4849208010af06a730801c1e0e880030080570b000768800c0803ca70032a0804808009c7009bd0804208009771be574801a0801d39109388801e080eabb0010648010084e239000294802602bc70011e0805ddd01e414818616f7e80068080161b001b88805e080156b09cb4c8014080122900392c801c0231cc00fe22af800018080283d004270818a0801e170007ec80ec6ebeec009c0800851011644807c08020b1000b1c800e0a03045000008805a,
  0x800295040c00803c0800d790017f8801009fb86b00001880b00816b3b0001188142080101f08eac4813408054e90027ec855c080051501062c8002316520007208026ef00d8348054076cf400282532cc002476ab2c005a0887b8001e0329ac00060801567002c40800e05ce9c00721b5cc0003c0a67d0d000008807808086c30004a8801e081d5870003c4805208003ad0120d8802c08043390035e08028b4c870002008002870800527012bb1000a08069d300102c804808003df008844802a4621c800740801271050690814a080205101776482e62cab7000020802405046724801208042890024c8802e19557c001819137c002408002f5014cc4800602d2b8001e080080500314480260833f410001c080640832f800f6080035f00ca8c80baaedf680056575fe4050a08000ad08005d10401c900a250527c001e080fc29005978802e08000f108001a30180fd00060811ff900063080120237fc0050,
  0x1f0e20002e36d1c4006608000e501669880020420340070668d54002c0802089026d9480180da1bc009606fe20002a08b3cc005e08008ef04a6d0802001dfb000be0800655022f7480020800191009130805208068ed0110ac806e0800e9b0040d080c40800f5b00f078802c0803a7906f0b0806c08000d3072ed887ea0802f4b002bbc808601c498002a08004e133543480040882b3700002480023002c8002a080008308000950c02d500340cbd0c001e0805047000360802608038e1003e3c800a08001990108c0808408006a1371f28801aa8e24c001e0a8368001e0b0414007c5759ac00424a5470000c729df80008080490d009718803408010850ed900801e2820cc006e080033702b2988030080ac390052a88054754f60002e08001e706372c800e0811d4d0007b8805a08188c3000304801209e330006ac17d6c01385a6054000c080236b0008f4801a,
  0x7a7600110157cc0000c02fe5800b208006a100827480140800445263104800603f83000820800335006f3c800c08000530371f48072198450000e08c78a900001c80640804e9b00f6fc802002aa9401860802f81001ae085ee0aee5400541f8ea400122cb6180058108c48000c080567100c990801806d2c0001e0805fe70021cc800e0800713098e48800a08025f90010ec805a0803a63000420804a02c17c004208002235980b8805208000b523eefc8026080b755006e48802206fa5c002a0c79800078076830005003bd50004cae79c8001e08000e3046a64803e05a260000a09600bd00000c80126b82a8005c080c24d0005b08292080169312f00c83720866c370001f882dc080ee810006f08018206c400060080107302e500802c080044304f25880420800c9d06c79c8004080037700b4cc802009966330000148046080029557369080860813d150007348012,
  0x1ca000015c0800be1046e3880dc1466d00018080337f0016e080240800359492618803008009ad009048803c08008a505c7c0805a096864002002d3d4002a344408006c080002f080009d082461007801a090000408006fd075ac8806201da5c004c057f84001808061b5000e04801a100000d08001196ef0f900360b8d24001c080014b00e13c80cc06927c000608011f501c7a080a20804135029afc8008082f71300060480762af2a000240800287916b18802c083df7b0002c0802808000ad08000f132fa31000c041b68002c846280001008151ed0001e0803c1b352805fc0803b59001010816e080014baa905c8064087b64002408007ed005bd480120800cc70046e080300829ac1000780805c2784f80084080241903c1c0804c08007cd011c88801e0800337d69ee4800c08006836423fc801e08000c7080013d095aa90044080007f080011908c051000410000e3134ad8800e8fa0940018073e1400c401f134002a,
  0x37ce1400400805e8b01e054800608000a304419080ba03f1740078611c6400260802443036b2080161b7a4c00183e44a4004408006110030a4808a0816ab900174880302144f8003408003f1003a20800c08062db01372880ba08001f70b448c80a4080a9b100019c801008001d336591c801e081171d0001508060080134f1531b0800808002510108a0802a08000ad080031d038dbd00189494fc002e08657730000c0801801f230009c080051500fd38800e095951700002c805adbc898009a080158f0055d48006080166d00514880ba088601d00009c806050f514015608006f117d5888384080064714502080bc138418004e1d6c8c000621b2c0000a056844005604df80000a1693ec009805a5ec001008013f300fcfc804a0801c190039b880640be740006c0c541800021a0e340034080d0ab00024c80060570300020080041b25a570802a082d08f0004e485ee,
  0x8007370069dc8090080609d000de480ba07f5080124022bc0014a093953d00000c806208000b3019bb880760808fab0107dc8018080100f005f4c801e043d70004408005cb006bf8801c081276d0002108002280d5c001c0800d2b0054fc800e02ec5801b424123004080808d91000f008002029254002a08b932d00003880360ca05a9000004809a080082716981880140802fdb0008e080244e0a7800400818b1d000e2880202aae08003a0803c430010d4806207d1e0002808000f11ab530823a08002d7005c94800808002dd004ff480600480f400241ac9bc003008019ab04f19c808e080008b0d090880fc05469000145faf8800820809b2f00036c802408019ed000fcc801ac35b28000a0800b9b546abc80560812eed0001188012260b0c007c080023b0293648002051988001c2d8f10010a0800ed1257624811a08001cf02bd6881ba01c47c024202c33001da,
  0x8002510140508016083f93b00015c803c08000c506d2fc80120344b8006805d4d800880823fd10000788008080045524ae388004080064d0871b0809c080015143b738809002a5b8000c22cda00266080241700833c806a06d80000ae0800059080011529de4d01e608016af02daf880060800fb52d3b4c81920821cfd0000a88026055d5c00181a17ac00040ff90c00020800191009a60803c0800dcd0071988034569340008033a54000280801c2d000e1081260801a51000aa480da08099cb0040708166086394002c023e940024082aa570001f48030080a2d10004f4803608056750018b8816e3688c402e60801a3508a5708020081b8a70011b0802a08005db012094804208003710465c8800a08000b3046974806e08a90d90000288030a27708006682369c001619abb00012969a74004e080080f00885080a2080f40d000ce480361c4dc000540823c5900055880240c6510001a,
  0x4c67c00461c5c18001a77354c002a0890a55000050802a080170909cb9c80240801843017fbc8034954ad40096b1e5e000080801d0001808fbd4100002080945c26c804e00804d2f000a6883427e809400140805045000304804e066170004639068400e06e56fc0042046960005e59c3ac00363bd2580014063d70001006aa10001408000d3080010d0aa519002208003fb004b84804a08003771a7910800c080094900281880280800e57069cd88012080018d08003b3021c25001419426c0012023b180028080031d0a02a880aa080413b001dec816c080015b00bf1c80860805639008590847425bcb80054aed180026a0d5bec004001bcfc008c0861a1b00004480240226dc00ca08013df1edc388020096f68002e439374000e08012790431808028080e1e5002cd08018c7d40000180804ab1014610805a0802c9f012a748026,
  0x8013670250a8803408006ad003960800608028d9000eac805608002a1116a5880060810d890016e4803401b7d4001e080110500f198802408000131f1b50802a0800be100c24c80ae08168ef000d80801ea26c0c0006366348004e083963100008480061d3eb0009e084d7490003dc806c0805c0b0002e4802a24adf8001208002c502f6fc8048a9a9bc0078081ccd50002d48076080275301d44880780800095026778809e08058ff000394802804a2d402ca08228c70000a88030cef7480444080118304aee0807a1990f400100800233356c048026080041b00d040802a7bd39c000c634984007608004c1017a48800c08008bf148a10800201b2bc00540209e40088573e7c004217241000500800dfd08b6f080820801727003444802008015050a73a4803a08174d300052880360800a213a236c80300403d4007e0815edb0001b0802a285ec40020141d04001c080015b08005950194c50020,
  0x364bb400300800281259ddc808a1a8650005c4dc2a803c00803923000fb88066029294001c02ef74004e0814665001428801408ce951000050801c0801ead008208800602ac54004e08010c90015f080a860f5400018178290000e0a1fe4005204ddf0002a6a983c00020800823d15a48804c080016101446080f20808f83000d9c8132080521f00e888840c0829b3d000a808060061bc00032080035502cc54800c13262c004c0814521002c648096080006708001672c23810014078368018c0800d2d4fd3c0800a080185500186c80060800ae500db60803e083dfaf000194800607b008008208001d303a7048068080034700496c802e0816d350001988032430d0c004002663400420800ec3018f00802c0c6c88002e0802e1902910c803c350ea40056038e4800460a0611900000c803c3142a400c60800d2b0184c880600802335006cd8803860b6a80510,
  0x2d616002b812ffd00070084a00f0000f080320820d2b00105480540346640040c2f4b4002a06bfd00072080025f0082ec801802aa8c00905b74b400260c80f000ca080e1cb00780c8008080319f0106e4805e1b72f00014055b08005a03605c004608006d908008db0024790350080211300a498818c0eb2700060081cd0002ecc665401d0080138703c91c81e40800265017eec80148b6024008409298db00001480300814aa90007b4800a080010d01d928800e3398740076080044900a8c0801217a024003226058800100801b830058f8800604dbd4002a09777e7000018801e07592400062bd25000240803f3d008a78804ab371dc000a08001a302d480805608acac002836837c006229c9c0011408009fd12d6b8838e1a045400328e7648001605975400020833c800a808001c1067048809a,
  0x8018eb00114880122cd80c0028027354001272df8000782166f0008a55974c014408002bd035dfc801a026b4002e60800a9f00648c80120eca30002c26c458006a080cc190055d4802c080065300abd4804667bfc000060b364c007e08008e10031c8800e08026050349c4800608282a1000bf08078080110507aba080120800191080047f02e395001c0804e7900056480200800a578fac4c801c08003059488c4802a0800ad99adcb88026080127900337c80480802029001f3c80fa08002cf005a4880c6080004f080043f037f15004e08001b723da80823c240748002808000df010608808a080276b09adac81e0267ccc020008000251840fc81720800653022b0080140e9638001e080206504978c8012080392900b4b8801e4ff6fc00240804fd900fea480c40800dff0581c4802c02b8640006080072706c2788034093660007a08002dd049dfc8030080071f00ebe48010055dc4007e6cb7f00008,
  0x801591008450800a0800851082fbc80122ea50800805f9df80094081052f00111080ae4945d400240300cc00720803307032f8880fc080545f0059d081be921094005a0802309001b80803008006475cca2080040e0d78006e08009ef00760480340800185098fdc807e0819dc9000168804e95e1340072128d18012e080066500587c80540502dc002a0800337b31a0080c049da8000241c2c38000a8ec62c001e080038b0464e880200af25800300a0416d000008811e080568f00299480fe035ab0045a0800e2f036fb48050080098f0f8e4c80123fda1800040d3290002408075e50073c8801e080010d058e6c801403fa0c014e1eb86800080801615000e98801c08007790e2e00809e3cf76400420800773049240802808022750ade5080080800ab50648e080163048840008092ef40024089640700001c8034080025f00fbf480aa080946d005d208144,
  0x80338300437c801808892f300014c800408020fb0a136480140800905004124808208027b300aad0816462966801e4080259d003d80806c0803c5300ddb88014080027710b5808190080aed10001e08174080e6bd00073880500427b80012080075705245480360800c11003a5880f4048720024e0806f9d0008548066080062f006608803a1accac00564810b800101ff068000e080023908004e1014c5d000a31beb80012029244000cd2cdbc003808001010741bc807c0800ce300156c8036080386500e86880d4317630004e077e4c01d208004ff0044d082fc2a1da80112860d0c004e0803bd70007f880140806283001090801e082929700008c803a0800b110060008108148350001208ee24300003c8026020980000606a96c0022073a70002070e4f001420a9df4007a0aae5af0000088196080063d1f7e44801e08000ad080018502e591005043ab7001ec6e0eb80084,
  0x15d4c80030157c280016112a0400d805e9140006247f500018221e8000d8083cfd3000510803008022db00afb0809602c184003e1a5c1800a0038aa80006081af170002948030080492b002d5480de23a1e000200808ed30050608052117c84009009f6cc001415634c00400875e510001bc802012f1b4000a080b2c7002be0801a0a436c000a0800b3f165738808a05b68c00060800025080043f074d790042080059f00920480300a9211700000c8038a76e0c0030087cc2b0000ac81ce0806c8f000a1880ee080d11700026480d4080ae4f00055c807e08003d702c5d880d608024df0065dc8450073c74010e08013af02304080320c3db4000603275000c408017e10012488026082ea7b00013c80160800f7f068d3080960803413011d3c802a0867b89000090802a0802803009714801a0699380028080016f0e14388032d8cafc004e080a65100dd388042,
  0xf5334003208037a306a36080040a261800800807a4b00216880d20e9eac00ac087da400061d9250000c0804ce70056588038080480b0016d8802a0800259008a34803409d9bdb00000c83680806d0f0019cc801c081c4a1000084824e2df0f800c60800419d25294810e0802b130a6f4080b8080007f01dbb080140805b490004e8801c2a861000802af8f0003c08118ed000938802808004690038b8807210a2440050080a72900021481f808c78cd00001c80220800443008a90802a0aac2e300000c8036082ba83000c9080180800359560280805a080cb710046bc800c450e04000e0800d1f00299881b0081b343000de8805e0220d40060271bcc0170080121f097ab481920324880034081cd110005d0801a1272c4023a0800829d8368880420217fc002408330c100085c806462802c0036080003d08002690af459003606542400180801b3102baf4800807b944002896774c025a,
  0x9ca4c4004a0801f850d3d9882e6166cec0018080efad004224803608000df6efb80803e0800eb90020748022080017f03edc0801a760924003cafb1c4001e0ce9d800040800ad904509080321f8c4c002a0be118039645036400060804d410003a0805404e4d802160819643000b6c803019899400be0802a97000ff0800c100012500cca880b408008c30058b0802608303df000064801608013ff1932d880204f85d80004080135d00a6b0804208095e9000504800608199910001e080180803c97004530803608000d305f36481c2052d40000684ca2c006c04368c001a4395f80006075d0c00b40802f41005cd480be6cd09800e408000a7080015d02b3b1003e0800e9533641c8580a4df0c003e2dd1a80006198ebc001e080095f0092908046080062f004d1c80020800f4d000f20801203e8dc0066081da17000d30802408005bf822b6880100542e80042,
  0x454bc00120c3b88001e5921f4002a081079500019880b008002690800779007dc900900803d33019588804c0800b2d0dd8b08008038e60008e08b570500003c8014277edc012c01f8ec0102082480018cd737e8041a0800ad910022c808a080344505cba080600802467006ee08010171fc00072080037110776c802c0860c5900009480346e82fc0006080013300e3d08030081d107000b7080180800469020a00802a082973100009c80302512ec002407538400540c6a740008081074008a708ef800240800c9d00d9f080ee0804bf702e7c4826c0805bfd00126483d60800dfd038eb0822236dddc002c01ca9c0036080e1350006e8808203cabc001e0b7bb800b004f37800121020f4007e0f64d8000c080028300cfd080d6080d973003f6c80181a87dc002a024180005a0800d3d03a4948026068980000a080028d0ef85c8078,
  0x816957000610801c02b9f80014080003508000e9045a11002a0803c6b0004dc81d8080048b018a4485960801a7b0149e0801059ad8000780800685594b1080020a9ad4001c40a13c0014025684000c08009ad363ac4801c080da1500074480725c5c980018080006b0bb27882120f78a4005a080469d0006d08016080006b07dc1c800e0e46680046093e93700000c8030080122300849c80260800647002530803a09e122900000c800c7b10ec005008284b1000104801e080017b080022d01ffb900040800139080081500c9010056093fc8700001480280800773010284805c08075b500299c806602db80005e2e973400ea08011474d6d30808c08154d90000f882e690e69403960801bbf0031e0814008008e90144e0804c0801ec5012f18802401b78000441389f800124b305c009608006110851d88016133c5c001e0bc7c0002a0801f7b032934804403eaec000c08002c50327a480182e29ac0010,
  0x8039ef00a1ac80080443540004083de3d000054801e081002b00376880180975631000018802c082022b0005b0805a93023c00424fd128007e08003f1547d0c80180805dc7007ce480063f54a0007801a2d000240810f0d002eb88016080026b06e8ec801e080019112c6c080265aa2bc00900800ab5170c2c804ea0ca78007029c238000808283a3000238801c08000ef0fc030800e0805c870002fc809c100002fbaedac801c08002a5006bc4801a09b6d570000108078080085f2f1320804e08068e1011e64854c08049d300043c8202081d4790000a8809809c6c1b00000880227e972c004808000c5dcb66c8030039cb4001a0803ca701d8908064bcf14800060801a510057e4800e0800185888da0801833403000b40803c1f02ee68804cae765000ec01bc38000a080089b01020c80121163a0003c080c731002ec8800602cbbc001a080047f0037788034080550702ff408008080a457001c7080c0,
  0x8002c5008f7080180d0260000e4781cc002a2c64b0000408010fd00277880380802e6f03d47880a2080014b01b67c808801e324017642e6a803ca0800b7b807e0482c411fea400260805c4d0004d080100800107080021d019291002c08b6d8000c08034af000500803c0801fe70a47688046080081553e314806c0816d7100009c803c0484140038151604000a4d2e78001e45a824002c08016c3000cc4802202b1d0001a9bacec004c26531400085075ec001e0801c55051d18802805c98800ce63e74c00ba080152900276880060801a87005dac80b208007730073f88024a760a0002408047cb0172c8800c7af640005c16535800cc080160900a250800a3a778400860803d7b007810802a08059b1013c94807801eff400a871113400ba0a2afff00000880180802fdd05ee28808a06dccc014809a741f00000c848008004bd01f1948264,
  0x27240007819c350002a08612e500005482a608043070192308008052be0004c08018430209588032082aa430000c48006080a8fd0004d8809681c6bc007c0803b230347ac806008041f9000a1480d407112c000a06898800429abc9c001a0800779010340800608000a70475cc805a20cd8000120854a40024c998440028bdfad4001e100003b06fd98806c07b8100026083b6650004c4817a0802b3d002690810808186290014e081144d478806180225c8000408012c1001200802a03b1e4000608248390001e080020bcb8f70000048028083a90700018c801e035df000480800419095280800667311c001e081684d002aa880540802d610028b0800688a0040032084a83900046080340804bb302afd8802a0800b11016e3c8018080025f40779c807408256f900061480ae033250004607ac1c010e04bf4800b01370c8003a08047830078cc8012,
  0xbe2f3c00380229cc0010080011513e90c80246aa07c0020058a8c00c008289670003f484ba080a6e70006308024231e28000c026a900042080071357b93480660800f070a1b8080d20806a4b000c6c800808049e1003e5c80465c2bc0000208000b508000e31084fd005406f59c003a08005ad0c1fe0806e4c38d4001027251400ba0801ad506d11080380801aa7009c40803002b9a000100800bcf006e4080aa101504002808007ed0030e4805008196bb000854827001accc00b4087344034208001df9df550822825b0e0001c080064d00922880800846ab70000c880163ef8a4005c729e8c006a0804e9b00069080020948dc0024053f9c001608001eb0236b8800cc659a000120800a7b0d0fd480140802e9d020224801608004450037f8800601cd4c001a080be270006e8806a1b678c00aa078a0000340800071035fb882400a1bc801ec,
  0x8084e3004f68813a11a8bc0022080082384c1808002080786100055c804c0814b850000b480a45d52240040920c4c000e081313b001a0080ac031188030808d54c700002880660b240c0102097249500002880360803d3f0168d48288080011524e06c81f202e10800545875400022080067f006e4c8048082d86500029480120698b8000e080032b03a0e4806a09eb68001e9f2a9c001a0805f3300d0b8800a393f0c00e008007612c944c80043f0d44000c0802383118194801808006fb09794480a208004630f3c00814084a58003ac081c2a1001608805a05ca6c003008024bb00570c80182e26cc001e0806fa3004de88026b064f400220868f5d000048804e08006cd002cac801e0805f09012b40808cc16c78006605d74c00cc0801f7b0279ec80a008009a9001e9c801808014e7000ccc808413e99c022a385358000a0aaba1f00000c802c2d16240028,
  0x81637500039880220800fef0a1424801a080001f1ab3f080120c14a4000c07b6ec000c080092f008be480844e647c004c08015970034bc80140db95c00ea0808c8900818080280453f00054080075700b8c8803c088f03300003080540c0b58002a34d73c002606dac8003a0800269080031301f7ad00b63686a8003c08004cd155ed0803008071d100ccb0803c0804b3100336880fc9fffa000ee6518dc028a0872f950001908190080ac9d0020d0818e0812b6b0022fc80220801025015390801208001eb080033d032e75000e08002ab01bc70801c080f877000318803c0aefc00014415b080028080ba2b00178880060801349000c84803206cf28005aa5e69c00de097d38027a0802c690084848092095ab000167680fc005008042610004b480102800003c226a4817608002b300b31880c4081c5df00147080481147200012080980500659480184c5cb40006024a800024,
  0x803853001fc88008080a4590070188048080163909ac88804c146310011a0803ee700174c822e03a980000e0805345000a548006028b68009a025fec00420803bb90634208014080ce2100246880040809a1b0017108014518ae8000a0802735004c8c803251c290000a084b1b7000414800e0800f0b00676080780800b99479d508018340b80003c05ece8002a0802e03000b8480060dcc5800a2081fd2d00163c808eb1403800aa16f3f401788564ac003e0804aef004288802408015650172c0802a0801e8900922c80120800da300108880240804d0f016d808004c7be58014c08002c500abe08054184268006a08495df0000b480b42af9cc00483e456400ce0800bc3099350803c080050b00a1f8801808001010ad4388010080042d0229c88042056c94055e08001390440b88176080042509e4d4803016a8dc00de08001a31126c0804608046390015fc8012b40a500014,
  0x84bba50001b0807a085d67700002c80d008022b700f33c8078ce4d8c00560800445019480805a080062f00edd480700800d1f0026ac803e0802d0700611081740a4108009a08003fb11622c805c0747d4004608ead0004a08554bd00028c803c0801c9901badc801808066b50011fc80780808639000bfc800a081d8f90018f0805a2f0a0c00a2198b8800020313240118128034011a080075500639084e6084dbeb00009c81d02aa57c0064306bac001208003b3032e388050087cadb00002880340803f5f0171f08032080748d0003f4803403216c0074cad4ec000a0800133080025f0d8a69002c08002a501f570800614977c001208000890f3940802227515400a20859680006080138b004f74805482c344000e08001c9080067f0101d90006080019902690c804e08406bb00004080240803bf5047a08802a0800517256624819c0802e010363b480e4155f04006274daa000e804ecf00324,
  0x52f2c400220800b8923d45080560e5ed4000a56595000801ca770008208087c5000414806e0e97d000700800dff002df0805a080006d2cf754804a05a4580064080074500c2a0808c7c7c180270c65b58017e0800a210113dc800e0800acf027e9080240809c2f0004888028080021d01fab8c2f01c7f4801f201acfc000a080010701536080360801b25077d3c8036080483d02dd68803808000d3011ab880040803121001290801a0801549103f6c802802517c0032387e78002808061b50002b8801a080316705c33c803a08026ad059bb0805a0425ac003e03fd4000281925d00002080041900b78c801608392b10000c0803008000c102ee608080080017f1fe32087480665100054080087105d28880366cb724001a08000bf080011b0174c90004080ca73000480800c080314b019698801e603c0c000608000170a95608020a0336000b408b5b80034080006b61d7f08030,
  0x81bcad00033c80140802653006a9c802a28a240003a0802a65018594801a08005c90343b880420374bc00048cecec003e086257300005080120807771000f34805e09506d700003080320801f970144648610069edc01a40801d9500dfbc805619b1a8002885969800360a4b2c000e55f72000b4080045d053a588084080035f0086b0801808000b30277c0801c08001510cae78801a081e3ad00185c8016080010d2c37d88008080681100be18800605170400401000649003e04803cbc349c001a08006b90138a0810c080094902623880f008000710453d88044249be000160df7f4000802885c005815f20400200596140030080014bbde44c823a25e02001e4624ee801a4c1ebd0003808278b9000220806608001df0078dc806c0e2c7c001e07948000e2020424006e08734bd000160800408053230124c8802c08008f9051f8080a00a55400026,
  0x8044ad0029e080220800bcb00a344807e032460005405cce8009c0801693204900804e082cf09000594802a080017f48acb0802002d7f0004e065dec00cc01f36c016808005cb38153c8004080193100af7480060bb818001a17148400120800c9d02816080520800fb300524480120801079012c1880180804417000468801e0814ee500303c801e08011a7005250800c1d836800360800455330bf48014023f84000a080016700d0b0802a0815683002904802a059c8800420522540158080dae700192480a0022ee400780801885027c9c80da080005908001b1085b1102f808001c958bd80817c082a9eb000398803a15d0d4003c08015f70d45a4800e2ecd800012080015d07a9a48070036d1400e40810d110003fc821227763000eea20edc00ba0ad040000810ead0000608001b106d08480521bdc80000e0800b6536e20c80100804eb300de6c806c08009f7794cdc8018,
  0x31b69000261a64d400cc081692d0017bc8006083620000a84ec7c000c0816fd90004ec801246de50003208028210019e4806404a37c00201173bc0064080ad5d001c5c806e080010704f10080340800607004e18802a080319902c7b480423bf4c0001e0807ded0018248030029cf4003606f7f800b40800259080035f00e07101e0080ba61000f9081108fe8b001d2080013d3f251482660800fbb0e050080367b580c000408066070002f4805659a0e001546602b80014037d50002e0504fc000e03887800540623b0004e08051cb000bcc800a1a7840003c06dc6800d2081460300099c8012080006d0800335067b01001a03b2fc004c08051a103582c80bc01c3940046cf00f000c0080085d008070800e0809409008954808a08035d5042080814a0ddf5c022808000f113a26c83e402bf34000c081d7fd0006c4800a08003b308003cb017d490044,
  0x800e09077d44801e09fbf0004e060a94002a081b9e30000a080460800cbb0b304c8002080204d04a050800c0804091000b4880220586440056080329f000a88806c0801645008fb080280e1ea0001408018b306ec988094080082307f8f080c20af1d4001208008270087088132080064d055324872c14b10c00ba15f388005210f104002608010f3003598801c08031d5020130804817c2800002025a1400160800133205d10802408002ef0066a880360800a31a5cdd4804e08009f7003000802001dfc000180802635026e108028080067f0540c0805c0cd9d8004664431c00780800aab0e6fdc80720800209061e78803002836800320800b290093c481fe2240a8049c08001c901d37081f20803bf5000a14800c080b54b00081c80080815a57001a548004080c6b3000ad480740808321006f2c800c24faac00120805dad00e2b8805a080cb870001f480840800815013ce4806408dcfc90000248012,
  0x800dd3001e0c818e07d8f0000a0758c400080803bb70006048046080002b06f900806e02b5ac002acedb300028083b54300018080f007812000b03169c00034c41b9800900800e590bd2e8801a080055107d2e4802a03df70003003f6100082045d44008016c6cc015403998402225ac4200270080002f080006117a0010056083e02900022c80243959cc0078080152b001ff4801e0802b6d001220800c08004190cd1988078098d08002a08001b14bf7ac801c08002c53fba6c8048b429940018097756f00000c800e09f1c2f00001080126ce2c400f43d36d4001223e2c0030c1f49e80084559da0006817ac1000489ea340004e08396df0000c4807e08004a9007ce8805e08b5faf00002480020800c0b0018888036080526d000b3c80041000043275fac802c080c64f00340c80420803d9d040b9880160801af30224ac800e04cdf00042,
  0x821e6f000aac8060080933d000e9c872a1cf0c80006080303b00378c8078080006b05715cc044080055d17647c80e25c1b7000260806c5500bf14803a0d3b3000200803e8100049081320873c970000bc804003ea54003c0489fc0008080e0050005b4801c0813f25001074803e086523d00019080181b5c80002e10abbc000e9b37980064080016108008bf00d8c100920800dff1acd2c80ca0800b93008ce8834808b12e3000018800c08000fb20bda0800e1805d400180cbf74009c0805ebb0002ec804c57e1840036080017b028db880a40849a8f0001708076038d24001e08016c305f20880da08034af01f81c807008005ab18e5d4807a080e8510003a0816027be20008c17a518010219ee8c00460878f2900013880020862d6b00002c800608004450139488030545af800640800011310440c326d8a714001206ee90004c0265f8008609dc54002a082491f0004188046,
  0x154b68048c02dfb001200b0e9000064679b4004c03231c0176080644300184080b40801ad70d71c88064085b0cd00027080360b4b340008046064005808009074888bc807208027ef025b00800208f4ec000608018c70011308054080252700072880788b01680046082066500009c803c8aa3ec0032022930001002d69000180800425569ee0806c086c9cd0000488098cecdc802a40807121003b10806608e11c0032c1636001de08004eb0ebf14843208005930795008008567d300024080103d004d98801e0800133024a24802e21e070004e440b8c00143f76c4000a0802ce9001308809ec083fc0018080227f00f74c80281f7244004e0800815502fe0802003602000a808031190141b0808295412c00140bf0fc004e080fdeb000118800a0ea3e4000e08012410233788072488b9c0016037c08000e,
  0x804d83001410809808008e10116c08046031f74003c082f0ed00012c801813cd04002c197bb400241f7d94001e1719b0008a4533c400160f6b70000e27c0c4002a08001cf080025f02af8100160809bb700207c80560801a351e542880640836ceb0000608048089e7290000f08110037d30000c08001eb72933880a00808281000e58806008003fd2721a8836624b9040414080473501b084807e08ae58002a091af890000248014847f3c001608002f99a068080180803745003c90801808007c3925320802a468024001a0395a800480800ec31f48d8800a081de2100020480066d6158005c081b2d50005508016083164500006c800887bcfc000a080003b080003d13c0e1000808006f70035b080420801fbb0009bc803049a1f4005a0a07be700000880761d0b14002c1015c4000608006551bdd48803c0805cbf001e50801808002dd0137c080060800e1700213480a20808a4100abb080e4,
  0x80100f0145d48012080040f77f0e88002080049d116e3c8022080017b080052f00990100600804bdf001740800803c8b00016064a4c001e314b08001408005650ca2a080420805ffb00058c80040800f4d005034805413703400840800dd5003c3c803e022ec8001c080150b11dc30802602d464005208006a104efc080b408021b30061f8802008002d7080071f006bd900e4731f900028080005908000c704380100d47d091801900803103016608820640a3440298080085f002dcc82d6329d3000020812b23001574801e0802c230036d0800a083c12100036c80260805a3b000d70804008002a1014b50802408186a3001d8880260800257145bdc802a080c2ff000898801c080c655000510809c40fd880006080097700f6cc8086081f385000a4080100800065080016106d1a1003e080010d0186f4802a0816d290003b08036021ba4002249d520003c0805aa901e4f880201f17b8005e080050301a3ac83da4126b800121b47bc03b2,
  0x64f7400560800ac100ba28801002470800500800b9b5400088004080314309aad0807a08024df001fcc80400853b0f00014480322656a800107a20380170080114728c35880a0085e0670000d88372a9572c0002080a0bd00149080101a34f0001a0800fef04dad480120c6f38002a7826140006080052f00eee8800401a7f0002c04b698000408000590800167035551001445ed88002e04988401145095d4002c1da304001e029690003408003a901231883c008de51d00007880a2080018d08001f301038d00e408005e702cf4c80500800bcb0052948022080094900b8f88050080b61b000358801e05a2840054080da9f000e448042080ab9d0034f080540572f80004080064d006b408014080cd3f00473880fc08022670007608054080689902058883120802fc302bfc4801e08027b90787d880640807f430006f08024080e16d0043f880ae08001191ab704808a201cd801520e84cc03c4,
  0x8000df80a3808160081e84b0000c080240800061080008302b3694048080011b186a6880740800257029b00808e04f59c0192080009d06174081fa08060cd00081481c80801391026ccc8078427d9c00e236db480008080149f0514e8803408235cf000e10807a08012af037d74803034510c000408008410263c480420803847004dd0802a22a96400140f406c007002e1dc00920846d5d000410800408001b7045318802c08011e70020f08066336db40040082502d0000fc831a1000053972e5080d208021c7002234802e02e2f000300802d1f015330801410000b51101b881a20a440c002c0800e590f7ccc8004080179b0230ac800e044158008808b47ff000018800e05b3340358080059307938c80060801a51002520800608003d100ad3480302224d4000c08000b30800125022a4d00260d92d0001e08007eb007754800608000a302de1880060311b4001e08005151f34c0807c081b1f30009a88254771320026e,
  0x800de70014d481e604a7d000b405a778007e081190b000a6482880b762c020407d20c000401f77c007e01d310007e0805ae5000dd480661601b8003001b918006208e8081000034802e08028bd0019f8801a09219400225d35d000ce0acf9400581e0ef4000e02810800163bff9400560802141002350800a08009fd0725c480f0d3073402ca064f980026080076d002fcc801208f46d500002880160800b1b014a9c8008080821f003aac801251027800400800c5f00ec8880080c906800520bc06400c6080007f08000f1033c49000c081fce70000c082001c67c00072023f5402680800c610020f4814631358000820800fa3005d84800e29cfe000125f1adc002a083fb5700005880180803167064fe880100800f67016278801809d3075000018802a03078c00660802b6d001578815c08077b9003b108116086b2b100005c8072,
  0x844ab90004688032080075500235c8010084ab0d0000b48324080010100fffc81ac080026b011c6c801e0800c950016188012020b0c000c978b2c001208cd93f00002880282e0428005466d71000380801d870d85e0803408394330000a880d4349390003606c9a40028021594011a514320003c08000611304e8816a0831fcd00097c803c240f1403160620d000740234c800c00804273004358803a1da5dc002a080094d02f9408186080009d162a7480c60804c2d03b1a8815e02618c00c408015bb00acec802c08142b500019c802808016db00429c803c1f626c006008075e500126c80260801bbf055da880480800f0d0365f8800a08033fd0069cc800e0800e75000f68800a0a983c002434ca7c001a08230990002f88016080047f07d31c8008080096bd23b9c807660a1400006862ca4006e2a45f8002429aef0001c02edb80188080008b057c8880c6,
  0x2e7980028080009508000a70a453900620272b40018932884011e391ed8000c08000e3077e20805c401dc800060803d7500704c80100801c4f00a674806c02fa3c00260d586802dc080007f3879a080100801183002ac08090b2e3600060babfa0000e01c064011a094ba1b00001080d208612c70001fc81ae4f08f001d00bc630000c04b3e8001c0804efb00342080661fc23c000c061bcc0026084d56f0002308022954c24004402edbc001c06bcc4013e080009703fe7082041a2d88000808003c70402f881d8080091d405d98806c036bd0003c05b45800420802f7d0005c480b60800a9f5edbe8804e08020e700d4d480783f6db4001e0800373026c20801833bf50000c08002410c7c78801e08064c700270480540800a5700253480be0266b8023a29eefc000e12f148001c0e3c100002021ea40052,
  0x8000171a1a80c03008024af001020801a0800133079a9c801c02d44400480800cc70901748012080010f09a8008020031dc0002408069d30007a880a84afb8800960883040234088f5090000c48292080037709c45080fe0396c4000a080ac7f0006608030058b0000060353ac002a027060001408278810000c88336080661d00031c810c5f8f5c0012080463d00033080ce08006110614848022020f100024b16528001208005d10f84848002080130d03e480804675ec64000e07179800222f985c01340801337018c04802a0c8518009c08310cd0000e081180800b1551d4d081800803199035850800c641da800620b3a140084096ebc000a080b3e3005e08803208082cf00e78c800421584400c00800265080072700747d00500800e5d0049fc81665d1620049e080042d378ad4802c08055c9000d1c80ba1fa068007c08003b30c16e0802c030dd80048,
  0x89eaac029604ce2800780839e1100011880b40eb96000160803ee10047c4801a080315d015280800c080042d0706e8805445dfc000280800bcb535bf080ec0536380070080738d000df8802a080a5df004b84809e0804d29000d78802a082bcb500025c801093491400300800c91001c7481580e2ef400a0080127100e544803e05d118002e0800607126b648008080b69f001b74805a08080ad012808805202d5dc0192156900042c080576d00052881ca0800f4f11194c8004080230902d2648014da9e4c0042b72c600070,
]

theorem S0 : RSFrame.seg 52999835000000 52999835998006 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100514104004144540045010045440504515104015144145455000145144105115515155104541155510511554545555501155554155155145555554555555555145145455155505155555145155555545555545555115555545551155545155545155555515155555555555515155554555555155545555555555555555555555555515545554545555555555555155555515555555555555555555555555555555555555155155555555155555555555555555555555555555554555555555155555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999834991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999835000000 52999836000000 52999835998006 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100514104004144540045010045440504515104015144145455000145144105115515155104541155510511554545555501155554155155145555554555555555145145455155505155555145155555545555545555115555545551155545155545155555515155555555555515155554555555155545555555555555555555555555515545554545555555555555155555515555555555555555555555555555555555555155155555555155555555555555555555555555555554555555555155555555555555555555555545555555555555555515555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999835 * 1000000 ≤ n → n < 52999836 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999835000000 52999834991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999835 <= b) (hhi : b < 52999836) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999835 52999836 RSData.cov b hb hlo hhi
