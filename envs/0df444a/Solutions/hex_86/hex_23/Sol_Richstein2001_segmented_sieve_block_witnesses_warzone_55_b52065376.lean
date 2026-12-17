-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065376
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:24.233414+00:00
-- url     : https://prove2.me/submissions/5ecbfebe-e3c7-42ca-b5dc-1adb227f0c4b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065376. Every even n in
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
  0x8003df005dcc80020800d8b364160806c0801b7f000d58800a080c8e30018fc8024080fd7b00348c809608003a91de680805004ca6000181883b000220229740006080492b00d6e080380d13f002ec0801e2f01f2d885b408006fb1543d080280861a51000120801a084aad10000d4803408045d9006b1c800c0800abd0b00dc80783074340030114c84001e08003f576aca0805a080076118ee44804808005f300342c802a345408000e04437400060aa860005808ec203000030802608e65cf000014802a39095000600804b31027730802a080ce9900067c801ec1e940003408001150800151038959000c100024100a2c0808c0c60280042d62a54004e2e88d80096541714005208004430083b8802093f8d8000cb68b20002e893eec004408003ad00598c802e1ec720006c080128f006a38805003d5c80012353eb4000a0817e430011d080b403cd9815c8,
  0x80657d01a3188006ab67e400600fd2ec009608024cb013d208130171000048202fffc0010080021d7b8afc80f21c8f68001c0800823016ec080241bf8e8001411ffb0000a674bec000e080568f00d2e0800a273e1c005c0800cc705b0cc802a080577700130080160276cc00600a088400081c78b401600b070c023008029ab00256c805802859c00a24c1fd0008409ff4800140876fd5000040802a08ffb0f00004c801808004eb0821b48010080009d018cb480740800871002fe4806c0239bc002e9c8d0004dc08098e30056988066b3c4dc001608023270099908020080612d003310800a080085d2067fc808c05922400040aa0caf00000c803648405000200375b00012089d2370000ac80060803bd7029800800a594b94001a08051890007e8809ca72d8001da080264b03d754801c0225fc003ed67498009a,
  0x4021e0009c0800283029148800c0802285001b308020080358f002750804e03d5a4007c08001b101bfcc80380800a9f01f93c81e40623dc00683f2594001e08002411bfb68809a0807e7101413c80480807b2b00075c804208003350800347004dd1021c080007f080017f3688c9003252ddd40054080010d1985bc806c080a5770042c4823295ca30007e080033d0060548030bd0fcc010a080843b013ac0807c0801b591a27e8806e0c3bbc004808086b70020e4801e08049190031608094071f28001441153000720800e2f01409c800a0a25280074783e90002808000ad080042701e2a101b8082ab000480806a91004f608304635b98007e080277700f9b4800c1e128400080800f591441fc801608003970416b880440801d750031c080d80a4a50004608016f7000f2481b202632000ca0812e87000ce480a818a17c004208000e308003590528d9003808a73db0000288046082b5400540803e2304c0ec809e,
  0x161088005a0f4314006825580c005e080078b008838802008005b300f698802e08002ab3e3514802a070e4800b408005170545d080da08000fb1401048102088bc8002203e16c00201a51d4001001b7ec00201000035d07ef480160b1798002621482c00161a841000380af0a0000a08005fb01818c80122662f8005423574000240800f0b40bdc8802a0800c2f679044803008000f108001011b60e5005aa12770001408013d50f483880040801f0d00f2a0800c0801237014ef88044080743f004340807001aee00036080044901380c80fc68397c06b693d0700022080403100093c805c158194001847a63400b40bb9fc300000480180800f4343082c802a0692d8001c0800da31169408012041424001803c84c00140209fc000601a0680030082b23b0003f8800a082170d0002f4800604cc6800449991f00028,
  0x2daa40092a1b010004808000bf01dce0c0640803071095bc880260bc29c00242039540154080af5d0013a4827c0802d1f008afc800c080121d00414c801445ecd4004c96e0dc000608029e9003a8080180800e27003db0805408002e70135188026039bd4004608009f7081e70805008009770136f080180806c970010008042128e3c0004080026507752c805008004930192dc807208000ef0800407024e31011829c64000920c617c02102e51fc006c69472c00460805fbd011e68801e0800eef18e5d480aa0806467007828803c08007c9067d90808a04f6940492080c5410009288028561258002a0538a400ae0809311000a98800802de7800300800259054e988016080565d00498c802a08bf95300001880240803ed7000960801e01aacc004e081573d000498800c082116d000870800c01e0d800480856a1f00013880b00800a8502ad7880b46e6a4000f40efa480078,
  0x8000c11f115c80340802b7b002b44801a080c9d9000478800a08005d51eb2ec80c0080006d02619c80323531d0002a0b3abc00100a0a7c00180c234c000c08402c50000fc800e080049377f618802a35ad5400720a88800004080eadf00652880841d30d0001e9fd044001e08001991730b88044066bb0000c08bc18001e08057130003d4808a269318002e07929c001a0381f80118023e380230080120d000e3880b208009a301784483f8276ac400c40800469003bc4800c08020ed00678c8032080555b00101080240800ac1074c3880100af30800085e5b08003408080a50047108018b6a780000e080281f0005bc801c0800ad9001914803c0805179004c2c800808007bb00b31480ca080015b080020904eb11001e02e2fc005c08023bf02543c801ca352dc00620807c7300b56080c0080363b03a660801602112c005608143290002c883d608000e90132cc8084,
  0x3db48c00ce08018d91989c8800a080410900adf480060800dfd002f58815e1039ac003a0800269151de8801a0cb794000a080023300ebb0804406486800e40215c0001c0d0cf8006608244c001808000530372fc80260802e370009408006085be3500028c80de02ab980004080240b0227d0801808008ef07c5c080023040940036080118d03c59080282b440004f406b0d801906d8258014c0800a9900f620803a08986b700002480200f44b40012081459d000bf8806008050fb0053f88022080064d00a14c802a0803d6f005f7080380a4ec0008208006a3279cb480540c153c0042080215f04f470802c089a5e900005880b802422800140809053001160800c08008a5656cd8807608016d91b60548048085766d00021c803208013433900588418133ab8000e020f24043e65ff200010080025f0ae3c0807e0800b994731b480140800425007e2c80360801c090098908006,
  0x800581048db4804016230c001869da1c0066056220004ad3505c015077351c003a08008db0751f8810e2234dc03060800fef0a69b080d217fae40050080f13d0030448016085fe0006ea704ec001e08005ad02bd38807c15d6b0048001ca7000262c7e0c002a08027af001e50800a74b314000208002c5079d48800c080ab71006d0080280801a0301da30801e08386570003b480060406c800860800e4b005cfc803008007db1153cc806c4c7aac001293ec0000060508b4003c08168ef00127c805e0800e6b1422c0800e08004ff286214803008001c105747c80be0806943000ca880480802d6501d5688008be7d2800300a68c5d00000880063ab6ec001e08004bd0071808030080065513dde0801608019db012d5c8086080011909564880540794c00048080d58b0051708130080015d8acc90825a08009a31e5d5c812a0800bfb02a078805692d0ac016c,
  0x9f70ff00000c804a243de8000c0800ec301b770817a08696fd00002c811808018d9131f34821c2d626400de08000c5555d68802408004bd0de5d0800e0860a1b0000a4803608007450064588052174bac04742e8c54000c02f334002608000c12375088022094ce7900000c80bc0800373004b74801e0232a0005a159b44002aa84808000a8be18c001208003770949e0804485f6d8000a084c9250001a480260808483006c68804c08011fb481c20810a0800083080009701d95d00362230a0000a050afc00740808491014104803035081c020e2c66e800e6afe154006c752cec040e375118001e080107b001e8c80287c93a400367694700036a954ec0090080489b002e8c80380374e4001008004630123848030025dc40008080017b08002410369ad005a164450002a08090c1000b2480060801e4f0067d0803408007db00dbd88018080016100cd0880ce,
  0x36c658003035ac380034918c00014008548000c00804c2d008800831829c170000a035844006c655f5c001208006fd02ae40804e08023270018cc80020800259010d60804e10c894002208059ff00eac08012080aced000dd4805408006bb495e7c80421dce500032080033ba39c9c805e08010c90037b0801e0a467c005404a55c003c3dcc44008c0802ea30103348064080061f05ddbc8284080413f00038c80ca08003df00f7c880aa08141d900070c801e027ef8000a39561c0012080c4d300015080b60801d7101888c811e08a916f000078806e1bf65c029ed649d000b6020d44003c084721f00005c806c0e63fc0082072330001206daac00ae080e61d004ef08026c7def401c602815801948da9900066100004fd96a0c805208001cf00ef4080c607ce0c00081ac7bc00420804bb3004720800a3cab9c0018,
  0x803e87001fc8805a08001611993ec802608035a10013d8801e08010bb0157fc807201f2380082060a14001208133c30016b08012080006d080010771cfdd004a01fb28011e52335c0062080364d000c8880048b0710005033ff70006a0c0d44012e025d00001c080a1ed003af88024080003d058680800824ea70005896f3c000260802ce3027a0c8018080df55000b14801e080062b299638802a080e81900569c80060804043041e88803008006472eb86880340800fd3001860828208d1053000024853429442c002608119e7000238804e0803f67035f5c803a04dc28002c08038b7063a40807008010850278a08030080055d2821808038140830000c080263b001dd880460800e8f0023648068058a3c00724cc34800fc080001f0a6040804808003ad00b210801024a8f0002a3ddc7c005008456c005408054d102ae3c804608009a900337881e80b9bd800580800035080028d0e7f190050,
  0x807f31008620805a0801a2d000bd4807808006f708f6e480220800fa30553c8802408105490037b080200801f4b0009b0800a0800623c6d20c8008064d9c007008006850c4914808c308414003a083db9b00012082587c1670014c080580300219880be0806a07000b04800208001fd0aa7b880340822d69000330800e0803dc90008bc805e08000c5080015d0f8aa900ec080159703ce8081140198b802700800a97009028809030db68001608004a9006a1480560f1b80000a01e8ac00500800fd10191a48004400bcc00b008019810018748034080f07700024c81fa0627e8000408000350800043d63201000608000e505988c809c080fabb00039c800e0423a0000cdb017800280800851b99ad8810e3d07ac00ea0800517044d48809e37573c044a0f809800169dc14c00300800fd901728c80680350bc00a00801a890033fc80260871b3900007080468be72c00380800da300300480520800139080017b03cc31000c,
  0x2d011c0112080d1d50005e8806804145800280803f0b007e48808c0815dff000350801e03e4640028d080fc000208000e50800515036bc10060084a84f0002808022080019900c78c814a081ac69000b58806808611b90001a880822b206c00c8daa29c008e251a480030080b0b1001cf881941173e0024408050e3007218815e08008e903f9ac800a080e161000a3880301ac868014a081e76f000f3c803c0801f51034c7480a459704c003a089a60008c020168000608464770002d480a207d2a800b804669801040b7c4001a41a1bc80004086cf650001508002086dc0d0000dc80521c3de800300801279000ca8800888fdc8005a08022bd01607c800a1508d0006608000df08001cd0272f50032080746b0015e081bccf9d2803280802ce10a71d880b601b16c000a08004810bc20880241f23900080080055d5cbc70806a0d4fac00068087700008,
  0x37ff50008c08006f1017818814208006cd03d704807a08005e701cd2082d409df3ef000018805c080004308000e30e9c01000a07d67c000e08009e325759080f0059ad0001e088e59d0000bc801c04e74400f80800269270b3c800c080fc590000ec803a0800713acad00805a08112e5001d4c802a2dc3d800322157bc00600815a4b0017a481907e0fe4016a0c12a0013021588000c6080622100386480425c925000de050604004a08006cd008960804c02401800e04e8f08003c0807fc301151081d408006b9052168801e0801acf00324480280e85b4002a12f768002606f7040028a2d41c01520801723001ec8845a033a1401040436c4001005fe74002abbffc8000c083740300054080360803383004b54803210000e303f4f080240800c9d00837880100a0cf8005001ecf8003a43df3400de031b780002082db510000c48084,
  0x14fa6800060802777001654801e280250004208272a70001548070080ebfd0006fc802608016f9001220801c098fe800200800fe90bc9f881060803e810225cc806006249c003208010b10012b8806408012fd063d508230066d7000060802cff05b624801c08000ef010c44804460b864002228ee40006c110f8800140802f0900074080a008029a1003180805008401c50000e080960800f5300796c813808330c10001dc81da080aa3b001af0802803414000421e497400060804b3b00ba90800e080062f008384804e2acff800240803e33008d50802e03ea0c0078315174006008e47c00483487a4002008008ef003acc801c08041f300183c80660808acd0010b08018bb4760011c1b13d8002e19344c021819973c00060b6170007640c9d40036080cf37008dd8809e7cad4400c008004450521bcc0a008137e7000264806c080089f05d1ec805a,
  0x80ced700189880240803173004640802208031390018fc800208bee800961a61ac006601d180004c2602f80084063ba0004a080006d08000ef0eac15002808db22d0000548080239a14002a0a4dfe5000008801277779c000a0803eff00aad0800c080202d091ba88026080195103deac802409380c0018083d24900016c825008007d3010b2480ea5320e0016e09436ad0000248024100003d08000ad0962950332730c8800420803bd700e8f4800638330800220457d400121b3ea000380f0610006408002930aec7880200878980102020ac4002408000b3016c3480960809043012470801c08004bd25c75880d40804609002630801803dbe00028080b3a5001c50804808026c3001a40826602599400ba46f78000c603ee0c000a02442000140810751000458802808018670173e8800c04263000ea082746d0000cc84d4ab165c0018357d2c0086,
  0x80078b32611080520800f53001cd48030080213500276c801465b5c4006a080f359000450800608005571b077480780802c69055adc807803b40c00fc101acc00ec0316c401060806dc30015188018c35418008001f7a8006008011e702d30880360802969015a64800c1dc34400040f915c0024080c1490004d48038080ab05000974818a0800065080006d1558e10140388660053a086158b0000f480600be1b4001008023bf00084c8018080995300044480060802e07039510800e05c9e4000c079bbc000a08001b16ca728803c163f5000a80a0a40002c04f1d80034080f257000300800e080206902fc8c804808000bf017e6c801c56358c001456dd0c000a085bbf7000060802408002a509f6d8803c5e36e0001e02454c00680800d0f057664804078626400f8039d64002837bc84003008001b70139ec83060e2f980468c2f9e80008,
  0x33bf8007c03009000080804b49000400825e0816e07000934800609ff680010034008008a0808ba900681c80eca9b7cc002873365c003208067850041f880180807b1700170880c49d05c000b40800a57029628806802e7c8006a0862f15000054800605abb800260aaaf4005209ad5800140800dfd08ef3080400801c450a425080aa0808c47000ac480460800c619a3a108060080069d002df080800fe17000ac1c1f8800300800e7500b208806008000bf58e52881a40801369090f908240080132700e010802c028eb80010081980b000168807a080c51d0006948082080006d024b4080326029740118081208b0000e48008080f7bb003b748190026fac002c08017e102936c8030105e8400fa0800d0f107fd081be0820d670001b48060031bec0006080135d007918801c095cd0003c0999d77000018801e6380f4002008069d301f52c83de081b0b90000a08198,
  0x800305022b78804e0801a6b001d94807861db5c01100804efb00391c804608000670cb610800c05eab8001a066764002808038ff0004448018108ad40048ada6fc008002dd2401b0175cac003a080276d002f408026082f9e700026c8048080a03f003f44805208021e5101640801e01beac007e097ab8005408012af002520802c080d0e700026884d4acd8a000d0080127300cfc08024022cc8003c100000d19b7808110024fe0005808000350712b0802418bce8001e08013d9000c0c802408007b5007e54803008000950201cc805c08000c76b29fc8160080cb03005c648066080006b0a47c0800e0399ac000c080202d0042f4800c670dd40016080062b0c6dc8803c020e50001429e498006076c8e8003631e184002408bc04005e2f10780008540658013e08000c1045fec82320256f800240800089080008b0defc10050082800d0006a0800c,
  0x804e370003748010083e507000174810e44a2b8002c65e3a0000635c614007008026ad06174c806c03cc3c00e6027ef002a008006cd013ab0858208002834e0ee4800c080026b34c37c801e710de8001c08001f708003590249010012c9267c00420805413000f4880720b39f40006346c38001808000b31f2288801a1e6ba400780abe240006085cf7d0000288034080027744a120800c5165b8001410000970e07a0801c02a1680042080006508000b565e4f50072080325d06e040806608525d700006c802408000a708004a3019885005030c58c00c637f480045a0800d8b0d5474854e0828d95000730800405f928000e08012b90193cc801608b920000c0800e09009e88800c0802089065cd080180800a9f00a380804208013ed02fab480063f3270002008023d50010708012296a1c0066080206505d7408006080b9dd007cfc80547d9b1c00100802f4504e09c801a08007b503d6b88088,
  0x800dcd00f39481080c505407c201e1a000220800b5d004f2c801808002cf00597c80560800d3f1c2bc0801008006b91205a080087bc250006c081b4cd000f2880281a3e98004808027c1007cf880129093540018080b683001074803845743c00340559d4002608009a90137e0803602c3b4004c0803145001d4c804e08660fb0000c0804a080079fbbb1dc802e25623000420db74400060800071021840802a599d0c036241571802520800b9900202c8184080296500873c80f20853d1f0000688048051548000608d9dc00300844ec70001b4803c0815a5700104c80180d615c00160800c91001a58804206813c003c0808baf003174806c079584001a06164000280421b0000817cde00094c4d358004e08002ef008bd4806e8e0340001e069a240006080035f2837d8807608004253888fc8060c3a6ec00240806b3900036c8008,
  0x80040f04dab0802a04a3bc00e80226a401741ce804004a028150006408054e9000948803e01f0540018076a44004e073720000641d45400420800a1fcadbd0803c08002d70a2b68806c08640e7000080800a856854001a18d028004808002ab01d94880221925c4008a080078b5650b0809e08002773799ac80be4f25b800c208018ad0017ec803a5224e0002a0801297013b548218830194007608883001dc0674480006080a09d006eb481620800cb5010858832821c2b8001a0303dc004608033250004988018d940e80024071460000e08006b906d7d48064026b440030080062f7f542c805a080079f00afc880bc059210008208008c3005ed48006080009d01fb60800e083931f00013c800a08024050006f080540a0308002008029a10d7b588024080045d09664080461800007b0627480120805e2d001ad080a40880b93000038802a,
  0x80003d179540806408015650277f880020804eb5014f84801c08001bb00c99c80320802b7b01c3a880e8365b98005408000c5080028701c5610068d38b90004e1c58a4004e0803c85002c48800c080044fb84840801608054550050f4809604825800c6032fdc00e03acaec03886a97f40002b2c4380004080005912ba0080a80800445017970809e028d5c001608007cd0111a88102080075106c78c803c3d4ab400a20800aab001ff88032080329f000614804608006ad7efeb8800803c66800f403c4e000380801edd0104f0809008023c505fdd0804203f37c001e063f10001e147184003a0eca60006008ef20000811509000a00863cbb00003080745d696800180316a80016100134005614816000d602c0f40060080007108000d3bef26d013411cb9402aa0801ee30ca5a88050162128005e62ca6c004e0868b210001808038,
  0x27d6c004608009070048a8800c29cd00001a08008dd10c3b4809003fd2400120800623d4e1a8800a08002330562d480180803ee700cec48078073d4c027208553b5000050817408004eb1c910881fe088d2db00002c804c08036b9032afc815808000950243dc8030080fd6d000424803001bc8c001e0801bbf06ad4880a008004cf073f68801e2418fc001e0800355080064900981100b00800ae707f1b08018080045520dd0080041766b8002a4e06cc00c60800209352968801220628c000c080025700ab9c80140c22dc0088051fb400240312fc0032080154925ef08805a16168c02b81a1ddc005e08355ff000048802408000b308000e511481100f09332d0014408024dd000c7880920808aa300aec4807c080017f2629bc801e02dcf0004a0811b63001f3480fc080543b006e8c80b8080d991000abc807247f250019a08001c93e248c81360856cc9000030803e019a3c00124d0d100018,
  0xf804c000e0ade70006008002834bc65080f40800b150b27b8801408065f3004ac08030080005908002cf02cce1000a020ea400bcc4108c00ea080006708090080ac859a88017a0800cb90259bc82d2088d96d00007080120800373080046900b63d001603c840002c0807c37003838805e0884e1100006c814a081fedf00178881aa080059514a24c804a01b0b0000c11bb98002206be1400b01cd17c00060800c0b0b795880302c0548011a0cc5ec0028083b081000564802c213c740082080049341536880b00a1a68003008277b50003f8800408013af05b26080382d21b0000a061e9c00aa0801af300b57880e8089e22700007880de08021dd0a3bfc841c081cc250016cc8204080100f00678480404da48c0026080074f39a630801020d6f0001e08011c5001e24800e0fb768001c08004e1085d40804e1aaaec000608152e100013880a8080276b0b8fc8809250c5f400c0,
  0x800e1d03241c82a026fcb4001e08003fb2aba70805208057a100c2dc80aa08000df080010d029b79001608e2e40092116228002208a15c0008080c89500331c801c08076c300038480a20800ffd44bea883de03815400140b90b21000004809403f87c001e03ae30008643f6040036089c68001612b40c00620bfaf80046a9be1c00360cf2d0003c02a1f803c802da28000c0937700012cf650c003a0818d73001128806808016c30869c8802e080013708b974800c0f03fc003e080d2a30072988012049804000408011ab007fa4813e0718b000c008018490a8ff081f40ac3dd900000882b8080003d03b8588040248f2800bc08011e702b720805a0a88b4000608008bd0dee20800a1ec57c003804841c00f408003b300b8a482b408001b108005f301304d001621ff6000784747500024080157d000b28800c2db6d00012,
  0x800283a53678800c03e2b000185a2700000e21623c00b4080690100d574806408033c10006e48006080071f00d9c880861a8edc0010080085f0930b4800e03932000405f7ae00012080217d00fb048002080b1e5000ef8808e6804e4008a02074800620800e090863bc8028c2ff4c0018088b29d000114805a1042b000800801cb5034b50803008072d700f550800a080208900102c803e040ae0004c0a447800021d91ec00ac08002f5080061700669d00d40803143000934853a0321b0001614e4c400360800653004278809008003d7aa3328800808101bd0003e8808248c894000e06d5c8002808fc485000018803008075070008b880380df6b8029808004e11591c880743ce8f0005a08292a900013c8034080a397002e2c800eb2dfd8003c08356f90004c0800611db2c001608004c707b348802020b6b800222170bc003608067130166f88146,
  0x8011d109daa08030080144d00654080180a17f0007205c004000611fa6000140202e8000a080eaeb0016d4806008db9400260c70a803400844a670000788072039da4010a2b26e0019c049d58004e74f70c003c1a45640044080121d0314bc80a208004810ce06880540800c11003a608058056370002008006490031f0805e0f7b6c001808016450320c4804206ccc00020080107b393a00801643d64c006208071c90004108022040d4c000e0d475000100eb350000ec496dc001608005f30075a8843a5b360401f208006fb00e290800c75b7b8003a080955f00021c807a080199902b030808208011ef0060e480440e324c0078080276b0027c4804808030b9017c74804608004cd0976c880b469099000420800133062ba4800c040e0c000c080335b05c2a4804e080016f00ea6080183212d00018080675100d2c0803c,
  0x805abb001a1080da080134300d4bc8046062d900014080185509b9d8802205115c00080a2efc0024084663900028480220616c8001a1b154400240804e1d00057480284fe29400060843f000c803f8e00120b1d8e002d4080035f03bb6880c608430930000b481b0080522700a2b4800639948000740517d8001257d3c4002e0801597218088805a08206710005ac82000800a936bb82c80040800125080026b012bf500147ee0bc004220deb0006c0809bc50001a8802e080ca390002c482120800b030054688028080015d080016700e149000e08105e30004848018094173100002c80060803991002e3080c42642b8001872fd68006e0c07fc0040080139d126414802608000e904ebb081920800fad00208c84ea080089b00d098804a0801d870a3fcc8058023afc0014080074b025f5480f6080007f08000a7cc2201004ca5cc78005a03585c000ea06288003c0800503080050b004a210040,
  0x810b61004ae8808008000f1080029508d5a9009c0800b5100763080704b62700050671dd0000c08005cf017678802acac9e4009c3ce09c00040f980400180800bb9002d6c803208009a900adf08016256ee40020085530900031c8190080d88f00215481dc080cf3b0001fc804608020a102dcc0802c0800e8f0124e8810610a66404b008001bb00ce4c800608678290000f0803243e964002808005ad0122dc8002136ce800061f6ffc001e326ff0001808098810092c08030037d20003c08013d9001d38805ab7f214003008006111cca54800a080002b08000656c7741004808003c721b7908018080e94b000300801408000df08002ab04a9d9002808689800124159a4003c08044ad0003cc818808116ab0000f4801008000b502dce4821c2238b4002001bdcc00581a72dc017a08078ad003c6083c208006fd007db4801608018d7002d90806e084786d00034c800c039b74004213ed180034,
  0x84afdb00044480060843fe1000258804e054d740090c5be0c015008034ff004b6c8158080fd31003ea4800c080619101cea4800a080358100d65081767b0bcc01000fa1c4001208000a308004d50165c100320801b5903be94803a15c4f80020080ff8b0012c880120812b690006048072080009701a8a08018080016701177082a0277e5001a887ebe00024062958008c0808c5d002080801e8f44cc0028276a8c00c002e5fc00f2088825f0000b080402468d0011a7d6b44006808019a900121c80a6080009711904080c808006df008570803008001eb080510801608001a3548cc480a416183400240806c97001f5480340800fa313ed5c80060800f4f0bcfa0801a2f047400060945200096080015b080025f080d05001614fcb800143922a0008808008530ee3b081ec4689a8036e099e9c700001c81ae0800e2100114080060801b410446348038080024b426c74801c0800dfd001f8c8042,
  0x813bb3001ab880363e55b400440606ec00161d92680012089febd00002480122f10c000480801349079f50815c0800b291ad3a8802617a1f40040080aee90021e4800c0800a9300332480440801115000fa480300801d7b006d9c807813c43c000a0801fe704f12880080800d0f23c2b880360800bc301ab0c801e0838f0005a33ace4000a080dcb7003a3880e617ee44002e080019118cc0080c02800005500880805c083232700014880b489266001901713c0001a08f68c002e080201b028c50803c08003ad8a703881160800d790469dc80ba080031d03d448818c81958000e40800233308858806008001510efb48802a0805623011fbc80b808001910151a4803c37d2ec000608024cd01b030809008002930057f08018080061f02cee080a225fe54000c2c56a401e806df4c007205c0900010d838d0004e0852cc002a0800e591b6fc081e210f1540034,
  0x80023308002f901595d002a71c9b000480296000034080002508004250f32e9000601aa54003e029c30012a091da0d00003c8050080e5850067348030083791900019c805e080013908001e7052b0100260802d490022c4801c0941ff700000c827c0f573c040e1d4918001e01cdc4002a3ed9180032080acab001634805e2676a800203ffae800ee02accc00543f6fe400141631d4002e0801319001cb080480497a000200654e00012acaecc0030080179f00301480d2080029500ace8801e080051b3cdde4800602a5f000240db80800300801acf0e61f88022021dec00482c283c004a1000011bf962080a00f17a0001408008cb0027e8807208006fd5e181c808a0801837001f40811a0802ae30010348048081bd6f0002a4845a080002f15f768800e5f2004002813841402be0806c290002a0805008000fb02a740802e080006d08000ef036dbd00120801a030501c0800c,
  0x8000c108000e91b3e1101ce0806187005fc480da1ec1c0007208033fd00985c823408002ab00fe0c805e022938006e0cac395000004802e084b5a1000300803c0800f470ec058803e08002e709df6c807602e560002c0817add001ee880a808396230001b880c001a5580078080f93b002438804c08005bf0043b0800208030590006f4800a08001f7074478800c08001c109e640800801e050005e0812bd10013bc806c082a8b30000cc80140804b430027348078080137b11921c80ac11bcbc0012080023b215da880422e58340078051ad400180801e490c3ccc801405652402620800f4302f538811608018ad00c1ac80180b774c04de288de000840554b8002008004cd051f988024080079d0061308052080a2a900498c8060080bd1900039c801a0800827061f8880361571cc00340800a858b734c803cbf2fd4002a091524300001880d808079b70010388020ceb55800e40800ce50012e080420455bc01bc,
  0x4c7850000608005fb00e79c80901635e400260802543002c38801c08000e9080025905c041003c08000fb08b45880cc08002d7005130809c88f4e8001e766a7c001e081572d0010808086150c7c004608071f50009a880e44c8ba0002c6464d800105e62a8012c0800419051db0801e08032b300d944805414af540072080052f2e0ed88042b405f4002c3f63d4023e0804ce7000750830e0813ab700070c8006abb788003c55ded000400ab5d0002cb032d8006008008836e801880222d804c000e0800b9b01e47880160892d4006e0800d21008c30822008052eb000c9080140810133000338807e08002f501990c80360800b2d0182c080360a646c003a0800f6b007620801e080043f435bac800e4fcf880024080316d0535c0808208001cf8609ac80a408ac46b0000ac80060806c5900aa78802802e8d8004808009e32aab18802a0802e930a54d4815c0800c8302c3c481b6,
  0x439dc00605c8c1c0030080f3050061b480040800167070854802a080534b01bb40864808000bf43f89081ce080ef7100543c801408058ab0153dc8010080018d08001df0a7bd50078b221a4003023a84c003e5ba680003a080501b02a1748092433e28007203656c00a608132410010c880780809e5f0069d8803844ccf8000c01dbc0001008056f3004b60800e65ab5c00060b5702b000008805208002ab008f3480020802f4d01d630803a25f8b4001e04b1e000e008112e5000260804e2e50ec02943acebc041830c21c001208001f300d938801a080335b0157dc8072d21d5000280800199184ce080de086d3e700003c801e08008cb002148800209a16c00280823b73000d2c802008015c500271c80b808001af02b26c81282f6d94009604eb7800120b9c059000004800c02eec400a008002a1008f04801208261df0001f8803c1fa55000260800ae50fc13480ca,
  0x190e24000208ca46b0000588264080017f0800223072281001c080a759000288801203cdd4003c0800e71660fe480120801b31002028802a0800133018b64802a1531e0001208007b50de0e4802c0809caf002d7c804208029650172a082623aca6400120801855041178802c0801e4f0b4560803a085df400021107680006080e46d0038ec8016084417f0004b080440812f8f0037b8804608006cd003dbc80560ee87000d008000b5024b1080f6021eac007e126cd800b005499800220801de100105c80ae04f638000c0802f4b007e908026090eb4001608002a50d2078805c08002592226208214022d2801dc080148d007a808136080079d86d15c806c089769700009c801406e9bc00220805551012270801408403800dc0801d3f002250804e6b943c000e08047e10053f8806c0800295140060804e080016108004070284ed00702469fc003c3b53ec000c030a8c00621a6750002a,
  0x8004b1008190803008015bb001ef0800e08010912da3b480100864a2900012c80ae146778004a131c3c00520800035252d8080902d8820001808000ad08000b30ade510056088319d00001c80907361a402a0080009d08003d7059f7500f4080022d01a9f480060805689001770802008037a9000c508028021360005008006c519a600802a08005b301150c807c0804219006b0480fc10b3b400e6100003514645082c40801ac900e36880d63ad36400de0802e2d0444008026854b540016024d680014081c3df001a6080222db63400320816e5b001bb8804608001a30cbdfc81140808be100476480a408043bd001a0c80b808558df0001d4806e0819499001250800c080524b00065881a40808c5300173080baa51324014e08000131f5300805404a598006004c2a8002611b8dc000a080ea850001c8800c0800c83236fa080680a145d9000010807003453000c610d3ac008608026b3004b9882a608008a50026fc80a0,
  0xbd59e400a0080a2230007ec83120800337bae0a080146f50680018099de800b4081a9810009a080c6024994003a051ae0022a0800dab00829c801c1efccc00023396d0009c0802eeb000f28802a08005fb017b9480520804bf7003c608012094292b00000c8002086cfe9000088800a16db5c0132141900002009f34000420800d6905fa7c80d288c47801e0393998009c0808f69000920804008013c3001ce080061ae614009e15f75800760806d27004164801201c488003801d70800280816e7100010880440e1080023a25496c010e0800355096130800a08068ef000edc800c06519c004e0804c0700f64880080888d1b0000c8800c08001a300e800807608001610ea2f48098081600900013480460800503016d88803c0802e5b001da083da0800c83009cac809c080026b080038f00b4d50046082a997000948805a08ae8630000248024080005308002f504f525006804373c0076,
  0x5aa780004055b000072080308500deb480d4d4c4340070c2ca24012230e9f00078080043f0389208198080118d000d70812a02cdcc01500800b51189654800e080aae90003a08034042e2800140839b6f00005080760800eed01248c8024080615b00036c800e0801b55000d4080be0807af500197482660c011800460800455d5bf04802402c01c001e7cefa800381e54f8004c081b7610010e08050080013d253dc080b80868fed000030811408005770144d881260801ce100dadc800e080be8b001340804201b46400e40822ed700016c8006062b5800ac01f59000e671332400de058948002a0800c897a3a1c804206d8d000580814053000a80801a08025010284cc808206142800120803457005cac806c080afcf000bf4802a081b90d001548822e03bc7c00e40a9b9c006e080e453000328806a080f64000e01ca68000a080a2c50018cc8038,
  0x15f750003247ceac000a068ef8003c162300005a081d0030005ac80b6080051734f3a0805408086870088588010024e28004e4873d40020080062f00521c802862c0640084080184300eafc80b4080028d039a1480780804e5f000b4c80020805ced000968800608000a38f035480b208075e50184f880ba0643a4003cbd3174004eaaf8b001ac191c4800460816bd30005dc8072080035b08005930050b9010a05d8cc02ac47c33c021c0813f6d0002ec812008005cb0d201c802808562cd00006c801208008a507a2b0801e08012df035b74801e7ac538002a052af400d208002818f1c00803208021fb0020b480ba08068bd00284880b41e7340000a468dbc000c51a6bc0012029430004254041400860803e1d00112080d2082d1970000948028081209b0000cc801e090cc210000308024084e3230001c8802c070930002e082cea3000114803008184eb0002648026,
  0xcf988007e0801475153ebc80f4080110b0b049c80f0080005304a424834e0e047801a40289e00008080c8d50044b08012080101f034b5c8022080030584ac6880300a4508013e0588cc00c60f71400036088daa300002480446992a4004e2f6150000c094b8df000028801208007bb202474803c3b2ed4000608311000240800d6966b138804e0803b5900cbb481061a0b80001406c3b8001c080145900eb2084be08080f5001eac80d0080001708000e357ba85006895b50401d408082f1002f54805208006ad86c35880bc0800851022490806a02c03400180800eb100d86c8084080023962c0f48056143458003008003fd02e0d880061de184002437e704003412cdbc009c1e1bb40018080305900c5dc80600808a5f000e64802a1a27a0003206adec00300800aa925aeb484260800d79016f3082dc081cd99000508815008009d91d0b1880602f7bd80004,
  0x821f530014dc801409d60c023e09fa8000e03112c001bc080543b000778802a080ad0500095c800a0806d9301512081ac1df0f80088027f78009208060cd0021ec801c0805b0f00432c80482056440030b6b44c000c314b140006810fd800ea080051b00933c804a4c4360001e08311cf0000bc800608038a701a788803a080357b003dd48024080076da4a15c803e080289f01996080946ccfd8006831ea18000c63511001bc0806cf50004288118080013301c96880f00800617a476d8823c08000ad034a30808a04545400a2082ecb70000c881382882a801360800f3107a124805c10567401781129d4007208026ef01269080062aabfc002c08010c10cbfa480302606e4000a812f8800260841f3f00044c80160813b11002100802008069d300c7c0809408004d5ab1ae88062046dfc006408002d708002e301f915001208002410800871008d49001408592eb000040803c,
  0x80071f1c86f4808202a6d800ce14f3cc01a401cc9c00785c6cec0360080085f0124c483ae068d5800a2080259700320c806008003df004c24800a01f6e000146dda28001608006df005dfc803c03a41c004835bcd4000c0801f4b01061480120808fb700a9c88008080009701772880340808c3b003c90802a1e093c00900805c470041f4800c08038d500d2b48048083f9af00044480260823719000b1881920805c6f00174480420803ed7008d8080340450d8001408001df033c70802844b560005c0852e803ca080003b08002e3282dbd0014080240b00070c80ca080c7fd0002288216080c3c70002f4815605514000f2080319900863c800647b790001008007c30f9b10801e1e8d0c003640c39800ce0800d1f07fda4804c0803dcf003d2c8012082dbcb0000908050136db0002a06877c005a08004e1553688800408000c1080020b1b4801007e080315d0007bc800e0805abb0089c880e2,
  0x839f0100015c807e0c0f30002a080300105c22c817075fb5c003c38d8440084216c4400ca27d75800a8030f18006201ee7401360801d090bcfe8801808000c508000fb34f0390006021e1c00a80802b3300081c80322006f8002e18839400320800fd10029088150080468d03fcc88276080017f01d6b4815608002234aaac0800a83bd04000c29f37c0038080017503014c80041f48ec00540a26f3100000c80381692f4006c16618c00580800c6d002094803c0803b5f0052bc81260800d2100283880c2084171f00014c80e2082ebd7000570804a30868400340800e8f0fa08c80a25953b00066081437b000f0c816428427c01d8523734003860cbbc00280800301208a04800c03267c001e01a928000c082d4d50000c080021397ec00060800ddb010630801c080040f3a0b1880480800e7d009498800c080128f0550b0807408000950baef8801e,
  0x80037308006b90080a100480805f7b010950800c1067580044080002bc838908012083c2c002e0942fa900003080ba393a14003c08002a108f0ac802c481d3c002e0801e4f060db0823c0800d8b07059880300800eb911ea6882020806c770160d482487ce29c002a0805e390165d080460800301596154802025483c002a08007790c31d08022949e9c000e084d3a100017080102d5670002c476e28007008000d335fa18804e080a4ff000dbc802408019cf00333c82d208002dd042e5081200800abd0939b081540800bcb14b698802423c6400030d672e0001e3d6764001a41e570000a0805563001e9c80660800a850125708002d69ea4036602fcc00058080008b0a8570800c3ce658003208001c108002b300aed50030080221b071d7c80906e717c00060806fd3000a28803a03daac002c145c4c001cd15164000c02df54005a080103d003eb8806268d65c0004,
  0x178c58002a0802419121ad4804e2c44b8002a0809cbf000f1c802e08000950ad4a8802a1fbf54001e2e39c8000c0801a2d11df608036080022d4706ac8048acc8e4025a0800277055d508102080006508000c152ebe50028080291106480c801e026ca0000e05356c00460336d8001808004bd0800641006c790018080410b001c68800215001c00ea237880001608006c5004fec813408213c0202086239b0001f8838c02a8f0002203b3dc001a0800cfb001478800c0801a8900524080100df26000cc44c86800060806b57002f64802a5ca918002a080063d0046a4806c08013eb001af4804e08085f900426080ba1baa640056027740001c2cd3a8001e080033526d684800c069dd400c6901098003c08088fd003c90800c08000ef196518802063e848000a22eef4002608010c1003958803008004a37ffc1880182aa13800c006aaa80004,
  0x2eb90000e599aa4000c0d143400042ff8bc00620a7cf0002a080072700548c8012d7e618003065d3f800040b72d000360807b190007a486904ba8cc00d80800757021c0c8044086b9870001948058c0e0040062080131901098880040805197000750803e080a5350008cc80120800265009110801205f1a4000a08001b708002c502230900620b63cc00040cbc3400c8140684003a080001f70e6a880720808771000dbc80800805a0d00dfc48042080457f004cc0803c080615b019e08802a09d814001801cab4003a1521f000260801d210019b4800a0802807001950802a0801b2300b454807aa5b768001239a36c001208123cb000460800a080008b08001c1019d350020080238f008404802a117a180054080095f00d190800409f2f83000018807a0800e87175cf4801823185c001e0808d37000a1880840254e0008a81a9c403ea0801e010159c88228,
  0x8005ab152ce8801208a7140066080052701d688825ab8244c040008005cf43a43c800e0803daf04a108800ad3e984002a08000610800067657d5100240800c950052f8800c080458f008cd08062080c3c004605a5a000185d1710035a05bc8c000c0803f9100042c801a08056ff0043d0800c0802717005fd8800608001514595bc8046066cc00084036df800080820dc5000cb8809c031f3000123445c4002e08007f70081f0802c0800dab041768803c08000e50323e0800c32f2b8004c419b500068083a8110003e080c605776c04420810bbf00063083e0080e1610005b0812a1267d40044080548f000b54806608013eb03c748802e3ecae4000e0a9ed0002e0800443d08f84800e08fa5670000388030080bcab007328803c22966000040820b6f0001f88006080c0d9000c6c802006b444002e0801d23008730800e36ffbc00100829d4d0008f4800c0802d1d00675c8036,
  0x2f5830000e0fbf44001808225310002ec800630030800100fc3480014042c5000220ab419100000c80d808070f9002d54806008040a90083f480de102e40030e0851da900019c80240ca1fc001c0d266c014008197c017810e71402c61f9108000608039010004248034080a1a5000984801408001d309e4a4801208000e309c8d880160828dff0001748006ba7f50003806064000300827bbd0001a0802a1a068c002e080064d02fc1080c2501544007e0804b1f0003708070080102b421b90808a0800c1101980c801e08000290800301120481002c0801d4100bb2886cc06e5d0018c0823d1f000118801203af1c001e0f9958000627b9e40060080146f009f4c803415825c001a0800c6100c61080883cfae0001ead01b40060080025f0391d4801208000c108001af264781003e33cd54001c080580d0238bc804237f0f800680807ba90006288040,
  0x87020700016880200808249005498801608015170e322c805623893000180d0ee0003a083e4cb0003b480240a93a400320250c0011204704c03662295f000440805975013358801e08025ab0280b480120806bbf005d888006080427d0270f480360804739003fd0802401f2c800b818e508000c08000491deb6080c01cf26000200800175425060806008056b10279208048080328d000b3080161bc69c01d04fca8c00ac073f1400260811557003e208006d136bc0024080006506002c801874056400cc578b94000a0808621014430802c0800883002138804ea3f0fc00126527d80010455e68006e08010e700595c834eabbe4001ea02cfc40012080673f0003d8816208013430733bc816a019d5000300c853000280e2f8000780efd9001fa0800f6b015334804024414c0026100a900036080064d00a774800a,
  0x218754001408013190075dc807c24cd74003c082d04003808043e7004d1480360803ec900107880fc080402504934080960801cb700489482320f657000c0081bd5d00033080181c680000961a1f9c003608003710094f880260f768400dc08003c7004a4c82de2ef708003606a5d4003c08038e10024dc8018b2cfc4000a08001610826808044080e63f0031d880520230ac002a10d4000062a61f5402640822bd9000574800408003b30158ac80509a54f402500b99c40186080025134c1a08002067aa4000a429978000609d3a4003e0800de70c2380802a295ba4001252d25800340800e7d1511a080320800137014bb480060cd970005e080157f01001480200863265000164805e082c3e30008b8819a080f0f1000fc480427a3e40000a4c71cc0024080040f2fbfd480cc093171d00000c82ca0af218001408005db1d84508034,
  0x5b40b00012080068560901480700802c39008ae4802a08001df6e65f880900800241026448805a019ddc00060821b8100013880920800b1b0b9f1480c008007f72c489c8142080002b0ec7f08056100002bb8d7c4801c07b39c0002081c861000ed8808a0851e5d000094800c0801d99005fb4800a0800dab01bcd8804808200f9000648804e080009d3b20a48036080034700fe7080f60881b9f00003c81040858d870001cc80221a5a28001208178af0000cc800c080029330b5bc8018080b31100456c80561517e001a20809c230009548008aa9a74004808016c306600480880a57dc700000c807208029e30296e8810440b800017e56f40c027e08007c9100ac880ee08018430029f4806c17445c001408008ad0b5f84800403414c000215c560008a0810f03002d048124080363b042774815e0801bd103f268801008038470679f8801208054a900084c80420399c00018023f70000208025b100a6cc80f0d1fac40040,
  0xaec33c00ea21952800ce096227b00002c802e0802b3f0122a08110b068c0012c08218690001e881665614a40032098be8000c02872000300809fc70080c080220802c8101fbcc801e09c6c0001a06e26c007c0800eed0764f48054080d415007284816a08005db0032c880f4bb15b0028a080d8ad000764815a082ed800185d65e800865ab72c00acaa5cbc00bc080bf8d00037c8004098f8a100000c801208004bd00f2d0803c200000b17db58800e40e0f4004e08002a54af780801608016eb180edc80260aaf7630000088094080021d036420814409069eb000018810233438c00082202f4003c02155c004608002091278c0815214afac00600301cc01b40b9d84031a080015d080033700fa4101a408066b90071f8807c05f400001e08010af0086dc806808225e500142c802a08000d332b1608040047b2000364242b4001a0893800018,
  0x82dc4f00092c802408005bf010844806009453400400807fcd00ac2c800e03de9800480800c610107988090080005308001eb4c994902d6080169702af1c828c1855a40006080022d02f688802415fcf0004a080009708000c101e12500040aa669b00000c805c0625f4038412625c00ee214458003c08007eb001e608006080074b0094bc8048240fcc001408005c900440c8054d4a19c00280801fe700d2e4800808061c9005b948012080015100c490800c818428002e5c0ab4000c08016a9002a6c801e08000d308000df04d5f9002c081ab55001df080040800373046e48805a4ae26c009608000c10528d8801e08229e10000fc800e08030df071d50804c4e814800380bf6c802683797b8005c2ab60000c6080048100e72c80400800eb90c9c9c80060cbc280012033984000e51536800522895b400360961ccf000018800c08012af04b78080ae01acc400360305280006,
  0x805c1d0209f0808e08097430017ac80a408029870019fc806a080184d0127c8804401c550038a0500e4004c080071307d3ac803c0d5e1c00026adf08001002293800180306780008665ff80016080061701cd6480084185d4008208ca2c5000078801e56f0f4008a08005cf00c40880180802e970371e88014041980007008012c1003ea0810a1e5c6c00520885b2b000048803008002f5016b48800806561800784c93a80088029238004403e39000a69bf45401740800ae7025a948284081215d000bd482200835b490002ac809c0806b5900f6fc80500801aa7025eec800602a49000d00800355792330800632784c000e7e585800220800a7b0043148038be0f1c0010035ba40054080014b0800293017d6d004208011a700c43880380808ed300b24880a0b9593800cc08003b9442080804208008ad09897c802001e8cc00528d45d8000e,
  0x2aa7400060854c2f00003080481a4960000e7aab44003a08013d50603f080240800bf50122b884e811e148038a03b024007c08004cf1f17b4800ecc9a1000361bed1c00160801e89009c78806c081538b0004208042080009705403c80a40805e2700de1480460801edd03dff8800c080835d0008d080569ea64c001e5329d8000c2f36f0001c080042500caf8801e08000fb01674c80b4080065b0042cc8002665b30000c2709b8001c023f4000060a9284009c063b7c002608279a10002b08028129720000c6a3a2800540804273011ca0801a08173d500012481d4080077300380c82585b5f440010080357d000cfc8168024d2c00cc0800b8d015e0480b406a3bc0002098177d0000208078047d500028080009d75fae080240808447002b988008180a18002e3e9f1c006e08070c700049081980800161080028300c521020e0800a130c792c80aa,
  0x800b65003f0080fc08018fd0773b8800e080886700aabc8060032efc0024081352300187480d00aca0b900000c801403383c0016084bf890002d0803e0c09edd0000048048051f1c00061b28a8001eb643c4000a05ed580072082141900081c8036098230500001882641ce5d001c40820a25000328814a22db1c02a608076730011f880780cd16800400ace780060106008000e0ef444000408038c5021d8c805a39de00006e17de840040080c6b30052a480da0392b0007888ea0000181b1d500028c63a800012081a5df000f0c80020800e950054e8800a083bb4300066c8042080253d04bb40800c08019490009488002082cce3000124802415d22c000a08015c10b6d78800e269704003a03cb58004806e778003c105f300056080478701354c8064485c4c0018c3d5b4003c08000e508002870d0fed003028c80c003c,
  0x802acd007b5480120820d670000908042097b93300000c80aa7aa208004207dd7c0022080015d011370803839866000ba02d514003c08001250327bc800a080006d08dae0802c080652f01ec28807c083e057000210801e11b9d400860afd780046963684028208000710800265136c3901200800acf005d18808c97e9e001ba01d06402e2080017f00cdf8802a0a048f500000c80620ae4f0000c6949b8001e080013901a4ac80403c5784012e0590600028082ca910002d0800235f11c0006080003d05d80080240e1368001c0804729000d80805651bd1c000608006472017b880060801e4f000c1c801e3be48000460800685c0fd1480080302fc00c008039e5006b6c809408016e50c2f948056398e70006a0800a8506f0cc806608047050182d080800844aa300005082e6080464500045c814a08040b70074d0830801ef80003429ca480008114d580004,
  0x1cd7f802fe087c487000024819e3363c000380800551091e50802434dcf800a808029f30231888018386ed80012080007f6cefe4803408004690032048014116a8c000a56d5400006b6ed340072084634500009080981ff5a0007208566f900004482a0281054009653ca500034094ba210000188030080015d080029303dc9900b408003731031a0800208004cdad8364806408618310001148006080855d0003a88002125a3400660806f9b000548801614b17c004e3e757000320801cf900cfec807e081e1f3000310800a3fa88400200800199ba1e7c804811d67401861381a0018408001250ceb088072b6cb5c001408118ed002ec4802808059d100156c807e08000bf080014b229201006c0817849000198801e12a344001e06f3f000320803dc10007cc80420c5528047208018a701baec81a0082a2a500011c8040080124100381c8020080031d03dad4801e0801cb7074368800a,
  0x3c060004401e48801080803b210019b881e403924001b209867402bc080008b03a3bc8006285b28002008003d7003db88034093da9b0000308008573aa0004e082de7d000134801e08103e10002988034080bea90005a0803c0800bdd02d34880323acec4001c0800ac1109e6c80ce0807bc7018d70801cb2828800300815e0b0007f880020476a4004808001a3061474803608027d10ea6e8806402feb0009c0800d0101b88880d20800d214a99f4818e0807a5f0028d881fe080411500037c803413a424000e084d5f7000128800c080f01f00424080340800c41900438805008065530195b880160787a40038080259d05bf548016080161b000ab080421b1f740050666bd4007009401fd00003c83a211dbb8007208011a50024e4802408045bb00981c8002328fa8007e02737c00ba8e1b58006aa0baa4000e06cd5800060358cc0070080016103e574801a,
  0x24151800da04acd4021a01ca7000c824de20005211832c00021515e80012082169b00027480700e0acc00120800ce503ff30805a08028f7001224804808019930c6b1c802408001390800407036f9d004a08008cb0053f08028080021d3fcf6080120d93a400320800a135adb28808e075f0c057c08010213f4d7c802a080047f032550802c04bce800cc01b040007e08015d71c396c80181aec64004008a042d000024800c0a1619300000c8008085e5c001e05c2300046081d4f10000cc8260080049d01a89c801808bbe2900001c809001a16400060801933029cd88064080004f08001a304104100060a9ac4004808000c1080028102ffad0066273498001418cc5000420800c9110cf34801c70ca1c01e203f610001e0817abf000244800a08002f964a820802008005cb02246080300803925004c4080780800a670ac0d080fa080045d02a3b4801e24c660000e6efa9400b2,
  0x8118c9001d88800c081c61300033080b008f051d0000108054080545f0005a880f64ba724002a0803a31000e3880b408043f101afe081f81857700022088f1fd00002480065af2a0003c14fe08000e080172300d9c4812c6f8fd4054ac836a0003c0e4348006c0adbb0006605d75c001201d6a0000e2a1664000a08004cfb90010800808002bd00896080100805fcf00b64080b408019db05e9f88042cc63b4000ed0c7380016081801300012c8014081959d001e8c802a081d13100059080c408032800140825a47000e208036080010d038bb481c2081503d0002508214080149f000b58805008053ab0065c88006080103d035584803408747eb000054803c08d7e07000084805c034e9400220800a574908c0801402234800100a438800121095cc0012074a90006e08034450018ec807853710403ac36432c00e6080d6610017c080a8742c10004c,
  0x800805001f548018080b10700034c80461e5fd0005620874400360e1448004c08007db0736e080ea1d720401140809c9d004b3c8030082c8510009e4801a43bef0000408003471ad5e8800c08000a7213bd0800812a7e000841e60b800f00806df70020f8806c285260002e08006f709042c80b0081662b00114480220804445000660824e080376100098c80460850c6b000048801408007c9187bb0803a04c44c00bc08000a70208dc82100804297005dec827a084a3a100003080060800089d05bdc805401cb3c0002091c18008205e4dc00180800dfd004dc4805408068b1000e1c80600801069289194804a775a180024db6ee000a20801bc5004fc4807c084679500006c80960801c2d0014b88044179a7000dc0800409015b88823c080ed5b0034408024388718001201c51c00360801079022e08801e08024670014248070080041907d21480ec08013bb107b24803a0800043063f00800c,
  0x2698b4000408001eb080025f01265500120800a3d04341080020820eb50003948022084caa5000048802a37cfbc003e03cfe80076079a04004e080cb65001410802c0512d8008a0a4ca4025608001c9019f688074080db8f001850801c08004cf020a4880f6717594003e080248500451083e802efe00110080040f004000800c0803c010022588054a664c0000403b6880026080142f013ed4805a551b5800220802a6b0018fc80120800e2f02349080481a0dc0009c08029e90039a8804458f88000cc5e2578010e0802429009ff482820800b23271cd8801e0ee77400280800b110017f4801a31e098001c08098bf000c9080aa08002e7005ca4800408011d701be64802a082ddeb000060801408003fd00a8c880b20801c130020ac8032080179501a3908070080008b16b51080ba186a14004808001bb00bb74800c0803cd102f5ec805a0d1b8003745be06800160800d87049f5c8050,
  0x98c240018107f9c010c080009701a64c801432c41400882e8ffc000208032c90298d88022050c0400b00c466c005e080808d00073881b808034a5005858823e280ecc00060800b9b0068d0805a63615c000e080b50d002f20804008036e3000420803e08000df08001df02927d00c6080160900189881e602d0bc0004087f8400300840d0b0000b4800e4ef2d80046101664005a08002cf0dd4d880d2176db400500800f7f048124807e08006a12aa28880280800c7700c648802c0803f5f003e20802e40241400980c179c000a08201fd0004808080080000d1f1a808046080062f06e6f4806c08030790062dc800e08017d5058300813e0800ad900303484f6083447100043880c208003b348c4dc81e608003a1435c38800408008a5b9004080540290e8003c0802a8b00ff60801418e4e8002e0540540044274b7c003a08008c304dee080360801aff0013bc80363b5fc800b6,
  0x2683ac000484f3cc006208002650800337005ed9001801b1b800760801ce10078cc80260801b3100604086701061a00014080072732fba8800a0808c1d0002dc8002080035b29716080220809fc70059ac8074082db6500006481c208005090e5c90804803f9a0002a20314c00180804253002df4800a03bb6800240800049103e008012027aa4009803e62400640ddeec001e08032590298f88038080916100804880940800281aee550801a057394002e0800f95322f80801808007731250d08014177838001c0800557468690803e086d18f0000a4803c080006d08005db04b6bd041e0802c59000cc0808c0809b950011188022080033503b16c80844375140008033b84015a08000b3080058f035a19003c0962a0007408014cb070e388010081ee1d000618804a085eeb500002c805e080001d080091d09e149004a0431e402d0080708d00a45480100829a370000fc8060c4f3bc001208019450e45d0803c0392b80026,
  0x800b1b08d0608032bed99c02f4370804006a0800029089d0080300b12a0003608000611bcbf4803e080002925e418800603320c001609c480009c0804ce1000cd88014320ba0002808021f106ebb080020ee0840094080296f0009b4809035b50c0074080980500c2a480ea080571301cad8803c080065300533082440802ccb000af8800233fb8c0028080044f07b7bc80300800fa3008de480c6082590f0007088008820768005e6e3b8c00080800959002bfc803408008830041f4802a080013d0114f08042082a5230000b480ea08032cb01111883ce080266902607482400802531002f2c8042080033b00935880280f9588004a6114f4001e08132af0016d8807e08001c93a1bdc803a0801391000b888018080413300ac98809c08009e3001b0080022cd6ac000a08115cf0003488014055b4000ac08670d300013880a8080018d799c0880c67f1274001a01e248002e0800db719800c8044,
  0xbb0218000608008bf012a5c80ae2d54f0003608028bd02e974807e0b40d800ea08009ef097d048360d388040020080a56d00474480060804a03013f88807608025270e1edc801868a9b400442c9df400044b5c7c006e0dbf400072025ed400a208002ef05822881bc08002a50e9fe0813c0800a2183bff8812209156400e40800a7f02324c8064080030500fbdc801e08009eb0020b8800e0812a7300037c801c08001c9b0d6b480541be01c00080800239036fbc80060801b3b000f80802a14f1a400cc090d0b7000044809c0800bb710fe6483400800aa919923c80061768b0003e08005c900e61480360808777000c28803a0803bd10009fc804e08003b30540d8801208002650a8ce4806608001190dcb18803e081bf3d00083c819c0803fe902400c811408001d308002b300a5b503682b354c009c456e540036078658003a080059f0774fc800e08012d100d89880901a1178000a08543d1000204805a,
  0x251b80038066058012c2325d000ee11c6340510022eb40216034cc8000235410c00a0080022d0bc30480146225dc000c0803d1f00043c801c0b38440032085598007202a4fc0004081bb9500048c80140802ecd0aa09c80405205fc00060197280038079988001e08766c30000ac801c125c9400266842c800700800053080028723b0f9003008022e5016d28815e0938af7000014801811cd7c00fa08061910094f8801801d5c8004a0800d130107ec802832fe1400309d301400a808031a900a344803808010510054d484b6080107301d12880a0080082750377881700b5efab000008810808aefc5000038800c02753000060801af30919c480760800c31004d88801e080003b08001b70501e5013208126190006a8804e0800e0900225c80480484bc0032080669b01bfc88010080051703e058807a463ec4001c0334140002080069d01a8288070,
  0x8001251b9b80800a082736b0004ec8012080011b6a3788801a56d3c4006008aab0f00008c802a080021d0800371029201007e080011907b1f480523841e0002c08008bd2633a8800404080000b02a442000360470e4007210000ad04bc10814807cec000322d82b400220800269035538802c7fa9c0000608fe88b00002c80100435e40072080a829002f1080420800ec30087b480860800013131560806a54bdfc009e08001f302213080780800089045be0824002e8a001fc05bcf801aa53081401220805435000470801608019cf009894802a0802737001e3080022ccd14007811497c001811baec0042473578007808046f9000cc880be0804903012a14806008000f109a164801208003d7011fe8800e0800b896c540480a80a80d400d2080ab5b001018803408020c5019260800c0a63c80030029d4800a208256ab000c24804408104090005e480120811baf0006688040,
  0x800f43001588812a0800c31036dd480260800c89004588804e080420500106c801637c1700026080026507968480ae0a26dd7000008802408090fd00086080181dd7d0001c080047f0108d880660800ed15eb5f480a808010e70147e4804e080059f023b80812212211c001e0800065090a0080340298380066b94d140020080095f0030dc8040081c06d00098480e61f27c005aa08000a7080010f0b15f5002c16a8e401ba14b62000080802f05009130800c08007e1afb8a880100800a1f0074b880144d143000b27ca6c400180808e1f010fbc801e189f60004808000df06c2d0800e08dbcc00160aa6b800e6080092f0b5fcc80780b6e5400040810645003bac80aa080d77b003010814808007ed002d608128080360700ef508004081c05d000558801a080b8f7000f2c809a08005ad04ff20800c1226e80018080d50b003fd886301175580080081ef83000118800a15ef6400300801a51001d048002,
  0x8020b9009f088042085bd1100005c800a08018670050d0805c08007bb1a6878803a0491f400fc080925700560484b80823b7b00050c80063d15f0001c08566050001988002080057721d54c801e0803b4501b1a8800a03a9d4003008004490091ec8024080e0d5000c0c800e08057610130c0803a080ce93001554803e09115270000108046081061f00041480ce080238f0092a8802e08004bd002fac80a8080189d006ccc803008108b300021c826a36e988000c157a70000ebe559c00301d78fc00340809ff500858c805a1a86f8000e084552d0000ac803c08004a90c58048066080e071005ac880dc0804ed101770080c6080b8af002b4481100968557000014809a08000472efda080f6407ff4001e080002f0800283092a19011c0800da30019c080b40800649654b38801c0801cb50053a0805608002dd0e148480f006170c002a0802e010058c080b208021c701de8c810808059ed013f4480140c766c000601d0a8010e0800061028fcc8042,
  0x801145001664801230c0500016080092b01017c801e080138b04b3a8800c06cf9000082807c0004808015492dcc5080fa331ee40024167394000815808c000c080733d0026fc803490774c005007301c0006da24480054080086900ca7080240802e3f0005188118080026b06a0088014593c90007258192401140cb2f401da083a31b0000b081b40a96f800900809cbb000ee880082c5c1800040c80d0007873b960002c08333910005a8802408000a32105808028049050015e16a9b400a008000bf0802a4819a74980001301f85a001440802e7f000798801a0801c4b0066ac80101a5aac001a0910b5d000050802a08efac002e0f2fa000360800823399bdc804e03c348034219667400300cc5ac00b008005f30632b4804808011ab0122b480483e2d0c00480b97ec0006026db80048,
  0x80128f0903e480860fa57001f8b914c0004c08019c700d338814a0833b690000cc808c1a6da401da0fc0880034468660001e080a8c70004ec800c0af614009e082e2470009b080522c061c0048100049d0066cc809e08000d308006a301fee1002e08004bd00b1b481bc02313c00261318c000c00802c93000740801cbdf67801164bb434031804b10401cc080076d1a8f748086063958002e0c00e4008c0810c9f0002bc81084b8dd400100800fa7010b6c800e03a028002208c03400240422dc00420800a9300205880080804997002d888048acf9b8001c08049e7003ba0800604c224006808784a300003480640806371001b9c800c080163900b43c80da080103f1da410803c571eb800101449a8000e080067f02de8c80784304fc001015429c01da0800a31001ff882b2080d56700048c84f80802c39003cb4803e086daf5000058805a,
  0x8001a508001e70232810036081d75f00060c805a7b0ae000900802485000fc0806e08003a1006d84801608778630000788020841768004e96da840120b8d4dc002411d52c000408003ad005a0c802a08000650263b880540bba70001e080a2950002c4807208059f30067b0800c08016c30038b8803c08006fd07ba20802008002f9010de081200804b5901252082520807d390021a48060afafb400a8057fac005a19a678001001ed08001ea1a4d4007e08003f5017ca083920803afd0014ec8144083235f0003a480280800b2307002c80540801b7301350c80485d1e2400080800c6124c71c804c0803a67007be480240802f510008dc80621b78280064096390000c4d9808004201b86400180812f49000114803002c994000208005bf003100802e0346d402a8121e5c0082701d9000e0c870b00024080069d0483c8803408002d7005ca0800c0804b43000d388006,
  0xaa4e4004801c02c000607e2e800080a77dc5000008804c080586f00a200806814da300048080e3ff0017208028080010dbb701080b602971c003a13ffb00044080726701631880100800dc91606c8806208004692570d480160806e9f00088880ae0807d8f007d7c80860806ceb0014908118080ad450005408282080e8e100072c802c11fd74023a0809a4b000fd0830477f9e8002a019bfc00201c1ecc003c08182a50000a480240806ee301e1cc803a08022db13296080200802ba9003b60802808002f5080038f0195f100020287fc000c0802ce9002464805e9de708004a080dc270015d4804608040a30436f88044080013900e47080180898789000020804008085fd000f60806608002e31ed49480ae4428a8007208010a5000dec803608000bf0aeeb8827e01ac5c037c08138c700018c808c0526c4000c081087300011c805a0801f01003650800413bc78000e08216910004b48058742b24001e,
  0x75b6c800280806f79000228803c080267b04a40080442925e8007008004eb003d08805a080177b02ebfc8012080041b0ce040803e088c0400425b4540002a20df8c015408015f7193c8c812e207a48051a081b14b00024c80ae080007104c668800808007790070a8800c081037f0033b0808209eb89100000c80440800821054efc8054056b340004100004905bca480845143d4000e080008b08001153e6e71001c17d258005c0804e91001ee0801ed9294c004cd990a4000e0804eb3001eb080100800b930a9650800c0825771000108801e08003d10051b480060800be10e4a5080ba08004a908007610033b5004a0870711000038816ec03df4007e08091f100041080120267f407bc0800b7b00a64c80160f0ca80018080098f05eff88038080224f0007588004059820002408004450044e8806c080074f08508080140801d4101feb88088c0be9800380266d8001e0801051161cb4809a1a4f180012,
  0x8004a332e13080820e1bc4006e48d7900046080296502d62480020dbe2000040ec538004e08001671f286481160800bc3003110821c080497303167881ba0478d4019a135e50003009b4b00144080010d065578803a01bb4c003e082982d0004e8800a093c48300000c8038080c9110001cc808208010030521708086080023300bd1c805e080d5df002fb88042a9089c006808014d500302c80606e63bc002208006f1011c7080860812dcd00037c8046080d3a500013880120800053952644807208009a903411080360b0244000c0800773982074807804dae4006e01c34000460aebdc006e0897b4d0000c880be08188a500021c81202386140164252b4401d20806b7500a410807a021a64042c081b03100008c803a0801a350988b0800e5f00fc000a089dc0003008006bb2a62a0801461a0a80096096aa9d0000148054080103f02951c8022024c60002c,
  0x266c0002415b9d8004628cbb400c208370df000538800c08038e30004d080540800281096f38801e085345b000124831c0863a0d00005482f4367af4001e080025f5133308032031844005a0801c4f015ec8801621a914001208001bb45b6b880c2451b640126a63138024008003d11b981880060800e1d0029a4800a19f1b800480800ad976c7e8801e693ef4006c01f4dc0018081babd000dec803c241fd4006e05f2f00006080092b2c7d4c805e0857a5b0000d88212080142100112c81260898d801e606c9ac00be0800f070217b0800613b474002a0803ca70025b08074129448000408678b50000c0802408000c15aca98806602e6bc00360803cbf000540805a8d69fc001208001c104f908803c5a99300012080013308002cf0549fd00c69c18c00038080aeb9002650804e08245c002e0800cfb00da28809822c658006408025190009608008,
  0x80bc7700015c8042080068511faa880020802bf90099dc81f09b8e84004a080003b7fab0080660815d401980406cc02382f98ec0084b2653c00c002568c0108080e6630062c480c294c9b8008203617400120800679036e70804e19392c001e21d9f8000e080037702e54c804808058df002e648010080b75500648c806c4993bc000213c090007808148630029e0801e080013901a3748096057ff8001e08029e901d61480120804f2d003aa8806408008279e2ef080b62a7d440028080038f008f34819a08437630000a08172080015b0202ec803c0220ec0198080008b080033b087edd00560800b0303a89880b408048790013c0804e080016108002f500ba1d00580869d3f00003c80ea01d820021683ccc4009202baf0003c855488003c0286a00046080003d117804804203e85000960803469000bf48018103cec0074080aae90010cc801c080d945000354804a,
  0x80152500e6908028080508300408080d20802635001adc81520bdce8046008000f10ed1c8801a4730cc00062f4088002204aafc0024042954003201f8b8007c08189b30005d0802c0794d800de0806db100155c801ea76b00004c0807169002b98800c080013300eeb0800c08000e907042880140805ae500151080286a1f40000608025b1001cd4805c08abac10000748142080dd9b00028880f8cbe8f8004211d7cc02220caf40000608023c502a5bc8028080cfc50001a4800c080044f00624c811612dea00016081be990000e48224080065b10c55c82aa03b9b8000c08008836332408090087f9b7000060801e099161d00000c802ad2ad700008080063d07a48080a604f26c000e4eb138000408000d3022530803c0855fc90001c880060803419045e1c8006080109d024780801a0804b0b01b5e4800c0801e490be90c8042023bf000a202b2dc003a08005b33d3848807e,
  0x80013d010214807815d75c00a808003d70134fc80d208000e3cebd788148080ba7d009d3884a60e31f40016080028102d1e0800201c934004e1345c0003408642e3000108807808df48003c0800a214163d0809c04537801e2080526d00206c802808000590a7184800e080f1550001a8803a1a6d6c001a08d5b030000208082080dc8500303c800cb5c32c003c30000037b708cc020024b2400580879add00003c80f0677a3c0008080211301891c803c080b885004274801e3fe228007e0801b5900ad748022080062b0dad78800c01bc60002c09d5fc1000008809636a2c400e436c674001c0801ba7008d5480fc08009f70168fc80b085203401da42ba10010e0803dcf01185481ea080657d0002a0801e080fb0f0004148002264d6000460800d0f0073bc802c0825e370000748016080020904be10801e0800ad919edbc802c08007cd08c72c80400807b55002004801a0a2818003c,
  0x8150e30003808046080429701487480201d186c00ae09dc33500000880480800de701b328801c08001190410708108085f59900018080da0802fdb0a0c6c868a044698004c3643e0002a0801a2100411c80261bd2800012081361300250c800c08020b10a670c801c178dac000c0802d43005d8480720393900008085f3410002008010080204d0941a0800c08007c316186880120801e6d0a2474800e01aac800820803a0306b2bc82ba08019930032f0800c08090430060e880460813f2b00212480a80800ef904671c80d2080008308000ad02659900683fb0a803ca08003a9006f0c802408003a1007a948026190880004c05bf0800c2021efc001021a224019ea8fdf8003e01d54c002a075bc800be080298f00e4b4801e08000e37900808026024c5c003a080044309fcc0800208015b5002cec8048103814001c0800cf70552e480440801a0306f37c80185c84440058080010db64cfc8020,
  0x1d8d100024080007f07c038802a50f39401f20800dab0013b0813e08024f702d1bc8002080226705c5d0803a0dcaf4002c0802ccb00113c8088080463d002154801a086ed8f0000208004aa3118000608000970800101018b95006e0800949214130801e0adc0c007e08002ab2b3b08803c310240002a03c1ac0034d3e024007401db64006607627001f608070cf008424800608064430038b8812e9a3474000608050b70076f080422c5514005e08129af0007b080f21b3244012a080c59b00040882040801763038f10825e07155c000e081a50f00063880ea1253bc0018268b14003a08007eb00f960800c08077b30029e8807436d2e0006a08739c0014080a6d5002c6c803c2a770c00060805c89005e60801e02eb940084119d44013c76c50c006811ea7400b20837b070004b0801201a27400061dd78000680d42d00018,
  0xc94f14000208049e700c358804c08008510055808032a9e5bc007208003731139188070026118001208003f5129fb4804e0807b3500dbd8800e0800097080052702657d0006053c50005eaaa42c002602e8b80012080011b01b184800c03fb0c00100800125049164807a0801f4b044098802a080903b0001c4804815124400300b4a0c003008034d303811c800c02b3340048d7ddfc004e08000171207d080dc516c1801ac080029300d16082dc0805957000508809c6be5b0005e1e97ec00a29568b0017008f995f00001081b67ddb24006408004a36ee4ac800e08006531e9700805e0854f6b00033c805608774b9000038804601d4e40012081b0b9001548800c5c12100042080302301799480140ba9140022080a6df000360802408021e9000708806eb6b0fc002802466c004a080011508001990170a9002803b118007e0814507000294827608038570139208018,
  0x4e8874002c2c579c004206f7c001440800d0389d2c8805a0e6d1401540801fa501db7481700801d23000b2480240251b400066f3f280060080094f2933a8800c08030950004d080280800679468600801a080587302732c809a2bdb380084080d93300021080620822e9100010c80822e24c80012085ffc50000b4806c0313ec004a2782b800308a73e800780885a2300002880120800d1f7bcc2c819c0800bb758ffd48306080d15700018082a8b76a90001c0869493000108801a08019cf058a7480247e9a840090019ea4000c08377c30004c4807208762dd0000e0805a01a3a40036080a8c10004c080281395300078080006b027f00804a0809665000364806c080035f03a5ac800a08ef80000c08001bb075348803008003df0b5ab88012080f38b0000fc800c1c0c8c0032082ca530001b8809a08001c184d4f483ce080f86f00050882d40800a810061b0825e0811ba50002f4800c,
  0x8017ff00e7cc82a03c90b401040f56d4001e08006830023e080104875c00060080a0e5001f8080120808e7f004674806281abc8007825136801020803e330077b48036080163d00146880100802ecd0110b8801e102684002407d724006c02c91c0020080071304cb148012080042d0084b8804e90d634007cb359ec009258fa2000ac28a8f800200bf3680118041688005086165800062178d400b8088a4c02d601c2f001c483d29800600c4f88008208031090035dc820cd37e84002e080bd95001110802c08042050043888046029994012e08024170256d08024066e68004e4063e40010b4018c006c1a85cc00060800b893209e880420800853004d7c80320800d0f0019c080280afbf0003218c9ec00041de92c00c20808209000e00826e0b3d8400ba08004451f2ed0814a,
  0x8576f4002a71b6b0001e069a74003208182ed00179080780953e001aa0800edb00718c82a40800355005724818c08000fbca1c6481ee08027e3010f30801cb7778800141d1d9000e808013eb39e8e0801808036af001b9080361d00040024069ef4000e080a3af001fa0802808006230fc1b0800c080155f1cedf8802c08ae7c30000208060bf7820007c08041f90298c8805405e80000141e099800600813c15001898804609d95c000e16d450000c084ff270000e881682d4ca80028144a6800082b4d08004c0e3070011c08001afbac3f8802e0800a81001d1c801e0e1cc0001a0ddf24005a866b2800580348a800262234cc0112081810d0010c880c60837991000354801208003b9289d58801208002334071cc80380802abb07771c807c080208916a60480380814add0012bc803608020b900116080c008007b5006fe080e804527001b6,
  0x3fa840064080f8350003fc804e1590a8005c080002b0d3d6080ae394ed4010c08004e10127a4807e04941000186ee8c000081130f00018080029503100080600800101080011b10cac100c6080013700dd44804c0a4a51900000c800e19810000340247980020022058052e08012c10142cc80160802c57048210822a1517a4001e08e36c9000040807e0803833000a3c80a00800a6f03564c80900800c112a9b04801a08002ef6dc6d0803a12cd8c009c3303e40042080001396bb80801808005b30cd170801201be94008a08002593830888014be3430001c0800097021498803e080055d02966c802a0800b9b1f1fc8801215ac0c003a04e510000c3013f8005a54879c000e2f6fd800240366a0002808216050004b0804808091610005408014029398002e0800eef005e1480b66b3d700004081b3470000a880060800c5b0bb31480180765cc0024,
  0x800e5d001b1880320d88bc000608304cd0000c8801c0b3f40001e04fb9c0024afea2c0036080035f0b77b0803210c42c002a080286102d208805869b6b8000e0802947004b4c804203d7f8005a0c8e69500000480c4099f6c009c0800e1d00189c8002119b1000fa02cd9c00bc08009ef0bd66481a4c2656401c608000c50954f080a84df040003008036ad0005a0802c3455680022d2cf2402180c904ab000004800a08009fd01e480804408086f50013a8800a08111fd0005c4805a12c210001a78fe0c01ba080008b08000b5313969007a08006bb005a04808e08001991d51e8804e6140ac000208081050072088072104404001ecde568002a080421f00260c802802952c00c6d3b67806bc1cb110001c0c5aa800080800e09011888800c79e730001608f2d40002082737d000b8080040800dc9002bc8802a08000e50928ec8014,
  0x3f9f6c0008080ea190015948004080214f003d5c803c0801e01013d34802689c3f80030440c6800240800f0d001730803035deb0001c0fb65801ac080176300356081861d830c00de059b280070084791d0001c88042080181d0020dc83b00806c3101670c82260800f470ae16880b6080071f0044a48010080023302682c802c080394102609c801c030dd400241ae11c0018086b4af00008480140e45ec00342b7fc400360801c3d000918800e15b98c0082b8d1a8003c080007f123960805685592c00182a4f64001c0805a13000dd480c804e23c0040080204d058734800e09d1e000460800ddb00aa4c80720221d000d404d338005a024d04023e087198d0000d880ae05be0c00260800ce301897086e203234c0012080033d0ca008804a33db1c0010080021d0303cc800808043070040dc800609bcc800240800f7f357b908004,
  0x531d80007a0800ae7010a9c8058080017b08873480360242d00050066a70000a08049d300dcec803c037ddc007e0800d131b65e880b608008f50bdae4802e050b8000d4085e27f000028814e09c204013a0726880052116fac0122080030503fb6080360800e2700194c808206b97000120800e8f2188d480500803d2d01d8ac80b2127c08037a0266ec017a3132200004034ea8003c03a92000b6264c44003c080d9eb000274806434cf8c0044081387d002e34801c36f72c00261eed38002e01b3cc01be0804adb008b1081fc53b788002a080279b007fbc803c444e7c0030769b2400500812ff5000c4c809c0801f75007fdc82a408294850000b482060757000064085168b0001c8802a0800191046f1480120818c490000c0803e34d1f40064080042702b9bc80500801a2107dadc80300847dcb00009480280471cc000c,
  0x80067f4b8c208004080319f031fc8800e0d7e8400100224dc008c0d495c00a608d24ff0000488024062f7000c2080060701351c80c60800373240aa080ee065e8c016ab345b00078080011b01c18080160ec58c00900800481079794807a0801e4f055640805408006cd0668188342082daf900038c806a08015650525c0803c080076d1859588030465228007808051c100385880301b40680054080217302f07080240800493129cd88050080015d0800427021f99000c08035e701d1b0801205dee400720800a1f5e9f1883a2080ca370014448040080003d17955c80320435400004030d38000c0802ac5034aa0801e2f57ac003c0805c39028f2c807408d2b1b00001481200305540016080088306c40883f6080035f08008e1004795008a080ae6b006678808a080032b02745c80b603ff8800120800199080040702db55001e0837b730002a8801c0803ae5000c0080660231540026080006503e8a8802e080023b0068348006,
  0x2b11b000c008005db04597081b6032414014e08015b50bcad88048080023340b768806c08002a5006ba0806c08076f1007698802c0801f910145308010394b3000360b364c007e08027e3001ab8802c08036050005b080ba08045ad033e8c80220b57280072285a2c00f208075d901ba308136087790f00003c82608b1bb4004c191ae4009c62a00c009808e83f100005c800c490bbc005e13b8d0001e08005bf067c2c80060800ceb001b78803247369c002e0802af1009ee8810401ce8001920821e4500109c8058196eb4000e01a350000408000bf1583e8805a04472400541fb48c00ec041f6c024608005d5039f58802214facc003201cb2000040801fa510ed68802a08039010007bc8008080ed79002d9480060b3c38002808006172bfb48806e0805ebb00e60c804c0805d190022ec8390060f3c018822687c01300805419001314801a,
  0x849a8f0003d080460800eed0051fc80ba0802b97000c90800e080017bd016d4804e027088001217c3cc0072080760300185080424cea4c003c02d094003657bee8000a73ec9c01ce080007108000c50254890012850e0c001e08009350033a8801202b3a4001407e43c01200bb8a4004c02d84c00320805455008350805e4455e4001a080006d027a40806c08bd91300003880668e381c007e08017410168a08180080305b001ee0831e08004bd006704802a08001eb02a590800a08286af000e9480ba080035f0228a88078309198000e08002ab0800443007395000a01f9f800180800a3900be08809c1aaf00002c0800133080024b073599004c090f5f7000030803005d0300030080254f000870800808011050070408024c5e328012a08d49bf0000248188088b3d90000bc80cc0824a1900022c80540800be9036a6c8028080251300543c800c0802ba30712ec803606528000600b73c00158,
  0x6b08c005e08001670c82c8818808005511846a8801ed9ee540028b459dc002c027ff4009a08028610532e0802697502c0054081829300173c805e08025f70006308042cbcf94001e08017230f5bb0808608112a5001564803c1e7b2c01ba0809a550029b8811c0802a2f07f180804608001c914dd8c8014132cc400580800d3f004374830c0868ae90000cc802408a394f000054803e08000ad9ec140803090b42000640d4178013808c80470000788156080163d00dbe480c6645ff0012604992c0056080074f02bd18803015de68007e0800e2f00410c8006aaccb000540809ab700518880b80801bf700e7a88060086988000808000a3080011b041fa9006608220250000748024270bb4000c046dcc002a0a5538001c08000fb0385508044cf3c58002a17665c006c0801afb001a2c808208003d130cbb883f06da478034e080c8e3000414801a080415901ec08800c,
  0x801a6b04ba3c80340552fc0012080feb300034880a8080f1d50026b8801e083febf0000e481f408939f5000034800c080ee1900024480180803923001d8c8022555a9800240428400012117bac005a285a98002a029154017a0854a000c6080d82b00218480f014ba0401f808008bf0d827c804413b82c000609cc5000480857efb0000a080728dadbc001c0eebb40014207ea4002401d51c003c080019108003f1023d7d004008250810002348198080222b000b7c8206081cf01001960822c05143800bc371ad0001c0800989062e088050023ac8003658f52c001c080115f00222c80020a7290004c33cc780032080159b0049ac801e080004308003f50b34e900363cd7bc000408b143700006c802c127814000c08019ab000e44800a082b2970004e0801408018c700a5f88078080031301757880d00666d8000808017950ba92880368312140054,
  0x8004eb00492080fc08002bd007398810404946000421a5a24002807f3a40006080001349bc00802c08ca3f70000588004883da0005008189290001008016081d1310010bc80300824fb5000ef48006c841f800360801565086d9c8026080166f1e8a7080160802c090183848060ada33c00020b1bc0003017b460002a080059f01eab4800a080c6b90002588032307384005e049698002423f7300002094894000a08003e50042a88024080b56f00b010803646e60c00b401aa84003c6133a40098072af4001e0800977021248842c05842003ae04dccc007c033c24006e08000e5080010101f931007808007db1100008016080187700ce0480720802bcd001650801e3c1e24002408108af00021c80083c041c004602ab10000205c044000408116b900011480860461a80070080031d08006ad006e2900cc05bec0004a0800d010e0ffc800c,
  0x16e6c000023ab24404780800a7b44040c800608118e5000840804a5e1494000608376610001a0800604a8e400a2039d90010c075828002a080232900fa5c802626b948002a0823a2b000f4c80243e5ab400180800b2900151c80c608000a748ecc0800c080a69300c518801e080871d0013b4803408086990006b480780aba8c001a08016af0262a0800a080001794b6b48048080023b01932c801e0800a6307de808008099d9000040a3b78002c080243d0050b080541d3768001e08060e90007b4806c080ba25000cbc802a080102531550080d201daf400580801d99004ca4800836b1340228a7d014002a0800277009c288528080092b0de848801208000b303140c8046080055708d4c8804408001fd00d09080640800dbd0087d88020038a68005a0800a310168dc803402bfec000c0b3d3c00a808478c00320e4b8000940400380026080008908004190529fd0016,
  0x8f26c0052081ec9100012084b6b6e5cc00720802149002a90804e080129710b984809e080014b00abb8806c24d4600018080015d0131b0802a080076106c4ac80060801c7304ea70801e084712900008c80720800107064bb0828018c2d0001a080020900f06480160826b000480800c4102460080080821b0f000770807e080109105ac6480220825efb00063080d8080127d24e10080380800cf704ecb0811e0519b40026034d08003479446001440801b65029fe880bc085f3030001a081a215398402060801139062ab08070019f50004e080112707d37c8032026d50016e060b3c006c080d433000a5480160805f3b000330804a0800329b92a2480100802dd302d51c81583820dc00105562cc01c80f39e40044827d1c0006080179b0013188058041aa8002a0801e4d120bac802608001bb0cc958801214af64001c082527700039c80023beb38001c4059000360,
  0x80020b008914806a05c7d80012080026500ecdc80020827f91000140803c78c5a80064080565f011580805a080019902718c83ba082162300013884e6080007f10646480c0080f8e7005424801208008cb6f877880380800083080011902063900060800ab502ff6c8034080f0a90028ec801e080189d0045488002081cc7900043c801202f920002e110b14007201ef60000808066b900073080040c982800680a3af8005acb2f6c005a0802af10006b0801e0344b4001608072cd0044e8800e01cd74005a0ac04800300836455000068834808005a7089ae880de141c1c016608022f70094e080ec463898018a087a2190000e4803002a0e4000e183ab8004e7e721c004c2f66040050080220f026dec8016080002b0800137545359000216d6b4004e75b63800300801a3f009b9880e80e8788004e32fed40006080033b006a808092171d1c0004080169700d86c8008,
  0x800f5901e360801808001d303a23081860804261001c74828a080098f002930802a08005a72937a4800a08150e90007f8806e7648dc001e0388100046080030117b074802a1b2730003001f770001e0800955209d2480441982240024816814004e22c058000c0921b0003008094c300cd7080060800c310b7a9c80160805d3d002238802a086244f00006c800c0849ded000204816e0800b47501f908062252784002a1b23a8003a080009708000d30700d5000e0801c4500413882bc9dc23002c607570c00880534cc00e00fbdbc003a08005cf08b7408026176b1c001e082f3bd0000888054140d1000160801d710012248050080062f054ea4804e0801e250009e880e40805bd50038e080180801087008f9080be023e1400060800b6f01024880320801acf071c3c801608157d3002478800c06d500001808008710e85f08014080112d1bb4988048080050900d9a88084081f825000d30802a,
  0x743b1400300fb73c001e05a048000208002410405c4801e080010f08003010280290048154678001c0800a61029c7081929833dc000c1630a400140cead40010080359b032a3c806802eabc015008616df000064819e05e120007c1a13d8003e0391ac00641bdadc0012080048b0075c0806002f40000061c9bfc00322bc6900070080287501a7f0803e06e50c01300800a13060b3483620362b000100c9bd000021d3e94004e0589d00198123a60008815edf0004e04cac4004e3ad388005c08000a7234b6080160800949096f548060100002f3548dc80540801bf7000a748062080275f05d3588024080188f217a80801605f0dc00200cbe84009c442d54024a0801541092ef8838008005d1011c38801808247f3000188806408074390036f0800e0802fa501b94c80400800209010b9c801208000e90813308018,
  0x8003e5081e7882a008009052c2a4881f816a528029401e1d0000c39311800160e84340030080605f00918c80a80801e25005b5c800208184270003e8801c08001cd00d3808006080022d009684800608003ad00a2a880180800503616a28801e04148400264e2510002821cc600002653884001002bfd4001808027e300ae5480120800a9f007d58802a2624ac001a1c106000529f254400560800c410089f0802e080b9ef000264800804bc7c003a043cb002460802eb700096c803c084be930001bc80020800da300e75880100808461000348800c0800b23002910800c806868005608006f1013754807009cbd9f00000c801208003970046c8803c0805c7701e6908098080115f00358080b208018710032dc80d4088b75d00002c80b20806947001950808608027370154c481002f06ac00302ffdcc019a0818343000530805a01ff0c00601dede402a61a6ef001de,
  0x86f1d300004480d2080421f00d6588142222fcc002009b324001e087f70f0000688064080127304f6b0818235dc1401ce041d7000940bb638005a082d19d000234800c40f9d4002c17ed0c000408e35c00fe080194500e960803a44d7d400e408001df010c8c8050080028700f3ec82620800e574de380817603fca4001206e9b0005a3250dc000ca6c6e4005252c200001208000a30544bc802009a85c000a08000fb0bf268803c08013f9136ef0806c08038470308e881920253d400f608018c70f8868821e08c48c001c0b700c002a081dd8b00066080082b54d0003c0da4f8007608002f5016d7c803c9de2c400061c2a080044080c997008c208030081d243000c8080700807fcf0053a0802a72bc4c0056082e8cb0008208036d6e0dc018a08005270040e080a2080127d03933c80da05d808003c08078e5002b908054,
  0x806df700030c80180917a550000248050106a0c00124a9770001261655c0022c13db80014080007f03b180806c362eb8000c25bd3000cc08024cd000fb880f46f59d0001a080075513007c801012fa140060031a4c0020b4566c003a81ca6800361e3984001208026270fe1d8801a0cfdac00363bdf98005808006b906826880d40803a030061c0829a5d9cd40474a835bc00c0289c04000c46ce6400100804f6701b7d4800e0ce0f000e4080f5d10001b8800408000ad030f00804208002b302d564803e0800f0d689600802808e3b0001208000c10f146480c60b7000000c080013355c96880120d74e4003e080043f17478880340804f250112e080320801813091d148028080045dbc7b9480f20afb745000008806008009d9057058803408017b3000c6080500801b91014680801c080760f01ace881863dc6ec024c082c83d00036c8014,
  0x4f20cc004808014b7000cb480266ac228008201e12c008001a4ac00460804d27002778802c051ca00030056e00004e0812e6b000a9480467eeda80020859af8009008003591d994880d0080001f80b9f8c17c08206ff0000e080e208004cd30270c80a262d108026008000bf059ff88054052c30000c0800a81005f988028116838003c0934bc100003083d40800d87004798801c080051528053080260e2b1c000c0801e2b01cfe4803a231a68000e01d1940004080089b0aa5448090150174001434b04c004608007e1003ea08056064fcc00040f014400260801693005320805a080274d09c914806c0e8e5c002a0806f6100c80080400804ce7001c8080da0800e9b0f353c80460802a0106264081d40a0848003c3d0fe0017a0800511004bcc85dc0801d09015bf4806e7459a800065bb95c001208024290046b8803008008830f56688082,
  0x8000b508000fb16432900060803ba5000414815e0800515003b008100080008307cb00806c080e3630010c881fe080112d01a5bc803609e7c00050b4b7a0000a08055b7008ba4802002d904000608002bd023140801e08001eb70e07c8048080020b0593cc81200e6104039a0826891000d80803c0808425000d688074082a7490005e080960776a4005402414c009c080290300115c80460802359001f08802c08001cd0db410801c27625800200372b80016080017b080026b02d48d008006f164001c05e43400da2803a0003c08048b90003588006692c5c01440800269010e1c801602f8c800c208008210c92bc807c08006bb14c304804208006790084d88030080006508000e5031729002a08010c10022d4803008a83c500002480b60800a6f05fdf8800a080204700681c80380800b8900571c801803a76c059e01e378009e045704001e080107304a38080a80b8b70000a162b94002a08725800d2,
  0x39c6280036082654f000a0c80060800c0b6e8660801c1e2d480020080010708001911926e90022089f47b00002480746d9124003a266fe8002408001b7379680800e2cdf7400184d4ac40028080b9a70008dc80ba02bbf000960802a4f0029ac82120d3820016091c26001e8080429100b47082e0cd1eb0008c080094d001c78814a080015d05615c80181843fc00461973b800240800ae77291e0801a081595b001d9c800a0800065080061f030409002a0c8904009e08007bb019a78801c259ad0001a08000e908001851a9a05009a080676f019e1880020b00cc006410a3c40026080047f00769080640800269235428804808009070147a8800c08020c300fba08042540c84003ca6008c00a4409b1c0268080d26500045c8002080cf9b0012988046080114516f9a48012673968002c080467f000800814208037f100d404819408009c73c4784800c03325c001204b0880028,
  0x8007e186d228802a120084000c080279b0056c48014090b9c004c0917ac00060801c4f0561c08044184bb80030080016703a59880221d109c003812460c00be06aab80044080823f01456080ca08000710c9324802c08002e308005cf005c85024004f9ac02e60800751009cd881e20800cc7001b5c80be0800779004a2880380e6fc8001808015650b1cb880240490c0002a028f3400a208096cb0006e880be0800b47083e5c8012121fc80056028d6c00361ec83000106062d0000c0893b7b00007880ea0834d350000848012080062f013a408030080012522902080260f637c001008312110000fc801ace284000120383e4003401e564010e9a6758006c2e0d40006808003c7094510821a08001f736737485fc08003ad022124801605e548005025ffe8006a080075701433480a45f1b54001003096c002a0800d0f05eba88008,
  0xa0ecfd00000c800208021e9066800803008127bb003d60800a03522c003e080665b010810801c0813ba90004f8809202b2f4003a08005d5002f40802008009ad022700802801e330001808021c7057d80805a0819097000324801a08039b3001898802408006b900b1d0808e029b2c027803e644007e080033503eaf8801808000dfa91e78813c080010d83586081862f5314001808021b30034a4800808045a3004f0c801208011050014f0805e2ee2040012081f25b000f90807e135b94003e08006df007378804e0250f4002e0800e17004c20808c1707f80042080078b001e64802a0800c5b2257f0801c080011b06ed488020085bc19000038804808012b3001b3880a6080008b08000ad02711501ee0f4fc000be0806ee3000e3482e8080011b022adc803e3177e80004482d9000683372e002be08026dd00862480d20800b6f00b900807c0800833087fa880a40b42c00016080023b08003a9010c5d0014408b84003a,
  0x801421221af8811e476cac000ea6d660004202bc9c001008047cb002814806e34e860008201b9cc00260a411000700801acf0703508002081f9210001e4800630abe00018bd679000580805d79014280804e104ea4000608025cf0007988042029e8c0030089c67700009c800208006070617b08084080763d0006f88028137418006e080111500142c80349eec140006086a723000078805420862000f808039af054850801c0803dc1022a8881803793c804860884d0d00002480380199f401d20800665039e28801a080120d01e1f480a20802ff902b460805ab5c594000a08008e108e9c880bc081574f001ae0800c0800c95001e88805a08030df00818c808e08025970010988032083dfd300064c8018305c5c002405473c001c080bbdb0029dc803e081e60b0001a8805e081eb75000edc80143992bc00160800dbd077358802c1123400054a40e78000a,
  0x8087a9001780800c153bc8005e08005bf01ab2c80140802ecd009c74801c055f440098055f8400780802011002b9c801e530330004c01a838000873bbd800102bf0c800d870f698002a34b7ec0032080c595000c40808e157cec001e0808d01000228803008355b5000048803c34ab50008a080edf7003bc48032a6d948000c1af300008e0804847000d8c80600802065000ce4872666e9280180081367900022880260b20b40012175a48000408005cfd336e0802c24ca88005a9ed7240022080b82d000210801416bd780078020a88006608008db01c5948004080d32100219c8032080354106e7408004080016f017f5880440387700084189ce8000c080457f000650803a0800577005bd4801419aac400300aeefc003608025ab036388807201c09c00341800007080004921fd2d008a0ae82801dc0801ddb003b30848c,
  0x82261f0003b880c00801b59004418802ead1e3400900cf1ec00680c6be40006080a5530002c0800408003f1019c988036086a18d00006c80a808090c5000e4c81ce0a25a0011a0d94c4001408006fb002b7c802ead8d8800d201a3c401b208004250133a0827408006d91823e8806e3554fc002801d994000608008c300840080180b76900134028e38004e080016f0129c48028394c8c003e055000005a0fbeb4006c08084410002d4802831d394000e080101f004438806c08021b300073082ec1e2fb80024080094900669080309e0eb0013808a70cf0000c0800e080062b12ac24800a080403f009090800c037578004a05a5d4000a08030c7001f5080b00800445009f108028080015d011b20800c08000c720a948854208040b700f91c802808014590014ac8038080013700c8ec8028081177100108c80380801993035624802a1e493000a608006fd00fe1c8032,
  0x804ee90021e480420801795000d20812208016070b16ac85da08001a500a63880020302b40070487c14000c0b54ac00260800fbb003460802808007db00d47080326f053c00104d87f40050204f3400ca080002f080004304d329000e08016af005554802408003350058ac81fe01a3d8000a02b7dc0044083c4310000ec80340254f4003608153b9001a2880242193000008042af0005a0ce884002e36d02000420825b9b0010a480c8080076d003124804608210190003c080800804e35001ac0800a0800397b81b8c8038d37894015c2034bc000608025070033e8865408005cf00fc70800c08ceac100002880120802597001684801e080336b000958806a08e6bc002c082b8d90001dc8052076f980012b1a8e4000c08015bb00189c801e08021e50022b080960800d5505ad5c8066123588004801d0b800240800355137f408036a7bc5c00142d3c44008a,
  0x824ac300011880360801e8907d524802e0800071bf9fa080360810fd90002f4806201b890000a09f8c400660800d2d0153f0800e44d0ec001e08024b50bddd88066080575f02af9480360934c090000408036be4fcc00462043480122080177705ed8c80e863ccfc013e12c1f800c80803cdf014ea8800c34dff0000ca62238006a0a0c60300000c804208005030232e0801208009497acf3480120803dcf028668801e08001eb08002bd03aaad002c2eee44007247dfe00514080159b0453d88054c2c430000208025cd01fa8c802208001610113b8801a0804c070061f4804608082150002888030080283d003d38800cafe690002608012c1003cf4804208000b308006ad019841001608006a301f7ac804402387c001e08002dd37d21080040801ca50023b8803e080128f00121c809c0800821002abc81b608437770001788010081eedb0005b880069f09fc000e0804eb5033b20801c080019905e6988048080023300b208805a,
  0x800d13204be8800657d9ec00a20800f7f0f3b28802424c5d00036101f6400aa0802ba9000c50805808342770001e083000b00a001aa019914012608004930780c0817408000830f92b8804a020e9400a82fbff40006080074f004b98805e080015103468c8078080095936ae24808a02cad8005c0800d8d19427080300806023008cf080580801e17000c60804a01cbac001208005e701dd08803c041c3000a008716b10000f08026080358f005d64807e022228006008000f101a51880281c48c8002c0812a630001c08090082e0390009e0803440bd980026080090731fa44805e0800a7f0b4d5082760803bff001044823a69aa70001a0fb1ac000c5e252c007c079c74009e080078b01681081c006b0d000620301ac000604978000062aff940036d3e21801d208000a702a24c8072080015b080019900b581007e080028317c3348032d670e0003c,
  0xb1fab000080800397015d60800c6d2bc8004608044fb006fb4800808018d90022248022221da8005408000a72e8a80803202906c000c08000ad1b628c800c095d2c004268691801bc10b250004c049038002c0800bdd15cb008006080009d02212c80c41b138c003237ab580004d5a5000024041c280060080092f0398288008080013302ae98807c740d30021829354003ea0821f190002bc801e0960500184081a2f30022f8800c02a5d00018080025f016f2080140355780004215670005c08dba800047472d000a8080071f12e0a0803c0991b79000018800808001cdba60588022080042db989ec8072080069d003c908018080002908000b30f8041003c3c7d580044063740000a080e83d0001a48002024e18004809e77c3000008801e0ae194004c270d44000ec008f8000417cd6000723a4934002a,
  0x80103d001b808034081f18000c080da0b00360080300802333000ba0800603a3ec004220a390002c080010d03ce18800a03ed6c00c808178c9000214804808158e100035c810e08004cd080f4880960819eb300170c80a21cbb4800b2084b7810000b4803202b9d0013e0cdc0401600800083080015106615d02a237dd70001c081da4d0001f8812c0808c5d000420803e091d44012008319af00079c803005b07c001e08018a70848c8802208019cf00c36c80300801acf0055ec8012080002b080006d05cd01004808003fb00cb108008080033d014aa080220800175080018500f0fd0072080478701f2d88024080002f0e44b081700814afb0012b0800a75f114003e080a40f005d8080a0353c4000121648bc003c0800125274fbc80080802b5500204480541b2dac004c0560f40020080325d00176c801e05738800e81661e8047a0886e2d00003c819208006cd0091b08164030c38000608024790edf148076,
  0x1c94400080800043080041b0c1ff5000c207c7c000c08017f502b894804229b310000408043a500e47880081fad380018324e78003a080201d01bcfc8062080a57700d9d083c00809737010a9080540822cc10000688012407f5c00e2080385f00084080360f9c3c00e40825eeb000d5c802a0800b8910672880420801d7b00db84802a04aa60000c080183700175880247bb7000006080f89f001494809001bf240020080015b01d68c80664139180016083097f000264802408000b34e9684801e84b9580134080026508003b30060b100720817e3900014c80f025e85c0124081e83f0000cc800e625a780064024fc0002408821f500004880906f9f4800607f756800185d3768005a0801f670c6ce480f01357d4020c0801e170077d4808e089004f00012081b208129c0016080052700b4f0801215257400720636d8001e9153cc0014080457d0005a48012,
  0x8003f5116844805408a72c001a1dd04000ac03739800020420d4006417d654005a1c97e800240803611007fe080ba1732ec002c4858ac002819c43400780808f6500134480241427ac006e080031d05501081000800137055b9080c603e9dc019473393c01ec0808dcb00092c801e08054c50008a88076080110509750c80480801dc5003b04801a0d86f8005411f110001808021f101de60800a093899700000c8072080069d00694880aa081556b0001fc813808050e301227480e20216600020080184d000da0804608080e7000bc4804e0800ddb0028c8803e10145c003a01a388000c0806d0f000f9082f0080115f03b9908036049a6c00840800d79039724800a080fb1700016880c602730c002a0800ad964ae38808a9595740006091f1770000188054080205f010f20802a5909ac0126080020b0d0c8082fc1200b801a808004fd0f33788012,
  0x28f34c023e08037f1079ff8803603507c005a07ccc8000c04cdd0008c1222880010080988700886880c0b54a1800122c38140012080a7b100a8f0800c0808d91003d68800e036afc00060801f670027b0805a1f313c00c008c3a5b00002c80ee08002b30fbf4081d6080886700139c8016080103d00145880660abab5500000c80720801cb700c708801408003590598f080520804ce100030c804e3bb59000380801b650024208268107d900032080269b00346c80661a7320003c0801a4d0218a880120a1eb4001c08006df174a8c80a208004190997c8807807f00801404026f80306080018d0e605c81260800061027d008144082112d000fb880164871ac001e0801db304c9b0800e448c94002e0819d870003d8801269518400123a11f00012081dad100024c800608000fb033c60809002040000680808aa300295081f2080a1fb00035c80400645e40018,
  0x800be1021f34802808005ad86d24c800e03b9d800720807159000d94800a080164f000c90806009d410005a0266f4004408043cf00bffc800a5a4bc00030080944b0010e08096080307d00855c800e0800b2900a2e8801e035974002202341800aa210094006072e4dc0054043834054a080163d26fc58821c07b9f0009e107944002a0803871015c80803008003f1008de080820801f990a4c7c806608001fd02fb5080600498f000380804d05001ca0807c0800727066d3880480800fd31dad0880085a081800700802f290017e8801e08002d7080049d00a62d00080806b5900dc4c80420d8e18001e577fb400240800cf106406480460d12680014078fa000180809f890004d080e409d1a85000008827608002cf00b9cc801e8bdd80006c05e1c8001608018fd00716480802b5124001eab9dc0003c0803c430003e8803a080079d00240c8032080004304519082d6,
  0x8007274710cc812e0503600004082f1d30000d88078100028701189880200802c57011b488030033118004208005ab06d00480600ddb94000a08003350195f08084c29238005c08001f7014ab0804c0324d807dc08090af000d608064026d78002a30665400f8080b663000224800a08005d10046808024080016f31a2f8802a02f79c000e1387180010080064d0b61488002b91e9c001c0800301080031d009b650116080011908002330115c1003c080169f0017f8800408000bf2c52c080060805eaf00365480560800335019c78804017a258002a0819e670000b4802c092149b00001c806008028ed00edbc804e084949f0000808016080051135e74c808c0b7b7400ac080017501203c80b6080026900ee7881a21124c401b0080089b0378e4848c03510c000e053fe0008a08016b500cf4480304a7854000404a3dc006c080b04b0007bc800ecc94f0003009361000240801337010408802a,
  0x8001754332f0802a0830631000054804a0800977037fd880280714780048328f9800140800623027920807002688000745fb6d8008e6304d4006e0800e6b07ac60809002368002d40801f4b02c41881d01e80f800248dcdd00042021d34007608014e305bc8080480800e3b0018f0801a08083e7000ba4800420fde402e206c8d00020191cb0002e080e6e300495c804a08006832644c0802ebb6c14003e08002f91d78f88006396844008e080008b080011559844100300800805028ce080200801f9100a82080780801a69136870806c1b59f8002e03b304003866da3c00781e8e9400400856c0b00006c80320803e2f00aad881e6d780fc0382080cb5900379880320809e8f000cd4820e0828f310000a88038080003b04490880360c31fd5000004801c08161fb00027c8002080134300475080064b8da4000a080028d05d39080126e65ec00a20d85b80066,
  0x836c000160800119022254805a0800d2b0529e0804408001c901a9488022080416500f6248012080058f030cf0800c080013708002a50343f900303800003934748802a08072d7000d8c8042599be0004208416650001bc80740803a2701e85c80280808803012444800c0b6a0c003208004e1008f0880100f76f800420ac82400240f551400024be39800a21b5da400b20659d000485fc7c0015e0554b400760801d4b01f81882cc080ac8b000200804608002f5011f04803e195c0800e8169548004801c578007232640c00fc08001f3031c2c80781a2a34000208062ff00d1f88084086bbaf000040801e56428c00e408068c5000554805a645dd8006681bbfc0024268d7400de03339800be0808c9f00075c801a08005ab00998880100800191080028d011fb90032080a0f10009f481c608006b91da34881040f0b50021408047bf001d8880f2300004000a,
  0x184320000e0803847011614801c080025701be04804a02df3800122e044400068c7f68001e0800d2b687124802a5cc3a80046080d0c1003534800c0bab640006080d04f0014b8802488fbc0005008668bd00016080c40336a8006c09ad400018080026b08002c5006571003e08022e10b5f6c811208001a504f1108144080046903bec882ae0802527099bbc80b8080e54b0001ec8206080374f004f1080360e8b040030081ab130002d48078080204d001634800c15b1640028037b3c0198bf71a4001208002ab343c08800c08000c70bc58080200820d470007408030080283108b4e0801e080184900368c8006132698000c10000590525808028080082700d89080140e12f8009a0454a4005a0801b7f0098a08030084357d0000c080a810c4d000e0080becf00155080c419ffc801880810a33000338833603e794001871db5c008405c9cc030cd63cc4004e,
  0x801c1901208880221fc044000c18d83c001e01a9a0001205c574002408479db000174806caa6fc40020080422f008e04800a081a68009c1662f0006e08009e333e53c80b2080109d02bdd080180f8820006c0800a61660828806208000c70453ec81c20802a89034e8081560c3bcc000404d8a400128965c8000c2a94b000ba03c21c0174025f5c0354085ba9b0002048044080059f70a2f480840805827003cac803c416f6c00229f2340006808008cb2a9f5080168300c40014080153d0c4f3c805e758a60000c11041800660a1a55300000c800803c62c02b0083999700018c801a0256d800241beb30002a08184490028ac80a608003731bf930800e15280c003c082d9190001948016080413f017370801e080062b058134826608063c501d848805408001f300f880801e01e57401840800c071750d481a6045b300088,
  0x51348000e1ba1b4001c08012df001cd480120800011080002b1ecae10006103c14000e0b07f8000a0800aed004a3480b6055168002809a6c8001401a900005208001df080038f00912d001e0b92e00066932994008c0c264ff00000480060801fa506e7d080be08157c700012c808c0800eb100134c80f408036ad0065ac85d60869b0b00004881080800c61001c08810a080320900160c800603b4c800540802bf3007450800a0800c95032b8c8006080b345000b10800801c30000241af768005494be300028080030108c040800208016f900118c804c082481b00021c80081cd87c00220bdd50000603b85c002a080003526499080020800fa308977c801c0804d05001eb48068080036d325bd480f63ec4e80192080240b00529c85fa08006497d5de080520801f0d0b639480420800ce500868880180886f8f000048804208000a3069d5c8032080055700992080481e37d0000a0800d2115d32c8002,
  0x80020b00ad788390061228024a19a0dc003c6f3aec003608000434ddb708008083fe51000080806c080024b1f89988028080025f50e8a880180800dab003a6880140802fc3000b00802e1c73ac005405766c026a049ab8011a02726400920813f07000190800c08006bb0022b88006334114000a03efe800066aa6dc006e080529d001d9080120801a7b00300480340a8f54000608002a100acf8802008588490001288006080cd6700192480640803bcb000594800c08000c504a04c8068080011500eb4c80280a815c0032077b88006a080433301593c815629ea880014655640003c1f34c800060555bc004808035c30024a4820a080eb61001178840808000f1250018815c08df1f300001080580801613003a20808a08002e30343bc80203f1b8c000a0800053068cb88002b7fe24001208002830264d08084bbd3c800167d6844002408000e30f17ac813e,
  0x80c8570001e8803c098ba97000020801c080100f087708800804f64800540825037000a10811431bf880016080107903249c82467a36d005a60432fc00a23685800078085a5890002d0807803c5a0002a08034ff002cdc800204fcd800541f5fa0000a140a8400027356b8001e0800223080039701214d0066c510800042080259d0029e4800a086aef100004880f204a344001808086d7000e44800406bba400020800c89001478802a0872a1900004c80c0080046990c674803c080cc19000734815a01a56800c850b97800fa01bc9c01b0095a37500000c80d23de840006e08007c3081bbc808eb831b801940801567092f608130080042d0048c0805c08002930057b88042080c88d0003ac811a08028df06f71080580804291029220804e080769f01ab2c8018a1f1240038038d44000a0802f0500f090802021b47000a2080085d00200c80a82ee8d4002a,
  0x8133bb000184804208004bd2860c0800a082969b000954801a223688003a08005d520442c8008050b7c00044da6cc003808c9bef00008c810e5aafa002e89b231000900800b23414850822c1d6958007401c25000ea01eb44001c0a00a4000c05dd5c000e08c3b0004603e3040042080cdbb0007e0800e08001f7009b6c80480f409c00dc08008a500b8ec800c081d21900090c802a08332e700075082c0089f877000070802208007550b7c0c800608001cf0800295010441000601f6d4000ec1c718000c080661d001400800c04244800580497280338a970d80204080049d0c56c0817e16f89c001e0800f0b00bc2880380808edb004288806a0800251015f6c80140803ab700077c803c128a34005e080251901d2c880a4cbe82000b408002a107e7a88030080021d041de880160c486c004208029e30025988018080181d000f48802410a5b0002c,
  0x541f8003808004490128d88048d0e8c80004080010f7a460080620600dc00240430dc025e08337db00012883de02110c00108453dc000c08387bf000054802a0ff33000600e0f10001252fadc002c083edd9000304803468de34006c080044906687c801208e5300194878fa800f40802f0908e5c081045808f800520dee040026081d60b000788800c08000b505dd90804808fda0003408001fd04ea68800875b4e800460801615161064803c081bc850002f4802608056230003e88004080039700bbb0809c08018710136c88002080dff300022c80840417dc04a23f42d8009e080060d00b09c8232c710280014080050b03fe80800a080010d03672c802a3243180098050cd8006058d8d8001c1b609000720829dd100006c81fa086760f000038805e0806ff1017784803e420e60000a019d64001e060b700026,
  0x2ab5d8014a0eabd40028027f3c003206d46000162943fc001808003cb292adc80080800313014ef4806401c4ac004e08054c50096f0803ea8904c000a84534000500265a0001006af800002050744002a0b8d18002e0802c93032964800ca561bc00020b88100034a5f858001808025310032b8805c080029303e260800408026ef00fcd880300804555008ec880120801e8f0795cc80080c757c00dc3a7e44007e0c49b0004e08040b700255c81ec08000890fdfec82040c8d84034803ba9c004e08b76bb00001880f00801ef7053cb880180801c090264188032c8c2b40006082327f00008880180fde3801421275e40012080085d0029d0812e0801df50019ac8018426c34000c06f61c0028045e34001408412550000dc8066080014b35430880662264d400ee080023b00eb80802a0bf64c0012,
  0xb5a0140066080366100158880600802c23025148803c34a35000220805b4b0111b480600801003019b54803080cea40018028b3c00200251bc0024080a7b10063748082080007108000b511c3d10026080136911b8ec803c0800cfb1c3dcc800608072d7015080804602e08c00e008005810049b4806a01a16000300800065319e0080080dfcf0000c080098500c18880121b10ac006608294ef0000688034080070901728082120800af30017bc802808009c70062dc8006080008b029400808a080042723b8fc8176080089b47b000817408002ef004c88c1f0080143308af4880e403c7b000480ae7e0002619df6c000c0803d0300079480fa36a4e80012080120d0e502c801a022130005a0800ffb22376c801008b20b700003c806c080986f0002c4801808002230c5f4c8038029ef400660767c8001246e644000408456e300018c8008706cb40028087a8ed00003c84a6153ec0042c,
  0x8000677afa0080300810655002b20803e0802a4f00af7c801216d5000030080e2c10011e0804008006df002ca0801e080244d0012248008173644007205803000fa151adc003c08020770008dc80180800fb30138fc80022a00d000e401d6d8067c0262b0001808004eb00c1e08006080755f001074804a0801763249740808a0801163002e7c800408004cf06603c80240e6c1c002a09dfc23000018803e08147e300020c8088080188f1490c480200810d2700013c80dc237e1c006c0c46bc00f0622dac004442315400043b81dc009e0800355185b008016090cfc0038080fa510011fc8010a3fb54006002441400440210c40072080396b00087880300811771002288800a0801cc900468c808a03c39000020851d0300008c803c089405d0000dc80de08012370e8678804e08a5fc05d408037f10022bc802a087176d0000c080140a2ec8001008011391a72288002,
  0x82c897000128800c0839d5100013080040800581005b38800e05dcf4009608006a30ef800803409d8bcb00001880300811cf9000678803c0cd4400020429e8000fa4ddb3400ae0f3150004a12a8bc00d2084b5150002688222080059914ae1481b032fdac03b801c35c000c084e1f90002dc801808048b9022e9c801808000fb0151ec801e0852775000030800608000e9075b6480240812f710001d480140c8a057000004801c81e8bc000826b7a4003476e7d40030080002f08000470e26bd000c02a8f4007808082df000b1c80320c32d800600f02d800063b11e400b2080020b12b86880a20801af3009dd480140806b9f0055ac8030080d0690001c4802a045b18009c08012df0bd5b08234089068b0000f885dc8aec9000300804f3f000b30803c1cd8180028080f0a3005c88802a067bfc001e0801471009048801208006d30bbcbc80120800265080038b02f491002008016130093708028,
  0x3cdbac004808000e30a2c74803a0803c7105dfa880182b3b480056085bf3f00004c802208034910015d88066521184005a7022e80068083cbcf00017882140800821989d6081e2bc9174000a10a11800ce02bd8c0324740f24006c08022e5001d748048a6b7540034080083f09d7348072081badb0001b0803c1b53b8000c08000d341ad20806c07f368001806ead8004e01ea8c0066080025f05eb9080d408036e90006888030080ab0500189880a608012af006ef480140c334e9000004803c2dc35c0016080013901d1f0802a054d74001a082c8ed0000e8803c44153000280801acf06174081260483fc01aa05f6a002540916927000038840c121920002c0251f800109619c8003e4400140034080076d00321c803809ab140018080988100694c804008043e70114fc8032105b00004c0800463005ce8801413f840006c,
  0x80a58b00d58480e008434c90003bc80ba35b08800220a9df400542b1a6c0006081d200026205174000a0800ffd0033c08014080ce2f0004788024080118d03a3d080241a7ed8017a0802dc700afcc815c6112b4013e03866000048dfa08001e08017f5253a9480420806e29018e58801a080127300a2748012097240002e0831a8100042c8042080327b000ba0801e08048cd004044809c08013ff3659ac803602d18000d8080049d008bb080ae0825e230006b4804a0800dd300242080281a96700036080c0d9001d94848006a50c0006080074b25591880120548ac0002080018d13d8f0800c0a611f300000880e268613c000e080668900035880060835303000044803c0800af12d488c801e18504800b44ec07000480801ef700f64080ac0800c7314ff88826c2eee50008408027af0009988024080008b0319c0801c0804e670025388050080006108001010307d9000a0380dc008c,
  0xb6140020408218dd0006b8808e63440400060804633005f1080660387fc005a097ef00020b187b00046080188505af24803c0800e2100f9b4803c080ecb90007748006081eab1001968803206c7cc00840826bb7000154801c0318fc004a080443b007e708010029070000c0800df335aa98801e27edcc00de08003c73988e08048caba50000808047c3000f40806a08031610038ac802408016a900215480722316c0002c081a27300027881f2cd60cc001ea5e218001c085e8c500003080360802a9d016efc8012080000708004b1506401003c080149f085db880480801cb5060fa8804208146f500015c80660801b6b001158800eb3375c006c49bf340016080582d004db880c6081a4dd0004d4810408023030a02f4811801a094009209ac6001f808052a5006fd082be091bda700001c80226e4a50002408039a701e3a8804201b8dc003c0814699000834803c080078d004a4c80b4,
  0x87adc00540801ee3001114801e08030290005d8801c0800e4b3a0bf080081929400094080012575fe8880ce080075106eb6480ea080047f004798802408065c501c460815008da40002808002e32922f0802a09288c001408009776abfd480160800a6fd636f880081a21f80078080526d005978800a0a97c4000601e76800540802329031980833618a3d4013405d76c002e035d30001a080008913149480060802cef0127f08030b0acd00022080585b0014348026080f08f00046080fc669598010e08838af0000bc81ba3d23d80038081ce050001b8803c102d90001607ef24001e080863f003af880b602647c0040b849dc0036080007f08001510e19910030080194910fd1080f2080545300827c804c0800779077904805408ed8cb000024800608080ff00d560801e44c3940020502c4c00461e6b58002a30c4440098080004f02d64c809c02d8d4046e,
  0x80134f004e68800613ebec008e080022302343081e0080135d06e3d0801401af78047a080028104012c81c2081406f0001f0806008007d321b3f080040800eef0017588096542c4c003c0811ca5000174800c03d11c002c1e2be4000a400e6000261a21fc0016948e88009608257b1000ad4804a1841780022080289f0a9e6c80060bd9a80018080eaf5005568801208019c70927fc80d4046da4000c23131c000a8d42f00072080003b3bb074815606432001b87cf970019e080125f000d2480b20800a7b0224108024140868003e0ed27400401a34540074080058f0162ec80a024af2c008c570634009a0800397006bb8820443fad000084173800066080de3d000cbc806c1bfbec0072080048b055538801c08008e11b9540801e01d57400449a53ac01866f221000e220c3340168c5874c0038,
  0x27530005e0803c6b01c3bc803c32883c000c082243f000354807e0ca1e8000c0803b7b05fd9080123969e400300801e3d046254800208005c92deee8800a102264000e4ef15800220800133029e4480982bfffc00280546b400f2668a100100db2fd0000e1727840046086a2b9000138803c69423000b601de9c005808dc54009608116c30000d881520804e050002e4803c0fea4c006603c56002aa08000c706b87482cc58e47c000a080008308000a3069d21000e0802dc502e5ac802e0800577050b68808005f498019608014590c078c806208004a303a1a880581edea800301057080146b8e2bc00043f5fdc0002112e7000220800443036a5c8054080016f48b07c808608055b7000718801c1069e0002c71343801082ff1c8005406c730007809a555500002080700800449809f40800608007550257c4800e,
  0x82e345000278803a09467400e013aa7c00400800dc701358481040807361008bac800608013c3012fb080063b9854004e0801fa5084ec88016080007f926b5c801208032ad003b2880505974b80048350e580168080006508000bf0cfc3902b608233c3000624801208025b1007638804e08001cd012da4803028e4ec00060803059013d4081821ca3540030080201100216480f60802a2500151080b2080087104d49c8030080227511b14c800c08003df080040900984d0026080bf5d000ed88030080258d0069b8803c03c950016c0800cb301519881e632b5240020080024b08002dd02d6a5000a0800f530027d8804a06149c001c5920ec005c0809ea1000dcc815077caa4003c08005db23cbfc803008006cd005c8480180801b37001bc4824c0b6a440036080abfb000188804c846ed00014080003d2cae48807c2d1890001208023c505ff4c80c0080011901940480540801c13001b548122080016708001cf02b90101780802d4900de9081d0,
  0x8001a317f76c810407a884021408001d305634c80020805bd5004c48805a080277705de3c802e0807fcd00157880360807897000444843a080025706a6b8818a177c8400428ba2500044135ed8001e0802c17000e1480520800d8105290880ce0804e1901291c803c08040910082b48030176e94000a492a20002404171800142789f00004080063d82cab8803c0800da3021d5080ba080276b001a9482ba27d9480028282b58003011749800080fb648025008000c707ce48803c08287b30000f0800808035650008e0800c08013df00ed0881540808fb90041a0800e0596bc006408000f10338ac8038083054001e0801093001db0808e23a4a402760a03c8000c096030002c08312790000f8800c0800b1b22dbc080a259f464003cadcccc00420e450001362550b401320afef0013a0e05ac01ae1d65e00060080164f0341a08044,
  0x804a570025988006084ff6900006c8012af5468001e080092f0caf5c80080867eb50001cc800c0800167081c1482940809f5300034481c20808b0d000d5880c63bd1fc001c087d47100006c8002080afbb001400803089ce60009a08013f317da8c80060883df50000608078080147101ffb080f208011270227cc819808026d50080e4802808002412c47bc803c080153705abac800612a6980024083f4000180235b000389e3c2000d6a06404005a08002e70179408006080031d00af148036080011b0934988006080775f00272480200800139020d2c803408433ab00018c8168c602ac04e24d7f800046080624100090c801801b324001a0c485000220cff9c0020080139d007184800408021d702a444800e75617800280ae7f8003c0800dfd09a6e080560daf6c00060806faf006ba880120801b23018e3c8004083593b000174802a0834f730000d88024080217d0f942080446059380046,
  0x3deea0000808454270003b08028080dcc70054c0804e0800259ac94dc808c080006508000890394f5001608000fb1e996080789256b0003e08030fd002f3c806c080121d0011cc803a080018d05ee48802c06cb50004c0800d69232968800801a2d8001608001f7080024b063c55003e0800515242f80813e02671401980801db305651c8702080069d004af0802a5c30bc000a080007f034ae88038081196f0003e880280ce838002a3ad73c0006149148005a08019790011048014080011b052b948070080135d0258b4802c0800eb900168480042500ec0024080017f07e33c8044049acc00161c8c90007e080009d08000d301ee4d004a08001cf016420801c2d9a0800c60801633011ae4825a14f9f800fc589430002806c720005a19d2d4001847f10c00720800d85009438803ed6222c0040082a79d0004a480b00c4d44001e0818c5b00038082a608008ad00b5fc816626a4f80030,
  0x230edc016208111730000d0800a094b27900000c801804173c0012c19878001e2623d4000c080030509f0cc8048038d0c0026080099b006a8880586e8bd8001e080b5df000384800e8f35100042686dac001e076570001c08158690001c8800e0813fff00091c8102094cda700002880180805cd7000458804608008ef0b41d4803608115ff0001b0802a274c8c00f008002e70bf6948036175470007808004071f8ae0800e0807aa100e6848016080018527d5a88008080033d009f08802a08081310155cc800c0bd855300000480ac080aeb9006a44801208009eb5b7a608024080214907e0a8825a0802fa50a867480821a90a004fa080040f66f95c8010083e87500003c800e0b68700004d5ab4800d2084bcbb0003b4812c52dcdc002408010af0078cc80b008004630201ac802828c47c001203a9b0001aa5f2cc000a517ed800140800e3b002f60808a52022c0016,
  0x80010d0e9a6880049e6d90000c083f875000048807e08001752b9cec803c08078950040ec80a4039bbc00242d526c006625c228005a0893eb70000a4802e071b08006e9474bc00243e962c0010081f0f30001a4806e01cd68000413c050002c1497f8005402fc9000460801337018b4c849801b03c001e2e0b78000eb0e19c00ac0800b8d0d4214801ec47d4800140633e0005a02e9c400ba080022300bf6880760800ad90d8d1480864712c0001202669c00167818300002346e2c001202baa8000a077d3c003003ad7c002aa6e1800012d5b664006608002e705fbb080302f067000540802881005568804e0888fc00800801c8d01bfbc80c608008210757a0801e148d24002a021f70000c08025ab000cc8806c080004f0800257205121024c5b6858011e2d3b7c053c,
  0x27163000100800fbb0dd31080080800287059a20804603cd8c009208358f10000d080223aee64008408029ed000e4c800e08f7c21000058801e08085fd00539c800a067f3800ce23830400460800d3f0c4ef08180500d90022a080224f00703c8028097babd000024800208062e9007aa8805402a40000403feb8003b69ec1dc001828f45c0118080033d08004fd0047dd0006045828000c08002516cf39080140c447800cc08102370012b0800604423c0016080438d015528806255bc5c001608268cd00076880741fe440002e081fddb0001ec801404ca8400e430e62c001084ce4c000654f408001e080387d000fcc80380807d1b01057c803c08c5d970000148004080040932ff7c80e6080359900b290803c365e18000408004c10f693085c41b6708001e08000610e3d24800eacfc300090080be5d0002908088734640004219a99401b2,
  0x6d6d34006c08027a7007eb480c80436cc00060804633000328801203ff7c000a0803ba5003e70800c080064900e7a88026080035b00f0948010095bec0032081ed190006388022b1bdfc001a08006110024d0809a0ef4b40074080759d005b1c822203b410006004033000408ea190000846b6e0001c080002f407bf880202402780076084928500003c805a0801367008ef880981876280124275310001e0905cc7000054804a080103f0b96808108080489b015670844202b40400920f0e180006080047f00478c803608ed5c3000010804c05c8f80012b5e05400308d3bdc002a08002f90235208116034ea401c0080043f2a3b1c805a08001a5404880800e080b0e10002cc8052083f0c100054080068b32240068081b03b0018f4804c080160700b00480e60bd880020208016092d045c8078082801300059480620a62080124080dde700018081b8,
  0xb5e9dc001008001df072f3c8086080a28900062080061c952c005402a43c001621a200003636954c001a14d16000040946f801460808b9300a9c480185cd19c00064af33000122fb964000a42e058000e080a9a3002ca48106080017fbc991082ea3a8ff4024c0eda4c006a080ffc70003f080f0080249b0515d08042028d34003ea62830006418583800b01c46380004463620000c94aa180060658d5800e408010bb000e408006027a14001244c490006208034c902d5b4801e080006d0b045080040800a7f003198800839ef7800a62d77f4009c089879b000054802c0806fe90023cc8028abf4ec000208083dd00093880180800dab001e888010180000bc00468802c080025900f62080040807e410005b8800c3a5c0000860800a6714788480e408009ef0079fc82560800af3a3f98081021f800c0570,
  0x2efa4001e08fa48000e080195b00b314839cdab594033602aff8000c080a175000d1080162673cc0060158844009608009051bb9588014075e900030080042d007910800c08f0acf0000288004698490015e0800115080038b01c01d0046b331d8002605a47c000a15b7a80044021ac0000a10000b51da09c801e080201b02a99080448ca83800220306e40024080159100c924801e080af2b000a2080ea08718c01b002fb7400300800a4906a4f4804414891c008405e994005a14279802ce0800f25003f0c826a0815af300109881a405a8100042084af950000fc800e115750005a08000d3080011530496d005229cfe80008080ff5b000778805a08a9c49000094802a080011b014f00801808260ad00077080187b5c20000a05880c000e07e370000c083cbdd000098805a20216c00303d9c0c00120805683029ae0808a,
  0x46daf000960800dbd0012e480080b69fc001008005150228fc800608005d184826880a80806b41005b98800205944c00040803d03016d94803c27495c00180b1c540012714120001e08001a3276d5c8104059e0c00120357880034080430003e080223106aa0c8058081a30f000c6c80ae09d944300001880c808406a9000308801c080e767000240804401e6b800b208002f5015a44804a080057705a74081000800d1f117b4080b00985a000f0080d4e1005b00828008001a3d72200824c080fdf30001088134025d00001208d74c0006a6189000040800f5900ae18803c0800013080017b123751005a0803c890035f480b409a750b00000c800208003d12bee908016080b303003f548002acd80000243451e8008408151330018508010589f5000a407ea48001008009a304f78880362800003c8b41c812c023f7c01ca0892fe70000508028080076d003480800e0804729003e3c8010,
  0x720ce8026a0802b4b01961c804c080a795005ea4802a0800095241c388054,
]

theorem S0 : RSFrame.seg 52065376000000 52065376997360 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500104414004505145504000451554450515554515511151454455151551515545015554514041555411451511551445555555555455555455455555551555455555555555455455555455555155555555551551555555455555551555455555555451555555555551555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065375991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065376000000 52065377000000 52065376997360 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500104414004505145504000451554450515554515511151454455151551515545015554514041555411451511551445555555555455555455455555551555455555555555455455555455555155555555551551555555455555551555455555555451555555555551555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065376 * 1000000 ≤ n → n < 52065377 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065376000000 52065375991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065376 <= b) (hhi : b < 52065377) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065376 52065377 RSData.cov b hb hlo hhi
