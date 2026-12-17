-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065268
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:08.078939+00:00
-- url     : https://prove2.me/submissions/7935ec61-3139-4037-87d7-16936c31c23d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065268. Every even n in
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
  0x80082701114881e808017c90058d88054064810002808011a527360080560801a89008f3c802e08024850047e8801a0b0a7c0034082905d000ccc808a082522f000258801e17316c00264d41c0010e08003a900556c801e080043f3e8cd880341a0400005a0800bfb0599ac80180d187400182f085c002405f25c012679a8c806f0080608500c34881200800e1d090648803e04b9ac001c080019901a814803808017410541c4800c08007bb122a14804808023ad00379c805208000b5042528800eb3b304006408101270045fc80020800a1f0017208036be79d4000a08043270019e0802c03e708001808011630074d8804e0802e3300a8d4800c08080ff001b2c8024080e663001c0480041c1acc007e08128d70001f88020080b4c700539880220802947002844802608064c9006f888006080044f4243cc8016080295d004fb0804401aa9800480809b9f00737880180a92f800941b04201634,
  0xaf6e5c003c0306f4004606192000a83b3130009808066010004a081cc097398000e01d944001001cc2c00500922cc042c080187700092c80d0486cb4000e08002ef081ec88046185ab4000e0800a7b00f110808201f4f400360af68000b0080187d00cca0802e094164000608127bb000528801414bbd000280811bc70003c08072086d64300006c8030080023300a0a4800c080b7470020f48008080139f0ad74480d826e39c00040615b4003208010c10079d880880800fb3030d3880fe0d61fc026e3a6c500096aa1294002602f6f800c408418e500057082540d5b780114080001308004450e380102e279e7fc0006768fd0003a09d91fd00000c803008000df08002e702cf4d001808004ebb8f7dc800e081123f000a3080041eeb98003008001fd007788802c2d1b700024080602f0094e880160800065043e24800608035bf06d7108084,
  0x800cbb00a3ec833056e80c002a08006bb193c98803c0802d4300db30804205397c003c02e68c007a3e73800018135f7000067b794c002a0823d4f000130803008002330086b08016080382100b39480920800bdd0046c0804805e010000cc80cd80028164fe800560804445038474801629ef50009e568184009096719c00ba0809ac7005ce08010080090506a980822e080111507f46480c8080075703139c804c080220f06c27c800e080091d1d242080300802bf3007580803601aa640006145e38003c08836c5000050801801b9200058080037700a1d08302083066b00004c814a093ebf900003882b8495a88002a0801609001b1c800408004c7010ac4805a08065c500031880060800cb900201c802c08006a100a34c80043b4aec002a0805053029dd8806c0800c6d06cf0080020800551025f1c802808000833ec934808a08121e10002b880d47e031000dc0800e35016b48804a,
  0x80017507fa808040080481900120081ee01e77c0034080071302d99c801415e44c002a0800293017b4080120800bc300c1fc80847c3034001613fb4800f813f838002804a1d800300802a1308b4e880bc7dbff0021c0802e8500635881680804121053a0884620817f21000244819e08009d9002a8880f608000d31c523c8028080038f026124804e1a5350000e08011810145f4800c4c6a3c00120800f590208d8800a08017a50191c4803007b53400120800985003300804203f474004e0803925035220800602094c002007385c000a080bc1d002580806c6d225800360805f33000e048012419cb8000c08006550efa00801a2808940016862860000808fa69d0000108028080059f70e3c0801e0800c9d1ad4448060030d5c003c4cf6ec00367645e00078080097716e210800c080128f0547688044020b3000180802a6b007ae081d20fc9240330,
  0x6b5f800540800a75a53180801413371800ee080130700b72480022df12800040805437010a1080561bf424000608002770077d8800c08d7bab000020804e0805db9008ad480761c1a48003c126660001804a07000c0082145100009080b0085de45000190802808005db007bc08008080ee210003b08024080161b1bf958801c06861000200800529005090801e0801bbf0af5a4801c16a58c00140839c0500004481720860f2500003080080814731000320801609439ff00000c800c080ca0100239480240804d27000654805cc47e0c013c0ef81401fe46b1980528ab2f5800020250e400b4119af400120806ae10119d880240e3f000046080605f004884801a111340000408050b7000b8880085805280012080026908003cb00e525006c08003c7080064100770d003408027950008ac802a08001eb01755080240f2b08002c08026810e57b08034081690300283880609f17580014,
  0x80003d08000df03a04500ba76fcf8027201c44402980800a573043bc82844d9ffc01781d631c001e05c280000e06a9cc0004080b49500b91c8026190cd0007608037450056c4801e0d417800380800e57090868803632f504001608003cb0178e08068080d20d004fd0802208013c3006e4c803208030230014f88004087b2450000608038080024b056c50800c08089b300f3e88018038758007802dc6800d20800b9900453482f20800fb5003f9082300801e4d00089081140809ce90005688064080009703c8a0800e0801367012a7c805e0b4318001e0800d85002fc48006bf97c000060800ce300372c800608044a100ac08803c08000835bb990809808005bf00b5008046b2865400a20801529000d5080ae0a9134000208021af00109080160703d40110538dcc000611ca3800280807af90052f8802631c4840084084106f000064868e12fb58002a08240970000b4801e,
  0x800821002da880842ce4d0004e08003f1044e5c80b6080002543a46881d801bfd802300f48b8001c080095f03e3a08018080161901551080440bbb28004812a8f8001c0802dd30026a0802a0809b8d000f548044083391100028c80ca0804e5f001830805408040eb01e4688074046420003613957400340800067080010138778d0036080002506af20801a080de61000514801c040d64007e08015490123a880c801a6d8007e09b6a400720b50ffb00000881de04197c012e082b43b0003d082764539c400d2080097700b92080282d459000d2080c0470001ec800e01b250000491b0a8003804722800480800ae50030e880280800095080015d03c7f9006c0800089080009d116b2100ba0baf840006080366b000960804418000133a12a88036080067f004c0c8028083923b0005948014b6af04001608004c10accc8801815118800481959d8001e0800e6b0450248084080823100c03c8024,
  0x8f87ac003c18135c003208004fd007eb88046082b2f700030c802c0fb09c0042039ee0005808001850aedb0800608063e900360c807259a3c000b405c2080036045b0400420805dd7001a5880b60800a39043d14802251c2b8055e01f70400063a19d000500806f83004ff0807c02c41804640801837003c10801c081097f00214880080abe18002401a0000006080a83700141480520800b8db0b29080140608780010083cb2d0000d880500804e4f01f5288034a46a00000205b9cc003a0800db70079688050080460102c8a8805408a66d90000408090362a20008808213290006f080c60812fd700015c8044080485b00c92c800a44c6b8002a08003fd08004c100498d0014080080f00291480240380ec00360800f4f006ed8808a08159ad000514842c2a3d4c00a2080fff1001928802808221e9000078800c0801d69044fa080b0109540004209887c0022,
  0x83188900072084d608005ad020d1480123f39b000240801d75171208805e08005110bf244809001dc1c0014080cbff0021ec800c29698c0022075e580020675d1800048506e0002c081762f000128802208001912f46b4803c027534007a0814d801ea0800e271daaa480f625f878002008006d980c46881c2cebacc04c0080374f03774c8068d8800c001008005bf02eb3c800c083dfd300038480327a1908005ac38f84007c08001cd00d104802c5991dc000a0801bd7012f90802c060f2800120800be125ea04800a26dcc000020800f53028b74803c267ebc000a0800dab0e073080560800b8d01535c804c04c5b402a20fcec8002249cd640206080179f00c0f8819e01e28c001e0816a150000e0807c02167800200805e85002e18802a08016d3001b14800a09bac000060801fc001e0885a2d000048801a04ff6c0010,
  0x80088300dda0803631c74c00020801583134a508078080035f05c140802231b41400c2361f18001e01bf2c003a0800119080023b11299900540485a0009034110000540225a8003e0dd07400d801ba1c0054080281f0087ac809643614800120507d4001002fdfc002c0239b4002e0800fad107e208020d08c20000c4e7ee80046793fd4025451157c028c02880c030c080041900486c802a0800a8b003510807e08013930a2b4c80b0034394001e92cb7800240805a770145f0804608577930001a4801e0801ecb01a29880205a2fc80042d72b4c0004080133705abac8042083021b00022880548751300026080f97700062c80720800a93013e8080a808007c3006350806611ba8c0088083519100083481f403d7fc00d60800e751380c08018080035523b2308078081a995000360800216b8a400a20897f800dc,
  0x80074b00371480e460654c01be0ed8f80082080032b08005b3008c7d0186337f68024c0800107080017f02f6a1015c162c1800320800d2d143854803408050450164dc802452c0d400e60808c8100033880045b35c000140853780078082c699000068806c17def0003608344710000c48018081d25d00028c8042080014b45cd3080240239d8003608006ad103ab4802e0832db50001e0804a0d45c401780800cfb8aa2b48084040e3c036ebbc9480076080159b002a2481dc080f8b3001814813c0880ee100012c80c0068f34005c0831ee900023c80880801d4b0830f4801408012b300c81480120a027b9000008801e080366b0013e48010080b20100162c8054cc94d4000617ec680056cb311c012c080bfdd007d8c80042d717c001e080e33b001e90806e0467a4007e08029d7001ce88040080a001002bc8814a0817d4700015c812c021894022403928401fc08001cd0100a480c6,
  0x8069e5000294800e055b88000a022a1c001e080042d04f87880382c99a800ac081abff0001b080c60800d8b00eb8c8036387a380068083276b0006888048091687300002880ee06e8a4005c03280c02764e72f801bc03aba0012008018eb000a60803c7ebfd802641000c95002560802e0491c4002a08211a90003f0800c4f4328003c03d1a000ce0a38a4006403c99c0018032d2400240800d8500542480781194b400300905f40072082bf000b00800b2d034790800a22adb4005a9fb5f80018024918001e34752c002601ab300004080109d034758800608000650a82dc805c01ecf4002a080164500245080580869a00026086c54002808003df17c8d4811a08008e921ecd0800c0806011000ee8801a269fe400902ed0fc0010388d9400120800095076aa080c808001070d29708142,
  0x801a17000d98801408010a506338080160860ac00060a4f2800aa0da11c0004047a3c002008034910091e480122d77f800880807105000588805008179ed0000988090194a0802f8080004f08003d10986b9002a01eef4004208008f51b7a10805a03b48405640b9f6400180de12c001e0c0b280026080366d074a44800c0271c40060080030100e3bc8048062bf4008417f0a4001e050e700012793a14001608055b1002640800e0c9ca0300000480280803af30017c4802a080f6dd003c008036080003b04020c800e080ced7000ab882da08124870005f4814a08001c90939f0800608428b70004d4806284e9e000240498f8004201982c007c083f1bb000354811420058c038a080a4ff0005a0801e080b71d002d3c800e18a508001e080281b01d3cc80120802ce100f3b88088071e6800200811d67001c48806408014bd0591f08050a0faf00046,
  0x8000351705e083da0800be1002c3c8048c78c74003608018c105641080063ba1dc0046080348106ea7880120830b410003cc802008013570129bc801e07a0a8001c4a0e8000140800709002a688006080189b00185c800a0655f800260c0fa39000004802e43b5d0001418c008000c1987f0006c022c580034080006d0e7f90802a080187f0447fc8012080205f01de9880122339f400240802a130d1eec808001ea84000c032b4c001c03135c006004e114019a08585ad0000588070080094fcf019880080801777001378802a0b273c00640801f01136e2488001304b4005e08e922500006080080808e150018b080041af1d800560809953000c1c802a0801c27040b88800a26f394005a0801ae30bae40802a06261c000835315c001c08f906b00003c80362f2c38002608005e7023aa4808208057770010c88032082de7d00020c80dc02ceec0012,
  0x489cc000e08c5a6d000020801008018370ec4008020082496b000440801c028398004e5c748c00061a00a00024080d393000168802c097b4000220f51b40024080050302f994801802aa1400380802c59001c9c804e0fabf8004c0803aeb0124208006080020b0d1fdc80120800eb901f710808a080049d004074802608308ad0003108034081dae30007f8804e08108d900015c80240800dd50020dc822e03a24801f20800e21034a1c81020800fe9008c4082fc0a12dfd000008802a0c25d110000048042080156b02ee508058248940000e37583c007850d0ec00ca08015050011a0804ea7a894001a08024df024af0805a3ce24c00780406f4000a08080bd0002288050104368004201c694006a080343700a6e080180800b6f1512f080a4080074f003fc8801e557e0c009c086979f000074800481828c00420c6d08006c08002230880b084fe0e2284011a,
  0x118f58003008000adbe1c488028c2f08800c00801a1101f698809e0d6aec000a04300800120806731009d2c802071e59400160806d7b011dd8803208e650700002c804c0a7664017c15277c000a0800dcd05ce2080020801105085e448004c98bec0024058854004a0809eb3004558801e019f54005e0804717001980822801e0f004ec27cf1800a40ff250001803a2e0003408001a5b1d93880841c69500074028ee8001807d09800605d1be8004817c0780016087a7d70000248024080008b1c0b0c8036080003b08000614c561900781e42d8002668441c005e080259d00099080c8080428504e4a080121edc4c01200800c5f0083cc801c07f7f4021e035098061208003d10800427009b5d00640801f7b00561c800e0802bfd001fc080100800c3100d9e0800e080c221000134803408006ad002814804e08000590800067095281009c0801bd104b9a88006,
  0x801ba7000a1c8022049e00000e082ac2500055480060802beb0070d8802e08006470a458cc04202221800fe0661cc006c09568bf00001c808404a404001801c5f401da08001df7f191881180822799000498803e0800abd68030c80300806ef90012a4801008000ad08000c7c614c50060080079d03b4e480f60fd3e003140a1fd8004c080063d0059a0801e0c5c7c00ec1023f4009a08076df00604880180800607005d188056080143301069c801e0bd14000a60805a4d000b7c8144080399500282c806e08d3b6500007080120800c6100380c806c080684d000c94805e0237d8000e080684500f7b48072083ae6b0001e8802e080258100d6a4804206151800ae0c3cb40128042844012a120558008c0818bad0002e0844e08002dd072f848044080af6d0002cc801c2f072400481107fc00260800371095df8804e6fcd8401aa1a4628002819e378003808004630042b880c0,
  0x800443003c20800a3c47c40030080b80f003ccc804e35ab1000a2035f4c0438080074b0ca1f4814a09e72d9000018807a2d3c7400ae08010f30afb08803c0800ed50030808096081a5ed00061480461e18a8002a028c440008027eec002a0801e1700505080407b0ff0000601c1c40008080491900104c80d808252df00014c809003844c0054080501b00076480880800c3105ea1c824801c454023232bed8000808001f3008a68801256476c00b808008e923f1fc81be0a6f1800e81b2838005a0808e690005c4801a0801d710a80e080180800e7102f650803c0800bb9002108800c0744e0001e87259c001808d438300004c801848b3b400460801cb70481f88006080016706078c801e0809c67000bd080d808001c9080055d00b6410008021a90003a060edc00d2080b9890038b880da03700c02980789e4021c0803f0b011664801e08000890330c0803e,
  0x8041150598a881080804e370039b8804e07865c002e08003b9019ec080180800f4f170190801e0805d170027e4806215c9d00198080010f0fa4e0815608031ed001a54805a7dbb800040053d000054080040700f018809808003ad04436880280800e176829c8801808000ef080025f09fbe900d20815871000174802c080078d30cd948126080008908000fb9db3a10096080007f16efec839002db8c002e080017b0842888078080019108004bd00ac09001202688c00ba08199f900153080060800409046f8c8054080015d00afd4804202848800a28383ec00426bdb700020084fd9f000230800c02c43800120805bb100c01c811a0800043080006515a281013e080009704a45c8004049e8400080800b7b007354802808008151f24a4801203ef58006e080181300832c801c087324003c088393b00009c80540800ec300b94c800c08003e51c365c8036841bc00146080244d0428a480f60800233152ae880160807e29007d94802a080118d076ba88014,
  0xd633bc001ebb42b0000696b0f40018400b6c006e082a4790006f8823493917001c20800a8b1c04cc81cc6c1d7c003c09a4fcb00000c80e00800c410021bc8328080002f0800133176a25000e198cb0002807e000001406f8a80012085cb1f0001ac801c08001e710674c807808018f5004a4c80540801d71032e5c8026671cc80010081022300433880541370d0005c0994e8003c08001330bc120804c08001fd00a9388108080d081003b588096080134f000d74818e0808c6f00ef3080280361e0000808000a7131c30804601b33c000805edd40042081e6fd0000b0801e080623b000274800601ec5800120800b3f011d5c80420854901000040802208023c9000ef483540803c1f013fec813a08605e700016083dc08b8da50000a880120800fd10300fc8002087d49500010080420800755017ca480480800e1d22129480160802b55023f40802a08004fd00a68c804408079a300aacc803a080655f01a1308014,
  0xa764c00029bca100036086794b0000a4809068182c001e080feb30007d8800c0a261c500001080880800edb0203a0824c0802c81008da8813801a838004804ee2800140c5560004e085864b00010480360800ac1004148808a08093e50013cc80280800419004824803e08021af001918801e03c214001208043bd002e88801647d654001808000ef08003a901491d000225db1800940aa9d0004208f90400f68453a0011602dddc03fc0800d3d34460c8138084672700008c801e03ba1000160800e4b217524803e08013ed1e815880460fe3dc000808d22402460805aa30004c08006042dc4006c223dd400a004cbcc001e03b3a0001a025e14001cb03874008a5c5260001830b25000140800e7509038880040801ebb014d0080ded9ea2c00846917dc006c08039af0023648018080064940385480060800ed50115f880ae,
  0x96e0c0002a0800377b1f0bc81020f31e8004008c8d4f00004880060a563c00c008006d300e5ec806608000c508000c7099451002616baac00b208045110004e08086087d8df0000d4806a08007272adb0080f66086f4041004db9c00422c74f00036080023300ebe480220809bf90006c0812e030854007608007d30041b881e612ba6c01400c95ec001008012df1ea4c48002836b18005280801400560803eef001928800a0562d4002ad85eb0006204c14400123cb128003408000490800053059101002a08011a5009414810a02c96801ba08004fdccae0c80800e53840004080015b00fffc80261fc9d0007825c06000b4097c7470000288012161e84000c080008903163c805e909a800054080565f006a98803c080199701eae0802c0801949002368802808056804d6607d54002208003ad84025880740800aab00f820802808011d102f2b080de,
  0x800107086a18803811fc9800420816ae300182c801e0eecd800100804ded027678801e8642dc003613bcf0004e0e7fb4001208371210000f080181fce60001ad1a70400900800cbb0500e4801c08020fb008634809e2285a8004019aec80024100004f0ee890800c0b5f080024062910002a08054c5007404800208030e5010aa88012080038f046ce4800a0802c35000d2080ea7ca88c00c608000a3080026519338100807a4b8000460800107b0df9c868014342c0004080ab89002c648018081006f0023ac8002028c180054d1ab9000063fa18400220800067080010d036541000603f0b40056080c1e10002a8806c387f10001e133e3401240805713000f3c80c601bae0000e051b74001002e0ec00a20801f7b0ca9e08098062c900030d18850000c0825bcd000148802e08089cf0007d4801a07deb8003a0810c670000e4801a,
  0x80599f001dbc808a1f95c8001614288400da08000bf0a72d880482e50e8001c0255300030bd0d5000841d8ff80014082aa070000a08028258a500032097d9c0054c120c4001c0806e89006abc80240225fc001a308cb0007808001b7051ca0804c0e93b8005040f7680076387bdc01e65603d006d20857a5100003c80260803fdd008d80804608021af000a5c804a09c6a000421d99540036201190001e0800bb7002d1c800a080d7bd0004e0805055e980001c0842aa3000078804e080b8c100159c8018080049d0b8a64802008014bd002df48022595b1800020881b8300008c808208004cf028410801408085db000cf880160f1104003801a81c00180800ffd003f1c802e080b23f007e6080321dfdc400b4080009501ae0480540800b03002fb480660809539006f2087fe20a2240034080100f002e8c80486431dc0012,
  0x8c788b000060800c080008301b7688014080005308001bb2f05a100120800f4f0045f4800aa946b8006c022a1000da080158302059c800a0800427003c18803c69db90000601aeec001a0802a4f00983080220b5ac4001a072e98001e0807f390018ec802808003350821f4801e08012c103a1108054d9cc98011c25583000a20804bf70233d4805a807ed801ae082d3eb00021c81b2081c96d000088828e08004d500384481aa0808f4b0104088180456a4800660671ec0012083a0a50001e8801005ae5800120415d4002426c7b40042080079f0d5d08800651b2740032080394101010880220fffcc005a19e4e0003c08018d9001c6880745f5640000420daf800060809c9d00102c80201e302c013c02784c00ae0839d4500004881401c97a801e60800097080039709688d0370033aec00869087200030028a0000220803c43001bcc8008,
  0x81216d000348806c01c860008c9787d8002e0800cb595f79c800608037f7005820806602f154003c0848ac0014080d15d00203c802e1563a8005008025cf0035d8804cbd2b2001649e58b8005408038e300c9d0805e080044300cc6c8072246bd0006008015cd10a070801e0bcf1c038a01b24000245cacd8006208001d30dfa7480460315a802d20800fad07c3e4801208005e714a1a0805208000df080013d0a09ed0044084502f0001dc804c0801237003c9c8038080002f08001f712b4ad000a0800083080025f03ff4900a4043cd0001e0b85bc00c60803ee702fc98800c080015d0123d0804c080195b097608803277d724000a0800c6d194e208026080683b0071bc8006620df8003cab1190000402ce3800140802ce3004ae0801004e6c0000e080013708001e700d60d005a08005d51f82f0805a12f184005a51def801c8080373f0395c881ea51006c01d008013ed18ecd482f2,
  0x3f68c020e080b735000348806e08015d700baf481260b1d90003a080496300116480440800d3d02af1c8082080098f001d10800c080099b1a0058800c080151100bc40807e3d00a4000c0800f9500a3748050021b6c000c080f25f0018448040ae34440068040fe4004e12f81800524a0d9c00140803167002f9c801c10836c002c024b5c0022080605f00fe2880140801021010c408040080094f11784080c8080027768f3508052080111503b28c80380805215008c1480040800c890594b480120f0ab000207e2e900094da299800961f7bbc00aa367fd801140813967001ca0819c308fb80134080010108002cf01264103900815f67003160805e0821cbb00009c801a0812689001c708072081a11f0003148042ba4258005a09e5e85000014803a790320005414152800060809b51000264803e347e700040d5a5900036080025901fe0c805401cb540012,
  0x5fe71c0008037664005a0800c83001690806c070918003c095ba0003a01ba2c00244ebd3c003cb3a42c001e08089f50003308080bd37d000120a1537500001480120800755005a5880545f0a40002e3763a40182147a6001260804223001bf4813608002e701bee8802a01da24001e0363a80012082ebe30001448086080036d1045a8812c08002231c64f081fe39913403960800b89061828801808af8fd000058801c08067270060008008080061f05f5f0800a080017b02bd7c80141f2d0400521798b0007408001af2277b8802e77cd54000602ea40003e21d97c001c0800ae70022ec8036052860000611dbf4009608008cb0106f880086f5ea8002a08121af00355c8082080004f2ec20080120c7d64002a01c9f8001e08078dd006a2c800e048dd0002e0800071193f5c8066080064d48aea880a80800dff1c15388482,
  0x23a3c002a6db7b0004e13a7cc002a53a420002a0822f0900024c805ac6b238008a069fcc001a0c04d000420d7e3c0010047acc00362f07c0001208016970021e4809c08095b10068648002aaafa000a201dbac0684080760f00535c80ac08f7bfb000024806201d9480004688830004208009a3018e34804e0805efd000e70801a3a798c0004080b041000a74809c083b87500060c806c080275301731c8006059bf800200803901011be8801208008051086bc802e084dd8f00010880260a4e3c000a08002652d2598803c0800f292ee420801a08001cf00ea7c80067cc06000f409abd800840800a3116b930800e40768c005808000ef50ef8c82c4081c4390001a4802c080013901a8648094072c24052835df6c013e177ff0001208005e71d57c4801a080176302aef8801e0824fb50004b480060800161013970805a0801ab10202248004,
  0x86d77b00018c80560804681000b808034084d617000348802608005291546e4804209cfc8000408003f1007a408066080628d00468c800207eeb0004e0806817003d5480be0800359296058832a080015b1296fc80fc080004907718481b60804f810088e083320913cc002a080094d0594e8801212d684005e0836f8b0005b8807e134b14001a09bb4800245cfcb0008e08002f9013cd48024080037344b9bc8014080010d0964048006080232f003d4880121b80ec001008003fb3be0bc8006080121f002a188014081023b00058080420842ea10000dc8048946ef40058093cf1500003c800298b088000c01a5600006029c84009a080191b00f8a08024080035f022b78806e0780dc00400802b550161c481dc080044900727485522532a0006008000c108005d1020ae10046db236400380b863fb0000048112080184d00a080811c11300800240800277010f0080540803565000b78800a0808e730005948030,
  0x8000c50414b4800e080326b01a57080100dd2500030249330003e02485c00401ac2bc005a0848ba10000c080420838ef100006c81f208b44990000a885520935c4001e08c6e8002408007570cff30806c082498500055880e01c442800060804e2b002254800a02bcf8003c080024b0c480080ea08014b7001c74800825a33c000c0805617006efc80060b3d980018050cc800587990c801025c4bdc000e080015b080028100e66900120805297009d1c80189031c400580b8a04001a0844123000040800ca9fa3800cc08907210000b080a00555300288c65c4000240a6f98000611ed640008168dcc002a080065baa39d8801c35b71001a0085ab000f6344dd404000814731002f048018872ebc004808a417f00009c80306fb15400200802fdb000914804203e440005a2f3b540012080649f00deb8805e,
  0xe5b9400220800e87008238806006148800260b1a3400ee05cee0011608010930021bc802a0801085001d608034911ad8008a08025f900cf6c812ebef6a8004e59a4ac004e080080f001ff08042080120d00122c801808244f100014c802808015c10041c4801e39a950001808fe435000060808a08033070125ac81340845f4d0000c480ba12b990003a08009c700a9bc80080800fd135b09c80fa083137f000078802a13d82c001a0949dd700001083d00801613002f10800e63fa7c00c402388c00540809941005c4c800e0805e49021d78800c092178d00001080280801f9d005ac08024080753b004e4881440800c95020d9080600805f5d0004b08032bf5414001c81b55c003808001915a7ffc808808006a100c68480200800bb9002104823a08081a7011fe081500811ce30001c0801e8e3b8c00040204b4003e0813171000b0080780804f9100cb50800401a5080066080003d080004308bc2d0018,
  0x80001d080034745b1cd000256a0a00010b6dfc0003e0800c770035fc80220804c8d00e2808060111fc000800800481031ac0810608142e100012c8012080007f08001f701d311000c080040900589880360802f7d00aa0480242f11740014081087d000f1484d808028d900567c810808072e30023f4813e04806000020d8df4004e0802467015dc08034063a9800127e702c000208001fd00b4d080280828b7f00012080300805d65001080806e08006110a7c2c801e274b68006a2266bc000e08002770118888058c44c580002080d0850028fc80520801945056ca08176080059913c294801006873c00080800679079264801c0800089ca9d4c800808077b90004b4802808125c9000b64802c08002cf02a91480581cc71c0050080023905279c802a692d10007e02ab44004808043a90028b480a80800fb3008204800c080279d00bedc8046080052f148890801e080232f00099c804e080fad9001bd886c80807075002c18801e,
  0x80044903ab0c8104080013900ef148036080405d001c28815408001af10f56080060807af901047c80d24498b0014408012c10105d88056080dc510018f480120843e5f000308804c2886c0001a080095f00230c80060aff00001e08016a9003e6c80280802351000744803c0800eb101b8dc800861e064002a149b2802bc0802fdd00df208234081d401001b488014080f21d0003b0810c30f5580044080157f0018b0802a0801f9700073c807008010250541bc80ae08044bf005b2081224e778c004c0312b4008c08400f300009480060801ecb00262080300801f510ebc0080ac080060d71cf28801408000e3065680801c633e58000208005115948a480120812d250005608024087e5f30000b8803008042b5004ca8807e080d1402082175e40050c197a403900802a6b06b74c8184080314509d5b4807e080015d01dfb880440800b5101c0608048080130706e39081020800d8d0e4cec802e080286101e09080063203940060,
  0x27341400140823e99000db4800a081ecf70003f080261d5d840012080137b016b208034080061100376883d4024c10013c080025700e1d8806e08cc8a500002c80162c079000660800f0d2043e4802608001cd0800355012b39044a1ffcc4000c050a1400460801a6b024180804a08004a954a75c804208001b7008f4880280273a8000c0803c1100180080300801bd70010e08012084c38b0001d48038081d365000fac80420812f9b0006b88052080058f0027b4801410c14400880801a110aebc4800e080099ba744d0800c01d1b800100227b8003c1b80a00026080051b00482c80284e05f4000c0eeb9c00360420c00042080374f0014dc80900e843400180800c958b4f4c80960838dc500024082120daddc01ae0f45c000060800fd1006084804e0365e8003e2595bc001e1e6da0001c08019ab220398801e080112d02f574803e0800c3119f67080b4085abd50000588046,
  0x80294702a8c883961f183400041ca874005a2359e000300804bcb0003c0800c0fbe08000c08001250219f08056080028d050c448004028c7400e008fc74004061b9b4002a0804903001c68803008e7427000018802a08909c100002480ae0800eb9027f7880900cc37801ec08014b71c46408072064aac0068957a6400100742a400020800a633f0a488034acfc80004e0809d0100030c8002080d2650008e0800a08005150db624807aa7b718013c0800cc71762e080440829bcd00009880360803b7102c03c81b4080095f9105e482fc1a35ac005a085b1bd0002c882442cd3900006080300d011e8c801a080871f0011f0801e08057c501e29c80240317a4001e080008b0e7ef08058082247b000120805c75c4e800f4346c8000ce08d5e75000014807c13dff40042081036300142880180f74e8001e08058df0019d480540a2433300000c80061535e8001e,
  0x80349d00757c8058080355105040c802ad1f2f800180730080024976aa000f808003050255b080240801f850465e88052301704001e080031301d538805408002d7010920801e08005a7003744807e08041ef0028c8808014f3780034080154913128080e0082c9710001c081780800b890626108012067c2c000c2b785c00260801945024ff88066080057700d174818a082e3b1000108800e08002cf06c0bc802814e0d400c2080082900789881f6080adcb00036c80aa08001eb417808804608001df05865c808c080135d01d65481da01f4200010032f40001a080b659009a4c805e080e1e50007b08030acdfd0012802bb20004808055fd016210802a080d489004bbc8088080013700ba8480d80e4ef4001e08007cd2bb0c0801208c76f300002480140804e67000554802808003ad00b4cc800c0800167080017f08b555007e08028f709b9108012c7353c00783de90c002008006ad03235c80341a9afc0026,
  0xc3234001a113a8800e20802975001a7c811604842800660b8664006c6b0a640006081d42b0000e880d00805c87013a58803c8b11300128081cfdf000f4081423ab7a4003019cb54007403d71400d608010b1001728819aba7b14000a08022030628808086080092501501c80100ecf6400481243140002090e5d1000040802a046c4c005a0b11180006081228f0002e4808a0801349003e78802e05f09400321487080076080350900d88480a20312d8007e08000e501818c807208129e3000a08803608018eb05f57480182152740078081cc7500011481200804393000ce4808a080211302e698802a0274d4000208000350a9250800c0809113004228804e4f69fc005a051848017e0de48c0044242284044a080059f00edd080722be9d400400816c67000a2c801a2d132800722f3ecc001e08001e70242f8807e,
  0x8005d532010c80560806d3901f0b8803a0800c2501311c80687ecdac00d0080008908000c5671a9d00120800445092ac082e80b265000a208225400380801c09041f8c80160809b9500513081e6d9fe84003e0889a41000028801608030fd00ca7483ae08008e12ed7c0813208007f78fcd0c80022689880024205c70000652c804006a080011908002b3010591005cb6aed800120801e0b007954801208000fb037510800608004930a213c80762ab74800020800b9b4bc89c803c7e9ee4010820c48c00de1899d0005852284000140a6e28f000008805e0800cf100987c80da08003f10fea3880700801a5102de5880ce0800371009a3480643110c400208e312c000408000e502325c81a408005b30d2894847c14401c002e0800d2b09f0008054081396f001a588006080107b001e2480381635ac001c08003f5037944803c0daeec003205c228003c9c8ed000600801aab000c50800a,
  0x801c270173d88024136910005a0621ec001c3185040096123be80066330c0c001878aca401320bb1e800fc08002871232a08104391978017a09851c02200801fe1000d8c801e080006714ad0880080803f3d000658801239f134000a0804109005be08048080164503939080aa05074c00de08031c70395c08028080013903c750813e3a01dc00b00806b870003bc802403f6a4003c086177b00005c8072080032bae0ad08054080040f163b08801e0302cc0012080028701718880a808833990000b8800a07386c01b20688a000ac08028bd0197e8800e7c3d740022080580d00163880b410000131c6c808026080cc0d00076c80a0080769f0007bc8080080b43d000fd482220802db5000530800608145b7000dfc8012021080002e01adcc00380974f1f0000148028b5fe3c000e1c9208001c080282101a790810a0802327002aac8048da7014007c,
  0xc1b5e00268080149f313cb080141060a80012080006b0cfd1c800622e98800460294cc004e061dd000502835d000a20801f0f0071b481fe0416b00240080008308723081a2081198d0049bc802c08007bb002e3c803a98bb60000c080024b13ffc8801a080c73100031480180800b2daf951c801c0800a310015cc801802945400ba0817bd9001c98800c0834291000570800608004fdad1ffc802a080007f08000952fbc5100aa080059906ded4807608000530655b082d64a5c74014608000290fe038800cb7620000060800b1b00c6748040100004f02e7c4801a0805d13003a40805e08018770bd9e4801a0812acd0014308088080006b08001153cb64102521e75b402ea0801549000ef8800a08099c700d0a4801408011c303826c80180800a3d01a614801e042be00010ba6c00004203816c006c0790bc00180800d2d11a264803208014d52e6690805808211c70001e080986bab3000420800d03027bfc81aa,
  0x3531f0009c06b8c80048299dd8005002972800e4025d000066080065300900480460803eef00109880920800a570175cc801608037df05e3f880260f989c000a0801655009d38800c08002f909e520803e01c1cc000a02253000480806a690009c08018227fd00014133808001808009a3005d388034092cbc900003081ac080f2770026c880a0080b39300ad8880980364d800ee08000df08002930155ad00660841e370002a0800e55421c00060800c95004738801c0800053241b0080fc061b78027c01e2d0000808004c1080e00800a2182a40024080015d00e30481a4026cac000859f0b4004cb564dc00020801f97001270807c0808c3900238880088e59380042080022d0123ec80668a22a8005a0800cbb00ec54800a08000ad08001070d24b100320807b77008714801c08000fb109f74808c0801e4d002bdc801e096b37f000020803c0214d8011e15c1d400e6,
  0x23178007808006490067c880b406822000320812cdf0000f4800a1effa8001202247c0030081c8f50000b4803c080fe090047f4800803c34400041891bc00260804a3900192880ae042d3c000408b2a4100006c80320808465005a80800601d1a4003c08005030061ac802278148801b80873f1b00005881900808d71000558801866df9800123291b40360080229f00578481fa8b6960000ab9b464003608020b90af2608014082d780018080ac610004288054b377a0002e07814400720802c8101f6e08012056b4400720a36f8009008045ad0188288036034af400020800c2f004138801e0805abb01038480423a2b68000a0800125080014b0245f5003e02c6f80060080217d00209880480800e4b03bee8800a0808f1500998482c013e6f4008a0800c77081b80801e08079b100056c819817d89c026a251b40005408056330006f88034,
  0x3779640032370358006403f2400066080077901a004803c080044f07a4cc803208017cb15632880b293a0740054080df730023c4836809eec4009a092274d000018802c080558500d490802e058464002c10885c000cd3bebc005808000df07548c8056ce705802ca048e1400a6483888000e6254fc002e14dc30007202bcec01b001fc74003208006856108f88012019a9c001c044c6400500802b55047b6c802270d3b8001e2103b400120e69280006080156b0035c4802a081357f000ac880360800a67ceabdc8198080bcf3000aa48140080010d038c2480a86c8a2c00121c886800b8080246b002bc8806209024d90000148012428ea00022081a02300018c81463a28500126080c98f00089c82fa08047a5007b50812c03d5080028080006108ad3880360800af1546d4480060802717004410801a0800a97130a748022,
  0x2c40d4000a08003470c2970800e0801c190273dc8006080f535000848803a0800511011b2c80903a86b4001408109d5000254803a080052f04738880860800293010f4c8514080d2bf00015c80184d0754001808005d500d5e48002090c907000020801c0807a7d002868801a589054003c019ea4004202a53800106d7ec80078080011b03b8f88012c2678400721087200038080c0bb007610805205166c00f01dc25c0104d090e400de145628004c080759d00ba3080b6230bcc00ca067b30025a08007c30095e4805808009fdd44c24800c02c73c0018080821f004884800c032c9400081430240090080e1ad00209c8198cf0454019808738c0126419b30007004e2d00062029bf40046080038b01a94080300800a6362e26080de16bd740006520d8800240842d000320812ac70000f4803c9e02840004,
  0x80042700927c802608003e560472080660800bb70143fc80700800abd4c245c804e79c9f8001212720c02ae088e58017808002cf00886880202eed280046638cf4000808026f501cb748034080630d0009fc80320800c890a0ac0806c12e0f80066082d1c9000214801e08b6117000020801208023450b7a84801c08001a532b3148066080328d000528800e0810a4100220c817a080013900dfd880a00800745002298821c11f9d00024080082132b908800c0993900072c2172c017c08004bd07273c80fa17388000260681ac01f6080048107dce8805a0803ec9005afc815c08e8e4001e65e0e0003208a4cc001c08002511a74bc8020036674004e080023b062138804608070ed004efc802c93de0400129234e0000a0800c9d005f04806204eef8001e08003df1ad31c803ca04dbc001808002a500d3dc80e208006fd9d1ca080080c9f50020a08000a32225cc830c,
  0x81b487001aa080380198100040080090700b7f0800e1a639c00842f133400246c93dc022008000e94aaa8c80087dce1c0042142bd000360613240012061ee0000c2bee980664020340003801b9b0007c08000ef014688801e07e6b400020802c59002cd88028021228000c08006d90047d080200827c79000310803c18ef68009c872440003008002510133a08022080249b00795c80420a46e8000c080008308003f509ba0100140800b11002a08800a0800805077a9c802a08000170e44b08014080e017000bd880a008000e3069ee88048026d78005024437800e403b170000ab546ac002a09721800fe0802f27000afc80de08000e533437080d608009d9012edc817007b0f4047a5b78f0000402f44800260800b2d0073b4805e08005d5002a60801205e0140012080009d245fb8804a0808a4f005c8c801211a220003a,
  0x8001f701e9f0808a0802303034a1c80a8056fc400060ffa20001e095a3e5000024800808097370012c480be0440280242080281f00544c812a05fd000498060390008a080004924bc7c80083a1f9c005a08006d900a61880302b4c980024989690003c080033d2719a8801e21ac7c004008083cb00513c802c68022400580f8e440026080015b3113088028080015d08001850aab3900480803bf50009d88018080a0b5001d28806804c448002a080247d0395e4801e0803653064618804608006cdbe17fc8026c97b800082595aac0060077c34005008009ad0019f4801009bf6400b405eb3c04feb2c5d8011a083d82b00003c806e08001b1049a98808a0800f4f0797448046b33b080014080008301dfc0809a093f0cf000024803008001e700765c80840bd4140050080118301789480481669540060075f44003c080402100521c808e0803121001e608060,
  0x4fb7800500800ce30032c8805808002d70343f8803c57dc5000209f8530001e6203a4002a080118d001fc082265ad35c02728c08900084099fe8001cc228f000d40b4cf8007c082d18700027080680806c7301436080be080b61b001c2c80020801525004a6080221ffa4c0042080ef63004128803208280c700026c80a2033010008408000ef080061101d48900e208000e9089f1c8002869360000a08048b9001cbc805a0802573004d88802a3b0f94001e19f9f800380846c3d000208805e08033f1000ad4807208101a50058f881040801ead03bc5082b80800b1b0cd340839c03cd1800220800b3f002f348098066a04010e0803c43016f48809c08b9c0000a256c8c00620800a990260f88022046044001e080549d0011e8800c023c10001808000619cb5e0803c097d58000c1d50b0000c0817cb70005e880561380f400240593ec003a,
  0x8018a708918880540801e3d015be0800a03fa44006044f69400080801d9902d4f48010835ddc002c0cac8ed000004803c07d22400a06adbd401e29bda18022c08000b5080010f0a3a7100e00ea95004a20802c9f09351c806c08002b304236c80f208f54b300005080180801ec5072dc0801808000bf01ded0800a08fb309000024800e08019a9001820803a0800dc9589cec801813dc640012ad8638001408142b5000110800c036868005e080a4d500024c803e0815c19000320802808001e700a5f0805a0800853466a0480140800959071f0c801608003ad007458801e1b33540032080065304200880a20801625023e1c81480a755c006e0805f470006e8801008005e7012ee88078080481d000b28801405cd4000d62e3f4400240301bc00020498b8000a982bb400620cd75000887e79e0015001b6c000080b5250004608003b333f264805a6c16b0000c,
  0xc7710004224d884001e0905217000030802c08037a30014188172044a540488080025702ec6480660801843003c28c0a8080033d08003a10195590046774b94007a0800e8702b40880640800035080010d15cc01002c74180800122a466401980806f8f01057c8022076830000e0808d2900019c800408031c30085bc804208023f30166c8806007246800920a5eec000c080051100587c801c080119b0025bc804a0814dcb000b20800a080004317d81c801ad3b7d8006608000a30ba9f48028080017500cc6c802a0803cf7001ae8801e080017f0888cc80245ce6440078080250708451c8018064c14000633d038003c080040f01fa40807824ced001680800397006900806223923c00f408003d708c2ec83842f8cd403da0c4408007e0802c77009b9c802e8c7e400012080049d080059f005a6d000208001252de218c00c0813391000200804803d93000280801faf05502080720800427005c4c801a,
  0x34dd180222080199702fe4480020265c0001808000a702801082ce1660440254080640100586c804871857c0012bbe6b800180862f5d0000388034080003b623700809c080036d016a58800208017c9002974817e67930800f60804e3d018f9c81389f8b7400203a01540028027294000808018f50057f4804e080076d004d308016c3be44007e08001a5080028d0398b900aa0a5b6c003628f088000c41ffb000300800f0b1088f0801c08003130082c8800e0819309000b5c801010c3a404f4396acc01f616276800142b5f20001cbbadd800542b7e80001a03763c001e080043f003af0807008c910003008011a52f9490804208022f700b19c806c080002f0534b48002748930001e08006850512e4805abf0a8000e4080009508001eb01d979003c08207610004c080d00800fa300d3e080f0033cc0005a020e2c004a08166850002788004,
  0x978d98001a06195400280800815843f3c800804b73c0096183a18005209045c01bc068c4c00f80829fc029e081518d00027081aa0a0b5b300000c833008007eb29e02c800e0800ae5001c00801e01c724001004fb0c000691f1b8002608002390b801c80780809d2d00426480480807c19016f1c80180c4ac65000004802e08000530cf6c0805c01b7a8000a3f6a1400060808329002f88802c08026c90f1cd0800c080b59900482880040557100038040480009c08011150cccb882080e413801b208092f300121c826816c3bc04040415c400a640c7d0000e080033501e4cc800a0802969000d8080320322b4001e83006000160e9304002a1ed86000060803f0d00b4e4802cda9dbc00640800e570307bc8030080672700dc14800e08ada05000058801c020b80000c0878e0500004880080809829001ee8800c6afc40001c,
  0x8239d7000b68809421e13000540800c4100790880300e1258003273003c00780800a6f18a54c81d80b72c4015e69fcb80154080009d080025717d4810048080386f01f290804e0800de5001ac480320ca8d00016036abc00240800fb530dcd480444d9b3c000c08001f700f85c801808011d106460c81ea08b7d0f00001880c675a59c010a0800d1333d7c8800a0802a5500450c807408013810040dc8004047904004804824c005c0800a31011624802808007d3008b14800c154e0c0164080050946b78480520800e59030d9880384a6d580096080950500031480040800115349404808c055cc4009c0d19a402b609b2b4500001880b6035d64023e080033d007dd0802c087d6a1000058804808008dd04c1c8802808003a90800821004549004e2bf1f4000808000fb00f6a48018124c940022098dce1000018803c0803979008d00800c0800065099d68803296dfac00540800713c346048082,
  0x817c6500133c81eac9321002ac8d0f78034a08105f1005104815c06709c006464e6cc002c66fe8c000a08003d74584d88062080952d000a64802a080fc4f0054e080280dfcb0000808084ef003ac0800a08006d30ad2148096080006751ae0080fe080743f0037048010a72254000ea97c780036089f0df00001c80340e9034004a490ba00004bc36b800320803f3d0060ac8022360450001a0802b99002b4c80b80800e4b5d68048056299da000280801bd1068850803e0820dc100010484626167300052080568d0090e480180396e40006080009d0838508060080686901b5d08026080d0210001c4800602c6a800101bedd800f8080300d02aa1880f008009c700230880de08ee93300001480040801349024474802c80d56c001608003010410a0836e44eccc000a01995000566afec40006157ef800a008016330287588018080013901acb88038,
  0x68fbc0028b64bdc0062080052904fdd88016080055101d814801e08003cb08004810042c1005008009ef003ce0808214e50c00140859cc009c0d4e7c004608000fb28d610806e21faac00220b8f5000aa373c2400240801e25017d2c8054080009724ff8c801c108f0c01ec088e0a50000248026080855d004a90803a080066522095c806c01d5bc00740738c400ee0485a0051209ec1400a008003c7019f8c80486a9284004826c25c0032080babf0029c8801c226ec000560876b9500003480540804f7b00a93c801008010e70037ec806e0d631000525e859400261a8700006a08098810007d4804409f62c000c0805c7d00047c805aa67c48005eb986d4000c080017501b2c48048084b83f00008480020800abd0033d0806c23f8b8002e09dab5100000c801807f20c006208004a3010108801c153b1000061117440050,
  0xd14ce0026a080460100043c80ac0801a03005acc806c0800d8b34caf480500801e3d04064c802e080006dd1df60800c08024bb01222880cc0801549038df080a801dbe0002408000e9041ef883360d7ab401f47f66c400220f2400001a080032b0dfffc8048080f52100029c809442fdec0086080d01f0012688012081641b0000d4800a0800133310b908014083c4f700014880240475600022080314500c354803008a8edb00003c80080ae53c036608001cf080085300896100ac0800edb0a1fb8800c0940837000030800c08005c90806b8804408023c90021d080a2028bdc0024080312701e2e4805208002b300b460803e0d2bfc006403795c009e6260200150082d80036a08088cf00090c801e080062311127080060876bf70000e48018080c383004794808a0800b3f02b02080e6080031da0a8848136080059909d008830e0705f4000a3106680024080037109c990800208005cb01d4d4800c3de854000c,
  0x8002f510140080182eb27000560800ce304871c802a0800503a3511080e8081e5cb000300801a08dc05b000044818a692628033008105190004688014037f30013808005175e72c08082080317f09db84801e0819e770007808036080570500c4ec80320803eb9000710805408000a7080011b03909900180800c83011c9880960e32840012cb432800e40839d5d00004080f008002e7009b2080f66cdcdc002208004493237908066080a11b000a8c805414fc7c001201c038003c1b1e60015203b984001c097bfc01640838d4900025481320800be901bd78837823ecd80114080011b0f1d808004080040700aab8802c08113ef001ca08046052eb400240800dff002574803e02fcb0000a08182b10001a4801e08000ad84fa808018082e900024080219700958880122246ac004a0313f000060805e8b0070b4802a08000c103917080822fef2c001e080009502bc508030080fa6d005c708038,
  0x800f533c88548016080075100889880265183bc00404ff374006e092e8c7000020802809981000560800e0900fc448054021314001e0806467002680803c0b25080046122ff4003010ec540002081470700015881fc080164f005b208152b532f400cc0800cc72f6c548204080038b2590f4802a091858006408006c513be4080060800d1324a65c8018081eaf700098480020801c09069f80802e08008cb006cfc80ea080a8c700129080b40af968003c08061c7007d108056998fcc000a0ca170002a080002593540c800c080683b00024c80440848c4100038c802a09bb51f000008804c08308b70002d081e27230f401b40fd7c40032080109100874081540805aa9025cc8805c03b7e00028080023308007bb00b6d103fe9c5e24007e080160f08a2f880180829e3f000b48801c080108501fef0804808013190a04a0803c0521b800060800f3114c0c480200800ec303b81c8076080944b00ec108078,
  0x871de900005880060af7cc001208024d9039ae88012080016f017e94802a08024b50a2e80804c02a85800f2084986700008c800408013ed20595c804e08008a504faa080120a89e4002a0ba498006208000e9080015b01393500540805903000764802409fefc003c202c7c009a080032b0185288060080040f0c7308837408004635c49e0803c08024cd0cd01880760800d3f029ed480b00864d5100002c804008000c50458c48032083d861000068802a080433901e0a48484081bacf0001a4804401a51c007c511a4c0020080904f0001dc801e079b2000040807e410014b8806608008f901e21c8030080c07d0098dc80740801fb5018c64802401c44400040873b490000cc80080286fc00dea46428002408060df00082080aea56bd4001e878d2800044dcf4000ba01ff5c005003520c000406f744003e154a78008e0804b77023a9c830c08003011d802c80fc099b79700000c8164,
  0xcf64b000240800be91494a8804a286fac002a08011c30029c08004535608003e08217df0001048036bb5890003603cb3c00040801bd10e1e94806055113c008c63e774005a0b729000ca08006d9010af480a401cb5c000408000610c71048042103098001408005c9007f40807808123e9000dd081b408000b3057918806c080033515a710822a28a204021a176e980032080020b080064d00709500540d192400ee088863300012080440804e79005ca8809a08009710a30a480440802ba302761c8028025c2c001e40ccb000fc080224b026058806e28237c0036d10b100006085b465000124808a2cced0001034c1100024cdedc80006080f3fb0008ac808c024b4400460801afb0017e8801e0800a2101613486fc0801a2f001c8c800e08469bd000038804210d6440016080024b0084a8804e1b6054000c2ad9ec022808000c70c426c8056,
  0x8009772fe04c802424f2fc0004080c56b00303c80063f69480018133818001a06b15c000470c3d40006080d397007f8080187ae650004e08004630254dc80d42c01940064080355102ee9c804e08020fb14c628812e0805bb1007b0480306fa8ac00ac041d2400e001efd4038a373b4001000a9740026a0800283084234801e0801c8b026fd0806e94e55c00224da1b0002008076db000850801c0800955018e58803808284b1000268801e08f962b00004c801e080035500bb10800c08a0d0f0000c8807c080056501faa0803028554000660d442400b008003f1012944804ea4b9e8002e080a98b000504805653147000f0024d10007808000896aa860814e03a29c005a0b9fd002d60cfd1402d2083744d000080801e08068870035bc805a080512300d150800c3b99d8006008000fb0167d8802a0800251170884803a0801b59001b3080c0,
  0x8000a70648d880d2080011b00ec1c8002080faed0002c0805e1000095025824800208001336b3f00801806c31000a0c9537000b008000a708000e353fed100cc04457800ea08097b10028ac802e264fd801dc080485900f55080a20e476c001c1fcb24006c084297700048c80060817d2b000ed0809608003df008694800665cd18001e27fe340020080101f032aac8012074248005274bc4400060801d9f01aad88018080001712b2088062080cfcd008084801c304cbc001808002410915e4803e044d7000360654d4039c080292300caac838a081e149000838800401e99000380800293046fc0808407c498003408000c11240b0802a1e7c5c0012089e17f000018805a08004ff089c64803002808c00540800dc9011b8c8006080028300a5f0804ea5183c0072080092f0171f0801a0804adb0005d4804004f6bc010a0801e2b000808804013903800240666000056,
  0x800c316f15b4805a08005bf07d7188026080eb5b00085c80700832a6700006c8038080b00500a16c80401ab32c001e180000d2c436080b608033fd01b68c803ad200c0007e08001a308001b10275f5023692f4e8001e0ee2d4004e0802209000680803408000ad0453d885cc0800b5d06998080540d9c48001e0ca631d0000048024021784000c0e4fd4001c0ae5dc00d208003295cd4e080a4be4188001c0df020002a080ca6900054c80060800a6361c080801a419e64000a5fb5a8000e164a4400240639ec0010080d1ff00495c800803da24008e08011d11d37d880200932480024039b00000a2faaec01860800805098ca081b203349401aeab6f60003e080280d016c3480940800a6107b11480020800943001be8809a083c6a70001ec806648e658036808002e3021b08803a0898fbd00003c802c04e6a4001eb2f5e0000408029d709a5a88018,
  0x807973001770807808002a1020580802c08029e30046188004080e73d000ae0802a08006b9239ed480ae0fa53001e808029ab098f6082640802bf3002c0882ec01da00000c0777a800260812dc10015ec80100800d215c5a0480ae0e706000787177b0000201c2f400060800679043c60801608000bf1beb8c80660d198800684750e800961591c4001608000117b0c00805a080006d080040f037dad003208014a111e5b8800408002590235e0806e0804903007e34803c0827e270001948046d4250000a80800a7f001f50806c08049370192a880e40b07f0052e082656d000414816e2dac08006e79bfbc008a054e38001e08078d901898c8004080023b146cdc807a3885500042080366d00da5c80460800a1f006360808a08012af08139c800258bcb800540800407250960801e51dc9400900e39d400c024c55c0012077fe0001008000fb06abc080500402a0003a,
  0x800233080033d02268d00300801a93000b94808408001bb047c34800e741fc801b635911c03d208020110223588058080022301c6f8802408004bd01dca0805a1b3f0c00383f0b2400280ce9dc00480ccfe4006c0d104c0084021054000608699f700003080140800a753ff03880640dfe00004808000a30cc15080309f8c70000c1a7a980002154a74001cd43dfc002a2e36f800320dc09c00240800281007604807228d51802b8080077900270880600811d83001918807e07e554003409882c02ea04eef001e0997a90001808029a7007d808070080591b000c608032080394104e5148024080050900355c80ae15b9c800068a839c004613ce00004a04bca4001010172400184f8114014a06199800240801529001a40802a080071f9593dc802008018490ae854801c08e7f400840807525000354807e,
  0x1b8c000f4080033708003a900dde901dc08180410011e080107e2b800074081684d0008988016106df400080f058c000a03937800140614e0000a0804205004a4c803c0801fd3000bf4803e08017d5001eb880100804625003fa8804208d8e4d00002480542ad5fc011408013af04b54c808a9e2110000604d5a400200800f17599764801808001b7015494802208009eb3c90308020080006719f870800416d4a800261045f4002492b54c008409efb1b000014805808467b10001ec804208003fd003b5880320825740286080038f08006490041290266d7effc00ea812728002e29603400382e75fc00583c3864005c0800b470b8aec808408032f3020014800609d6a00138080815f000230807608000490800089852c25007e080015b0db13880d8080065502f0588072080044f016c8c801a02abc000f49b332800140802ac50206308064024828002c04f4500052,
  0x23e35000680813ba90013a080880aca100024088068008410d1c0004408090950041788012068e24000408419cb0000cc80240801aff00681c806808013ff001d3c806452e6b400a282f5d8000e08023ad0d03e4818a488d1801d682488401c0080dc3900099c801408000591a03748034080028d005acc8024080006508003b9028b0d00183687b4006204f9c0000a0820d4700038481ce7ffa10007e020e74001a067d20003c021cf800300c5278001211d71c000408017b9000d7480960453f000802522b0006012f4f0012605087c028608003e5008058800204162c001e08011450c4478801e080e6c5000104801e080008308000e50a9ba10004168408004201c3a4002608080ab000448802e416c04003c2fff34002401c0d4000e0800be135a0b08220080078b129690848e08446c01660800a970015a88074,
  0xac2d280046080051b227514826a080101f3da148829413ec60000608004691a55b4801ab0eea000280733b004b8350120001208670f1000104800a0801e6d0a6ab88054080006108000c1030f01000808042730065f080461b159c00200d3dfc0006080098904cbf8803a08005110320ac804808006f7002904802c08101810023cc8054080055db01d6c8106080c9050040388002037b4c001208001d305c4e0802201dd540092093328001608001c9015a7480b62f3360008229a5c402480801733041aec8006070cc0001c08932350000188044080003b08001fd19c5810046879024002c060cc40498286504015c57159400180804c0d0025b4806a08ac9000540800029071e3880300802af1003228801808026290020e88030081089d0002b881b808003f104403880a20800c5f045b5c802e11ff580018369ca800121befc40078080006708000fb9943d5001208000df04f9208018,
  0x200d88003408000ad7667408048081865300021080600837775000090806606462c00c61f8bb8001a0816fc90004b48018183344004009fabc006c080001f0b52fc800e2458c0001e0868f5700022c801805323400ae68e538009c0806ef3000740875c080842500837880f0c5a1580042080164528d2fc80520801619003c00801208004ff0175bc800c19cb0c00360db918000e05ac5c002e0800b8904d9a0801808013f9005c10802a08000a708001d3031ca500780800065af9254800e0803b9b01415080404adab000061800fc0014080157f00128c804c084973900003c804a02389000540803e1d00a19880ca234c54001e1c5048000cb939a0001208009351c9ddc80720812f310003d88008036658002408000ef080010f48cb81001608022e5002274803c08022b704aa24801e0800599022ce08008080002908006fd05e5d10022080247f002f0480842d420c004e5a4e780020,
  0x971d00032a3bb8c007208007ed00a1f8806008f1c550000288154080005303b10080d208007130694ec8002080474b00044880161d3d0c000e08023a7011a708024080c12b000ec8801e01fda400d010a90400148ac004058804d384005408009490432ac801208265cd000de8812a9536f400420800407822c90805608000e5025684800a08002951088d0805404753800560806697000334800c091f27f00001c802a0805281032810800a3cbd0c001e08016b52b61408080081d400096080038b01b524806c0804b490008fc80debc288000600807b770028c0801e080101f17e8a4809a08004bd58f830801e08142870000cc800801d27c0064080160f000a14803c0f41dc00a214cb80008a08063c101449c82fc9aff7c03a60800e7100793880361e4be4003c0804d810006b4800811acc4001e0801a890525f8800a080ac15007ddc80620f8060002e35b6bc000e,
  0x80082913ab2c80da08001912afd0081fe080468d00a3fc800a08042910020d0801e080179b00254481ee8dce4801c808073f3001298802a0e251400ac1e365400ce42fe00003a08010c100c3cc80020800a3d085318800a804bac001237bab0000c05f118006609cda4001a08016a900957880340bf8b00098080175d0819a080a608107c3000234805a080146f0289e0807e22c41c003c08000c708004bd03bdfd003823b9dc002a085edb1000068801c0bbcb0002008014590f29b0800a442464004e0806209001a40826a082a011000174849808008cb02232c801209a878002628e22c002a0801ab9042508800c0800a7b029660803c080064d26985880300800b8d0022e8800a3666240026085a28d0001b880b4689fc0008a66cd24000c08013d515d9ac801201c850001801a14000480801b91017350804e0330c4005208000e50256b080560800089080062f02e7fd000a,
  0x8005b3007c7080280800119270720801a08b6f5900002c805408004cd1dde9c80400800955020e8c80b02c5814014208020e703b2e080020bc42a100000480420803c0d000c88802a3ce09c00fc83ef04000c08000b50dc96c807608001fd015198800c080121f00b190801411115802160832191000164837e41cb6000160455ac00ce0800dfd261038801c08003fd013320803809b8f000100800b9b01545080cc08017bf00d6c880b0081b811000de880220846f4300006c801807323c0042188d6000183cff30000608001cd43acf480240729fc006e080008308001f30b6801001c4fe3d8005452ce60007e080103d001614800204682001c0084759100012080fcce75e8000e029a44004e08001e76e1dd080065456d400280802e1f008f7c80f21469f00018080137b0144808046045ad400baae8580001208191ff00257480360327f0001a0b9ee40004,
  0x80137b02583c8030552354002019981c003cb40244001608006ad004b48802004ef68001e084bfc5000394801e080f04f0004f080283383a000368f65d4000c2aca74006202d838000a5c724c008608006d908007c90033e900a2085a0070001fc80060800083048058804670ce0c001804f23c00182b9cd400840800071c522cc80360815e590005e880360879b4005a71c17800c0a17c78000e03aeec002208d09c3000018800602c28c004e3b83e00026c56f84000a08002870c5d00809008038990062a08024080068304fd58812c037140049a08001a300f9d4801602bf20004a1f0084001c259224001e07bdc800260a8d0400282901e404800801f0d00bc1c80200815295001534800a89ab280038080230b0173688016080346d00144c800805ffb40018126c5c001e0800c5b006a108090,
  0xbad50002a01ad9c003c34d15400962bddd8008a080266f001b3c848c08df84006c08016cf093e04800e1aac58009c0c49a0001e08035ef00196480040807ea7001314801a08002a502cb78802a086c31f00013c8084146ecc001e08133690000d080300800b5d108190803a08001b11831d4817a08018d1081b58800c0a1c700032081563d000104801608005fb0043e08062089abc01b60806695001c10833601eab400a203b800002802bad0004e080813100387c80780b00f40026080e1f70001788004080018500ce1080d2031914004216d1d8000208001c96f7624808208001a5009ba08032080846500085c800a183fa8000e08b8bd100002c808a0801349215ab8800c15e1a0009008a8c0000c0541780096080290308bd44801c6b06c4004802f09400a466179c023e0801541024b1084a608ea3c011a0800049148cf08082,
  0x1bbda0014a2c1404000c08075fb00869c804608013450150188054080005908001af027c0101ac83f2a80034080ac5b008c40805a026e140032a9d1380018d925a800520802a650a844480184e1f140024080069d43b8048008080cf0b00020c80284cf56c00025f48a80040084ba090001c880540806c5900381080380802c69002ce080046a4ad8007803ea48003e09511ab00001481e03b86ac055e1c39d0004e08035dd00a144800611583800f60805e8500e4a4812c08028070208e4801c080625100042c800c08203350012b480181cb834001e063e5800060818afd0008f48044081147f00166480420802af1026150804c252b88001e8ab7240036ba0f3000240825bd30002b880060803853017994803002595c005a0a6fc80018080821f0009488014189b30001c0800f95186f7880b60b9214700000480240801eef15cfc482ee022a4800dc,
  0x100009d11cad080e21132a4003c02568c00080802e37001244816e13db580028080038f00c58880420938c400680def740016039fa8001e100006bb3892c801408000b508000e31d464d00960806cf50007a8812408039cd05b1a0821cdb1ea802640804b490064e080320800ce302ef64802402e07c000a08000a708000ad09ff61001e08403970004748012067bc0012e080011b3300a4817e08000bf0598c88026080518f00373c800a08002650405d8802008000f13c83a88066083047f0003f4818415eb44001208100b50000f0803e1fc094005a093ec95000020806c0804d8100246880661b867400ac0198cc00e008025190e3114803608181f1000548802a0801c13022fb4802208434a700006080fe0800dd5001184806a080b6db00033080200800e4b0065908004080062b0327d8806e03d664002e033630004801f980005008003d713f36080582ad410005c0807a93002ba883dc0800e570074408170,
  0x8001d307b948808c1a4850003a0803d370390e4800206edc80048124f88012c0804eaf00f61080100804ccd0013b0804a01ea0c004e084696700008081cc081522d0000d880c02472d8025e080041900b5a4801802559c0044080103d00f9a4800c080368b0008ec802e2a5580000e08ba22100005c80a8091c840100080008b0377c4812c01f88400f018ab9c003235cea8002408002cf1193508028495720003208248c002e080013d02e4a080440809cd70002d8803617b16c00125d608800360800071080079d032c8d0022080acd9000e588032080ec5100158c8018080018508003a901828d003008010254262ec801601dc2800140805ba3005030801e0290fc000c9882f40088055bcc00026755a8008408002819d92e0805808000f1080056502d03100b008097150014b0813208079a30183dc81d2024a680044466600011a01a824000a4e94680044,
  0x9ceb8007e08003733f9bf4801a08b798003a08008f5bad374806278aaf000d20d235c04d20804d83005d7880261e4a3c00dc0822081000174808408022db005a6c80545052fc015808018c700c9c4801c08053f30003fc801e29e9b000260802753001ad4804208476c5000040803c02fc48002438e2800084021b48002e08004b1007524801808029050005ac803c0800617018384803801fd5c00428ba48000240804bbb00b5b8805e080c8a1000d74803c01e39c00380801dd70eb0b482140801597000b4c818e093710003408030df01d988803c0804ce1014250818809247ef000020833c62cd28010208002cf668104807609aeb37000018801e08001fd00c9e4801e0806ca9001f8080180800463008130803004731000321633fc001690c96000020802a25016964808a5c4a4800520e8fa400ba4348b0003e03708400707ec7ec00c6,
  0x1eeb400a620c010003603cb4c058a1cddd000a609632400205c1f5c001c0801c2d155c1c800e08e4d79000010801c0800955806bc8802a42449400020805c470005e08060a3e3a0000a080058f0042cc80209b0a04003408010510018fc8072080062f182dc0802a080041b1f136480021082a8001c08002dd008430809608108c7004ac480620d61c0015430ead8002a0808963000a8c802c080332b001984804e033f500024080cea70009f880820803bb9065c4c86080806b890006ac800663c638004c0803059008fd0805a259c14000608008e902a210800e080a1c5001574801c03873c00149372ac0010080089f07e3cc805608052bb001cd8800620e6e4001c5e88c400389222440150080032901311480a208008235307b0801c0bb4b80032ba52fc00360805413000b3880280801b730017588042080007f08001197f92fd002a01dd0000b4,
  0x802e8500571c800472df140042021570000c0801e0101273880bc080016702a3a080ca08029bf04d484802a080065b00e3e882f60a46a40106080002b08000678b1ac101620b94b40036080259f003630847c080e4b50007588064080d4b10002d0800808456290002c080060803a31000b9c800a08006f7003c60800e08b946700001c807c0800e710fb454807e044190006e08187c30001248006080655700236880460811eed0004bc8036080041911d8d0801e0801b4f0048b48036080100f006858801e0aaea2300000c8008136b040022080205105911880260806cb3000b8c80d00817beb000c6c808608000b518d600824c037f4801e60801c3d001ef481d2b52e8800860255a40006100007f0621a080e208064930068c481160800b1b008bd080ca086d43500003c80c0100055d00c12c805a08007db0085c8801e08000ad080020b017cf500260811a7300172080760936dc900000c803808107f9001274803a0801871011d308032039df4001c0800065a7295c802c,
  0x78f7e0002c103238000c080a13500017081180800eb7075f008008081ff99000430818408017f3000e88805008008c30468e880fa0800c0b0735b481020895a95000030826c0814a4f000328806a0800943088efc80fe165f9800a009598800ae025e9c011a08101800140801a7b050570803608001bb4673fc81005c7c8400e608057af00eae8802e0825d3f0007448018821b74004a4f73a8002e01c134001a1d32d80048033e980012172b7c008a08001a5218300800c0867da10001188070080138704c3f880c61072140096088ef0005a083a2bb0000b483e00807a0500b084821004798c003008011c5001924800c0ca06c005208009ef0080a080267a06fc005e01f1b800e0061e38005205bd4c0002080df67000530802a05cc0c000a087738008007eb78006063b5d8001808168bb0008788010080036d038e38803e,
  0x6ad040006e0800be900e3cc80f608005ad0031d880b44db61000581aa6600054292428003c20c340000c06bcb80008081b677000568803c0800de7069ee0805808000895c1390817c1786a8015c0673c0000a0803821035b5c803c1586c40042080088311a45080060bc304000c05763c009801ca6c00ba12270801b6042d6400ea1089380120080df1300057882ca08001df0702148028080159b001b2480300941340030897d44003c080422f001f2c8002161f08001601eaa40012080007f08001330677b9000c080589702b560803c0800679003ac880120871afb00006c806c068cf40072080095f127968801818000116805f880b6088134d00008c80582902440056082bd7d000250807c082589d0003d8801e0800a7f0244ec806ec8d580026441bfb8005a03a37c004608000f1080024b0ed649000c0812701000ae0804e080004708000970330550012,
  0x8006cd017e04800a08acebb00001880261af024000a09db1800980a5ad9d00000880400832ce3000048812801d528001c08009556b4a508092113e840016080135d0122a08044080bee50017a8803402139000140808c7b0001b8800439b280016208003cb010cbc803c080adc3000ffc82f4523ddc049a080026900f818800c080348b0011b08010081006f0000f080208cfa7000300802e19016f308054363ef8001c080010d0134d0804e08071cb01acac80540230ac000808180a30000bc802802289c00aa06d0a800060813eef0004ac8082080022d00a218802a3a776c0026235bf800e20801d87027534802c1e09d402d001addc00544d38f400b2080006b06ea00810e0e372400440871c4000a080008b0348a880de0803f4101b68480020800f43390fe881ea08000c1080010f016fd5023c080059302bfc4800608002410cad50806401b64800180b05f8003c,
  0xd42d4009608162c5002ca080e608125db0001b48022080550d02df30801408062ff001d0880423342ec001895ff8c001805965c004e080b885005cf8803602673401c0080022d05f97c803e0802141000ac08046c04014008a0805e6900966080ce04de2400103c051c004a080268f0127d0820457962803a008001612246e88008080a1ad000e3880821babfc009608000ef134a48800e100003d672ae4804c0800a21004bb4806208010f1472df08036083221b00004c8006080f7690002188042080061105bd8c804e162f680058068538005a080009d2ab0ac800826dba400220800511080052900600100844b8b6800801db918005230396c00083a1c7400b2080735700456080a25b7a9c00ba0800655158d48835c0336b003b80800a75004b00805c406108000a08004cf08006850036cd00020425300028081a6630002a0801a0802597002abc80c6082550b0000e08042,
  0x8911e30001188058a77a68045c080421f00f6c0806c081d1c10001088008080832d004bc88070029a480032080f9b90000f4800c08015bb00538c805408edcc002a080001d080001f2da781005a0800623080062f0039bd002a0cb0c8002a09dd440012080094f08f90080cabd198c001403c634009c3dbcec002ac4d04800601b61b80028bd36d800d4080003d080014b070d0100180801ea1005c508010c089100050080061f0072b080120802b7b01eb74800c0819cff00008c805208000fb080019910a91100b4130458001e080121f003bdc801a0f644800ba048f5c004c03e6ac0062082fba900012881b0badad801060800167080032900efdd03b430e5bc00a40801d1b001094804c0891eb900003c8066080002b0753a8801e025944011602f2600054080269f001778800a09ab54001e0803a5105ca7880144e2380005e434ba4003860f10c001813e59c004c,
  0x788c10004e0809e8700c29480060800745003ac88036080048100528c8030020f1c0048253644006008006790cba6c803808097b70089cc800408036b900bf4c801e0db888000c1e81600018080e1250006308030080259d0acfb0804202c6ac00ec080125f0192f481e02cf48c00f085b79400ba08010730029e080e46e9098004c0681c000180e48d0005404c6c80164080047f3d2920828c0d3f68001e0800c9100c684803e08fb74f00001080280801af3176e80801e01bcfc001225152000840804ec1018a08801e19b74400480a8598500000c80b00800a6136d15c801e203ff0004608005153562a481d012645400c4080095900407480cc08001a501bc3c805a081731b002250804208000351b68f4800211b378000a08014b100276c804e08072c700fac8802a08001190146ac80f208d028900004080180804a7d000490803c0806887004c288096019f6c00a2,
  0x2c636800c008002ef1921488102278944002a08002cf035a70824c08014b100201880a60800aa909e8bc809e080658f022ff08010707910004a18f81400dc8e4f4c03bc0c1a66700000480fc08f792d0000148004254634001804137c00180800cbb138bdc80060825b370003008024080137b0ea7f8800e080181d05629c800a564ee800b40801d7d0229e08060080025100a0e080720f758400b60801b6504b550802801af40003c080042d0333d8802006ed28000a0273cc00424c8f3001c4080aba70030e880fc08140fb000130807e0806367003c34800408039010003e480240800e71044064800c08000fb45566480360801c130c6ea0800608010bb010734803608083e90026b8802627a5a4002a209e480004080000b080007f25e6010006274fbc00180801ba70047c48038080d0ff001dd4855e1d298800ea080005903274c801c028b5400260800e6b0d07c080780800c070021108010,
  0x800287005868800c19a73000500800463722f90807c01df28001a39ccf4001e080e93300476880360802e3f089384804003488402be0800683002d0080200830979000740803c0800ae5001618807004084800ec8f0a700052023a840320081342d000ed480460805c09005ee080600955e0003e276b2c00280501540050080003b0860ec804e44c2b8002202136c005a0802f29017b20802a01f05c0032080224f000ec882a60c2314006015835c0064612e7c001875d9d40020084a705000044808808001151b10d4803e019d68000a084ea7b0000548048056a84016e1106e8012e34c05400a2085eb4d00023880d202540c0190081231f000984805608011ef001478803a033984004208004e156cb5080ea08000f15991e4c042021e2800301c0f0800022212c4009a08000c701d0a080482228100044,
  0x801fe10656d4800aa6ab20001e080014b4cc3bc801ed6ba98002c47e430006a08000c70262d4801e202d40006817201002c203b514022e7740900014080134337c228800a08007b50e15f480da08070ed007b20800a3c675c0338950fbc001208029d705bbc8802411087000101a3190001a0800b5101174c8036781570003a01d184001a080928d0080f88024080006d023080801008009f71a36a0805a08008e90b438480363800003592d40803c080d3a5003fa880e46d170000aa080399500598c813e31ae70010e08077b900256c85f40232340072153ab8000a082030900129c8048080029308c8d480480814879000e048012044f70002009fc5000463e319c007e08005d1002bf88038032998002e2c80bc0018080120d054444801e6c30f0006208016690138c4809408000b553f994804a08001af00b21080c6080c8f90003f4802e,
  0xd2d4800360aa23c00065b5040006c08000b387e108800a080365900a1348002822a30001c02a888000c296580000208202c70010848060040e440480080acd900105483a6080062b0de510803c9bf808008a0804a5700135c8012080be5b0003c080500815d45000460801203fb8c0006098ab000880819513001fe080621560d400a212d888000a080078b26ac3c8012074520000c08009d9001f68800e0800e5700a82c800408015170eda8c803618ff1800260801c4503fe6c8030cd78cc004004d034001208001cf258ac880440800fa30075a0800608442e500034c804209713000ac0806305000558817c5914c001d40800871703ca882be0817e330025f481320801cb70015888138066b4800b4082b567000460803a080d1710011f4802c0806779009ebc801008001cf080dfc802a080008302a4e080200994cc30000208148021cf0000c067ba80002,
  0x800107043c2c821e08008539b903880540801145002cc080220801bf700d2cc802408003771ef77480c803ba0400960801159015ef8846808005b3041af880160984fc009e0824c0001c08097d90006188002080550d0004848060083109d0003c48006080016f04aac88024080d60f001630802a0800347014cec807e714c20004c080082132761880120800ffb004bcc802a05d6f00014086ab77000158802e08006a303b1b48008513c6400463b9cd0012c0843d810000488110030188005208126ef00453c803c08009fd23583c8014c5f674001e0800359080038b00dbc9007808025f7002e788006080df690001ac801e617cc0005208073e50007bc81a40800c5b29f69481fe45e598041c08041bd01e6a0810602748c001e03217800080800a49197ee8803c8f2fd0003a0805bb1000a1480260800409008ff080360800223015cc4801001b4bc000e0800a3d002258801c36ef70015c080037308003fb0040690020,
  0x8138650004dc801eaf9570004603a47c003201bd4000f60802821001414846c0804ed10298d4803e0800097033880801008010690ac260803202231c001c083f93b0001d480184b6ef4001208010c9000ff0800e069e0c003c30ddcc0082080031d014388803c0c92a0005408004251991e880140803e5702b6d080240b1668001e769b1c00403e98a400368a87600074080041b02bc88800c080006503322082aa08001070f798c80062586c0007808001e70f5010801e0800cb5007944803c08052eb0005c480c2080692901875881420a3a1c00d83594cc009808004b10e0f3c8076080046348a4b880a84b46f802640803f3b000e10813401cf78006014c018005a0822f030004e48040086e32100006c80140f7244002e0803d37003090801a08014450010cc801e08004cd0038e08004080042708005030068e9000602bee4003e8b59b000462401740150,
  0x8021b300ab4c809c0c3b35b0000048102082be070000d0810c0802b31010338810e08027d100371480c62f3df0007a080fabd0001048012359278007c080122326f6a0811408161fb0000a8846e03cc3c001a0b9828001004c2a8004451c140001cd97e98002a0816cdf00015c80603611dc001e08001f7012768801a087d34b00010c800408029830183848038080064d04c2c48126039a40002a08544db0002bc80a8895b4c00040800c07002484801a0802fcf000c2080180872311000170805a0b3a5c004e08017e900fe60803c0801a9305e948829238f49c011408000b508000f101d275400e657080000c0802047005d98801e0803a030006f4804e08f47000fa05ce7401142c133c01dc062ad40012418d3800220802359002f6480d2085daf1000030805c08003b302dd28806c38ae200030080368f000dc08034337cf80078a660c800080801cf30030e88036,
  0x80130701308c802403a64400380800fef001e5c80360b8ec800b8112428005a387c6c001e21f558002646d494003a884aa8000e08319a500034c802a0805bd5001b28809c080002f0df660809a3305ac0150024cfc009005a084002608299090000e08006089f5b300005c800c0801fbb02b69c805e080001d080001f0ccc01000608000e500fa1480a808020ed05cdcc8054b9fa0c0008080a31f0003d48066aa57e0003008000590e0740801e08173830013c4807608008803e40806839000270826c08000a306098880d808020e3010978801219bd0c00167c8558002008095390046d880604f4a580052080017b02538c802608070e50009c8801e3469b400d60889831000060802a0816a0b0009fc803232b7c800940d3140001e082c6a700009c805a08b260d000030801a14287c002e0aaf40001a355d540012080276d000bd8800407bea0001a,
  0x1fe780048080044f00e6e880420800241067614c05006df6c001e08023e300e9c8802e0a722c001e080065b0262e080080805363018fd0801c02b278000c0809f05005b8080380800b47001bb0805e080050b00fe1c82280a66ca100000c801208001852c3a60800c08000650cfa98805005a9080006080025933b42c801808d3501000044800608567c70000a0804e2c90e400f408008270047c4809836242c000408006c509990c803e026c7800160803dcf00abb48254b978e4036a08000a301fb0080e40834b2b000258803c0800859ccc540809004b12000300345c0002449453800140801c330171d0802a0800ad9001bbc80120508a8009c08028df003860800408aec430000188068080268100b918801e03d304001e1b19100094080346300610880902d229801ca1530d4001c0802a8902349c800826457401f60801da7006cc084b804cfd0000609b204001c,
  0x11313c000e0800761038a2880040802acd00165080265713cc0012080159701706080040d54980014080025129ae90808408106550019a8803a0e0c640050080003508002e7082c3d00761d8e18003e080132d0017448016080082306e8808012104f040030087780f00003c806e08149b10004608082080041904dbd480502484d4003c81a4fc00a802299401f0081be8f00042c81ca040f40052008000b3080013709a201005409dbf3d000018800202312c0016081f415000318800610c5e4007a08013072799f8801ea6f52c005208007e10026b8801e0bef5c00440806d5d01ae648028088cffb0000b4801408006f700814c8034029094000c088c20f000084800e0800d6900ad50801008012c100111080440209a8008202e23c002408001a5009a2c802010c46c00760ba8d00086080591700a96c80ba086b700324039b6802a60943e5100001481a86879fc0042,
  0x8000c108003f504016501700c54c4001e8ccb580022be4a3c00060803a0300e0b8800e6bcdf4000c093c34001c0804c61002424803c08003e50218ac80200a2cf4004604fc080074080014b22fba0802a0800f4f59206480b40804adb00085480460811a1f000108800209053c008a46d8c0001e080230b0070fc803408001cf0800713007d950068080246b00d9cc807c08008db4e329482be08004454ee3e88036025eb4000e080092b00b4b080600f1510041208026c3031ac480780802c570745a480360ca4d0005608009a907c04c80309278740006546418007208030bf000e2c80240b313400780803ab700040c80421c2c0800340498f000120800f4d13ba1480308c79b400545d4374000808455ff00015480ac08004c702519480486d40c4002608000c7012e0080c608008dd002044800c080b6a50044a483b208002c5080051b00d429035c1072c0000408003fd0347b880a2,
  0x8030ef0628c88002614c3c002808d372700002480440800281028ae480100cfdd4005c04f5c400dc083c0fb0000b4803c2e9974001e080016102d708800e08d177900004c8046045090003653868c00722810a0019a08023c9001d2c809c0805ba300160c80880801145003234827202cec0008e080a8c7001e24821208009556d688080ac2aea48012208031c7001a0c8006032668000a0801843045114805a08024d7002c1080141ef0c801060b745c003e0800115d637e0803a0800493172cd480126a9de800020808f3f000304806a0803d790003f0800207e34c000a09cc48001e084d6e70001a4802c080aabf0015ac80101e6aa400180800347042624801a08002390e27c080a80a6818900001080040802717001e18800c582b1000060806dc1002544803c080ae6b0010a480da02f4080156080c6130005b481060326a002820807e73000bdc80509eb33c040c,
  0x2c778003e4931fc001e08005779f5030809a080011508002e7022e2500360800067078210864a0a570c0076080015d1ef2d0802607f90c000c076994001e080125f00a870800a888d440014080092b00d03480360802267002108802208a1a4003e03b85800160813f6d00032480064b07b0001e0db69c001a0478000046080be7500026481da08017b3001740808c071e78002a7925fc00301e3464002a087be000a80801223002590800c1f5b080046080002508000712fe7ad00b404dae400120aeae0002a0804bd90047f4800208071ef000628807e08073bd00f574813008001cf012b9480d403638c000a472d1000e0080217302cbd081080803cd1002ba0818c02b928002a080004357736c80729c83b002020812037000204814a294828000c0a8a2000b408a197700007881220808bd900d78c815465f9dc000e08198f5000f70801c,
  0x89253f00004880260a6c34005e5cd540001290c174001a023558002202157c00840564cc00621f64c80048036e680030c66b680060585dd801307745b800029e25ec0022204c00012e080038b14b93c8072080d991000340807c080138b3abca8800e080179502d65c807e08004271b1f9080284c72e0002408057b5022ba8810a089d3bd00006485f403c23c001c08028070028d4800c080152507aafc8032bfd2a8007e2ff0bc00160800d1f05e5c08002127b4c000428e6fc0018080022dbc0184800c81b8ec001a0804273001798801c41268000540800f593f74b880980800d8701629880222eb8c400420fa3e00086082c18f00037c820a08017cb002bc080a8080005908003f503dd310028131ca0001a08194f50001c480460f43e000300801bc5011700800c080004f087cd880060800f0b009ccc801208a030d0000d88018,
  0x803c6b000f44800c0809ebd0009bc800608015cd001400807c080005308000d30c7519002408a8400048080004708002ab035671004211c0640020080055d015c5c8052080059f00d3c8803c06bbb0006c081093d0005288012290a2400029c9d70007608dd1f1000024808c03ec14006a4dd79800920800cf101f4b4806608006f141ca3884c00718080024075b40003c0801df50929888024100000b6cc000802c58bc0800040800e3b275160803c360fa8000608029d50056dc800e0800f4f3bf300806608a5fbb00006480781884a400760804801016758800e085f63300010c809c401d8c001008003fb33c7ec802caba28c00108ce50c0042080094302a0a88050080375d0005c88022040584004208000e9041280814408800e70000a880ec080011b0a0d20818a080ac450068ac811c05bf0c00420801f97128a708076080071303c66c805a04491001c808015b500c72082846401080028,
  0x5e3340004080236b00330c801e08004c7487680800277785400d20277780024080138716099080125e984400280a91ebf00000c802a08000290800101073399001208000ef088fec802407db1400540830a9900078c80ec7712cc005a08047c30014a88010080026b06c9a8802008c26e3000068801c0800bcf007e90802a02e1c400421a890800788451a8004a09ba2c019835ac8c049e2e96a8006408008bf51c9008020080032b06994080400800a49b5d1c080720815115000c24810e080b87500174080bca576e800be0811e3d0005dc803604626000260824adf000094801c09bb2c0068046aec001c09a3a400060800f43001398804a0804d950229548034430ee40006080004308004490459c1003c080015b037398807a080977f0003a4807008014e3017f4c80800800c83632774813e08431b300011883060800dcd00731c811e08000a308000f1192b71015e0800a93021e6c81bc04f21c006c,
  0x8003a902a2d8803a08025d9000804801a16f090007e08002bd00c56c800a08183110010e080180806fcd00207080380800277014f00808408087dd0075288010081e05b000498800e0804bf10004b4805a0800761749d28806c08040db012250800c08073210003b8803a1b6804000eca4fa8001828112800160f8a0c012c3c657c003c13a4fc053408e46402580800133020fc4805c2c52dc000608000f1cc8a80800c5bc2e8002a0804f190080148132050ff00004080565f0187f880740ac9400004075a380032080134300129480180800295331994803c19ea040070080143b05a384801e0200d000181813e0002408001df0228a8803208000c50338748054892f6400240802abb034814808e068e0800441c80e000120b9504001e080024b07ff408010af2a200044aa60d80174080038b72f110816294e19c049c607cbc01b8,
  0x43868001c0a54b000180ec1c00014080539900ac4880420c78bc00840807a27002d7c8034083b8910000fc81d00228d401780ccda402a608010730163f880f28371e40006080bb5b000758803608209c30000c48022032bf8002a08024df002b5c805408001e765004c80440805b7900c70480b23edb400260080da29002980803c01c2e80024100000d831d40801808001e7024b90800a08008cb2b9a04803e0800d2b0631008094591c18007408003010503308010139a7000320800463006964801c08023c908b314803e08008e11ca408807001f12800660c219c0042080025f01c098808a080492b003eac80363ed64801fe8322fc00262b4e40001c08052090036788098082dd3f000a288030080103d00191880360761cc008a08000c708001370d815900480800097027f08801c85ef300086b4d6f4013018b034041015ee64001608000b3080e088050,
  0x82097b0004fc80302d9b9c00a8080013908003c7013f2500641800007b4ee5c85be1167f00018080370701fda0800813003000700801ce10008d0802c0800425021608802a1aa3ec004e037a180066499d14001c083b1a30001d4803811ec3c00220800943003f908056ab662c005a0800a490286d080300353f0001608014b100dcbc809608000df08003b9079b190102057ce4000c080609d027624802408002b30065f4802a080075500c1e0805c175018000a080b80f00315c80080809a4f00055480ac0b06340006a759e00018035a9000aa0735f4006c0a1e1c007008006f1a86bf4807e080003b0651a8c1e03fcd9803ce02977c001c08669fd000084803e0819201000b7880760800f2519c11c817008000c5080010f4c825501d8080312100618c801e0803b53065be080d40422f80006603c7c0012080abd300abf8804633d10400181db464000608002a1b1f480802c,
  0x62e38000e0810903000134800602cef0002e5837ac001e022128000808003c709272881083f00c800160bc6040186083fc310000608072c607bc0002684db800280803761005118803ed68ed4000cc71324002408016e105af8c801e08008db4f0b50805208006492fbfec80320b0133900000880240855e7300010080ac4a9d1801d60801bd901fe6480120805abb000818805e3a4a0c00920801a11000da8801e08001a500e2fc829872ce3402600625840016080084100a0e0800808010f30054b0804e08069c100022c801e08026d50009688046080e98f00024c8066080004f179ee080300bdf0001bc080f4c3000fd8808408002336fe880800e04bb6c0016075918000808000e3080013d0e7f89002a080023900698c803a08366c1000420802c080026901d698803401d0a0004408f2480048080060d050e5880c4080001320d000816808007b504263081620840df50000548014,
  0x6676c8000c0800eef094e90804e081ddeb0000b48054080026b009a148030085ba9b00009c801aa30e980018177568004e0803a310015a4819202cff80028080f241003d08801e0cd6ec009c553d940014056aac03b8a7f01c002a08220210005b8801408002870896b08028080013d015a8080f81540f0009a0201e4004a03fff800a633c81c004e0801693091c20802a0801d4b1b6f6c801a0805387001978800a0822b110001a4802001f40c0042498380019c4d3028003e14426c00a20a3ae1b000008805a05420c00043792fc007216e948001e368a540078080008b0890348048d2c2dc010a08029e9037e38805208007c901896c808c081b6eb00047c803a080010f03b9e8859408000bf0800277019d4100380803a030025f08046081a2c10001bc808c0800b0302d1b480a801e72400104432a4000e7c246000300816ebf0001408004,
  0x828c3c00120800cf1003e708006697d4c0026082cd9b0003f8801c0803ba7054060802a299304006e080580d02e73080c0080083300293080a008004070201908060035610000e0800347017ec483d80800dcd01d084803415b10c003050accc000c080193120207480981f960c00a208004270c47b0804203613c003a08f4d8007204a724002a0801b7f000a208042427ee401c40344b4004e080045d00ed588084039a10004e64ef4c0028d8c4bc0078d257e4004e0801c2b005c88803c08014e70010808042613ddc004408000590d3aec803a08000490b130080020801d7105479c803a01de9800782b3f6800020802db3042d94807608045ad0115f8805a08000c5080017b1e03fd0036a97d7800300800e3b00d48881880811bfd0004b8815c21a82001b09d3400004c08003e500c738803208043e7003afc806499b66400300a2daaf00000c802a,
  0x8011693ae558805a080005303681c803636cb28003005b368001e080635f00090c804408028bb0087dc8034080aae900017480127141980012080040700680480b408005d1019af480ec096b840262080009d0dd880806e1c1054005815a52400740801afb00820480b85db1fc0008057a6c000a080015d66ded88020080044f03eb5880760ef574008a08019490053888018bca558007a0800445026dec807c08007e1021684806e35044003d6080074500506480185033ac00541219a4005c080074b04202c800a01d1f000aa2c4854004608001b7019410807808000c5013ce080080801115000ef0800c080455300f6b88168080028141b88881622a291401f21fdf80006413a0b8001412473000300802b6900b1d0801c0802f5100b2f88038080059f587b88802207749c00540801b05028584801e080003b08001c9084421001e609894006601e7c80042,
  0x44fc70000c139ea8002a0801c3300df14803e087354f000088806a080999500102c80c80b95b4003c08995401f8080a46900056c863abf5368000e08895af00007c80520801a050022c880120d9bcc001e22411800b032549800280800251080038f0113e9006005a97800c60801529115fa4806e08112ed004ed0802a080177b0009dc800638c930003a080ac6100b844800608092f30020708042080029501dc7c809803c194003410f2cc00260806e45002bd88030045308001e09025400960802605004a60800c0b0078004e12b8e4024601a32003e409f3595000008816e130db4021c36580c0024460654000473faf400180801079005afc8036086753500004880082e475800780802a1d0066588016142674000c0c5e740060043134001211e890007a08025ab0f88cc801c080810500228c800208000e519c1c08064,
  0x80091d2394c0801e08002a1080038b00d0d5002605a808000c9bf5a000d6080f7cf002eec80540801511088cec80de0802f7d004290857c085799b000198802c095d40005e081da0d001944802090f854008a080098f002830800aa6c56c001408a4d5900004c803008039af000c44801217dbf000221c6fbc007a085cb8b00015880b408015c50981d08042019f3c007008022db04bda48092158ff801740800047080009517642100160304ec00420800481d16670804808003710c08a0801204cb9c002a136fc8003008000a7080023b035c89011c08034ff0044308064080d70b00046881640800293006a00801e0827c1700005c848a0801223017d90801e0800dfd0c2844802a7994a0000206e2b400780c98cc00220aad18002c08083350018d080e80800d870204c0803225814c004008001d300c7d480687cd494002808b7f3500006c803808526e10000448018056d2c002e6d97400078,
  0x80044306d6a4807e0800025080018d21b551000c01ccc800321aedd400ea08000d30899808168082665d00053083de0e4e8401da0d5140001608003e50273e4809e08004cd005b488082087d065000024801841af54001e080009508000a75123290002178f24004201c520007008000592aed0080320801343028234805808057a9002904805009c11c000a086d96f000078801229af3c00f617b66800780596b8009c0800239006900802003d640005208020e30252fc800e080aa6b00220080d608616370001bc8020080d03d00019480401dc13c010808001cf0f0f6c823a4bd9b004b2080686900598480420801fb5000b1880820801c8100d67480023f63a0001208be5f700001480460219300044082c0410009688084059920000c080116f0052d8801c08000970fe79080720866f4001a08233830011a880180800407009b188064162a80004a080aefd00028c800c0800593051e14800a,
  0x84a34000a0376f800501095e8003c0876b310000d0801e1ffbd40012080431f000550807c080179500a9f88056ab6044007c080138718986480260800b51594878800604280c006a1770480090096e58000c023190000c08003fb009048803045ed18008c08012733fb420800c0803821007118803a626ed400320801d870023f08016446acc00ec080283d000994808e08003c7456a5082f008ad30003a08004d5005dfc82fc049f3c003a080010d043890800208001df41363c805e06d350007a08001eb02586480901585e4004e689c6000a2084c57d00019c8010080079f0d1b1480260e4d3000460a887f300000c818c0800cb3059994803008358af00006c80202c82440076080cd810015c08026171b14002808657ad00003c8066181188000664e12c00500800a1f6bb7e48082b6f0b8001808000470f92e88080080015b080032b0380190016,
  0x800fbb021b9883ca08057890120b480200e7e5c0006071368004608002bd007ddc804a0805c4b0112588028080468b000b28800e080fe690007fc801808074dd00031c80b204279800900800107011bf8804e080029308003a900ab3d004408057d100526c8004080a4b90020ac8044080008b01a69c80060805d19021058801608000bf2a257480300800a49002ab4805c0d181c005e080006108aac8817603209c0016080341b00ab90818808057b500074081ea080051175327c826008000a3080057701bbd501841674b4001a4faf90004e080346d002b54801c080149f002184801e0805a0d000d2080f00800107093300801808086630054f0804408271130007d8804c081f607000510805602142400460837d81000108801a0801b551bca9c803c082742700049c801815775c000a0fe5980014080eaad000260801e01d78c007c10c88400149eb3dc01e60ad829d000008859e0806ae1000da480ce0525a0001606adc4005c,
  0x5186c001208001cd08cc80802a022c840100080526d002d2480380475ac004e033ca0005a095dec0102c6707800160801de1018fcc8032081cc03001148872c0810271000680800c0800095051478804621f264001416d80c00300807b350062e4808208000ad043b30801a624a0c000408005fb003edc806008009e30777b4810a08107530035c080040356580038080ee19006068803409f960003c0801855004c98804208024d90087e4802a080546b009150800c0801981038a4880120810b7d000294807808001bb08002e300972d000803314c007808002f5054a64803c13b614002808a12c005c08469d90000dc801e0b89e801420800167017c04801a16e19000060801b4105dfdc809a08034130601b080480803ae10212a080a8080021d053370807a252484000c1579dc003a080002b0c5490803c081e27d000708801e20c04c00e60804bf70014f0810c08001e70e41688338,
  0x8959402dc08001a500c4ac808201e27000620337ac000c9358cc000c762484006a080a673001e78804e0800481056cc4805a08010b10013c8803e02e324008a113e2800480801f3900e2b882a00877dfb0001288094043350000808018f50133608028205bf0000e15c89c002e08002b302305880420801c4b001dac8054080cfb3000dbc802408674d700015c804e080013d0d6278802a243d5c002c0804e79001354802408d597900001c80100800ec300774c801e08000ad0f0168837a08032590016e480120806bbf0005e080160800c072199548020b2315c03b808006d308007570027b502ca081d21900015080600802ff9001fb080540804f670002e8800608137470001148006080109106bc10800e0b995c001e080041b01f4a8802405fff0001205f8e4000405910c001abf95900006430c6c00247ecebc0012207f28004808116170001b880940806a67001140800e,
  0x554b54004008010a30184448006080069d067b90802c0812ca1000188802a08006a300238c8066193aa8004c080024b46db8080140804c8d01fcb880420814e0d001c64801208074b7003910803a080098901415480184bf6fc00ae0aae500078080ca8d000540807446b50803dc082beb9000360806e080003b08090c8010032904006805222c000a150fc0002608004450046dc8012062bd0008e0c9324000208129d90015b0800c0b288800a805e88800d00804a890009d881f41f70c00120081e2bf001280804cc5e788006c16a6d0006c0ad0e8004a080fd0d000374801c02f7b400b008000b508001071689a5017232a4c8003e0800d79002e04802a0371d800a0080280d00b8f8813405af500030080112d05af1081362d1ee4002a080042d0780f080c8036100001c08149cf00010880320c03fa9000004803432b7ac00660801f0f001a708152,
  0x6cb9c00b8080005904439480c808027c50006bc805a0800397014c98804e15b63c008808008270079d4801e0800b650e67f08050080422f04e1f0805208006550ea11480200803d0d00253c8198080410b001f048028046b54002c03b83c002808646c00120800e750066c0801a08001eb081f04800a026ec800721a66040044080044f0800493004e35003c01a194011208632e700003083d20801bf716c7ac811469fffc010e2ea6b8007e0802d49006e1c802c08d49400164520b80044041600001e082823d000694805e30db4801c81d3d18003208148a3000cac8042086cb71000070804208008dd5f7ecc805a0800043085f488018b25e38004ed9af14000c86dd2400460802b1302524880b0091028003a08053f300207c804211bb90004a0801c8b000c5c802a69c5f8003c08000a3016fd0805a198b2402081e558c041a08006ad33e118800e,
  0x8019db06678080a27dda5c00440801cf9004fb4802a081dee50000a0800a080d7ad00416480b4bdd47c0008080063d007dbc800c0801b650096148082080112d00ab18867e12b6c4000c080988300a3bc80261ae4f8006c08002b308003c7005c81005a08039e5000e9c80720801e2b0c7bb8800408019ab010ce0802c08218930008c8800c185950005408018c10056788016076b24000806ff5c002a0816ac30001b880d0080156b013de8801e6048e4001a080015d03eed880400800a7f6c15a880020410b400ea097016700001080180c0b60000c080017b00d4088054076d2000d20ae994002401d54c000c3d300c003405af0c00320a8310009008023530007908016080032b024414801e080c77500034880c808001b10283e8801e0c592c00e40800ce3046bc4815a080007f1ef9c083d4d84c180004b70e700020056d10004601ea8c004a08017270011908042,
  0x25fc8c00a21a77c8055e11d5ac0018081ea63000cfc80200804aef00600480120816ec10009f880602ba788001e08c2240022042a3800f2080052f262604800c0807f8d0096d4802e080122b3206a0808c0801d75001f88802a08020ef00feec8016150eb800066322140014460ffc001808085b7001b4c804224ba2000289eb9b000aa080079d0422ec802a3cd9a80078080006d08000e50be7a900c6055f240016023640003c080b069003d6880140248600016074e2c0048080a31f007be4802c81a07c000cb674fc01260800f4d01da5885dc0a39900018080251900094080060b9915b00000481985479c400423539800022022e9c00240803761000444800c25551c008a081140b000798805027ff28002e080c739001d64803008004c706621c800c080283d001b3c80180802b7b01e1448038080564d005584804008009c700216c805a,
  0x8c757300009c80082a254c000c08065fb00ac64802407a12c002808021a109dc1481b0080243d008d54814c43f2bc009c48e14c023e01c8c00074461e1801241459b0011a080443b000bc481ac08da54007808012c100c7c480180832b670000ec802e08b0b6f000078808a6cc3240024080095503e07c80080802195000b6c803c700d24001c08018c7003e1c8008080175d00131c800c06ab940048080232f0110d4801601f968001e08018c1001404801a0a359800b808268b5000b28826c081f4770001d081c608031c300caa4802c08c84c0078080036d00f23c80604e9b1401b006214c000c19c4bc00ac080132d003324800801fa5c015c085b4bf0000dc80460a86d8005c0ba160000c082a27100023880280800c95238c38809c0812c2f0021c081b00800017080008b1931a10006080241707dff48074180001d0bfee4804208021130008988046080b8930003fc80a8,
  0x8005110196808032104b840022428748001ed3bb7c00de080031301f7a0801a080626500076c80822c8878006236226c0042031ae000600e07e000460800b990428c48018080bce1000a5c80300800043043dac801e0803cdf019d28801e03e3ac005a3b5368003002b90800de08001152a88ec80740800c5b071c8483f60808c2700090881ea08052a500183c81fa08000c72fdca080281a4390001e15e6ac00380804f6701150c805a08019a905fe9080046b34a8000207a954004608005cb073668802a08009ad15a9bc804e067ae800080800d8b00122880c40802875002b50805608d0eb5000014808e0676f8002ac732b4005a080065337950080740800d55003368809a50ab3400a408001071189ac804008002e7083b5c80960826add000bd080480808551000ea0810a07475c000408d47b900002480680b76f7500000480cc1ce49c0052080023312cb2880c6,
  0x2800005be5c00803008074dd007c2080e00803853043d2080e40800aa9002af880a20d259c000a0800907a3a940800c6809280042080107b087dd480502d8b240072080235900a12080c6080800b00ad24801008012732a7b8480a20802f05099750831a52831400a60804ec10200d0804e081d7bb00062480fe092078003ad447d400b608004ff016f28802a08002ab00b2c4818408112270005c481d403170400080801b4f01cdb48072081fcdb0001c0804c01e2e8001808009f5007c688042080599f01743c803e69fc0800a20800dd30243bc801608003b91b38288032080010d08002ef077f6d00d8097e1403240d847c0036126ac0000442fc7800a806c13800983dad0800a608011f51c6e6c801e0800ae7438630800c08022090084a88068080e39f0003c8802e08038cf000bf481400850c690001048108053d1c01080828a09000214807e080238300b2f080b808189bf001620807e184b540072,
  0x80016703406480102c30040056099bd800303ba4280040080009d119a7880ba09d263300000c8068080399b0035bc802a15a700001c080080f072348809602b04400263ee2700136025134002a08013bb354a5083480800ac100180082f00806fe30009a08012088b577000044801e08007d3c92ec0804e080b11100071c803a142bf0001e081ce05001aac8050080145912fa54802a04da8000463aed8c00bc08023f902e39480041a0f3400380287ec003c080017502c6d480544f9874004c080031d0800493005cad002408396df0002f4800e080606b000268802e08662a70000cc801408004430c00f48046080ffa9000228800e028d9c004c056b1401ca0800833009cd084c66529d401ee0259a80022080193301a604805c08324a7000094801c3e11d4009808b296f00002c80364ebfa8000c0804c1b006040805a165184003c0baeb400040ff96c0006,
  0x8011590053dc806c080094f0edb648024080142f00dfec80540197ac00261c01d80058080016f204be880180800b47006e58809c34f5f002a8080055d92e0c082bc4f49e802a0cd462800aa92ea3c00b8261d1400420425400008225d7000660800527004934800a676a10000806254000044763b8000c0eb620002c082b24700005880c008000490a42188030188f78004c08001cf05bd7080060800f290041dc803e08006fd0049d8806608019b5000d0481c080490c00140802d4900056c805a08831af000020804c787ab80078474eb800560331cc013287f6b8002808004550bd2b880800804dfb0016488126080cb9f00610c810c19ef9c014c67d30c00a00209ac01141c30ec01e2080082300f7d08166080206309537c800c0263040002082fd2f000518802484b4a000f405554800025618440018,
  0x8000ad042800802a08018b905c1d482345564a4021c08133f70000bc82341000047aaa73c80bac37f9001cc08570c50001c880240800dff0091508008080078b00db4080407fd340003e08033410023d4800648ae6800160803119001b0c8012080c707004308805008014bd083c48800468c1c000301372e00044807c5800c661834400520821b170009d88044080038ba70c20800408002b30935b88150080015b03bce8801e01fe24011408011a105892c817621e9a805d60815343001bc4806c08000670cd3348016083824b0001988006037a4c00245440140014030614006406914400060810a7b0001688026080023901c5bc800a08115f1003f78801808f47800081eda48001c08131b3003c308092443aec00f4123bdc00060805527000798808695d62c0036088560d000040807008004a35635e0800e090584d000044806a02e2300038100016107b2008022,
  0x805315001bbc809a314418000e08566ff0000ac8028080878f0021e4801408073610033d4801009c624016e1c9f080026090e540024080021d00bccc804e3b5e280048080092b27228881fe0804a450057ac816c08092870043d4801408140530014bc802a06ac4800ca0523d40026baab0800ca01b27c0030119d24001e12298800b60801181020f8480881b5f0400c808011a500197c80220803d3300b778804e08001750308048020600ed4002a0800107010378828006d0f8016e08630af00012c81d6446420008e0824c1700015c800802ddac005a081e589000140807608006230cf624807e6b3628003216b154003a0800fbb1497008002081ba0f000b248082ad26f80008080a6c100416880480c86d8001c08003f10208e080260800e3b05a2e480820801dc50fe1f081200800377125c708006096e95900000c802c1f862c00640200640032,
  0x663580030080060d06a1a881a208016f9008514823c0810ec10003d480b8a2e0c4005608605f3000050800a080008b08000fb1fc7dd006e415280004804a9f0006c080aa39000488800a07d154002a0809031000ab0802a298f5c001a7e4e38001602d0fc0002213628003002a0c800060800fa105fc8c807e080307100071080220992ac00600800b51001b5480500801d21004414850a080446502c8e8806c0819b8f00200080820800f0b0017f4801202e4280048066618006e080442900137c807004872c00725fec9802b41d8e4000400800e3b230340800606b3dc003048f9fc000e080051100b968802ab508a40024080360503b344801c3fa4f400660800b570261d88036127b3c003808004250bbe2c80d60800a1346e7b080a80663c000069e74bc007e080477d00157880a40805171000f7080be080032b03243c80500800257010e1c8264,
  0xa64b3b00000c804201cea800aa080048100f67c812a08000b30171908006081f97b000aa4809208001370fde8082f208016070012e480500800c910c802480120730e80012080a0bd0060f481d85f9ba4002608023f3073b688070080dda1001278803008023c90b9898815c0800493026dc0806e084be270000c48004028ddc006c4038b40162633b40002c080280d0009e880d60801fe7004dac80380810bf5000254801e080a3ff000dd0801e0196c4004209107ad00001080901320100036080abc1003e2480241d2e0400189c2554004e7ae450004e080144d01d80481ea03d74000060a5859300000c80aa0801ca30021a080a61ae014012c080035f00b7fc8002081f7690000b88048087db0f000068803608003df064234805e8bc800000c080241701cf0880740801d3f00190080d00801079145fe080720801237006bdc8320022acc004678d1d000480802ba9005e208062064f0c005a,
  0x21724800c201dd4c033c066404000408047c301ba5c801a0800265037a50803c0803455000ed88076316b0c01889ecb5400ca08000c70faff8806003f49800420800bb71a1a5c801eb93bc8001a0803023005dac80160811ccf00010880500800233090a28803c0801cb70a0310806c080013d00eb28811a174f7c0106080042d012e28801202253c001ad3394000100778e000aa0814a2b0000ac80a80a08bc01cc0814a2900018c817c08082fd000be480b405e16c011a0a2290013e0800b47008b3c800c07534c001008001a5017afc802a08026b301b1c8803003e7d80068080092f044b78801c080013308003d102d661003c08002ef04b318807a08d552d00003480580a158c006608000df080045d014b09003008299f3000648808408012b914a1508284066db80006080b1d300163c80105e9df4000e087ac0004609468b700000c802c04b76400420800b11119c6880be,
  0x8003b306954080180f105000800801fbb09b9b0803c07dcf8003a1e34d400020800185025b20806608046f900239c81140c9dc330000048018080152b10c6e4806608030df02b1908028361860006e0804bbb005c24800a0803e570039f0804a446a0400520edaf8000c0801b91001aa080b40801639000a0880c08c047802b8080370700f168812e08518c5000034806408006f111a0cc845209110000460805c0b000c0c802a08000e301266080140846bbf0001b8803a9da424001a99893000220800e59150cb48002037ca8005236dc5c0062c84ce0000a08005770100a4803e0800f95003fd080a029133000b61fd6ec002826ad5c00260fe2e8001608002cf00582c803c28881c000808078d300118c809c1127fc0036032830039408005b315a998802c0801e6d004250801008000670dee1080180800fef0c5ca08030083f40004a0a778c0022,
  0x800b2d0888e880300811a950046288030080016708002e700b48900c029afb8000408035e700e37080f608005a702e89c801e0803653008688800e08978bb00001c80ba0800a31016648801e08020e310c3f4804e08004fd01af6085e8080136902e1308036187de4043611d2880020274738001e0bda7c000a08004b1008e68801412998000060805c87000ba480280801867010c5c802608255730004b8802208017d5002b148006080121f078738801802af18000c34fec000320fd954002e080004f136c80802a09c06c0020025c84001c080085f0fed9c8170092c8410000148048c2b9ac004202a2c00048080009d12b2908208080020b00bd6081f208006412fed94801808008510327fc802a7f8978007e08006071723d480a4080025901d15c809a0cf84000ce0800eb90191e4801e0800a57001b38800a44f22c004a048d40000c256318015c08184f30004d080ba2b2524005e,
  0x94af6700000c800e08053fb001958801002a0d8001408006836e7c20802a58343c001e08038e300181080700e25300002084ab070000348024080e83100080c80180815d31000b24802e93c7680032080395b00a58c800a08031db033ae08018082429b00081080420800bc303eb5c80500823f8d0001cc8036080006d02b5e08030735340003008031c7027920805a0e40d400dc0800c83007134804404b1c4009a092a62b000018819808000e3021d6880360802b4f02931c80561a1670008e865584070806ef34002602ab48001863f09800240806341002f8080400800ae7002100801a100010169f9c480040800b3f00983480080833463000524801c4503e40012be1da80014080ad0001602f09400025090000006081665500181c805a0a414000520802eb10005dc8026cc9650003608400cd00028c8010c8ec5c002c0807de900a9dc8012081183d0006b88048,
  0x8007570ae0608078080160703a1108284442e2800782b0cd80064301b90001a22d06c00d208001a55d414880480a1e92f00000880e8080062f007608802c030ee0008408010af0c5828803408003c7b594d0801208014bd01827c800c0804d8d03198c80480803f6700161480300801ee301367480062e0278006008005dba67ad8802c0800a490036a081360c830400d80e75ac009e080374900042886cc3ecd50003008061b501e050803008020c5007870800451f468000608001cd08ea64805408089d100069c8008080586f00222480223a0fe00060080017b02742080148b1848003401eab001042c811800280804dd7000fd880069eca8400241f538400141c5a64004e041420000a02a4ec00304945bc004e080055d0911d08006080460104737c8032081c60f0006208178165f30049e40cf4401ec0dfcec018ec69a40011e,
  0x83a68b0001bc8008080060d1c055c803a08002dd008a60809c081ef130003788044030e600034033828038c0d3c60007004b840004e0807d8f006774832c081012d00124c80280a3efc016e0907e00030080040005408701c9000138800204394c006010c0340022080022d079e9081bc07ed98000e2791e4001e748f40002a080a30100158c8004095932b00000c8014080028704a87c802e08028bd0017a0801a08035d5000424803a0801c1905c53880ec4f2b6000ae08f0bc01ba0c2f1002d225b4f400460801ad70ad9a08020080015d041a2080420197bc00220805e0d023298800e09ddfc001ecdf40001ec185218001c08015250019b0807427c898000608005d1006af48076149df0003e08001c100afb4801e080d2650016a8801608000493237fc804e01aa90010e08003fb061cec80486708b4002a0800f4f127a1080d8,
  0x2e4088003208004cf0d5f8c802a08000b5148a50800a08017e101eabc800e080152b044c80804015c600006c168528000202afec01a20801de101ffe080540803c01018a6881500801ac90137b880626f7144001806058c001c080d16b00012c802064187c004613c26000421fcb84002a080022d008c28804a35c3a4006c04074402a409729c001ec1b4f8000e85f33c006001badc000c080a3870005b4805208016f7001d408038080033b0800407005a11002a082856d0001f48072080020b080035b01778900280b7ac80072080a469000714803217f8000052080b6b100684c802608c1ad10000708240654650028e0804a41007174813c0c900c0050100001d5ea65c802eae4200000c7add380050080026b21bc08800a0800b11001b9c804e08012d1015978801433e690000a080013708001850182f5003e0809da50012e0801c07aaa800081ace78009a,
  0x3e00bc001c43c9a400600800bcb00405c801436ca3c00a608000a3080096b017611000e20b684003a14bce000b6080287502db74809c0800b1125b99480fa96c91800f82c942800de08014a102d3d4801c02280c003e085f4df000028805e08004c701dc4c80303243840050026a14004c080188500113480362f4bb8013e5d3054017a0800a93002d4881946528d00012080052906591480c6080061f972320800a0f3b1c000e08000e5b3e8108088038ca0014408002dd02df48801a08020fb000af4801808171410000f48034080e71f000c3c822e0a5210018e080068529a874804e080cee3002e288034080072700c3f0801208959e9000054801a1b4d7800a802e4f8001c080326f029130804a16954c00900820741000aac800a08004d50800617003199007e05f5bc006209b3d800340aa580057808008cb80d4d080060a69dc0046080003b080026b1141f90048,
  0x71e0500032b03f5c00220800a3902e368807408000590800071092e4101fc2a4ff8004e086f6290000b480c608112690007e0801e1b49bc0060a1eefc004aaacdb00034039378008c21b15000c6420fec007e0a5717f000008808208009f70509ac80da0800a6302bff08012080221b0929b4804e3783b0001e89e4e4006628a4380046087187500003c80ae08010210827a08050100001fca268083640800557016578810a08076df0002a480dc0fe034005c080032900995c8004080032b02316c80140c1d9c003c08090fd0007f480ae0e383000b801ca400024080018d03df388092080338300e9cc8040d63074000e2659d800060809e330008ec81180ac2fc009c162774008c080d9ff000c4c803008001cd007b64802e080159b001fb0800c08ef0801161acccc004636342000140802cff001028805e080013d13566c83ae0845a00182,
  0x2ec54001c0209f400023ae608004c168ea00038607c700006081a35d000e24809463ffe40020080010f0bd754800a080260503c8e8801408000a729f2c0801208080f5003e1481720386b8028408059f30128b08058138a80004a0802a83000e5c802454bf14000a02bc500048080006d08001610e7c01001208011f500c6fc80801c6cdc002403b1a400100800b03bfc7b481d0080587b0008e4800a08006ad08006bb00324100561ce6ac003406d7c4008c08830990000f482ce08004250a23788066098dcc001ed84ad000320c085400c4b5b5f40050d919a4006664b06800360800f3131a00c80e4578a04003c6b7a54022601c9200032080050b06eb24804e080477d010360801e08a2c3b00008c801e0814ea30001b8802a55ab9400700800649304e3c80540804d4100e51480ba08462a10001c880180800cf13ebff883541000007080002f4ec0010018,
  0x8016130dbad480420800107080011903b7c100c2080019904918c801e08000531918008018097f70007608013af0017ac80480801271000edc80261ce418000c08007bb6380908060956510009a0801d7b023b5c80a808018a7004ac48002509b5800760806871000a8c8012371d78045c0800685002520835c90aaf800462b55f4001a080026b1c6768800417b26000c6025374001a683ea0005a578f2400340800d2b009aec802c215a7c0072080214900b3f8802a8b0e340036282458003a08060d9014784806233a27000120809b450001b4803c980464001027173400240801025040ac480480815fa700027c801a09cb6610000088112082a31d00009c81e80355fc01e4080883700ce348014080594b0004cc802808053fb00a1c4800e89412800b8158e08001e34e8f405be08007550041d080020800b1b00c22c803c08109c900011c802e08003cb19b9788002,
  0x1bcc800ee526164029608e2a000a6080033702f10c80185e17b4000e0801079000e6880220800a9f007d94813e0800e870013388012391914007a0806929001bd0801e082df8300008c801c089da5f000054803e3cd4800036061bec00b208094e100a170821e03db2c011401f75c0046d3734000362484b4001408bb7c0030161f14002e0800277080028d043231013a9a170400767343d00468080033b019a4080480802669022dd0803008009d901131080e608017c9000a1c801e036f98000408086ef0036c080380807af500565080100800949041bb08026082d5db00074c80b4081cbdf000d3c8084080657d00dd8c80f602ca3800042cf70000420800b6f021534811c08004d5885f1c8256080259300280880140860bb9000250800671639c00720800e6b1947808028080008902e8f080086983e0001c089c2d1000018805c080035b07f490800408002cf00cd988072,
  0x8007c9013ac08052080970f0002948014d05b9c0054080175d00d4fc807202c2d8008403c8200034084b56b000048802a0da6040150242304019208017a5024d208038641750000a080235901ba8c800e080060702794080100801777001260801a1b7d2c016c049b84004808005cf3cb8ec80260800bdd00653880ae0bce635000004801e22ece0001603363c00440801e4f0047bc80882ebc54014c081007900332c81420800e8f0015c0800c0813fb700280882d82bb1580058081135900025882000802d1d05c888801e080b2a9003d248064080665b00035480f8098d6c9000014803c080281f028fdc80120809fa3003178800a1ae40400208bc16c00ca13dd9000660ecab40026733eb8006a08449dd000084805c08000df1a543c800405f8740006082ce49000078806212fc5c00b824f834019a072d70013c8a4c68011c1ab700000c,
  0x804a0f00030c8030085e021000204811a02857800fc080704f019c50801408005510048c880c60800cf7018a4c800c064144001e3ca0180006b8a74c0016080016f0cb070802c103148009619a084009a08048130150d8809008004eb00505884e206772400281133f40024197e8c000208135e5000118807c08032590006c08044080025f027ce8804ec4942400761ded7000963d413c00060805d19001a58806e390f04006c08796ed00018480420800083026440800ca0dcc8005a0800cfb01061c806c08098b100e65480282725ec00180801e17006f6c80020800a630023f8802e0800061080043f04cdc50008086c605000034803c092de9500001c802a0800059080026903926100b20801807011fdc80b6080729500127080a0080022307f71080fc0801e2500be68801245117c05e46819f4002a0807a9f009358800a01ef3c003048483c000e0800493605948800c19ff900018,
  0x801e4f001218802c463a50004201cbf400c40814fab000a1480666e1768030e43675c017209908970000188006080bfa100029480260810ccd001ca08036ad74b400ac1a612400e02002b4012408174550000b480320c481001d808000d301df4080a85d9f300062080048100d144801e044f300034080004f1a5d88803e08007eb0204448046080164500210080140a1ac9d000008803c0802b3d0671e0801c56f478002a082dabd0005c4805c08000fb08004a901271d0004080e84b00318c803e08518750001b8808408005d1495850819002e7d0002a08016930010448008080085d0f8e0480848a656c00a855e7dc00820fafb0000808044a500406080a21ebbcc001608034d3021f90803c92ad6800ce06019402c40800329027a0c823a2abaa00064080035f004ba8801e080005308004e103bf1d00180803607000f5480aa0a3b817000008804e07702400160800151045270808a,
  0xd1457000860802eb7000994804608ca26700004880420800d0101683c8008081558300091480700800119080022305e075002c0b81e400100805527001af480aa0927a17000028837e62c59c020408002f90463ac801608016c309d488803c080006d0233108048080010d0800239061e0100425a93e4000e0805f33010d20820408fc4a5000028803a54fbc4003e0801b23037208804608005270239c4818e080661d000a40809008008f52bf720800608007733eb05480160e36e8004803e2f8000c080078b09e7c0800601d2a4001826e86c00120a6aa00078019830003e05e5040004080644f019c2c800608015c5001020804e080aec5005a5480060802d65001b48809652860c00d20800b65001c68803e080102b2ea39c805e081215d000150806008119530019508054035bf800240800955013380803c1046b8002008005b300f9288058080028d00cdc8812026fd7800740800a97002ab0800401bac80060,
  0x80035b271f988030382fc800387b4e8800180a7e8800600800455075d18802210a2ec00060855cf700019880480d9788006c0abf00019aa68064013208001a308e4988210080051b188c488240086ef090000388048a67a98001c080002909c000801808009f508d6908006080b48b005904802a0800377006630800c08001c92379488020032218005e9bbf4400ea0869cb9000048803c08000ef0245d080a20800cb91d36c4805608041f300cee0802208000f10f156c813e0801511006120802a080006b080048b0382bd0050080b1b9000af4800608001a508006cd00c9e1000a12ca8c002c0903f6d00001c80128ed9300094080033d0055c8802a17be6c002a0800f0700e400816463c0b80094084ab00308774e000022577224003801aee4003a081c39d0003a88012081debd0015cc80084aa9740064080019908002d701e86500240489b400060803d7b0008e8800e08dc3fd000034802e,
  0x39aa000180800f290459b0801663480c001e42490800246e8d40000e034a3c01d2097e0003360827b030001ec80d80802c09003b1c80f208001390800295039801005e0803dab001d04800e0801597001028800476f0e0026408000c708000f102d4f90062b5a4c4003a080071fa2e220800e1038dc00360800d031027188006080061f00a24c800a09aff800f805277800120800683062e1c8058080018d036e1c806808001df0988f4803a7415d0000c0853d5f00004880960d4a0c01166db500006c0802717002f78833018ac7801020800a750017ec81ce083371f00044880100800e1d115a58802a0804b250011c4802008036bb000dc4803a08a900002408018e50019f8801e02c3c40036080006106bf70812c4d7be800800800af300183881240804bb500a710803008000bf0199b08012084ced900039c801e0940c47000030800e080946d009cec80240813d51000bfc804c194dfc001e,
  0x3b4a8003e08004496e8a54804008009f500219c803e083f3a70001908048080048b0fd6c0807670c16400c808030ef007d14810e0200f800045893e0005408002f507ff3880788c24e8003c080015b03f99080543f6888000c0830527000150805a081d4050010d480c808018fd001bdc8090cf4534029808011e713ec8480120248880032081069300017c8048080235900c91480160800083080015110a7a90014035f50004210a734000a080022301141880c6080f66700453c8036081ba510000c0811a08006850062c4818c1ca30400263f4da8000412a4a0001a0800bc3005da4802a08c3d6f000028802a08020e300296c83b2c6a920001e08004cd0491048020081514f00134c80180801d69000e5c804eccc2a8022e0801efd005cbc80fa08045af00061880da08021a1029d2c80ca08001e702c88080c801ba30000c11b5c8001002d88800183f7a88004208072d9003c848032,
  0xf762c005a0800a812903a0803c69a518001e08004930dc554806008380ed000474802647fba0007008082090003c080842e351800060800a93002b44800c080aa3b00459c802c0ed11c0018ade2dc007c0224c401f208006d907c290865408031a906bf58805c08079cf0105d0802408005d547fd98800c01c610001e02ce34007c081714f000c54800e09fee000100795000024080146b003318803c0822a870003c0814a08001df08001f70b8ca500bc08006850070048042080006712da508022081b9790008048002080ae05000488806612515c0088b96b2c006e080f44b0001d080062248c40040083788f0001ec801a082d533000710810e05191c0042062a7000180803a7902d860801c080500302fc58804e0390e401e8d48b6402b643881000020801e010223dc801e08732610000d0800a08406a3000174803c0325ec041010609c00e4080010719bd64800a,
  0x1035bc001e08000a308001c1061ee901841f3b60021e7cda7c0094080003d08000bf08850d01680803173012f6c80140bd8ec00a607a83800180814c9b000318803e080044f00a98480040800095038d0c804a08003050b7770806c0801acf003908805a0800c770553848372488c0000ca0802ba501e624800ed09a50008e080106901acac80365dff180036080258d00243c80200804e190007e480160800727303d5084c20eb1f400981622fc000636ad90001838a100008808001fd01da3080180800151091ec080740804ffd03c8a8802a024eb4005808022630af86c800e0808d290008188034281af00024124878001eb5359c00306520a4005608008e11d3cc080e4081a0fb0002c880f6080044310073c839c08054710164bc80160800061436698800e1ae504007c17eeb40030aaaa140020080227f05d38c802a618d6000061b9d2400340fdf44000c,
  0x8884210000248006080051500bec88068080187d00d808801808b15c5000068806a080003d04569c806e01e8c8005a0ede0c013e08000d3080014b0b2859007822f70800a004ced8000608005d50097bc80020baf68001e77c9b400d0043344008423ea4c0012080013d00e5208110031600007c0820a95000b28801e419154008017b504002a08058970003c8804c0c5ee0006608016d32e1124815c088e9f70000b480020800089080009d0ae4d9002e1534ec018208005cf1c592883ac08001190310e0801e0728c4007e080245f0036d880b608037d50185cc810c18a7f400020803e57032f60800a277cbc0008080450500107c803008020b100367c80180800fd100232c80520802359012348801e9af73400129bbf38003c0bf1f0001a0805e2100d774809601a710004608055fd001fd4811a86169000de0823f5d00044480120803d21001590806e08008f9027f748018,
  0x800329031e00802085b740005e0802dc70097ec80420803127054d80800202b9ac007008002ef03b58c80144d17ac0018419e94000a08230bf000330805c40aa88003a0801bd10017c4801802121c006208189ef001a90801c0807a93002538803c09b3a0003822fc70002e14a03c00080493b4000c080622702330c80180c623fb00000480041ac5ec00b40800a3d002a54801808012412658b4829a1b6dc8034a080e61100571c8106080038b02647881be08000890d5d94808809f3240092080042500c6e8807008000fb0800209034ab9008a0800cb90c4914803608069e300100880060802eeb02ce5c80262e7ea00018bdb65000161f59e400420801c2d116e80806e08004c1019244800c0318c40006080002f08000ad056f810060080036d06e240807c94d9b80006080412100066c80bc0800175069f2c85522b856000d60800755045e7c8072089f043000030809608019fd0cd95c8048,
  0x8e5711000060814401e2b8001ed02cb40038087e74f00002c800612b6e0009408000672b2198803e08057d30003ec802808006b94059e4800608002f9132360800217224c008809066e70000548050b89b34018012a3ac001e6160f0006008003fd2ee31080880800bf500132080b4080006b11f748801e131b44015e2dbec000f610e154035e08001eb331f98803e0804177000644802408141c50003d480220800a7b9bf7f08042080002f08000716af6450002b092d80028a57f38006068a61800020801f9d0573dc80c601ef380022d4b64400120800097255300801468ce7800d6081d09300009c80180802a5505d21c80322e69d8009c080013d080075700ce21044208d0fb50000548440100ae400120806817008f48800c0800a990039a08010,
]

theorem S0 : RSFrame.seg 52065268000000 52065268997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510010510504114514114504004555555555554545555504105154115554555145550514155515154555555555555555554555545555555515555555515555555555514555555555555555555555555555554115555554555555455555515555555515514555555555555155554515555555555555555555555545555555555555555515545554555555555555155555155555555155555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065267991808 0x0 D0 7539 = true := by decide +kernel

theorem F : RSFrame.finOK 52065268000000 52065269000000 52065268997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510010510504114514114504004555555555554545555504105154115554555145550514155515154555555555555555554555545555555515555555515555555555514555555555555555555555555555554115555554555555455555515555555515514555555555555155554515555555555555555555555545555555555555555515545554555555555555155555155555555155555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065268 * 1000000 ≤ n → n < 52065269 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065268000000 52065267991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065268 <= b) (hhi : b < 52065269) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065268 52065269 RSData.cov b hb hlo hhi
