-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999833
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:13.112483+00:00
-- url     : https://prove2.me/submissions/35c413c5-77d7-4b20-9b3f-d26a0dc78de8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999833. Every even n in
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
  0x80526102053080a208016d901d24c828808095f90001cc80cc350a64007238fd400010080621d003720806013416000800800af303bc60805a0c5f455000004800c075d3c00220806e8900cc30801e080247f11f9948006049ea80030080090512a578800e081e0c50004cc80e8085b97b00008481bc080d3930088d480020391c0000a0873ebb00003c807209f978008a0802bcd017fdc80b408a132f0000cc820608000c5080024b0d8a41035e09a2fb500000c809208001a32738e0811405f978000a10c1640024080015d080017f0d06750018080025100ea3c8008075df400062335f000a00800f0700c090802c4ea208005808085ff000bb8800230ec3c00420801a3f059a40804808054a9010db080460800b2d00f92480b6059f68001c0800ef9055c8080bc08b75050000588070080102b3b09e880260800a1f21dda4802e2eb18000960806cf5003c6c8018080295d01ab5c800c080078b002f9480200d0f94162a,
  0x55427400b40817dfd0001ec8212080f0a9000b78808a080a06100060483ae032818004c82f6b0000e080127909557c80120800427023690803c053908000a0802afb006aa4801402eb1c001c080195b02d51c800658fe4800e45adcb00024082d65b000198803202659c004c08057a1000abc802408022b700623480cc04848c00740889ddf00006482260801f75071868805a080403f0003fc80020802a9d00a720803483eab8005a0801619000c9c806e082ddd500018881a2080092fc6aa048014085ab4004808010910026ec813008db05f000024829401ef5400d85ee474001408045110025c4803609a46000b4082cea50000b8800c08000e50ebbe0802202138402b808003a900e04c802a47b2780002080d4b10079848018080cc1d000a0c805e080201b05fad8800655f89c000c18252c00126c9ea000a408013af0021c882380800355007b48803e07c61c004e,
  0x800853027914800a080143300261080060802d9d00b9dc80300ca19400b60800f531098e88508a3375802cc080006708002830306d100720536fc0046080001708001f7149fa1000c029a180014080220904916080ac080588d0100088020080366b010e988006081a8850014b48034b28ef4002a08010af0861c08024089148002c864c20001006c4800030080406d01dca0803e029a0400a00408e400140806e7b001c3480a02a4b6c000e30a9a000040d89d8004a082f563000394802e08005810098e880725127cc02240b737c06180800b5d63d6fc808208443b7000348806e08008e1001cac807208000fb021128801208000b38ef9b4801e218a8800160550bc0056080926b00587080341b18d800120803ed70445d48098080b82b000d3c802e429f180054551fd00048080abf10006c0810e080137b3964a480620afae000ba0805d1300c3ac80de0268900016,
  0x3f7fd80078086e1eb000128802438c32000540800773127148802204cefc00420800fa7041d90801a080050900537480040879d210000cc80140e5c94009c08042c504042480100e0a9c00800805d4700c12480e204d73001a00800edb01cd90801c3b5638002cdaf8a0006c02f9680136080003d080007106e0650096080044f00e790802008025cd006430801e0e2b04003c082b06d00061480d83f10fc02b60801eef0800a080f826a7f0001c1f6638004a02bd8c00460803fe900454880300800a630052f88054091881d0000308072a80834003e0814e430014f0805e080033b07454481e801a614011a062210000a0479f4001208224b9000af8806eb7399400305722f4007c2386440030081fa3500015c810413f48c004208000c708000ef016769000c08004c1064640801c2c7348000204b4c4003a0227d0005409729b10000188002,
  0x802291005f848006080004f080007123def10004083131b0001f8802010d2a80022858cb400966a6ea8027230cd7c008a0804c5703bf00800c874bf8006408002e31c69e0806c12da5800063f5e1400501c899401240802e3f00846c8012081a3090001508066080127d357ce48048080016f0289148042080392303f51080aa030f64037c080008903dd4c808c46373c00ea08087dd0089188010b119f800c603fa2c000222c5b8008e21150c00300849fcd00012c80481629e400081a163400120802b4b000bc8804808abb4d000028801c0236a0002060c1600058ddc01000184c014002d60800d1f002ba4801e080011508004d500de19002ad00aac00620c32c0005411b468000a8f1cfc008008000ad5e4ffc81a2073a40032408000a71ea9c88050c97bb8000c0671c00022080043f080044900816d002c0802479004d2c8006,
  0x841a7f000448802808076f10016c8800602255400540800e59001d6480980800f6b11f6e480dc24e0340012080018d080045501cff9007a080153d18080c8072b18770014a0a19ec013c3cbb8c02420ba14002ee2c7cdc004c082354500051c8036080480103186080740805123006058800a10779c002a08002a5109f50801e09c05400262c8d68004808009ef00584880a208052c900241480309abd0c00780d116400340329940024089a8a90000fc8090080770300701480800808ac10044d4803c8b784c00540801bbf00325c819608049e700160880c6080061f0d3d04801a081538b000ad8813008020e7000b88811403cd8000ba080066500263480da3b9df8027a083629900006c8278207bbc0004ad114400140803517005fbc8024a1371c001208095b90002d880340680d00038080010d080025f080201001e08043f900823c804007a61c000837f0cc003c,
  0x6daf40066029a00009209f33f900001481ce08057770005c082be08068ed0002d48010080866300acbc8036081e1210003d880423da52c00360808ad10050e8807e21d20c01d608008510195a0800a083235d0000b48012570a98001806c1c8002008001c13a6e2880307de65800deac6a74003a08004eb0d3e4880740800a57009f80803608014d500d0cc803a080003d08002c5072421006c0800665b38bd8807808069b30013c8802a0800a7f0134ac80cc083108b000054811408002cf432d4480500800d854fbc4480fc080020900c04c8088022f5c001a0801e6d0b5af88058708d380026086a99300008c800a08b5e29000078804a08000a30b238480dc6a93a404e808076b500067c804ed31020002e08093ef00108c80420800151115440800c0800b8d0143b880bc4885f000360810b610017548144a0f57400dcad63c401e008150790008c4802a6b02b000260da9ec001886f324001e,
  0x800dc900718880062755a40032ba59a8041e089044b0000248114080008901e204804a0782c0001e08033eb0047b4800c061454007005a84c001a01d818034c0816a1b002c408188080080f00c05080a61117140014055a3c00580d41cc002a08008c300c198808a08029c303eb8c803e08055790027388040080063d0582a880120269ac000c2041ec001a080a39f00a118801ead2fb4003608160f10000d080240800043080048108bfd900a207f04c011e167508018c080005902e17081461664e400120443000016080094d01d484801408004630107fc8018080668b004d548054082a94d000214804808051a70003ac803471199c001a0819edf000c3880be046aac007a13760800460800e5d1fc7dc808a08bb1a1000018807e26a39c00c208001258e97f8807e2be494002208004090049c881a62018a400c60800a39617000802208121db0001bc8078,
  0x4806c003e08068c501f17881e00254f803540207d000e408028750009c88070034a28006e16bf04006008009d90ad584802208031db0320e880360f2c1c002455550400320816e830002b080221b0234000208002231808a8807809e7c800521656b40030022fec002a07fe0000ba0800551005b8c8074603c8c001c0800e57012774800601c260002a0800e8f00b004805a102b88001e0803e7700191480800811ae5000a8483ea0805b19000c08810206248c0022b90d000066080025f27e96480360801517342a08812cbfff700236082bb2b00005c80100c3f3c002abf57d000060807a9f00a4948020121de4003408055a9001aac803008000efdbfccc809e75b2c0000c081997b00011880640800b1b014be080020399c4004608001f711439080380801ad70268a08046d7e4dc0068080096b021d348024080f8d7003be4800a,
  0x80138707c0ec80140800161080028703f8cd001e0802ff5001bd0800c02fdb8008e4482cc00869626b0007c08007db0467e8807808000a308000ef0dc099000c646650002c045988001005d3a8004408030fb001eb0802a0a949c001e0802ea300fa408036080115f000e0c802401f814004e047b9000340870f8d00010880140800d851173e0801836bd5000520801d7b0008ac80e40c2d84024e5c7cf800de080052912c67c805203f918003223b3cc004c080061702e74c801a0801cb50147288018059848002e228e4c00300800af100249c83020804c67006358804806ff9802c2080370304dc4c802008017a500262c802808274f90000cc800208003a99514008064945648004208001a303d4dc8008080d28b0031648042c14b60007c8068380036a4ec44001a4240b800223bb0ec002402694c0018b90784011608029ed0649608046,
  0xd9cc800740808c270008c0800a127e9c0080020a0400220801f9704114880b0080398b014908802408024df001840806008000e92ba480800a080055d03af5c80c0080120d0064d481d6083acf3000040817408005290108b881ea0800fad0158f4805608003df303fb880700800281aaf748804808000e3ad0388801a05eb640028b05e3c0044080275f08caec81c80801349056174805e029970004808072c700708080440800d8d005d68802e037b3c004e06840001520800a7b393e9c8090b3cb04000a08011450db64880060800a9365ce4480840f0f54007483fc9c000c5b9744009008033d3000b14803a157680001208173d50000b48020043a0c004c080775900096c81585193bc00c402b40402d0080260501a334800608da867000060800e151ce4004c050f34008c3efa4c015a08001f70268e08300a04ee0006008005c904b42080e00815e00016,
  0x8007eb003b20804864eef0004e0800a9304d44482ce08007270070f880fe022f1c001c0806e810004bc8008080041b0148ac801eabf9c8001c57fde0000c08000b3080fe8802a9e3a0c004215bc7001380800b29013b0083324056c4002208009ef5ae688806008012312c6568802012c2a8002a4fc69c00660acb68015a0e14740014080049d00aab4800402a09c006207f39000ba080279d0005cc80b8081bc77000b64801a084d0810000388172080b71d003b3480b612db5800b2080097100e0dc800c08000b5d2b61c8018206cf4000832d62c007619938000020800d130494fc80a6080010f10cbf0803e0800bcf03706482be040d9802e098c1180072080610f019a7c801e08010795277488038045188002e080357d00a6448030080455304173c800823f294003c0800527818774816c080013302a8c480800801c4b01217c801208f60430000288040,
  0x854685000038812c063820029a080010708001c102bd6d004c08034a501c23c800c080848b005b44801e01e24000600800e275f2b00800208151e50001f48004084760f000084801e08038570095e880360800e87001adc801498526402da080e59300039081642e9e28003008044d700077880d00c5e6800260b5d84000a08f72d700001880380dcc880012080b70d0009ac8232096612100003081bea4f90c00940801fff009b04802c08615a700007c8034583fd4001293d5d80014082660006408019b500478880120805d670067d4801808017e90012b4801294716000621608dc000a0802a010009d88014080006b08001a30581610052080008b080076d01dab500260806db70122f0804608005cf79e65480300c3ccc048e08013eb029828804c1149f000200801597000a9080160804bf1004f14806c0802b990098f480260314c0004008083b9000fc08056080be8d00017c800c0bf2e40010083724300036c80fe,
  0x48462c000e0802e070133b8802807138800061fb41401a008059b100952c81d408047bf00c91c80c00800b8901405c83d85966ec000a77bc2000b4080186706a4888032c5b6640004080bf7b00017480300800ffd1704e4800e0834ee30001f0800a080055101220480780207e4000e0f1fd000182bc180001008234d10001208024080526101f45880541d7750000c08067cd00a57881c2080052957768c80026915700006380df400d608fbf8005a08018df043a0480120804c610003c0806c0800059599a18810e08044ab00036c8098080030108003c700be3d005e3260a0003c0800b1b002868803843e7e800180802bbd06035880040800c6d953dc0801a024df4007c58242c03ae080c8030099488140044818000a1034ac005c08063ef00077c80060800d2100e3e0802a423fc4002a0801cb7005248802a0440ec004e080073701f498805a0802dc7000e84816e,
  0x80048b00524c800cd856240022080116f003e88800c373020002c081e67f001448812c9a6070002267e2ac00c0081608700227483140802333105b9c81740800a7f09950c82ca0d0d08007c20e4100048558fc0002a08000b3080016f165265002008012bf000e0c800ace734800620200fc0024080074f04c2948112082595b0000a8802a080bfd5000444801e08299950001c880380816f6f0002a8800c038cb0000c84d74800784d5cb8002e19bfcc0050084b1430001cc8126042a00023809a77000060aba5c004240350000420800133033cfc805c0800bcb064954829208001cf0b8560818e0ae2ec006402e29c003608017e10050d0804808000b307bb40804a0811f87001a6c800a332628000c08003ad091500800c03bd48001e0802e33013cd480440801b83002c7481ae6c41e800260804a8f01169c8046080217300cc90800e0912740088,
  0x9991400900801025001fe480700800599012fb480a404d6ec007caf55340012059c4000180521d00080083124100017080340800e75091c988036a5fffc005a094a28032c0806b0f00055085e633749400120800293007a40800c0800223009df880c0080668b000a68802408005810765608020080017508002a105e7e10054080dcdf006de880120817c1500055c803c01f2c4002aac8968004008001e764bb28800e5ac98c000c0bfa99700000480120803b2300d190800a9fba6c0002042e08000608069b5000c1c802a09a288001c08005e7d15b008008235f10007008005c9139a70800229d14c002e08b9b93000030800c40e6d8000250a10c0064088196d0000cc81f2080003b080006da1f299005009f8a80022080006105438480a828077c005608112b100450880700880b45000168806c14c790000e0c995c000a080091d01c92080d808023a707b510800e,
  0x9500801500800bfb0020a88094081a3cb001fb0802a075bac0020130f0c00c63296f00040115890003634503c00240a0fec0060081bc71001dc4801e08320e90001e0805a01e83400780801565001cd4800c094272f00000c802a5366d000600801ad7002df0807a08021a104401481960803b110009f0817c0805bc9015cf88016560f0400361d86e000142f29280018740728002806214800783b0bf80006081a96b00009c802408003c724f4148014080164f000e9c80f008035ef038a7c82ca08001df0090588006080028301a2ac80520808143003618802a08000e503c954803c08061c9005304807e08011c503552081ee0801609002d4c820834d7840044022d5400060800f5b097160802a0a607c001246aa680034080012501fa40801808fec2100003080185030a00066737d3c005008015110e7a04801c363924005c0b827c0030,
  0x45f2400aaa18ad800480839113000508802e078024009608148d300015080380806aa3003e20803a080475d00cc54832a08004933080e880f8089918013e084de9900010c80f41b705c003cd201740060080064700564c803c01fb3c008c080113900ea5c801008167b300087c8008080017f0a12f480520800e9b04e91880120800b9b001ac480320805197000b20802e0c60b400720aa520004e20c40c0002080095f3fda0080480801b4706311080540861f1b00003880660800bf50c1ebc80220c97f800560231f4002a123d1801f008004c100a30880a413ff3001320800aed023d8c81fe08000b31d183083a2080a5df000224800608045610223a080600d84a000040800593080064d00505900181f2378000203677c0034080052f80bf8c80060801807014a90800208013eb22a024800421bbd400120800fa300444080260800419d8483480700385d400ba0278a00074,
  0x111a2c00300804a0f00297c806201ccd8004c0803d0302c0708162265ddc0128c0ccbc000a14f238000604356c005a080008306001881d6038eb4000c080534b0017b4808a080bd9b0091f0800c7e18b8000608000c5014b3c8036084af41000200800a08a6985000054805608058b50029c0800c08057050014c880e40e5ee00028080009708000a3371551001a44f7a4012a080457d017f58808c080030100f2f0823a08008ef07285c81fc080003b08002831aa1450054034dac001881d6bc0042072048002c21d73000b808004cf0e0ee08006080be5d003a2c801a0802a97008fe080280801ecb0755108012086e6e900006c803e08044290203908148c5d360030225df5c01325def38002801f8a800140841400018138f70001e08778430000bc800c080115f0030448088080063d015c0c80a20800119080034701375900127c7ff40012080001708001391a0e21001a082f9cf00031c8178,
  0x63a938000c08016390893a0802a1fb0b400a8080029315d7f4801808002ef05892c803c080218500519c800844ab44002a2653700010122cd000e415af0800241743c000301a68e00050082cc8d0001c0801c0834c5d000348800208169990012bc8048087b140040068694001408012cd078f4c80ae0800527024230808808047bf0008a081380808231004bf080f824ee0001b00800b1161472082c4255ed800ba080667300130c8262aae0200030080e0e3000480800c3044880018082e6ff0002888006080392902040c807808010a3133a4c800e0feaa0001e10db84005a0800277080055100c371004c080106903232880147f8f100028161e20003008479e70000c0803284b7ec00468a0db0002608173ff000154800a1bbd9000a292ebfc000c0805b4b00213c801a08000b31e6220812a0801d71001014851808016eb000bbc800c05a91c001c,
  0x372e4013e086ac190000a881ec0eb7d000800803ee10021508036080103f0135f4802e08030670732d880323aed54000c2c662c00360ad720001e08020ff02078c8024080501b0005b48022029e980014080285b000a70803a11f66400620819eeb000668805859542801d645826c01800800409012b4481920800bf50afdd8801c080c2cf001740800c0800577080062f003be900080800dcd047368801008007e10392288006080e8e500129c804e7586700012080016f19e2f480a40801a2100acb480183054c401ce08005e7006fb88294080017b080026900b63100164c55ac005008021d7006df4800c0801655002204802808009a300b91c800e929c20002e5ceb0c001e0c3d380050025798004c0800083036510806c261078000c0801cf9148f20806604efb40014094f24001037c68c002a0803bb90008e880120805cc9025704800c0800cc70025bc800c08028df018b0480f6,
  0x28048005a08b58c008a162a30001c0492780014080824f0005f0802a0911bb30000448076539fd0004408006171debf88084218540006608007eb9fcfdc80dc0803c0d00a23c80120801085084be880087c575800f411b620003e048b1400d00a469400120802e0702d96080fc0250c802c40212a000d2081571900012c802c08027ef0006ac803c0802e9d008fa480c40b627400bc080387d07244c81ea0800611002ce880aa085925b00007480d2038660003c08169cf00302880040802db3036d20802608f585d000014801e0948ae1000028808e027c0c000c11b89c004e08000c705e728807408046a904aae0802a0b6bac00280805c0f003ffc802005368c007e0801541015580802a118d0c0046080031d53dea0803008042230291c080140ad6480048080356501e2a880360801e010680fc81ae08007131bdbc080e4080609d008ec880080680d80262,
  0x80013d017f0882ac080eb3f00016080f008008519eb40080f4d006c8002a08000bfa08b34803c1e0ad4008c836dbc001c02d20400960801f9d001a7080da10001af014adc81f608006fd0277b0800236814c005a5033d800280801cb70020b88030080191b00094880240800089517080803e08017630012ac814414b19c0022099802900001880600819d170017888008080ce930006f8803a080111500477c8066ce1fd8004202571c00ae080067f058218803e08058f9000f7480400803d7300836480020805ea50002f880520802d43006b04809c6bb914004a36a208015408000b508002e702775100c60846e0d00003c84b80373f40052653f100018080103f004c208042080019100b0f4805a08d54a9000078808a0800f29003c0c800c02bb2400360800f7f0072908014181eb80004083013f000120803e45804400400800c9103734480cc03369c005620d9e00058080a7b900c450805c,
  0x2eb70004008032630919508006276a5c003c0320ac005008109030009048024080016100efb481e0080adf500108481b4080064700459c8050135ac4001c082c05700080480360322680092025e34002e0802a250088088012080052943ccbc8006080134500229880a4080dd57005720801c21bad8003608000f182598480142b378c002808700e50000fc80bc1a1934001608008ef033060806802f77000be0801e6d02283c81b24c691001c01288b003980802ec102134082029fcb3400c211ad1800340296d0000c021738003c08000df080019102c341000803467000340b98c8000c04b27000308f19f0003808000f1035ea08090080a67300c5c0800c0806d3100f958809008047fb0105088028080413302ab288014080016f080017b00bed1005a183d1c01602905a400180974359000024804a04dd58005a08079f3000dcc80824423e00074,
  0x80082900228c805408001c9015d2c800204b7700010080162505d57080440810187000278802208009592b6134803e03c2680064080bce10003008050bb42a000580801931017f10808c082bcb7000238813e81cff4015c0f3554005a9d65b0001014ef5000060785dc00020800eb1023a80803408167ad0000d8804e08046f90076148048080599900042c8044080430f0028ac81d80805f65001fd48006080edf5001158802a08024bb03324c81be397bb80034081b42b00069080c02eb690018c08004455e9308800e080001d08000e9a1a0ad003a126d0800267f9f240082d564c802786551a8001c109fb0000c0801fb5017a48808009c2df9000008802408035dd017a10801e060aac00fa0cfcc0005a0806f8f001c14802c1c7ef4005a080006d08001a504798100360ce37c30000048042086394700013080905f84b0001004827000c208008bd03086c83120850a1f000098803c,
  0x80004713bfdc803410000532f363485780800a490058c481ce01adf8009a08000c502103c801e10a2f80098080e449000ed880340801163001350802405bd58001e087a5ed00002480244defbc005a0800c6d001830801a080a29b000604804608000c1015bd0800e071324004206de700076080015d029e448090040a34001419e94c001c081e9110000b4801208019ed00f9c0803c0802627002778802008654c100020880161dc484006e0801edd0020008010156720000c05692800180644b800360839f4001e2b8570000288ac8400481f45e40138086ffad00019c807e38a310017206f2340030874884000e0800061098ab0800a08040a9000ccc801208014cb003408802a02154c0042021780003c080017500cbb88006d7565c024c042fe40560081b52f000214800c08000a79f1d84801208021a100c1d880280800fef00b5c8801e,
  0x80037708003b900ee99003c11f850000e08000830800305027a0d001c0802e3f0082ec809e8971000036caaefc01ae080127309bec8801e08002770e8e84800608019491abe90800e075b6c009008048e5000c2c809008019330009f481a20800bfb001d1081400802a550007d08018080191b0171a080046278b8008c064b80002e08010250030e480125bad00008a04158c007a863a3800100c331801380bf83801f20330fc00f01e4be400aa094fd0002a0806521000e248142546648025a0802c81040334801e02ea3800280816e43000318802c080050b003860800a1667f4014008636c100002c80360802b7b001f608042066394002a0800751112448805a08004eb76f6c480ee0810e89000b888002080908b00071c80184616140046020448001e1800013080001d2946b50012081219f0008b880440823afd0002308004169758005008003d7005ba8806c4af0f00012,
  0xa71788009421fc000014080eab9002d288094083652300009081d6080aa3b00032c802a08009eb059470800a08016750012fc800e044180000602335c000c1c6c64000c07486c001cdafd6c02367ea8a00106080092f15aaf4849e0801093212808815602b47c004a248e28005e08514df000144800608019cf00621080320800ffb48cc1c8006090b2000300893cb900008080126bcac4000a080074b0235c88014072560002808001af023af080188bc6200014d255a80018080591b003698802a080031d0286cc801e08002e302055880181cfce80024080017b00ab40805e08063b300039c806c080015b021474803e0821fe90001d0840c08011450162d880020800ceb227fbc80b20801f3910a3108002080025f2664bc809613228000648751780074076cd0000a080069d009fcc832a080187f00e5f8811c0804d6500161080480804505002ea080220840f9900006c802a,
  0x4daf8038203cedc000e0800ac101a7b8803c088c400046080019100c4d480961c0ab800300e26f801405b484800d00ce2680272081b9c100064c8064080006703cd8c801a083428000c2a8950001c25bd680054162b70004a0a45b400ac080138b145974801409e50c000accfdf8005c6ba4d0001e0817671000694802e0817849001b48800ec8a3640028080060709668480bc12a46c0012270730005408012bf0036e880dc08016af000ed083f20800241070fcc802e0809a91000750801a08007c90181548022080028d078cd8800c0a5f0000180800bc30018f080364ae2e4002002911c0058054b34009008000a7029afc820a080002905994081320800c4103b1b480fc0800abd002b74800c05117400c85db01400105cc5ec000c137b2c00020800b8901f60080121320dc001208001b703c2088048,
  0xa1b437000008809608183bb0002ec802808007bb00363c801e2f90d000ae080050315a944803e084d8800960800a970617cc808a9cda7800e2d898dc0056081ff0d0005a8838208012af04de44803e01a4b800465cddec000e080069d069d00814208a3cc00ea1402c800420806a8d01ffa48090080a63d00087c801a1f4e10003408004c7010b188020315fc80010081d38900025880300815b470004c88024080003b0e742081e808000a7080040f01f57101020801d75004664815408063ef001be4800e01da08007608002090a428c8026032230012008022250116f0804c03e1a801041f109000cc4e41a8014a07463c02462caa8800580985380024cbfd00000625b624002620e138000404c9200024b1a6680024148d10002c0802f7d04872880b40814f95000c5080281dd600003c08019790015a8805408434f30002a08044,
  0x8132410029b4800c5723a4001813cfac000c08020a10774d4805a085999f0000a0804e41e324001e25aae80078041f0802860e9b5c000814de84008208016390198d8801e081c97f00108c80245f71a4002c038c5400fa769848004e18879c00e0080a7b1002a2c803a08003df0bc5c8801408008cb00eff0805a082da090000ac80108612ac0024080062300429c80120800c0b0bae1080562b5dfc000a0804bf10053d0805c067b88001c0803347080dc08050080094d004ea0805a043e5c0214080446f009d44832013c9b4007013f92c001a0800511024a3080360236b4005a5c8c900028097980002008000c70221c0803a0ce7b4015608097f700132080d22f4bdc01460801093120f7080c603f0640034080094f02880c801208044bf0011e880500802077003f3880820800c610abd2c808c08005f328879c802a5047180030,
  0x20da940040082815f0004bc803208199390010d8808e0800125023ebc806c0800455003f24803e04854800100800eed0cd5788014080002f0514008036080ff8f000d6480120800f7f0433d080120808cc500026c802a08000b50257488240120fc8012c183320036c08003b90c7d1881b60493b4015a1c76880096357414001a08003ad0d6558801c093690000c28bee8001e080109309d1c48056ad4c10003a25f6a40002080091d0293d8800a08009ad00281480360a5018001e084044700015c801807ff5c002a0800cb5463cc880140806b950032f0818604b104014208006b97007a08078115bf000b608050fb004834811e027588003608030fd01efcc801837d4fc001456c6a400349e57dc00320818c970004d884aea34a24006008c544003c0802a8900114c800e0d08f8001e1616e400220800097080030509e7a900a208158e10002c48008,
  0x3ad64003c0803e8100bb14800608170db0001b08110080038f08006fb004f1100540810e070000e88178273558019403ae1000540801583001d9880105feed8002c099684300001080280c216000920800f4d00263c81f214d0f8019804f85801ae080010f4b477c802a1ded88000c080a0f10057608050082155d0009808012083e15300025c801006597c001e080010101ce008050a6dc200010080204d00c840801208003b3004af480ba034ba80050048b3800dc49f1d0005608008150364c480a008006fb01e9b480683812140172100005308000a70500d101ce08010c100cbac800205d5b00052059dcc0008082d9050005a4809c3207ec004608002b3005b38807a080044500709480780c9d24001e7cf8580184153a5001ec0c6c7801d6ad34dc000c0943ac00241ec02c0022477c180030080003507b318801808045f70064f8800e,
  0x342b4000e1e7358000608038b705186c802a0e0948000401bcf000600805a95002c10800208005030f48ac800a08008bf004f088084298170004e3d770c004212e6d0005c08006d300d0e8800a03753c00261c69580028041a1800140815c8f00010080221659fc01f2a8298800c6080081539cef481fa768e08024a075d8c0048080227f00357c806c083db5f00003c822a08002230096388006080bd4f001dec803c080116f041cbc803087358c00160800e2727a4e8802603e344000408001c9008e14800619132800842cc4f0003e0716bc00060201c80126080199303575c801e02638000280802e5700e4f08032080c3470013e4807e0800bdd00247081a428c4a8040611f9c4004808007c3086a24803c080153d00c954800cc1485c002608cd51d00005080120800e4b053c7480160802f090792c0803c0800059080033d035869002a,
  0xb44d00004080997d001878804e818ea40054ab5f34002c07a9bc00160801079387660804e08001510d2594803e6f7f48007808006ad066328856e02826c0032080d6bd000b6880700824df3000b58801e034d940038080b5df00127c8064080440901f6a4801e020fb800500800fa30e0578801e08020290289048034178f2c009008243f50005048182081e4c10000a0804e080440b0043dc80060800755777fc880100826add000078801408039bb037ff0804e08017bf0664ac8028944f7c0032d3dae0004236e57c00185acc1c0010035f640024071304001803cef4002c6e938c001e0815c95000100802808008230075f0803e033e8c00640801807010fa4809e08001150246108078066a400040080003b080007112fb41003202af5c0030080007f223db4803417f4fc009c1cb05401be08617870000e080f01ac30005dc080056577be08809a,
  0x7fe1800140800e5d0d5200800403b118006c080095912c42081aa080792b016e0c803809041c029408005e7008b6481d2982290018e0376fc01c28be4f000a20804b8500358480043189fc009e0800b11001718802801bb88000c080013301a1008060080ec6f004ec0803e02c39c0016080003b0d56788026082820b00007c801e48e5f00006035dd4002208077a70156c0818208006d396395c8022233418001404f670000a28d58c001201ba08003c080004305bc20801285b29400c008001b7078dd4816a02e7a800061af86c03d8080146b000bec8076080025f008e80802a089ba6700009c801403c214004e0802b31080a9880b293792c003608000a7016848805008003b904d01880dc08150350000c080f60848b4500039c806e14c2b80046081c06d000c9c807e024a50004a08024f7001ae480182c594c001e01c3f00060,
  0x3d0b000306776100002285dcc000a63cc7800540800e755fd150802c05c048001c0804e5f009600804a080d43b0028fc802e08001eb699e70804a080a4c3005b1c802e26b1a000180f7290004208005e72f1cb4807a20ba68001627b994010a01d768002808000ad01885880c87a2d08000401af1000185296e0005441ca78001208098c900cd8c827080c7b400e4080135d08dfe4808c082575d000ea4830c080f8b70024dc802a0801db709f208808280409c001889949c0014b3af0401ce080227f09b0f0803007f1b000400801cb7004710800608046c7002784800608005990511c8801a0556f4001887eda4001c080024b0155ac81b60802a650046508012080c17300018c80920804937004dd8812c0f0a10004e01ede4001c1de05c001e080080f072d80806204b764002e08000c501b9608030227d00006c,
  0x1b105c000c080e7e900014480ba08082cf002748800e0800be1004b1c8070081fcd3000174801a03a2c8003c08004c7429d708036450eb4003c0826b19000124806a08000617de7b880f00801e0100c738832a377e2c04860800e0902ddc8802a04b21c00020a4f80008408007c901e6c880180391b800100803103000ee88026020294001209404800340801505315930800251aa44003608ba20001e2000007ba3ea4802808086d700060c80b008003f1525604800a08566ff00006080500f91c000120b9fd9d000004800a080181300121880326fa63c004c0800107bd8f7c802021affc008a35bdd80004cf13b00030c1cd7000140800fd10b94388036048eb4005a0294b800120800a63001fb48348063c44025e0812a5b00026884263abd1c00700812ddf004374802a0804451000fd8800808069c500429880300801237005fc880280800d6915d5d88054,
  0x801f4b004adc808a080c6a90005a081ee08012c11e5eb4800404709400180800337004fbc80380815a99000284807244f998001208000a70697e4802202709000143fd7d8018008007f732fba883760d5eac0300080565d026a3c804407c394006608023f9010418801c03aa70001e082e0750006cc80026cab70004c40870800b01a2cd80028029448008c0800ad914d49080100801c4f1a3790801e090ccc0026080f8470012c8801808014cb014638803aa0da0c0012080040f00d6208014164368006608035bf01cf34807c0800cc7004fa4807408000c14e4e7c8082081da0700043881d60800a3113eb9c803608178bb000dd0831c0788e8006208089c30001c48244080045500984c80a408000df0836248100080915100483c801e315fa8002c0816c430024d0800c0801093001a3880600800dff01dc18803408006bb2649f0800682526400840800f6b003354800209ea08003a,
  0x80120d0040ac80a808007bb08ba748076080044900e7c0800ea09ae400160801835008988801e080064d00efdc803c0ea3cc00ce3cda480058080055700bf58800677fd54006c5c3bd400140753f40030d703d40054080621d01a63c804008029d7001a1c8020036a4c00480b88cf10000048078303a6c001001cbb400060bdcd800620e7a4c00c408084af0076bc811c429f5c0010081a95700009c884008008c300855c80020803f6500c6b080480800371012ec0801008000a708001d304c0e1000e08017e10011cc801c1d1cfc004403442c000408f3155000024804208000f101e8e88090082f6150003d8802601c054000608aaf330000408024080d957000b988006080a27900017c8018444a8400240802e8504e5848012080392f030350801858e320003c3035a80034084aec30000c0800808156070000d08016c8cacc001e080004308000e92d6c1900060357b40084,
  0x800fd3001260801e0800061080006d09df150018081a3b10007a4803815d124017208c160006c092b68001202b14c0018042d5c001e08006fb003c4880fe080074b0050a4800c079504003c01b97c000a08001010800445047ce9003c080077305ece0805c080077904029882b04966c80234080130d0429608186100007f026d9c80563b44a800520578340096081c0e1001ae8806201a02c0012080048b078a90801608000b536548480121fdb20000e8325640034081e77f000084801a27c83800120803b1100d02480420801ec10f3b8080421b2aec005a4ba438003a4853c4002a07ff80010808006170051f080c60905367000054803c0904d9700002483fe0632300024081260d0040d8801e0899ca100008c8018b0072c001808003710d8e5480420801709017b28805e7ba95c00149823dc000c115f1c00700800c9108e76480b0080442304418c82e8,
  0x4d215000520870db7000054809c08000c7015e04801a05588000580800d8b12c5d08008081ca71000dc08016938d240066cee218004a080075102c97480fc0800b9b030a34826405357c01141964fc00a0382a7c0002080016f019168805e082d32b000aa4805467919401dc08051490084648114a47e140004080128f09bdb480060800bf57ff8f0803c1114f8000808009ad0c00c88004081ec7f0016e0802a0c369c000e3cad900018a10a8001f6080cac30071048024080011b032154803c080002b10c49480aa080013d080023301a181005208070f900906c80b60d7f9000580800a210752408042061b6c000608004251a5230802c080337f0024c881262ac79401b008008f900c104803a08376070003a8800caac52000240806ca1002f5881ee4b7b2c0252082395d0001788022080690b0122ac803e081c54f000098802217b314000208008532d8e3080ac08000b508000c5054f49000c,
  0x806e3b015668801802ae98001e080239500151c801e0802149018cb0802e2c5f8c000e080059f01b208804c2c562000a80800d210024f081640dd708002a8e5b0c00280800d2d002d3c8036080834d00a8a8801808016d907fea8803c0e27d00042080417b0177e48018c9d3ec000e444980012a8893d400020800ceb04ea88802e080122304db14801e08000ef163e30802408010af00c768804eab0a5c0200616c040058b44adc00a208033b900316883780801369004728802a0451d4006808024af023a048018080e1bb00037c800608004cf0a74c8802e5e63ec004403fc94004802bcac0126056fc800240875af70000208010074f40001208071c9006594804a082112b001318815401d82000a20385bc002c312014011e08004ff9e36b8804408d2f7700008081f240f36c000a7892b800e608000bf080011510e17d005408023630009348042,
  0x84703500006c81c218aae800fc2f3280018e023e340010b29e0c000e08595b1000098801e08015c1000b4480220807fcf0006a880061ce18c002c0801e0705726c816e0d524801e62ab744006404cd7c000e08006851d1c9880900800b2dbe69b880760802fa5005334804e1881f0003e09545c005a080028300e92080340806947001368800608001f300c12c8048142b8400861e155000221704b4005a47b63800726968ac02ba0801393048580807008008e9479e20800208206e1000134824a08040db002148811a08fe19d00005480e437d5d4003208032f9002b48800c64b5b0001c08141110001688026080a715009284809608053630168208034038748000808002f5646b6880064184b40004023c4c009c081093300014480440bd9f5d000004818c03f26c01260804ffd000f7080701c94100036080b2810025ec815816a23c03ae,
  0x80451103774c805083380403a208016e505c9a8823e21cf8400300268a4002c08000ad030104800a08009770ab0008026080077305c6bc80760800557016b4880e41000025063300806e08010e7000e8c8022082c959000ba0800816b890001c080016f06bd4881100811041003868800c5f332000102d8dc0002081f100001e026d2c003a080464300777081ec08009fd0fb478801e08023590389dc81e227572800c4aca0100284344638001c080069d003cf08026ba913c000a726f30003808005a788cc60809a080015108001750a856500c8080147108dea481c83c2f8c00ba080046300f7a880dc0800d3d2cc220800e35719c008205ea400060080051b04f380800808193e1001ed08048038ea0001c080605f0104e880d45041000004111e8800380c1d18000a080001f080004908bf75004409899c005a02756800528dd52401ce0800511014568807e,
  0x1dfbf80014160d900010080b755001d7080ae03b87400501eed5c003604a698001611241c00b00804453008aac801c0803ee102b914803e08002dd007fa8801ca945500092be357c003a0803ca7006a3880200802bcd00ed28801208005a700461c805805aa8c005a49fe3000661a3d0c002a02f7f0009c0806f1701e9d881c20807d39010c5c8264537144032a0804423048df8804808002092296c880140800277836720801801d5d000244466f8001c080002908000c707557100420804ea10002dc806674b2600120080002b1e4f20801e0801c4f0041948038080afa30018dc80420b92d00018080044903f400803c080125300708880780836c0b000278800a0c1be4001a080008908001c905285100220a62ef500000c800e0817c170000b0801e080314b00467c801e5953e8004808964800940806343000240809209cb5c0012082f4dd00087880960800c8902165c8010,
  0x812b3b0004a8807605637c000808016ed099944803c01a11c00460809805009588812208060bf01a324819002b23c00c20803d43025040825c0b3598001a4ce3ec00be081ca8d000e5881800d9548021c2bb960001a080a4b9000704801c0802d9d04db7480320d7c90007808095b10008e0800608003cb0099c4804008004c704abec801a03ab20007008083a70003c08002100008306e254800c08023a70115c48018080008908000ef09433d0028c8b65c00a4020a7c014808001370199ec83cc08b88a700002480380800b9902c2b4800608303e9000058800a3438cc00680301f40016080019108003cb0244c9006c080076d103d7080540800dbd0052988198080021d237648804a1578ec001c083016100089480440803d7b0003d4805a080036d405470800a0809b51003da48002020f38004e1df894000c08294a90002d480760800f4d0039a883aaa0f9e403ac08012fd08f394800e0813e7d001790804c,
  0xb8b6b000040800683002e9880fc37ce900014080158f000fc8803608001eb76886c802808004ff002dfc80b082585c006608013af13b0e080640844a65000288806e080023b0d11ac801208c0ddb000028803a0807d1d000204804229b0e0003c080157f0636a88042087ec40122066da0017e081c62d000084803c08004cd03b8148024083600d000054803608017bf161508801e08ec14003e1cdd4000040234780006264a5c008a080028d005c8880446266f000780800ef9001d6080ac0802285002f888314080098502daa080b805abd0003c0801091001188800e0800bdd17a07c811e080a2d7009ea080fe080ce2f00016c80720818325001280806a09615b500000c801801c8b400980800eed0305a4811e08013ff0d647080260800b9b029a8c81da1ec8300076074acc00480802615034be4804404450c0004080016f00a65c803c394d640018d8d53c00180f3ccc0002,
  0x806df700198880241dbc900004081e7b50001088008081def30002a880640801dd70053708012083e4d700015c804208068ed0003a880140803f41012320800a080037301211480bc01c8bc004c08000c108000df3ebd1d001e0818311000fc0807e69bf4c00360805a290044588048963b8800e408000ad057000801481c53800100d570800128665ec00b409d26c0042288ac80114436f80006c2739d8006eb984ec00d820b8dc004c08000c70cac14801e210528008c08005f31eb570801c08087470001f88030b4d81800440a5ed45000010814e08005d1003984813401a414000459790c0026153a5800161f779c001808002b3012bf4802a0800be107b6d8800840f1380052106f4400540800241092c948356080040705210082040803dab001438800a08013ed2f310c80960220c8007426287000520800823006684800c0816769000ffc8032,
  0x8002a50a2eb8800e084f66100004c801208020b1000c38807608011c30069b480207bc1240028087c5e900005480660805fcf001f5080140676b8001c815af00024229848004204ba74001877f4b40042560eb0004a45196c0022518e38002a08008e901c2fc801a080878f000230801c08000174e0108800c031ce000480847da7000150800c65527802d6080009508004270317f501f208045c7001968830e0801159006694800408000fb06461481161133680006770cec0022080157d00259880081840e8004643a6ac001801b324001a5d5d68009608070ff0079f4800a01bfa800c8bd5588001c6f6600006e100b34001e0800329330398800cb5b71000120803095011674804001a58c003e080c9cb0030b0857613c97c03720801faf0010a08004080035f019338802408027a70009f0805a4ee2a4001409d99c004e,
  0x8019491a92e0801a027acc004e40b5b0001008001cf0800277033691000c0bc1d80030080004908001910375a9001e08072550004d48036080055d002bb0805c08027b300dfd8801c080263f042a2080300806f8f00d5c0801208004bd00f714800c0800fa31c5b4c801e1a1558001e0fc33c004e080115902f1908002089a4b70000dc8004a57b9c008a08006fb003db0805606b18c040c080b11d00113480ea06b44804bcd7e740005008000df0474a0801202f1740024080534500067480184eb684005402798c001c08037f3069f3c804e08006117037888054080098f01f26080080808867000eb08028080083f4a1f0080200800e17032a40801208028bd002a948036046f70000409731130000188014020000001e0800119080042703ca0d000c18dbd4002201def80158155be805222ed65c001c4e84b400a208013df0016988116080b22d000e24813e08005ab053bd0800c080006502456880a0,
  0x800e710ed81080560800c77008e34800c1314c400180861c4001c080062b02ef44807808001d3194994885ed16868001a02c18c001243786000040816d29000318801408119a7000130801c080bf4d001158800e1680d4009c1485d40018a139e400240805aa1000ba480181c06ac001e080e9030028c08042080928d00150480041832dc008c031ebc000a08007eb030df88056080025902eff48036080077901c01080580800107080016728b0c10024091428002cb046a0001ec012bc00102ccebc002008071f5010dec801c0f6ad40020080044300eca480120d97a8005a02d8cc06e408000711302ac821c57c1f40042a17c100010801270003808010251046e0803a2160b4001a2781f800040801fff0319b08072080553900090c8008026c140016080be27000750803008001c90800445013fb100301582b000180335a00060,
  0x80169f00294080320d7a8c0022103de8006208bb70f000094824408ca3df00002480246c5d3c0014080bbf9001c9c802e08033a1002a00806e8bc00c00120840e1300010080342f4f48002416797000180822e8500012080780ef55000744435b800c0221d580232084703f0003cc800e1c27480016081452b0000b4801408030230055b480582d9fe40018062f1c003e1fa5e8000a08000ad02c07c80121c2420000608002e300c414801408011150443448028618e9400540800bfb00915c810a5fba2003e80801e01004f5081b00803d9d00195080aa1703a4009408017f5005ae4802c06f5b40058080a3af000bf480a4080c94100025c801208044ab007f0080160801a5104349480d20802dc5000bd0800675f4a4000e0372b80060021d18001c080a729003d50801aa6ff64001006eba4006813a47c0090080008b0800455036d85005e,
  0x3c2c4005a080629b001668801e02316c0018331a4c000208004a909ef388072026d9400a6080040948a068803c08076730010208074080027701529884f0d23ac8009e0811d1100028480522fd1c800360bbd1c004a037858002e0dd604000c08000670ec34c808a08005510170d080020800fad14765c8018080384702e55c8010080baf100a26c801e08102830001e08044451628000a080383501e66c803c032b74012235bb58004c2ea730000e0800dfd003b5c809601e838000c0800c0704277083d80aca60034e028b040040038de4006c0800b5d005c7c80c005ff0400080681ac000c368924005808e1f4003801eb1400640800ffb25341c8054a71edc001a0800a9f3bca80800a0c6114005c6e030c00940800067080025f03f2f5001e0297f0000c080032b9834d8801e06c264000e0800eb10017e08010,
  0xd23860005a080026507f46c801c1773fc002612cdb8007808014e309e018800a0a10feb00000c803c0801a230017f4803608046d500810084c2083d09d00003c8030080025907f6ec801a08000c7019498803a080590300042c80021881b0003c9f5608004ecc2fd4004c080025700ee44802a080014b021ed080140802665002378801608025e1045ec48026083f3470003708052082fa5900026480a203d30801980800d2b007578807a0808ba3001e5c80641bf7a4002c0814f5700016c80060800e710035f880b408001bb026bd082fe080022302e3ec816208000614abe908030a67a90002a080049359889c8056080aba70004108030024850002a0800ed500715c80ea0e78f800060921bc002208001af52390881400397e80018080008b25c9888016037794001203c318002c090320001208004bd080050b00c09500180fe684005e08133bb00045080a43948680120080e0d7001e2880ee,
  0x8038050009ec800a0996d800a8083f31f000108801ac76f9400240955839000014804808bc1c0024080189b00403480480802dc5002d8c8018080d3430005fc8060031f4c011a19be20010c080143b058638802a0800e5d002124802608012d104a8a8801c033210006608028490ce694801e0e9ef8005408568000b0080bbf7004060801c94d05802940805e7300354082a0080006508000e5038b81005c2aa35800160800e2f0100ec80560806b9f0005f0817a08dec0d000074806008020e706a47480360800a8104d750802e0efd24006c08088ed00267c805a01b6a800b0025cb800f40800599003ba0812e01fc9400060b0a680016080084100e64c8008199e34000c1abbbc000a0801421001b908044080631d0017488076052a3400720330a800084c83f800fc0800313037430802e2f7324007207d0d003c20831567000194806a08043690424c8805c,
  0x1aa3800602016b80048034be800a250123c01140800dc70af544800a0801dc5101d18800e089f7d900002c806a08080ff00586880201d891800280800e21050208802a039e94002ad1b440006e0807577000464804208ab2690000a0831608002c503ff0c805a204180005a08000b340ddb480323640e802ca812074004035061c004808002e7055d3480261039b80004080a76b001110803808000a70284008022b11e54001a3be768000c6a76b000040802b550010c8804a3293d40088045234006216510000600802c770167c0805218c324009006ee5c0014cd32940094080011b080015d06b575007e080094941c9d08090080020930eaf08038582b6000780853e6100013080523c7c7401740809feb00018c8066082a2cf00049882a2048f7c013c0801655019584824e3ec9000076080204d000c3c801a0639a0002a,
  0x898de30000cc805a096948001a0801d690187b4800a0809ba1008580805c0802653016e68803408004550800823004e61002a0a4acc005a082298b000108805408005b3166d10805c080010ddd14b880486dd9c8002a08033eb0068a4804c782d3c005a08000670befc880a408004c1055d808082b4acec006c0d92cc013e080002b080028315f79900960303cc052ac363c80028447588004207dc4c000208005fb07a17080720856e7f00004c80960808eeb0005c0814e080e7f10026f4808c08002090078ec8006073c0000280464d000260801d23005efc801e081729900047880d00804045001e78808008282800b808004a3014cb8801e08037d500d80c8060080015b02928c808c0807de9002cbc808e0809f3700f438800e02a17c002e080150b026d90808a2055b400560800c91001850817808187af0003c0813e08030c70010bc83cc0805f1100c594801408033a100aa8c801605be48002a0fe6340026,
  0x812f2b00394c80824ea860002c0d3288010c0834efd0000f0800e08000f102848480940802cb700539480660370e000540800e6b000fa8801804a6880008071908001602856c0020080083f051014806408003fd007e2481400800e0943474c804208000a306d6008082021d2c004e080042d08004ff00cde10086071824032a0813c87001100830c083b7d70001888136043a6400442f7934000408a348d00006c8056080034708004250076c100121e7064002e0800eef423840802c08178c3001258805208005a70156e4803c0800493030da480260824e65000700800a68c574005c08017cb00887c807608006ad00c7f8807a06a4b400340d21d40042084e5800ae08736d9000024801a03cdb800a208006070913fc8004080007f08000830261fd012808106af00024480e808000c11acf7c8344080bd9500296c80de5f2cd802a022b0f800de0801093003394803c136ed4000a0d50600012,
  0x25ba7400120800dab5a838880840801a691be1008006b089d4005a044ac0000c080011b01a62880487422a8013408c590008442ced801202d5ee804f20800bcb001954804221418002d0083143b0001608024080065b003278801c08002f500dda0806008137290004e0803633f0e4001e0844141000048800644a2940006094f2000369d358400063f32e800200801459000ba8808208051a7003234800c504f0c0086080004f0b6b00801608001f708004270208150066080007f310d88806e0800a1352c544803408062d700180c804a0dd890009a31e9cc0024080201d00ff5480cc05486401020800287006888802a080015d012834817a0b08b000d417901800060801d090b38c4805eba52e0001a0800c5b001d44809a080062b0ce2c8818830a8e8037008049970019f88042183e04003e0a5669d000008801cb04e1000aa0805e27010c84806c,
  0x17c9fc001802593c009c02126c000c02c434005408005810e7bb480581b5964002654a100001e0801a2d094dcc800a0800b5102cd30805c084873f000068805208240bf000234810a81de400070579c60001a11d32c00460812e87000360800c0800cf100868880de01d46c004414738c00ee604f3800860802a5f00352483c6192a7001da01f9cc000c08032a700151c8010080010fb40924801208003d1046740801475d328009a030d8c0048080026901413c805011afdc004c2e476c008a080236b0201d8810e032484001e08d6900098080011b09dd00805228608c000844dc5c005e08009a90f37b08024080069d003e5880724b9a2c0008080085f00c1cc80340b6fac0018080016f015534801802c81400200800c6d00f34c807e02e630000c4f4308000c60262000f6092e09f0000148004,
  0x80dfb700059480720800b7b004cf88086080ce7b0001e4802e080006108004d506ea91006630b394004405b9c4014202c358018608002d708004c100b2d50012097a8800140b94e000467bf1bc004a63e14001f6080048b0f7e24835601a378000c6952300004081f9430001f880540801f4904e960801e20edf40060080f18d000d7480c2083391d0008e080040800b8d97a5088026080114500409c805226113800bc0802231053b108096080040fd3c4e48036080038b19b7a88012080118307d6b4804c01dba400c8bb7da40040081d591000414802602e7c0001808005b39176f0801008009e3073f5081d408263ff0006a880780800a9f00aab8805c080247d0d02a0802208006df003b7c80060800337080064700645100507486f000d01c5870020c01d188013604d85c01b6080019914e56080f00803a6700294080ae0806c83000894806e064388003608000e90135a4800c083fa2b0005b48030,
  0x100001d0bbffc804602cc28002008091c100b468801208076b5003f9480ee01e078004a0806647012c04816c080028300732c80980801931003d7c809a0802b2705b3f8806e0800305195734815a0803a6300ab188494837910003a42a734007808004c708bd1c803e08001fd2e6cd0800a080015d20b56c80200802e0d00335c801821eaf4003c08039af00d0f480220d2b70001e0429e4000608d88bd00001880e608a5887000034809608064270085108040080020b008f1080021d227c00180885340072268dc80198081e151000898800a080524b005424808a02be00009205c36c03ac0287f40086d2ba0802be0ad0d400340824d070000e480080c41bc000a08000e326c910802001b6500088080019101f0208038ceb870001004d2b0003608004eb8864c480380ee44400520272d0000289138c0076080187f008760804208010870095348060,
  0x805b970002c48018080156b02c334804e50e3f8006e110ddc00ee0808c7b00039080aa09dd5c01500885e0b00001c804205c2d80018206c4800dc08000ef28ab5080f8080029505a1a082260800cf100642c827208f69000908d46f0000c88f268001c171780000c0c8e6800245ac4e0000c08037f300196880020807a2700063480580800d130145ec802401ffec0002080b76d002788800a08000e901aff480d4081780d00295c80c49d72ec00de080e279005988800e0bb0f4010056043c00088ad69c002208016f700e298803c704b2000d4110f78002209b717700000c801808034a5000ccc8098a06d44019608025e100205881520800dcd0135348310133e240116510c98003c08032150233c0803a08002f50079d4806e08260f30001308018080621d000340801008204670002a0807208021c102904c804e101760002c0adb6770000088012,
  0x68010001208031f7000d2c80f608068b1000cc080b0080060d36baa080540804465000d18832e08027530041f4807e080015d00d4a080ba08013f31082f480780c63cc011c0915ba100002c807e08000d30385b8809a03876c015002630401a44196dc001e08000650800761038c71005c026d9800160732b4000802ed8c0006757ff0002a08001850167ec803c0808d8500a474802a087d42b000110804608000f175729c80020801c190538c080221d1f8400240800e3550676c80bc12f7840030458314019e0805fe3000260836636029c0102044150001c081cec7001c98800c080be09007980806c436ae80014576980005a396584001e080150508b5b08022938d9c00b008020ed00148c804e08180ef000310801008005bf1aead08024080024b13ea98c05a0906b8f00003c801806360c003008cd193000084800803d93c00648bf8e40068079bac0004,
  0x597f4000a085bb9d000168803008000d302dc4880320801a17002e84806037be5c002403c014001c080118d00267c80480801ec5082884800208013df1e9950800c0ca858007c02a9c0001e07365c000c0800c7700855c80020849a21000188801e20875c001602160000422c8d64004a08002f520f6c8804e0624040024080bd5f003e24805a0801e2f059a708028080170910cb008072080790100f95483087bb69c004208019c7000e0880120800dab0687d4803402910c00320800d8b074fd88486080aac50061848096080170f0057e080c40800aed01d3288050083a38d00006880d22e70cc000a0800f5b010c8080484f8b7000268b8914000a2e78b0002a080015d16ca4c801483705c003c109744000a110c88000e08006ad0565e4802204eaf8009807b9080040080f8810003d8804e831c5400305c6d54001e080022d087b408078,
  0x1cd54002a10490000460802fcf01ba7480060800aa9118098807e76e234001815612c000e08007e1020960800a08100490000e4808c0800d790e336c80160ba318007e26a804003c0802dd3002c4c800c5a54b40686081309900067081fc0da4a800624a3eb4000404e654001208033cb001068801808d3a8009e080f02f003f8c8012080076d3a1ee880302efa080066080013d017c14808a0b1a45f00000880b8c110280042080064101d0ac800e0801ae300f3f88012128eb40004080aceb005f1c8024368364000e020048001c99d7a000b40800bcb3872b8801408018f5096dd080126d94e40066080159b0084a0804608091990019a4803e082ec090009c880100848bcb00007880a4080010d10021080300bbdb0004e958ae400b2080015d183330812e19819c063a080007f020e80809c08002810073c88018a7368800a8080033701e1088026,
  0x80f96100027084106e47f00148080091d8b68c080020875115000074800604bd9000421da12400d0080a40f00026480301c9cec00083fee0c0006036df00006080539500268480520ec6a000980800335016430807e0800c07069e9c8046081095d0018d880d2080166f02234480120803991014220802c2c69a8003a06e9c4000c04071c002a08001f766de48809608019fd000c24800e08002ef0800565009ca1000a97c35c0020080615b00094c8090366ddc001c081150100014480b608089fb0006f880600afca8001608003770cdf748008080028d14fb54801e080138b08b1f0801c08002bd02f26880ec43660002ee080e6d5005d8c84b6080008308000e3025cd9000a0283d4002caee62c003a08005ab06b9588038080397d03c1d880de07d8340012080b2c70005488010380bc8002c08000ad048250801608000e50277a480480802a8b000eac8024055a3400480800191080024b01c23d0014,
  0xc897801de2ca204002c03d844004c080043fd9c3448206080037101de90813c11a3a8014608042b5008354800c0805afd00fea480520800dc71eebb0801208007f7025f8c8056a9b1a0000a19104c001e0801b05004ef080060802027000c8480560894349000028804e1389c400ca0215e8000e0800cb3002c2c80122ae528007806bae800c60806673000d0c8054046814002eb182f803ae045a440014af810c0012028b400004093978005a08392e300008480240803ab7034ecc808408015bb014d248218081981900023c82c8080c2e30001a480621825700060080017f07d21080240337e80058080064908006530029e9000e080b24900210480342c1f9c00922802d0001c13f93800485ee31800121187f40002600d60003609001c001e258178016c3521a0003c080703901e19881740801a171d6a008048,
  0x80198107dec48016086388003228cc6c00881dc9f4000c09beec00620e8838003c08027b3000c208016082a90b000c6c80bcb29f0c01da0800515126658810202227c001206a4e000701e5dc0005a0817bcf00065480cc01d0dc008c0801d3f00554c840e084ce850002c0814a2cbe44001208656270000c8800408000ad080061701ce01003c08071c9006648801e13ea74000e080587b001010805281306c0036080022d08002a1009721007201f1f400543eadd4001e348588003e098da40022031ed80018225a68006605a90c00369c5cd00042c48ad4001a08043bd005b1880704785180026481dcc000c08354af0001fc80160800d870020e880121d8e0c004e38db28001e080005980a2dc80c2044f78004c022fb00018448d40004e080134931df648012080004708000e9045601002a08091f30007748302,
  0x8004258fcd18800e080014b01a9fc810008000bf0376ec80501f1b24000a2448d80006080258d0ce8ec804a0fd3d8003a080028712f39c80088b34cc0082080450500ce40805c0464f802c408000d386920085860800ed5013fbc803207ce5000121d75d4001e0807c1b001b10803a08070a500021c80782be7ec00140818ca10001cc801608028d90005e8800c2dc660002c0a229800180809cd70016e8801c4088a000300802cb300f8408054b79f7800960801079040824800208000b54130a88004029b2000d224d05c000608007eb46197080140f612800121fa594003c05c674000608f43e7000020807808078e50002f08090391a3002d00800cbb001e1085320802f75009e04805a0802fed003168808447d450002cb4ff38000a08016d900789c808c047c14002a0802383020d2880a8b436e8000a0ab834000208020a103cd70801e,
  0x80137b0020a080240806ac9001d888018036528000604653c00260801319265db0806008003d70d7ab0801208001eb00ed0480067d63e000c4ad92c80026080187f001db4800c089826900001c80420536b0003a080501b0024fc810a032e48007e0b881c002a0828b800ac08001eb00bc408044049bb800b20b0d240054183dec0170809a340012373b8800dc0800ef90dde50801415dad8006608038e30009a4801608001fd00ad10803208000953dc0e4802e05fcd000fe1415240262080055d022590803608009551f53fc808c08036590004dc843208bf0b7000058806010a87800280801d53051828800ca602c000a82eb630001e0802395131b74803c08358570002ac80320800d69004b08807c20b260000608646af000024814c1c771c001e080ea5f00050080120800fa1003c94803c080f877000bbc8090396e8400460801a7d1058e880c0,
  0x83d00f000404802205d4e0001e08001fd0335c48012080047f0387c0803c08000590800259078529000e080375d0035bc807c0807c9300035480607147d4008c6c672400f068e9dc00400340d400243ac9a4000e080246b0088a8802a65820402aa080132700bdf081fa080022d08003b302c3d503a208023e30013b880ac08006f10076208048089113300009080420800af11a90ac8006080071f00c840804e080015d032d24803e04f298000601ef8c0018083d3610000a4805e0806fa3000270800c08000430800151038659005a04770c00089d2634000a14cac000060916740080cb7634000a89e260002a0801a7b000c24800e202a3000040804fbb0072488026054efc00ca08968bf0000d880080800305026368809a0800029065b2c802608006470144c8803008009f5020dc881aeab1c74011a08000fbb0c11882940804a03002be0818c6ee87802a008014b7006888800e08034a501ef748046,
  0x885aad000048801e0dafdc0014082022b000afc8138020d8c046e0800455008b58806c7cdb60006cbfb0580040080101f001ae88018084fefb0000d880060957b3100000c806c09a9b9100000c8006081028f000858803809491800100b2bd8003c1555e000480800337c6dad0800c020988001208072cd0073d4814c080023b0089a48024080062b002f44809a0e46c000b40800d3f00a4588026039154003004da44002a022a7800a201e964020e18db48035c0805fa100a3c080580801565257d90801e75828c0036080098f02b3c8807a080f9fd002834814a01d320007e65b24c01660802f05000b28800c0bc70000544ba818000e021d340010677004000608019310cfb70800808001850bec0080100803e0f000a20802cc87bf8001e0812d5100106c80660800595150b80801208007d38bbafc801e034820000a6ed8dc0014,
  0x800bcb37e204800801fec40042804130002208097b1000234802c0800083080013901cde500280800647002844807482affc00fa04363800501b20c8007ece374c00f41fe69c0018080041900528c80aa0800355083a20806008000a33d4ce0802a0803491004ccc80280800c830033cc802a08174d30005888096295674001410efc401029c829002c40852d6b00012882329ef124000201ab60003c025d1800a0299688000c247b30003c08047e1000498813408035a103479081385ad6400064086f75b000198806008007eb0d18f8805a07bad40050020ecc002a080457d000b50800c0804c1b000458801c08001f7a2b4c0802a0800a7b016c5c804e73a790000c0800aab02cfb880180245280090081b55700022880240800115080025903b0a1004290c8ac005a0800e27004698804409a5e0026a080152908e6848058100002fb4d59c802a56f5680030,
  0x8004e1217d2081900801849003480820a359874004208024df001ae8801e1ca724005c0800fa3002a94801e0a1518000408001332c8b908096031f140012080aa9500bb20803c0800509012978806e0810aa5000a04800608004cd73f1008018080a69900a39080a208181a90002848012028318005208024d900f95480120803a2b00a7a0800808002e308003df011e91002a0896f1f0000c4806c081725b0001cc81920800b5d009640866608000e907914480586325d400020818b3f00014080820801607278bd4801e08007457a4180800c080228701eaf8806208000ad162254804e0812173001168808408009eb05c300800c07cd68002a24949400460d9578003017d438004e081831f00083480fe0801885000e308028080001fd7e2c080260801fd306de8c801c097f2c00660802e3907245080024c8cdc005e14685000600824bfb000090835c0806929003dd880d00c8868007e080100334454481620801ddb01e018808a,
  0xa7858003c0677e0000616258c00460801c8b00ce2880aa08003f500751480b4869824000a0800d8103b0288050080138b2dedb8801008584a5000078801e080006b08004070ab9b5003c08001fd0b4e4c80a806504c006808007d303a09c81600800617039aa480869ebe58000429efb00042080acbd009ef48002080fed7002878800a08033d300f294801441bdec00480f5f84024c415b0404ba08007730eee30800801efe0004c0800287180eb8800608002c500945c8036080025900a17080260805a4d0179fc802e08040df000498803c03e9d0005a0817c150004a4803e080052f011080804e1eacc4002418404c001e080283d0309a081803ff820000406a27800ba0805d1302b86c80cc08933fd00005481020206e8001208034630207e4801e095f42b000018800e158dec005a0a0472b00000880061a707c00040bbb54008c04066c00a0060b340206,
  0x88d58d00004880600801aff00832880b67145e40046082473d0001e080203a3820005208099ad000a5c801804df34002c08004cf00ea0482223f3d7000823ce8ec05b8ad2fec000c0801a2d00234c801a22de9000400598b0002419ae380014080020b804940804008178a3000e40803203241c0028847d04001808d714000eb85bc0001208042cb00337c8036039970005422bf58004008004451bfe8880f8030a4800301c8448002424b290004008002b3015690807e0c2f7c0062080035f055d50802e080096b00876c805608018eb009de88006211d6c00040304a4006e08002ef0471b880186008f8000a082f5370000e480ce04818800ee08004b10070ec806008001df08002bd007fa503ec08029e907679c82e60804a87008178804e03291c0096080227300f810808cd3d06800423c4124001008591770000e480fe,
  0x83e0ff000384815e08000f144818085701ac4e0001c080521b01d088804403fda000a2080224f09d2748012080122303f2d8802203f45c00060d0608006635f91c004e09f6c00006080368f0017dc803608b4aab0000a880ce04d64400460595e0007208087bb00081c80020b32b8000408001916f5eb0800607c254004e0a7b3801220222c4000a0805e9f001a70803c08001f308002f9007ea900180800871106ae8809685098c001a0881d800402574a800d203918c02360800d0300d2588372320a64019208a01000300800445323e308046727554000e01b89800c40800b8d003c00800e0758bc0036080019908006a10092790010080048101ffc880060800679011ae4808a080011bb77e788048080017b02b098804a08110e300011c800a0804aef00510080060800c250205bc800ca009d4007e080023900a9e0805c3d38f800d2080c577000bcc8016,
  0x80dc0d002ebc8024081d0810018cc801a080045507d320803096e50000dc047e0800360802abb000b648030080017b272acc80840803e87062d0c801a11d940005a477a4c003608089db00056080d20821a3f0010fc808a080269b037898800408004eb00396083080800b0303ecb0803c0801e171386e8802a0801d7d02107c806008000c5cd30c48064083ccb9000084807808004550069cc800666fc000018080100f47c190804808000291539c0804408150c10001d8800c24da6001f80805989002230823801f14001ca0c551c0052ca4a480006037434002c0bdb68f000004803c080038b006904806a2595d800360428ac0038d26d64001802897c00460800aaba8654081c8080aa17005130803e0b264c00485e204c006007df24005208000a3026ac0805432461800542b8a5000020846f250001048040080ffef00045c803c0800083080037705d75d0008080582d00145c8094,
  0x800373007728802674262400300818cb900088c807cb473d4001a758d50039c0800a67609b7883e4080ae9b00049080ea9197d400280de2f400301b1d04003e080019107009080060804e5f00416c809608015cd000f5880480800aa9104ed8801c080013708006f70117910018534cc000482a0750003c44a978008a022ecc000624d90800060a20b4002408003372f306480080801c27002eb48052080181d025cb080620800e3500babc801608000610aabe0805008000fb76b380804008166c10003008032080624b01217c80c40c8fdc0116080526d007a6881bc08004cd02257082460a7b54009a6f867001be08001eb00824c801c2e21a4003008993cb00003c801e080138708cfa080d2083e4110002948008036b6c011e08003010135f0817c039ed80012080201d00088c804c08003cb254cf4803e08001d3014140800408152b70019088012080017530093c807e081975f000558801e,
  0x5b1080058103e78003601c08c0002080118121e398802862c358004408016f7000a90804e0876d8d000104803408000b308000d30406750002022ca8001c0863a93000210805008092a1000310803a32d35400a809cbbad00000c800cdca85c00200824235000afc801c670d0400506d64ec001c2503ec01a6080d20d00255881cc032dc000ae03885c00d82d0d5c0044080576100401c81380800359078d3480cabcac180188080179502c618802808685a90001088032500f6c0076072af8003e0804ac500dcc4804e081165f000160801c076098005408004930432008080049d0000060802fab0049f4802a84aee000d6080fe8f0003b482c46c6774024c01ebf40086119548000620095400040803bf5005ae481287055e4000a0803d210011d0802c116668002817e458001419e080001808000d3080021d090ad10004,
  0x831e9700020880120810a030011548004081152d00027c801e04e270004e080067f593454805a0c7740000e08002a1071b64802e0802803034e1880120e58cc00204b571c00120829d770001c080b8080273509057080203b01b000600426d000cc139b08019610656c0030085c9ab0000cc800ea50fd000e20800f6700129c800c66fabc03b608007db1dcd888048047a38007808000b5044c38804e08007c305b9dc814a080024b00f1b88046080203300920480aa0738e800409d49e8003ca506c0001801c9500074080002b080051b0dd0f9005e08086990011ac802c09c09400ca080b58d007680802c080102b01b958804670206c003608e5841000030800801c8e0004e11c2dc00460911997000018812c080002908002410c9de100560ad9cc01da78e5c0029a082db290007cc80b21baea8005c08003cb020f50803a08060bb00a3a482125796980198,
  0x4fa4c004a09bd373000008806c073ee00012532c1c0012080a55300d588802205d57c005c080538f000ea4801c08011fb086c3480503b694400641226ac000808006538c22c482520804511001558800a080005924afec80420801a7d00ad70806808033b900056080405a6d20000e08161e70005448012c702e0001c60ead8002c0860d4f0000b0801084c030001a65fd8c009a08013bb0639a8800219222400461423c8002a080850d00b97c80560800acf088e08802a0e3b0c005a08006f101adb0803a0b544c001e0800053072780802008a34000760802add0007a4809808dc34000a0800b571473f081200bb9b0034e080009d0380dc803808125d100224c80a204408000ca08002cf00939c80140826a5500031c80100800347ac8a8c802635d45800460666cc001e34fd70048803da800048110cb0002208c33a300009c801a,
  0x5ffc1c002c0800c5f0ad0bc802426a23c008408004c70060bc8006080f227001cd8802a08052c900116c8012080d393001240803cc47648002e3c219c002624a820000c4118080018080015d0800167058019001808003d7710018803c080ba790019d08076080003b08006bb06f05500e6027538059496de500016359c4c003c080031d19d124801e08002391d2b30801e080061f0a2ef480020811b2d000350810c0800751024c48800cd98480001e0800ad90e12ac800208002ef057a408022089bfd500006c805c080044f1bf4cc800c0801f3904c8dc80240801e7100601480a00802773008b44800c08023c50968ac80b60808b210016a0806008009890400a08118080121f003090800602211c00140836c5f00028c802e080103f0023a0805c3e9cc8001208009f550a85c8058080224f106c5c80060808b07000648800808006491e2248801c9e0ac0008c0a07f80016151fec004e080096b048120814a080127300155485a0,
  0x20eb0038c080211302d1b8808a3ed07400180815335000a54800c0808d2300b4c4807e0d1d80003a08011a11d9a248054085a73d00015c803008000970800409022a4d00180358bc0072080187f030d508036080015d08001b712f3fd000c083aeef0002dc801209cb28000c08019a30f30f08036081257d00329480140375ac006008000a713c304825c14021400180340740006091793700004880420803af300042c80240c79d4004a080445900a1a8800a0a0d64004a08003712736e0802808006471d7e108066051054028e0800c731a98f8827c08001c90e99d0818e080069d0319b48006080357b00330880a60800f59005a3c802621b5700018da254000420601fc000c0803c710017848012238400001801f250000a08059210012cc801e080102b01ea8080087ad190008408039fb0038f880beb50a4c004e0800449010d1081ce07ffd4007e0361980018080c92f0013c8804e,
  0x4c1b8400f4082136b00027c811402ecd402ba343d80005aa9af540036080877100e9e0813216721c0066070fd0000a08000e34d2fec80320564280046081216d00030c8032080503f000488808e10c554009e4e5ed00030082a6770001d080040800e71266688815e0800e9b0ce67481782c678400724b6618002008064f70009588004080136d11c91080200800dc700389080700800fd30047d08006080380b0092648048080011b08001fd04dbd500860800c0b002ed8804008296ed0005e88090080080f02278882360804d5100253482260801e95165150800e080d6bd000214801008c7f9d000084801a0807fed000620803c395fc8000a063bac005a447420001a0448f400341cdc6400500807105000464806a04f9500092080b2b7004d748024080008b03d34c801c0801da50050f4805a08006b909013880860c3d4c03c00801d75001424801cb5dcf4008408814c001e,
  0x804c790237c0807e253374003003af44006606fd9801da08008590f5184819411ba6c01f008011f5002e5c80e01426cc009610f5d0001e03c7dc02100808d01001a2c814202b470002408001190176e8801405f3e0009c15f32800120805fe3003b0c805208481910002a0802c1a88e800040b3dc00006297864003e0800557004bc8801608006f16bf574802002a554002e0800419005910800808002a525b26080720806e29006f448066100490001c08075250002e8801203cbf400a431b194004608054c5004e00881c080095525339880660800823004e6c806e08185ef0001a0804608008ad7c4094803225e190000c203d880006080417701edac804e0808995001e70802814a720003c08000f1033a08801408005d1777c80808e080004f03672c804a7a02d000400804efb001410800c064c08000e0af6b400ae1d234000de,
  0x80031d08006f7004a95003680be18009604b2ac036c1b282c01a4021774000ec05c800006853c6c0054081180d000124802e0800a81003d50800242e9ec000a08000c18c7dc880680bc7880036376a24004c140964003008003a12ef1dc80800800aab0048448048082471500128c833608684230001e881b653b684001608001b70114f080060850dc70000b4801208001390139e08014080004f080007109d10900e80804b0b0028c88020357148005808003e51af6588050080058f01a97882a006314800a80800425184138801c080051b00ce10805011d4f0004c080044f13942880242db6d00032080d49300085c808e0800065080022d0652b1002408008cb083b38800278779c001c0801e010007a4807838f8a4008c080036d00719c80160800011080050b19ec1900020805227004bec80a608459df000228805416fce0002408011830c133880320291ec00a64d2a280008653eb8004c,
  0x8015b505ef50803808039bb0031c08024085c3f30000288004021e70000e0513140010080a4ff0073bc80080802c23000b2481200800e7d01093c801c08038e30200dc8068080422301199c80060800da3094e50805208065f3000dd4805a0817fb3000ac880800801ce10007b881ce080701901831c817a08040bd0554488156080094f7e22b480bea6af4000aa98f404008a0800eef03b8b882160800713118e44802aa9bc98005408620dd0000d0802208003551b008480120642a8000c31cc5000420800025284c1c804a47dd1800060801f9700338c8052080015b012318800c736f50006008022bd01e450801402da48002a73819c00520800b8d00183080a808000d314cb20800c05e8d8003c3f3ed0006221082c00dc080205107317c807205df3000560800cfb0ec6e48030080214f00250480660800af1190ac880824c064402d2045c10002808021b311b4a08002088f2c100001c8004,
  0xc70e4000408223a500114c803813994c009c0ce2fc004e0800511104ae8806006395800468b35cc005614771002ca0800d8502c2e4869608001196ae410812c081da8f0000c8800426cc70003c165d3800121c413c003c080016f0800175012e350002444758000408002e3036ff0801a0806db100614c802208000b3018e288018080015d133a2880300805315011f58801231fe5400020800d690e25e0803008354250002008022080ab0b003b1c8012080a29b00025880200841db5000248801e0803d0d000eb4802805598c002408004eb0234e4808408b0fcb00003c803c086eac50001a480e4190fec004208004cd0040f8803607ce6c01b2468c980268080030105eea880060bb9bc05ee6543f0000808002e71ccd20801801d810003cc3ea08003608001070800257011c6d0010080063d0134f480600800425008124802a08008158e93688024200bb000c8080003504b4008028,
  0x600c2c001208047fb011918802aa5d63c005808096e50003fc806c0803871002eec82be0800071c330c084280329f0000a52541400144cf0e400220800d79086df08014129f880004080708d0015c0800842973000222f7354001a080006b2168f880cc080141b001e2080a60803bb9007ddc800e0800b5100d2e880ea031a440042034660000a07b5640036282de0001e08047e1002f4c8014080045d770ce481260b9ab0035e048b1c00ba080006b08000a3115801001208018eb002694803e02f26000640800e090124088002080011904dcfc804206895000de08103cd0000dc827a099ba000c808000a30350f0805a02e54c005a08078a1004898804004a508000e080073700472480340838c0300018c806002d83400260800f53005c18802208056b100042c803c080015100b88c80147c9bbc001e025a78000a08002b325dd2481380240e40050,
  0xa6d3807141b58c000060842d4b00052c800a080079f0380a0803c3014b80006079adc001e080af270048608014081c463000518801e513724001008047b1003ffc801279b13800180647280002080314501d1a4800a084e767000090804e0800c83006084801a080188f02342080180801fe7063e30801c1d7798017008084af000308800c23884000340800511021648800c08080030015c080380dd3b000580800aa9053820802a03393c011612f5e00070080340029404e228029c02a6a0011201d55c007e088a9f10000c080180801357000e7080800809985007030800408002691c50a88030080071313708881560811f6f0023ac806e08071db001ba080180800d2d1755508048080011b3cfe608022080004908000970917350008080042701460c8034133efc00260800871204ea8800c05d1c0005e0803605000a2c801e05f4a8002006d4980018ada028004e,
  0x800fa70040b0800e080186702f4bc80101994ac0030080042d003e7c801e080083f397098801e080095500d4648002bb2f380046172d3400720886e87000048804a080089b002b4c8022259d7000c608225bb0012fc800e1462d80060080a3970010b8842673779404c0080a98b00d5b4801408025310051c4800c080022300c5e480be080165502b980801e080457f005dfc80482d1a640002d23370005e0802e3f01aebc80020552d0001ebc6024005e080285d00a908802c86e06000820800cb9112ecc805a25e048004201d25c000e0813e910005f8800c082e177000050800a0260ac00440800d2b03eca4800697c538001c0805323000f308092363be400040800d2d0755dc8012080085d565e00801e082f7050000b48008080074b00502c8042031f70000408011810e1378800208003fb02bc6480160f70c80014659750001c08002ab00a57880b40805dfd01aa9082e4,
  0x804b49021568803c44423000721cd51c00ea080c8530001288154c90030000208002e708006490081ad001e080004f549ad0807c080097700b98880180800281737a18804808028bb0c967882ba0802cb7005bfc84200231940004081bc3500011480060813bb3000f90804808013c3003a2080d20810aff00012c80a204c1b8004e080021d08002f500bb45000eb320000012080420704ea9c800608052ff00bb1080100cc45000b40817ce70013c8800e0858c03000164807e7b2350006403ebc8001a0801a7d046a8c800a0800cfb1847a0802a0391bc002025258c002808003d152cddc8056080cca3000190800408001af08001bb0997f900260801529007aa4801208002ef3f3b08803697678400c60800b890094a080526645b400422500f8002a0800407005994808a01a6d001b208005bf676d8c82f2080002f08000ef18c529029608008e902eb948018081c9e7000254803c081102d00032c801801ed1c018c08004b10359d4802e,
  0x28ba400280800815a638e48080080c8b70001fc8048174904001608001eb08002690161d1002008002cf03bed0800408010bb137e38803e08008ef2baf8480cc0b3a340004175af400180817f21000324801408009a3c86f8481b408021c10009848144080074b005bec80b41b2b440002080038b01c528806a1ee39400a208007cf001f20803e9a948400c408024670b070c8180078a4400122d8388003e01ee8400040801bc50009b480022ea1d0001803410000426e0d34001603909000bc0800089080015d01a889013008036f707ccc88324080107300303080200800139061990806c080012514e10880480d04a80012080844f0012a48060c764d4003687c2c80010d0cd58004408030d70011f080120800821050c6c8022dda9d8004202216400300cafec000e0a5e5fb000008805a0bac4401020800af3036bf0803a08000b50f0aa4800c39a9a4000e,
  0x83acd800021ca9fc005e080076108c658801408072550012a0803c080610f0039e88088080092b103ae8808c0800f2526f3008126080132d00a5ac801608004b100e8f8806c0927379000030803808be14700004080220821ca3000174805608005ad01ae708022188e5c00200800bcf01c55c803a04cb18002a08003cb5e53e4803c08018d9000dd480f80807939000db4805e3704a0000c0801c45003cd8805a080050908009ad002d55008008038c5000a6c81aa080052f002b40802e0abcb400180800dab557de48056039718005a17cca400220800059029a308018080169f00c960806c08003fd03ed78801ec72a2c00780801025018aec82a60800eb900d9b080480800a1f0070808014073ca8001613146c000c099f9c004e0804e3500c078801a03a49c005a08036d100f07080420e287c00462b6c8002660800a9748f1e4811402b5140078083fe5900032c80120805d4f00125881ec02e4200042,
  0x27f46000340800aa902e51880301e23e8009608041f900246c81bc1807d400320803b3901e4d0801e01e1c4001c0817aef00030c80300a00c9900000c803808007c30095b480100d7d84026608005290098e0819e7b4edc006a77a870006e9750c4003c0804723000a24801e08002b30e464080548d5d680088080059379f7b880441e1000001c08004550d0bd882300aaa28002808009077d2e18801e0800aab006fcc808c0f86ec004808000351b58fc802a0276e00018080006108001cf2121b1000a08c36490000248006387f30003626b3ec00f00827a730008f4813808951df0000b48072095b3a1000030804e08004430a749c803e0facb800e2080094f004254821c080008b180024804a081833b0004788030080a64b0004b8806c0db1f001660802f5701563c800c0800bdd646dc48030080dc9f000d2c805c080891b007454807808f0a8d000014806c01bfdc038a0272c80058,
  0x8b348b00002c8010117bdc0078081479100038480620d46380244080fcfb002f70834e080259700389481680800f5b02fafc806e0800d81583a388028cc1e4800244425f0002008002f55b501080881a78a00002080c24b0018ec8066113f900012099af71000014800a0803a3100322880d20800bfb0029f4813e08002c508003d700c7f9006e07b404002abd42c8000ab129ac004a08c5db30000208046025dac000808640090000bc803a080378d0069f0800e45385c00e408006fb01af8c80a049a06400f808f88c9000014801c0221940038088d38900013c807208250010005b081060ea54c00901aeaf4008a36909000e4080132d00976882344887000308080264b000cd0812408001f701acb8801e0800c9d0146648008080e3e1000cbc8012083a4bd000218802e0800185ac608c800e0803d75002140808265f6f40038080e8370008cc800604ccc000182a5d100018,
  0x800dcd001d3880303eea38009c079ca0002810a6100056080183500de94803408ff64006c084a94700003c8282047460041a0a6c7401b0080b71d0003e48044080ef93002e0c80760dd928000e0824f530000a480220803a15001a8880480801d53025f08800e08001e700ead480122cc348005208006fb00a92c801a0800061b8a150801c4928b80014633af000400274b0002023dbf000180801c4b163e8081800800bcf02de8080a81ded90012611083401c85d11b4025209cda6b00001081c80622a00046080f3770001a4806208a0adb0000708064080009508002dd035179001e070794006e04d3300010080094d0041d0802c0809ea1000698802298e86c002a082d673000060801e0801bf7005ed480423ba7e0003c080030100dbd8800c080007f0800185027d51002a08129e50002c480060804e1d002670809865d50000100821cd30001208018080026b049bf08002,
  0x804c0f037b6081280800a137281b080181c2ca000100811c71001200801e080035b049d4c80060b281800500485f8002a67282c004e4f8c88001808076b700dfa880240794f0006c020a280010080704f01a148801e2334cc01d6080503501655080e201af7c00a408762c50001c480060803571001568802a080161b01b34c801e0800df30065a8802a080b7f500020c800608010870c25d88022080136d008cac802408015110059c480260800b93003370802e0acfd4028808017e122ccec812c3b454c0014080004f080007f07a3d5002e119da800568c084c005e080013901fd4082b428976801ae3de0b400da081ec590000f881b401b4200060097fe0000208070cf003c34801e371660001c14b9c8003008027190047e8801a0fa36400249ee684001208002f5007318802a93c754004002a6cc001e7168c8005630d1bc005a,
  0x80006d0238688038034148001e0806d3100035c805a082a1970000c880760afd1c00de08005b3433d70806c0669d8000e0801fa5000c648012080026b008f4880480801aa700419880de080100f58790c802208b278019271d7d4002601c568001e080cbc00066a5650002208001bb559fa4803e080048b49b47080fa080002b21bed483b406171c0092080a301009cd080180811aef0025a080180800295b3f630805a07eb14002a0846d47000248800408090530013e08084086a183000078813808004eb0067c8801ac04d5c002a0804d65028be080460800043080010d415cbd0026028688005a9af1bc003608009f5003b48802a08018d101d12c8030080623b01156480820cced0004849f6e0005408401fb0002e880d20392ac002ca384c400460780300026080022d00c2748064080201b00111c800e080002f0d658080ba081f385000424802843425c0176106e100298,
  0x857abd00003480b880895c007a080262900c4b88046047b4401680809f9100b52c8036088955700003080cc0802d8901c338805408024410020708048080305b040a4080140803d1f01f828806a0800dfd4d835c805405868c0044080548f00122c841273d9100120238350012808003010134e0802e38616c0042080017f0b7c00800208057130002d480164ec030000808000e501fe408016841974001408147a1000724800a080010702b308805408d2d00006c4fecc002608045a30060f8804e9655640058082b90700039c80c8080654d007b4c802a0801ecb005b18807c1bfe70001a08ef940070080658d00024c802608ab35f000050817e080457d003d5c80e602c228000c0802ff5000d10804cbdfd08001208000a70cbe8c804208004ff1430d080120800065080006d0359650096084c3a5000060860c08011ab001ba8800e0d153c003608013f30059c080540812b23003c58806a1942740006,
  0x802a9d000598803a0814b0f0014dc825a01d8900178080b39b009120803202005c000a0bcad8008c08005fb0035308028080177701aa0080380352d000640357d8011c290650000a10470c003e08000291a0e0081fe2e90b402e8080259303787c802e0800347008b3880262738ec00240801181001084803c08014e713c92480880800083203dfc806808005ab7f8674802e080015d08001df0f5551001e0db9840012523a70007296f72c006c0800167080065b00c33d00480801c190b1d5c8060057c0c0048084aebd00003c8018080619d00033c802408002a102ee3c8036080112d184830802408004c7094728802a08881b100008480240801ead11ea1c80de08002230082508018080014b3a0c2080060801a2d032064805c62fe84002a6063380054180000b7b9560804c080040f00c94880300849801000138800608009c70061a4805c13b974001c0a82c4000c46035c0002084b5590000b0802a,
  0x54c78c009c0800049080024b05088d017a0800649035478805a08002f508006550056c500da0816949000f5080460801115008ebc80200801f0f05b6b480302bcdfc005841ff7c016a080d4ab00028080d00ded2000741bec18003020a098004e0801c2d00977c8034035154001408010fd11c134805208112a9002568808c0ef2d0000a97989c0014081fd990003c4806a0261600144a641a802e8080004708000c10c0a69006041b8a8012c080123704893080780824adf0000c0801e083565f0000fc802c088e8670000a480720800aed034928802808001df08a5b8804408005655d6790803c0800f25317e7880961d5de40054080146b02386c8088080128f1b437480b64d3b8803280dab38006c9d4d000002080722f00193c802803b1b400082dc26c00847edccc0036594118006030efa800a00336a8000808002dd346d38802e080007f08000e91a6b150024080024101269c803e,
  0xa785c005a4464d8006608002c58048c4808c03664400ee0800a8b006dc881820475fc0304080434f03b7cc8072127278000647fe8c002c1c5f1c0046048138028ac78ebc001c080dbeb00104480aa08026830018c8800c0dc400004e28151c005a08026ad0008b0800c0800c7306c5a88088194bc80012080051738d57c802c080bdef000ed4800c059174006402d3e4009c081eaf70014dc8012080038b05fd3080680802fe704c600802a080056523f314800abd8a18048e01b6d400fa29c59800480703f8002408022e50079b08024080042d4f540880065fe86c00aa127d4800d0086262f00004881640801a4d2015e0808808000e36cefd0803208322cf0003ac8036058040005401dcc80042080df3d000134803a050d60005cacf6780018bcb89800e82c0718008a0802867000eac801a0800b11012860832e,
  0x895a670000c0816408000c1020608809a0a4c6403da0801ebb0015d080360a59ac00100b8b0c00600800a8111925c80481bb2d4002608008dbb20e08802a08011e700c614800c2768bc004e0892723000020803c03b408002e75e3f4001a04f0e8004c08012730198c080020ecb340058083e30b0004748030094545f00000c80c208016250326f8802e081e71500008480c00328d400d208003052842688002044dac00280807f87001ddc806208015430401f083ca01b59400320db3f800120800fad09c7948004080006d0282fc813e08008590022b080200f6190003c06261800fc092163100004081fe02108c010835d0c40028932acc009808006fd00bfa4800408010f10011648042657c7800020808b9300f0c480100803f91000ad4805a316a10001a3cf65c009c08085eb0042f4802808000e504bd5c800c080262900096c801e0800d2101c2c0805a,
  0x4cc88000a080629500bab4803604baf8001208000a302ec5c80260807f79000248801e07406c0018080d687002ca4801c080059911475c8002080c0b30001708238217320000e084795d0000ac80580f2b4400480a76ea500000c805408000fb08001750158f500320822e310000688022080383501947c80020211d0000a67641c0026140a1000060811c17000d4c80220800269006480810208002ef026034805c50fa3400dc0803bd700660c80d2080003d30a8488080080d88f003db8858082aad8003c32c070001e1154ac008c5c9434002407a00c000a076ec0004a0803e0500d1b480160800c9d60f180800e6c7054004607a3b80006080189b213b1c800e08280990006708006080048b00323c802808001190800503019bcd000208006a1006250801c0800259019c088008a60ee80070080319108293880fc0894c21000030821e787e3400120801271002f9080661406140022,
  0xb27c14010c080025f1349f4806e09c40c3000008803c08199030001a081200399e00102083cb410005e4813801facc005e99d7d0002c1338f8000a0a362c000c089f95300003c8012230478006610000890f9d448036080017504b330801e0802f4b000b94803012b67c0024080349102e0d4811c315a7c013e14c3780352080433904428c802c08000ad193774805408000fb04e98c8072080038f009950802808044a501ff2080f80800511017ed080300ff29000160847c710001a48084082a1190007148012080c7ff00499880180805029000a6880440800b51007880808808002590911d080741e07b801c8080d3fd0006b881240804fff00363080020262cc004608012310665a0807208054c501524c80200238fc00280f9b64003c0800137045bdc80260367280042080153d003a7c85ec08000bf08004c103807d000818c9c4003c0809e87007c948010080023b04b26480a408002ab00a114805a,
  0x4987c80060034fc800500801e8f011d5880060806557000a2480960829a6b0001c08030080025f020660803408017a500457880260801ecb004a84804815108400423bf8580078cf3758001605efd4008001b3dc00ea0801c130015588040274e78000202ad64003408044bd00465c80480800607002d0c80b408004eb003fe480ce067c7803c0080ba0d002a5880280833605000078800c0800029076440803808006d3005a1080360e9d64004201cbe000a20d3c3400ee080075102d240803e082532b0002448030265bf4003c1a4b84009608001bb080020b02b1c1004605f0ac019a08012df014480800408043b5001e48806c080dc990001e080140800a9f2dc14880d6ab4f4400245fab04001e080041b006798800c08047e103153080140d4848001c1111b0021eacb98c01560802d9d00120881a203aa64006e080ac7f003218805808227e30012488086,
  0xbc8cc4002e0802fd1002fd08138ae22800030080107b01f4a08008080059933fb9080540824433000718803c082147f0004d08042080035908a3dc802a8957d8006c8198c000340806839011418800c080076d247bc0800208019b10040648018080055d1d1094805a08004090052288072080045d21edf480241524340084080125f0070e4800a01cc5002b2080010708febc81220a35980310036258006e0800455cb365c8010080004708000b305948500121d2b4800140801fe100088080820238440002360e98008a055afc00109f48b4003807f72400220803e09002f70802c08a9d89000058802401bf7000d8080690d0058c080520697d40024233ed4001e7c780800140d8230001e08381950000c480549bc1dc00d008014d500a2e4822e05be300018080006b0350a08038543610019c066fa800840f789003ea0390240102,
  0x8036230110a0801808007db001e30803e0a2e54002a080060d004ee0801c08002410401288050062138006c080ce7b0001d0807208003359dc504808208018a70de2b880440801e2507d8c08018023c90003cdbb368006008041bf01e48880309b523800160800d8701154480660801e1309198080f80800649c9167084560880540018034cb4001e05eaf800360801933000c5c800a122da8009c08076c30006c0808608006530903d48016247728003c478dd000720a7926300000c8062060998013274fd8c001e085e901000058807c294bd0002608002bd13360c8066037268005a1d9d44001c0801b6b00963c8012080079f019cc8800c08092210011d0800c484698001208011a12e9f8c806608023b10c313880d207b2f401a40817711001f4480de0808105009ea0834208ba7c01aa083cd6f00004880440803109036e80801c0878e800c8db1d980036,
  0xac830c00261da3e8009a081dfd10003548020178dcc0112591ae000200800e27009920805808e4700018180000d197340c060085437d00030080022c2bbc0066060790002808496000380802e1f001f708010080070907047080180800175080025f081721000636d5cc005a0800a67012420812808007d3001c708250080233500cc9080ce03af24000a08017ff04a340800208001c143b5fc801c25dc34000e02f7c80016080189d00123c80922da2f8004008019a904d0b8801208002d700bb2c848e08008f900375880dc080015d15e5e0800208043a5012afc803a0802b6f000888802c08002c501baf080661c3bac002408017f3004e34802a081848d001688801208001a50b0374802a08009e3005030800a080521f00acec80a808000d301d394800e0469300036ae94040028069d4400847ad0b400b41442040282080178d0960c083e407bd38000c08004690eb3208180,
  0x8015830cb99480a83de54c001a063c0801b4080060d0b1b70805408044ad00f64880240801b470549c080840794580042193344005408d474300005480120800265049728806c05e17000606c3f30000602da8c0048080bcf30053f48026085936f00002880120800f4306b794801608010390a1658803e080bd190005a481320af29800160cb82c002c08006ad00c41c81780379ec019a0800ed1005b908046080760301020c805c08727e7000044801c027204005a08390dd0001e08048080835d000450801a0883933000094800c0fef24000a080002f0800095224d91007a311354007603615000660800c2500348c806caf970401da08d1ed500001883440803139060c70800c11a158001c08000e907e720800c080042d00ed18807a08065a100088c8012034690000c10a34800220807e01001a648036080aa4d0021d8800c124650001a080611b0048bc806c081e03b0000948340,
  0x699a8c005a08005ad0079b0805008021590008b0805808000d3029760801a080cf61001204800c080aaab00d87c801656a3a8008c0803bd100bed0803010f8b0008e242f94016a0800dbd134ec082e008028bb006180803c033e28005a081033700047480a80800d2b00e7e481920800049543120822e08001a51679048014b8911400600856a9d00005c8042081f5b5000118801e08009890086ec806c0801a35003cc4800c06ba94003a03c588002c2914a0001e08000b57ddd84804608003a9d8c648802608118a90018c4801608156050004e0800c169f38006808006cd002f68800408002dd0a4250815208007bb00260c8154080396b00b0f4801208005bf0c1080807a080351d00105480361f4860000645fd940214080043f017d6c80200811213000de4801272e968000608002dd03f35c800408011ef04f38c8026080008301e4d8802a11c41c017a16dd2000040800f471eb7d88248072a480016,
  0x35cf64002c0801b47013b7c802208003a1038c88801433ed5000700478b0003c069ac8000c100001f78d080804e028884000e08032d1000718801008000670ee18881f402a44000ae0803b5300e2dc804e31497800160801537004e9c80080800883021db48094d675a4012237d66002640b27680196081023d00027c8218149b4c000a139fc800861cce5c004c0231240060080013910e12c80080e24e4000a080a5d30002a0804a01cae40034080033508007cd004b2500120606c0016a04e8740010080263f00263480184af07c00300818b930000e48138080037300ec64802c205054000c04eb240030080da09002d1c807c080008308001751dd90d01a0208ae4002e0b7a08015e0803b23017974805e2ee8d0002033b030049e2e5df4004e7c4188001c0310e0000c08000970800175057cd900620801549005eac8010,
  0x905c8007e9a11640088051abc0024080008b08000bf0b64cd004e08001a308001fd0476b9002a037b54000208115a9003640801e080486d00089c80b20c10200036080157d00cffc8074080004f036844803004b5540052c98628002a7290e4004808019a300177c801a080161b01e9b0800c03c098009c081c045001f6080fa099aec016208002ab337518806014f1a80086281f0c068820accc0008083883900040480300805d19001a2c804e18bfc0000c7951a80046080042d00378c802c2daa5c0064053bbc00620daed8000ace58cc0032080c8ef0003408006080034701243c80240803b4500073c804e281e10001cd06a88000808027950bedc88034080004310000c50479a1000c028ba8009203a41400060800b23044738804e0800db70e650c80421f1a6800541c92d0002e07d364005a081037f000180804a08006d920eba4801c,
  0x80004906e240811808001610bac908050080031d21abd0801605ed1c00020a91c0005a0c56671000004800c0815349000dc4800a08001190125a0805a0803a2b050f4c80ba08051f7003048802a032664007e4bb4480104080032905f0e080be1c88f4008408019fd08262c828a06f65800463d5144019e080010172468080da01d41400c6080220f00884082268c2ddc002609e5cb30000088034080033b0b70c08012786f24003e0800cc71007208030080e25b000bc080244054d80036023d1c0040c5163c0006080009508000e5413401001408002ab6f5768801e0804fbb0184c480c488862400a42cf9cc0064080406700311481467d8438029202262c005a080008301dca080740617c800160c35dc0002082538006a08039dd0065dc805c0800d4f082424807c07d0c4001208004b112d1a08042080aa95008f4c81b23ba328024c084e7150000a081ec,
  0x80091d2afd2880cc0224e000b208014bd21453c800812e864006608028bd01cba0806a08019b124b03483240390fc02940800c112bea748060135dd400240f2b74000808166db000374806c0807ebb00157c801e0811641001270800a083edd10001a4801e7ace2001580804cf300095080ee0809e230037a480123a02f0002c4af198001008000533578e8809608002b318be74803e050890008a2008dc001e08000d31246c0805e08002699e5dc4804a0800d014241b0805208055e7000b04804e08002e300df508056081345d0001dc80100803209001c5c806e09a268005a0227540082024bd0001e05efec002c0800b292653b4801e022d0002d60805dad00238c8292080169f005d308068080025100ce20802e080060d00744c8200a52ef400c00804243052144803c0801fe100439c802808004250071f4808a08118cf00106880683a8e980012080360700bcb4803a02ea400080,
  0xb3c2c018a0802ce3080a00816e0800b8d2b983c83fc080109d02817c805008006796c78348030080044f08005ad0071450024076154001e0800259080043f015a290072080025173e98c800408006550201cc800208003ad0692488004080723b003210800208005570166fc802a08038cf03c8c8801064af88002c0806a7b000260804e0802ed3001504800409c00c002603d3d0001c080014b0acb4880260800107487fdc802201efd8000c041bb000e4086a0c90000a88098751dc800d828c288026e0803b59010b24844c02e13c000c15790400240802a13005014802208005573af35080780800a57007020802c02b50800a0080093500496880502a21e800960ca57c005e08003f11ad0c0800c2030b800420742d4005a081227b0004b080260be6545000004807208041f300b84080e208025d900633c806008002c5080044900ab3d007208049d301726880ea08000f10e63f4802a377b5000c208c155900001c811a,
  0x800bf51508bc802208146650000d8805a0809b510007748042080007f080042502307102880802717014a608048034a7000300801b0518d7708008080044f01f220805803fa50002c0810ca3002c18800c0626c0000408000c5080011b111889004a390af4001011f0ac0032065020000a2f289c0042022db8003608004a3d0f55480788c0a24004814eca4002c02c67401cc06a6a4000e1c3a3000a007557000500804fdb0006b081742a32a802d007154800964015dc01240804fa500575480840800db7004d64805007f9ac00ae08007b5368a10814e03d5fc002019150c00400805d170130d48048080aa17002cc4803c02bee4000e08017ff012fb0802e08004c70042cc803c0800a67031524804808048cd000d8c8042080026908004d50086b9002a080940100191480a20802c93002550802031fa90004608014d5000f9c809208000b3bb0940801e08000950a85d48078,
  0x27a7e8000808030a3045128800408000494d78a08042a5fb7c000e080374f005480804e080c51b0005e482e008013d928b0fc80140c5d36100000480420beb98007c080183b000a8082c05e750001ba080052f019ddc801e080083f00b6708056052abc006608000e51c913880c02cfc48002848e5c8002c080ee8100047080420802f290058c48010080166f008ebc806e0801d2108705080040801b410251888122164494001c05b38c001e09af50003c080063d05b3f88084065190017608002830265cc807c0802821004ee480320800d13152558808208254e90005c4827205be40011202de7c00241d229c00aa080ba2b000400801008003fd005ca080180805e21001650804a5da2c4004c0800805011acc802c01b994002407f9c400420804613002f6080b40800061475e3881024e28e4017e0802c9f0013988146080b4dd0083cc80340e09c400f81f2b240054,
  0x800053092a188044116e600060080046900bba080900254c000b803c03001d609f70c00160802911039d38801e080033503dd0480240804ad500189c801408019ed014dd480de081c2010009d080888817000072080078b03ae2481380375fc01b807651400d2080240500ad1880fa0803ed702040c80ae0804d290130c880fe0800871068dd4802402c5340010080dbcd00039c801808003dfdacfc480320eea30000c260b88003c08001a3035d4080a20800043055a5c80ee180000708000676fefa1002a020cac0026051e000022041d6c0024080483d008bec816259e170031275fbac01da08029bf0817c8806c46f800003e080035b00616480420ca300004808003a122285080880801eef00342080d4080195100200880b4080068300f410805808051970056a0804a4d43a400060800bb9255500811a0801c8d0117ec807c73344c003008003cb01f77c800208000830df2d0801c,
  0x8156770014a0803e05e5140420601d9c04b0080787700fd6c8042080138b001b40803a5d471c001208001c9080069d00bdd90072080007f08000e502052d00300829e990001448002080080f4f85e080048243280038bfaf58002e24a464005008033fd00170c808e033ab0001a081f29b00089c802414cb240024c6a1ec0036081016b0003e080100b6580002c0800fb3007b8880401e1e48001e3f4c2c00b4c977ac005a849570006008019b5016ef0804e0a33d400c60800f670b1cd880180801a69002ec8805a08007ed244c7481260f7ed800f63107dc00ba080089b004b788020d6cc28005a26542c001c08157670012fc803c080326b020b5c80d45e051c01960988e0025a084dd1d00017c835e0805219001a70801e76b66c00080bf02c003608006bb1f0348801e080039708004cd0067c5000408003b3287c348006080b8eb000198803210808c002e,
  0x8078590038588024082392d000d508014080b37d00b228800608015490f90ec80720800cb9055a188024080112d44cb90800408106c7001398801e03aca40006044ca00036080008b1f2bdc801e247d2800741b2290003c08001f308ebe8802266366c001204f1d00008081b11f000e60804e785e3400dc080474b01a3ac813a7af79805560800e4b0372fc82a00a602c00267e51a0002208119cb0000e480080251840034080b8af0001ec800808006a19041ec801e0d1a380054c7c190003a07482c001e95b7400012035fac00085bccf400240817ef9000a7c80362b33e800045baf70001a293884000c22ee6c0018080002b346e4c80602a704c0040070a34000e08055b7000458804808002e32b860880280819dab001e788084b28ed000305f5d70004a0503bc001e09a6c89000020805408151190001a880ac,
  0x8885a3000024812c08012c100723c80983a8dc4003c6ca78c001208006a101ace08004121f080026080383301f66c809608003550b64e0802a0800f1700b1d4802a081e5950000e8802e6133d4035c0802605001e8c839008026590026bc80b228a82000ea020a3c005a08001b700c108804e080068506fc54806c083b76100021c8026080495501188880c408069b5002c708044080124100b2b8802ebf3544001e0800ce319ecf080c221d78c000609a8c5d000020801808151a900205080660970e4001e080048b0033388054080013708002650bccc1000425cc38008c0866e0000c02ccd800100801445003c7881f24ff5e400780802ba5011e44864a0cf10000100800071211da08036141b340002080151f007fd0802a0801d4100b51c801208000b308001b1025c89000408002f500db30801e0453b4000e0800abd146f388004080546d01ee70802a2253b4013e08508df000240810408006530a02688010,
  0x804291033bf4806e081de510011c080c40803dab04837880da13c88c011201eea000600e5b6000020800e6b00431c813008018350b93f4808a024738001422f780004e14e36c00b8080091db2d1b4809c0800757002f1c802617a050035eb18eec01266df638005a99f4a4001401fe1c0060080f863000f64803a0802e970790f880140813ba30001708016080569b00ddf4800e080f5f9000a58806cc9661000600800ec300d8508064082aea70005e8804207a84403020801b6b003880801e08024b50313f4800409f60c002408195850007ec80560b2688000c10931001de0819e89001eb4827e06269801aea4f2d4001e0d42e0002a0800fa100d85480020800209080038b008be90066082bec50003dc8010080188f19e114807808114bb000a8c80da080281f002258800c0b8a6000040800e1d001fc880380803b3903dfb8804003a518004e1ed0a40024,
  0x80078b026f58816401a7200102080189d00191c8006080061f2d97d0800ac5771400d80800053356d6c8032080185517f5e8804008025d900b9b881980c6ac8001e0802c8700a9bc807a08028ed09a5e8803c11c6900036026bfc00b80800c410019a480e60807027000388801024b9e8001403056001bc04d34802d0aa4968005869eda80018080006104f27880184d404800560803ffd000904800a1f18f8001808ba0a10000488024080008308001330264010024080de290036d882240800d1301fcd0828008002a10056108092029f8c00122be7b800702b96f8001a04df44001c31809c008c73129400160803d37002508802a1550dc0012080860f000960805002eb8000403d4d0000120803001005214805a01b7c803e60800373a99f0c807008004a93e54c48032025bf800423b407c0042113e7000600234b0009a,
  0xb2dee8006402e56000debf3814018608306a90000d882540801c2b075cb0805808001af94a40080927868a401a40c909400041ba8240014079ef400520800a85015540802008002e776088080100805da30218a0803e08052730003ac801e0a55c80124133aa0006e16471c00584b1734004a08002690259c080060804fd9010cfc8004080058f00285c80420803afd01e1688018048d3800c2080285d017f2c82fa0800e5903bb00803a23c58c0002080008901f1a8805808064ab0019f8800c026ac0006c080213513618881b2080672700045480e20f9b40000c08003550f32288014080bcf3000c80800a043fbc00360800dcd097500801e28d5bc000608009c70417a8803e08021af0006ec80a0080008302daa480980255dc004e0801945007a50820e057fb4005039de14002a8148e000b820523000f60800f17004ca481b81de37c00d6,
  0x8001a30d5f70800c38a89801560877d1f0000d48114059a74014e08016db0026288236080906d004a2480341d0afc00840414e40006080009d0e11e0803c0800773953e68802a027fe4002601da88009008006df3807c8805408db83300004080160cdadc017c0878b3300017c80ae075740011808021e50023108006ab435c007a08c110002408004a300e1f8809a084f495000054803c019ee400841216a400a80354fc005a0800b292279d0803809f9e000240da978002e038e8c00300f0fe400500d17bc0016220a1000c6080dde70046a480740800cb30081bc82101e662c021c8b1704015402b914007e08000e301c9e08042256fec0030b8b894004402b0fc0058080e3690000fc801808049e70003b4800209503000544a5838005408777bf000040808233c72c001a0444380090,
  0x8000e90800151069ab1001a08157e5001d548012b571580016082459b0010bc802c0c9c6ff00000480402d069c0024080091d0d304480a2080036d0047b8803e21a39401ae1552b000380804b49001b2080f4080006d0263288368080013911bc888012080134900907c801208008bd0dbce080180800295046bd0800408009fd008ce880b004e428006a08049b500030c803cd2198c00aa01c8b800662d03f4003408189a1000fe4801229e65000666f1dac001208001f70baba0803c08001df08004fd01216902b85cffb800a2080114500387c807a0802501071500800609040f900004c802a0802d9d00b860801609dd9400500802149004f94803c053794003408001850dd82c80862538b8004854bc080046080024104e354801820dabc012608002591d0cd080980800e71003020803c081aa5b0004d880220c221400420800f6b06c2a080da080059f004b9481a8080028d04f0148014080030103adfc8012,
  0x805a13008c20800a08047fb01f26c809606bfa0002408014a1074cb8808662a20c001c0811fa500030c800c14b4c4002017593c00220faae8000c08001af020760825a59d95c00d2122a3806c008312e900084880c60803cdd000fac8046080116901c350800e32734c00060801d6313d228802408047e100d940803a08016a9032e14800c187d1c0030177c8400260800b7b025648802208035dd00ec4c801208597b900006080060804e1900653480240800577016e2480140807c3700c7ac8004080618b00996c8020374f9c0016080298f043e30800c090785700001880f00805ebb0049f8807e083d7b90000b4800c08ac2400c604a8f800a40daff0002e0800cb371262c8518082c84023808000d3080015d02dc0d00020810e47000a9080180829a000040e1b880020585cf8000402d51000240803d8501066880262c5eec011e080023301878081c408007d3036da88094,
  0x80fd990031c8800c05e86004f2081d143000384803c0801d210062ac803e0910d80028713058003208007b5001dbc802a08006c57163c080880800097035bb0801413d378009408000ad0800265027de1000c0808909000d988008080023b00f088805215bdb400320866475000050805a208244001e25b5c00012080c2ff0004e480040853563000054802a24c5400014080037301be3880d2083966d000224801c03111c00a2d10c8800442ed2100048115de0003c52cbe80024a344e00064080cdd900106880fe33a21c0198108f5c0048082f8150000ac805a07b02803a8080348b00179880c61088cc0066080050b1778c08004080c94100334880788b2c78007e0800a1f0084e4808a0800be900cee8800608000c704b354803009ce8d100000c80325b8b380060136888006406ab600084285168001e088a23500003c800e0806a4b0023808030,
  0x8006470e090c80361d464000a8080cbd7000250803a080582b004efc807a97199800124732f40028087a2f700003c800208004550801708006267b0c000c0806dc10015f48030080811900023c81300818ca10024fc800c080052f033b6480385bc3f400300811c3b000994802a08003b3031330808a07e6ac002a0b4208003c08000b50c2bf0801c2af078002c021a00000601c93c004008b4b4100002480421bb79000187719c0001a5b5c14009008034f1017b3487c20800125080017f06d239002808088a5000c18803c0800abd1638608084080141b026fe8802008022a3000958800608023f9008ca48016080743f0005a0807a0801aa7016fb48034086f50500017480080332a4000a0801c2d02bda0800819ba90002808002f53528c080300800cc7021ae0805c0804b7700e128807809eb88006c0804d9500a6a0816c080183b000b8880120802e57008a8480e00804229001534806a0803b81027c90800c,
  0x5d82c0004080e7890007a480380836a0900026c800407bd44008a034650004e08020a10227f4824232b4b0008808007790053a0801208054fd004cd4802a94b88800083cc6680012080058f927df4807008004d504ca34806208007e1002530801e03857c00480816e73002ce4818408001074fd1fc806208009a30068c8800a2825ac007208010910e7840804808014cb057b1080ce46c27402100800be1002dc4829a08184310001c0806c083c68002e0812dcf000ccc81e0080062f77523c80982027cc0094082641f00009c8048081618f00012c8012080468101794080321499ec0016a0a91000180800c0b009300805426452800488b8eb8003233214c00b208000f1019e008054080ecf30052388008080002f7a89d88004cfd2c0006208012790021f4808408001b708005150090bd0030326d9400b20801609006bd0805408048a100f5b8861e0801ee3013d94803e4ac4100012,
  0x100000b0800049647201400639ec9c0010081b4d30004a48078080220f000eac80688debfc0010a39f74006c0800ce51e1c2c802a080062b0050e8808656105c040c08002ab066a2c80148091a400720f96980024081bfd100049081e6080047f084ea481c240e700005a05ec0400400a57ab300000c800e081c001000130800608378fd00038c800409a9bc0018793494001e02ba10000c3a90c800422ce674000c0802e85019524805a0807ced00cb5880bc080026908008050079910028080001108000256aa401003c08000c10ca0f8809808009e3024ff8803c081082300022080ee080022d00cb3480d208001f301da608122100004f6c7b2c8142020bc8023a3d19c4024c0803c9700d7dc8068080f5db0001c480303a5c1c00e411d6f400300801051008a4c802e08008713da3288078a3fde8004205bc5c000e02135800d808008271af428800c83de80002a080398b0199548024,
  0x86e3a4000e0800101069e788040080085d03235880fc0800d0f079ef0806206001c0090080010705bd3c83d608000c7096de080c611d27c0006080332b072348809c0800a7b007a7080140a49923000008802208029a100240c806808e71400a80fed4400fa404430002c0800fef5d0f2880180b9738007203cc7400280802e2d00234c802a0800b5106b1008032265b04004013b444003625659000da0804c7303855480de08009f70500c081900801a890615608020080f6000280b925000140804d810003388004080e17f000ae0805c08000a702a6e880fa080504503a14c801205b2f0003808003f100542085440800dff006828810e08002b300c144800272f818006a0800c250d7424802616c898006a0800acf018384808a133f50004801a6a0001e424a7c001208042cb00048080080338b0005a0806da500076c805a0427e8007c0e7ab00008,
  0x8023d50013b0801208010f1002a9c801e1395f0007e0800e5d0094bc800e08056ff001808803646d7f4000c08001d30407ec8064080033500b1b4806c04854c00140804e8500573480461b9f6003000838f510001e0831a0a33c4000a9807a8006c080006b0474c080242ba898001408007cf0043f08046080559703135c80320674e0004c3c6be8006e42a63c00360810c8d00340080040810061002da880380800287027f588018380e880028083aa170005e8802a02d2dc00500be0231000004805a16dc6000ba03848c011802270401ce0871635000060800810000890b5f908030043db000180800be1402e808024330f98003406171004e20810f61002b8480300ba7b400040809af700084c806e056a280006091d7400060235d0001c0802719009e88800c03e8200012093342300002480440996813000014803c33962c00dc,
  0x5034c0062d66d2000a8080089f0b71f0805a0c7da4000c081fec002802ce5c0170068a5c000a080028100f600800c06ce58001409d1c00054080136d002a88803c08579dd0002e0804e0892d7100004c82640800a4901ef9480b811364c0200817fcc010c0804243055ca480240802c0900411c81dc08016c30f7b5c801205c4700016080028d490aac803e0474e8003006f74800d20b2ebc003621227800880800371099e5880200291c8001c080015113f83080480803d330347a08032417a54004e0802b310627a0801c080263b00c5b8805409b5800050c487a0008203ee1400a2080a09d004c9880623ae76400d008067ab022164820c0800bdd0067e4825c030e04000c027894002a281058007405527001ce0810d35001ff480340801ebb007884803801cc1c00402459ac01ac91d4bc000a,
  0x8007c9010684802817e80c009208568800120822ae9000674800c6b30140004023634004a08015490128608060082e723000920804e210b5c00160813ba90001c8807409003e1000050801e2a64940004080273702b29c8012081b2a500163882f4ac78e000660814731000474802c028aa400900819ee5000124802a1fa4c8002a08079f30182fc8058080689f002094803c0800107080016701d6650066783cc0005a050c0400083131fc007206e4280028029628001a045efc007811b8f402bc07362c030c3e7ccc0002080014b113d50801609f9bd300000c809008009d900e784802001f3c4000caf943c0048080187100542c802e08002c50fac8080260803a030087d48006080d8cd0034d8802207bf240032080040900608080cc0801fa50054f8808406a1200022cf5c1c00021800013150f6880ae081509100081480ee08000e5d9b7e0801e,
  0x1bbc40030040a1c000808052a50146cc801e921d28002808000e9158ad8800c0833e5100066080960805003018fe4806608021c700a7888078103a58002408000c10f20d0801e080334701e3fc801208000530f2610802408277b50001c8804a02d0f4007cc222cc00843eace4004403a42c00dc08051a10014ac813e7f5828021e080016f0169ac806a0f68b800a408001af0102e0802a130d8c01f09680ac02d208012290019e88010180378002004751800161b621c001e08040b1004200800808000b50f7850804e02ab4400c4080103900bdfc80ba08006c501cf98800c7893c00002457ea4003010019c0012080002f08001192e4439002a0805f40012080066508006850026c1019c08000c50f3ca88198080480b04ae988020110c680012094a62b000014803637bb68007608006df02c2ec80c6080001f080003d24225103380808db50099a0821a01b2340020,
  0x801f99000c2880ca08034f1000ce480803b538400040800133080025906441d0044080004f08002390ce465002208011630481e080320f12dc000402e6740006080032900a09880140800949019e80809c0800ac1003098801608000ad080050902553d0014328244007e0803551014dc88036080121d002f54801c0999e4008c16e6bc01620801f7515cf5883f60800095080017b04a80d04060800fe90571808054293ec80006080efb300020480aa0800067027f68800c080032901702080040807bb3000ee880080800b1127d978806a14ec7400060801877173d188038080090500de5880ac080283f0508e0803c7b8bc80048042078003861023800400800d8102a9d88042080094f08b16480900801d5d009e7c800e0802c5900cf9880540800cc766bcc0800c0461080078080d6a5007528800a5871240074080025724f554802203f7f8007408003710531b08210080103f23e7f08060567e90034204ed9c00ae041350008e,
  0x805243000320803a08073810106d4802a08001df01dbc881e20f765403782f411c004607cc68009005dbb80090892fc8000e2660e4005208004554c8e28801a15280400d608415e50000d88024dd199000680930a0007c0a30c8000c306330003216fd3c00040800e1d00c09c8030080017502d53480242104d40126085af83000150809608009ef106e24802419428c001408011c52ff02480180c0d3400881967dc003208001750f1c108006087934500002c80460800a3900d6f880180816789001128803602de3400c0043df400a8080092b01326c807492dd0c0006351658003c081888300010080285bb33000381c3cc0003a095ab5b00000c8084081293b0030848612080a6f7004e608032080240b02e15c8024268a2c000408102290051e480320801733002df8803c028d90005e5f0d3c00680807c1900250c807e,
  0x81b9fb000a4884ea0802d65001824822408000c1080059501d715002e08000ad0364b080180800aed032b20801a08001b1364fcc801008008e100819c806e252d3000220297b400620a3498002a068d74001e03f988005a0334c4009c42679c001c080052f1d9cac80480803dcf02a684803208001c10607c080b808006c5006930803c080a13500487880080375980118028db800742af65003580802eeb00108080a452e7a8001608000d308002d701cc1500500c5abc00b408001a500f8d480702dd17c0026083eb870000c8801c0803f7d04ed20804808010fd002a3080300802905005c10800608458a10003cc800e023b7801f80fe42800340800d791ae290805a0800233024e0480066e1270001401d49800660819b6b00016c801e08005270f2740807803a690003008006cd114310801e080044301ad74808e0804a0f0006d88026080399b02e2ac80041c998c007e08047e1015c488014,
  0x15a3bc03720803e41000738800e0800ed1045bbc8046080a9430003f0803808047a500674080062a4324001c082888b00006c80420801cf902e5d880180801faf06a8a880b40cb220005c04b2f802760800827074644814201bd3800080a81d80036343cfc00460803d430136b0800e08a47110000a4804606328800480800089080016702e7e9000808044d7007298804608018df1dbc5c80140422cc001001cb0c011c0800af300c04c820e08000470800067037bc1006e922b04018a4a85f0009c341e38003824335801421b0144001a68eff00016080006d11da14808a080024b88edb0836608051110396e48054aae02c00260801675033ef0801e0800f4f008e94802a08043330017e080424033ac00460802e0300a950804208051e30007a480120844ebb0000a88014080024101f300806008008bf0070c080062299040058080043f005ed4802a08050830028b080a4080de6d0001e88090,
  0x8000e90676108046028104001e080a1e3001d88800e3cbf4400760805107001bc080ec08ac83d000088805a0800f53031c8481744ed7d401600802ba50033fc802601c840000c0800ffb4c56e8803c0204d000480812eb10002e081f20800a6107724c803a0802c2f0153d88078051b58003c080006108001fd0f5461004808008691f11f0800c0804ce1000498807e0baedc0002080148d1c4e78806408007370d56f08222080634020c08b5dc007e0712a8000408019930fe0d0808008002950086b080461b9edc006e1800005a00438801c081eef9000930803c0800d1f00d6c8800c0800dd5018060804a05b3e4002e0805d5500cd5080c858e26000480800d0f001330810c082c48b00016882ba65ea24002a21e7b0003a45dfd4005017e65400360f9350001e080010f013f7c80100801cc900ad4c80020801723025a3080b204c05c00540803b2d01731c801208153af0010e08192,
  0x8007d3bdddd0800e08028310450948052080185505a870800c081cbd90007688006a8b01c00020ee2c8006c080050917aaf0801e3f298c022608083ed0005b8823c0801591001090804e08007cf04401480060801cb5004978806408000ad17cb808132092812500003c80c075f1bc00440d63940004080ca8d007b9c800eaec0100046bb2ffc0056080048b07c11880c60800107080039702ed1500ac084a6030001448144080038f00482480d8080136d0352ec803029bc2c003e1dabc0004008539c50000c0804a08001af01d66c805a1b79d80052075054031a0802851001420800601e87400ae0801eef0040a8819002743800420803feb016adc800808008531a5d3c805ad56c10000a15d7c4001403d78c002a12ae40005a087c32500011c814808003df009f5480f60801a030320d080c00c11100108080031d029100812008044ad0018c081ac080085105dbd880fa0802ba3008a0c8032,
  0x855cc300003c8096754590000e9011ec004e0355d802c4080017508006d301045100222ada940008080298f01afec802802cf1c00300800aab9ee83c808418f51c01040863b290000d480d802752c000a1e6fd8000c0801d39054240801808001bb072450802608008dd001b3480c001a65400a6354378004803d6c80020563e1803a0080062b351258801e8a37bc0042080015d015558802a06f48c00080800a9907250c807c08051a3022d04805a1236480002080d8290068bc802214a6f0005a16203c0306080048b006a50819808001df01b4e0804a0800061080008b032f85000608000c5025940802a3d518400164acc40006e1a2b2c005402cf2c00360803df30053b080fc080f9b90060c8806c02c80000be3ffeac01f208004cf0041a08012d400c4001e087f91b0000c080f2080012508001a50bd2cd00666836500042033c94002e,
  0x8006ad01cf5c803e083857500009880168047d4001808000fb08003b302b7f5002c081825d001154801c08b13e90000b4802a8dd39800480801fa5001db88030080317300067880300783480002080023b080067f00772d00a00802665003b1c80025c6210015c0804d8d01850881420dac4c01b619d7a8008c080683f0026f08012080303b031aec81080801c8d03ef5c80280b9fc40210081570300023481920a303800060800115135aec8020cffb24000c08026c3036c3480360804c07000908804608001372085cc8128080565d02642c804628db50002c0a05fb500000880341f0ef000c20895b7f00005c802216a388003c39b2b001888ed5a000820800ceb4c197c813a99c3f8012648fd2400a2341d68032208dbdff000054801e95ede80024080021d69f9f080028191c4001e06b530003a1cce3c01880394cc00a808001af01091c806a080b131003d988006,
  0x802795001cec81a00805209004e64807e5f924800460802fed00fa4480120814c8007e03f90c01040801a050085dc84b008019b5006ddc80360a42ae9000008800a43eda40030081280b00021c80180800a633b62a480320804025049ee0804c0800ab5268518800c0800427010fb0803808219e30001c080280877b000360804b25000aec802a08001a30299d08006080021d080044300729d004a0801615007c70805e08002590654cc80660800347031a888012024e340068042a64008a080321d04948080840629180156081108700012483c012728c02ac083c4690001e4806a6d81e0003808026530bb3f0801c08006230042d8800c080023b080074b006ea100180802f750099f08096abdf2c0086d113c8000408040450067b0807e0800773007284801e10b43800360b0394003c18000290a29e4801e074148000608019990888cc800e0376f00016098dfc000650ad98003e08047170165ac801c,
  0x5b7d9400340804de10003848020037abc00460801b7f01f1108008080009d218180802808001bb6805b080a408213850012f885a002243802760807fb5002dc480040800af10019ec800697e288001a0801871006f7c800a080006d080061702ec21000c08053ff0002b880120809b9f000b04804e0806863000a68802006a29800280314e800140801b91004ab0801608021a10698f4801208000b3034f80801e084c36100038480021d0540000c0802dd3002e88807e051af40048852fd400dc06249c016e02368800c21a3d14030002ad3c0046080078d005f288072086b969000024801e0822c15000fd880b4080bfb9002310806e08001b708003f101c0c5009c08eb26d00001481ae08002ab00960080c2080038bbaf1fc803a080cdd30048188014080307d02402080c603bac400941df49c002ab2d748002c0267800018080871d0045508022080016704aafc8008080050b0800679002c9d0028080017f01692c8084,
  0x8002391c2150801808049690006c0801e4232ac000c9d3ecc003008000f12031e480de080128f1d1990804a080134f006c7c80700800a6100425480de0d19a0008a0ec70c00c6080187d001980837a0828a1d00007481086ae5ec01d408009e39ad864806c27047c004c085489300006c8054dbe39400060801625000cf0801e575484008608092a1001e0880ac08003a130903080183271e00012096cc87000024802028f03400720a23f8009a057ad4005c8de7340006397a60004608011e70015cc80b408012cd0b17ec800c072bf4003e02aa78005459f570028008003d1016b9081b84bf10001b0cede20005e086d78d0000fc8090080033d01389c800608044db001a58809e068aa4001e0f1dc00034233208001a0800a3900161c80b208001a3019740807a0857c4d000104813e080f269000610811e9c2934004e08007cf411408801a,
  0x813931002010801a0800779373c5480700805cc900434481bc1ba08c0030371c7c00480734dc000e08007f7004ce880480800a7f0086d880180214d8001c0805563000420802a9c3324001a08000ef08000fb061239003c10002510aece0801e0802fb3000f8c80366eb1c800300803a03004d18804e4d966c00480803c6b0059fc80840806e8100f14c8058080175d13c8b4800c083a66100063c803608001cd016b30801e08021dd006174807437cfac00ae055750017408000e5ab4d988052c8ecec06681c18f4001c0881b350000b4801e0800463538c2080a2082beef000054800c08132af000954806e08009d9022dc880040800133010920802a18000077adfb4806c0803457004d7c8068089bdc000a0800821016ef0804808007370024c0800e0868e1f000134800608013f900465880d89215a8003c08008f5007d5080e808011c500f2a080140800dcd001b98801218d5bc00a203d390000a0801faf00777c8006,
  0x130c9c005a48f4e8007c084c77b0003f080020484f400360801e950775408012bd530c00709c558c01e80bcda35000004821c080ac4f0011cc8138105f5c02400800c9500134c80720b0320001c080003b080039713bdf9005a0802405021fe48048084d4dd0000e4801a08001070a627080040800a8101cff880300803a31057c4880500d5848000c08a3a5f000070801c0800a75002e98801a0d5cac011e0896880024080028d03e3a080aa080014b08003d102e2d5000c080fe750006dc802e080894d008808800c08009490083408012137f4c001e08000830f6ba080c002a4e0001e5bf64400c608000ad097128819a8fc5cc0048cf461c001603be08001208155dd00030c806c81158400ae13c170056a028044016e0692a00050080011b134680800408042dd0005e88056080142f02df7480360800649003aa0800608036af049bac800608002cf02924880a8248f080004,
  0x802c7700d4d080bc2b979800463cbfc40050080089b00202c800c9376dc0078136e4c008e06ec8800b408dfd7b0000608710080001d1fb800800a08005274a8ecc805408005d500e0dc803c080321501583480ec3e01d4001223c0b00052cc46ec00263ac520000633efcc001e08006f704ed58806a0454d400320802b3d002c60800a093f56b00003c8008758bb400820805cc301cab880c00803c4300403880685e0868003c096d9000128072a400160801db7030720802c080727f0047c88022b9ec7400240800eef002b1480244127940030080c5750073748026d09058008a5b429c000a88f320049e0800071089f1c80320d40800064080726700061881200802359004b48805421513001560a2bf4005a035550000e177ee400ae087984d000058801608044c903a3bc816e08026ad00087080082038a00042,
  0x91cc93000024802c086c8c003c02a7ac000c088e8c008a0e5b38004208010af011fd4801e3d60b800040800fb5123930804808024c501ed2080500810967002bc080b43f2cf8003008215530000e88070080013713c51880320800c2531bdac808209a2900020081962b000110802e0269ac003c08023330b0f648066,
]

theorem S0 : RSFrame.seg 52999833000000 52999833998110 0x410400000114504114001115105144515551115515145145145141155144154145145141545145045105555155555545155555145551555555555555555545555545145155555555555545545555145555545555545155545555155155545515545555155555555545555555545555555555555555545555155555555555555555555555515555155545555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999832991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52999833000000 52999834000000 52999833998110 0x410400000114504114001115105144515551115515145145145141155144154145145141545145045105555155555545155555145551555555555555555545555545145155555555555545545555145555545555545155545555155155545515545555155555555545555555545555555555555555545555155555555555555555555555515555155545555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999833 * 1000000 ≤ n → n < 52999834 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999833000000 52999832991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999833 <= b) (hhi : b < 52999834) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999833 52999834 RSData.cov b hb hlo hhi
