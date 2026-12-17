-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065300
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:29.965758+00:00
-- url     : https://prove2.me/submissions/362f01e5-c4e6-4ec1-aa03-a1c12b349df7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065300. Every even n in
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
  0x80109d01e5f0800455a8f8008a3679a4000208011a10030d080240800c0703621880122a33bc00960800aed0044f8804208003a90330d480360c0ce800180800b654a673881060800f430028ec803c0813b2b00231c801a080029300e1a0801603054c010a2280e000060800557003a9c805a0811f59002f60801e08013d900518c803c0808eb10027d48006080254b0402e0801c4ba188010e0800db70760bc828e0800f5903e3d080e422a26802dc663d5000f857d0000018af2d30008a4a44fc004c0801a7d0061ec8020080b9f9001c848016a7d108001a0835a1d000724801e08016cf002038807e0809509003ca48018080085904f1cc803c08001911603f480460800d690033a880020800a1300292c807608086a500067880065044a4007239aae8001a6ac334004c0800013601b8480080802965000844802a08001bb01c778800a0801675000b7c80620c7a30008808005170059a09614,
  0x6dd94001208b4a1500001880de0800ffd0de33c81021dc6b800860d9e8c009608001c1011b90800a1be1840012080010f1d5a88803208472eb000104801c08021b30b130c801471b4b4002e0803daf044358804a08005d50059448006080017f3730a880880807aed0002588206976334019202c038048615905c001e0ff9500088082384f000240801408000a7080062b0268490036080685d000914802808013c0006080335f078510806e02a67c0010084057100003c802a08014cb32658080f80478100004082b7090003a8803010f69800201de3a800580800cf7003198801a378d3400345816dc005a0801e8901c548825a08290110000d48006080f2a700021880480bb738001e080223105c864801c080078b0038c4812c06fe34007e937e300044c4cbb8007e19408c002231156800bc08008cb1b17f084600e5830000e0806f5300935c8042,
  0x807a4b00e88c805408100a3002784801a08005bfa330a080540800e5d0025e8808a0802a7300bedc82be04ede800600817b0f001bc880281684680092086af7300004c804c080392f00047480260801ec7000d1080280800161024d8080ae08039e5001d7c8014081d771001114800a0675d8000608099170031bc800e080188f001e408084080229d001028803a0853bc001e03eb68002a080061f031c5c838c080f517004604802402d86c011e080fa250002e880140800c91010e10803a1e76bc003c054a5c0006078588003c080004f080010f056881000c08093e500025880720801acf006ad483b60802af10005d88046092bd7300000c8042105798000c5768700020080049d010570807208054f7000a1c801822780c000c0802ed3007b9480cc0800d21735524806a080006d08001af44e21900720ae5ac001a495d00005ed4ed34001e08000f102a01880b60ef54c00400800fd30062f48036080ab0d00207080a2,
  0x800a1f097bd080f4094edcf000018815805d3f800c4081e1ed00021080687974a000f002728001547a22a801e202365400165a53b8007e0a8e68300000c819406982c00b43abf64001e01a1e00016080151f013974800e7b36c800040279f0001e0aa5d4004e1b055800b605611400d821eadc0060080017f010744800416b7bc003608000c5080035b067d2900a8080049303289880de080efdb00044481a608000bf099b9080e41c9018002e083d3c001e080c7750008108036080238f04ee048030364b9c00442012e4005a4e975801e6082996500007c823801abd4002a086bf1b00004880d805557800a20801d63079b84803c1e995400020806b9f0059c8802e0816c37001464807a0812dcd001528801e08009a34b6d1c802408107a1004954800c080d7db0013c4803a0819df900076881a60800ab53db01c8310080269b048bdc8090,
  0x8b12f50000188008080037100b608806c22451000ae03ba2c017206501000d4080037302a908807c418cb0016e7ad59400323efa5000044bb148000e47e1e400060803cd10016a080100804d0f00048080aa080020b080042d029add011e080002f080006d2c0971035c08097250002a88004035370004a04d024000a08002590f1668807888c15800200801c550ef99880660800af113453c801cb54ab403e0063044002e08a21af00001880fc6ce1c0000e3779fc004206d2e00018080253d02d3108036080279b004dcc8006081eeef0000f88028082b06d000738802c08506830000b0801808000e5080023302e0a1001603381c00380800871049b7481ba1979d0000cc07488005a082805700006c80140cbbcc000a080025f026268801a08d781f000014802802277c00da08001255675308016080963100639c80180345b4000e08028070ab59880420807a5901004c8042,
  0x8a5227000060800e02d2d400640d062c000c4a77a403d8081a1401bc08061b5000a5c807a1a913800060bfc5c00280801bf7108984804a0b435800908b0e0801ae751344020a0806917009948802ccacff00030081d9230000d0801e08035a10009bc800c03eb9400a0080058f01d88c80800800e7d0016ac8070080adc300329480bc50874400b408003590753ec80100609e4003c049794003c3086dc003208000e50800335068bd900dc1409d0021808011690593208088080013d012cf0818e08746ef00002c80040806d9300cf5480780eaf54001a081ddbb0000f8808e080550d01b954801408037a30010cc81900c45cc001e08000c104a5388368080035f24426880a0580ab8000808018670012e880042f6280005a708e94003c01fadc00140801af306289480060800c2500352080a809e1db9000010805456b2f8001c080098900a9b0800c,
  0x4474cc0030c8b594016e3cbb0000100b53e000549d246800481456680054080044500cf008036080321d00089480020700300036b76cec009c08032f9009b8c80b2080052904eb58800c041550004e5b014c005a080034700c36080240859ced000138800602a51c00c63fec400186a2183c00e0080118321e4dc81ea08089b30013e081b80801d9f00dd50800c3ce158005e6ee29c00980800617197d8c803a0822c850001c881a6087428d00008c800a03b08800080800283094cb88034571b60001e30f3540032094840000a058674002a0801e4f13a2c880320813c210000c48012032870018aa1d6e40104080267b002194810c08d365500006c80b60800125312fd080180c26800006025624000629dc68010c080013708005a701827100fc0820a55000168810e08001eb00e31c802003e9b400060805c6f002bf08028,
  0x8007b53ed02083f056e6400064080f277002b9880300eba880018199c38001a1f17140028081b36b000954803808b3edb00002c832a91a9e000d8239e70001c08013f900aa58804a0800f290a0cac802408000fb02350c802808006850033248024080018d14412c803c080b01b0002f4809c036d44000208028ed005cb08046080e72f0003b480241cd8bc003c145734006059c3940012076da000300800107748b00803c1598e80036670dc4000e08000ad08000d302aa01004629e67400240801511326c64800608000590800251068a6100480800257007770803c06b688005608007790021dc8006080059f01c360802205792400180768e40042080b37700a9c88038298b0800100800083080079f031129004e08b0e81000024802412234c00c608001c900b2088012080422f03ef94804e0801e01067cf880060c7c5c0012279d38016e01ade40014d97884009c,
  0xa0284009c15e76c00180821157000234802c2a604c00345d0f840186aeb2080030080025f0410588002081d6c001208004a9008c80807e071af4016208000e30f19c0810608000591339a48122081414100055080041c912800d808195d10011588044086ee0f000070802808d8c0b00006080f0185d00001a5cdf040006080051b006f4080160394bc00b40c45fc00082e7bc4001e0810edd000320804e0d62d4005405ce8402140800233138aec82240803a5b016a3c817e082358b00135080960449c4000e6ac67800240815cad000c20807e0801147053854803c45e5340030080402b000ca480e876cf8c0012aab87800601cfd28000e0c7d2c000a080246b015408803253fdbc00180402c400faa2546000b4080028701e91880bc080023b0800409007581000cb6975800423ccbec00a00800d812566a480c2,
  0x91d60100003080a82379000012022c2c001208135610000d880364811dc007a0800fef00204880c408008ad413250800208eba4002a08140330023a8800a08044c90033b48074080009d04a45c8076080014b085bf081580807ea7003560833008001a30800641009281021608006170a39fc802a9f0e00015c1c4498001c051630000c08024a102eed8800c0800eb16b78a0808a08041bd00e7e480800844e8d00008c8064ce106c00a20800a67001740804208002330c7f44800c0801c4f0301ec8026221a8800181efc68001c08004cf0040b08054286f38008c080023908003f5010671005e0808a4900cb04806e08773890000888040080051b06a00882d60c5754007408006d38aeb64807c02cd0c0006080aa17004200808008019312471008030080025f7e31a080f0080067f026d40808a173cec002e0802ee70005d08056080008b080023302777d005408003730564ac83a63c56d0000c08000c106de48808608013f30be4848028,
  0x8000a3080055703cea5012408020ed000924800208002cf005128808a080be9f0009c4802202967001b80800511006a6080a0553260007408013eb0059d8801215fecc002e6b4228000e08018130091cc800408018d701aba4809c082c1bb000084800e0801b4716fb408024080051702cb188130080559700235882c601ed4c0070084488d00006c812c02b65c02160800e17008e68803c2a61500002080e6570071d480360905c0004c0801f1b000ca880d2080020b00b7fc8020080b4f7000364800c086859d00004c801e080210d02b03080a81c9ae0003c0b72f800780a4d28002e35a36c00c2082d27d000508800c080b37d000f4080100800419202560801208004eb272754802408002690dea2c801ab7d90000182b6270002416c8f8005808002dd006ca880680296d8001008dcb5300001880b41f0080017c0269380246080029303604c802a8bf5980016aae92c0096,
  0x80008904477880080c9e38000a0801d750ac41c820c0802135001fac800c892d7400a8089d77100004c80060d692800040800469037470800c314628000e08144350008ec802a02bef8003a0425c4007abe4f6000820d9314000e08011050017008004080a32100019880540807a0500a110808c02124800ee261aec00bc5d996405e2046660004c0897fc100007881c4677200000a52a55c0048080125f00129c80180804205003384805a09bb983000018800c080c4a500096080500f6a40001e0411a4005808003550800755006115003208363f1000310800c08df1f3000028804e080089f38df2c804003ca44001208014590326b880360acac4001808029bf002ff48002082ad3300057880965f5c1c003408015652e42ec8008095bdc003a08077e9001560803608002ab00e55c803c79c68c006c081c5790001a48188080246b00f404806408003590442a480ec,
  0x80771b00ff3c800208075bb0012288048080107b001ac880a808025f70056f88010080612d01315881320801a2f00735c8086080161b000bd88298c22b1801be194e640004030cfc00320800251080065b0070f1035abb0bac003604c970005e080ddfb00036c802001b094004808006a31f1114805208006ad1d2ec0806205f26400340b2ddc002c080064d0095d480223ac0080044106850001608002093246cc801e0ab708002408f94000200804831002800800a331a94002a6fe5680006498eac00020800a130b489880a808001f30fb708800c080af7f001360803a08001010bde1c80900911c4007869f4bc001208001c16576d8801808019ab006948802c08003a9017fb0837018fe100002080dfab00143c800a453be8002a0ac2f1b00000c804809a58b300000c8030960264036c0805dfd0010748138136f8c009808003d701c0c4802a080038f0e72d88010,
  0x800139080015100f101000a08005d501379480482ed16c002608012af0030108084115708013eaa939c024608001f7049000824a080db8f00012c80b437a6f4004a08006c504f310803c0f1a48001838d1a80004080563900bdc0803c0800259009648801a0809133000bd4807e080228700617883780802e1f0b5fe8801008003010058f8805061188800160808e75004ca4804e6032a0001e080136d07602c800e723c280082080004f16d36480066f8bf8001808003d70efc288002c46dec002e0809b170013388068081832f000718801208007bb085fdc809c0806ca100065c837e08001cd19ef808028030c90002a0801fe10035dc80140800257bed21c8040080ce6500017480660806dcf00061880081f29c800ac0800089483000820c080298301a378821a0af0ec0024a10cc4002008b8585000014805e102d500008080046301172080340249a8003c4603800126080013901f854800c,
  0x261cc000818136400ca3755b80120080013908007eb010db9014005d448014a8542fc002840146c001e162e2800200803b710083c8802402e540008e034f5c030e0a3add50000088042080e61b000fdc801c080c23f00039c8042080005308001a304ad490050080006b4092e8805e080110b037f2c81a4027bc40048080161b04aa9c800208006ad00ab708094033798001877f028002c431260003c29018800340800137026e80802c0b8958002e0818d7500056480082f55740342080f2b3001498808a126b14036a080078d00c4b080260f830c000613ae1800520a1d240012080e8a9000150800c080002b068808803c08007cf002b2080360802077006bf480560955b1900002880ac5d7bf001aa080092500cec4801e08025ab01d0a080020801e0b0089e480d2081f9630001b8803acd5c3c001e08021e90026288036080637f009294801a0808a230002788054,
  0x22040007e3ff43c000a027690041a05475c0038095673100001480966b012000460800359063204802a08003fb03018080260800f47001054807c3a96ec012808b24ab000014808208061c90038b8801223bc8c005408028d500d134803e0801d990016a080100818af9000780802c2c91e8003c08006410b7b30804205ede40012a59ff80006080329f02a3a48010371784005a02cda8002c365cb002980800065cf2b208126448d04007a044f6000301274000034022848007808083330037688008081e9110000b8807e080025f6800a4802a0a1c9800ae0801d89045e3c80580800137080022d03d2cd000c084a10700006c8324080f67900456c80d8080263b005acc8092ca6b8800280bce0800d4283e50000c0ff9f80010084b443000078800808039dd01cbf8806608a179100008c805a0580e80018080094f41a218807208629401b4,
  0x167f680034080000d434a90801e030c3c007a01c0a00028080214f00189080421c45ec006807afec002e08045c7001b6080a2da82fc0018080025100f09c8006b5ad6000027fc9f40052b35c08001a5b9b7c003c080107b001cfc802a0811bfd0004288088080642b00058880564f7a14018a08018d7009cd880840814ffb0018608270080462702eec0817003e020000c03ec980040080244d06f6d880d40803ab7006c20801c08000e3080035b06c8e900240830fd100066080240800f0d01b468807a7d421400a008e9ec00200c063df00000480280800fb3246174801e0b7e88000e01e7fc00242e51ac0030080b65f001f2483480804dcf0016b4818408002ef06defc80180a7760f00000c80062800003d3d240c02608048190030048048080b64700337c80160fd42800062a500400740804723000c8c80466bf6b8006e05033c01300ead5c015e,
  0x1af2b0003c081ea1f0004f8804203447c0008080011901aac4802a152890001e08ca8cb00001480e808a56bb0000cc808c0806d3f000fd4800a080014b080064d00c13900602643d8009c080006708000df022501407416bef8005a0732bc0022080031d02e26081520f36d4024a032358035c2be5b0001e0804e91011254804c0801a2d00ff0c801827c60c002a6e3e08001e0c795c00020800b470111b8810207572400160391f8000c08ca60d000090800e2531fc004651e0e800240295200012044ae401e029e8cc008408000a708025c8014089646100010c801808015d70051bc801608005cf012930802612de040016080264b006a68808c021520006402c8f802fc08002d70b2b2082d0080134f0ed700826a0801a2f004504800c08944bf00007c801008475cd0001a4800208000670702d0802ab8d80400100800a8500bf0480180800883016554804a,
  0x800c8910cfac800a0801357002f5880120d05e400180a2c16500000c80503fa064008ad21180002202a2ac00b0080094d00b504807c01aafc00800803d8500047c83be0bb5a8007a080384b0028f4806c8d2c14004008005f301af94818c0c5b5c001208000c50152a08018080061f002f10804808d478b00006080140802e19001628801c363840005605d52c01321059700030049f10009c08002f904a188800c11d50000960801ae301834480f40811b630037a4806008000e508001c102e5cd005416c7ac00320808fe100056080541736d80070080009708004eb05ae8901760800da302a91480f49f6dec019a0807edf00f8308016080811d0021848014080006b02a74c803412b244006008007bb0b32ec81823987b0010c08141290033d882e44556900094045d0800263bc2e4009008005bf00367c802a08058d3001198800a1af19c0054088972b00009c807e,
  0x52cfe000240802a9d00f1f880560800b475b9eec8046080003b08000c7185a6101800685e0003808003d7004ab08094b3c77801bc022e3000bc035ea802ca02c854021c080d5130020cc803008b58c008a0802db50014c88034347c7000420804229051f6c806008057d1000534801a0820659000898803a080e17100020480062ebca8004a4e1e740010080266f03d32c8026080085f0e9308801c080002f08002e73c960100680800853005b308042081bacf0010f4810e17ac5000940717480002080aa5900071c800a02fa300066cfe8d4024c0800827006414845808531e300007c804c080060d0b5f8c801a080322900331080120803bcb00151c801e8b5c7000480800ae701c58080640800be109c1c8800656ecbc001401f50400460812dd3001608803e0816fd9001afc80f609fe5000ca08001190fe5ec801208038cf00e7a881dc13dae000220800c072851bc80140803a870009ac800c,
  0x800355037c1c81c20809413008f4882b008092c300d338803635b6bc0038080011b4b4b7c80603b4e9c002e080022d0397b081bc080199700f888827e2d7264003c0807faf00d51c8024b613ac00340800d8101bc9c801406a57c0016080ed79000a80800c87c2b800902a26e8005c08004c126e49080a00800089063c9080ea0804847043e8480360ce0700018080002f08002bd04b42100080c5d5000a80dd98000840e0df8015c0801b910010c0836a5099040006081304500012080021856b400180816d71002bdc801c01d7840062052fd0005a0878fc019e07bec000ae041854003c08001370b49348130068b2c002a0804c33025f988068081c9c70000b8800c0801bd9056770807608023ef042294809c6bb0a400060840e710001e0801e080015d08004d5015e650014080319105db24801e08001e7008980806c0803f8b000418800a1e54fc002a323ac00030,
  0x800e2f00789c80020801949001018801220ab14002e4e3828001a1f9fdc004e022c8800700809cbf000708803210000530c3adc820a19a20000f6029a940004080dc0d000aec80080345bc002a09f65800100807d8d00b23880ae7aa5c40014080ba7900083c801608048190004f8809c080611b0010e0811c080023b0105f8814a1534cc002808008e904983c801e1dd5e800380801a690092188046080d1b10080ac804ecd0fb0000227ea5c000a02acd8021e08003d100a09485140872f8f00008480568e5848002e080010d50d8ac80061df2e0001808046130008108014069878005a080123142a6ac80d8080064d009fec8040277d64004e186a98003054cc48002a02c1fc00420616b000ae3b120400241e47c400143affcc004802f8b4002208001f3017550806c025848001a01c94c000c,
  0x3f5048009008109f70003f88042080069d5038cc812a081f81900024080ea080020b006d448012085db800320804f8101b814802a756af000b401f62800460800b8900350480260801e7100e0b0800c09098800642a609000080803ba500a1e08030197200000a080f01d001614801803d1dc0084810c2400145fa4fc001e1d8b5000640800035043cc8847c0858abf000070819808010792b4620800a05562c0066080651100108081040511e801ae21345c00ce08036bb050380800a0817d4002008016eb006c3480120aedd8000c01d6f000340801613010f08800678dcec002016817c002208007eb040818801808070f901c608803217ed74002e020d18005a08032a700060c80ba08021a100096080c0337fe00104080735b00491883c0082c189000358801c0f0960001e0816411001b6c8104080059f01b1ac803c08002ab59ef84801c,
  0x1ee5800020809b930007ac80760886c80092080438d000a04800a1ede60017408395b3000078827e0b5d4400520800125a88dd8818038a9480068d4ec88007e22742c000602d5000016578cf4003c08130e1000444809808167630008748036080230901f0c08004529e480002080108500236c80d008005a7005c34810204bc3000de0808c0b0001ec815208003f10ce810802808003df2515208068624e3000120800a7f013994802a01a3c8005a0812bc0262080023b04e96081d04c840000a608000532156dc807201fd70001a08390a900016c80100800d1f00f564804a08023e300536880280800757006048801e092d6c0030083ee4b00009c8006c2fdf00002080106900d7b48030b6ea8c0006080095903c580802210000df35e17c80420800755d800a881acb695a001f00800cfb23628082f4080183b003a38808c163880000659a22c001e,
  0x496a4004a02b55001f88fa0a000a00208e0001232033400620818905000148809a08026cb04254c80d20800df3024f6080240800a63001b188020958198000c01b400003a08000250f945c80440b501c004614bae8000208067ab0024a4800a2bb7e000c609900c700000c805408038c90511a480440976f1d0000148090275b4c059408113ef00040c801c0801ec5037104802a08010c901a7f080621133fc001c2fba6400420806b9301ee70801808020ab100e60800c029bf8004408002839b49808150c18320005e06efc4001e035328004a08042f1000f1c80349168cc00f80ad2ac00c40803b8900072c803201f0d000362908f4002808006d3003a148080db329c0052080144500111080669b952c012808425ed000064803405208c00020b0628d0000088030042208001603732c003016d274005a,
  0x29125c001808018a7002204805242d998002c01a78000ee081c645000d74803801b91c004c08064db00252c80781a8a7c001ab8d78801564fd20c02c2019c9802a208116b3003b0c801c080d76b0074048030060a4400028eb27800040800337023a60802608017950886b4801208292b700037080340800e5d00460880a20801cf90055a481f40806c59007f0c816608006a30ca110800ca5bf88003c08000a3080013d133501006e08016d309721c8042080006108000c50452e10048080029509773080280800a9f009840800c1ee388001a4b760c005a08001d35102c08028080048b1639b08072080035506876c801a032ed800220800f470015b480500b058400400219fc00020809c5f000410803c080229f0012e8800a080f58300012c803209c400004008000712f9e80801a2946a40568092b61100000c8072081834d0004688048388308001408009a9002da0800c080694300e2788052,
  0x8009ef00c1b4802e6548e8000c0878d000f60ae30c00660822ce7000348803c08000b3132900802c0800a7b14b168813203569c008408003cb0147ac848a080e6750038e881200801591006e588014170bc0010608a283b000024808a0808c8f000ba0800808001390b9ff0804808001b1635e0080767a603400540b2e9c006c0a7d74100000c80d40806fd7000cac805e080138b008730801408001bb0121588070038fb8005c3b1310005a0811a3b000c8c800a55df88000c09a4d00018083d40900006080920808d37000664801e08018d122af00805a0833dd500061c807206f4e8002e0800e2112a77c805008015cd001e1c80ee027390012e22a75c027a0815d570000c081f4babc980028082046700010880500800c3166fe98804c0800551035eb080240800b655ccf888122030bec001208004430606a08010088500006003cb40003601b234000eaa90a80006,
  0xc4f38000e1018f40006080004f08001395aa1c1000a0800e9b004f148020057e54000a0804bdd002aa8803c080580f01e9608044100006146919880f0363188002808079910002b8803c01a5b000180800305005100800c094d8800b408027a70f6480800e0899bcf000074800c01ce4400167588e0001a08165b30026bc80420317f80028081216d001d288092080c47300049c80180801f4b000ca4804e0801183020ea8802808096fd00bb3880500804c790163e880ac080016f0496e0810a3b6b7c03100315e4018e08009050d163083300800515a1d350800408011e70bb99881040801297001c608048080003d1bb450802e08ada4003012633c00204aac0400184817ec004c080be6f0005dc8008080151f1485048010d2ed9c004a5cfd98000401a10000500269200012051464001c080b3ed001314801a0820d71000e90801095b7d000202905100066,
  0x8000e90174d88014080175d000e5080404e20700060080405d000db080500800e1d06f230803c031dd8004008000df1c738880f0080015d02317880660800ad90badd4804ea5fdb000920e08ac0070080cb7100012c800230f248004e071df4001c0bdc0c004a6964400024490b0800faa1e46401940806a6700609480c007b004028e0343c0029a081bd930009f480100fea9c00a20801cb500271880200ae8c80022465234003c0804e5f00876c8006080082115cc60803804f0100046327774004e3b158800a4083e5e10005c08082080243d0025d480480800d2b1394dc8008029404001208026d5015068805406d490006c1c2e4800a002ef3800980800dfd19964880a0084a779000198803207c774001c98cff4007e0800133080058f00bc1100504887b0025008009490121b0829435860803d417f2a0001c,
  0x80064951f54080a8080101f0356d08002080cd81001fcc808a2dd348023407b95000a60805e2d00087c80320805c0b00034080b40801f850d2a58804837ba18002208003f5003ec48018cf6d74008c02435c002e080109300402080240803c530017e880080834b83000158801645f36c0014b51134010601e28800481f1778006008000890800097b162290066096411f00000c8078082d5950000fc80301fd574005a020238005a08022750caa9480aa080009d512200827a0800101425634800eaa9210008208004c10152f4803860ab4c001c4c3d34009c1175dc00020809185005f78800a0800035044304808c0efe8405080802f83006024811016d80c004609ace0000e08002e3395c848012080014b04fea08006080b951003a9480720809c350006b0801c08000670ceb08802a08000a71433c48024559b6c003c8bd2bc0074080041b00e0bc80180801e07005254800a,
  0x47ce800aa081cfdb00060480300816b3b00010c8066d32598004e1bd36400960800623004520801008028f7023340804a263e9c00ac080025f2b8d74803c08000610459fc814c080babf00400481548173a4002a11c9b800440800bf511c84080066ee81401b408004a906a314820c08031670915bc80d81010240186080008308002770e1f990078338888000408000a3080016f08fb81003ca69d580024088b53b0000c0801a716f240004080fef30002f4803c0800529043854807208006b904cb48801a34e5bc002208012c1002c70806608003e55a201c80360804d2f0039d8806006367800e008072cb00108882f4039850007608000f101a7b480240804903002fac8006abe550009e01f304002e055008000e223dcc00b809f67ff00000c802a080230b072d688024080a9fd0008708026083fc6700011c801e0884029000058803408001911c3fe08080080564d00aae0806a080296f00162c8006,
  0x167118007e080022d01c10481740800cbb0ca134800e01aa88000408001f701e6f080d80803f7d010200800e1a59e40006080115f0a701880540800e8f00f6d08160079d1002be0800f29016a6480de025728000e080a3c700016c803c02d29c002a080680901a590800c08009f519410880240800d8b00c5b0814a08010c1002074800a080673f008148801a09e2e40004080002f14c25c80fe080ad4500a310804e039f94001204807000282eec00001e0351fc006608008bd3b27e880360a7dcc00080bd2fc0016080357d00a1d0800e2ffc0c00660817aef0002f880b2021f3c006e087754b00015881e44564e002ba081272100026c800408001190b3b5c80140800c250064348030c5f54c00100800047033d2c808c088782d00001c8052080001f080003b8c2f81011c094fa8009408235bd000120818e080253d00391c801c0786e40132080095f0190f8801e0801faf011bbc8042,
  0x801df900b148800c7ba980002c080166f2499e880a6080006b08000b509d9a5002c085be4900022c801808285a7000344801608055b7000528806210db540042080138b0b09e0810cc33ac801a40800469005580830001e78000360fe514003c082e5e900045c8044080d1e30003dc80121887b0000c0adb537000008801030bb0800b608008cb004eac803c108f4c000a062340000e100421f0005e4802e0800f671a88a880a8059fb8014614ccb40234bffd44009a080195116c2f0805c08008e1002c08804e7c949c012c08003a9014ad4821c081402f000d4c801c93c18c001435fc8c001e08655ff000230802a0807b5f0001dc801c08057d301a8ec801e080a28b00043880365bd5d40074080aa950032b4814a08003b301cca08016d25b5c00420801d09002310801e875cc4002a080017f08001a5018061001e0804bb30003fc80360810b550002b8806c08000650f006081b00801b0506dc8080e4,
  0x8000671d556081f89c069001bc08003c7030168817c0800175ae7240809c054938000408023330bf2808038080009d0fd210800406cc18001408004cd003820802e04be7c0018080020908a2c480200800ce500baa4803c0318bc005e08188c50008a080923b6474001c314d3c0006080092501eb28806c08024c500cf608002080f3d10043c48082041d18005a8c8d6400123a88400182083bd250006948066152a70006c080026b017eb88064080ad53001e90803274913400420a9dc800360801fe10008a4808808009d9123ef4800e08005f372c25080ba08002775aaf9c811e0800a6f40632082840585680024085e175000230806408021e500133880a2a4a8640042042e400006174c6c002408000c121ca14800808000b3561b8c801008962c300006c801808217bb00132c809812ca3c017a25ca9800242c98a001d4080040900ad6881d80800c2f00cc788018,
  0x16206c00180800445034a34802a08008234f3800800212c50c00a0154e54002608011a101603080907d9b10001e04aa64002408013eb02a7c4802ac1b0b80012080012508003df00c5e5001883d70c0004071cac0042080ffa9000738809603641400566359c0005a0800dc90a5334804804aa2c002a039c5800283282a800bc0801f49000b20802a08bd5b3000034801012a41c00021985680082080856f0008c48084dbe24400ce080044308008a5004241009a09325f300000c802604e1c0003a08013f308de6480f808001cd04e6dc809c8e1f3c01088392cc0276080bc5d001e6880040616e0002a0800cb901a514804485a4140010096c93300000c801a0800a930018d0803abdff8400325f9878003a0802f05035d548050025a6c005a080869900235080120610b4002e080008b01f5308012080222114ca848066270a200060,
  0x4d192c001808036d1030b2c8004128e2c00240810c810000fc800201f38800040801d21040d70806c080038b0800647009529000c08015671dbf20800603620400300806791003e4c802c11010401361c6e9000562ad57c001008053f300042c80060c8988002c080213501ff00805e0800043080006b07068d03c20801b25002e40800408027d1000d3883320599ec000a08001a501df40801e2aaee4003e0c43580018080568f0126988052984a2c004808005950a917c80f6188448002c080101f4d7b20803a08009eb0594fc803008019ed01b5c4801a080031d00fef88064044cd0005030f41000601bd4b0004631f16400b60912f73000038802808005ab0100c8800608003550b5bcc800e0800dfd00fc40802a1f555c000a08148df0001f8803009016e7000018801a4f12dc009a10dd9001f2080051b007d6481fe08016af000c3083180802ce900060082b4080035b030338800a,
  0xb035dc023258e8280140080003b08000f127ddc9009a2da6d4020408007b508a78c80c630000037718808014080222b000b08803c3c6aa000be2b4e74001a0a2c52300001080283559e000140df568003cced440000a096138700000c800608227d50010e0802c0757b800220813f0700087c806808001a300a28c81fe08005fb0144e880fc08092bf00074080760833e4d000534850c47fb640196082c671000690801808033eb002820803008174fb00030080266e332c003a08008410b184080720607ec0008080083f8a6fc4800a080028322594880320804c730003d4808208027ef04e930800e0803a5b0011248022080051b0bd450802408d6513000018802c7bb5f00028085d8ab000180811408001670800427036eb9001a0820fcf000b2c803c09f0321000014808a0800e6b1704e880ae0ad344031c023cc401d608001df00a2e8832a9d85bc008420876c00341492740044ad0b240018,
  0x106fd000287bfa20003e080022d017a74804e08006fd00386880160a57b5700000c801a08009f704824880062f3944003a081451500370880267af5940048084fe5f0000ec800a3238c800620fc7240078081ed630007e4803008006a31cc5d48022113a600002cd532c027c08da04039a084ddbb000030801e0640bc03a40818053000fac800a090226b00001880540802345001050800208011e701285480e808005c91a04fc802408027a700fc24805408015372ec1f4800608017f30affe0800c0800269027b28802608000e30126a480060810d110031f0802e0d8cfc000e0801cf9000d88800a08095f900528c801405dcd4000a080165500f8b8800e32c054002a0805f33000578807008000470e38388056080232f0008bc800a08020270007c882840f50b0014a02dff4005208415310003a880140800b037f6f3080220809fc1005f34800e0804b31002f90800abe74b4008c2b0b5c009c,
  0x801ba71ad1d480060800095080064d034f81007a1c702c0030080069d00332c80462a08a0001e17c0dc0104081d2fd00060480300800397010994807c01deec0002080015b080040903bc010028082d5c500009080320802e8500ea4480ee083929b0001b082a808024a1015320835e08657cb00005480140894a53000034806a0237a8003617231400541f72bc0006080082308a288808a01ccec002608002f91563c881fc08073c1000390803805cd80000408005ad02c478801a0cbbe400540800d4f144304804c0242c400242524d4002c0800dcd431d448012081a7e5002240802e08ba34000e08023f9001a0880060ab8cc00341520ac006e080157f103b28806408008c312aa7080b408000250df54880a401ba0003b203492c00960800c5f0013b08030326f70043ead42f4001e080539f000408800e0a5f04000470c134003003a5fc0012021e700020,
  0x719d0002c189578020e0804b6d0301ec809e032a4000c4080028d018138810e09bfd3f00000c80680824e8300082c8090032324001e55c550022e191b6c00fc049abc00460800283010fb0803e6c718c009a08000e3080022d018ae1022a020f1400286646d400020642c8003c0807a0f0014c0800a0ca3a4009c08009c727bdfc802a0800a1f269d60824c080970f000bb8802a08432cb00018c805c039fac003c080079f195644808a080a4d1001850800601d41c00dc047a240060080314304902c804e08002c5799e308092080ab070077cc8006080e29d002660804e44ee8c00480808fb300e5948022080141b2086b080c218421c00c6080055d00bae0807c0807159000f48806e0800097a6d0cc8058cbe344003205514800a8080016713f948805ece4054042208009a90b744880600803aa5018e18800a35b14c01620808d2300a0b0804e01e9240054,
  0x25603c0028080a4ad0031a48044080094d04a2cc803a369d800084db409800a208007c9003204808c02390c02f808421cf0001ec80321505a800be019e84001a2a417800341169d0010808b8a390000608398080c2bd0002f080966ca0dc003a0802b6d002790802608000bf0800293026ffd0028080156700111c801236ae3000de0802fed0004ec80180435840072131340003e08017cb066404805a39bed000640800e6b0043f8802008037f100428880be317a8402cc06c8ec000c0823fc00c00803ffd00c77c804e14f3c000220800a31003924804e081f0390002a0800c0802921000e2880560588f40012b14a4800b808003df00cb2880ec114470000c7092e800780802be7001838808e1080b400980a559c018a2683c8013203d9ec003c080207d089f4c805a03c6d80008080023900a3d88006cc3f2c0016,
  0x5da038006c1dd780001208000470363e4806c01cb54003203a2e0006a6e30dc018208013f3003fe8829e08000d310ce6c81260852ccf0000c080508aefe000c41515a8033e07a38c008e080275f091e0080d208018a70011c4803808003b301a6fc802406c934003a0294900024039ee8002a080012508001c90508d500142803ac0018097454000608002a1ad5b108030044b90002208013d90086f480484aeb540006124cb0004808002f9080037101ff21001abce2dc02763211400096020384025e0822b9d00008880c414edd0000208024af0e0e648046081437b0018c08048080098904f7d081a028f6900156456f34003a06c93000a4080008b080011501f289002208021e50018cc80780812b990000fc800c063f2400125fec98002a08048130131dc815e180000b4d9a6880341af8e0004e0804307019adc803208003e50038e0802a,
  0x8000df0800377026f59004a080103900226c80d8b74fc400485a035c006c080de41004dfc80660807fc900bdb0806c084bed50002d8813821554800cc0803a1500241080760c594c007e3b92f80002080429d0507bc809a08092e7006ed0800e046114000a08029ed0008a0801a080386f00938c80120800ce50b56b880700800493404dd8806e05c2dc006a080ced700016880481379b8000c03483000bc0823a670000b8814205e67402d80808edb00ca0c831c0818a9d000e1c804a080bcff000808800c080002b12488080b2149c3400120801271001c98804a0816a09000aac802e08016c303c348802c0800971005650807e0800dc70012d4800c03334400460b54d00006080281f04faac802c08dee5f0000348034080fe09001ddc806e28d3780004080ebb1000360802402e128007811575800140290000090080020b06ff20803c044d58002a978f740036019af80028,
  0x95b18f00001c80660812f170003a08006080020902667480300800fa10ea70c806a0800a972baee08012080351d000594802a758478013e291bc40006080015d08008bd00c2a1005c088bd0f000028801232dd34008808019b1039ec480080806b05000f4c808a08006f10b4d708058080edd9004aa0857ca765080074022580009625a854000a158640000e0cef6c002a034370005a718d44002408033a3001b948028052a1c002a08001f33de6f080d2080011b0271d480023f15580012069874011e5dda2800740841549000040802810ce9000329c6b6c0010031bb4006608321c50000608050281600000c08001510e3278805a080370300781c8006082423500093880180803ae10313d8802830a1280030114d6800080801669009718801c080033b006c00801a080a577004d9c80820802f57015318812059fef8027c08001df6f14108140235c100064,
  0x8015f7006ac8802608009ad017b9c801608ff83b000030803204e47c000c02677c000a0aefc0003609c3c9900000c803c129f54006e08000c1025c00809a08003df0800427008ea5001a080004708001cd0dfe6900040825619000e70801208384470005dc824e08017f3201e3083a60de56400180662dc00f6070de8004a08265f9000454807214a2f0002a08081050013ac804c08007ed075fe480bc081c0c900130480180803c65011a8c806001b1f4001008009eb0c45b4804a08020ff0010e880400800a8b07a0e88060080011908002e3016609001a085664b0000c4805e01a058008c08040f9000520805e02184c001a080010f07c9d0800a082c77d0000548048086ed400180c84b40032a0f2e8006008033eb02bc7880ea6a9814034812c3dc00b208004eb01b4b0803e0804285000394820e0800a670246a8817c0ea1a0003c080a387008ea8805e3e63c4001e0816f7f000150803c08137b90016388026,
  0x153450004401f0b8002a08103990055e4806c42a2ac00221885980018cda6e800a4bea120003c1429e800de090d54038a04df080058080085112187880060a08db300000c8026080004f08003550c7b710046080b8eb00036c8002080107300404080400801d8908e740802402386800b0080007fbb767880b8082b0730002888134080041b063bc0831e019f3c0052080014b08001c903f7e1009c080888500121880780807e2b00103880324de0dc002a0800b9312688080180800347d148b0800446d7480068084c28002e080025fd28a24807e0692a0009c25be58002c080058104cf70801c08001850204a8801a23ff0c0136081631b000c4880029e2d84015c0347a400880807d750127a4808c1b431c009c1f5af40018025c5401781ca6c4008601bc70023a0858211000134800436e85c00248b539c008c4a64040166,
  0x80d5910011d4806c08be6400300800b470036c4801c08004cd526fa480fe080052f01ca00809c0803217001e08811e0810c670002348044080131921b3ec801023745c000608b7b77000018801e3a134c002494ca6400660373c801280814b0100180880402858b800060805ad3000bac8020080138b00337c8018335bf4009485736400b6aa9d2801ea0804c0100e01c814008001c100ac64805a3abbe0001c3ef088000808000353cc1488066126f9400be055fb001e008050ed024d50802a080008308000bf0fdf2d006823d9d4000a089298004203cf54001208b5cd300003080260809c6500058c8036080023900fb08804c08005ad015720804e244194007a033ef0006c03918800821354ec00429300f000389ad440006c9a038801d208127610001d48312080177b003a20803073bfc0000208668c000c08a66ff00007c800a,
  0x8004bd00eb588048080247d010418802808016ed00634880140800277011e108010084b17f0002d0805a080dd230023dc80360800137010c50802c082960b000bd8802817afd80020080002b08002a1266c190076080c15b001104808c0800b230014d48006d1714800220c18b400981a7b24006408002c5695dfc80540800a7b415f7480544adb4c005c83cc14001e0800a8b04bcf88288b2fc580298047aa8016808eaadb00004880080960c8003603e884002e08003471034708008d82fe0004608001913c71048002029db000fa0801b470010a4806607dc10001207f38c011a085a4a500010880de05736c00860edd700052080317f038ff4802c0c475bf00000480100869bff0001a4800e0804483048028807c12ee80002c0806871009aa880702410c8007434c42001260803b810058c484c808001f3080038b01ac2d001613f0380110528bf8004c08052ab0068a0801a,
  0x8023f30f352080164fe11400666754680062d6ce7c001c6068640048b5976400122cd738005c080116300a700826408177c70025d880105d33d80140080004308009fd034fa9003a2678f40476da8a1800340800ae507a010800c08004c100e77880140e5c3000100803aeb000e1080366890f4001807c2b40084b30c7c006e613af0003c08036d10007a8801841f0a8005a0be81c008819062c00143aee54009601c070005a0803373013b1480047b01a400060800095110e68801e08012cd003f84800e020db00094080018d0b11c8801e087ac03000054800677562000180803dab0606f081504c0230004a01b434001c1174d40086080006b080015b039689007c0800abd02190080544054f801980800c910044e88012080014b12d9d486a4039ee4002208027950018a8802005283800280c2ce80008,
  0x2bf8c00360800683391b188002034ab4003054ae44002a42a96000181e3e900042c03f7400185db87c00400802f4502d33c805002fc44008e080008908000a317a181001a08004810098bc806608000f104378080a00800d81094740818c076c08006e20adfc000c09ebc400840800a570065848052970d58005001fb68001008004090c8c58806eb16e44004009aecc00b00802fd10290cc80b808002870e3a0c800e0800329010e808018080013700c130808e0800a9973212c826615386803a207990c001610849800360801d7d00b97c8026080006d03424080281131f000060cc42c001ed9fc68002c080baa10026f0812a080083f0089948048080025701e6848014026fbc004808014e3132cdc8060080148d074af480300801db30025c480180800287170d1c8028243234005a0afda0004e080019954feac800e5ee5d80024,
  0x80041b31dd0081103a7020000a0800641004b24800c0805dad000e7c802c5f827400480822c850000dc801208008bd04f3d880dc0800fad36153080780805e0700270081140eb6080036046164002c0809665000e5c806003061400ca0808fb30003c0800e0805abb00220c807240abc000ba06118c028e08ecdfd0000108226080040f003b34800242c160000c0835d80034086c95f000060807803657000500805cd1000490802e080045d004ac48020080065b048d0c80884521240068080008904065480be0801b55052f3880264bf7e4003c0823585000064802808003f1009aec805c080143b03c394801e0b933000340689580012082a0e300039c801405d6dc004608011f516bdb0807e23c034019208002f921bf1080ea08382af0004bc80ae250d40036008019b1000a8080b6085430b0000c4807208244bd0004f0801e023d4c00ae08033ad01a6c88012080007fa59fc48058,
  0x80014b01df6880520825ac9000fb4800c0800dc93436d4800603e6400060080cc43000180801e0da9dc005a8995b000620894dc00940802beb0026ac80185441dc001a080156b2c43408028070530003c029298008a08b3a4003e019bb800d20730dc01062fae5805ac1ee9a000620813e01002fa4801208005c9002d288016080028d080094d005905001226f3b8002c0806c830012b080367c408c00062930f800220803b4500aa7c80480800cf1029bbc800e18a568006008003cb00c5a880040824e0b000120815806c370004c08000ef3f682880860802f41000c7c811a9cf1a8001634647c000c080077900597c800605e6c800320800fb3161534803a04a2b00146080685d006664823a0800097174790801cc4918800302240e8008008045f50003b8800c0805ffb000640801c080112d0ad17880f60209ac00c2080163d000ad8828c,
  0x80003508000d34403b9002c0e3110000684a95400401c9644002c0803ee705bf6c800aacfde800e6080fa9900022c800446bbdc01e852e78400a803dbec021c10181c00040801741002ebc803c08a85bd00002480fc0806fa300435c80f805953c0028082bd050000fc8042080673700027080060810ec5000d14800e080285b0009e8814a0bae2401ec08013bb00baf4812c0c2e340016262bd8000c08024df0073e0805a08003df019374801e0849a5100003080321f885c003a295b4800440f95b0001c48ceb8000601e3b40024068934005a08008bd109230807201ef5400426d7a18001e080643901cdf4800c0805deb0098ac804810b78c00da052d9000ba08075a100ec9c817446c9f402340802e6f009a1c8012025ee8001c21ec10003e0800f0b0011fc803c0806d7b00509c801004b90c00360809ded0026108074,
  0x80e25b0003f4806a08178c300079880a208002f509126c805008012af201e4480645f9844005008022a313cd74802a08003b90091a8821a080f45500030c817c10561c02140802d430b289c8008344f5400b4080046315fa0480cc09bf440078080031d91a83c802803d9a400b001f14401a8024c6c00184dad2c0050082640500059c80460800409116e9880ec0a766000280800065040590803c08060bb0040988018639ee80014063e800060080071342fac0819008003f502d8a0804a08196210000c48036080071f057b6080460809b630010ec808408010e700b3dc84160800175019fa0800c159518001c02157000020805c3300889c801213e45800d2953c9c00a202cc80004608039bf0513cc803c01b09c00500804c99034f9c804c0802e2500a41c8068674bdc002e08872b10000a8820a0f1cd40002080043fbf1a00807808004ff010df08048024580013c,
  0x1f93c0066080269b00e618807e080d4c5003f2c815608008e919ea608450097a000006108a9c0064082adc006c0808c9f001fd4801e339048003c41a12000661708a4009ec3950800b8d718b800027bc824007608009432293c8804e08004e1017cdc804404d66c011808003fb01ab74802a641e50006e08015410564dc800470176c009609e280003c9350880044080032b0fab8080101790a0002c17a33800160801393029d0c806004a40c004808011fb01428c801a0801fff10f3b880e8128fb800c85307280120071cd801060802b4b00434480de05577002ea080e6ef0008ec80ba34f7f802d408001990360008038080148d02a470807c027be8001a7d62cc001c0800e170a6a6480081f421c0004080546d00282c805404fdf400024e9148002808006a3459408803008073bd000978800e,
  0x804e3700d5248008186c14001c5d1bb400140638440184080378d000bac8038053b64006a081ab090001688200083624d0003b881fc115cb0009608001b1080030500f12d01d00815c8f000c7c806002d26c012a0800b1b00a47080020804681003bec804e08000c131f730802a6aeeec0054080cb35006fac805e0b566800240805a130138f080148babd80030082e98000a0b8404002404e54c00ae0800f7f382ef080d80805d6d0098a0802c9447f8005208024bb020394804e080017f019f388098080509f000f3880240d219000400450f00072080543500df7480e608018a702cfe083c40808699000228803e0d8c440042080006108001190552f9009608078dd00152c813e34d75000160805e5701c1c4800c01eccc0042080022d080024b012559002a95b9ec002003da840088082d731000054800601ec7800320895ac500001c809601eb08010c0800b3f080910809e,
  0x807db700872c806a08001af03c3788038074d98001c0800b5d006c90800c08325ab0002e880140de590003a0800623017ea4801e0b5ce0002a089cdc00140800c5f007f0480044f8fcc00861f7c3000100e69d000660807211000b0480120b59800098adfb100018080006d4ae960801c0f2ef8001e0819895001a34800c0809aff006954801e4b86e80026082e12700039484680808885000974801608001750be650804804d28000c60973e7b00000c80240801b65001e9c801408018fd005eac800a0819ec50001508036037ca40060081c97500009c801e1e979800540520e0000808f7e9b0000508004080554f00595880540801073189120801e01b2ac001a07d5d0002401ecf8001615d53c0080080001708000896065bd00ca0243a80110026c68000408004490def00803c114ca8000608000a7024ccc802c0800bdd22327c800c080048b00f5b48004,
  0x800167080022300ff01002a0ac10402281dbcec02760803f3700a8f081e80800977020320801c30abd8004a0805a8500243480040804cc00ae084fe0b000030801e08190bb000c3c80620807d0900f370801c089c77b00004880240e08b0003208002dd04b76480180800e950019cc809a081fc7b0015d880aa1081cc000c0800fd100331c80182cf6540004affbb40008080214101877c80641ecf6c020c063584012608156fb000608856e18cccc00720801a05000be8806208021af00274c802a92b5b0003412d578000e06805c005408000b54fc9ac805808056ff005e748054080150b1425fc8036080e6390004808086080094f05b15480120800cb500b5908030074bf0004c080074b084258801e08018b90369248062080c433000818803a082dabd000a1480781d4ffc008c0815ba1001e8c80820799c80002053c4400a20801eef0009d082c40802dc5001ad8813e080909b0002bc8480,
  0x800cf701569880a00c0858009e0818c71001f64800c18b59400902a043400040808b5d005ebc807e080a4ed00066080b48d01c80110080150b01ad38804008034f10137e8801a08016db01714c819008eecc00c808005e70027ec8018d081dc000a08003f10be5908032060bfc0072441fe800521fb0e4011a08002410c0690825e0383f4007e08082330001c8802631600c0012a35908006c4c5730001e10000ef1a056480a6080034700a96880ea03df74002a080d06f001c2083c83c2870004c3f406800686cd80800607ed5e8003a08168110009cc8008520c24003c36057400165c70c00002080143300268c8030082d74002808016d915996c80bc33746c000c080136903be04815c10f70c01485cdad400184a0b7400120800493010fe080480800371045e10800c097a5800140800dd30093b08088,
  0xd3450001c0746b80048080cd67007ff880121c11cc0068086c840006080092f0027f8807c0807b010042f08002080085d244d7484c20801f8500cae8822c0800c1100c09080021532a4001e3c04100096080006d4cddbc80525b6aa0001e082472700018c811a6851700018026f40003c01cff8000604221c00860a2b90003620e1cc008a027790003c166688000408004cd0f42f080784328400024409ae8000808046d500eff88018080b647001a3880582a5c8800b4080c18d004ce081ac95ee28005e0a760401320800277b052d880d82c0a180074080266f00073081305c757000900800f4d27555080508597500024281be8004208000df02c9fc80720817ad30004c0809008a4f2d000020800c163ac8010606540c00060801c331968308038080060d006380805e08c9e4d00008481aa080374504c410808c,
  0x857994017a0801a2d000ae08042262b3c001408032ed006f8c80249002ec001c08001af08001c100a85500020e0c50001803284000ac0802f5102b54880da080bb9d00a354800608007450254d88120030ab800301221b8001c05013000ec08006490086f880e20801c4b00201c81ce0808baf00055880f208001190800199028bad005e080319f004ab8816a0801d2305d8cc802808671570000b480da1017a0017243ea8c004848dc4400d2080009701c81880020af13c001c0801cc901ded480020dae48002acf69c4001c08001df0a527c8092028e280118b6689801760803c4f000b74815a0510a8005659a31401720948d8011408024dd028d7080320800059080006106160d0036048dc000600801723091f00817e08010730036cc80d4080314b00164c80c4080202701b9cc80260801607001aa8800408698d1000180804208028f70009e48068094a9c003a0d45f80014,
  0x6666a800480805633006b58800ca282200026084470100008c8018080571f010b6480cc02a074002a044818008a08004932c0aac80107b0e640032080c3c7000fe080061e6eb4003608038350026f8803a03c93c000cca6d9400440801c19037aa4802a08004a900e8c080300e6920018c0e9fc803ac08024af00c690806008001a50e3f1082220ac6d400ae07f6b000080800355004580803c2c0a28006029bce80066080187f002e54801e080cd09000140802a080795d0003bc8006080bdcd0003e0808224738c000208b1c8f000028807808020ef003728801669f9e400322a926800701dc898001a50314c005e080afb70008588036081dc9b000f2480aa0249f80060080fe69000da8810c2e9c5001464a042c027a080468100ce1082b80800083163800800e08049370015ac80060802ee705ea988010081219f003fd8805a9ac6ec0078,
  0x208e24001e080038f004830801808000710800151129a2100140800617016ec8801c0800773008a008020ac13c0002e0800515251bec8360081ac69000da4825e190cf800180800577005bf88014092ea9100001080060800e8f05431c802a0da630003029bf30003004621002341a6ab801780801c8b024348815e69cf34003610dcf0000a08016a913203c8048080808d00039c801e17bcb00024080375d0125e880080a8d08d00000880340800bdd01df10806807858000600801297001540803a42cd5c002a080058f03a9f88032081458d00143c805e0831c790000d8810a08000b52751dc80cc08457cf000044809c13243c005e08003c71bc37880ea02cd54063208001fd016100805e76b834003203ede0004008072f5002ca08006080ac8b0009b4803c34884c0024080148d0020ac80620f95f0004e0800185a249648004080052f07c2fc801e08006f701c3b0802c163c280028,
  0xa726000280c99f0000802540000100c3c6000320800821002dac802267f5d8002cd52260001e08174f70002d48028067f44000c0198cc00620812f01002ca8802e080a8e500018c82960800c89004010800408000d3119c28805601adec001c099bdc002c0734d400fc1ca704001cc7212c00060800be94651508024070c0801caa70bf402a008072670004cc80060803707040da8804e080045d0b91bc802e0801319009c3080540deac8001801d6580030080385f0035e8803c03ba60001208005b300627c800601e5700036180000708000b55c64fd005a01b0900036348a5c004e13e318005c080006d19abd0811e73353c02120800551145850800656a3bc000a1dcb500072026934003608007c309d5c0808003854000460800955007b0c8014080721700ba04802802c0c4000e08108a7000560806a,
  0x15391c000608018f5033e18800a4749fc007413840400220802911002448806208000fb08001b1011fd500d80be3f401329ba1600090087ba0d000100800a08001a3c39a2c80060223200024580ae8000c0800fa3083580803c08007cd08e6088048080155f013db8805a01d1cc00563b765800d608052610004a481320800b23015888832a04b74400c603de4800b408063b3000240800253596c003c461504001e080585b010978801c080016f011c708050080010d016a5080465bf4c4007408045ad0205cc80220800be100cb28802c45f820007008035b70303c0801208021350035dc802a08dfaa1000018802c0c07d000280c3f60002c3ac4a80060041fa800240800b2d0069408006080008301e7948030080039700d2ac85c8322adc030e080240501b7d8801808042970062a8800a08554930002dc80120de240001e6f279c00c008004550329648092,
  0x777c080004080099b00270080720819097000bac800c5c427c01e81bf50c024a080017508004c70157e1040a12be24003c0c4474000a080009725f500804e08005cb3ebd7c802607d3680060080483d00fbc88058080092f46ca88803808012710250488010091eecb000018808c0800c73008b0080c40800287346368804a15140c002208009eb0083a08002080d55f0024f4803619f750006a0802513000654802018dd84003a080298300c37880900803635007668804208066cd001914834204458002e802dd50005a04ad9c0024139bcc0080080210d012734800a080156b2c38e08048035af0002c0808b13002c68803c0e88400042080098f06f44c80127a2478001608062210032f4800603c1e0003639f69c0044080933d000d0480300cfbfc01860ef6000036035d9400c63d33b800d00eca1803c8537aa80034080063d1047308116,
  0x2e1bc4002843a1b4010a020eb8002a0807c49000f44803a08000b308000c5114541000c0800d3f018be8807a21c07c0022190ef00020080006104beb0804e088354002a08057d301d240807612a254004a0804ee900ed4080600802bbd013a00802ada870c002a0a8cf8007668d15c00126fcfa8000c390030003008014b7007830802403fac803ce08003cb00916c84480800be921fdd48054c74ed4005664670800949157200008080006b0338b080640800e5726c988800e09e12c002e080013708001c101bb71005008c043d000050810e01ec44000a08003cb00f3c0800208004c701a4f4804c08005270086ac8072081af5300024080020d3f6400120801e71000aa88030080023b596a2880540801069002470802e080044359ba648002081e2a10004f0801008003d7017730809cb9fbc800d83cacf8010408019b10375a0807c0801945002c2880420857f290001a4800e,
  0x800acf0023a0805408077e9007cf880ce091d617000014801224e0d8000a08002dd042e7c806003411c00120803c35013c80800c080153d064818803809563a100002880d67da06c02d00804e9b00032480c608003df0070e080f07c1040016e6c2ae400480800a7b001b6c8008c1804400c00802da10b9bf4800a08388fd0000f080140803d9d006068800c0813429000110807e0ce8cc007e08889a300006881180800a81006348820c116f50000c08092c300d9a88046080a5610001a4800e081a30002e562f5c00140801b2504b08c806608003290232a080760800fb505ee8481201a88840002080011500f55080126e7bec002e0800905007fb0802608011390ab7dc8034adf2bc00260802a9d0006d0801e1da25c002e083fb1d0002e88054091dd0007a08710ff00016c806c231f1400060800d0100146880423649ac03ac084647b0002f483d2019ea8001408795170000b080a2,
  0x557dac008208011594218c08020080296503b18080721fa4ec00281766c4001a0802a55021ff8807c2116e0002a080007f080019102817d00f208020a1000a5880e80801ec1004338866c215c4000f008003fb00b82080240803341000738806e081064300212c80100800287039ef4801e080042d049b60805c083b0d100006880240801e6d000b20802a080010d01afa4808428e214004c08058df01bb04801a0801f0d00cf9880060800a6113b154802a08187c90000f8800a08004bd00744c801208022390010e0810e080b8af00021c800e01b48800960803833000cc4806a1d6a7800200f003806600801d35175838819e0ba56c003c062e3c001808007eb008a2c803408001af08002bd0085bd0008089117b00007c801008016b502049c80d4080206500c79c80120800dab006020805a5fdb2c00043a13ac001e080065300301880080202d8000a080305b00c6fc804a037c90001c04ae0800080cf5a80064,
  0x4cdec02e208000d3056b0082700801a35002c2080301f87400120020c80027c080002f0555088082080049d0119348030316b9c001205190000185027d0001208390bf0003b4800608002ef0067e0807408003fd2267988022080082701eedc800c080275f03620480480800cf154999c800608001df080026b011041002a08001af1c014c804ead1c30002a08008052a527480201a4f5c002a0800a1300393880580807091000678802a2ce38c0012063e4000066f86c4002a080d3b10049208012086ba1f00006c81220df348022663ce7c00a433883c0064b032d4005c195914003a080332b001e3080060bf2bc004a08035a10292f0801e55ed3401fe0891d1700008884900269580008081449d002768800608006fd00218c801c0801b6501c2cc807a080008902ab50801c8a16f8003e282fdc0046074af00056196a2c008208022e1000b40803e,
  0xab110001603540c002401f554006e0806467005b4082500d932000300803d3f00294080080820095000650802408025cf00c7b8801808022030f3e7880e8080003b06e118808602518c021608086b3008b90805a0cc194005e2b59c0002452bac800cc08000250800095b47861406e06e24c0010776ae4000e0cdce800060800125012664801014e0bc000608002c50103b080c2080e50700220c80be08073e5005670811c25db480136080a6ab0001ec811c0801f39000c6480be08010bb14d558803008003ad0054d881160a94b401080d655c00c61a67b000c6080715f000394802e0800b7b1721e88168167dd8006843a1c8000608005ab01898c80a6166890008a080122b495b94805408d90c00600800b290287ac805cd2689c00968d8150000ac08d0c00fe33f94000225dd23c002008003d70800407007e2d002208000c5022f68801a,
  0x800a3d00d03480be08009490094208012144c24001ea61880000e0a864403460809e23008fe88156081f8610012cc826a080065b08a228800e0800f17002654804c080786d0008ac80120801003008880806008141c50002408038d1ab500030135770000a083122300005480960802c9f003f3080061925f4003608077410001f8807e080121d09729c801a0808bdb00575880580487f8002008006a102eec8800c0801d3f11d2008042273d1c002a080d2b30019288012080287500076480de03b5880058035358009608036e30009e4817c0800443056ce481d8080366d075684804408ccd33000034800c080026513a114806c080280301c0dc800a081d3cf001728802cc76de001cecc3b6c005e0800923007428813208065ad002154809e08012970203f881203874580082100000d08000d3343cbd00120800a13dbf480805a1f065c002a08208250000788260828118000c3774e0000408247f90002888044,
  0x8025d9001f68832cc99b50001008016e100ec7080060d51d4000ed2f7b800600810a7b000ec881fc080c3ad0015f080600805dad000330801414841803520801c3d01cc74802a0830f8b0002d0802a57023400120d5b8800024c3c3400063008480010057ac80044130580002408001330142288004080366b001d7080c8dacf2000840805e1b000728807605973c001a0828d5d0002c8801e08091990003ec808406a504026401fb4c01c00802069003a5c800e0815f7f0000d0805e08d0f81000024802443a5d40012080066500391880441fc8e0007808009fd294230810208001eb01b8bc811a0800fa7002cd880b40801d21001db0800c080259300144880460800185029f34804e08838cd0000f0805c08004cd011f4880124333ac00d27034b001260801105010574804e033ae80010087815b000138804abd546400100800287010ca48018080e383006b4c8044,
  0x80399500c09c807a2399c0001208002b308003b90255f5005e0807b35001920808006b8a000040800c9501fa8880a81273c8000c080bb610003f080120800b1b00b0c4805a30e8f800200870efd0000388006090e469000014801808014450de6c4802e99ad400014080052905fc08808a3360dc006607631800fa080a553000564805c08001e7d43b6480760801e891220a0808008030d7000620802e04fc5c0096080013701216883ba080067906cbac828e0800869002358800c0800ec311a5708014216428001088fba8000e08007c3042d34804608068590003008030080008b3d68608014751b2800b40800115431d108132449744021407911c003e097f58002808078950007c8804e1add44002a5a52980026b95384007022f9a40038080830b000274800cc412c4005210a190000870d6e00054080130d002e48807e35c5b4011a14619800d0,
  0x807ba1002ea0800a093e6400020721780046080051504d6ac801e080002b080004f154501004893b970006c087f7800d208003a900b2d481da0abfc002ac0b7ac800209e4c88001e0ac15c0078080bfdd002954800a080467b0006188012c715d4005408c22c010e394c8000261453ac001e080788b0028288016d8a3bc0012080f9710027d88008878a8800160800925008d54800208623cf000038802a07c87c00ae2af3f8014a0802a250ac1bc80280802ddf06528c80200813af30017d480a2607df0001e08880f70000bc81380b73d401b6086398005a080281b004e2c80101900bc00ce0872f35000088802208004cf16b39c801802abf401340809dc30001cc80160800409afd940853a08001f708003df008ebd005401b56400183809940086351d780028080113900247880020854f7f000034800608048ef0275d880460802c0904482c80e4,
  0x8008510092e080360804d050003ec803a02748000204ff3c000061efadc001c081a02f0001ec8090081dc8900009c801a0800f29262508801e080024b0a9d8480600c521250000048076a992c00048021210003c08193a50021a88038080240b000b68800c2d601000640802b3f0026888012080d6310012fc80360a0788006806c7d8009652aa04002e08005779fe580806c0813c3900019880140802065011d80804805f2f000540fd7d801b027c24801a808009f501822880080801ca5092b8885fa080199915e7c4804c0a0584000e08001850243208046080f60500027c80200bfccc00100800ddb001fa48084083b76100011480080805c05000cbc802208064f10053b880320a395400240800aa90059ec808201c7280012080b81300530480540896a25000054801e0803259066060802a080203301500c804a0800259008ab8801608001850c114c802c0803b2d008e54818a080097101b7e08140,
  0xd293500010080d5b500075080305891100024ca7a780074138ac0001e02a8fc004008004a9065f34801a0558b0001c0801d210e90b8800c0d4e8000800808bff0005808006084b33b000034801e0a3a68001e0802b990063dc80460d4370001808000b5080069d0153c10080082ccd7000640802a0815f3500178c83a033a7ac03c00801c4f0017ac81880808243007894804c030054001a1a033000282be900002c0800089080013721a079005e78c8f4005008000c108001330d6a3d002e08004250090f0800609138c00265409b8003a0363e400363f1f08002c08021f5048220802e09e5bc00380800281080033503715500300d53340004080062f0c4674801a237f98009c03f8c000a6a656e4003c080554f0031ec86fc08016bd001f74823c0800067080021d0370dd003c753104000c0686a4001208008e962f5e8801c14e260001809e4f00008,
  0x828c8700079880181ff18800602fa7980024329c400030080013901f620801a1bbfe4014a080038b0116f8803a0800e3b3f5de480142ab6140012080118d00c41880467eb2ec00860f23c0006a93428400140979dc006c080102101b37485e82af094044a1730d8002e43d57400183c2994000c2d0dd400120fc540001a06be9400100f5fdc00360817a4f0019808006082665d000384803608020b1005808800808002cf2d1238801c6129c000200800f5b1b0e80800a062274001e088d623000090805a04ce9c0014191384002a0800617016f008012a4ded4001e08031210504e0809c086396d000248800a080099b004b24803c08122d10018fc8018080067f04146c800208006fd00f428808808022f70019c88072080a6c100b22c809c08ba62500003c8450d23eac04f207d5c8000e0800c91089d7480180821211001034801e,
  0x80169f10b3e480060315a80048080aa4700ade880620800e1d00f2ec800c1ac804012439a7dc02ae02d388001811afb802560800a3101d484805c266ef4024c0801e3d0018ec80b8d6f01400060805dfd0110d08018080010f0270c0800e081e20f00040c809007b04c000cb3db2c003608024cb045580805203c03c003e081c5130005e080100800fd1001bc080061d589c002c37d34400d60802bf300f3f0806c1e5d48005a47d0240030080022300ab6c802c6bbe14003a08026f5016e18801e08146b9000b0481c204873800620802e7f00640c803c080709100055480460800a670111f080201e7f3002e6bc92bc03d40b667400302a67640004934164006c0820ab3000174806e0800ec30c9aa0806a080045505886c806802491c00420dde18003401b21000140276c8002a19ae8400100800ed500153c807e,
  0x84fa710001508098028a8000300801ba714fea081f008085a300174080e608022f7000a1c80c406a1c4018c6a52ac03ce9d68280036cf649c00160800481716e208032080008b417ea480b471546c002208010790041d0806c08015cd0c3468802a0405540044082ee0700004c801c01ca340014171e84005a0817e87002558801805ab380006258ab4003a025b18001e11a0fc0104293c4400460808eb100037880240800dd372cc008026021224013e0811f87000a2880b808a2a9d00001882340803bc3025560824e848d4c026898da7400fe095278003408003a9005cd0804a37cb04002208a1c800021be48c004615e118000e08000c106f28c80420802209001018800a059c7c006266895000160800199011f1c800e08008a500ae5880586ba678006c0ca9e000f008004fd004b0080500800577002da08016,
  0xacd7c001e056c5800da08000e514fadc843c23ba4c005031e5ec005408001b70116548036081009700486880300805df10010b880ac085768f0000908056a4c94400781ac25402982e119c005a0fdfb000420800c2505241c80381f315c0012080083fc5ead880520d425c00423b03d0002c082b08001208206e100010c801c05625c011a0837c750000488060080137b0050e8800e01a2e401a208080bd002c88804408000618eb880814208002952051ac82781a2f6c000a03e1d8000207c45400100c851400200801381001bd4812055a80c02644bed2c00d8056aec000c08004bd4b6194803a312b70002404e3a801580803d19002518800a1ebc1c0048080013d0199ec804808122d500014480562a75c8014e098e4af00000c8056019df0000c080ad5f004178800a0391d4000c080664100114c801e,
  0x130eac005a08005adabc02080304d1e0000221bd4340006080722f0146108042080156503216c801808b014000e08094b50007a080b293ceac00780801f4b01b42c800e085c300006231964000c08148790001ac80061490c0002e0805f9501e714800e01ec88004c08047cb001d70801a0801f850269448016080295d06db9081aa057534036608107e7000ab0816e08004699f38ac81c2080694f000c90801e080469d00570c80e60acb65b00000880d80826a970002f88028100001145de188044080007f080085d020241005408004c1048ea8804c0800f53015480807e0800cb3005c4c80146302bc001e087272d000020801e08006f101abfc803608067450046e88066153ca4000a80df180002080307900951480ac080327b0041ac80421b9888001208018c700225c803808bc4070000a4802808016f71d1d44802c080051517e27c80424c6b08007e0805d5b0066448048080103900505c800c0271f40058,
  0x566e80026040eac00300818a4f000b9c8018080017f00bce48060110a4c002208036d10162788008b0ed980016080027702175c8008039cc4001210109800360ae61c001c08a4bc002c0801da50086fc800608003051c2aa0801e0d3d24001608037df002fb8803e37d0440060080003d08000c707f06d0012074b78007208001c100ef148094080829301037482fc082a74900005c817a07456001980810e2b001310807808000df3cab4080ca09461c700002480240804b430102e48036084e37900004880320aef8c00940800f0b0384b4806e080040f27e930802a080a387000be4803a080016f0323e8807208007510296c4800e17b7f8007808036350016e880060801f01004d84801208003c7740c6880240802b3f003aa081180805afd0009308048c90ae0001208003b307770c804208003d7006198810808000f10895c881140800959002ac0841008404470000e081de8b808401d60ac6280012,
  0x825040001e08000f10160fc806a2b4c70002401da4800a406f9e0001e024d64001e114a78002808011a722cd58809c1bc96000060d1cf4005408000d3080016701875d00240781a4004e0800f43009348806e08084af0032d4806608005f303aca0818a50b74c02ae08996df0000508094cc694800b650e2f400f008001d309932c80e81428fc002008001391c41c48018080eb81000254802a08003d7072218804e0800ad90056bc805201dcb800800801d5302d1a880d6020afc0042084d9800180810489001368801e0803e11000a74805a034cc800a82cfbc800b4080187709e8e080082e70b0004c0802d3b016c68803208009eb00191c8024080609d024b6c801c03135c00320800bcf0105d0802a09392f700001480164e0870042001da30047a0731dc0090080f2db00044480020800191022d0880042349300018bc74200054,
  0x2173ec00e40807d6300369c807a0c0e60006015ca6000ac30c528006e0805b3d002b0c80de085588f000110806c0800b290a7be882acb3cb40016836ac100234080031312bbb88028080beb5000138802476d4300012d397dc003c0802047027b1c802a0800565295c8080320a5cd4004002fcac00060800397061b90803805276000164718f4005a082a4000ba094af3500000c8042080025907b198805608121d90047a480045bfe54000608001e732a8e880ae1b945c00b00b7b9c01200853cdd00003482f4d169bc004208015d7013f6080040766f80054042e10003811a100001c047d78001e0802f4d04f2fc802a08259e10003a8801208040210004a4801401dad4006008006f739f3f480280803b2d01a4cc804808001fd01019483a2080a79300304881d4839e200182080e5a500013c8006070d50003c257d58000c,
  0x802719001fb08062072c0400a0081b9bb00021c80900864787000024801208255f10000d8805c35bfd0015a81b1cc013e07362000b6080a4d500033480ac02aa8c00c001d28c01ac0aaf24012a1149f0001e04b8340108020fc4003848d0dc01e40800a6712713480c6099120003e0803b210009dc80040807e55000b4c8002080035900af28800c1cdd4000420f87a40024080a5dd00d1e4803c44033c028e164f20007e03832c01720809b930018008026080363100092c805208000f108001df03cc91001208575fb00014483540809b450027548042080004908001510891c10020042c80001c158088000208005f30358e480241077bc00240804ffd00198480220801159000f90804a0800d5501091c802ed5cd80001a473e6c007e0800959c4da10801e1064540016080007102bc388030080061f00d72880303ddf5800d403c2800052,
  0xda85000b4080433302017880aa080da5900589480280f561c00080976c87000014801e08079f3003b38801ca425c0003e0965f95000014801e0804b85001a6881f6a3bc9c0056d1e210000cd71388003a0800aa9139044805a081394f003a50803e08352c100006480180800e3b003af4804c080458f000f3c800c080055d04208480ce6c9ae8007c08004cf01524081860823bab0003cc818e148048004805f908004e081e4610001548030080130d0081bc8084037a1400160800101010fc88024233fd0002c65c6a8000a08023c501b81c8012716880001e30636c001e01e528008c2aba70053a0802c77001d548046aae6b0001408006f1007898804c0801c73154a70800e1f6d74003414c2ec0012343e48007408002bd579b208054080394d008a0880220800bcb007be4801203d590002608231d700028c80220711000030061da00048,
  0x8007453876c880a071ad3800e008188330001e8804e0800c777be51c8034080187d01a8148006080043f72877881a4080597500b73080b604054c01b608002cf93d918802a098c740036080008904f328805a0805197000c148046083391100028880060e784c00122200c8002a0804f6d002a6c80080847c0b0000c481325728c0007e0833c3d0000648070080cff700249c801e3cd6c800120801541000bf4802c04a2fc01548dc5f4024022f43400a208005f329c940803c080e3fb0002e8809e080010123af8c805e24399001d66231f4028e08d9ea300003880c4080006b02178080360800bb90098048048080112d419e5c800208005d1008080801208001df0b0a7c801c145b0c003605ad680098080c005007cb8801c08030370036308002086fd4500002c80420597b80076248acc00c810ede401000800b150347048072269988004a08008ef13e284833a0806c7d0057608108,
  0x2c01a40046080078d002628839c080046303dbf0c22804c6200008080047f09be9080d208074b101040c801c0803373086c7c800808046250003a4804808004fd018254800a0801b550146408018092a92d00003080326a585c00c4080070903a50c8020080d4810001ac80485917f40006080028d3d04c880180800199b8e0f8804c69f000000c109038006e084bc0100003480460f7980009e0f5ce4001208022bd000920801808001b708007ed00c9710034089c8d7000018800e08009430023ec80960806341005d4086887235d000861ed22c001c0801b37097bb480fc080fa9d000684801e38eea8009c080149f12138080980e14900012080143b05cc9c80301937740016080003507f9e0802c01f8f8004696a8b40024080062317802c80c80929d6f000014807234dc00000408002576997c8803c080006d1e3a80800208000c50711748028054ccc002a0800a75003d08802a07ac7c000e,
  0x1735b8000a03b93400120347a0005608003d7010834801208001f700adf0801c16519800264864c400ae13757000161ac754004a06193000223b0cc4002010b91400460803d1902682080500800065080015b10ef81009c08000a70b32188258615ff80130c07e18005408001a308009250094b10014182918001608000891294a4800293c2780132019e6400ca08000d313c2c0849e0800955003e4c801408013bb01f04c804208046f9001da8801e0800b110277dc801092c364004e2153a000266fd04c0016080051700ea48806208016ed05210c8186080063d018a8880b89f8088006c06c8100012024cfc007a087e15500005880060800d136954ac80460800755027ae0800c08025f903ce888014140960006c0804f090018088018080335b000fe88070080006104a928c0600598f8001208009e304feb480021008b0002816a9400026,
  0xae854001008001bb12b5ec800e0818695000598804002a048002a080015b061134806e0806e3b00a3e8801c080c8d5002af0801808010f303c66080500800283012dc080240c3ae8001e2363e4001e0800a5704c580808408006bb0024b8804e1b3e8400a00801f49000eac8156080092b0069f082120801d750881e48016080001f1c2a2080321640b40118080305b01bfcc803c08011e7003024803c2b614c000801e62c00820801127001c98808c080080f29b850811a0e26b4022e080edf7000320819008012af1494c0800808a50890000d0800608067850015d4802e8f5ea8000c08fa300020042230002208147050001d4801807c73400501e0a1c003a0800bdd20ee78805c08ee87d0000108028081569100042080d48e815802b00f7c6800d808000a7080016702863900c008010390bb78880d40804c73014b0084600801ec50018c080d80e0430004806540000021d52140012,
  0x8041cb00132c80c208008bd0a64488010080328d069858808a080079d5ed424801e0800859045d3883e409e3a0019e17822400201a79740010086758b00012c8066080013d0b2308802608000bf027434803c0802f57002774802a049fa000060d62ec001e82a818000c6f9dc0000a03645c003c081e5bd000294804401e23c011a0803d210005c8801276fb94001808001fd0562dc800c0807385012c74801e08003370977b080181d7ce0000c080016f131ca8804811bac8005a98cdec00300800b03007454802a29065000160800e350050c48014c6efcc00100805d41000c6c802c080a0b700127c8012065f20003a082556b000b0480183904d400720e1048000608098dd000174800692e50000b6bb816c03f40814d0b00018c80120801fa502c8688468083ad2f000258802c0800c77008ba080120803235018e2c800601be5000040800b89023c88807a,
  0x8177890000b4808c080dbcb001ff4803c028654008208000a3080051501fe010044886df80046149ab400720ada18002a080153d00815480f6080031d2be64885b2a6a6c4009c3f28ec004e0801639002d308014080044303d5c88084030860003a019b9c00560802ddf06d0c0803c196ef800be080904f002fdc80840800b15001464807808f03400680fc24400180801ec50037e4805442808c003008001bb014a1480e408d1ac00040887f290000fc8050057824007e1a12e0013808003fb523eb080280800a7f19c6208110088000004e122dac00660800c4106246880c608031c70007948102115958005e02310c0006080124700f0c0801a08c6d850000748064080014b03b4cc8074080038b4a3bac80043feb2c02a60818f4900022880060d602c0014082dd730002fc806608007db016e68802a18a9e400640804d8101796480200441640028,
  0x82c0800320800223010f5480720418f0008a080099b03ef2c820a0e99c8018c080040700401081243f9528016a1313b4003606a8080022080098f0040bc80066d2048005a0eb6ec005c0eb7bc000a08001e704d5f880362fcb2c006208013670b0f9880840800af315a66080e408007c311ab188064086910001208078e5002184806c0823fdb00020480020800d870025d080460801105033edc800c945c5400560812faf00010080340804ecd021d688026080230b013e748018b0df8c003408003c7189c8480120800cf717991081340d8ab80058080015108d9a8801e0802ea300cf24840a0801619000a5880a0092193300001882060800617155504814e08053ff0024c080fe35f2cc0052080026501e5a0800e1650c40010080006b08000970281f500489e2e8400020807f5b00b9b0803c052258007e080a4ff0074a480160683100006080007f080051703a9d50038484f340010,
  0x803b9f000858801a0218ec005e050aa800020800fd11cc034800407c67400360800a7b019ec080420805bf102426481c2080308500271880540f65d00014097138002a080bfd5001814801c93ae24005a03af38018e09248c000a114e28004808049b5011ec882f4143880027c0804681011fe8803608fcac000202316800040815eb30030f080062f3f64000e94a07800a80665d80066080440902608c80180806b0500146c80487a1fac00300522f4001e12257000063d871c001e081ad3b000b7880540b21800334080003b0883688138575418004408023d50048e080040909bbf00001880140808e51002bd0800608002936ee92480220af5600006080038f1eb1fc80a40eac1c0012080243d017638800c573530000a15384c000817866c0046080001f2e5360803208000ef08002810bb15d006604d050001c,
  0x8001997929cc80180ac7f4001a2b71b0000a993f84002c1f5bb4001098a80400380800a130085fc808a0800e1d11266083540800b7b204838801c0800d6921ce40803c05cbc800d408ad7df0000a081980bf030001808004271c594081840241f8000219f2640016090c7800060a620c0054c82d7c001a1809200012080033ba432e4808808030e50386dc800e1e1c90001036b130004e08072fd0013bc803c031ddc0092138658007e08016f90e427483fc123bcc001008072d700030c802a0800061080033b14265100c675d17c021e08033250018b880d845951800820822840006d436e80042080035910287c800c0805dad0009548042100e48002a0800115080038b00e6dd00320826b99000af080120801c3d002d7480ae0389b000ac0802383001c38806c08024dd000600803802d0b0004008002e3056d308044032c080070,
  0x2cfc9400ae0800985031a28800e0ba41af000004805a0713a8001c0801e0b074220802610594401aa080008904f900824a08000c502a3b480900806a4b0009b4819eba6e7003f20818293001664805e02577000140a9b0cd000008800c081916b00013080180821ed7000100800c08027a708e738800a0800335009dbc802a0800509c3228080e4081e595000078804e0a4814001a45c538005408016db0020c080188536f0000608011e70026bc8064081c3c00ce082285500016082b0019bc0013e080092501af7c8048080144500e25c802008001c102b87480300806449002614801c080002b2902d480c8080055d07781c82ee08003cb8f66f081c00281100078080092f016380808608009a9a80fec805208001a345375080081fa740001c0803d0d000438802619a5ac005a0815aa50033088024080013301a5c0800403a12800b408052450023d0818c13969800240800a9f022dd0802cd35b380082,
  0x807303002694803c08004d5003a448054523d9400780801639021564809c08001a3080037700b36501c80688bc04500984b4000e080b0e100c36880480241a8005808052970324a8803c080110533840080146a9628003674ac7c0076080079f70f080802039ebc00006080294708453c80363f4448005a0806ff1000944801e0800623081c5880160a2bf4002608020470106a0801ec01234002403001c00481b407c028e080009d02b190806a080972b0038f480140816471000f64806c0909c4005e021ea0000c0800359055c38801a0802519002b8480580d674c00ce248d38028605ea4c003e080124101948082b809a62cd000010804608066d100aaac80660800a610e53f880500848b690004888016127374002408047290024b4802a0199b0004e080539f00405c800e024128001602559c000e02b010000a08000b3080027706bbed00560a92b00046,
  0x3709a0030c08043af007888834e0800f31032054802e02c7900078454b60008a2c5cec0032b009f8008e08006b900b8ec800c08075b90034148006035a18003c406dd0005407cf68006202a74c003c080017f00a0b4802a1e3308001008017cb085d28805c08000c70658608022080a5f700e00480060802921003cf0802608f184100001c816031860c00a208008410192c08014213b48007808116db000218805a3ea11c012408028db00381c815e0656b003a64ab3a402840800e2f00a4a4803a01f51800080813d51003c8880060bbc7c001008300310004ec803098ff7c000c08032170005dc80320802f5107de1080b40aa7f80016508f2c001a1205080064641880000e080016f23935c8028080032b177c9c80260800b6511a96880cc927650001c080974900d6f880c80800f070028d8800a02087400240800755007efc8060,
  0x81db15000348803034a268003e2800005bccdec80303f768400241f70e4002e1ddeb800780a354800a80800757008208834208031090429cc8002080048100b48080186bc7b0006a2b9fec0024022e0c000c088c2af00006c801a0404c8000a089fb450000248330029fac02ae1db0780012080eaeb001b8c80420c68b0003c0a90069000008806004512800969390040028080105103a854802604e31000160838ec006c0800b89004f8c805608add9d0000408148019710007e4ebcdc000c08017b30cb7b48008080538700074c802e29df30000e0399ec0096336b080162081cb490001dc806608001a500fb48806c0800c89008500800608024a103dbd48084080302300049c80ca5b2468006c0800527010680803c04c608001810b4c8001a09dd1400407dacb40042080119b203be0804e08009a9390e348032,
  0x800a39010c50808a7c5c0c004412e404003408000a308002d7015c3d013e4b3390003016da30000c08011811b76c880200806d4f005d68803408015c101e33080380802b970028a0801e18921400482547f400524d51100032029fbc002408003cb15502c8046080024b019398803603d494000827d31c0060379094002a8fe058012008246f7000218804c08a77b900003080cc0804c010002e8802c080aae900a8e082822f5bec05462f04d0003a16ec6c004285b9a8003604835400600801ecb00f9e4800608003b904f9e080680800fad00be3080221b126c002405b344001448ad6c00040804c5700b40c804e0800c410137b8800c0801c0907db20803208447dd0004f48034868b24003239f4d00058080a105004440807442ce48009a08018a7010074807e08009890f78a88002820654000a0714300054b0e3c80060,
  0x8003fb035ae88052086520d0000cc805a080074b021b4080480800251080033700d05100181c0e0000060a0472b00000c802408f3f4009e080019908004cd00f3d1027c0811ef3000da880ea115b8c002408053f3020e34802e0cd500000cb16108002a08002810181bc801a08002f90d1ba080460817c590001a4805a0801d89095e20801808000b5025f5080240813019000d98802608024df0059a4802208fb67d0000188066080ce7b000ef4819411a5140226092f347000018817649a3fc005a081a66b000c3880244d093000480802a4f0096a080ac08d9ae1000018807e08049e102025c8150080696b0003b4810a080345704431880e80816ba10001f880129dc59c00024345a0000ca8b288001e0832d9500028c80a0085bdad0000cc80360800ac17d8ce0802a0803c53047d248002080229d003418804e080005328189c819208004553d09a885140800e873275a080c672261c00080800b6501422480183b113c002408009850366bc802e,
  0x800fef13e09080d2080010d020cac809e08025d90039d080d209b70cf000014828e49051004c0d883d00066080016f0101c480120286e00008080141b072d10800a2c30040014037abc003c08081c70012a4800a3ac218005408365b3000060802408000b5908ad8801e08d744002008050290009ec800c0803b2300220480962d3a2800160804b1f00051c800802e4bc0156084a9cb000110806408037f7001d28806c18aef0004e080041900d14c806608000532b573880f8080281f025fa881202bfca802580841fe3000068800c081c8910002308070080011b080032901497100aab61d9c041a0805b970011d8800a080bd0d0003e4802410a88c001827174c0002081e4a30009f8805e0800287007a64806602b6b000180808951007380801208046a900e37c806e215c80002808003a108005ab005011006008000590e931080ec0800fa70140a881c8070828001e080166f0121c48028020f940032,
  0x13c2f001ec0802f7d0017b882ac080035b0055e081dadbaa6402a6080025900cc608026a40fbc0010038c640032705610001208028d906376480b401e1940010022824006e08032b70029c8801e0802d49005e1c803608005ad002e6080060e63cc000498afcc004802be3c001e244740001408018b30a4f6880240800ae501f4f0803c621cb8005408038470004f0805a0800065080007f0649f5003c081000f00036480040626dc002a60da8800325eb67c0012027320003c081572d0001a882c80cbfe800da05fa4c04e4080116901e6cc8080082b03f00037c800610000433ffeb080281c2540003808003df00b270800436d488005003c1a80006066544001e111ca00018080036d00b83080120222ac003408008a50027b4803ca2bde400080804ea102660c801608003012940908054792fd8003210172c009a,
  0x529e000e606b29c0192080181d171fd0801087a950006008001cd0800427016111002c76325800280ffd080002080d5c10001cc801c060d2c001ec307500038065bc0004e0805f3300043c804e080017577201880b2082c5fd0001d4803c8fe344001808012310130a48012080349104ff3880120822b13000504802c08021a10008b4802e14d180003608a929d000054801e4dfdd8001e080e4e90002ac80c0080565d02600482ae099ac002200800623265f808146080061105f17c81d80803e870143c4807450a83c003cc335bc002408000c1066ff480642ff5a4000e07d18800dc0800df3148e00802a0800335004ca4800c1dc12400ba08004e109dfe0802a08000c56e94fc80140802ec3000eec80160843c090000a8801e04de44000808053f50064b480fc080025f00f314801e15d28800483409a8004608000e56452048060665ea4002a080007f01cb48803c,
  0x8188b9000b1480169de768005acee1dc001808000f10450cc80020801051016fd0801e0800c25015d24801c080085907ba2c801a08002f9048908804008008bd00b17880020820717000244806408015c100468c803c08013df0288fc807213a340004e08fcd0d000054803008004eb06c1ec81b2031720000a4c4874008008981af00002c81f2081297f0003e8813830279800e20679ec0054115584006c08016151355c48048080953500ef9480260804be50002f881c23b1fdc01306abc0c016208001a306f7b0803e080062b08aa0c800457977400263c9f200082080018d0246548024587bbc003202a0b000720800d8b264074808806344400020806b9f00dc2880040800c11187e308042150dec00d20860ae1000258805c080042517db5080240803455029698807e081f58f00032c805e032b5000200401f0000a0828af300021c84d60801675000c5080f0080874700025080e8,
  0x7c44c8009a080025f006f0c844c095adc000c08037f70053d48022a9200000320810a0f00410c801004520400127dcb6800d408018d700a0f0803a022b9c000e0f32e00024080014b0357f880060809ac30017b48046080c3b5000240800e114f14000c080064901726480289cc78c015c080302302577c812208000a30800313064241006408007553ac818800659c124002c073684001608006b90165a8830c01ae50011a697b2401fa080009508005db02a6c9015a080065b02291480260800301538a48800a081649300051c806608001e701e8b880240800517968700802c080087108008ef001ee9001008009713331c880140800047080006d605861002a0aa73400123cbba80046080003d0c17dc81b20800b29028eb8801208016f905f594817a041d20023801cd700020080065500feb0800c18380800de08026b30053ec8094080052901fdf4803c32c22c015e080946300fe0082da08002ab12a8e48014,
  0x80080f014b8480100860d210000848056087cd9f000028808402ecf0005a0800e4b0030a48010080219500401480420915180056101d640096080007f0da5c0800414f4780012080158308d8f48024407e44000e0800b119b0fb08010080014b19de50807408000bf2937c8806c0478d0001208001c9010c0c82984323cc002c1af9d40048080013d08003df01e6f500401fc65c005a080977f001920801e2f5dac000e0a3948004c08002390550b08014081da170007b8807e03bac401860803e1d00fdc082c808018b3022b90815c6ce328005c4fe2c0001c081ccdb00025880a80800095055ea880324a23ac001006549c000608000fb029568800c514a100050080023b08003d7010b51003a01af04000e0924e0005e0807e01003f6c802406a2e4000e08040b7003a4080360800647011c54815a080094901a160819208383c50005dc8002083ba9d0001d88024080049d0045508204,
  0x85134900003c80505ce1bc066c16256c001c08001a301662c800602f80800140278c001184c4850010a42445c003a08031a9042fd88012100000d080001d56fcad00024c32a0004608001af00ec64808c2f69cc00280326c4000c087d2130000548026080ddbf00017880b20b6e2c00620800419094e208006b8750c007e08006d90020f880400800751006fa88018080387d001818803801a2580004247050001808002ef02ac00804e05fb2c000e0801a3f0150f880940800ad9423720804809079e100003080240ead0800020aaad4008e7e3e8800ce0813b8b001e14811a08076690113a887a808008cb020fb8800808000950b678880e808005ad0188288014093100000a08003b9484f8c8066080271702826080780810c9f0017d08068080025f1399608004080890b001848802a08003a100b034803c0801b650011ac806204a9c800248bd18000160801cf9002db48008,
  0x81a797000618800c08c970006263518c00126a65380046080191500c144800c7cc914008008000bf04a06c803c0b2244003408002f50563c4802c080081500356c800404a8a4019a08507fb0003b080480920e000d208004eb08007f7003c8d001c5ed8bc000c02b50c000202d5180010066e88003e0802f8104612c805e0826c0b0002708062069764000c08224b90000c483e808074150002648042080007f08000890a46a102f003fec0004c08046e5003e8880966bdcb4000e06a0a0005808763690000f0805a0800d0102925c801436ccd400168dc0d8003808380b900006880100800cb9002208801208017a50d70ac800808004a91c726c8048080044f0044bc822e0f435800581e5958000208001010374ec801cb882f4002c08033c1003a7c806c857b7c000415975c0036080492b0136f8800c0800e71006f90800ecac2dc000ab1f1e0007e,
  0x84fc840042082094b0015d8816277a75c0012080026b00e6a0800e0800dff103e94804008008f9006d2c800e0800ed1014228806008188a5000158801e0803eef005fbc801608000139bfa00800e06e4ac004c08395c300012c8068080153704fe8c8040ce43cc0014035414006a0803f59048f00806e080c707003ea4806a08000c104f830809e0f524c01aabddb4004c208019c700172c81380803aa900263c805e0827cbb00045080202af350000476c2180090144738007257b0c4002a08b0d2b0000908008080047f003aa08064021f18003208037d50081ac800608047e100429880183ecb58003a0800e1d5bde5c80120810c6700066080a208086a700279c808c86a2a4004e0802ea5060218807c0804ab100045080b408402f10001088008c07d080136080155f0017ac8008082cc5700005c80c408028d9003dd48018080814300273c80245c80d402c6080b0cf000170804008000530800137070f510354,
  0x804513001ab880448b0c3001b4072198024208010730018148096080011b080029306a9490010080079dc746e8800641fc7c00c2135e18005e0800e3515323481520818b1d001c48803a03d10400382883bc001e326488005401e520002e0825e11000324805698cc18001e03a9e4005208035a1000768802408002770ca590805a33f89400b0080199901198c8348081692b00010c804210358800be0800067080016f1a8d9500483f822c00781d84c40014085bd6b00029c803c052dec005208006f7002568801e082bf0d0001bc80560813bd1000fa08244080226300115880fe080033500653c80be08003290107a08018080580f004950803203017c0072080bb4f000358801c1b0d5000320863a8b00017c80be080001310545081da0800277050acc82f60886897000070802e08003fb8eef6c801a2281600060080003d05d3e080721f6a2c001c08001c9080024b00a83d00080d0afc0034,
  0x800101016ba48048c0fd3c000406083400180236ac0060aaab64009017fa540072247ff8005a080007f988fa4803008003050f9dbc800868861c00240839df3000694802225afb800380809e330005388004068430014c02339800580800647023658806033328801b20801273002e8480a63f160803b00807121000bf8800c08051110015e0805e8c92d40054988f74010405dadc003408002e7096a14803e0807fc30087d0804c08024dd00be08804a0e1de40088464ba40074242c0c00102bd874002c054f94006a01e5a000b608000a308f8c48084088498900002c800a213d68003608005cb022adc801a0800f0700baf880f01989c8015a26064c00320809e47000dc0807c080014b00da2880a4081997f000980811a0861c4900008c801e080384b0013108094080033b0078a88006022e3c0036099a50000c,
  0x800acf46f4588012028f5c00300806f17000f3c8162080009d032340855ed0443c0042441900002c080015d080095f00aa690088082fdc10000d88032065434001002f5bc008a9996000002051eb400a808c6bc007e2e75f0005a08006b91f5d0c800408003f17db50c80180804de102241c800817e7240036082a5b300035880362e3a3c000c08009adbe49fc80b8080096b0020ac803608008e1008a78801a08022bd00e824803a08000df883bc0803c0800737005ce880380a58409000008800a08f0040068541e4400060836d3300008880280805f6502a7988110088d48d00002881ba437d24008c040cdc00a2080058f72dd188088261498024208058270007ac80a20816475000370803c0806011000a78804095d3a80078080402500adb880440861aed00022080b2080013302835c806208091f101200880460b9a9c009c0574d4020c08008dd229d1480541600fc00d8,
  0xb63e74035a0801f99008bf880060804ce10007748030ac0adc001a0800463084b68802a080033d00687480360a4ed0d0000088006080082307fea4801e080077300b8608034080051530f6a8804203569400380800e4b00a24c804e01d468004e080013707b14c800c406304002808022210157148024072fe40018263f9400ce243d1000340c181800500535e8006601caa4010e1be260017e0800025080003b68be0d016416a42c00660806a69001150825e8c866c01ec0a0e7400cc04fbd400060801615003db8805208023f300194480b410052400021ff508001025717800800801565004f7880720803d97006434800a037590001e08001bb0efa6c80060802327008b98801808006850231d8801a218df400340800097053fac802602d1f000485a1540009008029f3001be0800a080333500d89c80fe08002e70075b0809a07eb7c002a,
  0x8003fd07cf4c80700801f5101df1c807ad4630000100800727006360800808245830001f0814208009a3057d8c8144109d7c00e61e43d80004020a90001e0e81dc000c08009fd0017ac80080800e870034cc806420eb0c0108100002f257004807a025f4000221029b4004a161b78009c08873000ae080121f00462483ea0808c8f008a8080f608004ff0051f4801808af661000094800418de3c000c0911ed100003c805a0802429012ed0808490d218001a080118d11140c805208003df0057308012c01044003808000fb021f4c803608434890000708168031660002409cff8d000008804c63c900002ac23ebc005c08c525500002c809c080023908002e303fd7d007c0801ad70a25f480062498e80048ccf798006e9f8f0c0070080846500e79c800e08002f500625080ca082b60d00021c80900800cf7271d7c80b4124f7402586b70cc0086042b18017e,
  0x656f6c000c1042dc00281a001c002a080017507845080260803847000af48082080c66500180081e808000b50171b0815c2bbf9803060c781a700000481b64000002a46d98c07008005812416e0803e02c22400280801d41005ea4802c0802ee7007e74805212c5280066080622701fb9c80020d60580004080215b002880801a086c56900010c803a0af5180030075468003c080014b293100801e165b34000c080098f1ac67c8026080597500bfe080b8ccc93000bc0801feb005ea8804c087981900012080141f419800fa080c06d0002ac80980800e7517a9bc80d63a8df80024080275f002b2080840802ccb003af8803e02ea3c00cc080017b607c2480100e187c0012080046958fa40807805e9b0001e08016a915e82c8006aad6a80006aca9c402e208098b1006ee882c608233830007ac804602e020000807355000180800061080035905c7a100040817d2f0001088002,
  0x100001f08000495a3c59002a0800b9b0018748124080823f00087c83da061588000a08137b900090c802c08001cd4eb05c803a161778003c08015f709cea081220800a617c8f1c801e022e2000520812faf00060c801a0800a8b734608805a14f96c006008003e5071384805e08000710d735880204b6658000a08009710060cc805a080156532f550818604509c0014047edc01ae2943c00012083412100018c803c78b91c004a2966f0000c14a2c8000408000e90531f0819a59d0ac00be0806e29000e40801e0806e8100075c807808002ab02c1cc809c08010390034148008022ab4004e146db0010603ed0c033272c7c0002808003d769dc50805a077484000208005ad08005c90041a9002408679970001f08018080ba410007408016080512301a5148072080089bd0083080b408008210031988024080d177000600807808306f70005d0811c063788002a08023270ef63c8016bd15d80026,
  0x800a6f0042808042166f4c015a0801079042d6881580858b67000038800c08006a100a780801c08029a1083e08800e1b86140012075b98003c02d7d000461660d40012233820001807a190006c08007b508d3d88096074bbc001e080010d0b7570807a08855830000ac801e080003b07c1c080a0080003508001b7098a0102ee0816255001f1481321000011140340801e0801ca5005f9480ba0f05d004383e5f2000726b813400380e672c001c034d4c00200c7744000634a4680034080e01d000c6080020808225001f64801208010a30718d8804e41a3340012ac58d80066081b469000154803c081534d000244810e080011b057058802a4ce99400340802dc5003bdc80aa0a24f2900000880d603066c01bcc84b7c0078262f5c003c0802da10009cc807e70cf80002c0800c5f049168800c08e910003c4dee38007e157f34008a,
  0x76440000c0802755028f68801ea0575c00ea1cc0f8001e023acc00020800355080078b00525900a0080139d12bcb88014080c205004330801e080df5b00017c80e4080006d07217c8078189c44002a080012505ab18800c0801f99003eb0801e080409100c7048114080017b08004fd0123ed0096851f0001d8043e90001858f9e0003c080a1750078488060080004f0313f8805c654ef003a20de19c02743f0d2c0018c9f174000e0262d8001007d8c80018196668001808004fd0be2d880080801f8506632880220800f955842d480320800cb901228080722d6c7400280800ce3001164800208021f105cf088018111d480082022a94001a0829a070004608028080064900c2108002080385700151c80340800b1103de24803c4034c4008a146b9800440707b0003a075e3404b60281d0000614706c013a234d10001e080021d3e7764817a,
  0x8005e708007270025ed0024080098f020e74802453544c005a080063d03dbd880ba0801f1b002274800e080319907f22880300d02980084080065323b660802e0a7b5c004e0800665003f18818c084c73b00015080c20d4a34000603d580001c01e1980044080011b00f8c080a83dea90007e368b6c00a608000b506e89880200800359dc1d98853a03fe6c003c080048b00c83c803a0972bd7000018800c08009c707e63080c605430c00242fb56c002408003b9004704800e038a5800227f0d7c001a697f4000a0080e789005580809008000f1080016100f8a1001a03c43c000a08007f72a9cd88060080018d0e56c880440800977005db0811802c520019e09aff4100000c805a08de9f50000308002a3a9d4008208004550e7588802c0fc010016008062db000e10821e2a6d4c002e08079570003d8810408000b3015a10800608000ad09d75c802208019cf002820819453aa8800dc,
  0x55ce3c000c080b6630056f4807a138268000a064be4001a0813c0100281080640803a6d0005b88006080076103a08c80322429c80082081870d00069c836e01bb08002a080665b0005ec804e0800be90073488042080615b00057480487ca3e4036408000c504836c803c1cf1dc00420808fb700b9708032d1dcf4000401c82400ae08013c3080328801e9da2d4010a0840f6d00033880480b54c80078085491f00011880460800ab501b60c801206a8180084080006704ce00803e04b9d4001208003df24f2208030104900004c083054b000978809608039eb04cb84800e080281f0400a082d004ce8000900800d8b007960802a081a0ff0001648004507d440036080dabd000198805a0c171c0032080007104738080c4080175d005388803ed1368400b809fa19100000c80546d0b6c004a42cf50004c0347e80086694ae403ca1c8228001e,
  0x80526101ef90803c5c4078006008086cf00844880cc08003012e2b4085d208000fb01183482b063888c000c0804faf00d68c8056080156b002e28802a08001d316d01480303cb0e4006073109c0042080276b01fb80803c0800f43053908800a0800b5737c9a4800e9bc888000aa5b934004a2a04d0001e08010930011548036080183b00c358802e04a5d400480f56f40026028130008808a36390000c0801408034ff0075988018690968004c08074b70012308018042d20000c0716880072436e0c002c08000b30ac1e4801e028f300016080096b09f09c80500822d1b00058c8078080fe0900015482f2073fb0004a080079f015f8c800a02728800560803e1d05894c802814351400180800f5b08a27c80660801981051f9080a40803d7500a5b88268898de8014001df3800b802c478006228ec74004c08129470007d4807e08037ab07a7f08036,
  0x10000131e68e0817e0653ac000602a37800660800b5d0c9684801a0470980016087114d0000b480500806c65002314803c080016708001fd0f71d5008a080142f00a880802a0800f4f3c3764808e080c3c7000570800c16765800240800aab003390801e1e030c000e0808c530002688006082c1c7000064800c046afc003a0b07c000321f6e2c003a34f908000c0800fd14cee10809008012b301d6708006082063b0000b480da5d109000543074980184080235901f2c0800e81c81406e4080202d00ced4802a08196ed001b5880121849ac00101af85c00360801541001f0880d86b902800080801b65003e38801c080033701446080080811c770017f080364fc3640024080166f001664802286c0e80002976e3400245cb714000a0800fb50521e8802c01c0a0003008003b30e57c0801c080017502e51880aa0b4dfc0036080046300ee78800408001eb015fc08018,
  0x8024b50018d4802a1a6a7000360807d6300041c809097e8b4002808000e5041124806608001250a44788056115fe4004e146440002208082c7000b348032080258101232881b001c10805c4081b7c700041080ae01e98c0010080ba0d001af480083d1ad40034043a1c007a080cdbb003428804c08009e30064b08024080014b08001e70678d9001e0197340030080f28100048c804408353ff00017c800a08000e30b6850800c0801367002988806609813c001803213c00064565d0001e6a71fc006024faa4000208023b1005590802408002090805d880ac080fff10000f08078739380007208009ad2d561c80900802065001c2c8072081259f000d688060b62938003e050104005ed90920003808005fb014d70801c0817e15000378808c0803cb5005f2080220468cc00980803c2900e8ac804e080079f0054d0810c08248ff000078808a866ea401a40800841ccd70484be,
  0x29e398000c08000ef040680803008020e70014a0807801fef000fc03d5a80006080321d093eac80380393740076053f1000120800e6b005c94802a0801999002e0880ba080088300cd7480f2aac30002800801091102c00804a0800eb70a2f64819608020a1001a4080fe080363b070924800a8ce3b00062607d44005208002ab08003cb00b779010a0800fb300e61480300865c6900003480101fd9c40008080137b001ce4800c08003f1017bcc803a080031d01fcc8801208005db872f1c803c9b69dc00f2019828004c080012501098080741ea1980280080134538ad68847a6fe3ac002a080139f01ad3080e6026f6c0024080497300262c80660e0830004008008ad05619080300800bf5001d70800808017cb299c80808a2277c4003c08003e5003d248034177564006c080103900624c802a0801e2b006ea0804e0800955006bf480980d6eac000c0804f3f002ad4802e08000710800097173461000e,
  0x8022e5001764801a080006d08001df0727d1006c37e60800465ebe1c001236be3802820805fb3000cfc80d812042c00c20a2216d00001081320837f7f000134816896838c02260802b27001e3080d40804c73006fb8800a08000e57c545c80a808009074d9304801a5948f00004080001d080003dca4029004a08020b10a955c80165393e8005601a374003605d350002e041d0c00b405777400540800eb900621c80140b45e4003036c1ac00127ac3f8000c080075508007ed002061003a01ad9c006608040f9020be0805008036d1003740832203b424004e0807c31003720801e0800c413d9c7480243505740002080152b002b48804608002dd080038f00a4c5002001c72c0060504cec01da02760803ac0800251053040801a0fb3cc000c0926427000014808208010bb007cb08050082c30003c0800373895f58801c08011a7052320802c25e7780042585d240016,
  0x34f26c00d8bc7e7c01fe08b40e300001881640804e35002da0836408000831510c8804a14c9bc000c035b1c003008018c1003cc480060802eb10004c08052080a3210015548002080276d0054588028080062f002958801a0266bc00041c854c005c0807381000634800a08004cd003540800e0824ba70000a4800a080035933c69080b008008ef0037d0801c0b7d98004e0802ba9060f548054329694005008085fd0018648054080b69b0009f480ba080036d05dd58850a02c2940300d25024000cabd80400280ae564000e080749b00196080040cb748006e0800883013f3480b4079904003001d4340016304b180042a190ac00540813ee5000144801e080004f08001330797a1001e1e77dc00120800043043bc0800c27d938004e093aaa900003c806c0801d4b00d53c804a0828ba7000220800a02df9c007e080137b25fd1080420800c251626e4803c4131840018,
  0x81ac5f0004408292081c19b00021c812608004690715b080cc7703b8003c1608c0001408454d300005880104e0468003208000b50800209017105000608004a38987f8801e0804bf703d25c800c11189c000c158c14003c08000950800199020f8500040801b8300c024806803691c001e081a7d70016108094d8664802ca080a59d00234c80260818a87000638801e60accc00be48141000803112d001f8047260007c22ccf8004801e8e800022d82c4003c6b7464001609dbf0022e01ca4c022e59f62800120800f250010bc800279e7d0000c08022210023a8800c7f48a000540801669001858808e08001370c669c8054249b9400186b9f64003c08015b500e7fc802c0801d1b002494817e2e765800860807f630006748006081b90d001ba0802219eb94001a207248002408101bf001220801c0ffa98006e080025908003290073fd00dc,
  0x440ab000160803cbf0654b4806c08000fb05d744804808072cb00bd248048085232b00006c802427f414004a58a090002a7a200c00ba05a3e8001825da98002e08e126900003c81fe0801f990907e0847c0528880048027088016008024d9009e8881509478f8002c0800239053920802860edf0005c01d738002e3d5cfc00363d5b7000060e4534003e95b448003408042290058e080541685b8000e2bcabc000c02728c0030da6e6c006c213b44000cbca19401560801169026be8805a080ad8100022480a6080089b1036c8804a08324710000a4809408000ef07b6cc80141775d4005a78155000ee0800e270033cc80e6082327f0000c88202080234500b334801a3f683000b80800449064fe0815e52a62c013602c2c8001808005950bb75880389100e8000608002e301cf848016047a600050,
  0x1fefc0092af5040000a080d321001dac801a1d08a802aa08508ab0000e480d8a27fa402820801349004650802608010b10eff848006080085f0249f88064055650001202112c0026080029523cda0802a1dd5fc001208003df1a0ba8805a081fc630006a4800a4e76e0000e08017cb09ebdc803002ad54000cc11e4c001c0801159030384836c098ab400020804d51000f288018082335f00086880240800049030700801808006d300b4d08018080008308000c50341610100080028d019260806c34acb8005c0804bbb00aab0800608078a100328c802a0ad770003469b6e8008c08004e1047530808208005fba4c28c80740839e75000154824c08004cd00ac54814a0378c800ac0804339008ac0819e47cc3401b80466340096025a38003c082aa190007f0804e82d20c001008002090cce4c802c065f74001275fd780004031950003c0801c5503c94880a4,
  0xdb886801800806cb3006168809c0800355024ff08042883a4c000818f224001e09eda0003c079f58003c080266f0012d080ba08352570000a4807608003f518045083f2107774000c5af11c009a10a8e0002008000ad3639e0800c0a66880030127078001e08211070000dc80280d2a1400144f108c003a05ebc0003c0801979001668801a0800373373e4c82040800b5700ccec80cc50c7d401cc0803fe90047648018080008b1eeb5c800e3b5670000a0e4bac002ab6491801b808002936b6998808808591ef00007880bc090b90035832ee0000b00800151012520800c08008410136b880100811ff90001f88018084dae3000108802408009ad852ab0802c0841aa90000b8802e0e3f4c002a0f44e8000208047830008ec824608002230a32e8812a08046d300129c8074080011b15c61480480a261690000148046529e00000e0b8e040040,
  0x804d590236048054080c31100063c8044030014044a081bacd000190819808001a5080044f022f01000610f96c018608001fd00ca18800a08002410187bc80080800107080017501dcfd0058cd2abc00368811a800184d4ca8007208036f700a11c800c44484c0038084193f0002e48004082c7a100017480320800a8b28d120800a08008dd26e02c802408284d70004ec8084b1c0e400060221d0007208002e3004fbc80ba59c868007e0604ec001479c0e4001c33f78c001e0800d8d2559c0802ad57a1c004e0934603000030800c0982c8001a09d60c005208004cf262ce080fc08000f10148c881280802e01012b38823e08003ad08006cd0089dd00960846175000270801a02f4a4001e08000df080067f010901000c01a3f80078080061721f5d8804c0800a7f002460800e7929f4000a0801a7d0097b08276080262900633c81020800a6fa8174080020800239147b8c8012846f98007208028130009a48046,
  0x10d83800268cebac001e08045d901019080ee082595d000b04809e08013f9016e5880882af5b801260800059080006503a8e5006826a0f40006384740001808007eb004a508006488644000c1a674c001608002dd00b640802a080037136a17c8018c3bc4c000c080c9050031748014c6166402b6081b97f000cf084e2c818440036086ea000428f92e400125f78480046050c7c002a0276a8001e08001d303f9fc801a080033539f0588070087aefd0000a880bc08003e5009bf080a80801c2b006d40800a51d98c000210000a72bed28801c08002e319ab508018080011503a140807a5d3cf4003c080259f08b954805e08e446f000018802008008e1007b9880120801741009fd4800c08037f103300480580a3ab6900000c805cbf7e6c00520801da70fba30808a515e14008c06294400164dc0e8017c0804df90091c0803008009550145a080ac08006650b35f8808a,
  0x8dcffd00006c808008104cb00040c80280803259009ce4803008001df022efc803001a904004a080044f3d6808803c0ac870001604440c00720804b0b008b2080740807807011e2880b208000e30a0254803c08cbbc00a2090a7c7000018802c0800043080007161ee81004c437c5800240800ffd00276083ec5c5e2800760a401a500000c8026080a8c1000190806408001330344b880660808db500356480240800bfb00659480c8080096b01e0a48016081bee70001688012080017f3d0704802a080022d13e480800205eab40120032a6401fc0601ec003862510c008813dd3c00ae0800061080052902ce09001aa98314001e108e98001e04b58c003a0818289001c68801a028544006acfe040000e080175d2c1044802206a1a000aa7c8fdc066a0800095080017b0254b9001808019491c83488008046c78002a04adc4000a080d29d0006f08006106b0c00080804d2f008524802e,
  0x818a9d000ee8809608658db00005480022e12e803b208026d50de51c80200803c1f0138ec800a0802275003120802a080562f006924801e0802a8b001ad080240801d9500a9388008080f1e7000268810eb9148400c0a4b38401301337dc022a080259d09a10881c82b1f08004c04efc0002c08039e504ab48800608ff6ad00001480786a45dc00160800a1f1317c0802a06c4d4002c826eec00040f680400120801ae300115880f8080903100054880222258dc001e08016bd004f68803008011fb028fc880120800167080019900c2650024083920900036c8036095ac0002c0800cb50052b8801608002a108002f90160d5002408005157afa6c818e08019a9056ac8809c0800617273a6083f001d6c0004c6c433800c8b353e80168057278000a0800fd12263bc80180809445000c84804408825c7000064800a0b5f68002a3d20cc0006b74c980014080033500e4a08034080015d613ed88036,
  0x8e7611000068807237a864007008026b300063c803808000e308002b3048f9500520800529041340800c08025810108a8800609b7e4003211bef8003a0800dc9006e04805a08025cf0164d0808c1785380036622a440678080844f0038b48022080a44d004f988006a2d0a4001e01d370003608049e1005754802a1a82300018da65e000060800e2f00141c800808013bb0023fc807008005a7006e94803808004fd0b417c833c01ee6c00360808105008d5080100808f4b001890800c080010d11dac8803c08334f90001e0805c08108af0000e8807e08179c00060921ed3000020801008000e50d0d40805a0800edb2263d4801e194010009004d370012808ab6af0000a080360800dab03c8e480400cdfa40078083a9c00180804ffd000bc480260924c8017232382c0062080d4150062608016085bf5100021c800c080094944fd9c80080842737000514805a080634100809880160936cc00d2,
  0x8d84c006204abc000820807939019344800c080670302144480200801a9300097c805808100f100558c800c080026b006f0c8024080103d00711c8090080152900405c80020800d3d001ed0801808000c53df600807e0801aab206dac805a08ecec900001081120801a030d470c850c080121d0995848084080062b0138a4803a08000b50424c8800e04f6f4007208007eb0e3218802a080828100071c81c059d0b400720807a2700036080f00808c1d000300801a080747b00076480ea08074890174e8804c080018d009c6080849c26880014b5577000120806fd30026a4805a2a510800280800151080020903ea79015e346d0c00461cecc0002a080569b0035ac80020af565b00000880461fa2ec00480802d3b01914c824e0800f67006e3082b208032cb001574803608092c300146084000815a0001a18cecc00281670f4001a0803bd1009b18807608008efcd00d4801a0d2638000a08000e501f704806008051c102ae4c800e,
  0x1bdc000720801d710146fc801608000a7080010706b0d100200803079000670802a080049d0a56ec804608001cd08ad508060193a70003ca1ce08000c085e54f0000c080440801c4b035db8803405a990003808016bd00f0208142080187f05b194809e08d4b670000208426080015d018c7c803a03b220000c7230a80030113fb800ea020b14006c7c87ec00aa6ed728012c080007f01eb9080462d7a940078080048b03b5ec8084083b0c5000174802603f5c0000c080070900ba28805208015b5004be4805a0800611953550805a08009eb002d54805043d02c00060802beb09a9708022b7da4c00360fc3c00050041da0002208001a5080022301d5a500ce0800fef003640804608002c500c5dc80c008004250218f4803e1d95d800280800239415728809809702800a60800595a6a07c871c080007101f504803c02213c001e08000a70c800080160801073010c44807e080cfc5000228802a,
  0xbc1e18003008000ef080020b03123900d03e4108014c080f10700101082920527c400c808024cb000a64802a6a2a28003a0800be9002724800c0800a7fb22a5c80d8ae582c004204aa78000e09988c0024045fbc003a0805dc7000630803e97b86c005a084050d0001008006080011908001e70d9c9d00400a5d4a700000c8026b5cf88007005c4a800260906e6b00004c806a0259f80128077c38004605b6a4019a49be3804f608132d9003144801208000a33e332880500add0800160802a97004a1c80140216a4001c7ccb24009c083ddb100059480183c897c005a0852a8d0000c08038080006b0800301064bd10072093ed4005202e3c8004e08003a9a098b48012080152508ba888044080359900158080900801efd004760800c08006f1d71868804208663bf0001f48066a6c148002a0801fe100158c80721e364000240802cb300c83880400800aed02f56881dc,
  0x810c3300023881c6080348100480c83ba08003d70c7ae880240623d000b013a7b000100800f6b03ae3080020802f41017efc804e08002c52165b08016080179f0ae654800c08004811a38ec802608000ad16ff008132024afc03121da518001c080008321dbc08030025260001808040f7001230802c080dd5f0003688034080010103273080140800ce5005bb8800a42921c00020accd0003a337d7c0036600ff0003857cce0001e08bb4b100001480b40802afb01304c80280815e510000b4815e66337000fa18e28c02120806155001bf88016cea1a40038049bbc004c2cda8c0038080521f00062c801c0877a7100006c803608000c7020970836e01fdec0112082add50003f0802c0814b4b0024e8801e08195790007248010083487100006c80541183bc0042b91b70001209a1f4100000c800c080008b0ccabc802c084c6190003f480240801c270061ac80760801085001bd88020,
  0x268f94002a7fa3500016826f8c000c080a9870008f4804a0888c69000058802a040ed4035e080022d5b56d880a808000bf023e3880023e71f400662d8cd8000408002c509462080183d43d000620804c0d00058c806c084f57300027480240800943026e648018087c90900013c800601f5b0001c05482800667978d40036080001785b8a0812809e0d510000108112080109d02753481e011be3c000208c00b5000028803a4d6784007808032ed00066c800c08000597734548020080ac40028080156b0038ac803203e348004e080a0c900422c80de1374e002a4080008b08000e9042259020002cb280016080317f058b3c800803b09c0058080004f03549c800e08006ad0d627080880800e57008640801a2d65e4000a0802fab00058880140802ae30693d080466febbc001ecaaa7800800801d3f0160e8800a09b677900000c8008080008908001750798c5000a080015b00e010802c,
  0xa853000880804ed10005408084168618008a08013570036848002a461e0005e0806571005e8c80380807fc3000dfc805e08000ad22de088006804e04000c0807087008b148060bf9fac00500591ac001e0b024c1000008809a0c7adc0044048ecc009a0804a810250c88126080275303bcdc80aaaf8f68007808000c708003f501ef690126021bd4055821909400b40801f9905ad0c800a08000fb030c00801405a57800040800097021c9080060818805000474802c091ea0b00001c800408000ad08001af08e7ad007a04ac90000c0804031003cf8802ed6e33c00900804a03040c44805a080026923fe08804e08002570daa8480c008003b30dc284800275bed800300800371080045500c659008e0806629011e44805608026830bc6608052034c2c003c080955f0003b480420800209017c4080e0080189d108580801e047944000a0800c0b006e7080e40803a5b003e58810e72018c03ea0801e13091998801a,
  0x17e0a80360569ba800880820663000078801e080010f0a4934806e08009853e87808030117220000c4ca018001208007f7001e5c8046053da800064f1544004e081cba900075080440802e030102e8800a080051b10e99c80128bcd70001a1d9c9c05040b8f4ef000004814a09690cd0000208004089f2c3000018804801fe180074019820001c67e3a8000e44f104002808015050076748012080009d08000e3423ee90030089f0df000018805a08041f3001f44800c04185c005a019c0800180802cad078b88801245ad640020042634000a062a30003085bb100012080045d0800511008305000c080089f70dc64801a33088000e208994570000fc8030080103f36465c808c01b5cc00822badc0003204726c006ca31ca402641209a4048a04630800860835abf00007480220df87800060805b3d00027c80c8080729b00e0a48036,
  0x8cece0002c724d48002408001fd352640802a0800f25202bd4802a080c3cb0018b88088552918005a08002e336ef34804e24dcf800480800ed50018d88126094271700000c80e6026270002406254801440800527003640803c100004317c9f8831c0278d0011cc9e908004e02f80c000a08010f1018f48802608013ff003994802878cef4003008000c1013b0c805a0801c8d0193c8808c081a75900052080be084e1df00006c80d40b0aa40004080134904ca6480180826db5000084800608026cb0011e8802608000f120846c812c081ef0d00034c8190344dcc01144a8ca4004a0c075800a80800a2100494881cc0fcf3000143293a8007007b0d8034e0806c19006dbc8014081370f000ac4806a080020908007c300bcd1003203d9c4001c080020b00e784804208007ed0353d0800e0803d1b007a2c804290f130001e0803ebd000c8c80825614b000de080005306faa480e6,
  0xd19f8003019e0580096081282d00086c802a5fae1801a40800593049640818637081c029e03f0d800060bb1ac001e08000ad08002690eee31003e087a429000034802e0805293002958800e0801c4b00541c80123137d8002a0760f4002814f004007e080052752e3a8800c080084100276080660e7a14002a0800647043a40807e08292f9000384809608001990116e88002080018500ce24800a080040f013f80801a18170c0016080137b0014a0800208007c900308c803c1eabd400460802c930169f8802a0d56b4001408c1f73000074802808004eb00357c84a60803b2d00c4008240513880014e049cec00aa108890004201d18c002a97b088005a0803091000ecc803a2562f0003c2aa96800021da3d4001004c05c0060080a6df00035480aa925c600028080be8b001410803208062ff01753c800410c6bc005469c57c004e,
  0x8020110011c4800208072cd00248880360802b6d05618c80160800b2901239080860801253008f2c827a0b07f000d405318800220801aff06759c803c051a5c003c02fab4001a080050b0055a08022358e84003c1b46d4006808003a94dca2c802e1f5af8001e081b6dd00066c80060fb13000441bec680028080201b03475883ba0802593042fe4824ebdc86800480b31bbf000008800408040eb048c90803c0809e8700217880021b119c005e1d1ee80008080f241000c68801201c82c006c01faec00060804d29039ca080540807eb900dd488142080310907443c819405b8d4006a080003dd78908802624619c002e045e10013e1f473c00ce0807c67000d8882b20819b79000d3c808e13e6d8001e07d24400a2080022300f01880300808ee7003b88803e080337300a55c8046057630001e0f70a4001a04f8200064080009701a2f88038,
  0x9b592c005c0cf85c006008025d9025e2c801e5acfd0002a289b440030b01a6c012c06e08c00a2023c60003008176d500014080520800cb300207c801a08136ab00012880060a045c00720804e1d005dc880180249b805d008002a11ee498800a0802b3f00461480440805b4901d5548070128a54000e080012503ea508018052ca0001008001cd03ec40801a08007f70304e480460502800012034b9c0048080292100443480322b36a8009408677cf00024080a4080393d00050881000800449005bc880b0080043f05e408804c080118d004b00800c0800a99060df8803c092070006250774c00228b2588010a082657b00024480660fbff8031808039bb038588804207187c009401fee4003e082058b000370800a08009f714f154803211564800dc146400002004bbc000820800e2100e55c81b805917400880801e0b005c648018,
  0x82b297000058801e08a7593000034802e08113650003608054c32838007a080463300088c805e374658005c0800a8100221080a2084ce8300005c83cca78b5c016803b19400300800955023494802e080443b01b16880b613d3b4000a080064700a578800eb0ba5c01320be258001e026444004e134f3000280806539003e408060080035b08003df01d401004e080049dd31ba480ba080c685005d3080b40820080032080040700b42c804c081406f00081c802408023f30016bc803c0822b8900021c81340858b0700011c80346e9fc400080293a400b809f0c3700000c8026080064d248a108040b6acf002f42c4e5801da02d7d4000e0a234f5000008800a10000131a57f4806608032f90007f8800e0d6b4c007e08007db021200800a080ef95002c4c80840535bc001a1c8df00064080161313ca888014034240003601dfcc00340cc4ec00920800869546de88052,
  0xe4914004e08024c5000a40803c080103f0a26288024021e00001043cda00090080621d0002408002080065b01050480a2080101f0f4168804608004cf05466c81ac26ac1400480800827008f4480100a881c000e090b18002801cd2800aa08271d90000a4803a08002c50077108104080166911df288054081692d000e008082080030100f60c80420802db30137b8809e17455c00400800043080007f0c55a500120897d3b0000788002080b1bf0020fc801c3e196c001e0800829001c208090080020b0a7100808c080095f0038d8802e0f6cfc020c08034810070348268080094900236480ae08004255914f8801408000fb00f2e0800601e8d4005a027ce001d8944a9000a2d7621401080801e13002004800e0802e2d02cb40800608022e1007d0c801608000e9047a18800208070190005a4803c0801d410332a4803a08016e10026e8803e0800515006d3480060425f0006608b287900008c800a08003ad07b570805c,
  0x8001bb080023304ef4900c60803dab04407c801e093b39b000030802a65b044002a08007d3016ba8802a080295d01da848008b5e254006004d0ec001e0614a8002a620fd4001e01f838000c0800071080015d15542100c610a91400120806b230002f08034084589f000348809608000df0a242c802a0269e8006c080254f031bf080bc080ee8005408037a300097083e803684001562c14a4000e0801d230037e88070089c7cd000078804a5764fc0060263b1c0036080028711bc88808834cd5800120842f400064198980074722bd000461501bc0156d58bc800140800fe9005110806c70a91800180800649005ea880ee0800c251b906c80120800d2b26a4f880aa5386e4000a101b200228525ed0021008000ef08005f3026251018e080dcb500028c8190169c74002a0800ad9014820800223471c00120e7248002a71bd5c0084,
  0x80606500110880469449f4033c08001df025b54805004ff3c000c08198e90003d4800c74d10c000608965ef000068800c080010f9fcc20807c08005fb008298804a0800ec305362c8034046dac00f20a274f700000880240816cbb0009808040080071309f90080781f3d10002008025cd0021d08166d6dc64003c08915ad000024814c1c2f040244080ff8f0002dc824c08005f335025c800608070e50002b8801408127bd000160804829c39000ae08005d5007f64809a61668000140808e63000f08800c66c7400096080adf3001cac8004080655f000f6c81b208058a901e5d8803683160400168d8e500024081cce7000348800c08001390742508368080715f0018a0803a6b8a4c00240413dc00c808000e503980c800a0805f0900228080ae083acf30003b480d4105fdc020412cc44001e080023b07d578800a1f127400fe082308f0000b880281731d80026080276b0016c4803a,
  0x8549b300008c800a080011500dc5080080800989005380802408004490068a8801e0813297002894801c23021400740800175043ba4809a1235e800600338b8002008002b31b36688028080043f00c46881ca080059f002b6c8108499bf402c20801ca5019470805410225800301382880014083f92f000500800c9c12e8009c955e50002e6e42340032080238f016ab0801c01a9e800c0081251d000cd8802608075bb0007ac81aa03c8f80232080032b006dec801e163b18002039453800420822dc00041c19040012023a78002025f97800b4023060001603d6740030080184300351c80129de9f00036081087d000e1c801401cbdc002409e264005e080124107c848802403a110006e0871867000154800408019db01113c80b00823c11000a648346b8b90000ae08f205f00002481ce19d9e800140efde00024,
  0x807853000b74800a0802b3d055380808408008ad0056b8802a029c940066080158301e948804a080dd7d00016480a0082110300017480482368740080766b7c03225f9d30012e082482f0000c4801208006fd46d4d080305cb3f00040030d5001c822dac0015e03788c0036aff5e8004808089ff004a6880640803dcf0039c080a4042098002a0800241036e84803a02aed00002080082303974c805811fa8400060c2a3000380804223001400803c081a0f30001188018beec080022261b04000206e050002208303f50001d480e40803263012ce4803e08019c70e1e9880ee08092f30010d4860c0ff6cc0014cb96fc0028080091d1fac348086080bf0b0004908028082373d0000c0802606c4fc001208016e50389f08066055d6c008808006a30d083c8042080504500f75080380833b23000280805e08001f3860dcc824e0801b6b0008d88040080023300eb688002,
  0x65694001bc080036d1b6108802c0801db301b130805208000f12d0ec4800831c55c002a08005f30040d880180801d5d01fc288036130864000c71825c000a0800a7b010fe0806e100004951faf4801c1f2114001a0802ea507af1880180f6b18007e0246f40076080258102604080140800c5b043f8880460805777001f44800806cfd4001e04ed40003c0800871031e98801836d7a8003c0804fdb0171a0802208052bb00cd5c803c07d664003c0dc9d4002c080d3fd003244804c0801f390014c486126d4d480396100000ba9f1dc802a0959f49000018802004ce98006024033800660818ee9001a8c800c0916240012080100f246af0801608002a12c0dfc800e0804be90005088010080961f000be8801a08464690003d4804608005650b57e8806e080e567006824804003a2fc0038082ae470002e48018080022303f79c802814960400a4,
]

theorem S0 : RSFrame.seg 52065300000000 52065300997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500114504114101115115154515555114514554144545105555045155515545555555145555545555545555545155555555555555155555555555555555555555555555555555555555555145555545555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065299991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065300000000 52065301000000 52065300997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500114504114101115115154515555114514554144545105555045155515545555555145555545555545555545155555555555555155555555555555555555555555555555555555555555145555545555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065300 * 1000000 ≤ n → n < 52065301 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065300000000 52065299991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065300 <= b) (hhi : b < 52065301) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065300 52065301 RSData.cov b hb hlo hhi
