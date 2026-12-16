-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999674
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:42.636554+00:00
-- url     : https://prove2.me/submissions/2e116742-b27c-46b6-bd0a-bfc7698c4266

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999674. Every even n in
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
  0xba0e4009001cecc000e0a71e000d2080e73d00050c803c080040f080078d00659d001c080011943fd648026080006b07dcc0804604829400920818e8f0001308042080186700292c803008020ed0ba9ac809608000e3d69f0080460884f8b0000fc8018026f7c00560b91f8000c080a21300ed808130080154912102080440ab6280006164654004008001a503291c805c048874001008000c1b306dc804408262d300079c80ac08073210066e481e8229d3c021408015cd002f9481c208008e9035a48826608000b50897a4804ca8e1fc004a33166000b2080222b0210cc804208000970fbef880484679b8002c080020b0080908042080051b09595c803c08010c10320b4800a0800b2901fe008032080cd3d000bcc801c025a64003c080074506f8ac802c08a73ef00007c800a08a180001294749c004808003b3080044f005e5d004801d03400b008008410310c4801e08006651c606080182b0870163c,
  0x87fc21000144803c0a48d40080080050b03460c80040802be7008b8c806e02aaf0003a023454001a08002ab007c788070080002512c078801e08025d9098a6c801e0829b0003627f144007808084f100fc9c801e020ce8008608068ff000fec8006024640004008007d301e540802008006fd00820081bc02e378000aaf6ee40056302618005408002950156e0801c080143b005e08804801b348011408001750483f083c809451b9000020800607650400dc21a0bc0024902694002c080035523f95c80b21484b8003e0aecec015ac4c90800ae0803bb700d314807801ff8c00900fc5640002080332f02c58880b408c050001808004490f60a08058080ef950012908050194630001e08158c001222ee300018080153d014ec0801c058c98034414de00002e843b64008c43cfdc007c080092300357c827c,
  0x8002cf0aedf480047b5d3c003608023330042c080260800047061fe4801c0803ae50014ac80360850ef70001b08012080026b01917c808a44dcd8002c01f94000100803fbf001e6085b80845c23000450805605f1bc00540815bb1001da48028033eac00060a1580008408003cb19c5a88050521c780070080152b094d28804408006c50158b08022080690d00e514802c0800f9500194c805a0800c8300aa6080a0080425b0124e0811008003df6edac080340800b11002b38800c080033b0060c080080dc270003a04994400081b60dc002208002650ee2188044081436900032080160805ba30011dc800842c05c00cc432dcc002e0801307074a90803e047bcc00e80802e970113ac804208002dd9efca082a2080128f00212c801c07f674001a0a6390002a089bae500008c80a002619c000e080004f5e46808060080115f3113c08084080c659003488849004abc800080813b1d000f08805e,
  0x1b343000060c39ec00360800c5b031ca88060107cc8000425a9d0001419f268002408005e700a28080640b614800180802239023bc8801e094023700000c802c080999500092c800a24b2200002080e46d001aa4801e0802a9704e020802a08016e5001814800c0800c25119e7c8072085698f0000b0807008005fb0d48508018080020908002330105c1006e0844fcb0001dc801008aa17300003c802008000ad0a85a4805208538c30000608056080021d0188bc800a080005912b2e081863efdb401fe0819189000168802a242cc4000804c8740030080059f01ec3480b42316040006093220003a0802fc303935480060861d71000060805608007c91a6eac80903d66dc045c03f66401140885559000064808e09df09b000018800c080332b000900801808002590079b0800e08080210001c4806ad9bea000600801c19000f60820679297400de06c26800401756980042080199323f4848050,
  0x8009eb059c5c807c0800a210042b480260802b33036d30808e1bc7ec00420800ac1001bf0810a080010f08007ed00ea1500a012fa2c0044028594004222b4f0002808002690062a08054153be800620fca1c050808004a35ffa9c80c808001150c17a4803458f7dc005018dbac000a080a09d001608804e05b6d4008408015bb00173480a208142330001b08020061190000408004250878b8803e0803fe900d8a48004028d4c00149043dc0006672cd0003a233d24000202d208001e18f254014e03f18000320800ddb01e2ec80cc0fb9d4004605cec8002c0bbfa0006c0e6ac8003c055190007c081262b0028f8833cb887200186080202700a41c8014062fb4002a080092b02b658802238afe400e0081df7500046480ba681b20004203c944002406e1a4003c080075700580c800c0844df700037c802a,
  0x8016af0185b4805e294bd000660803b0303465c82426e6aa000c00800d2d00e7e0820207752c003caf4cac0026126c8800160ad242f00000c80420630d8003c033630002ca9b878016808018f5004bf8808808000c7080044501d629005a20f454003e08028bb009a7880068795bc006a0646380224d425e000be03738c001a1e9230007208045af0112e480160800d1f679320803008004eb00df808020080116311f5c0801c08029c3024ee8801e0800827005db4808a0800511009d0881040800f4d340670810602e884006c08e31a300003c827e09eb90006a06e6c4004405f1ac00a00cec940042080157d00c450805408007cd06478880020cbc24002226a6c0005c01d3080030080480701abb8802202f3c4002009048d5000044806a080003b180150805c08035bd003ff880c01885e8005a08962400b4da959c0144,
  0x245668001e104c3c00240801f1b13b1fc802403b4ac001c1e8964000e7293e8005208005990028d4800604d6e8009e0801ab90751b4801802efac00ba08029830a2298800c8c6bd002ee16745c017a02aaa00016020ea400020e7b900094080002b07e01880300dd418003603db5400aa087f465000088811a05faac008a080004908001eb0a6661030a08009a3013bb480120803ffd0011b8801ec20eec00ba0800dfd00187880320803f8b0189a4801008000ef9f6b0480360802fd1000888801209f1b3300000c808c738cf400766d93e0000e0800fb31278c4804008001bb07ad0c80020800649544840800458861800e4dca61001280812ea50001a08010080b4bf00018080bc07b7e800ee1ed674002c2aaba4003c081bd2b001c3c80402cccc40164080094d117f94806c080c145000cec8016549090001a0802dc70019dc8018,
  0x80055100558c807a082feb70000e880280800577004248803808a8e33000038806408005b304d190800e0809ebd001a9c810605221801800807f1900e98883243d5ba0003008b380013822419000920b90a4000c54def4003c0801675015c5c800c080184900151480121987a0001e080e5750001cc8036081d2970006388012026d8c00244a782c000608001d302c000806c0806f83002248804808000970800107172769024a03771c0002080042703ee00801c950f88000e91cd5c006408008ef002ebc80180802a890041ac80b60800049080007103aef9012008064ab0045b880060360ac005808007ed20b9a48014cb37a400de025b580072c26a4c000c05c0440046084c6000a801b1b00042080050303e1b482ee14763000300c9570007e0803ebf04b93c80ce0e99980352080277f01b11481020800137222c908078080008b070f20805a08239110000cc801a,
  0x69e214013801c41c000c3475a4009c093366300000c80b6507170005a0800a6f00493480160804ec1000db08006431544002c08060bb0010948016270d200008ad0bf0007e080064703cc74800a081f6970000c0805c080a4c30002a880a2184f240006028ec80010080016103d39880180810fd90006a8802a0800a8b061a94800c080281f03ce3480bc080059900404c8054080092f003b8c8096080cc1d0027708060a3ead0080a1ae0e40034080292301b24c801839a73400140803c7100b15c804e081e925000080801c080008984118880123f6b1c00320493c000ea9baa04000a04ac28002a76abd4001402333c0010089829f00003c80320801d210654c880a008024d901dcb8800c080038b03738080120960b4000c0801c1300081c804e080ec69000258802a5e1cdc00122217300012082f5c900045c801a529168000a080e5930041f4827c,
  0x82149f0003d0801c8a5f880006081290700014480d201a17800480207d8000e08004b10b609c81e608002d700c2b081ec0a0c521000008820e08803c900002480320809e8f001e98808e082e3c1000564803008015430b508c80540804a8f013194803008536b100003c8002089150002e0800823d8d5cc8056080458f000ef880720832b0300032c802e0806d3f000318815e080dded0070dc804cc863c402dc24c63c00480800dc94ae08c802c855fdc007807cf840024049f04004248e1080054100006176cc7080c40b4bb8001846f00801c20803d190226448012069810005008008f5014cf08084027ea800240800305268540800c080013d1dd2f880120a5104000a0a2f30003e035b3400160dc5d8015c3c777002ea09a190500001c806014476400240805d41004b8c80660838a8012c844f100226117a140006054528001e,
  0x80096b00282080440813d1d0027288030643c2800281ceeb8004808002b3089208815002c6880098027808000a08098dd001be480140805b9700134c800a080042d0040388048080fc9b0011888050080ef4d0008f880108052a80002080016101d72c803a080c989000cf0806e08001511ba7a480b40800d0100253c809a36b86802060e17e4014a339028001c080122301b2a0804a1791740084147b6c0022080a6c9005ac0806e0a8ba4010608002876763f8816a081f5d900020c80be080049d004728801a0bec64002a0802ccb000a0080164f04c400421a6b50009608007510cb63480426e4720001808003b90af2f080c20800be9030b1480dc0568bc00386f6a9c0006438458004208cf39d00001480763556c800180205c8009c0812235000660800c080163d30211880480802b27001ff880f808000ad033298825003064800440800f6b044a208018,
  0x800095020c9480560800481045bc8801e080bf5d0006f4810208088fd0076d880060e5514000628c94000400a8b40000e120e8c0052153d80000e03cfc4000404407c00240809bcf00078c801a0560e001480801c2d0024f0800c0800509024a688018084b8800a80800aab003cd880aa0809b93001e4c826e080044f00ac38809e048fd40082a7257800440801567002e40802808001c9029e5080504fed900472080c0190001bc80140644d400c0080073707cfc480120804a870003a080284e99f000360a0094100000c80f2080480100db80805e0f7b3c006e0390c8001e3368740010148cd4000e306ad0005a0800a7f15db3480283cf87c0006023a600012100001d78c834809e080229d028f00804602169c00bcb15fd4006a0800a3900496880241a8560004e08bc261000084836208cd800198082bf010002f081d8,
  0x803209000920800a54594c004a4e9128004c08060f5000ba081ca2ad00400b49f115c00420802b9903c9a080160800407138d8c801e080009d080010d4cbfa900440800047080041903bb1100289b12a0000c08002690083b8804e0801475007704801a0800b3f2a3308803608082450004b48052080af43000e88808008245b10010d8809a0800d0108229c803008000a708000e3029b45041a080047f7d082082d00ebc800032080013d01e88480522ccef8007a1d5444000613f9e8002a01e1ac000c5b4c0c000603e300002a08058a30010dc802e081f0e70003f08002080312102ebbc801e04ae7000460846f3900003c800c08005bf00296480560803d91030440800c080b6630024688064b7c960002c5cfa2800d6081f6eb0005f4819e0afc2000083db0d0005408045490037d880300d763801a2080f99d000b04801203cc6001e20806803000e9c8082383cb80270080bd19000228805a,
  0xaaab000d0a835d0001e080087100d2cc807e081b947001b48802a0804b7701b51c80de21442802dc08008ad002af0800e0259dc000c080c4570002e4821008a0b2b0000a482340576f4000c0800727018cec8064ce541c003c080049d08004eb0074dd000e0801dc5081080803c09ddf9d0000088070079d8800025cb51c0010080011b0701dc81860800e1d00b20880200a93580004080020904d6108026a694cc0088029664001a0800de50090a080403400e0005408006071c0b18804208007c98c6e5c803e661598000a0816bcd000924808c08000e301e71c800c0ca4bc00ac0926f4010a01b328007069379800241000125430c20800e0c54fe500000480be0800a1f00562881200800233080034703fc7904d0080397900096880c6d03edc001c2c7f24002001fb4400220807ead0019e080a8080189b06cff0801a08006075b2ca4805e080e20000609cd8c001a,
  0x81842b00065c8042080025104dc08803c0815db1001850816e6f22b4018008035d5001174806408006071f0ecc810e08050b7000750801a2182fc013608000df1f88d0802c08022b708a398801c020400004e08001f701dd6c802a0225f0000cb0893800325d75440058081301900402c81284121b400600b8a6c002e080014b080016f046c0900800bfee8002808000e9023a488006080812f00117c806e1c8140009c081942100101880d2b6310400220801025066ba0802406a9c80026081bf8b0000f4802ebebc30013e0b319c004408066b9024acc84360f7140035608010e70c398c8096057c08004e0801f4b01a89c8036080095f004220802808040db007f50800608005930fb0048012892c20004206daac000e08005c9012dc0802e08108c10022148014026204001e080101f06ca0080421e562c0172020e68008674b5dc0006080020b00f2808018,
  0x8037ab0073b08140080610f000cb0802e05bb3c0206159538035e08001cf014ea4809c05c97c01104119bc001c05b6bc002a086cef50000d8802003371800120389bc0006427088004001d3e80042080a72d00458480c008006fd05832c805c080914f000d3c81e60e6a70003c03af7800c40801d5300fab080181aa7e0002a20720400bc0f9a3c00420456b0003a080064700bab480969566d00206695744003a032b50005683dba4009c2ff60c002802ea7c01440b41140176080015108001d3032949003609b7ec008250c478005a07dcdc00c8034bbc011808026dd06a49480247a14a4004805ad5c003c0802c570112748012080007f933b1080200800b5d003bb08076085b9db000084806808055b7002da481d853d4bc01982b3e9c000208019fd000f1080360801d210da6a4803c,
  0x23b6c01aa082c4a100013080a0080522700147081a03b371000484c8f20000a08007c90d29e4803c501c24000c080993d00035480060800647d8f6308050080028d025df08022200c34001a08011590322a880a8080142f00227882800800bcf04b8288150080a0570015a8838c02d310000c02aba800040e7e7000180800a490255c08050080e5cf002420802e661e2400320803749007360803408001c106d4e8820c028420006c0802b6d000878802805f3280014080010d08006410201510076080397d001284803c03a2b400120445680036080062300608480da081a5ed002378835a080045503d91c801002b86c0014b4c3bc004608000250800097070aa100c8a6ebf0003a08db64004e0567c0001208013810047dc800e02840001180d60500006080eaf50002348108db8c7c002a0801a17003ea08008548b3000660800f4d002f84807e08003d175a738801c,
  0x800f591b58f8800808000df02fc388082080226300119480540800287080029302e705001e0805623006c6080b09ba280001c08000c70ebf98801a08147410037548022085a9c5000090804a09a834000608005cb01193080701a4c3000c84b2e40001c08002a10146588006568fa4001a0807159002878803c0800b29013e70812608006f700ee648042080000b36b000804608009fd11943c8014295c8405b80800d873c85f482523e88f80016080454900b61c800c64ea2c00064a3bc8000c0812db500339080660805f4701290c800c0932b9b0000248014a739d4002e08006851164a88062080025715d52c800608003f1011b7880040800db719fbf08024197f28004e08001cd04c08c80a20800167042c7880c206b164003404f434000e741ca00004863d48005c9213a0004ec0442402e608029ab02dac8805c0db680002a08001b700ba4480105ed6ac00900308dc0194,
  0xd02bc011405957c00f609328ff000028804e0804340010086b1b30001d4803c053cac00244ab4c4006618bee0005608026b30a15ac82d008152ff00012480040800815015114801a087d927000038802208007b5a34514806e080023b05bac8805a0804a030021a48042080004f0ca100806a1081ec0074ca239400de22f73800100225a8002c64309000341545480018251cb8002a080b50f0006cc80840835e7900014480386420ac00400805c51000f84800c0881643000114804e080138b002748802a13461c0006080089b057648805c83b5a0007e0f2c8c0046adf0b8000c0802273000b40803c080052f0034f881343132e004f20800985018184805810d61c002433717c000623fe980012080041902f19c8066037188001813390800422b40dc0054054d5c00206d7c5c000408001190b669480c6,
  0x803367039ca080ca081aef100060c805601fea0014208134c30006fc802a01e2e8000611aef40002080ab730023a8802e03ff54001a16cd38002e69ce7c000e08009a902e690807e08052ff0020e4802a01e9a0002e1b4f8c001e055098001a08035b701c2d48072504c7000820800119080061101dd8503200801ff3002adc80b808000a302a00c8078080019108001c1012ce5020601cfc0003410081800500801ec700513880580fe8f8000808015d7021fb8800a01ce5400607d75c4024c0e3ebc0006100000b82ba80803203ac0400a208018a701a018800c080759d014bc08096080690d0022e4806607883800307fbce8013c0801d35013d108024081bb830014b88044080030101232080ee080011506cd2c813808000fb01f704809c2427fc00c20868480012019fb4001613a028003031db98005a1821e40002d2503000ba,
  0x8008830c3b9c8036080003d08001b7045fe10004080006d080008b06fd99004408003df03eb70804e0801231000e6c80360800c07976dd881240801b5508898081a0a463c0001603dadc003c79b0cc0080d2364c0016069ab0002420d5e800142b6000001608006bb0263f480260820add0007888042388f7c00060202d80016032ea400e60802abb00a70080e80800191033690822a0800dfd05b5948160081a65f0000b480da0811c2300017880040ae66003c20801f3900862c800a851118009e0802c9300453480960360a0001c05881800683e33d8000408009fd006c90803608006b929709c806622c18800d83821880026080089f0cfbec805405c114000c08017771bded4800608010c10045b0801c080386f04d38880480804db30004388086080161b041cd481142fa544004008031c3026d9c800e2cf8180004cbc2b00012080187f00d41c805c03232c041a,
  0x8026350a9cf8801808000593767b8801a0801ea100133c8010080cbff0001ec804e085f99b0000a88062081f523000dac808a080034712140080600800b93456340803ac1662c0038113864009c96ee24001008000fb61b2dc808a0809bcb007770803608001cf0bc34c809c084b37100005481ec07d7e400360298c800380849469000118808e08000f102568c852e0317a0000c080207d00151880260801f1b001cdc800608026c9012af080300eb0d000062d5abc000a0802c6904c4108024349c38005608009a302f29c803a0ebb48005c081e69100073080409f8c70001402a2c80006080dfa30008d480187a23cc0060080395b0012d480d60a9d4002a8146390000621d50400160815e450000d880c608042cb004ca480082031ec00820800509118a5880140814bb70000d082801e25500312080014b5bf944808c0800641003154803a080047f0c08408066080283d000bc48014,
  0x8168430027ec800c0805551006754802e0806ceb01714880600800151080017503436900e002039803ee08002f905865c816e1188c000022b9b4c008e055fe00026080098f002e0c804818ed74003a1cdf70000208002ab02212c803c21647c0022a9b3f00066080486d00074480660804ed10043c883181a6598023608000830f814c803aa9fcc80020080bef90004d880180c2288001e022db4003a087a489000198808c08001cf338d7080a6080003d08001bb41210500180801d53000e7c804208086c500633080b00800b23018170809c08023b1001568800c0800581004d0080101534e0001806a470010a70fc6c005208002e300bce8811a9d1ae40020080091d071384802e112e480044080360501472080160801a1702d744803c0c9cfc03d4080042d21e4a4834c0803b2d00504c804407672c001608150f10016c88044037d80000615cbb4002e094b780090,
  0x80625f01528480c60814155000128800c449710000c080015140a7e8806a223af40162032940020a0d4a5400423000003890c88805005b4c800520803b9f000dec801e0815f85000138807808001850a69088002827dec00960804cf1005bd8803a1538c400f00807ca3000354803808056d50006648004082cd9b000084805c081794d0018648046080235900ac988026272264018409313e900003c809808001371d0054800c0555f4004218cbf8004801f448008a173aa400160808405001b4880200df538002218c09c003608032c9000b28814cd11e0002880806779012670810c3a630800182b44a8001e08004431a09348012080144d002f88808a0869ddb00003c8012619fb0001809b52000420802a550034a480147f279c0052080003d08000f117ba1100de08139b50019ec80023103700046080de3b0001148056080004f0800679062e59000c08002f9011980808a,
  0x8000c11a91108046080103f008b2c800608f27e50000188006080259704347c8126036d20001a042c5c00281a796c02280211d4003883b8f400700800c6d00efc4805c4ace94000a080aa4d000db0808c0a5cb8000607520c0060054fdc0018080293f04e79c808208006070033d88150080215f00088880ce12c06404900800a930029948078291294000e0800f6b05de50801e0804285017b04801208079930039d0801608061c70018e480120800815009d8080500806839000aa08058cb1ff000ea1213a400a208045f70007c88006080194500387c802c0800abd0199b4802408004eb0075bc80120806221004d48802408030ef007f008060d201400034bb39f800560897cb500001c805a0577a80004027a50003c08069e500049880980831a0f0009f8803a08000b36aa454807e0805ba3001ed8817608c20401ba08006f15e86d881d6080c047000184803a0800047080031d03b2f90062,
  0x80152b05e6a0800c0a900750000088010d1c5f80068101e88004e08004630d4cec805808007eb01da6c80a40808aa30004848060080243d00742481420801093054d80800c3365e8000c080022d2e47f0805008025cd01627080e4796a68002808031a900cb28801a0307e400040801723091fec80020219680082418d64019a386420021a0bf73c012232a5d80354346d0000a022aac0006008001a34cb300809e02b8ec00166f2c280014035890000c083a71d0001d880100805261000df8800c188b20001e84411c00500803b39003854812608005bf0df8c880182223e800160800449017c64800e0800dc71b17808046081fbaf00071480a40800bcb07564c802e0800d79004ef08006080025f01b3b4800832320c007c0f4e3c003c084ade50000e4800c0801d9f017484801a080317f021368802a0800f5304403c80e2082957b000060828408002392414f883e4,
  0x80006102dbac804208007611b73f8806e081731b0000dc807071c46c001e024f60001e0800089201bdc801a14b3f000062634f4001e080130d34d5a88078024148009a08036af00323480140c84f4002408001d305bc248004190ecc00480cd7940008085608f0000c480420808663005738801e080033d0046e4806a081500b000168804a0819097000814813608fc4f70000188054526ad0048808007d306416080102d4e00000e0336c4011209e040017401de68006806c9e8012408024af000b408084080043f2a4548803c080083300c240801455ac48004262917c000a080041b0abd80801eafb264000215a7c00018565d500004080158326f7d880b6843adc001e0218e0006c0c219800360807295000ebc81600800185086784801a6a155800280800bcb0fa848800208007bb248a44849811611c002e0809ba1001b188074,
  0x221cec00122724100006030a4c00040f471c00920801b23046178817403c7d0001208031c300c8ec8052300f4800a20803cf7031a1c800c8bdacc000603e3a00102080078b2b04ac8078085ead70001448092965818013c0800bfb17e71080dac474dc04da0801fd30d1ee8803c0809e95001270800c174e38001608002dd02b13480180800a610084b4800c080281f000a8c800c0801a2f05d7bc803cddf82c002008392e300013c80b82a879c000c0802a890617c48048098102500000c802a08010a5003eb8804e09d705f00000c8042500298001e26058c00b60805cd7022060801e0a3994000404ea14002c21224c0006683bd8004008015c1003d98812c0801e7101a76080fe0810efb0005e4804e0801bf700471884ec2e2250006c0f9278006a1a1ffc0008080296f0008bc80160809215003ca8800608007c3d3980c8072086928001e,
  0x80003d07a580802c01bcb80064043920001e081f4ad00015c803608041f30062588018120f780006159c3c0086080059f4c1d70801008020510035d081e0080016707a6d0853c03a02800462a5d84001801bc3c00020800167037ec8802e0800d79002ea4804a0800a7f00d37880220800de725428c80666c991800120800089080027706eea5003808003a102f93c80069e4148005403a150001075cab000b604cb4c00340a56f7900000c800808016d3003adc8030080006502a97c800a404c280096599214020a0ce718003202f1ec026a080170f000aa0804008000530800065055b610026683d7c001c08b1dc006808030fd01999480f0a3f924007e0800029057170801c0800e35005b38802c080080500b7e080424faabc001608002cf014cd0808608018d702bb0480d8080191b000b54800a08013df190aa0800c08468050000a8801a05348c00520805beb008d90800e,
  0x814017001684807809a2a8300001c800a080183b06a9808006071de4000e301568001c080da7b0001e0802a0420840032080788300150880160994413000024803604f590000c7ee7a800200825f15000148801001d02800243bde1000067239cc00180c1824001e3b49480018080009dd9dcb8802a8413a4003e08156bf000698803401cbf000a4926c4801540ef1c000200813e97000500802808013f92dc5d0802a0326c40014029534003a0800f4d010a408012af1c7c001a083ac800060801327008df4809a10e85802ea1c5ebc038e0807507000618804e0860ceb0001d480240809bdd00161480080fef4400c003e84c003a0802ab9005e5082ae83fa94001808005b3008be4800c10a944000401ad6c00240800dd50041c48006020df000320803d9d00107c804e208c10009c080210d008078804c,
  0x15f680000c0800a7b122f4881749b0980002408297170000c8801c080005908002f907dd01001e08061c90036fc802401bbf40030446f04001a3e378801c87258d800060a028eb0000148084208b5c013c05ff940048022a4c00320800b1102f828800c954440010c08001070144d8812c08014d50a41f083780800abd00252080d808f5500024081144900016880a2025e84006e081ef0d000a888028abaa880026051fa4001e01d650006605a6740016080008b08001df143a1900da0bb8bc000a08000890800095bd1ad1002608006f168e5d48030085e39700005c804808001b1038e3c801201ad500034c18978002a080013d622a04802408002cf274224806627c180004e8f957400b647c458008a0800a810023e4827c08006c501792c8024093d303000014855e035938004e3ed0ec005208016a9002cb88060080088302ccb8800201c2ec00f0,
  0x4330740032035de8002e30f72c00564f5010004e080277f08b1fc8042051850010c080025115cca882d2267ff4004c080364d066b348110083ef0500055481e60f76d000180800b65006980801c06826800320805ba3021b74801603a8d8002408004cf025050803c5d85380042ce379c003c04344c00cc08010a5020b7480240800b110251c481e80932e400100920dc004208a66090000a88018308bc8002a08007451bcdbc803e6750f8000a08004fd77f3dc80089bd23c00b20802659000ae0806e08003b362897c816e082ce4900005882bc05e4d000240801549012c78802a02855400120803bad0375f0800c0801df90024a8810a0802cef001fb4804032ea64000808008db145e7480546a460c000a0800a8b00310880e63423dc00c60701e003460800445004434803c25c59c004a04478800060bcfd4001e,
  0x8074150010c080420800ce50261ec800a9cb50800120735cc003c0802d4903ffe480360801d41036360803e0813cc900298c800611870800966a1e7c00cc0803923000c8c81e0080032b00fa4c84cc0800593002b8c807e572d00000c0829ec100043880720800851014124801ac689f001fe01a8240004080036da3eb94804a080f8e70056f88034080236b0647d08026081129900019480040803d7b013e9c80140800acf01307c800602bc1800a007e048003208002cf354b9c8052080201d001e00804e8d98dc002a0801b2300ab90806c080075751fcd8800c08008bd022920806e02d8d40022080c9cb000300808608027b901e0348352084c1ff00003081380800071080011b09e161003c08000c10a3098803e066ee401f00801d990222e4801401db6c007e0806ac1002ac880ee080247d00bf94801a1a19c80072082885f00023c803008025d901ec44806c2b936c0006080585b0174108082ce83740018,
  0x77d75c000601b8d000440800751021508807e080396b02b23480220800c61005178801208002950d4c4c802a08009eb011cd080020816440004080006b08000b58af57d00602e49dc0008080096b102ff48082373710002608caddb0000148066080026b08003a90089d901de06f8c40032080015d01c778808408005033146f084a404512801cc0807a57003b1080180806a3d00042080083401500042080045d0c2a04801e080017f02e2b0800a080042d01d88c800c708b7c0090054ec40038080065b0076ac802a0800151224bc081189d185000063f4a3400060832fa7000318808c09a4f31000020801e031ad40006c439e80078080018d00f848803a0800c07007cd4801e08054fd0039d8802c3401e0026e04cb54015e080475d0326a881a8080da710003d8809c08039250031808204080062f331c38802004de48000a08022750009fc800817a5fc00b8080099b893b8c802c08121250005248006,
  0x82bf3c038a080450500eb08802c0801f01038d2080069fea8c0084139f84002805e434005438964c0062080035f01ac30800a085b80d000114801a08002a101b958801823fd880046080082107ae7480265c29c0000a0801e710f29f480e6081994b000aa080460804b0702ca248002564110002e08000ef0800101018edd001408dde390000348072082c819000218808208004eb1a552480740800a390084c4803408d175f00003c805408040b100ba9c80ce080008b01eb9080163af3d4002a2750d0003208c04ff00001c80c4080006d08002ef186c6d02a208016bd083060815a2e1364001e0802abb0089d080a80800a6f1dd9608068030e90000c08016c300c088806c38ae2000a8080003b08002dd0631f10052080012508004d5036e1d0024080061113c25480cc080019924945c82906460fc00f60801aab001b40800a080bd5f0001748018d299cc002c072514002801cbe4007e082665f000b588014080946300a270800a,
  0xdd4fc004208244e70001f8803e0eae0c002a0802159001a48801cb2e8a0006c08bea80002316744002808019b50553d4801e08000bf18df08806c047b20002008008e927dc60800a08003d101746c80186a251c005608064c90005f080040805453010b78806c0800095080026b01b87101860828cc001e01df28034e0800fa70682ec800208029470088188004429c60001402399800180b7028002208022ed0348cc800c201ef4002c0bf0c0b0000048264080151100ba7c810c10004402ea080115f00d5a0802206429c001a8df18800b201ac64003808009a301f0b4804c08003d700408c804403350c006608011ab00b638801e02d8ec0028044ed4002c29160400540863215000074802808001670540548006038ac0007e08c7c3700006c800eaf433800b44a1ec000c440cde80132080577d0004748194080150b03e59c82b0,
  0x2d114000608002bd006a80802a0801ca5001b6c80360800a759e1fc0801208005290efe1480c00813ea1000aec802c04da14051a0aaf1001220801ad5000a6c8006083540005e089c7cd0000548042080003515cc00803c01b4680018244ab8002403dd1000483934800008080be090018108096100013904a434803008002650064e4800a08023330059d0803e15e8fc00dea1a4e80052062de4003c0817c5d0001bc8060080112d0b44748032081f1110007588012080bff300016c80d81e9d9c0040080003b04b1ec80660802239001c9881400e4a4800463ae1d400023f1018003408000430708c080720802bfd00383481be080032900ed208030143f0002b208018b9000b5c803426b6a400060803f370018d8802008004c1067558802e05de04005c0a5ab4002a080008b08005c90512810276084597900047c8060080156b0016248052088b3130000f0806606addc003c,
  0x802443000ef480da080cf55004088810808418c700032881fc080b17900a92080aa080009701ae04801c07146c006e080003d08007d3040fd90078085e0800340652e00024c24888013a07942c01fc080013701451480a857cd5c003c01ec8400200805395005564801c080010704dbbc8084442f1400180805ddd0006b4804a080d069001be0818a0800b930463148002a8e888002808005db005f88800e582cd40138a2fb84001c081784900027c80b0085291f0000348130080867500026480ec0800fe90073f4806003b02400480363ec01140801357333674800608078a1006ef88046080125f03ff9c807863911400b4080026502613c803008021c1003a74807a08297830000e0803a080041b0072cc81ca3456e800520800f290179f4807e57202800fe08027190728d480ba080019900c308816208449a500037c82820800097080041b04db010018170f30000c08005adb39228800408004630603f08012,
  0x812cc003a3403f8001e5077bc008c0810ff700012480c0080f2a700404c829808009a900179482d803077c00060834475000178800a2b7b14006815cd34001601d988003008000a702c6888014131a2000c00ab02000100c3780003c26fd180030305e98001401aa80000a0800233020a0c8072c72168001a080074f2bc4b48048080020911f5e4805808001df00f6b4805401f43400d2080238300508881640494000090080ab0d008d208328081be690000f080aa1d52f40034086179f0000e4805618b5a800840800335211420805a0882ef7000064803c080630501723c808219f9b0006208201550009dc80100804d410005ac8068083118d00019c804c08002b300815480187965b401263407e8019a080051514a54481600805029019e84803c08000651429ec80142a6dac009609c96800be080015b08001cd02ff650038080507100035c8070,
  0x34648c005a07ec500022080f60500171c801a0801c270bb618806408000e901ebd0800608005d5003a5c800215ca6000fcd4f6f801b6065bdc003a037c08017c080d95100023081021cbfdc0042058f78001c0c669000080800407008fc080340800e59002c58805a0a9224002a0800355008e5080720800b890038c4803608001e79cfa808012080f193006c0c800c045b4c00060bff58003c080014b00ffc080f20800abd09301c8372080e6110029c8812c081c17b00112082ec08003714eaea8804a027334001c0800595008964803204e4e800300330b800280702d80012020bbc00d408001cf00a58c807c0e1624005007bf4c001c1c4cac000c080373f0595bc804e0800dab240c788074312e30006a06432c000608018eb062f70805c0823be70003f880280801f0f059e388080767d98004008d151900004880240b6d00028a,
  0x81f5410003d080280800c5f16590080429a25c400200815c19001414805a0830d570000c8808e08162a300147c80bc1183ac042c0538ac01f8d7d97402a6149ba0000a58ca64001215946800067c047c002c3b1c5c001008d98d30000848054119a9c001804779c0012080db17000258800c080013908005cf018db1001e13889400081cfcb4006c08003a100ff7c8006358f600004081b4250002e8800e01f664001608c1f00096080036d01a6dc805071e04c010c24753c00420801afb000dc8803629145c004e080094d14b0e0805a0806d610004748008080328d008e0480280800b470e006480aa09f1df7000008813c08003358142c08258470070002408003d1a71a98802059bc48005a080281f016d74806411856c02ae080011b080049d01e7f1000a051114000c08010730087b480866b82b800d8408c880004080568f005f40806e,
  0xaa5bc00c2080023b006cf880780233d80172081112900041482d208016e50183d0811808001df16ecc0805c08012470864c8802e08009490042b48042026058008c080409100ef508058080052700dc2080320441bc002e08063c500e22080560aa57c0024195a3c000cd65e3c00580800095c54aa48026566228003408005815275b080f20818365001cb48138081afe7000c5c803a039678002a080195b00987c807834482c00300800e2100a77c8066080006b059658c2ac0803631005ca082c608009d900541c805e080064100ea78800663642c0020080026b045cf48054114f1400dc2848140108dd3a0c000273fbb800660c5c0ad000004801605a120001e11fcac001e1000059501b888044add160002a08021af00686c802810887c0068031bac0022046d8800060800137073044800208016e10013d880283511c8004403b7800018,
  0xb0e3b002b8080007108002d7025a41003c08024d904eee8802008001d30364e8808202466c00129a1e20001808000f10800301012f31033608007610476ac8026080205f0015f882440806a8d0005108024080422902d048801a0801c8b06e14c80220807721002190804a08068b10013cc80b2080007f0267788014080044500ccb080360800acf004424802217cb20000e11b48c000c080283f00b92480363f1e4000160805c4d0161ac80f00871a4001408098870001f480540800a971878f481d407a7bc010c080038b56852481c40800c4101fda4803a08022e50007f8802a666f24002a080003b080020918b70100d801a310024868df4001ae5880e4001804413c0072080006d087990803808010e7012c20801e0804b59000a7c802a082a0fb00041080b4082762b000118810c3b4f900036080189b00246c805002e46c0006081732d001048800c3ec560001208032f3022054805e080041b6d3ec080200800449003680800a,
  0x78ee8000612ee7400600800869006954809655a8b0009008889b500015080540800871324d988038080292304b5f8800a1352940024043d0400440806377003d9c804e027a8800040800b5d090750800e08485390001dc802a08000b5080038b088b810034080bd9500031880320a3ab402aaafa8e00116082ce870005bc811a376600022e04c45401f201bbc0002212390c004e080296f023e20807a08080ab000afc802e6272d0000e9e20f4002208001332180d0800c08002f9005c5880120800257b0f5448036080037700466880240809073012540807ab91e1400ac08018671c4b1480ba08183b9000d8080860803a630015d4817a0800d2b004880818408aac800140805dc1005030800608004b1382ae480d0035c34000601aef800720814ced000a5c804808fea4003608001b108002f502f5c90002be09c4000a04d3a0000e08125210036448058080281b00161480d2,
  0x8043bd00045c801a080eae5006aa08012080112704640c80120bd358000a04f0ec003e0802b3f033cc88132080259d0018048028080d9eb00023480f61b56b8005a04982400f603b53800aa0d11140382045cf002723f6f1c0040080033705e89c802a0800013080004742c4f90032080070908634480300bb93c000a0800443003720804a03c6ac0010080080f00330c804a424df800060bf86c00520ba6a800360800b23004b84801e073d40008008058ab0023c080a2084621900007c8096080010d019090814e08045f50054e480025713900040080008b08001fd01afd10074574a1800a01e65b801b80830af90000c882b608003350300e481b6208bc0002008032a7001780805e2284bc000e0802d89000ce8800c742fd00024080045509026880341b1da000660522b400622e111000161d456400620327a000d2080042d39a304800a,
  0x60dc8010a080042d38cb0480180802f09008d5c802a094f70007c091698000608030fb0047048050100002567cab480465a12c001340800337015088822802a698003a08506b10000548002083e3dd000050818408038c900dd58809808000ef080019102c769002a53dcf400840800757058e5c80b2056a48007408298cd000250805208011fb0271148012080a88f000af88036064b24003c08004d51360a480c008006a101de8c8050070f24010808001150252f4807e080004f0462c8846e0802947002b7c80f62270b0004008000a70800101017d31002a9067bc001e080028d0e8f808020080312d0005c0800c69bbb80010080049d0307c880180818ffd0005e880442a7190001089a9f000ba0606cc008a0207a800aa112dd4000a0800049080015d0e21410012047f7c003605f1f00090084a52100003080429f941400180801c2d0acee480f60800e7d0d0f50809e0800ae7011bdc8010,
  0xeac6400342b2d74003c85703400303539ac002a111600009c6770280054080061f008d6080360804d8d00b0ac80aa0340a0000a080008308001cf01c86d000c169e3c002a26efe0001a08000e507a264809608000a3080044501a481004c04c128002408010c10dbf608008187cf000040591a800080379d8007008a5c1d000018810409365005521ac6fc001c644bec004808033f101320c801a0811f05000cd0801e08011a724609480040803599000714804e022110007e0803d6f0009fc800e01c91800167b60840036080035f0face080240808ebd0079c880420ea6b4000808ec29900001c80360803ca7001858805808000ad08000fb18544900ea0414fc003208012bf000bf080220800f4f4bbdb48002080413f03491880340821cc100018080506b4ee0002e0802aeb004854812808133c700011c812a08515b1000060815c08000c702ce98816a080d259001f6c80a6,
  0x8002b3909a80802c0803a2700cec8800c080098f09d850800a08001c197872c80e4461afc000c033c8400360be0b0009e0802fd10940948042040eb000e807ab20011c0802db50012f88100080022d0a930880123df38c01569471180014045290000ac6da7c002a080078b008358816e020964009c080ff710035dc82ba0800337005b0081000800047080008304f50100180800199097ad08012852654000cc5204400260802fe7001388807808000c781a088800c0800493006ec080a0080605f00060080141ca558000c080043f02ac408030bc5fa00034413808001a08011e700f35c803c0800e351c1dbc80a20834e8f00059880580801337422c28802608118c700255480280676a4004a2dff880012080040f06d04c8052357f600044080006110f74881a40800fb3337bb080f0504fb0008e08006a309680480da09e66001ce15793c0174086e02900009480e4,
  0x36104005e0800455006a20816427d8b80064059fd000b40bba88000e08b1e9b00002c81e401c11c02ee095fe80014082f591000b008034687bb800264cc2ac0024040f7c00160f3d680044082b44100013080241c17380004080686b004500805c0809b93002eb8801c0801b91055bf080541bcd6800480800097080018d08bc0901e80926c8000c064a30000a080159705e47c806808003010173d48106080004f0800377120c010168341f700002130ec4000c08073c100091c801cb0a8ac013876ff74004a080a98b00392880060fd67c003c09099f300001c803009083c00fa080866300030081160800e4b001054811a0800e950129e082b8082a16f000070809608006854e4c54804c080184300123c80360803a6300150080200413c000b8030db0000e485fa4006606e7f80076b73d5c005c080048bb08e5c80040a8834001e,
  0x783f9c003c08399bf00024c806e094c900358b1e7c00014095a8e9000028800408003f505fd30803808093a700136080220801543023bd4801a088aebd000118802a053dec002808019fd012e4c813208033c10308a08264458328007a0817e370002cc816004c9d400863d58780072080154901850c815008001af04fb3480460ef2980018080109159e24880a2080432700048c80a408060df00277c80420251d800040858c002780804445007d5080460805f570003fc808c081ccdb00017c8016156f00005c080093502d628804242136402560800da300ca68800e087efc000a08005f3003648806c080314b045c90819a080003b03df0482aa0802c2f007128800816cc18003012d4f80024487270003a5371140014038104000a03fd200038081fc150004d080066d03c40082103260003c08002ef0094f8803c080e48f0001b080181630800272,
  0x8009a300dc30807c0801183001d28800e9d3c9c00600854f2f0002a48018080952100c5cc80a67c0a400032592a5c0034080264b0d1e5c80b60808edb0120f88136080480100aecc83120800d8d00544881bc080f65b002a008264684168014408003fb05e590800e5f497c002a08004cd003f408006081328f0001f4807007e60c00021df2d000240824ae7000578803c92473000640460c800080805437001618803401c110009e09176bf00001c80520c873000989e0e40043808317170000b0802e5095bc005408003cb00a944801e04f35000300800199044430802c9b328800a6080244d0364d4823008000a708000c15ff35d0090a7722400a80800e571f1e1c81980e0a4c004e12bc30008208000890b0c1c80060232e00006261b64002a157f8000028fb49c001c03c45c000c1463ac001228b0780056880f6c004c,
  0x452200048080003d044a70803cd8966800720ba08c001e0544280012847a8c001608004070720488008190e58003ca0a4a0001e08039cd00050c80060801ad70f3e388010377d4800500806db70013a8805e266bbc006804ef140006080b2490037408054080243d0c308880100802c4100c8b8803e0ac6ac000a083bdd9000348805066aeb8002a1a7374002e0800049c9346880022bb2a400700800167042bdc850a0800af300c72082c419633801200801ef701558880328dae2c000c08000a3036524801e0800283b73860800c0806b9f001a488006959dac000601bf5000220801b6500309c8020248f9c0012ad3558002e08069830002f4800e4235300022080ed1f004b6c805c08004a9123a0c801e0804e0b0038c8814ece1d7401a002216c00100833eab0000b4803c5362a400080431540018080222501dbcc802a,
  0xb9640006208016a9005e6480889e63c4007408069650047a480a0049c14001808009f5098bec801a08000c1080011547dce10028357a5000c80ffa000034080afbb008cb8829009091a7000058830c06c0e002588fbf90001039a05000541fdd78008492f220000c0800fd900e238801208000c708001cd047785008c08025b100060480840810ec10002ec8028080b0e1000504803008000655d1ac480501b49b4000a0812c1d0001e080442a5c18000c080009508000e53fcc81001ca4f4a8003e03cc94006c83ff1400424720300018138040000408005658bcf98800801ad8800340900c0007e6ec82c000c289344017c147ae4023218459003d2081108700468c811a080a4ad000f48810a08001911ab69c803608099af000968801c080009d66d8c08030080341b064da08054127ff800260806d0f0058fc803626aa00003a0800869020de48056,
  0x8008db001ca080161082f400ea2e9fe0001408057e5006b38801208001a508004cd00916d00c00b62540054085de6b00002c81ea080574d00982880e05ce94805e2ddf0440022080007f028d10802a0732840036566eb000386b5420004c080b2c30018d8801e14fba4005a0805c87000bb8800c080026508003f5013f8100081130f0002a08029230245d480f0080064100e0a48012080003d073b68800a93671400a2080aa8d00abc0803c03f8280008080564b010a18801802cf0800a607c254001204fc08006eaa9cd4012419529400c60805dd701d7d880d4080010d17b2408064080122b0126d8815604bf8406000800685bdfb4c806010ec0c000827116c002408029a7026b04802a080534502ba20800c08036e307f1d8800c4418b0001208033d30006dc80be0801d99010fb0801208007e100c594800e080a603002270804220218c000a08008bd54da58803c,
  0x622140026044f680064080098547d21080e60d3424001013299c018c45e124008c0809ce30005b4802a189fa00082080042721192c801a083212f000338804c52a37002ca542ab4027008001f7054714804e0cbe80000e0803d0d0004dc804e080e609001538803001d1c8000a14706c00a40c4514001ec4cd30000408010390b9628811a080149901b33c80440805b3d000a948006080039742af00802e08052db000834807a026ab0001e0651d400160eeb480062087b70700014c8006081742f0000b8815406309002e84b7e000116080028300b5cc81c00800fd1006774800c08001fd08af0c806e0802cb304ff60802803d3b00072080040f025e84800e08000f108002f9010d3100b80811e930046e080f2b6babc0036080e39f000130800c0823bab000118800a0800a750024cc80124fe600002a173e8c00020802c870091488010088520b0000488014,
  0x8006852d371480020822df90001c0802e5049e4003e080aac90052a8810e0e935400ee080add100015081d0087ebc300011080a85de08000120800f3111edcc8034078c6c00a40209b4008a0cffe800820800d130152f481f4080454100091c81480801e250051cc804e0800ac1008b80803808030a3000bb0801c080116f001d28801202bc8c00020988363000010802a08003370071b4806a0800301008e0881f8080092f56b90880ea080100320214c803608000d30800161109d590008021868005208035a1086184803c08268c02e4ba4484003a080146b004830806209b7f6100001c800c0315c4000408053fb02f73c801ad8c598006c0517000090110ba000d208013870067cc81020800a13d9d618809a0bfcdc000672d0f8004a219d1c023a151af000900800029080010fc3ebd100880813c150000c08012042dd40044080003b499634809a080005903f7e0804a0801c8100121c8034,
  0x3e5c40072bdd040000a23ec1400ce1d8bd0035208055e7000c5480b60800cfb535c00802808002e72fcf1080f808021f100d7c082222c6264001202ae3800b408008cb06e530804605963400020801a351ac42080460815ed100101480420809cf10004b080f801a02000b4af8ec8002a0812f830015a4801c528bdc002a380b0800ae4798a4002408000976f1cec804e0805c090123d8802a0803b8100288c80782cb2e4000c0978cc00140801327340e8c8058100000dc5b3a4801e01c728006c089501b00003080c277bf0c001c08001f302c13c802008007450068e481fc24cbc40002084ebdb000178802e08007c31b831c803c08123710000fc800e080011507184880fc0a6b700184057438004207c20c00ce0820af1001268816e08001b7080028d012afd02320805abb00067880302c4b88000c080018508006070127b10050387650004c130938002a,
  0x90ffc001a08008290059088034047b8004a608005933c91dc80580800b8d73212c805494cfa4014063790c002e08001f30d9b00808c080c8ed001e088004080013908002330316e100a8080099b0ea150804e3f6c9c008408560a50000b4801208014210bb0c8807e08113cf0001d4802c0240dc000408006fb0059f480382af704003408000f108001cf0645b50036036cd800500a974800e408057ef0029c0803008a2f310000a080343b6a18008c401060011a08026270ed2fc814e37d1f0000243621400d00852b13000264803e4288d0019e0851bc900004482da103e0001fa080052fb22b5480121291280004080001f087de0803c08022910d0668806601fddc00320801f39000788803c0800e3500484080240800469007d78803a08051490004bc800c0337d4001816e77400088070a400ac080af4f0007ec80ce0800fa10039f8803a17abdc000c08024cb0036248044,
  0x2a44800a60801c55006bf480482e656c026c080023300ad0c813006759c001a10cca0003a0601a4001a2ba43800b808002410a8fd8800c080006d0800185021391006803b4a0037808005cf69f130808a0800bcb18da44803a08cda800901c9158002408002591ede00803e05335400040ab88db00000c801843599c00240cc5ac00540804d2900062480740801c4f166474801c08016cf000c24806e100003b5d6ee080241b33f80004130590009c0802851073008804a14865401ae0800773751968822e08091c10005dc80e608001cf0a7bc0804603ad04001209ea30000e08090fd0021a4803c40c12401ea73f9f8006c020490002690c29c0028066ce400204efb2401da0800a9f493b40801c08169ff0004f8807aa69de40010ce886c001208025cf002790803808019451605e080be38e14c00c20800e4b2c85208022,
  0x8d91cc006c97136c001e3974f800486de818000c090bb0002808010f3007140802a0a9e54006805a3c4002a08010c100377880d2c0e6bc00cc5b31cc053a0863ffd00008880a808046cf00c058807648744c002a080022317ed2880660804783000dec806c2e61ac0072080158f163b00800e0803b21007444805217a8400072442a040038080002b20a5e4800a0f05280018021c48000808024df090f68801c08001df1bd6e080360838b6f00045c80cc1896fc0006080c277004cb08044130b58003408000ad0f7f208036043974005a08325630000c0804a03b854000a08071150008b880240893aa50000908002080d66100053c803608001d305a5e080060803a3100076c800acd17c0002a133aac002a080143b012d9880380800295b346888040082d0e90004988006cce21400300229bc00206f296c001ebb97c0000c,
  0x8015c500a0c8802c6b6a80002e080340f006d74806297c42000044705f800aa1c3ebc000608001190962788732136ec4004e080dcb5004708802a080096b00bcfc805a08000e3080015b011ad1003a08071db006954802a08003292c8a58806c03ad7000060c9d5c0018080038f004af4801a08002ef0800869005fe1004c0804ed7020508800c081b27d000150801a080113900b44480b808005b33fcbc4800c08007bb04fbcc804e039408005a080d62d0004a48032080092b0063408042080046903ed04800a08f8f530000488002080079f015914805e080051b047898805408000c70800115077ac100323e4f7400060815bff000d308010045150019830510006780820c090016b080080800a130088008016620484006030a05c000e0802a5500c30880a608001a507e48c804e0800a21246db0806808833cb0000408012080142f0018ec80820800b5d07a148808606b5340006080790100be00801e0804fd9025724802808075d10013748014,
  0x2235c0084080e5a300099c82e20800101024468805c08174bb002c60804e78f2a4000c02795c008a29e1c8008808fdd33000048800e0823a650003bc80700c777c0062cb435800a6034944005408027b300627c833608ce38001e080049d044a84800e35c9900018031160001e08008bf0089ec8018080247f005dc4800608192d300069880480866395000028801606984c00300800e213076a48036c391e000502c43800024080ac4f000a7881480818f9b0024a8805405ca000032080189b0152ec807e0801d39001660800608222bf0002a480400804555002b7481f40800d811a60cc80e208003b900889880aa0800d031202e4819e03ec4803ae08002f5035aac81d81cd724000c0c81e4001a31ee80000a08054eb006cfc8008080033b04f1cc802e08000c104b6008092080550d001004801c7f0c8c00020801cb7000aa0803a03243c001e0803623001350800c,
  0xb52c1400220802add003ca880600800097699588803c159780002008000c5080036d03f041001c03abd8000226d1c4008a0ed2b000823ef3dc0066081b03b0004e0831ea837d4028e080049d01a35880420385a400020f37c0002e080de4f006d5c804a082306b00017080300800b5102ea90801202dd6c000c07691c000a0800053031ce0803208001a5a9e55c811a08013df0079e8806c18dd5001cc113d48002ada44bc005010162c002410c2bc008408005510058fc8058080cb6300024c802c0802b3d005c8c80100800059080025f14e49500541e67ec01a608005f3068438807e080080f002e04801808000ad080043f0735a50018080e2430001fc804c03e93400500803e4103cd5480b862ad4403fe92ed9800700805c39000d08806c08060bb00258080020801517005f44800a0800e5d0385f8803e4f85ec003a78b0880014114cb001361f54d40060,
  0x800335163bb4805a0c96f000320802fc30015bc802e09ab300008415c40001e0840a4b0001e4807638dfd8002a78561c002a045030003208017c900319480060401000016080b14002a08006bb04d88080387247f0003c080154117eeb88004080c2ff0018f080303b1090012c02a5b8001e0802dc700a1c480500800e3b03258480160c9690014a338c4c016407ddac01d40802875001a6c801e0824767000d3080a60800823002034801e0814c8100193880240425400012080448f0008f4801456440c006008004bd0ddb2480a0b114dc02e40800985005f9c800a6120a800aa02107c00a80460940082080393d013350801208005a701a16c81040b61d40078080028702c59c80160801ee30137e8804e08010033d73f4800c4250640006081733300022880380808699002578812c08058bd000ca08184094a29b000018810208000e30785dc808c,
  0x82d0a7000a8c80180eb59c001408ad75300005c8036080144d10e9d080161e4fec001808014d5001854801a081fd27000500800c104dc801320805ebb02291c802e096c92d0000188186080e9a100390c800877f96c003c16d86400280d21440038821614001eb1cb18004803c0c80540086407b0001e883420804ffd0024448034081ed8d0000b4801208013f31a4d688018026418003c02cfd0001204464c005017d284002a08028db000788800a3f4ca400080858a400280801b2314b734808412443400c6080004f1790d0802601ecec0082080085f42de60800e5e79e40012185420005a480724003a093d5bb000018802c50f4a0002e01f974001eb632c8005a080877f000894802a080096b009600800825b9b0008e080b64700083483a205bd1006440887751000038800417e500001401f4f8000a,
  0x81cf400042afb1c008a0b1df800320aea5400461194a8001a7abab400820e4b400084080065590760881ce08007790380dc802008009eb0020cc809c12073c00d00814e610011f480a21a9dc001940f67a803d008000f1b409d880fc08009c760c000800c08043ed03c918800e019fac002a0801a4d001c488012357acc000a06ffc0000202786c0030122ef400340800cb500189c80020819cdb0001f0801e24e7f4004e082feaf00020880220ee98c0018080683f01230c80680801e13000afc80a221d1b000580800097080028108d8a103f20c0a3110000048052080074b00c2b884980804c57007a5880b4080006d0adac080801504400016084e04002c08118bb000364802808008ad174d2c801e0801c2d00fab0806808013eb0a0f60804c0ed9780006080042d0068c480140824971000a3c801e11208800124006ac002e4cbc180042,
  0x80151712c59080ea03293c00244eb6e4002201c0b0005a02643c000608002ef02f6d0819e083127100006c807a080737f00134083280806f530005708030c924300002277c24000a080111523623880380800e090045c880109a0938004e06c6fc00da08d03490000288052080032b03660c801a080298f014e408004080b2b7007518802608022db142364803a1553e80168051678002a52f0bc001e43b6d800500844b090000c88012080085100349c808802dad4006c08006d90035dc809208016bd01f348831208006a10260e480960800191263618801c0c2dc00008032a50000a08567cd0001a4803e08bfe5d000020804c027318003e14d1c4003a03ee98008c95fe00019c2b54f80230b27b1800f408003df00cd8080cea9793c005408001f3267c2c8010b6de4c00082499440042061ac800403c29880002,
  0x80014b00fe4c803e0800a75085058802408005290181708006602aa4004208006fd007760807808035e7048a308018080020b00fbc080541e6d4801320b585c058c0800a4900402c808608468fd000110801e066cf4009001f2bc002e939cd800980a5b6800665dc344002a080a10b000bd8807c10da30003c080041900f58880184a419800121ec42c00780800e6b34b9e48012080064978dd70801e0d044c0024dcae14001408c37c700007c805477f56c00520802c570036d880321f7534034c0f5d3c000e08000171f51a0802e08015b51f520484d6080dae90011c88168080377f000db8800c57b450006a0866f4d00003c8002080092f009488801c080003b080026508c461003008069bb0216c0802408672970000a8801e08034a5043854807205fa18001a089814f00002c806009554c000a080009708000fb055411005a63531c0026080f8d7004fd080d2026cd4010e,
  0x34e6c00140819eb30000f4806401f22400064030e000780800b9b2da8f0800c6767b8006208197c002426327c0030082c6030000748016080204d011c408024080026b137ce8809664cd64002625318000dc2c5608000e32032400ac0a409401820800dcd1f90f080640868a71000078804e08379c006808525c004e08002510800335019281005e0800419a020b480a808011a7001794808002be4403dc08000e308008bf0127ed00fc081a19b00012c800e09ee48004e08250400340804bf10042fc801e08133cd00097880140801feb14f9c080220ab19c900000c8032192a8800e212473400320800239029cf0809695ce1c000408000b332a144808c08013d900127c802a550c3000840806c83005af8802408002f9049b8080a00390c000de08002770417e480081c84cc0004098e44001e0819e8b0014d0808a0800a810b2f5c803c0802e0d0052448078,
  0x91d41b000010803402e518005c11c2f000300803c1703697080ae0819d9b001bec8090080f94f001d5c800c080023b00f58c800c04a3d40070033d44000608046b10168788018470fe8000e1ef454007c096ca7500000c80080a6d9c006c6b89640060080703900139480a0dd454c003008240190008f480020418780006080007f17fe948028080004711d0b481100d379c03360804963001a00845608005a7016a0c80ee1c25580008080079f1dfc68801c080d8f5000510801e080015b08002f9050cad002a08002570a91a0803208023c003c08077b901417c802808008c319968c80a20ddf70003c5b5438001204b99c00260800be9002e28804808000c7080043f01bff9000a177a8c0054660edc00540acf18900000c803c0819ba30003cc808cdc88bc004001c2e400da0c0df000a00809037000ff0802008185870005b08390080033d080035900601102700805227000c70809a,
  0x8000e9057988801c0801aad0603908098080057701de0080c60801b3110267c81aec369d80066080003d0e4edc80600871f2d00003c8002277a0800100800a1f001de8803208006f70d2a0c80660802cad00ca58801815ae880004080020b5bb60080060c6c9c00ea0c9420002a080010790153c806c0a971c003e12a228000a4094940012080005306abc080d401fc48005211607c005a080665b0171c080da081f6f90002e48040087dd2b00002480d80b95140186080127102e1d0803208001a50153ec8072875d080004036900002001e8c00106436fec00380ce4a4006408129d3000144832a08004b10067c8823a080332f01de748006080038b0800853004339002c082880d0005308018080c3a7000160801e080251300121c80780802a55000a84801c05f85c00320800779008318804e05b2bc003c01ab3c0016080e027000618800808014cb0014f8800415c3000038,
  0x807f15001024802e1be1c00002080015b09716c80281217f4000808014b1009a948022080582b00c7688032080283d00178c802408010c10755848028080013d00c66c80d2081c675000108803283fc440034080922f000834802608049450369e0800a0800119013c4480a42c9e0400101d5c4400420803d33001ce08080080135d01a3e0812a0803e1d000b04802a10c7580558080045557b1d8806608015370018fc8038080dd35001a0c8018ab01840088c5ada4001e0800dc900a170801a080f47f0007ac80240801b3b0008848076084cc21000048802008772d5000028800c08001b7029890800a089175f00002480424b45a80020c5ca38004e08000e30267a480540c1e7c00060803c0d01d3d880b808001e7af0c6880d4051830001c08003a10708188080080040f09c38880f00835cd10001b880a206d0f40076566aa80072771e340030023a0c005c080044f02a82c84421275480050,
  0x1702a4005a080175d011868802a09717b500000c803c0812c530029dc803208007278ce88880040201f0005c05138800160800e5702f0c4800c08003fd00b364803201dcf0002e04617c008008000a70800287081acd0070080035b005e7480626fd8b0020e080035f377e5c81d6081853b0000e8814a0801d1b01c60482ac5d7c7c007e08060df00044080b8d4d09000b603b18c00487fd72c0042080d535000e30801e080099b00223c802e08009fd19003880060802443004f74801809f00a300000c809e08412c30000408016081ec070001bc801e3948a800245484900014b62cb8000a08018d900279c802a213d80003c022e180014172f6000280819289000b10805a14ae94006e08006230031008444080a17d0006588360c9683801260ecc540088adbb2400181d69dc003c080538100644480140802d7100073c802882e2c400489b35140008,
  0x800df31abe00804a2b931c00ae080026932fad080420800dbd025d8480ac037b54000e0d48a800ba9c4b040126227ac8002267278c001802604c000c0801c45089034800e080154104f0d080c408005150032888018080017b00c88880b608052c700035c819e08150e90007f080a80851083000200816e0804eb500122c80040809a55001854800622c890005408015110061988120080029301b82881d0080025711ed78821a081f66d00009c80060802a55076a28802012c2a80064954fc0004808089c300c270805c947a0800100800e95003e58806606dfa400380800101030ac48016082bfd3000a5080e6067264003a807990003218b07400600802635000d6c81fe2689900198d065e0018c0232e8000a02894400840a8a5c01a6086416f0000e080d2080010f1635a4802e080003514d7e0801e025e24019408042c501576c8094083b6c900003c800c,
  0x800151269e80802004aa40000a05cbec004e08f86d7000030802408000e901a208803c01b750007e0805c0f000b6480cc08007edabb0648002064f78001e02a4f4001e08002e3017fc080300802681051e6080840800029080005907b3694012492c64005a06aa8000723592dc03cc08010f32760048018339c7c006a080580d0018008032087817b0000748010080036d026e44806c01f1640024080008b8cf094809c08009710d34dc8080084de8d0000c480ac04cd4c007246c8d800bc0803a51000d30813212ce2c00d64c42200038083a003000070802e0ba7440060080a5a700281480900801d690e80a4805a080166f02eb00803002be6000424d499c001a0d3558002407a8a00004081cc4f0003a880084bb0d8004c0bf1f000f0a3707003b008054410223908148082f76d0001e0803c0544980044080199700bf208004080075700a248800c,
  0x800ae702cbdc803c080010f0800137023b5500467f7a60002c080b21500b278802e080022dd608e4805002ab5c001c16d21400320c6fb00036081f627000ac48006050f08000a080097713fdc4802a0801933002df0802c0240e8001e02210c0078b81efc010e09f5c41000010801808000650a4200802202328c005c08283b50002d480f6d9df7807e40828309000c308002033fec0010080e09500039c80180886b3f000114803c080b62f0002f48002080011502b78080184758d000281b42000048080f4df004290801e080aabf0001a48072080e9ef002070801e080273501c95c80c208005db00a07080360801163001cc4801008047870048b480020825ef7000a00807c03442800746deb60002a297b2c000693cbc00006ce00b400ee08002a10f5148842e08031c3000f1c806a08123eb00067882be0813381000bf4805c1f9394004c08006bb01367480180800167a162448096,
  0x8017e10068a0801229346c0008081cd9900094c801c0e8014010e1c3e18001e02abc400200804ec102c024807603153000020814dcb0035fc806c143b3c0046668958000e0d0f7c0034097900900000c8012080021d08006fd00cf61005602c6cc00dc08001190216fc80c8080094300db64854c081b4ff000e5482b80802905003fd4801c5b6b9c002a08043e1014118809008003e50069a88012080033701d6c480140951c400340801633000f248050101e1c004e084f5c7000178803a082660500012c80080800f9500b42c8004b81214001e08024b50f5f4080081182d000582e3c80002408001c10082f880440833a7f0000d080600807fb5000a108022039654001a08001a308e6a88072063fbc0094060b1c043208010bb01429881f805950802fa080042504086c80360805efd01b07880140812a99000d30800a08005fb20d9cc800e0800a2100592080cc0212d80012,
  0x8002f52ecb90800c08a4d6b000078803c0804fbb01ffe0802a031134009c08058a90070a48020020ddc003497a3dc006e0548500046202ee4003c0808ecf000b6482f401e08401e6080018d011598804208d7a8300003c806257fe30002a0804b5900076c802a028dc8002408000712215608036080d7fb0012a4803a080001f08000b3266881003e080dc49000e0c804e080161b013448805e0e411400ae080302900315080689fce800208283350000c08029e308e93880140800059080049303adb10010095f1000ea08f538d000024800e115720003616f18c00840800d2b05680c815a080002f083b08802c0ccf200040afcc20002a086604700012c803c0800095049c8c80260826e3d0000f8802a081039f000244804e022d68045008057a100342882140801e25002f708008cb5dc0010206101c007007818c003016f7c4003c080716300468c802a1831b00048,
  0x5713a000a00ad820000806ded0001e080c1ff0052dc8006080496d0012388004613d40004e08018c700bf0480080207ac00a26152b000ca08000b36cfe4c801e08005d10063008044080094f2fcee88096080ddbf007d3c80dc0d2d5c008402918402180217cc007e52e46001840809319001e1885480285b8001010000430fa398801e6f813c006e4c5130002a08017ff02945c801e5d9200000c43484800540801c0902a64080280ec67000022071b400640800035069834801208010c103a80080500805281007460800a080069d24f87c800e02eab0001606971400180800e275fdccc809c0800cf1771a748012040bd800240679b0001e0324fc00240802440032c2da7800783d12e802b609eb60500000c807896ac14001a0b12980036080020928528480e22145d8004a062bac000a,
  0xc27ec4000e08185f5001120801075ac800006cab6840038817a2c00d01b7d7c000e080060703d988800a0801357058fbc820608005273617f88138057688016e0800c6d0017ec802e65da80005a0804325001f74801a081612100057880585a4608000c08004fd20517080c008010211651b0809e02f314020a08267c7000200806a64faac000c0800e570035ac80140839ac700015481d4080006124fe9c800602b798001008002ef1476488072095575f00000c800ec778b800040802b3d0a1f1080145eb098008e080013331314c80180802755054c24800c083b4eb00003c81440804bdd01fc44800608663d30000f0835079a690008e465ce4002a08010a3000ea0801e08033ad007f2c801a9dd53000103afd70000e0814be10021f481ec083491500033481c0130014002a08004b10746588066080366b00141c805a6618d80024081938b000240805a08011d70019748056,
  0x8003fb0800427010f4d004608002dd006f30801407b4b8003a0b7084000e40f1a800c408000b30a6ef080960802395068fc4803e08042b5001468804230f0ec000c0a58d4003c080fe75003dcc800a05d480002c027bf8008a08003b9009094828c4ac1cc005605c710007c01e6780050048b18028809a9b800a6082d205000114802a08045530027d8803608013c3003774806e0b9bc0006a080007108000ad03447d0084080159b001fec821c1be4840066065ca0000810e610004808013370079c080223a9e3c00745df33400180313ac002a0800281005ff0801e24881c016c0a64c401e8038114002a0804067001588801008001d305c7d88020206558002405e490026e08012bf0024cc8462040cb00008536600000a0800283080033d01647d006c089b74009008000b5024c3c807a08000c11c0d00801203d0c40010,
  0x80062b00756c80020835419000098801c0801003003fc0802a0804045001104805c08003d102347c804c0804bbf01200c80960801b3b18c270808a0f501c01ce080004705d840806807e89000240810d210001188082964e8400c208018710018a0801c680a7800024af2240006456b68021c3c73a001240dde38019a7b752c0006080178d034958800c08078d9002a8080e408001cf110c48807e1328b4010c080033dc3a224804250c6a00024085734f00004880300801b830144188006080664702120480140cea5c00ae1644b800520c2e2c003675dab8000608002bda97e2c800e080004f08000892208b10006080756b003dc480100822bd900029480ae08004810057188572087237300003481aa080010f0118908022038c7c00720801297005628810208ad2c003e15b3380016027ef400360808fc9005b50800c04c7e8000c0800067030180801e05a36c0014,
  0x64bd0000d2bceb7c0088086090d0000fc8068547774002a100004f0b4938800408187af0013e0805a081a2db0003e480c6080637700d1a0810a03e62c02200816a1b000a7485b42638b400960800c6d00e4888028080b43d007038807480ccc0002214fcc4000208143c900068880300800617005d88806a11f3c40014080783d000e1480060d6870000a30db0c00080f0d9c003a08000e910a298802c081ea570001a080360818f250022f48010049b6c0006a53c78008c8736b0004608030a30009248068a0e784009c0800359006284801608235001400805d3d00a03081c0080073734fad080e408019b1003d08807408002d70ee900804224ea8c005201f488048e67ee9c000c08004a9b53a24805a080100f0fa870802a0800f25030d3480247e2fcc0042024530000a080010d39dc1480185abdb4001a06cec800281d8bd80006,
  0x5d9a8000228cd8400100864f25000024803232887000100801ead01a49080081da7600094080033d010248803208003f5007774803a08001fd0508e080ba039e1c0006080090500db6080080800c7300a570806008126ef0000d0801c1233a8001e93b94c001a2281b800100800a850033488032145d44001008000e5b0700c800208082b5000a40805808007db020850802a0316d4000808003f11e321480040811f750016ec80060805363025788812e041b24000a02e4e800e40943e0017408103c30012d880b40417f0006608001b707197c84aa080008b02d3f081bc0815f790000a8803c08010fd002400801408038e100744880060809bcb00056c807e05c9f0008808002512ee3c0802c0e72680030082d6800160800209410f4c80420801025059628800e06d384000408000530c23ac800203b6f000d2082c7b90001f4803608004c72f5420806008000ef080010d095ce10030,
  0x7c71c001a07df380096080321d005434806459607c0074081ea430000dc804608009e302580080e00809aff0050c0804c034e180030080148d03d4b8804a9793dc02d0082b59100048485d001b5bc003474f1fc00240805617000aec800c0d53cc000e08011c5004ff0804008005cf2e9ad0801e051d8c003e35018800300c5ac8004c0e80e0001e843b4c0024260fac00720803805006eb8800e2e63c400460800511d63b90800205062c00360c8860007c783ac800140947c0000c08006b9027998800a27eb74008a72eb80005a080661d000c0c8048db711c006206d5980004157050003c13b4980030080abc5000168800808002a1006628804c0800b572c2c50805a04f08c0038080294706f4dc807801cebc00a00731f4011c06f944049295b0c00348080567500f670804c,
  0x48b5940090080060d014cd481f00821b9f0007ec821ca453ec01087ec93c001a0801acf0058b8800a0d62e4008423dda4003208024dd0e7fb88036080017501819c801008180bb00092480867482200054080025f005eb8800c080fc0100032080400802a25043aa0805006b38000940804be5014448802a0801a89000ef480a448ac6c029e08000d3021d8080b408011a5001f0880321628d4002a083fcd10000a081540800493074b08800e0801ddb00f164803c0901f3300004480768dea4804ee083d00f000074805a083ed290002988060080076100e5d8800c08026830391f0801e05b514000a066d8000020b14340058212fac002a44ac1800182bee280162081ed150001d4803e0802135048248801208b345f00001c8012622dc0001e080f7a50050b48022ce8440013a0864ae300010c802803381c005045698c002e69e580001a0800e2f5624bc8058,
  0x80c0190088a0802a08010f10038cc814a7c337800b80802f7d0008888030024588003e08011a5007ff4801c0430ec00481449e4000e08000590434788010080033d010ed8807e06140401200800925299a8480562f5ac0002e10c6740012028bc000200801e1307490080d25b421c01d8080f8d70004148008088cced00008c8082088ed6f0000788026080521b01937c800c0801a230010548016080109d00118883440a4a8002b834e47001e485b708007444b96000060800c0700aeec805e3544c8002c080007f056bc080040855669000228802603f67400287b1bb400140800f0700242c806c080114505fb94803474df9c0018080004908000c759247d0026080015123e7d880a608003d100a50c80200800ceb0044fc800a08010c1250e18800c97b60000480800a75033c30804208004491f9c448054080189d00432c800e080bc0300645883404ff4e80020080018d00927880ba,
  0x80049d5bf88081fc07ba68001e08638570000e48066080008b042a80800e080085d00b8ac8016080014b0160f8800208042d300115c8052080065b522db08086080d5370004ac8048112f9c000c0808dd3002284804c0800edb0109ec800e081ce8000a080006d0aefe4801a41a2e0008408278b9000de8807608009710752dc80c8080e87500158c81600800503739fec819e102360036008022bd0340e08156043ecc011a08000b5080010f0695410030893be0003205e4d4000c0802e3904d2548046d4d1c800620bf734000c04f30c00c06866440006080079f051770801e083799f00071c80040803437001104801e0c9ed0000e0801b250170548018088ea6f00010c803a080045d721d7081a6125efc002e404178000208297d10003ac8022be7340000808005d5004db080784d82400624d39798005e0800239dc794c801808058730090fc80240f5cdc0002080013d24cac08030,
  0x800089080016705e7b9001e080489b02fcc4813e01abb000480800095a30200802c05dd78002808314650000d8802c080450500890080060804be900e15c801c08001df080030100ea3d003208004450137c8805a0803a270017cc80300801f990052e4804e37577800ba76391c006a08004190758a081200fd920035c1bd29800f0af7a280252082f6090004cc80240bce44f00000482340800fad014dbc801c6fa02c00360801f7b01ba5080140711e800400800727019b788002a8c94c000c080e58b002f5c803a0800641006108801e080c9190006cc800814cc2c00400807d1d000b4c806c059a9c000c08b296d00005480a86c35f4004a03e218001eba23fc004c0801d210029f480300d539c0042080003d0a950081080486900228080015b017520825ac389ec00f6080006702ec008172080031d0ea69c8006080017f04b030801207683c0002082e8a9000058803a08007cd00213c807a,
  0x800827d680b4801e0804165039f008008c3a630003408020ff001b1880c208ae4bd0000ac807e08041770461a8818008007c910faa8808e08001010210fc8014330a040040b8d16c0024080154302e5cc805008010c90056cc80160800175178cb0805c08023b1004bb8800a080064100f27c800605d8b80012081bf3d001efc80200741bc007201af30042a7932cc01e808095b900023c805e0c5370001e5e04f4003e1e3c88003c06a60000400800cfb382f80800e081cb190015ac80b209d800003008175db00042080180801d8900a29081742870b800800806647008ab8802e0ca374002a1e08e8000e080016100c1cc80a8028b340012081808003c0612b0000a085d64d00003c80320800685094688803a0800c6d0367ec80b0080008b0b018c827690b1c802701bf11800f6081e62b00028c81de0257d000420c8ed4003c08003a10411248066,
  0x66c168001405d580003432d0d8003008012310ef838808408002bd009db08090084d6fb000030817c87ad680046080067900264c800e080131900833080b2080031d52e57c81340800c9500f2ec80220800de7017be0806001bae0002a08010a304d634801401d77c020a080e471002450809608024b5052024812008000e908001070bcc8d003408006fb3bb314800c0807621000c84807208000ef2b74c080064a01e400380f6b44005a1b4bd00078b181e00058081be150005708014071a3800a2080075702cc54806c08091d900877c80f4080207d0075b4806e080486b00b858824401bf60006e080e6e900032c800602ecd800400a5948003008002dd1e13388036400000354391480920805053004ee8812a1b1644023a0854c790000c081100227e0002808000350982b08012130f2c001a4106d800180658e8018c080337907e5f080240800d3f0077d88034331c8000a2,
  0x46d7400ba036460003408000bf080011b01baf90036080ebb70018e480240800e09103ac4800c08112b100062480140803347001eac806c0801acf00d71480cc0475c4009c080199705684c83660801ae302837082100afe7000fc046e38002808016db0fbbf8801e3fa1c4001808036bb01416c800808005e70d129c83362c2ac00004272e3800189ec238002a08021f107d48480180efd84003c083b97b0000548006025e0000180861f550001b0801a080103900886480101d60dc0008080d4dd006c448004080033703e91c80062fcbf8003e5b0b1c0058080063d052eb480501121a400a2d6ad08004608b02790000b4806c1118ac041c04699c011209ba86d000018819801a2080014286570000608051070151cc800c08014b1003d5480180809f05005a34802e23b680000e714e8c00242b1ca4004608000e30159f0802c0814f8f0000e88148,
  0x80380503fca08058080023300abf0801e1097ac0002080034708007d30064f10028080006da118a080900762c000b00366a0000a036e34008c1fe6a400966734c8001c104d9000e0080006d0913f08076080128f00461480620803bd10007a0824a195c5400c8080365300fe84809c0844aef000104823a0800fd10531b0805808008cb001e6080320878dc100005c8034080f7bd000b0480960802d6505a438804a089886100005c80880800cfb0d140c80440806c3500124480ae0802c2301e3a080880801885007dd0801e2713bc0084c3ede4002008262bb0002148028036954018630d410009c080cbd5000288801a24aabc00220711c0000e08000830a45ac802e049d58001a1add7c005e9250c800500345b8000a08043e100527483802ca67c02203eb02c00b008002ab0173d480cc48b8240016081157f001a40804808168970005d080607fb510000e,
  0x800043080018508fec9001808000df1042c8804e0801525015f54806e08a200005201c5cc00560490300028080004908001bb3862e1002c1080080654082634d0001a0808a080017f0164a4803408e3725000024805a074f70001e08003970162b480200804b49001204803a50d6c0000619b5640002147fd00036084a0ed00010c80220801c4509a6808024123528005408001a51a9f70801e353c0400060801c9900091880cc135d50001a0800f6b00bc5480223a80780042951f0c005a049b0000120837b6700006c801e08002b304ce6080243d76b801040800409005ef080c407b2b80006990e1c006c0800a75035db4800e081f74100009880580801d3915196880f80806c9b00d6a881e01c8778006a083ee67000054828408005cb007bec812c80d55c004c0472a4001208b16b30000488002080bf0b000c34804208007e100a8708034291fd800320826029000dc48102,
  0xd9b58c0034084b83f0000fc81dc08000d3080011b2a41bd015c080b01b0091f481ba080d23b0015908030080044f5922f08048100002b9a93e08080080010d080017504d6e1022208fa57100004c821c08041bd0200d48054080446f0004cc804c08cc4c00720800ce50330008006056dcc005447c97c002a08001756587b8801e08025f7002b5c8032080c9b5004a388034355530000808003050f3b60802a01c4cc006a02ca18001a08016190020848004095004100000c80200802cef000e24803a08050c9003108800c0809829004dd0805a053f3400f24dae48064808001af008b888160087bf5f0001388008080044f7c323880722ef81c001008a3c8500003c802608002d70800683006b69000408034f10232e08024080041b006138802a034ddc008a088bc85000030807a080013d0800185070c4d001c08382c00b60802363001a6880a883168800604b9bd8002858f518006008006f76e5ed8800c0800e4b0ae2a080380287900064,
  0x31e0f00012080188f021804807808002f90b69f4801e22ac400104929ac800820808ad1001f2c803608011c30171a8803008d16800061973c4001808061f100026480060742e00038abf730007c0800827005c28800e2255fc001c08051f50182f48084080457d0367bc801a08008410a01c880840801025282ee0802808001c9007e908192080b2c300039c821e0801b6b012550801008000ad23e0b0801208085db00032480328d04e800460801591003b34805aac2af8001a029a34004208042f1009f10801208092b9003f8c80d20801633009bf881b02e826801cc0800133040bf081260806c3100af448014080098900208c801e08009070054208114081b8bf000c08805a080634f001c348046080079d7fd9888098ae9848003a8bead4002a08003df0141008008080006708004fd028e1100520800257008ea4802a022a58003208602db00002c80d616a47800480250f80014095c90002a,
  0x72fe9c00060806fbb000bb080944fcf080038080044500f928801008207cd000108800e2439a400601e730c004208002d708007cf0050c9003423fe500200bbdfb001722a7794001a08003fd014398800c02abe0001c19c968005c50e570004811246000100802a6d00348080540802e0300ece8803610f254018808001d3030c8c84720801bd71c648880320801c8b000afc801e1214a8002408000b5080057701d0f10148025b00001a183d6c0016080403f018060803208014750ddcd4803a17b458007e080009701bd44800602ae40000c03c1f80050ca5218000c09d730003a082d5db0006e480300899f400180cccb400080fd54c01de1134600062047894000408000c104df648012035d90000882f22002f408001379dadb881680800293027b9880720818a9100037c81f80800e2700172c801208014d50087508070,
  0x80010d00f288808a08001510ba4d4801201ffe000306ed3c0000e5838a40088080541100699c80ea080c953002640801a34a1dc007e456530002e1203cc000e02d598007e0800493909dcc805e080078d004b60827e085506d00005c86700800dbd00a26c80180800b570654cc800653db5800620800647002944800a0819a3f000330801e08019ab1129ec800c081e8870000b480020a72a800300800611055f28800408dc9000060802d6100ab5480324b154000480775700058080006508000e90c7b01000816c19000f408031f7007db8801246c6d40062080011b2d10a08024080018507da88801808023c500c608800a08000a30aff44804a0801471008b00809c3c2ed80160028cf8002a0800d81011e74803c195d8c00f6b075d001c808526e70000c0811479c8180336054174001a08ace80072107144001e8774780012082c5cf000064806c,
  0x801a21037618800a0267b4000808007c90bb534807008075d900d3a4806e0800d2d69228881cc0c32d000bc243d28008e038d24001837c50c0006080005918d800806e0806e7700f80c80a2080058f01d8a0834e5d7724035e039fa8004a498bd4005808025810005f4801408916e70000ec80100a47e40006081fefb0001b08014088c64d00006880042625c000560806917016a74806008003df0e4bec809419ff7400500c789c9000004802208045a30191e88074080565d034be0801008874000622ffb7c00520248e80038080138b00a7a88028433a28007a14dbb4004619081803c6080305b000e7c83ae080137b0020d08002080094d003904807e08528e900013080040800a6f0743b88008116f98001e0cae04000c0804831041e7c8096080095f003bc8805808176710003488026080157d005054803c08050d5000bec802a0802e9304ac908048080042d00d9c08034,
  0xd61a8019ea03f94049e08000d3019a00801c02920800380bbec8004615438c007e78fc3000480eb740003e0800779011bc480240809931001ff4804660621000302f763000363eac3c002a080401b0027f08012080228704fcbc805071fbb4004608005fb10f38082fa0800e570821c4807e08862370000f0800208012cd055b94800c1d83cc005801cf8c00300824209000924800c081b565000eac805a0b5ed800320f7324001c080006d030a5c806808009710388cc80181c195400b41d9e3c01300800b8902e26c81400313fc005a809e00000601b86c003416416c00bc3cd72401364e5478030e01b454000c9472fc006608002cf68153881684d0d9800400801e7100be68805a084bdc70002ac80182dc12c0038726fac00040800a9f024624806c10b6fc005c8356fc0012,
  0x2b80800040848eb90002108036081be35000d7480304a2a0400303e159400f208080c900faa08046080654b01287c800887cf7400060ce2d8005e0a1e8d500000c801e08000d3482ac080a408001a300b288803c0803b5f027d0080d8373af0000a0560dc03360800107186a5081f20808a5b0002dc800c080038f01eb7c80c0115b2400ce290be800242c8610000a080049d129cb480140800511acefdc80a808008331af86481201f147c012a0800191087b7082160800ab500f81c8026cc846800120813f6d000e8480241ff60400220a10e8001a080db23000704801c0801e2b00d404806c08016bd20a3b4804408016e10079ac802a08000df080010d01001900a20800f070010e4803c0800bfb0015dc8046080006d08000e369f241403c0fd1b800202132f80078dcbe9800e4080c81d001c90809c08390110001e8806a30a2e4001a08007ed017b1080223f459c007e1d4750002c,
  0x34906801620800c4101a04c814a08001f3a21f80818c08004a3034d2880aa080026565d2a4801c080076100c23480680e8414002a0256880030077e78001c059e2000081e63d0004208556390001c4800a32ccb8001a3fe8dc007608268cd000c18800e0806ff5005e8482d00801327016c3481a201fe7800e00807f150143d88012100001d0852bc802a08005152103a080060800283006914800408a5f4000808220910000d4802a0809f61000178801e0d354c007606c78000480802629001e3081645de2d8000a080049310da9c804e7afec80038080156b1e9748801c2400f0003e08015b518dff4812a080003ba7520080de0800cb508e17c8284080063d90a9cc81803018d4011e080007121d20080980806cc700fb90807c3a864800385cb958005208653db00006c80f8126614001208055d9008ad080060802a89000b848028455004000e08007bb017c688060,
  0x827b510003fc82000801d5d057014813c08004a3005b14824634b480001208016eb0086ac80020800abdc0f87880221938b40006080394d05b518803608001fd028044801a0820b91000118801205d2a400c0080628d0003d4800a08081430080708018081034900048080080834b13000770800c085aa9f0000e8805a085837900004480cc08d350100004482a40800a81005904801e08b21e900001881340801a4d000b2080d20800593003014804208087c7001618808e54e91c00320803a270008988306080234500533c802e350610000c080014b040758801e08121b10039fc80d209c8b80092080023b19e15480160800515933f7880023d07b4000a1fe450003c0804a0f000858803809ce0800426f2bfc00120800347029560801c08002a106b23880860f9cac007c080042d13d24483cc38895c00b406ba6c0008080341303725c803c0800ac114dc74804c080107300384c804e08021b306ac3880620800a210f37648046,
  0x80a7150028cc803a08001c9030fc0846806fd50003c080095f0795d88014080055d01bf50800c2aaaf800641670100026080028307af5c8046080568902413880b008012c1043588804c080240b01266081a403a18802940269d0000e0d5e14001802fca400460871d190000a8802c144e80000c080dff1006fc88006080577d0006f4800c8c593c001e08020b900bc68806c08005ad0ca99080be080025f02943c8090080a1530006e4803c60939c00800803daf00a1e4818c0819111000164820a0802aeb00857080ca080631d000aa480240804be501452c801a6b49e0009a08003f1063d8c80200804ed1000bcc8016588b400014080a05b0016488048080025900c84882c403f500013c6effb8008c1a2a5000664ab4740022080009596e0a0803c1af028003c080007f02db70800808003730938e0801c08015b516f878802a14484c00240800101018564802c028dbc0058,
  0x80011b0bf040802c080094f699b48800408005c901aa60803201bb3c004cc2891400a80385bc0098a1ac7c01020800a7b0ea0a083960800fe9005294800401cdc40030a30254001208002e70709688014082450b000280801c0801639025b78807a338f24025c08009d90028a481f40800751036e9c815a08001513327008008c56b70000cab7a48001c080c2930004e0801808000ad02a6f08002027e6c00041f97dc00060bb218002408016a90011d0802c6d533800180802d1d007b58800a02982c00200800517041f3c803c0802cb70010cc802a1b1ca800760826de90000b4804e08e6e000061815e400547d1b040002080817d006388801c0801915000bd0802c080873500cc0882641a1c50010c0801597001ed880bc087dc0000a08021fb0286a4801808fa6c00c606ed3000060808fb7009414801a117a700006080f42b005f3c8138,
  0x80338305c9b8800808006d3053be88084154f00005e080009718947481c230ec400182401b5402163872900144080008b01edb8801e31fbc40016080062f0088e0800e7c939c005810722c008a080065b040740801e028b5400d408008a5012cf4802a01f6b8001e893fd4007e080069d090290805a0801edd03f3a4818a0396d8007e08001c15b4f64802a0808fb900019880480801367088218808008011270170788048083d98004606d83c01f208021d704bbe8837a081b52f000b1480340b5cbc00e412cf6c002a08045610007b080180805345008400801a0800859c5fa14802808001af010fbc800602643000140800ffb015518802a34f8f4007e081d1c10000b88048082401f0003e882da080114531e78c80141d6564006c01c3fc000c2bb59c00907de444006c08890c300001c802e08008a55858288014036ca0001ea46b4c0052,
  0x708c0000c1d70d8008a08000ad462b04802a080143b08fc4080423a25dc000e08001910169a0802408001eb01f83880546537d0011e021264000c08004e101f9d480020802f57059488806a0800107b1b4e4804a08001fd00d4908108080062300d4e080401a4ea0014c0685a800240800a6100f500816c08002a50628f8809eb87a74045c052534001e082f1800cc0715a000a208798c001004fd1c000c13ebac008402ff34001e08000471f99208030038ac0002433e6880020148b88003a0811bd500069c8018080205f09d3bc801a0854d790002e0804c080dc9f000e5880540801ea1008fa08186060a14007208056e70006f08002040fe400400800c8901f8548020079d74001e0894cdf000050802a6840dc00420aa5b8003c08007456333e0802a08384fd00026c803c08311c0004076cd400920800de7005bb88028,
  0x80771b0012f4805e08003df00ba7880b008065a50005088004075870000c0800ce3045d08805008013f9003278804e088137700011c80a006a6ec016201a86807b20860169000034800c15224c000a0800a3918f55880a40802f6f00094080b40805cc9002f7880227998240006020a48001a080ca930008e4800a080003b0800295055ec10018033d50002c0261f8001688c77c00067a0d00004e0a3d41500000c803208011d10f62008040080010d3c2b80803808072950086508006080055108006a300313d0022080059330f9c0805c0802225051ab8802208001df00f6fc8044080394d0006bc802a088eb8000a0800821001bb4801a08001d306dba0800c080011551c3c8824c18e390019ecd332400100800853035afc801e08d4c8006c080195b001980803c08045c700049880600800f3122192885180800347007658800444e4d0006c08002ef080074f0065b9006e145fdc003033fb2c0054080c547003e14800a,
  0x80010d5789b88050080115f050918800c0801ebb005690801e0801bd1000a648028da406c00084f20d4001609d4b800120a48a8500000c801a08004d51ec250801203e914005816af1c026c10e76c02743f3b0400aa03b918004808002bd00a348805454901000b4080e1c1001a78800a098e095000024800e081db6f000608802e087f24001208012d1091788801407dbf00010064650004808004cf4d9f408030080043f00e8e0803c092ce2f00001880cc178650006e211274008a0c5260005e08013bb0010d4812c0805413001e0c8018083cbf500051c8014082457b000074808808006d901a79c8030a26b94033e080900d000868816608007eb01d66481ec0800463003a44819297e840002c08000d39f0b98801601c05c006e0ab4a00046084b34001201ca10001a27e594001ea997c00006080002908000f10a247d004e080616f0243088042,
  0x9ca7e800d2a50fb4004e0802a1d03cc18800c080003d1d010080500820b9700082080520258540008080170f001d9c80700fce4c000811e054002802682c003c4ed20c0030201e0400f20800257018d30808404a00800a211066c000a091110001808008db002e208078067e90001e0aa443f00000c800c08005fb02565c8096139e30001408000d302a0f8800418ca80006e2aab6400820801bd712e6a081a0019fa0013809b2701000010811e1e65940056080160f018e6880a0508cf8024e0800ad90125ec801c08009d90019a4804275e610006e088dcb300001c80a6021018000608009c7008e44800c080448300633c812208008bd0142a080104b33c0000c08008f505df4880200800ae7632e488060084ae8b0002688084080001f14d0208070067bc00114a0021801500800347004a5881340810dcb0006d08192d2353c0022,
  0x57764001e080033508003ad014121002808000c7bdaa7080060802e5b04bec4800c0800dd301f86c805007bc4c00be081b4ff00009080240800029083c8880aa08009c7028a84808208027d10016b0800e4b01640006082d2bd0000b880220806c830059f480a808003df3b6514807a0804e79008a40807026da20039287005c00160806d7b0002d084284a62400024087c06900002880d01536d800185a004800020807e2900749c800a02fcd000620ca7c6d00000480160802cb3002a6080301434c00008030a700012090c8b500004480d619a5200012080f3d100030c800c08045f500096c806c080081504b30c802a081dad10006d8804408bae3900005080160805dad029dfc8062080002b080013d070d0100160800fd32c81948008021c8c00400d6c7400b4339f8400448cfb64000a08167d70009c0818e29d77c02460801997068788830c0800a9702f980801208064f100049c8036ad3e30004c,
  0x534f1800b40800185080035505052102fc202618018608046f9007a24810208021b503dce880184db8f8004e0aa86c000a080152900d7b880440800a8500dcf080120ced7c00246da534006a08513eb0000f080542e14480006837da40048080017b2b45d48066055620006e0802405099c5c812a0802d1d022e9083269bdddc00103736d400264e2ba8003a0802c93000ec4800208000e30211c080480245f0005e65b26c0018599c1c0014240334002e080010d16584080b008009fd08eca0802836273000c606cc0c003e080388f0042088100080028d0fecb882600adc9800701000047037488800201f91c00789cc0bc005a64e5c00064080022d054af881460530b40402080015b38d158803a0801de100ab848050080009508002650369a5001006d53c004a08008150051a08016080051700345c801e165348006019be28000e,
  0x5bef80028080387d02afd880487912f8000e0e1df40054080055d00a454806008d50c0018080042d00a81c802e0800277124d58801a6b79a4001288d6b0001651774c0038566abc002a080141b0bc3c0800c03605800540800b29015800802a080518f0143fc80360826ee10004c0801c09b079300001880322b3244004c080048b005fac80500d1abc001808013af00370c804e0800dd504baa0828e0874ccb00007486d00800c3152f53c80060803c8900220880240800115012750800c42838800140800d55006bb0810ccada7800bc080b5fd0005c0806a7b321c000815eefc003440962c000808194a70002b4800a02b650002006181000180800ddb01f1e08004080a2d7006c788030447ca80014080c635001130805408001f7014678800408035d50035a080360814a470001bc8008080260f0017d480640fbbbc013a071d580012080346d00085482fe,
  0x800dd50107648060080026b32da44809e2023d80076080014b00fbf4809808187af00028c8024083134004602c988000608007cd04e7d480560801127019af08022081667b00192c8024085c3350000b4801208011a10b6be0802008005b3266f60803a08000c10268ec8032453278004c080032b08003f10169b1006008000130800095166e3101ca080bdbb000e3c8010082122700009c82060863f00198075940008408036370114388052532a7c0032080028132adf080406305d00006095b37100000c81be16dbb800543d3a8000a80e2970003c783748007e0c520c000405daec003e774968001e05060c004c08538af00003c802c11eb34005a01b5d8001c0800cb30287a0801e0801e9501929c8006080012506631880ecc1ba00002205d9b40048080430701e92483060800665270c60819808006850a2bd0801a0356cc00161000011a46af0813808067450007e08014,
  0x20da002da08003cb004074823008012230047cc80042146bc001e080003b080006d7864f900064e852c004e0811ec9000a20801408536b100006880880f7fc800128377440038083d2530004cc8016080006716fa58805408000b3a98000802602a86c003aba0540000802e150001e0859f9300005c80040805e850259ec80482592b4002601f33000d07c119001d6080010101cc64815c0800a1f04c73c8034021bc4001e0800199009ee8805093e5b8005408023c50052608118143cd000620800fa735173c801008005d518aeb480060ad100005a0803bff00534c8006035ac0000808a2f190000d080b408000a3399c0880880803653038e08833e08084ef0008448012085b28006c033a400016080092f24b19c800808013df00466480040bfd0c001e188dc000500801b4701d960810c08c868001a1418e4002a0801951007a8080a80416f0029e,
  0xb1c040006133610001e51083c004c08000e9053d548116a97c9000669bce04007008001610800175048055002608a104100002880160801db7011a3c8012057fa8003e08001f383b3cc802e08003b93bbcb080b60800abd00c274804e0800e7d1309788016080640300030c802a0810763000d3880740d52200034080c5410032288300080083300aab8815834b6f8001c08448c10000f0801896552000720a24b2500000c80de0800107080010f310381008c01d3080048080006b08000710d53e900647187d000240b1f18032c08002dd00db1080220712d4009c131b2c003e08007f72b9b38801608000ef01a934801a1d21f8001808022ed097168801e08008bfdaf89c8010080058f062c6480140801f01024e8c80480338b404843fd67400060417c0003608212db0004bc800e52a30800e221ec1c0032080149f2a3e308042080072711e81c802863c0fc00c622c0b00008,
  0x1c6920003c042f18007808000e9165738802c0800db718a9a080122eb60400420802add00092880180801727003238801e0805d5b00679480120800f31000f28801e3a708c003608000a702ccc08076391d6400aa92c180002e08000a705324480501d88d400c408005932635ec809c2c0574003e157b6800c00a9ec25000008842c0809c650002b083a0b4eb50000e13b404005e2fad38000c512ac0001e03f1740018080135700435c802608a5bf5000058803c146f500010735b10005c3633c80078080c17b0084f880120800b3f097544804805713400040800a49006e4c803608001010bc2e08002599a34005493599c0094429c8400120800e5d056568801e44675400a208000f1087ee880060818c6b00011481ec4a23ec02002050ac04ae08ab87d000078804a0bbd1ab000004801e115358009a096b4c0014,
  0x80055d230474809408150650000e481a423207400185a366c000608130b700046880b606223c0070081381f0000cc8060da4ad40048080004f7165ec804402d4f4002208009a30207f080500800d2d0051708060081635b0016108106080009d02673c817c080146f00292c81da08008dd007498813001ae68000204d56c0052134c7000380879a0001e25f8bc001001a6f4005a0bf730004e01ae2c003808039bb05042c801e080269f0042e88100080366b03670880740803b110118a081440801f97002bd880c603813400100800151080017b0434ad01580802e250026ec801615ac50004408217df000b38800a4e434400b608000ad08001a5071eb90022080001d19212c80020800089100b80800a02cfc400447f1c0c001e08053f500848880cc086a50011e08088d300075c84320800b1500b490816a0800599ce144c80580801d7b00eb4480960800d8b03414080060a0b88f00000c802a,
  0x800757dc18208074080151f02373881bc0bb7c0000408007b500d15880480804be902da38802402bb60001e08006f76e0c948014627d84005a073168002202e944018c0221dc0194048cd40078080c1cd002dec8010080003d936174802aa2d7a0001a0800b5110375c808e08001f30800259017611002046189000700f9db000b00813d5100019081661ae434012608001fd07e8b8803e1c216c001e080006126d5c080040bbf38001e0800f4f2f3cc4805a04b018003eabdc5400de08001b10fa3d080ac042ee8004e834ad400960813dc90037b0803eba0bec002408001f7020c9c80ac08068710002f48140ca37fc005a0811767001ca08016080021d08005810162cd002c0801a2f0020ec800a080032b07a80880c808021e5000f888096cc1c8402a0080624102600c8016080059300642080086c403000ee1695b4005a0808759001140802a1e9aec0014,
  0x1d5ca4046403c1fc00180800d870ee8bc802e0815ddb000600802c080afd5001c28800c0800083030110801c080274d0140b880540801a93000ab0804e0a7f1c001808003f509bcc480380801cf910e53c801808017c901ec34810c072054012cbd14dc006e0802b550b712880de0801ec10dde6c800683ae50000c040c780024227050004c080430f00235881d008038050009f8811823146803f808009f50043288088086178002c06c83000240fd048002208011c5000d148012037c2000244b7908007a1762f400340802b7b000c0c80440801499005e9c800a067b6000e6080080f1bb26480900805e31001b6481320800709005690807c08002a5072558802c1514800060296d40004204e91c0016c7b570002a0800259027fe4806e97bfe0007c08f4b3b0000188060080607900ee3880126039b402f408008210043148014080da9f000fc481ea,
  0x611a00006080bc6f000a7480300800377083d3c80b4083028d00006c80da084d78003008028bb000a88803408578630000f080440803dbb0008d88018027698005a0802f75003ba481320800c83008ec0802e30a7f4009c0f5b2c004e08072d900d23083ae26442c024c05367c001a035fc8000608014d50391ac800c0fae8c000a02d270001a32865400f608005fb01ea3080300800595047f30803c08012730422f8815a0740940084824cf4003c0644c4000820104400a608000b504c578801e08000bf01563c802c01f7a400480800853633a6c804e05abc800483dda380018029128005408001190a7480800a1853dc003e0800823005050804607a8140008080043fbc539c8042102730003c080c86b00029880b24ed2e4021208207bb000a1080a815ce800030c9a1e0000a2b6e54000c02af6c02d0,
  0x8000ef012f4c801e080031d029b48804227206c00222fd15000260805245000dac801c0828ccf0000fc80980800b4702ed2482ec08016c30069e484d0d9da6400400802ba50306fc802c08014bd00147480180779b400480a8ac4004c01e30c018e0845d1f00012880060804cf30235348004080c07f0094448006080107305ab8880120837fa300006c80202bcc8400043661bc00680803a4b0051c4800a684bb8007808fce800140236b0001c08007cf05467880480ad0b8002a0805a130008dc80500b28ac003c1298fc01f002871c0110097dbc00c608013eb002530857a538c8c00268c14f0005a081a61d00015480220800a570c0f18800601c50c000208008f90d4938800c082be6d000670801c55bbe800440800419032ff080180803749037c4080060800a63004f24801c08ab31900002480200396d400be080001f3c6540800e03ddbc0022,
  0x58084003603b8b800300806989008348801e0801433006c1c80060802467079de08034080004708000c705f5c9000e01a09c005802343c00b4080058f09cef480b61966e802e0080010f05c23880c6081341d00032480660371400032080048b11a4cc803c07579c026e0805fb3001a288012bb4694002608389d500008880cc080009508000ad01a08100ba080d50b000394804c09690c004208002f50103b0800e16430c018c01fe140004646f8c003c08dc3a500002480260861e8f00007080520840d470002c480063f69c0005a03a50c00660803feb03abc0803e08010250bce0c807e08069b50040d8806c0801f0100dbd081600802e0d046b9080da52a27c02f21e9b88023a080089b001f448024037b84000223c008002892b878005a08006a3562d048044ae4984000601c7c00022459e7c00360d6ad0006008001190b0df080ec080adc30003388012,
  0x800ce50021ac807208016ed000a60806023212002b0080467f0018c0805c026ae8000413e0000080c57d00004e06fe8c0016080031302ea28804408095170005f08016080cf9d000774805aa71870003210c97c001212e648002a02aab4004e08073e700903880160810187000a7480b69eb540001001e5a0000c080287508308880120229d4002a0801e89003e1081160800c83001cfc803c35fcb40118080016703e45481880800c5f014cb4815c08299cf00026c823208000d3013350802404a238011a08005bf100dc4828208006b900ca5080480800af1002a00802605be7c001608004090d07e88006080142f004bb4802c0800977cc1324801e34a4f80018080074505357880060801d390020fc81a208429830000a88020080503f00045880280801ac90009a8802c02e48000dc080005308002e3079b1901aa081160300062480b0081807d001784806609d898015a08001670a84ec8110,
  0x83010f0002b88020023ed8003c97ad1000220801de1011e148024080249b03de3c800c0a0d4c004e08001bb00b8b080fc61b5280020082dd030001788028b1ce280068080068300c08882700ec7b8001c0754e0015e45f13c000a22e930006201ceac0022084e280020222128002e154e240048080246b0eedc480480803cdf0041f4809021b2ec029a14b788001e08019b1000f6c805a08042d3004428801a080028104bc44800a08022e5020d008098080540d000c70800c081e8bd00182880580449e8000c080028d035a90813a224dc400789864d4028612be80017c080037301776881360800b570078fc8030d95ec40032bf7a58000a08001cf0350dc800208009eb004f40802e0c04a400d2080074f011940800860629000de0804219003a0c803c080025f005e4c80720a0fab9000008813c2f4360003c08003e5017c288032,
  0x133ff001d43156c80154080595d0097e0823408022a304993881760802353000824800c05c864003a0802197001200801a10ed1c00a60800a57084a80800220f204000ab5b1c800120801e6d00120c800e0800bf5047a0880040802eb701b060807a08002512b14d4808a0805b8700ca88801e082487d000134805a06bc0800224c58940218080286106e344807c9c810c0042093168002c8478e0006a56783400c20800071051ad8815c080042d008c50800c026c9801a2080062b08e83c82dc0a6708300000c811469573c00b6091cf8900002880360801139001214804608002a5184290800e08016d3000d94803408001e703e544803e0b50300024080281f0a5038803408002e705b680806c0564a8001e118c5c008414904c00bc076b64018a21ead8002a0d7cdc001408002b3011654803c80c6e4001e08289030001e88036237ebc02da,
  0x803209047c4c802a08000a703252080680826f00064063af800321875d4008e08006f70035e8803201d07400124800002acbf44c04c093e8cf000018804201db1400aa32717000ee08022db02e4f48006db1428000e0220e4003408000a3080025901f555000808004090042d4803608234f500107880240f08e0007056dd800018080157d30315080600802b130006908018080160f03cc60802c0802a65006ad8801008000f1080017f1bc52900d808593f500016884500800e7100c5e882c6564a24009001d31400160806a3700a8c08002080009d03ea34801c080003d0c597c805a0803e0501ea5080320e3abc0012082a119000608802a080daf50041b4808e081f127000a9880a208001fd007c5c803c0811f390013d4802c02890c000a0804e5f0174f0802a080298702ca9c800808022f7000d1c8034080001308001c11043ad005c0ca484000c0802fe7007b64806008152470010cc806408001b700846c810409dc4c002a,
  0x2e8bc002808005cb0d4c6480807567b400c00812efb00088c800a116b680032080041935835480c004cc7c00400226bc005c061d8c00ac50a9cc003c2fd95400060802a5f009ff0803c08022e10013f8801a08016a90015c4807655a5680120080e8330044e8803c38004000c2082e60900005c802e0804ccd002b20800c0803f79018d9880140defa0000608001f301580c80720801edd004cd0800c0806343001fa880189777b800220356dc00b6189b0800420278bc001c62277c002a08002cf5a6d38807a823b7c0100220df40038080028705e38480b2100017b05412081a0152da00150080043f038200837811d17001ce766c64001cc29334000c080077303b1e480265592e8000607ab04004808002d708005d5005b550052117978002485cd10003c08051a302c1188024049cb0001e1e582c0030,
  0xb969a800a808169990001d880700800139080015103b5c9007e0800c0b70821c800c0bf49c0056c773a80006086f8f500003480783bb054000a7bdea8001e01f6ec00081b8a0400120814603000118800c08000f18052108006073e1400cc023c84001e01fb10000c080e54b006f9880600809f05002288802a080127d00287c801208002dd07b520805a86db84014211cb3802964d0d4c009c080549100033480041a181c001a080040f0070a8815c0808f3f001cf0812c1164b8000a918d8c007a0e2f90005808006a1002a008038032ab000b202f6dc0014afa534004211278000f40419e8005008000530800137245dc9000a082312500045c8026081ef890000c88028081857d00052880ae080008b08001a52ccbd5000838cac4001608000df03279080e608042dd009d0483120810823000140803477d1f8038a08006fd011c1c80200802f7d00170c800c,
  0xbebcac01124b7db8014a04539c01d60804c0f000448800408250f7000090801e0568a400322f2270004607bb34003c0801d21010b84845608001390bc580801827b4300074087ba8b0000388010080030569cca8808c08031ed000fb080180800089080022d0f7001000606fa0c0006080043f2320a8801208006490035ec801008096fd007ee48042080010d0800119063ba1000809be700090080085d002ab0807009453000bc0805e7302ae48805208000df0e64848026080143b001f78801e082c00f000184813c0a548c032a0f6120003817a41000d844c7800048080010f0800139085671000c0800581002ab88046080009d08001e702811d000e4090d0001e3d08140048083d7b700008c805408000892b6714803001a7f400960808957000490804e080d15d0001f4801608012df00be38801a080094d172cfc80d20f47f0001093dbf0005608001cf58a4bc80120800101080044f01846100220800cbb00465c8002,
  0x8002771279b880a8041a88014a16bb54042c080006d08000ad04c52d001808fe10b0000348022080061f01d0e8807801f8780014050bd00018080340f0022a08016321c54000e2db398000c08001a508005150213410046084738f00003c8030080376100363c801e080035b00850880148f783000164c92e4002c092adc0028080094d171da4808c0804043032a1c80581c32cc00c6080a0fd002c88845008011051364e88024080003d03c1e0806208005c9015cc4809c36800c003a146670004819f4a0008008021c102afe080be0801b2f0617ac822466655c0058d71c6c00720802ab90265c880c009f3739000018801e080cc610004a4801415f1fc00180800139080039701082d0018080a7ed0001fc801208002f90623e080343f8f58005c32dc800040080065b696300800e0dda4c0010022fd4006e1d4788002a01b8b4001c0984e4003608071510025b080da,
  0x802c3900080081ec0806443008ea880d69c2c1c007e080044f028c8080320554240076b860b0009c0800b8d001758801ac547ac001e081273f003d18808a08000a3015fd480420802203026b708006080016713a344800a40e1b0000e080da0f003b2c816c080103d0c2cdc81a0615124001e0800d790076a08004090adf7000018803608016f70234b4801e08016ed0076b0818c08007d30067c885e8081fadd00151880080854095000188800a032004002c0805083018ae480300698fc004608001cd330ae0800208005f3002efc8024080263f00cfec8028087c56d0000cc800c8b57a4005038dca4004e7b8fb00066081763b000e9c805a9ece1000460800fd9012ffc80120800bb9004440803c080c325005478800e08007cd32045c804c9efa9c004a08154d3000380812a0800959185b1482c644692000180803d9d0036d080120800d3f82eddc80466e3040000248813400b208855b90000488020,
  0x924640082080045505c148800c080045d06678080c60800bf501818c806c0801079001efc80a411fe84049e193d4802700a7e375000008805408000ad0265f0801c41c508001208108eb000b1c800e083e39f000088800a54af5c00245aa944001e08033b9001b00807e0201b4011408000833be14c803016629c007e0800185059280801803e970002012f43000221cb4ec0006080023b2a15c080362b3aac0072023610002a01bbac0008070204001608000710a06e0805008005a70b3ec080820807fcf000a1480480816b770000e48012081948003e0bd6c400702561ac004e02b95000060804c33001e6c805c08d50ad0000148064080080f00b874801e080164f00a75880b408040210005a080a22ceac4026405ebcc0126080057706ee988032a00dec0048080da05000d0c801e49865800223cd59c00145be46c0036,
  0x8da627000020800608005a71564ac802208008c30271b08014080f2b90055e8804e081540100053c805a08009055094988058080ade7007428805a107394000608169e10014b8801a086a669000104809a080009708001010a5d81004a0802ab9000bec801802c684000644ad70003c0aa88f30000088036bdb93c001608a12210000608038080024b9c08b080a8080020904afe08054d8f20800826c567c00c8374f0c00702d93b40012080136701dfa0809e08006471253a4800c03e81c00840802a1d000574801e1a6df800463810fc003608002230342f080ae0ff89400560b8d7800a006bfb803b60aa3a402bc9797c4002008004ff0173a48052668400005c0803173001208801e0803cf100a81c80a608006412fc4c0806214f3bc007e0d180000940800ed1611ce880085ff4880022080023b008694800623098800142198f000402d1710001a,
  0x2feb8000c9215e0005a0801763147c8c81d43c350c000a0856b0f0000f0803001d91000de0800c9502f094808c0801b3700b2848066026db00034c29b9800260826189000614804c0510b40108b12274011001ef1c004604849800f608e5b0d00003c80121a4dc8001e01eaa4003808292a900019482e8030e140420081a99f0000f4804c08005ab002b5c800e083eb790001a8803a03cf6c00141add040012080e377004fd8800401d8e0002c08039eb003f68802809ac9650000188054086e1530001b08006039cb40006080017f08001f7034a89002608000a708001b701e7c500300800da30387ac8064702c5400a208000e3080011501e841023c0801c33003e98801cd2ccf0005a080067904cdac8042080114509d218801a071d94008a08f150001008331250001b08606080d51f0001a4801e14f98801380a132800202e96480054033af00018,
  0x80071f5db7e0836008037f1003760807808000491ae01080cc067708009a080015103a9d48096ba61f800382d65f801a44800002b6619ec034355cc8001e088d4c005408015c1000f54801e080156b001ae88030bb95a80006520dac000c08033c10778bc805408029ed000b648026080063d073d008066080077900380c805808052c301dacc80060802285000c18801406d390004c3bd1f80006232a94001208010e700c438805a0801e7101335c800e08014b1014978805202735400960b8098000601df4c005a080030501d628804e08023dd00516c803c0817ab9001c74828e08034910428588042385ee400c8a88ad4001808004bd1a2f4c806c0825e73000154808e080da8d00054080440f2c3800660801b310046248318a9daac00b8080078b019c1480244c39a4009e0800f67002528801002fc2800360801a05104f94803e04afc000fa4a71d4010a,
  0x29de400320807fb50067d8802a229184003632a0f801189fa78801dc0800cb50013c0831c08077710006188044117c800088074af0000808906000100800dc9003540801808023ef0019b0813895f220001a0a18b13000014805a08006650059d88034068550003c976f98008c452e40002a088440f000094801e26eff000460800ed1029574818208017b300b4a083520800097c52e0c800e08238c1000260809409e89800c808011e70152d8810008003590a38d88002080026506f7348052080ad810004808078080062b7d0e5080ba128184004208006494b05e8803208008bf0800a39001a0d0078080909b00067480120657a0001028ad000018155370001a02a3d400040800aed00b6648032080694f000f7080940800fbb0047b8800e08002a103b0cc801c080076d020c9480380b73bc004205cd4000040801ad500262880f264c06c009689861801a4,
  0x8cf40004a0801039001dbc802e08001390536d0802c3c62f8001e081acfb00018480100802db5000c84806899aa8c002a08011fb039b4880d0080a5610002b880560856cdd00005c81c608b4c6d000060801402a4a800066ad9bc000aba0af80006638724007a08006830332c8803c02b3a00076081297f000fb480a2080ec6f00057081223ad0e4056a080ce990018b8816c0810fd9000fc0800c0c8a480006027c54000e1799800042080346d011e04806c0808a4f0055ac8004080004908002090c47c5001e1a29e00012418854003c080006704167c803c40635c000e03c1300012080085907bf748024079a3c0196095a57d000018806e082715d00037c806408009714d63ac81da080161b0168c0804a08001010b1cf480060814e430015a0801602ac2400180800b7b00816c800e0800b930042f8807008022bd08a7c882601bc548002408000b3080011506f8c1001010a220002a,
  0x82aae5000118806420fb20007208003fd02202c8050053f3c0072043ca800340802831015450804808062dd001f80808425aa78021c08014b109354080440ccea8005a1033840010151c5c00500804fff000434800c3b160400b409ad54b000014822e080128f01fcb882f80800223525df881b203935c000c047bcc0012072cc8000c0800241135a40801e08019151d5ae4805e0819b67000fd8802a08004434a9f348002080006b04ad70802e0816f1b000114800c52e054000808209a50014d480160804d6b014640805008016551679208034080c8e3001a888012080009d080025904af4d0018081599700015c80e60806c3100681880a608000c10e69c480187d981400803b67ec00104574c4009697b1b000422405c40032080485b000b98800a080247900321c800e08502800160800c7771109c816a717718003a080227f015cfc8270080152b01bfcc80ba081842700177083d8,
  0x20ee0000a27d9ea400560801f4b001e10813801df60001e08013c300baa4803a0800065080048b02b651009801d9c0000c8c3e18002ec342e4002020d334003408011a5252fe4801e0806b75000a3880b0bc157800d8080042d00657880c41fca70006c080145901b6a8805403fe1002e40808483000e988016080214904b0548014080359b002f14815437340400c85196740096080039784bd1080a8080150b190180803a080094d5efe8480aa080510d00089881a2080015108001750127750050080045508005e7009f1d002859e10400140803bad004e048016080115f0791d0802a06ecf400140a1a44004808032d102773c8076080020b0fda288014080bb690010f0815029abf000820801ba714fa9c803c0800a3103101480ce08072d900102880ba080448f02362c80160817eff000d0880bc10001a3024f4080b80800a67bd4530831208043c700290481d001dd8c007804b3f4003a0800049036e288080,
  0x88d50b0000b48012076128000c0b4f0000360802d4303bae4801808c804700002480149bb9940010042b34001a08003d701e2f8801808026dd053fc880040800ffd0709b0802c507f380016080653f00231c80120800ef900a3c8802408a540005a0804b25005de4814c0800bcf02489c81620801ad711db3080c608028c101bdac812c12c96403a20804423000568800a12e78400120812cf10000f080e008097d900c070805e5160fc00ba1253a0004402f9c8000a0800827001dac801e080063d09f43880305e7928005008003cb0a03e8804608006410345e48036080079f009c30806e03fb6c0046088459f00013881e003d7280074081f2ef000280803408030710006d8802608015490046dc801c46ec0c014608030ef005a988054bbcd20000a0f5a84000ed0a59000062d845c006408092750007d48038080402b00824c804e06d4b0004608008a50d895482e2,
  0x144fb00258080214f042f4084ba080351d0005dc80020801d3f041978802ea8bbd4001e08000b504e4b0800607cf2c002c080061726b5d48016024ea00062077d040072190408000c08128d70023e08012070d9c0030100001791e1648082add1080012080337300f7d480b61fcd180016135a2c0048080184d002afc8102becbd8016a4b2be4001e089728003c08000ef080033506b5010064081f29500010880920314d4000c080c6dd0004dc8066207ad0006a08007131583948620091847d00001c80040eca2400080801aab04586c8048090ee9500001c80064b9608000408006a14126e08014088d5c900006880120800f5b57efa480460801f4900d2788050028348000408113570001208054080010f02c838802421d530009cc6cbb800200804e4f0023088088050cb802c608000ad037b1c806a0805d170035b881b26db8cc002a049cf0000a,
  0x213d4000b4064418017808000df1f0188818c01a6d00086134d14001008003f1b1f8dc80080800f59031b4c80040801ad700348c8024080429100540c800608001c135a9788014978e30002e080035f0366b480de092c880044043c10007c08004090194e8801211af9c001e6602e80012080018d00945c804a0800cb9005f60806c080078b1403d883b40576200186089864037c080028d0e6e5c80065be6f000ae3aa81400022e607000541211080036715f1c004c080560f032fc4801a0800853144bb08060080a65d006b30802808000350ba54080442144d80006085aad9000034800a34d2680030090e0ef000018801e081d1c100026480920841207000068802e5d5b8c00900809a0f00762c800e0802e3900aac0801c08009591d75b8804a080546b01ef2c801008009890099fc80a808051a1005b7480060803469000be88054080a14100039080cc08174890008588224,
  0x5766000540800a6717bdb8800c08011a514bfe080c8080911300041081920ecac4018608007270079a080c00987e0002e06e3ac00d4082197d00010c84800802f750004f48054080d04f000434802e08002b34ec018809c08d3600002080038b0a052c801201a7e8002208005d108b8cc804e08075d10004f88078286f38002408004a90133e08060080409103966080300800bcb0af9808012080012501b2c4803008248f500114c805a04eb28001401f6a000520801223015324800c23d0cc007a01c4b0001c080075761bd3880060812f79000b1c8056081d0ff000080801808005fb002d10801008010e7001290801e0800b8906b3ac81da08001d3080022d03e4c100729bbf5c0002702ae8007e0803b5f05977c800a02c8f8000c02f550002a916e0c01b808005950b546c843608006fd013e0080060ed09c001e080da59001308800c0800013080001f0c53a1000266ee840042080ba8012c,
  0x20b3ec001a0264e80042081ec55000134806c1836f4000a0820bab0006a88188263558001810bc58001008006c5005bc88032087b31700004c801e062498005a056a5c001808007eb01a26c80900801f01076f54802e08fe677000018802a080233301253480ea0800089080010f032a910018a5c5a000b430dcc801b0bd238805b40800083056f90803c0806467010dd8800a0e838c000e9e2b88008a51410c001e410db800a6080082700aee480200802b3d0150a48030080217300487c806404c7f40024caf074000e080a2bb0003a080427e194c0046092370003201f85c008855b8c400320cd25800640818a5d000c30807208009eb0207548026303dc0003c087dab300008880dc08003b9003db080062ac414003808775d9000034806a1539c00012437a3c001806756c00060805c0b014160803608018df09a35c802a,
  0x8006fb1ebdac80060806fcd001160808e428a9c001408002dd080035900f7e5001805a40c00e29819a8005c080010d08e930812a1a1774024c08014a100f114801e080768500ed188230080036d045db882040805cf900c0e0802e01a16c00b408027770008ac801808013811e5e448072080614b024678800c0e05b0000c080084183014880f20800dbd086e94807802e97c00061065080066080fc010025b480060801cb501c0608004080032b282fd8800c0802c870c0480803808005ab1955f0802a0666c4002e9b6460005c408b98005208018ad0f21b4805a0a2b1000120300fc005c080120d0464b482bc7e25bc006608371f300009080ea042ffc02221f930804ec08000d302ba40801a0432c40022b12a480006082966f0000b48008027794001e0800dab27ebf0800c08b9fb10000288016080002b06489c8002ad78a8003608008210b02048022823ba8001e,
  0x800d8d0249c08024080013d080020b0578b9004e08061cd0002f4810e0800065368040806008000971020008002080202900116c803401c284002a0acec0006e0ace8c0012080c5410002c0810c089b1ad000078800cdd38500098080052f2beca08436080049d3a998c838a080eea30029a0800e080b8f700014c806408009c76e23ec8002084be1100018880180819579000838802408002a5167200803a359c04004e180000708000ef202fb1401e09c39c000e08094970007e8809c08070c70033e080f0080023b065680807808175270002308012085b049000044800a08002cf056fe8800c02a6c0003c08002d76fb9b8802a2b80b4002a080083f00ada08036080015b08001a5077215014c0cc2cc06cc0800869018074807601c6f8001a08006bb03d38480d0515604004e08118a900052880300805e1300604880ea08001191d5ddc800c25d5d400087292ec001e080eaf5000170801689c1e4001a082e7350007d080580800503015d80804a,
  0x7a3424000c0804d410084b4800c2fa474003297e658003a083bd89000114806009df23700000c80660801c8d1d28d880023a881404240817d2b000abc81ec820b3c028a117b20009002c080002a48efcc001c0800377007f5c800212a93000480807e01001b20803a1111ec0018080029500759c804e080022d011fa0808a08a348300003c800cca5a74000c496a0400441a7e0c00102c84c4000e08000670f6848800c087700005a080602f001fdc814416ee54001646543803e008000b51b20f8803c080092b85456080341b3e58000e080521f000fc48052130c68003c080011b149c40c04803c390006c072b2800722a791400360306a8001ecb315400140346b400160804e8b003e58802a0857059000054800c05a93c0090080152921d95c80200305fc003c080e447000104800a0803bd70010e08030,
  0x801271007ab8801a0374b40004083d57f00015c802447f19c00249e81ac001e1916a0000e415abc007001e474005a150f90001e9bee0c00020801d75000b5080c4bb1fb80050222878017808060df00067881ca02da540102080009d08000e344de010012100003d46879480160801ad5000e10806c080114700457880ae08150a30026c4812c08026ad00066c807a08347000d20803e3305d6648064080013d08001b70251c5015e0f3968002e0803457062afc80084eefcc00100d7e8c004e0800fa11d8920806c08040f900340880c20845a0f00010c805e080006108000971696390020090107d00002880a80b7754b000008801e0803b890079fc8016c25650003608142a90001d480300802d9d019ca480a8061404038c033a34020a0801fe1010ce8803c9b20d0001e0800e35045d9482920b6c700014080020900a568801e08001c1096ae4803c08bc71700005c802208300770000908012,
  0x8d66c0036212ad8002c080009508000c702989100ea07963c002408003350237f4802402beec005a0800595021e688018024ae80004080555b02b56080260808fb700a03c80180801a35015b3c803a0804f750196b08008080164f019820803008001370e75c0811aa35e44005808008f50021b481f4080036d1623ec81600800c7300648c803c08000bf3dd22c823a0805c8901afb8800e080033d0162bc802808002dd08003290145d5001208007270afba880bc023b40006c08010250034d880360801279001754808eab46200024c15318006808122ab000fe8804e5aacfc000c0800f31005d4480240800209214c9c803c0e531c009a152d6000120801b9d0008dc825a080021d05d1e88168080e287000f688006285f8c000a08005110b83f881020803d1f020154800e08052430003288300080007f09224880943d92900002080a82b005b0480120802513007ef880ea0c8ce6900000480d00800a3904fefc8054ca8cb40012,
  0x8006790fd5c080f004542000020b869c00b408024c50014fc800c085e0670000948018080015d068fbc80060800337022ea080ba43ffe40058080009d08160c807a020198000c08001e75bb91080280800071080008b0a8121012e0731d4006c0803e41064574801003dc7400b0081c43900091c800408002b31096bc801a0800025323b70813603c534011c186de4013c08002650c0c0c801e08003fb0168188038054bc800cc051cb001480282c00080080107302c740807c080114500289881da08009fd02096480420282900014080059900d4788040080015d12055880ba615cb4004a0a10200016080013903a85480622e4e70004608033a1006294801e06e4a8002c08077ad0006b080be08004bd0b8134818c4f28040114080183b0321fc800837af24001e0c79b800120801b2300f794803c05e934001e08022910230f080584f5b4001bc02b0f8008a,
  0x8008db60d1d080860800a6f005d2c800a3dc65000380800c070867a080288553f0005c04c1f8002a025ff4004e080020902b8b880180801327002578801e01b86c001c0813b950000e480021586c0004c15dd58008656788400d003699c004802f994005086bb3401540800859ad13b48152080006d0f1d80800a0a7e2d900000c803c152724001a080ae710040c080b8c13350007404ded800ea02a82c02820562900168080016702734080100802e3f002ee08048300b70001a1fb3ec002a2d3818001c08004550b415080540205680024080b4f70013e0800c08000492a99788050081654700129880480ce25800c0080023305a4b8815408087470064b082160802f7500252c80547fa934005a0c3b58000808000bf86ed6880220206dc002c66aa240022082b29d0000d88156a1d51c0162080c8db0020288264,
  0x8014750253c8803208009d9002ef481da0807027011860829e021ccc00240801aad0116ac808c05dc8c002a12245001000801ca30fdb90827808007092e52c0806c082a9350000b8804c627b100050155c5000460aa07c00180801bef00192c803c1b1c2c000c0803f590215ac800e08002e3da0f3880a0ac9698001e0818df100051c806238229800307afb4800b80808785003bb880a80c9eb8001408001d3078c40808825c2f0001a080469d00c374809608001c100809082b8800020012011162000040810b95002988806c080375d001a4080120834e1f0002048092084630f000418803c080002908002ab3c9b81004c2745480084080bfa10004e0802a3611c404200800fef001644808418b8ec0012b09fa0002a08008dd012e3480d40805aa3007a5480180809c7f0003a48024080856f01254480060801f0101e32080160801a7d0095ac800608000650d60c8803e090ea3900001483be,
  0x80021d006ee88002070724003a08002770586808060080201d0057c080080800f0700cdd0803c080016f06575880b203f87c00267360280082099bc8b000024804a8e0e500046024f9c006008002d7007b3c8056294418002208bb9eb000024825a1fe5000552ab8ecc0076080005908000d32348d100de27885c00f20808eaf000b30806c703058003a08007c90174e48090026574004a177c10000a0a3374002a08001a3011b98800e0d857400040d341c000608233800560801367017cb4802853b3bc000c080074b8bc07480060800e2f07b978801a421dec00061edb38003408001df26fdf08030080dc0d003cf0800808008f501600081425c7eac009603327000480800d871221c080300800df300ea60805403d4e8000808001fd01a1c8806a153da4001a66e660000404a478001808038c902fda880f845ee5800a0,
  0x497bc01e6080417b02846080840801093004c8880a008196b70000d8808c03cbc000ee0800329009e34802696107800340800c5b224430810e080042d00d23c80365b48c8000e0810b2f0033dc800a,
]

theorem S0 : RSFrame.seg 52999674000000 52999674996410 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114410010104514014514114514004510510514510504514104504104504100410514500515555104110555404454110550504505155554555450514414514510554514540514514411514514114515554405415555544544515454515555555555515455555505555554554555545555555555555510515554514554515555514555555515515555555455555555550555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999673991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52999674000000 52999675000000 52999674996410 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114410010104514014514114514004510510514510504514104504104504100410514500515555104110555404454110550504505155554555450514414514510554514540514514411514514114515554405415555544544515454515555555555515455555505555554554555545555555555555510515554514554515555514555555515515555555455555555550555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999674 * 1000000 ≤ n → n < 52999675 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999674000000 52999673991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999674 <= b) (hhi : b < 52999675) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999674 52999675 RSData.cov b hb hlo hhi
