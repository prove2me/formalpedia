-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999638
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:31.245186+00:00
-- url     : https://prove2.me/submissions/df1f40d2-51e4-4813-b1e1-ffd2b8120843

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999638. Every even n in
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
  0x801951000b58801a0ed52c024a08019db0167108138836b8000240807eeb00acc8803e080116f001d2480824f5498008a7f1acc001e08023c5003ee88018067698006e08003ad019d8c801c080026511cf4c80120800119081c00803e71bc7c00580300cc007402886401020491180138d675a8000a045a14000808006d956876c801e1b3218004c12f780015e06770c0016088530d00007880141a7890010e08069bb009d1c83ca08005e7123540806e08013930037dc80fa080005308000610b847100480800fb5087660804801cd70001208000ad08006830176950008080091d00268480460800277078c30800802b300001e0837387000134801808049df0094c480341b97a400422380980020116008000a08033ad001efc80b01cd8fc006601bd2800040800e350127e08032080078b0b060c8004080146f000b1c8032666b900040458010156c,
  0x95b25000ba085a540082080597500649881dc08168d9000100821008bc60008a080872f00026c8028101634005c0800cbb0049b480640800c5b2363f4801208058df000d98800c0800089027b4080200800b8d00d780804c0c4248004e02c244001e03549000380811b63000c2080ae0b6b9402a49a68540032031c48005808016b5019cc8800c08250eb0001b0809e56fb9c0048025574016e080018d016af880540801237001780827c0d22a80016102bac00440805453012fd480221ad0300030119610000c17b6f8002c084e8dd0002c080289f7bf00050038d70005e09c834005a08002ef0f40208006081533b001f5c801408036e3006f8c805401f90c000a080124100315080a2080230b03a38c80720800dd304c90881460801fff00073c80fa08001e70800329016c0900180801763002178800c162d80002005c14000280815b69000150809c,
  0x801223044a488062128a74003c0f3574007208020c300cd8881c2082a33b00007c83c04f34ec00065b769800420800641006ba480be08026cb00c768802673b6a4002e024c30004208022390022148024032f6400120805213000ba0805c703ca8002808c4d8001e08000613e2fec802a446e68004e0809025001a04800c1258d4000808009c700655480700800bc376c3a480b4080274d00093c8026080321500ce90824608002c5012f148042080020b00ff2080700801df9022b008072082598d00006c81580822bef000b3c817804f37400ae946fe00084092dd800fc08019c7036c60801a047164001eadec30000c080629f0021e88052633d5c00560808a6d0038a8800a0d62b4002c481c9c003c080020901bcac80a60801159004638802c03a0400060080152b0c550080ca08013df0052bc812c0804787001914801404d77400ae027d900030,
  0x8009050018f08026080078b58839482aa051e700036023c64003682eac800440801d710066d080a808001cda12f40800c032348001e080015d080025f01b1ad004608014cb000d208014080038f22d1e88070033588001a1226b4002a08020fb0516d0801802e8a0009c021d1800040802b33007aa080080800779002290801c0801bd7181c08803e080094300e4dc80120800853003d18800a01e03c0014042fa400940ce55c002047dc0402ec02756401c808001e7045684813a0a6e8800d60805bb1001cec810a626d38002408325ab00077080760801ae30327fc8032080150506422080d008000fb025f80800801d4d00034080007f080032b0997c900b608ca703000034806408004cf00749480140987f4002a0808ecf007b588010080373f0064c8800209ce440030d0672c00d6022818002402166000c021072000c802ac70008808011832cc4c0800c,
  0x4e964002805b08c00060801b550014d08042080487901737c801804e8c4003657c1b000380801525002a20801808000e9850ab0800a08052430025d480360800f2907d430806e08001df01383480a208009710cd7f0804c080204d02de88806e080050328e0ec819008005cb003534803e080187701048080ba2d013c05525587280054080059f00644080461f9dc4003609b921500001880961e3eac000e080017f03d580805a0718340046080959f0017408030080184900186080120805e9f01ce5480180221f4003e087e96d0000d080a80800df3005bc080b4042218004c0375c00032106d240042080063d0023f8803042b9a8003407ce30002402f9b800840801d6910f440802a0800e751baeb4803c023afc004e0800aab0028388012080a85f0053ac80182e367400140824c3d0006dc80280b246400a8a0301400de081a25100018081d60a0b5c0262,
  0x193410000650e91400060802fdd034998804e05ca3c00060805a1701413080788405a000360807f4b00042c80bc08005db00c1ac8090080380b00214c805408028d502e27c808402e1440004080485b001884804208007eb070da0803c08000fb024888803c083e0a70000f0803c271de8003c08000431b2c4081c40829e210008a881ecbd55a0018008003e5189fe0804c080cdf70002288026260644000a0803121001fc88006095223100000c800e08001b108002e7015bc100246fbcc80010080036d0927a880720801aad0c08c4803608486850001c8801e08006490080f4845e28c850000408013d90040c880180802273054cd8802c080003b08003351b200100840263c8007c5ee600000e1d4c7400100d20840032434320000a080571301344c803c1b7a04005a080d631000ba0800c08003d70601f88030024ee8012c08008f500f45080327bb74c01bc15837400fa080a075002880801a,
  0x8023bf039ec480c60bbf08001e2d873c000808a37400060869eb7000100801214f7dc002a08028c10009e8806403b340008c258868000608477e9000064819808039010008ec829a0800805666f8882bc080006b04494080440587a800520800fad01113c804208011d7499530803e02d2fc0010a3868400560747c800540803ee10009e0801e0800f6720cee480163f44b8001e05984400125545c8003608000c501542c8026283ca000587095f000f6080044f02241c80a408001af08002a501432d002a090a5510000288012514ea40010080c2b300543c80120800107b8ad00803cd3ddd8005c0800bb7033df0818c08018b3002468801c080016f246780801810000c1cdca70807408315250000f880ae080285d0033dc8660070edc001e0289900078080064d3fbc20801008000c7018600801e36fa7400440297a40070960c6c001e02ac600048,
  0x376a8015c023e60003a080036d069fcc82663b9fe000244ab7180034080033780f250806c0800d2b5e81688020a7c308001608001150ea7748050080005908001330a3e4d00be0800065034c50807ed1b6440018080c18d001fd480260804b5900048880400800c5f3b52a880300800b2d005688814c2ac760024c30605800960b8096500000481140c48d400f003290c000a080015b2ce6808014080089f00231880100586080024080224b1113908032080468d021bec81a406703400660825c13000088803a093a95300003c802a6a27b0005a08001fd00f9cc8006080003d2532908048513ba0002a03dbb4000618210000680800a6f0023b08070080e189002cd0833c080014b13516880fc08435c7000060802c0803419002a38803401e9600050080008b829d80818438e87800ba0803c43000b94805002f9d4007c08037a3006e948056080f13d000440801027ff6000de,
  0x826f4b0000908302c1eafc03b8022e540104ce73bc001005643c001e2f005800260800a1f076e14800402d57c00b603a2580012657ac4001e135f68003c0440e0001c024f1800140800047d67e0080be07146c0066080417b00b328805a7cc49400260799780040080074f002868805a0802c69000aa480aa081bc77000290805e080076181c06c804808030df03d98c8032080268105e880819e080050923d2cc834208008591c334083840363b8003c0583c0002a0801d7b01ac84805203fdf8005002d058000a080027700611480307006d400125981d000060800dfd00282c80240d7c1c00120808dcb00e688801806b628004203234c0002b28fe000183278b0009a02c904003cdc65fc002a080bb0000c147888005602defc008e8acc3000de08008e907ab44815e,
  0x8872230001348036a28cf00094081ab9f0008e88050080015b02bfe8812613ed0c00cc063dc40004080069d00ae3c8030080028708002a100a08d001408080c900067c809a0800b151efba080b408037010015488008081e9d700030880240801867012820800621cb6c004e01d828001c08000350800293125e810066c41844009615c6a80030080026536814880e608001af00fc9480be1e14a002e208016eb260a6c833e0800cf7014060803408000490344b8803e636674004e8600600018081450300089080060800059070a44802808000bf64e45c80260498c8001e080091d9c1bdc8054080f87700092c80302ba674001808086c5000214801230a97000a63f29f4002a08100b50000f0804a029f9c01000800043049b24801e0807895003fc080360200c4001208006a1006510801a60d7bc000408003052874fc80320345b0001e08f02c001e080052f00f5388028080653f005b98803c,
  0xa30260000c10c2d8001e08000c512cedc82221699c8002a9295440060092766700002480242548a400060802417000960802608047170007ac802492e87c00540800e9b27823c804608006f72f49d880480805777003f4880b4080111516eae0800e080003508000532ac225001c0800c5f015ec480740804be30065b48042081d1fb0000e082345292680178c2ac7800900800c25001c0880680800c7700201880e808066d101aa78806e08adac00be91f530008608003b3149fe4805e080028308002d702095900320f4ab4001c01cdf4002a8b1928005a40e51c000c0801e070010bc805008030fd00899c80ba080006702b8b881861af324010e0805f47002d5080180807ea700020080300d5860004c08007c34b1cf8807e0800ce30e880c806c08072fd003dd480780808d01000594813e3c7f08003008016d3000be88074ae92800082c15b7c00261a81b00070080027700a350822a,
  0x8000c10b2fc0806662a7cc000608de7bd0000688004817b600008434630000c08043e10003f880c40802fdb000f9080069bd45c003208042890187c0805a342ab400a6080007f03bc4080cc03979800c80800d85231d1881d2080202702691c806e08001a3019618808a3640c401cc40209c001e514470000232017c009008005db0382c480467e6180000607e8c4001e08006414c25e8802c0800335023fe0808a1dbb4c004c85cf7400c007083c0002064130004603c3540056080c8ef00078881aa0803059000f448148080094309636c808c0976dc01b023c474003a080867d00bcb880061287e40042080410b00136880240c12f0002619f2340192bd1fa00186080a3af00841c801808003710867bc80d0081d18b0005348002080002b1b7780804c080204700c7388044097460000a08008ef01f3bc800208f94c90000288034,
  0x8001d3067854804acbe370001e08188270013048018141d0c0070080023b06d68c80481921a4001e083191f0005888038080a829001d4881120800c0700db6c80120800241582b408318091c9e70000308056043d74002456272c01bc080b915000944801090cfb4004404b9d4000a37b138000c10e510003c08005d1009258804a4a498c001801a33c00700d06140060092308500003c80200805fbd008a74801e0802ea30aa19880be0826d67000b34807e2196000038080f83500067081720ea06c0056080003b0a5a0080820bc0ac004808000f102994c803ebc54b0001808000a30997408142080061f0491c4807a03587800100255480126080062b01161c8020080011901fa0c81120874fff00019881500836b830001c880a408063770005908034295158000897faf8005e2c37e401f20801565203c5882c0082e62d000098804c080011b0140a08050,
  0x80c181003c688334bf9a6000240811ce90002e8803010d4a800a20800f7f48ec94809e0b9b78000a023a5400500803e330024748016080d96d0060a88024037410005008015370522b0801e08009f503d8c48004082249b000aec809609534000740800d8d00273880ae0beb34024c0800959013f848016032778005ab4ec1c0086823918002805b548002c08013df02491080fa08002831e61d4807a08127250002d8820408040210073a08048021010000a080179505ca9c80480848c0700006c80120d1c28002408003550072c0800208d46400f0a15c340012128f3800480800b3f134908804e080033d084fac8022080062f006e5880420800371b9affc800e0ac1f800dc0c1cb000485b2ae000060317f400860801997000d5880d62335a4008608003b308003f50087b10208080602301110080663ebcec01340800c9d00381480640801087001efc8030,
  0x519ab000ae08001d308003f501518d000c080df01001e548072080f8a1001f08800c082842f0001e080120801337034d7c800c3c623400a8080124100870c8002080087100faf080a219e4e4001c0807a7d0004ec805a080016f00fd208162a82e5c01820802033005d98803ac55554001408d5d4000c08010210aae9c80660800883796d08802e08004d506cef4805008007cd08e70c811e0865a19000060821208026350860a4804e037ea00060082ba0006a080dfb500168c80240802b33005ba4800c08000e3080016f0204b5003e083acc9000430806008000291b2a10802808006fd356e208008020270003cafad680022080157d00134481520309d0005e080004308000710e58b5002c07c47400520f43f80036080011506f1ec80620803c170019d8800c288290013e0803cdd00101c808a02b66000960205e40046080473500b4788002081da2300077c801c080017b8dd5248044092c05b00001c80dc09a3da700000c8032,
  0x8016090074d0805027373000e40937c71000038811a085dbe100007c8010080022d5079cc8078081abcf00021c804a08059210021108040080249b005c70803c080049d00d6988050b48de80016080050b02e20c804808082c70001bc80740805e070010e48216084a023000088820a01b01401bc08443210001248016080357b00c030802008040250047308016080265900ea0c8072116820000603faec00241467fc003c08006a30ec52c8032a723d0022e49a09c005e08000530316f880600861b6d0000d880480800a97002b98804ec9d50c00060800b3f00b6a080121f724400020803d79003e98800a08002b30422dc801a085468500037080f00819ab70002308028056400002a10c92c006008004e1493dac803c0812f4900063c813a7800002728618c05a05c95c014a1652180102080179b10d8e48016039c18005ab725d400d808037c9000e04805a24777000723ee254007e,
  0x8013df01d9288012da2c8c000c080051100942c803605dae0001e2cb50c000e1241180034c3f8a000449664d8003a0800a8b0030fc81f20800eb7047e8080600a47c0009c0800cb300a39880080800e2f027a288006080224f0007348024080023300f9ec8022080c51b0003608012080235100084c840405152c003cd672ac016c0800e4b074dcc808608009ef001a0880280802c350130f88060080038b4703e880320871a3d00007480280807c070043d4804ac23f00002a080076d03613c801208011c30047988006094abc00e213e9a8018e02f7a4002e20ff400006080012504293c801221c3f0000e0802861002ca4801601b0d80054080041b00d1a080141ba948005a10a9ec00420802e2d01d8c0846608003350813e480480807f6d00222c827e08001af09350880460800943001f2c803e1fc120004c0ce7d800240800067047280801a08004a908005d5004895005e,
  0x1cb480054198f60001a08011c5216b84804e04bc100030080143b11e1308004abc3a8010e234bac00f60801517005fa085be080044303b40c805a23a2d000aed9de14003608002cf00d0088002082559d000104803c097c0c003c4fea840004080863900063c80924710080034080089f0048608062080d21f000154800488e624004a08006d300a04080540800f290070d880160800151035694803208010a303d228801e080280701d944802869d524001e0800a219ae540802c3f9038000a28c374002c2aafc4001299efa8005a4cb4cc0082080b61b00276080b6dd44540084034a5c011e05c2b000020809d55000e54802a1ae918009a0815f2900039c800208619ff0000a081200b3ea000660816f69000dac8066080346900267880a20800bfb06d8ec82700800bf503cfc480789deb1400100815aa500192c8008089b1ad0000bc817e,
  0x80468b00402c803208012cd0454d08012cda80c003c080016f01c4e480b2020af0000e0423d4002a02f14000fa5f68a40042080009d080011501abf9008c0421d0048629ab140016080001d0800025da1d090018b297b8006c082b97f000630806c0804fa900f34880200839a4b00008880063438040010082fa410006e480180802a7305100c803802457401e4c87dd400b003841c0006080030503f598807205938c00467ea278003c0800fe9023e5080900800043080015104f7d100420800f4305de348042039828006c0800071050bb08002080015b00bd74809408015bb000e6480660801633065ce88008279c5802aa16c0ec00c811e14400e408001bb014254812c0805777001d8c8060138e3c02200800c83400ee4805084f0040004028be4000c08002f5006b4c8026080033703ae688070080037304bdc8801808075b9011268803c0802acd00213080200545b00004,
  0x80d7fb000168801e08a36af00003c80368b6200004e53808c00f2024f8000880802c69010b30804a199a14008a0a5608007630b22c03b40804969001a9480201c172c00360a0ebcd0000088036082e30300028480520804283031f38801eb8e5ac0014085d5ff0000648018c92cbc002408001eb1e44fc8070048234004202b5780054587b50003203a5bc007e08001390227b0805e288a8c00140801c450767548046214b00007a0404b4001e08ec300004020c280032192bbc001e08010910010d88006083fd390000ec8042da1f880054082a7b7000350814408005bf00c928816c08124690009908168345b4001022cda440140082153f00044c806c0800ffd000e54801e080087100ee78803c09dff00034080564b00a1b8803c029310003cc28878003e2d8014001208006550032c880121b749c0040,
  0x80060d0147d8804e08040db0007ec806e6dba300042ba3784002a08004c7009da880121a7d34014a08069430034c0808808001fd0081308074088cd710000288072080170900113c806a0298b0003208013f3200bac80185cce3c0010814c8c002a02d2b8004e0809ebd001b6c80a87269e4000c050fdc0068080112d4722ec81840800059d05bdc83ae140c100024277428000e08007b503dc9c80960810aa50021408036084679500019c801010dd24000e0801f9101c9d88060080082700e43881188d5ad80032080bc6f002d7480120808a5f0009208042089e08700007c803611eb7000d8b41f000064b78898005a08003a1006b64805c08074ab00044c805814564400420800a81003498806ed003dc0072080024119e908802208391b70000e481320802033036810802c0800b937bcf0880480843d6300008880540961a0031c08047870418f8802c080050904c5d08034,
  0x83173500005880060800b29008b34802e1694100078082d2890001808006080631700201c80482e45bc001e094a58300001880780800287080040900ab49000c0800061080031305fca100aa23cd4c00100813c5d001e3c8066080038b07c9e0801a080008908000b3144675001e02069000d8081092b0014c0803c10199800460613740026152710001c2e64b804a602899c0316080023b02ea40802a0800f95301aac80020805cc300fc9880041a0820000208b3e4001e08000a326a3e0801c0800773b78ad880ec080247d000bf0806408012b5001ae8808c0803c4f02cc308028080da050006608032dbe6e4003c080614b00df4c8030080892d00041c8010dc139400142eaeac002208ab6af0000488048080016f0aa7d8802c0f475000900803dcf000e90803c65d3c801000e5e780042050fc4005408000e9034074821606c6c00408080ebfd002f708072781a4c003e08115070003708004,
  0x804159001588806a09c0cc003e058e28002e0250740014084d7b30002a480720911600030085a383000140801606ffe400140804e2b001994804c0806ff701efe4802c3cd9f4002e100009d2386e0816860c030009002e650018808016750011208022080013708007f700c265013a0800a7b52020880120801b91002ef4803c08003d70fd28c811208b70ad00001881d001b298004c08003d1014a9081521c7efc001008000d3080010701fe0d000c08002cf04815c802c588b3c00e408024f510d24c8006080138b000c8880400800061af594880260d046c00180800f6b009a94806a08110410001688120080353303f1f88194d5a010002e2351c40024080058f07f6ec800647bf80000808adf0002a099cdc005a081b49d0000c880126c1e64000402a14400d80800199041f0480566e8220001c0813d470001388134159dc0050812e8b0000e44219c001e,
  0x10e6c0001408013c304f6d880a0469de800180800dbd00f0d8800608006a100441c808c08000a308e9fc800a290af000b008000e54138908082266ed401a4080619d00b2d48360080193324bf3480c608b42801020800c8901ae1480080792dc00360804e5f00a04880e408009f701e37080ee08001eb056cf480d409eb32f000014801c0802a830007d48050bf81cc002407c19c00180944fc0004183dbc00320832e7500007080a6081b34300015c80b6080050309044880ac16ed2000a20801f75002b74800e080166d01498080480801c7308273080c69b66a400220800e1d009d2080a80c7dd0006c08024a1009a6881be080028702c2e4822c0d6e0c0158020a5c0060080033b9eb5748048080015b01e5e480420814f4d0009a08036081170500045480761966f8004801ba9800de6450fc016e08001af008ca0800c8f7768004808231710009a8803808026690f9e988018,
  0x8001df013b4880900734b8000c08189b30000f0800c080047f012e28802086f3d80088080024b04cf68802c08e930005408009eb63b518870202a08c001e09db4f5000008801c08021f10b8dd0800e080085f001c24804e080137b01913880300802e93008ea8803ac0d1ac00420800b9b1b4e6080748f1b78001e0801d23001144804008004cf006954808a08fae5f00001880a81be6580014080062f10955080162bd8a400025d31c000b80800841014df0803c130ff8000c0809b2f0074408030080143b000de08042080061f00327c80380800b6f0064648180080094f0f6a6480e4050b8406820802eb10077a0805c08000e30670e8808208005770049d4800e08002e70e241880225b26fc000c0808c5d0003fc80180211440038080024b10e76c800408309790001d4803808b8e3b0000648028069384000e2a3878004e12dd54001c7be5440026080f4210003088078218cc8004c,
  0x893c7d0000a88038080016101a04880b20804b0d00a74c824008077ef0001ec843a4a1be00096080006715ef3c800c1db2ac002e080004f037740802a0803cdf01f46480121b1f08000e0808c0b00058480f60a06c000600800f070034008012080165500112c800c03448c006408006550a36d4802601b650002a080961f003b0c806a1b3ac800cc93beb00038080022d008980c0160800071625fa480205190c4007608007c301dd488078080082701297881fe0808477009f0c82e2080016f00aa288044080033d0198b08066082b021000c9480480802581006434800a76f380001208054190238d480441e96ec002a1b8c8000726e6774003c984b3c00060800b0309ddc8814a0804aed01264c819c45ce1c00480801147002ba4801a6348b8003602ec24001208000c504967880880800f9500379880480806b110006188014061a30002a0804e19005c8c808e1632c0003c,
  0x800761003ccc8006080010103d3e08056185bb40084746dd4003008670400e4be03c400d85562dc00040a3c6b700000c803e4ea6100070c4d8500038080157d000e808034082cccb000078800e069c4c0004080008b08000ad022c5d0018080ca9f0004d4800c07eb4c00d23ab91800801ed5880058099b88004a08711350001c480d8707f2402fa043060025890cdf0003408b169700001880140cbf60000a248004001e081231f0014d0806c71449800b6ba8fe400120804ce7017738800a4c4f1c0002125510002217e8cc00540821a63000114801208006851fe0008018027930005408e1d870000188018080052f0049c880b4028c5000980809d9f00e860802e432894000817563c007e0810c3d004c78800a0800df300f1148036080916700046880a208004a300e2a4800c086aae300008480b0080060700da74800a,
  0x327cc003e080249b05a28080d208215400a0081355300288c80082cb81c002a0dc348000c08005bf080060d002d2100484c75d000d008048ef00033080080802fdb01e0a085d4082bb6b0006d880920802c87076204800a0afe000050080077309716080240800167049e28804c01ab80003e0809b1700563c801208013ff000fa0800c0800f4d010d18801c08aed0001e16c7f4000830af640018dccb74005804fac400f208023030140808010978660000c0800611029928806c564d50000209aa2400284bd584004416ce6400060b81a80046aed89c000e08015bb0040a08036080024108002bd0095a50034118074003208020ab00e5a8808a037634002a0801d21033340803008007f70419e0806608215f500016c808a08823d3000100802e0663fc03380833aff00040c801c100008bb72dfc806808036230014548022080146b3a05d8803208467401cc,
  0x2a816802bc080df87002fd0800205c8fc004c0801a870057b4800e0800b8903e7f8800a08003471b2bec802608099310059d881126b2e9c01401ddcdc0274cd4f640062080010d0195c8805e31797c001e15cc90000e059f6c0040080356f001e0c8008cc9b24001e08000fb231a18805e9747cc00120802a250006a880742139800022081f2cb000dec807802cfac006e09758fb00001081504402700112261c0c001a3e81a80018b50d08001209d665300001480585257bc0020563dbc000a1e32a000260802f090117f4801602b548004408008151c65a0800a7593b4001e3733b0005a0804f2d020fc48180080087101bb04820078983c00be08009ef0bdd20802608008a54a21ec801008060790021b48014188af40034d38eac003c035c640014d3ffcc003c083349700008c80d619cce00072,
  0x8000b3474af8800c0801ea1003cc080140af60b70000088024083408d000050808e080046305c58c800c0d716c000601d0100048080007f08000e5084c01005c0802d4302819883840dc0c0006a0546b4000e080312700653080a60800d2d00c864808408023ef000dbc806e08009c70333e0800a08000c50e00f4800205bbb8001c02b5f0005a0c5f34002a08c722f0000488086080060d3f011c8016080005308000b3c3735100840299b8015e081a4a70000a48136080017f080028302a7e101223197a4004c0333b400420818445000c00801a08002b30104b4801608002951bdf20807a01d5fc0030083f56500037c802e0f7830001e0803dc902502c81fa038fc000f402ed58000e05aa1c002a59405800827a36ac0038080510d000ab4801c4b984c00060801433001dd080ce08508a3000104801608006df131ec880442cace000180b5190005e2195ac004808000fb08002390936fd006e,
  0x8055ed00fa6c801c087d8c003e0b22d000580cee20001a0803565002d4c8316080adf500024080684f877000480802033143c208108080a11b001cd083ea01c7b4001804c954005a0800b8d01b6c8803016f4a8001c91d700001e0813bb30001a4805a243c9000080811ccf000e00801008006110096608018080009708000a345645100720811129001ddc8030080b4e30012fc80140801bbf01ce9480f47d667c015808761e300002c806a08006a3192f7880ae08001010773f481620800e09006e888024080673100075080200d63d000c6146bdc000c080045d09f95c802802df3c005c081c39d0001b4807e0800fef0013b88046080116300132c83ce080d7d10062e08030080026900aa0080044f9038002408741770000f0803e0887b4003a027240000208084610032a48012640438006c3c7340029e107c1c01b20930f7f000020805a08015373597a48006092b0ef0000208004,
  0x81bd3100042880b2080214900518480ce01b57800ae08013bb00a43c81cc0885e0b00011484f4d85c84019e0287c0001c08da4f100001880020214c4000aa85a30004e4e41640006272c58002c080046300afd0801c0812e27000528807233f9cc002c031294002808279d700039c800e080c8a10027d0806408002e303d398800c0821fa9000150804208101270008ac800808626770000ac806a20a348014a080cb17000534803208097b7000d9080049d25b8002c0800ef90053f0800602a68c0048ba127400c608028130156988130044058009213c38400dc6d17b4045608002510a3ce0804208014b10a4a84804208003c7337f98805c08010bb0106a080240807b1700ced8807208af60700001c80120808341000550801e0803037000b2c80124e21b0000ac703d4005408016db002f4c802408017ff002d9c800c059de400140800223252bb48028225f24002c,
  0x8080e700333080480623a0000e03512c001020a3fc001e080e1b500037880140800b570038c08004080022d40132880360800f6b008d6c802a0805ed90011b8803608169b10018e48002080006d08002dd0ea8a9001808018490013b8801203c8bc00600608fc006a20682000060840e710000b480140812fd70000dc80161000013607440c0c8080c457009350801c5650680002080a6cd0099a4801e081fe79000088800608005171704ac8090080b61b002d7c80240b8a84001010cddc00240825f45000bf4812e180000737e08083d00c996003ea0400ec000238fcd8000a08027950017dc806608002b301c008800e0f416c00040800e2f550ecc80e4081714f000834803667b7500044020c1800101daaf800020ad53400364c39180004080009d094e90801818078000140801ec7014738800a08188a5001164801e0800859014268801a08029030017bc805a3348a00024,
  0x80082948d47c80ba08029e90752108026080cd63006f5c802e080328d01c7e880080911a850000388034080022d38efb0800e08009f5001e74800a08001f33ad940806e028a0c00640676d400680d222c004e08014b700f550803cc13dd8003a0c753c002a2a2970006608001a376bfe4807a08027c100709084c8062ea0006008010c100112082b60442740048080003508001cf18270d004e0800c410099d8805c080017b01a1d0802a290224000a15d428001208022db06983480188b57440078085c48f00006c80320808c8f000f8080106acb60001e0a86240026080017520025880100800581bdd548808a08e21fb000024800808002ef20c3e4802a0800a6350b4c0804202cce400040a729c900000c801a080118d002380805e6d7d6c000c74981400120800cf72f24b8805c08003a903e3908022080028d021054801e0df95000f00835d3500063080e6080456100c5fc87f008008dd020814802a,
  0x720720002608008530548448012ce2850000408003c700670880140e5f0000b47b3a48004602b31401640817b7f00012481e4080cb3b00027c815e08002a11966c08024081039f00411880100800cbb1c3de8807e080015101f7ac800226d328000c0800257033bc08054641eb80004083260f000210806c8e5cd80048080d2bf00616880560802ce90038bc8018180d7c01482b203c031e080028303258080600806409016d4080086592f0003c08093950002c8800c0800e750072a08058080402b01c8f0800808024c5012b608070389b8000020a97140030b31aac008a0885ba300002880be08018d9002bd482fc0800db701b1b481180800a7bae61ec801408003f501309480640812e1b0000fc80128b6e900048080010d00dec0801810f110004808003d1007800802670cd14002a08012af05d3e0801e08022b70d6dbc80188ceb34003008004c700523c812c080c4d300253c819c,
  0x80014b080017f08d131005a21abc40022080a3490002e8803c080055d09dfe0805404a1d800d857ddb801146a8060016a27a8f401320811603000308805a0813c25001384814a080ceed007960805a08002330800469010d85000c081675d00058c802a08387830001008046085f53f00009c8008080211300332c808e0801a87070308800808015170024b8801c080044f054300805a084a77d00008480360801619004aa0802628cea4003c5b26740004080181d22764c803c0804177008a9c800e080056500fb8080226a1a9c003005913c008a0800035080004909e329009803ad1800f0080006b2999d880340801eef039bd0801e08000e9039234809c0852799000054832002eb740046a3e45003ea043b0c000e09676ef000020800402bc38002a0f2184005a32a2d0000e031f8400300801df90077bc800c08007e118c3ac801c08033830004bc8020042fc4003a1dda500044086318d0001188034,
  0x8000650320b880780803e81000cd8812e52f88c00d6081ce8b0000c080121f9164001a080040901346880640805da302886080983405d0000cd63a68004c080a4c5005040800208001cd62000c802a08012790062f8808e052e84005abd0ca8007e08001617c9ee480080833b4006a6b8ba8003c0237c000620802e9305c1f480d20807321000cc8811e0800cf7006a14838a2c0688003208023030056bc805a294e90004e080040f02c7ec80282c079c00020800071080080f026f01006408003a9008ce880620800e170a888480dc612fe4022e080d8a10001e0802c083391d000778802408003711dd440800aa560cc0002080833f0002c8808e0beb0c0044080467b002494800c147c1c00960ba8c0007612462c00260800161080078b011919000c082a8d100049080600802b6d006d708054138a4800060ae35c00180d9d6c008a0e20b80066080017b0228ac822e,
  0x44ef800d408332fb0000e0804608280e700024c8026171c68005808003f50194e881dc0e2ca0002e080040f0047f48008080da5f000e5c80e20800d2124921081d408048b9003ee880664fa004005408077c500ec34807216c9b000320816a4100010c801207a558010608005810096848092c8ac880078d0b368002406f580028e08005a701080480060800d3d0115788078080028d012f38801270151c0058286554001808586c001e2950980018097d58000612abb40026265fa0001208049df003994816808018b302371c83f015866c00460803aeb000fc080e60801549002aa4809601b3e8002e084a90b0000e4800608000e30324608014023078000a080059508005cf0077c5005a49791000680812ff50002208010080001f096f00803e0809a13002efc80464dcf58001408070c7000250801c0449580012154824000c08028f7005d848012,
  0x8005d5179e3880720a9fd4004408011a70a1cd480160801b9100a7a080920a539400160800935028b90815e0829daf0001f480540805437000e6c804c08003f50731f4804808005b30e016c801e03dbd8006e0962cb900001c80520748f800e00809c670006f880540c48e00060b06b600100080003b5fade0806e0ffd7c02b20803ee70004a0801cafc5d800384fe65802142944b0008a0800ceb25abec80b668a1f000220803c6b00084c804e08036cd0018f0800606a8b400360804f6d00cdf8803ea80d84001c0800cfb0219fc8080048b84004808096c100052480e4aab1bc005287c528007a08005110800871003ba5001085d1e4000e02a3b8029408006d319027081ea53c3dc004e26d600004e08301fd0000b4800203cca00012080201109725c80120edb6800060801eef001e2c800608005ad00370080762aa584006e11a71801d8,
  0xa59dec017a25546801e80a89931000008801e1867cc0090104c74000c0805419002584802208006ad0271e080360800e2108445c80600e2ecc001a065480003c0717880022082106d000954804808477170002948002080207d007070802a07151c005a08182530001288076081f1dd000d2c801a080b69f0025b880720d47ac006a0825121000c9080380800b2d0031a080360812ccb000a94807208076db000a708058080094f082e6080cc18f0180114080f35b005be080aa0800f3113c964803402832c0020080010103090480b20801c2d0cdd408008086b38f00019082381857c00054080059f00fdf8837808033ad03847880b408269770003c0802c096178001208014b7001994805a0a0b3b5000010800c08034af00edc88018076da8001e080007f07378c802e08002690362d080a80800cb9021120803c0805f27015828801408036b904e94080600801a69012880804001e90000021fc0c40022,
  0x80017508005930101ad00604d65bc02ee080010f86db408078080025905b5f0803826866000040805ad3003f78806808039dd009a18801622db74001e080016705d960801a046a8c00122e1f78000a01ce3c007e0800ad95b903880b0080049d006518800c08000590a714081500804553001fa08054080bd5f0005a88012080166d000adc800a080022d08002ab0099c100e002fe00002808000831a0250802608002cf456d9c80a0080051b14b884802a066ff000441599c8003008003776181b8824c08000950832f0802e0800bdd55e99c801e06eda8003c080065300e7c0801a080044f0305d4800c080514900037c804808003fd2db85480460a96f80068078ec8007008002cf03f8b8803e080021d03038c803c080446f0030dc801e02bbb80064080089b0106b0806608002e7080061f00bb15004a0800c3123bbb0806417de88000e080043f02c05c816812ac9c0370080013700df2c80480800ed10e454c806008252a700099c8048,
  0x1a1310004208bde2100009480780800da30040dc808e08021dd0023a0803c08009e30ad0e8805c9ed070004808206950001a0804e8563f4005a05e5700058050fa001ce1169ac00740802f4100647c809a08008e9002f8880bc029d1000180800b29002ec0811802ceb000c8080064700248080400808fab013200810a31682c000408002237a481c801e0800aa90050888050080926b000aa8803c0800427018bb08118080d531000360802c02c8880210021b3800280800241249f78810803cf4800aa080002f076d74813c781be400f213eab8001008758fb0000d88092080427d036a84801e08009d900ab98803027f2d8004e6d3e2c00045087340024080161901917c808402d0cc001e080152b0188e880980800259080026901d4f9004c0801327001e0083900838a4700006080ce6d14a40028218dcc000208000b53ad950809608002655c6d7c801c4ae02c0018,
  0x79fe000180803103030e10800e19fc64000a05a0c0002a4492ec008c01a1bc001601ff98005c081135700031081801b03d002820801f6700553c826a0800b4786202880400846e370001f8800c033600001208004a9072e04806208036e3002b48800c2a0700005a2bd524003c17fac4002e082f6800c008025d9087d98801e0814741000a8c801e08005f30dbd80800c0806ddb0041b8801a33b17c0010083775100009c803c95ac3c009e080b345006ca080660dc3b4001c08000c702fb2c805a0800cb3005fe880240803daf0042608018020b5000a81b35a0001408001c1139ef88040080480b000648859a11f964002409de0c0012080416b003d9880660800269007bb4803808003d700de94801808071cb0017a4802e08000e906cb10813e08015c100ffe48150080959f0001d480080803275005404800c083cf3b00005c80122d7ca80024080033d02c5a08018,
  0x80458f005fbc80060c7ab0001608005f322488c801a08020ab03bef0801e0802eb1002f8480484d876c00161a2cf8002a66c4bc00c2661fa0013c08006d3034db882220806917000294801425b674002a0d29b800240809c230015a080901abcc0000608082f900f86c810608003b308003d700ecb900780801ac904a53882c065df0800be08009590028a48036038fd00056080145902c8f4800a080413300093080140800aab0c7c888006080856300341c802a09eb28004c0801597001e90800e0488440088082ea7100024c8140758c0c01320d62200010353f400002205f3c004214d6e80040a180c80006082040700026480b608003cb00ab40809407f60800b6b1bad402fa726a18016e0709e40028d92684002444e9bc004e04eac8015e292684002a03591800fa0a29ae700000c80180800d2d0014c4802a,
  0x61f8c00b603bca804920838f170006ac80363a47f8006602b9e40090080e903000e2c806c0810d63005284808216e0c0003c38a76800480801a35001c0880720807a11003f5480540bb614005a08045a3000d08802415237000060800a97005b14802408001df034cec80846be2e4008402a96c00300298bc004202fb38001e321a5c00024f2ec8001c080009d0319b08006020ed4002c0807ef10007cc806a0800257047f8880244cb99000ae01a3dc005084031c000a1300e0002c08005a7030b68802e0803eff00ba24802c48764c0016080001108004431fb9190030444e880146080043f1e41e48040038cc4024817102c00608105a400a0080376100069c801e0800b8d0c405080903788d0026c0848caf000038808e0ebf5c015c02486400c607be58006202dd9c00721bc110002a,
  0x90bb2d00003081b2095eef300002c8040055d9403f864de8401e4365ebc002a08003cbd22220800e05750c00061762a8004608b365d0000248042125598004e1b096c00720850a07000138808a080bb5b0038f480720817d0d00255080140b300ad0000088018080098f1d1b4880540b64d0001e0824f070000bc80a808003f100835480d20867ee5000140800403b4d8005a0805b2b0003e48068080004f08000a7376605000c0a049c004608002f55c1570801241d36c001808002950075b480380272bc0114a2398c0022919b6005161e32640126080169f01e2e8800e1b64dc005a1a4c680082082f4530000fc821e64ae8800220a07640024080101f18ad9480200804973004ce480122c0588001665a12c00627087a8001c318240003208345c0024662a14008808000ef01665c80265139f800240806b2d00da508076,
  0x3cecc4000e049e20004c080094900d488804408254f5000ec0800aa48dac00060800fa702f2e0802034d5a00004080099b21529880600803853004308805a79ebf40026072098000a08012df02580c8018094f1400240800e2127938480420ed408005a08b36ef000024809c0eadbc0096080002508001f71012b100840831fcf0001088078194f280030080005346b5b880687153d80370034cf8001e080243d04791c801a0915dfb00002880160494dc0030087494700012c801402d104009608020b900c2d8811a080078d5c8cb482f808033cb02157c802608002c508005810067e90012082ae110002b4800c08011e72aedc4801e062c5000223aee6400142df574004611c2f8004a08eb2c00162b7028000c0800a1314af60804802a93000360800f4701937480720c78000044250238003a080042508508c803824a79c003a08004c1073c208048,
  0x80102501a02c80c6350c6800043c2f10004216125c011a0800a617475e8803e2d515c02aa06dba802225427fc00a4080268300089c80ea086158001e0b77f400280800df3657c6c8048080276b0056f4800c080fd0d001f7480085832ac009a479310003808021850019a08094838248000c3a43a0001408005f30038188016677db4001a080507100a688802a08027d100510480162d3bb8005c0345e0003a0e6c64002645dee000ca07c9bc008c196eec04fe02a4b8015c080127d007ac080220807b37000204806c13b47400448bbc7c001008012530e49848012080011b02f4d8802a080283d002cac805425341c000e0802eeb000f40801c08cc580068a1c3d800584049e80024080413f000fc0801a0800c890a3e348004080121f08087480184403c401ce08031ed017cb8800608027190074048018,
  0x1307dc006e0d9628005a089ee1b000044802e0800bb900c6d880180800139080029500cb8900260f44fc001608086210018f0803808004eb25d9c081180801f49003090806e081ceb500019c82440802c59000f24809c08060bb018e4c80180807c9300282c825a0800cf776e350800408001750316f8801209db08100000c803203220000160b6874004402cc0c003a08111e50035e8801408003e506fc7080cc0802c57004e0880d808032d1005ed8803004f20800b808002830dee58800208035810037e4800a080115f3e2980803008001eb122760804e08002e3144eac800e210e980022081302b00134480380825e1100014c80ea080cef50001608172089eec0254041714032a080004fcbae008006043bac00160a5318001e08001993f93cc801208011271beec8801807d298003008016d90017588060486438000e029a4c0058080040f17fc648036080008908000a302556100380800d8d0122508078074680001e,
  0x84742f0002ec8082080080f0026d080060800a6370eaa480961ab008001408000ad1bc970801c080138100d398804208093d70002f480062822880026080f96d0032cc800c08001b707f2ec8052080011b1fff80801224f50400720a6968006e03a84401000800aab0159b48032080d4e7004718809a12d134030808002bd2c5a7480940800c8319911c80aa3f62d800160805cd1009dbc8050086b22d0000648030080690d00074c80720803af3000ab88172651e9400063b2c68011a04b924001413507400c0080023b1f80a4800a08006d9067848803c08ea9230000308048082386d00018080323862ac004e080012500f08080b208000e3080099b0113dd00320866a73000028801608904c00c608000a343f80080781f7430021e2293ac001207945000ac0803ee7019f988164080a309000c50827602008c00423849e0008213119c00080222ac00160260a0004e,
  0x801d8700b07c840a149638009c85d6800156080952d0003bc80ba1d122000c0080316d0132e080ae08057ef001cf4802408001df08002810089bd000471373c000802e54c004608058f90003d8809c6991e0002405a04800260e02e4006a0801c8b0094c8807808010bb26ccb88006081e1cd000804801208007b5052908806c0b6d00001208004cd18a2e4803c08011c50023f4808ca8190405d4080008b14b0a480d4273bcc00ba0803a03000878804646271400a20312180030039798002ab870f4000e08024f50c0fe8800a0802ce3026c7c80500800b230457348054080e6ef003fbc802a5170e8000441d09000180c42000024080022d02ca48807208009a32a3984801808016d319437c80420800709032ca08002081fb5f000fdc8052080074b050778808a14094c00661358b800ec0c67c002ca080050303a9dc81863d5e6002640816dc5000f9880d2,
  0x315f00096080092b0e1dec800c143a2400060800f5b219e408020102500001c0712c800140631a0004e03169400045c811c00142c845c007e08005171b61288052080008308e1ac80480804f810347dc80620800199074ae08052139e0c00301ce4a4003e081b5c30001a080d0080007f080009531524100440813e310001a8807c08000a308000d302394100e40800d0f0cc76882160465e4029001a14401c008565970000548138080017b00efc480680800a490745c4801c12f8ac000202ed50000408004bd004ae8800c0800665213f90802c0cb3d800420801a7d1dc82480120ba2900010080fd990006f0800808cf2000243c48b8001802e468001054bec8005602882c00220c955800900d36c8000208004a300f274802208033b90017d0800608004ff00a1dc804401c63c002a08023f9024538801e0805da9000274804e37391000b2,
  0x80259701db54806c080169302c894812a08025310e07788230247da8007c080003b08000471412410026270f4c00940800665002a24803208021e501dd88801808019cf006d48802a0801b2f00089c806a08003b308c730800c15d248002a02e9bc006008041650032dc81c40801fe701c0dc802a5e9108001808043af00153880fa25ff7401da1a39100198080314300870081b80802d4300901080280800097017ac0802c0802b690005a8804e0852faf00004c800602bc4000420945f7f00001c801c080048b768d44801a41ef70003c1edbe800c408013f30016b0802c080149f00170880102d1b48000e080011b080029501907d00900800e2700ebe480a01b43d40042080341b006be8805a01d7e4000e29064801fe085cf830000448016086ee3700006080a808010851ddbd080bc39a508025218d93400d0080543b0088d480c01463f400383a7e9c028008003a900cc24800c080b53f00069c801e,
  0x3072402100800fb5006e8c81b608004e129cde8800a080095f0041348018701d2400240800aed026d24803808003f50473cc802208000a701bca8800e080397900089c801c074784002a0801e9500270080c80903b3b0000108012080082100a6cc800c080c7c100764c804c080b70d0088bc800673b6f0004a083189b000214800a08049ab024858808c080f2b90001f080b808000f11131608024080080f001f088114258810006c080b9ef0004c88024990f30008674ea5c00fc141adc009a08001bb0d4bf88018cf22c8005a82674c01160803cc70007a8806c06799000ca080021d29f43c806209e634f000008831208009d901ceec822e02add801380806751003268804609dc2c0012080109d00e6b8801e08055a900057c80126d43b800480800fa346dfb8803213db1c014238b7a0001a02f3b40040080cb71000a74807e080824f0004b080300372f000425cebfc0044,
  0x801ad5000ba8816206509c016e0800e5d031e6880a60cf93c004e0d0c20027216965400360a1b23f000010803a0800065042c0c802c02746c008208013d900abc080120810df50001bc80120f1608004408017b30061f08046081c6d5000c9c80780807e2b000c3c800c04149c00621d9ee8004c080051500e28081042595e8000a3aeaec00ce0885af90000288034080f50b0010208038024b50002a08001cd00f26c8252484be8040c082f1f10001e0804e263de40038080686b002f8c806a080004917610080628f4b9c001e080aca900020080544c7cd8000a08005bf0556148006081d5e5001398800e30f53c0016080b3270002708012a9a52c00320800115949a68803a0819e6700012c80da08002b33ce0c081ba08001d30477848036379c20001a0803929000974803008008e901d5f4805435860c0082080368f0013e0808a139e6c008611b60000c6,
  0x803edb0012cc80b0080d06f0055dc804608017f502c4c08230074c20004630c6cc006e088deb7000028802282fd040008a783540012082fad1000280808aaba7b40046080217d0007e08036107d24000808011051e922c800c08006fd74caec8010ab972c000e0818e21000d10803c0506d8000a08046e5007704803c39fad4002038ead401721347d800060814cfb0016bc80c60cfc9000e6b014b40298108f8400f208027530006d0804008000a706c690802c261bf800060fe14400e8085977d0000b481a608018710051d0802e3f3e940018aefc9c00304e5fac0032265de0005a020954005807d46c0002024748008408000f103bf3080708578b00014081cd990006e8802e0818a870004ec801e08028510271508050286310001e081c46300008c805207ad900008080014b791f80821c0801c4b0012988030,
  0x801fb5001428809889dba800c676000c000a080115f1977d8802c19d8f000ee01c25400380892dc00180800acf03fe84803a08005ad002760806c8ea5c8001408028d5074020804201e8b4002208030670006d8801a3fb914010ece4148002808018430b92c88032080150b00424480400aa09400c208013bb001550806a08099cd00ddac812602e7d0009808695dd000200803c080090581be58801208022db00103c80962bbd2800107993c800541bfb10002a08307c10007a480d20ece980008086214f0001d881200278f800cc080179b02a6108082082b871000c9c8056080210d0195a0801c7ef6d800144cc28000400801445008100806c0800829018d088044080064d038920802e02b5e401f4080035f08007c3004bc500f40800137027bc481b808049370059e4805a080038b0afd308052080007106d34480b408024170007bc804403b78c0070080015d0192e48018,
  0xc600c001408e1c470000148016080049336943880740bf0f000460950a7f00000c8002080030103e6c080160800a7f001d34803c6fc63c0014080022d0b6c448016c43908003881530800e80800b1b99e298807e3b41bc000cadc49c00840804c2d0236c480560808551000340800c08008bf006b0880f0080097768f94880dc362a9002be1fce3c0174080065520e2cc80680815a910011a4807c0520d403322d488000369ddd04000a0801139002a008018a0f950006808002f9a9190080480b4a3000240cc4e8002a05164c00520800aa9020250802c08006fb2b500880060802c0f000b84800a850d58001e209994001a080008b476378c0288dd8a8000c04bba0010408075b9000ae880884b5bc800020805111000cbc803a08002f5080089b005a31009608010c100b6c481a409c54c00500811f390005e48100365acc0344028b0400be,
  0x80022302806880080803aa906b37880760802467043aac8002085109100011880640df5c0006c04d178010408290ad0002208088344850003c2897e8000803c328002a061e5c00120807f4b014e70803a082e13900021c8014086755300006485400801f51062f4480460800ce30015488060c1bd080026080068503e0ec802e630e40004202324400080802b6f004ea4801008107a5000114801208051a700b268805c08e1f8b00007080d8080005908cf00819e044ca400543c0e84004c24c36c001206a5600014043678003a08000fb049b24809608000c70f3d688002080051100cfd4802e8a1578000608002a508002ab008cf5001a082cfd10002f88034139d1000960822963000144821844c7a403240493ac00ac2181fc001808eb3c005a129a500054080119b002718800c0800b2d02d570803c063828006885425800400800a6105daf8804e,
  0x47ebc40024081f69d001274800408513df0000e480a80800aa90705e4815803187c0058080040f0cc12c807e08acc00072080f5d1004cd48050080661d0005bc80765f45100048082abdd0000c080b008017b9001960804c06dc980014081698d00056080d201f17401620850b800280800f6b0083e8803c5ce47000320c549ff0000048016080222b090420805030b240012a08156400e0080035f0a9504817e04d19000c80800a130115608144080293f00072880520800551023c94804808011c303b8ec8062068ce00016a8cedc00300800089080022d099f0d001208016070026d0801a08024f70041cc800a09835800ea080927d00258c808c080205113c83480d663b9700092080059f039674813005cfc4009c19be3400b00803571001c0480be0800d79002b68810a9dcde4017e081387d003f78804e0db81c000e046450005a0803367005054801e0800269b153c0801c,
  0x8028bb0070a08016080363b0024248032086a0e700007080220800e5d172f2c802089213c005a082c7c10001b88028081f7d700034880840801cb511f0408030481b600008053c90000c0969bc7000028806c0ad8600018080341b02cb30802e0800b6f1f6614838a23e2c0003c08081b300130881aa08e40400680808ff90025fc801003cce4000e0801567012f68801e03fb8c0036190340009008453610002608016070eb4009c03a23c0044c49e34015006a364001229edf000be09e31c00920356300034080030100f078808c08000fb01c2508048080258d0047c0802e088e540098b7f23c03c0c2261c017a08001517b5ec0803c080169f020168804c08005f300b190807e85497c0036080aefd00196880240a8480000c304bd800080800d3f242e58805ab2e22400a008000f106cf8480180800a634c6374808c19048c0030,
  0x87bf2b0000308038081eb2f0000a0800403fb5800560802beb00053c8028080095906defc80262806f000540808491014eb880300804603003bd88022ac1e74000e081604b0001d880960825619000efc804c0de35400ce08930c50000c8800408018d705ec80804202655c0032070558014808010a307e46881b2080107b02147c801208015c1003e8081c0080006b080010fa0bf01016a0804787019f6480962cfb00000c053338018c07303000180803581012860801c08200f50007f880320800095080035501a825001608000df080029504fb190098082c61d00029880240800119243a60805207671c0006080009505ba70801e291054002c07dfe4002802bb84002a54f8e8001a0b0edc003a08003fb079e9080541584d8005a0800bc3024c3c80bc0805747002fbc80820803991042a6880c608047fb00032480e0793f0c02c808007e101a79c806c08010791726bc8050019ffc02501223940152,
  0x803f5f002ff4809e08004ff1905b083f41634e803561b29e4000a08019a900f858800e08011830fc99480062907e0004008d0c1b000060803c08000ef1f93f8803c08002bd097050803c884da8002408002ef013f50805611c29c001c080009508000fb04e12d009c080753d002d0c800e0c3718002408003770077f080041e30a8008c01e290006613da7400361632280154626af000e6b3fe04000c08001a5017b24809408024df00ad04800c082a5e300029480981f5494000a08002931f4628805a04b18c00620802303000eb0808a0804c79003e74850e021c6000261fab1c000a03f480001208194db00018c807852041c003e080043f4d4d10800c507158000c080a9fd001ac0804c01d26800301d650800660801c2702673c8002163f58007893afe802087321c8010e080064d00243c80027a29a8002405ed300040,
  0x3c724003608000c7700400800a0d1ea400060d33e0009c62e128001408003b90261808006295a54001c3d2024005001bc2c003477c00400140800a97001dec800a08101ff0007f880da436f4c0052080010f0800185015721005a18a25400141889a400365e6c18001208008294f45cc801ca21944001e08006790461408008165a10000a5ed07c00240257640054080b58700033c802a0804c7f002d7881ce0801d2303c174859408000ad02a1d48198081643900273c80381526a400220804dc903ee50800666546c00180ab42c004a4f68a0000c0b045230000088024081aa73000c808082080037105c2ec80502a565c00124d6a88004825e1a80018080050b002fc880540800bcb004390804c0800d0350d558801ab8aac4007808010a304f63c802a088de8d000040807020d720001808089ef000210800e41d9ec0034,
  0x1671e4002c0808bfd0009648070080121d1d766c8014080051b00e27c80781f0e64038808cdccd000024804404cd8401b60b69680004064da00006549444008cc5f7ec014a0851d2d0001b8800a452e8c003c12206400b64debb0001c290838001e100001739fe7c80964fbe100002b6e18c001c08006d9a22ed480621cd0f000060ca3e4003a08005030a10d080480800017080028311c7c100440802d3b055198803a080108520bdf480263370a80070080096b1e9df8806608009f702d18c804408001af00b0cc80722fee20016c24d1b800060800527004a9486c605d330009808184c9000140800408d09c3000018801a08016972156ec8084050d1c003a0804be90035e8801e037794000229c6c8002a02fe2400420be370007c0812f8f0025388006080305b0022ec802a0832a0700004880080801813014528800408000a708000c5028b01004a,
  0x80238f0388c8802008006110083f88238031d28034a08638630000d480640315cc001208003b3004ea88026208dd4003c080518f0331e4800c119024001611e0800026056a64001208044a1001630801c06a878004a08008bd00be6c8066518428024a08020ef12ebd48026080032b0149c8801e1413dc002808001611d816480020818167000e38805208008f503558c8008080470f003674806cdbf3dc00341838dc009e080891b011668800a3b267400660511f800726faa4c005a08002e70fefa080260bbc640034491ae40080080d873000ddc804204fb8800180818fdf000cb8808e0802851011dfc840e3d56c0014c0802fe7038848803c82c510000408003c70a4b0880180815bff001ae8801408009890208d0803408026ef000d688008081d0f30002988012080187d0378ac8048080276d000a1c80ac080517900167480d2080bf710004c8802408004c110c3e08072,
  0x8005bf5aba7c80820813b2f00016880440803533042ad0807808f77c30000208010068ac00074a08ef80040080c5510044888102041a24013e080146f0016f8801e105f54004408491d50000c480f008012c100154483b2052b3000420802e5b025b0c800e08002410464f0803c3baa58004e8f666c004607bbd0000208072cb000cc48006080041910ea0080728a29cc00120803ae500099880780451e80066080079f029e0480464d10f00050370d5000600800053080026904303100e408004a300f298800a080127313b23480840803841024f54800c500c6400204cb28400220a6a700138080013303f2a080660cf324000c2d87240050027a1c001c080e7550009b4800208001e709d1e0805a0801bef08fc5c800a01eee80044080006b036ef080663e7004003a0800c950033f08014082022b00068880a2484154002e0808ce9000708802a0b5404001e,
  0x80008b062bc8804214274c01100765c4021002ba5c007c0800b5d06698482a6324ae00006044e14001e08a3069000018808c08099c7004840800617efac004c08003d70c82bc82c0080246b0020b4809c08000950800101020d15003c0eb8d400048213ac00380817cc002208003470079b0804a17859400be1141e000140801d95003068802208004090214d4800632f0880078080017540cc68804808007ed0209b880200801b73000c98801002f92800a408019b1001a80807e021bd4009c1cf74402da109cc800b40800a8b0c3b7080aa080247d00280c800a0800419008118800e0805c0b000454801e0802f7509eb7080845f2148002a0803a79002be4802e08002a50c25f88180134a780074209e70025008004b126e350803c08005db07c2188008086bb510000f88010032d180012059f04000802a274001e077b28000c0805a67000b008012,
  0x5605c8000c080004f08001e7209d61002c01af980072306cd4010635f1d8000208002f9012dfc802868ca9c082a52a870000c0800e1d06dbe8802808078a1008238800608033fd087c6c8032089775900002880460800337bf90dc8008091fc4000a0805035017da8801e13a6c4002422a2bc001a038270001ed0189400040534fc007e22b4b0001207703400067a07c000680417100144081fc150001488058028de8002c0949c3500002080a619215c00181416cc003c08006d900324c800e55e4f000466f672c007208019b5008460800c08007db19d1a8801e04d4fc00120800449660e588008461e780012080015b06e764807081e5d4003005a144003c2a3d2c002a028a2800720800af115bd84801e080076d00b9b880060800d0f11c31c801408052a50018c4801e080900d005438804607ed740072,
  0x8003050c8a54805611d5380028069a98007a0800133080035b021cdd00ac265e240506081234d000920812467dbf80020967a98000a08034f1005e2c800c0814473002c94801a0801e2f0344188016080a37b00066c802aa84908000808000e504a5e8800c9d61300004327f7800b605ad0c000a080394102c8f88072093857d00000c8044080082312079c808e318b40001a61687c00945211540050097f69500001c801850fd4c007831a3a4000a15c0f00048082e75d0001808080083e6650000808024080058f1392888100075d3801b251a0ac039c111f4c023286638800320803bad013474803008022b700179c8010080153700b6f4803627ddb8012c0801d1b168ed0806c080375d0029b88084080008901d91080200800851007370801c080139d15ca68801a0801fe700659c80060800773002ab8800604879c000c080d31500860c80101cc1dc001e,
  0x169a50000c04a4b800100804a8703cd9880480872a6d0000a8800626b104006e5f6d80002a0831d23000064801e7d7df0001208013ed014b348004080229d003a14802a08028d503f6908006080075501a70c802608024d90183b880703e9838000c08006fd0a78208014080408700087880dc08000c106e1c080260800b9b0156bc817404f83400d003ba9c0048b6c55c0006a83e700068080201d00b00080be0800bcb58a7e484ec038394015608009490e8e0080080800595026d10802e3706d40056188e480022080071300b01c803e0800989030cc8800c050330004c0939a8001a091683300004c80060800eb929dad8801208016af015d04804c080164500134480140be33330000048022080bb27007d7080020806a2b0008fc808401a05c008e02437800121486a40014081b18d0000f4802407b7fc00360803d190007d8817e3afe84014005fb4c001c,
  0x737868016a0e6a4c007ca02f0c0018739e3c003804007c008e08001856989d080140823687000c5880b208006d901e33c809c0800ab500c264803008625c0020080037100c0d480c60808f23001d2080100802113004bc0803805f3b0004c0824697000168802008006fb00e428806c0800557214c6083a00807e6100ba60819408005f30255988012080a11b0012d4800c080095f2e9f54803a08039bb0048a88054064260001a08020890d3cfc801e0800f07001e5080120817a130000ac802a0241580166882b04000c039954003c080025f080029303528d001e0801c730aa0a0800808004bd00ec50804c08005d1086988823a080004f08000a35be24d00360832ca5000138800c0800d13002940801808002650359708026080068301718c801e080011b022198800c1d3510002e0802f4b09674480440837d030002cc800c08012710273948012080078d003b50801604016400020800cc709166080120819517000d8485da691488020c,
  0x7ee9840088080074f0426848018080017b018c3c805c100015b04211c820a08008330539c8838e080a27d007464820008087a900054481c60801a230009908014085afef000058804c555990001a1c0f34003408a7a5f000084803e4bdeb800040800c9100e0d0803e0802db3008d7c801e07e428003a09c747700000c800c20dec4002608005cf0956c0803c08012d107f3e8803408003d102b0208030080043f080062f00588100420817f5f00069c807e0800013140a00809809bef000820803eef000d748206161d4002ec080366d00d968806008d4a6d0000188104087d60003008047990007408024058028006605f47401060800e5d092b20805c66cc38000a131904003607d778002c080017f01b610801c083ddb7000258806c080222504b900809208032b3005f2c813c0837a950000b4804e73a478001801e228002a0826c3900014480a474c4a4006a6e63b8003c0800b3f1b9a50806c,
  0x804a23018d18800c761470001c19aad800600290e80006080051b00d8cc80902bad24008608049450003a0815008012df011cc08114080289f002cd8800a0800eed002454803e08004bd018a48806a08720af0000248002080042576d3b080540800eb74ef898800661d4c4000a08044170016f8807208deac00a80e80d4009c19a28c0024aa4564001e13e3d80036080010d3dde1481dc089a4ab000034803a0802fe701b66083c81385300034080032b017b68804e8f84dc0018cf252c006e0801bd900284080306fc2600028080dc93001fb0805008118a90008508052183aa4001e08022ed003090809008085a9002190801808009f50c2940801e080368b0287c4806c267ec4006e16cd300090063c70007e08001bbc31bbc80040396e400240800209018894802c080052f0253c480040368f400064d9448000808036d10024e8803408000e5081f00800e,
  0x10d678000c08004270b3710803c082838002e225564023404058400bc0829a0700076c809a081239d000288808c149710005e0293ac002c098c6c0030421774001c1813a4000c0f08ac0086081244b00454080ba0272540018080446f002b048030080022d92f614801012725400185386a4001ec144f0034e080161905523c81280800fef0062bc81900363fc0054084108d000174802a6b82a80012082c9ad0003e4804a21709000580585c00044045598025c08000fb08003b9066f01000202d0f4006008005b3032b548046035d90005008003730466908054208e98001e440b6c00600800455012b2480120808ac10008a8800c080003d08000b3076611001601e3240012539ee000440800c5f0c39f8808e080f6890004ec803e04a5c0006a32181c00d4036e0c021415b844014c081d107000b7480ae,
  0x802b33001430801e03b2b400040800dbd0a7fdc80ba0b8db800600802263000708802c08043bd01ff0080120813a6b000164802a01f4a80036081230b0001b4838e0807051016b0081fa64691c02083911dc018e080042d005360801c3800003562f98c008183bd8000c16be80005e4301640006080454900bbf880081fc5c800360800d03018f2c803a19c00800800802287002fd880189e3ca80066083bca1000074806a0800f6b002d7880260802e0d0012648040368d54009ca6ee7c005608dbbb3000068805a08be67b00002c81481193ac0168024b7c00de34795801e60b7e94004e0e27d00002633ecc001238c888005208016e50031ec80b408035c301890c801ec9efa0002c080049302f2a880900c5578002e0800301008f648150080083f01395c81c48172dc004ed1e7780048080269f0147e880760802209000b048032,
  0x800ed501962480544a6da4000608f53000060baa227000004803c09b9e4000608002a1007940801c0800b5102cc5880780800be9016818819408005570040d08094080065b3381788260080228500ea68846e08289400100849a7100014480180bf0dc0020587284000a080025103b118803c05aab00030080025f1d17b08024080240b000e288024082a3ad0002a0800e08acae300001c802a081487900023080542edf180042080014b409f0c803401e1140062080047f0048f8803455bb70000c080048b0083e8800eb31c4c000603b45000240801f970163788030262748009a17fe74008c0acdcc01ea08001bb0c5f88829a0800e091425cc80485bf46400120800c7369e280803c1b385803e408029e9004140802c084207f000038805a04d9440052080017f0a6d108002080052901c2d4800608010a305678080220800aed027f54803801d78c001808011fb001f9c8066,
  0xcbff38002a02aea4005a08584690000a0801208a77c000608002bd03da50804e0806db1009334804e080006d0e06c8801e080ddfb0008d4800c02d11c0006080018d0416d8804c0800397741600804401a678003a7ce3cc00c66ab07800720808fb70009e481380d8354011c0806a8701d00c804008000c704737c80240806ca900ddc4803e1c6df80018a41a480012021d9c000608606eb00024880248ba000003001d2a0064008001af0c4b6080262a02240004080041b00cfb480120800c6112484880300800329008a48802001dae800060802e25000b6c800608291f10006b080040241380024080026b56b3e080620807e9b0016548010b7969c00aa202fa800540800815022ac0808a08325a900049c8016080e831004680803201be5c002e080146f143940801a10a35400640802fa5015e04805a077eb0001e08016db001f4480444de9e40024,
  0x83b3ab0001b88030037cd800169ec85c001802c6c4006e0c7d60004c022c68003054394800480800527006b5880180800c910059e880f0080035533892885420f63740276080094f0276c88052079884008a0800035080003d4c22a100446857d8009c0800d87053120802e08005ad097be4800848d4a4004c022584001e063ae0000e08001eb249304802208010e70f3d80800240697c001c66af1400b63b3b8800600800c731bce98801c08005f300e5e080840514c80008080b4dd00437881620805a95002eac800c08009d900d09480283399e4001e080002f080011504eea1401444d868009a3147cc0138080175d0148d480723249f0012021405000f6ade3bc0480b81ab400140802bf30151e48022086616d000138801a080022d3c58ac805e218a78003808003e509e9f8802210a7b4003208001af030cd080040376980050,
  0x804735000814802a080cbd70003d083fa0800065055a4c8048080172300276c80260b9c60000c032198004603d2b4001e12b4000062159d9c002a08035c301a908801203c164001608b23a500004880080800da300e7e88012080065b0597a4803c24007c000c08004bd00647c8052082496b0001b0801808000e908001a5012f01000e08353d500007c80169093d800140804fa50052f080220ea24c001e08002e308003a100b91100680a8ec000120802c3500995c803a08102fd00100880060800dcd3c531c80420800011207df880a4080db730002b0806c080015b0600e8805259b02c004e0415f8002a08001df0204b48062cb456004920807939000ac481aa080faed00218881c21730fc000609e8a8001c8c2ce000c00800b2901ba20803c080e275000d088012077b5c00244cb3cc008c080c15b0003148034088e3c002a08000a302b5a880440802e1f001ae080a225c8040012,
  0x8027ef0014ac8144080015b08002510439450048080277f0044348008080b3a50005fc801e0800c110e5cc08006165194002e0800cb30015188012080205f0041f480200816c45000514804601a92801e2cd40e403f408009a900b6c4800e101f60002a455704001204fb3800461b57b400020ffd48002aa4cddc00601e4534007c48389401a4482e14003c01ec9c004408036b9000ab4800a080129702cb50808a6520ec003e0800463682220801e08b1f43000014800c04a83c00300804d41022cf480760d4100007a0806c6500436c80040804f7b004cec80900822b4f0009fc801a6350f0000601df740048081792d00073c804c09e16c0038100008372cc7c8030ae28ac004c5423ac00360838d8f0005e8849e08001e70800313014455001a080f04f000758803a0829f5d00009c80200801d350028b48012200ea00004205398003e911684006c,
  0x80a4e10069b8801c05145000620da56c0046080003b08004eb10b601000608122390001d480440804eaf0287fc801c0806f610052bc80ae083c8b900067880aa162d4c02bc079b0c02ae340a30005e0800101159e7c8092133030009402b6f8004a08010f145ee0480a00801e3d00482480380b9fcd900000480340800355080037301efb5002a0800fad114a38802645c5a40036080619d00031080b21e9c6c00b608951cb000020800a8c6a24001838f88c00020803a63028988804008141a30000d8806e080044300fbec801203deb80058080038f024a68805c1c5530008e0800a5701b41485940800a8103411c801a080080f002618801611eeb4001434b28c001e0c0b48005408542e70001c080120817795000124804208026c30036e8803604a76400e8086cbf300006c8116215290000c053e48000a0e619c003c080016f1eb28c80540815b4700075c803c08530d70001d48024,
  0x800ac10085c0800a080127d238c8c800201dcc800e408063050128e0803c080003b0893c880a8080048b24882882942b387000d6731c1c003808002dd117e8c804015909c00120800283018330800c080e3fb004ea8802a0804bbb0011f4802c08007b5003704804c03d074001a1d4160001e02407c0004522ffc005608033ad0363d0802205c214001e7970d000120800bcf0741cc800208013eb0033588028939348012222afa4005a0800ffb0155c0803c124f18030008001bb223b58801c08ff70004408015bb01256882ee04849c01aa0a54159000008802e0c0a4401080801a2d0009848006462c60003208005930229fc80040971d7f00000c80060803d0d0025f8806615377400ba23e278001a1b3b6c000a08002a500c060801202afcc0042080030134228880360800fd32953d4801e2ce5300048080003d0ddd008044080598902f6088078,
  0x6479c000c18000073078dc80040807f3900237c800e08c7e8004c104250002c080127304d218801e080064d009cbc800a85d028003232a484007008002dd053bd4803807d6a4002808003c7081a74804e17f538002c1bc8b00048a77160000603c1040034080062f0db12c806c32ed1c002c08193a5000f348030080393d000cec80a2080249b021f2880460802e07007a648062080011904c07880d0074928017c080009d08002dd0aa7d1018a39543c00f80f609400660801c4f006520804e08002d748d13c804650a7380002080994100018480220804bdd0005708050146750000408091f90003a8804e64bfcc000c12459c005a110520001208003cb008a8480540814cff0002c48018021bdc001a753890000407093800d4d82200002a086f84002a4e7858005ea38a5c0462096d98004409846f90000108048,
  0x8452a700015080020859bd50000a48010081a56900030c80780818ed700021c804808002950d374c80420800ac10eb968807402b96000d20919cc012a052c9800c0080023908006df009799001808003c70443e880380a1a58002208000df64340480360800b9900280880804211980190029ce802880807525006ee8800203634400540800c910d682c800408005ad08006c5002e5d0038082cc51000094808a0676d0009617d3f400060801ead01f468804603fd5c00209a7f2c002a2ee35800ba0800bdd01b67c802893f03c001ec33df8003c08047230004208006193254016e1294680030080021dc14b68802a08010b112519c803045e1e4002c432724000c72523400ae08007731fc0b8805215318c000e7ae0e80006100c34005809963c00920805e690009588346080050301bbf48020080177b1588048484022524000e0804b590071088012,
  0xc7d7b4001a0800f9513e200804673143c00260564f8010801c7f8009c0d1660000a0808015001f14805a4bad580096a33c740078080068333d97480240811ccb003a14801a0800cf1098a8080161ead1c000606bc5800480800fa10144d8801e081b2c500012c8080560d14008408ceb510000148144abf5ec0006032e60004e0800a1f0028348046080430f0277c8803c08037c901fec0805c08011d10014788082dde014008a080006b08001397e18310066dc54ec000c081cde7000e1c80140441340028080169f03ff3c80060f9bb80054081962b0004208084080005908003a10670f9004a17fd9404740813d33000874807c3d7b4400f8080058f017ee481b608f7601000058801008046250004088006080098523661c803e080044f046ea080f0080049d04b700802a03a13c002e5f3610001808004270911a080a81200900014080ed1f0000f8804c087ac390000308090,
  0x6fe7600012081c9d90006848038bd916c001607f9e0003022284000420801dc5000a5c809233920800480226b800160cd434003803091c000a08044db00c738812008003d719d298803e080159b14a9748018211a3c001c02247c006c080028708002cf01fa050026080035512a3f0802a5e7b940016080206306cf908026084aecd000064805e0800b9305bed880784d51b8009203d9b4037e080013300c848801c080074f0075c08096080067f3dc17c8042046e3000320872a2500002c803c0818d09001864807ebece380076403d34002447c4b400063255a800388d560800d608078ad0198e4801208002f52e50788038875e28002a08003b900580c80ae08090fd001f2881a408001990cddb0804c08002dd0056b8801e04185c00960552300012048fcc00720ab34800120805e730294b4805a08010850011d08044080019108004690091d9015a,
  0x8046f900268480460801b5500a8c0800e080071f00b00c801e08080db001bc8801008004435541788036375f5401500800e5919dbec80960800a7f028230801808010a3013fe0807408069710011a8806408169030000f080084608a0005a0801b590051ac8016080548f0003c0817407057804080814bd300121880740800653d99ae080d24caf2c001815152c006402516400560800c410088b8800411d750000808063c100040080240802197002e88803604e54400963b3e60000a080a397003b1c8048080374f001ee4801206d06800800800c110115a8802a080a001001d0c80060800d0f005458802a491704004e11304800c401b480008c080166f0061488010080078b065ce8800808000c108000e501e7290052062fac000808173c900011c805a0a11e9100001080400802965000b10801a0b00ec002808011d10151748050332b7c00a202faf8073e080229f00128c80361e79000010,
  0x8c0900046082c093000264806e0ba2c800063e734400220c23280096046e0c000608001e70d72808054d22a18001808002f955867880204e9418001c08000ef026970800e0430cc000a0803821018f00801a0800a81002d34800608048470011c0801808000970305f0803c16da5800de08000f1015d24820a070718017205ffc4040409c9f9300001480220801d7100094880560800a1300e164801202eee800160804a7d001a04801e2b99e00044682988000a678b64002408005a701c3d480fe080040901850080285062b00006080035f0ccfb480060f9858005408002690133508044029ed80076081e6370000b4800c103a6400989fd84c002e080043f9752e8805008004450223a8802801f9c8003c08000d317b650803c081212500043880080af285b0000088036080040f27aba480640800209033b4c803806364400fa0830dd90000908002,
  0xc500dc003e040970028c080032b0846d880b61b284c0060080162501598c80365f25a0001202c144001613e33000360810391001d1c803208000df0238008024c18e9800c60800aab1d656c803a08003470074b8805c0802e9703cb0080120238ac001c1ec534009c06de9c0024080ea110035ac80d40804d95002824803a08007bb3a63f8806e52ed2400d008002ef03adc480fe0800061be603082c208ee9c02b2080155f01d6b8803208007090104e4800c08f9e4003a29f3e8001409dd8bd0000108016080004908000590c1fd500e6080222b00246880340926f35000030803e08f164000405e98c001a080061700b63880580f86b8004409d94000b81f96b00026842b7c000aa2e0700066080059303219c813a04d1d0002a9f28c4005208003130f8da880f09f3d0803d4a6bbf002628b9c5c003c01d8ec0002,
  0xbfdb0001c0800b23021648805406bd300030245c700078080013d0477c081860a36ec032c08004b10038b4817410f36400307c4adc000c08000950800265031c4d0010022efc0084080b5ff00113480660440b8002c0250700048080025f0730a0800a08c94c001409e80400ac03cf54001e0800dc94a3f108074080078d0160288046080157d03dbb4800c02d03c003e394ac800060800dd509a154804c083859700048c81faa1d3d004b40808047000408817608ac4c008208003cb01edc880ce080f87b0039148072024358009a0248f4005a111ab0001208017d505814c800e08004450860308010080038b0f2490802001a5300006b804ec001608026ad0bfce8803090faf8001a0801183021efc80040801bd90343bc8068080079f01bdc4800615a4e0000408005fb00e2c880b6020534013008055390011ac806608000b5043800835a,
  0x80151103dce0806201f414008adde01800160bf004045608b0b0000ed244240006bc7de8006c2c30500028080013900cf6080681f745000060f78ac003c05aea4005e0800841037ef082580800fd9004620800208019a901b004809a08d4e25000048803208012b30ad19480a64622b800540801183032a3080028484ec000c081ab8100038c802408004cd0606ec803c0803bff000904800c08001332355dc80281165d4006608011c5001c808008294b9000540805dd3000568802209e788900000c803208195df0012e0808408010b101835881a411599003009874f0000403463800300f9a38001208001df0ac3ec801e02dc18005c0801f4911b9d0803c0808cdd0014c8803608095b100463480780802669000ed480f608000ad08000b50243b101c03215d0005030f710006408dd021000018800601fa1c000892218c00280802d65015c3c8026,
  0x8ac7cb00001c807608024fb00f01881aa0feb2c01620800cbb00c7e0800c0801fa5022698806208003b316421c802e1099c8008c04a1d0001608015970196a4804ab7b390001c197cb8005c08044a5002c2080120632ec00125d86a8006c0800bf5023e008060080ae8f0022c0815c0345e8013c080076101a85080ae1d055c000209315fd000010801e0804639010354812a080009d061c208084080139101fcf880263b3adc000c43a324001eb769f80030080421902832880480805323002a38803a081e29b000144814c047b9c00303cfd1c01d80ac68c0036080026bd40a0080d4083a7fb00011880a008008ad00c91880a242b9dc00aa91f480007e080010f08001b11c4da5000c4fd0e400180b7ca4001e06a300003a08011d700a50c802a0800053080042d0d07b90224080096b0da6f0817e0804ecd00d0a48060080e1610002948014099e683000014800407962c0012,
  0x80c659001494800e08164390009f88028080085d03eb08801409ab3f900001080660841a0b00029c801c086dde300006c8008082220b00060480300803fcd0019fc81380537dc00b8082308100009c806804894400840cf65c00e40800a57a91f5480b85d6dd4010408000ef08004d5017ec50042080062f0ed460814a080009704bb8c82200802aeb00bf3480b42ae6c4000808004fd007bd4801e080008b01ec58809605367400120800443008ff8800a16017c005007c97c00100800089384d8c801e080fcfb000198807439d4b0001c0804c67003ee880360803e110072b4808428d4fc004a01a470013008003b900b97080aa0800b9302251c806a17fad800500e3a380124080267b07a3a0802602776400180ad734003409107401e8086c8c015c080f4ed005dd480f4081a95700026480260800a9902b6c0801001cc2000de0800aed06390c804a0801e17000e508088080002508ebc0800e,
  0xac6d0004e0803857001c7c803a0528000020080224f03064080100826a85000360800623a51c015808c254027c5b0d84002e0800059080076d047c710012080129700d6d4809c08000970fb454809e0803209001508806c08001150d93a080a22a3464011408005d10b7d4c81aa080121d000e20809a103a1c0020bb19bc0028080007102c0c48084384054009c6760d40002080050b00abb88064036ab0007a08023530007f4801613b990003c7ba128008c080049d0de5208094807858002605026c006401f6bc00082d0d04000a08003c7008280803e7d1e3c003a0800b030592b0855208014b100558c803e07d99000300635b0000c090cab7000038808a080025900b39c803c0800cc76d782480160874ed30000c08020080004708000530f11010018366bf0004c080472f00ded8802408924670000f0803c08001b108003f500a759000c517da000380800ac10166108046,
  0x8086b30009b080b80803899019ec0806268cd5c037813d7c4008a13ecf80060022988006a23184c00680801e8f09549480460800101207a9880c20801f7b002b6c820408010850363148094081dc1b00017480421c5a5000380828135000ca0802e080010d1b957c802a1458f0001208004c100873c8078080137b00281480c20800ce5062d988024080067f1e0b90801c0800aa9332f88802008000c708001b7028ac9000a7117a4004809b88c0060ac1184005008019c7004294805e081b5bd000138807e080058f00444c801e0a7e20002c153b180076415014015804442c00fa0ed4c800f80800abd53e58880b20299dc00300bc94c001808000ef0daed48080080062f0b79448096080a0fd0002a880300806011029c68852c06a83000081f73e0000a01edd4002008005ab75728c80060804e95002ec0804c9065880060080004f0b85d8800c0800b3f9b7e708020,
  0x8008831077848062080017b014b1880520801ec701e54c80b40839e5f0004a48056080119b00700080ac082fac7000618836e08001e701dfd48036084a2ff0003e080fa08ec48f00002480bc080b63900b02c817e080508011608024cd003d04800a01add8000e080474b02cb3480061060d0001608454150000fc8042025aa0002c04c418002a02b90400b4019f24001e026f3000048f278800780d1e68002008000959892e880b8027f48000e08226b10011848042230f9800100800f472a76c8808a031d7c018c087cf7300014481220800c0b009e38811825522800440801a93209500805808107ef000690806808016690116808184089af39000018800c0800edb0292e081ee0809e2d000e14800c087d3400461627e000de080315d00d2fc80b40808dd9000c9c801a08002bd09e588807208c166300004c806a1bdc50005c0800a9f063bc880640bd510003c08314b70002588014,
  0x80c17b001644800e0800b290039b0804004f7100194491d28040c5a9b100278501400003022f4e00070080062f1827c0801e08002231c0944802a01b33000060800e5d003ce4800e0800a8b081ff8801608004c707bd448090080b7ef000144801e080049300d0808036080044f018d14801e0806b75000c48800830a7c8001608001df2108c4800262f3a8003a0802e39001d048014255c640006aa92d0007e0bc6cc006a08018ad0018608014080277f01ecf8804e25a924000608012bf002150803c080036d007ef8805a083560500065c80240800de50035fc846e4000002ce2eb6c05a080d015005d648028080f8b3002784813426f0e4012c0310cc020a08004fd075778804608016f70050c48018080fc59000b6480028731d8002816ea6800801195d800100800683135f18801a0804c4b005a64803460c27c00480800a856a21d48036b3c820002a05d3540048,
  0x800e2700376081801dbde0006608004bd044bf4800a081e91100018080360802dd303603c8110080041b010ff480ac0390fc013e081605b001c20800202e27c008808a803b0000548068080032b00536c803c0801591018fdc812c08006230034dc8088080033503471c8020080055d1624fc800a0806c2b001f68810e08019db08a0fc8002087c513000128819c0d1cd00210090a399000030807408000ef18d928805a64285c001e96ea280034080000b08009ef15b6710014543698000471d0600014082b85300047880be080018505223c8008080008b080033d0966c501ba0802dc50054488030062d48004208001a308001af06f2c500a4ab15740280390c3c001a056fd8001e0804459002344802e0803d2106060080da0807fb5000544800607bf4000161878240018024714001408065a10003748006080366b0054b0801608039af0708fc800664a9580038019fa8005a17c1ac0096057838002e,
  0x12fe8002920800dfd016074802c08001250198dc800c080095f0667ac801e1ef770002e03fffc005a17d36000fc08008f50e821880740815869000bc080fc072e480234041f200094212538012e08017f30057f48046080028d0ac230801e05631c00382e043c001e100e2800340800043080004fbbd101001eabb004000c025614002c080429701fabc8060080dea70029d4803c095c74000a09487800b408662f9000060804a080510b00d75c82e6080031d4b5dc080900206a00014724ee8000608026590d26f4803a08028db017c58807a08000e332b4148004080321500948c80cc084ca1b00006c805a08030a90508b080840801a4d01e3488474080014b08001fd02184100020c2f140060845d04000a0947e8002c04a21000303845f0001204835c00060800c9d00fb8080040a4e38000e08004496641148030080215f10115c8036080de3d0001108018,
  0x800e59008a5880361537ac001ea74e20003c0bf2180004054de00008080004f04187080ae0800fd3000ff48042080033b047590801208025ab0c1724800a080063dd0597880245fac9000120804ccd00480c80020a46bc9000008807c08015670912f0800c0ce478002c019ea000184aa6700034081ef290000788048080026b03a5a8803805619800400a15c8003c0328b0001e08049d300243c80120a98300002c1796c00280801cf90365f480b408d7441000054817a080006508000ef025bc1006211680c005e10ca40001e08003cb00498c80c80491bc04ae02f9b800cc044580006c080008308004e106e5f9000c4d601000120ad18400129d3a2800620800fe9002bb480240800935019814800a08011c3005a1880a808014b704ecd880140d8530001209729f7000014801201cc48005e08199130001ec803e08012b5015470801c0800581570ca880bc,
  0x9c818800ba0843ef500004c8006089a481000088803c0800f0700815080be025824000e3b0bd8007c08002b33b5800803009c360006208151c30031dc801e08124cf001ee0804008003c71c89608146142c0c005ecd29a8008c080004f08002a5064f4100b408000c708001a5135d290052080941300d5548018080c6eb00204c80c0345774005c0bf12af000004835a025aa8009a02f1b4000608065f30002588044080006d082d90800605b15400c4080094d37b1bc80bc0801f4b0007348036080016702ba78807e080227f137d948036085ed8300011080102f92b000380201a0001e045e8c002e79ef78003008023950b656880f608017630020ac802408087c5001f2c803008005db00fd2c803c08027b9000b348032080476f00ab8880460800db707f4dc800608088670019208042080625100137480cc06f17400b408020e700147c872e0802d89042e8080240804973021c38801e0800a3d00eb1c80b80801e8f155d848002,
  0x9ea61000280349e0006c0800305141318800208002cf00814c809008015c50027ac8006080062f009088804604a5ec001e08006a13bdb70810e080213507c1dc801e0802bfd005b68803650bd34001a02384800280800bb71236a88084080179510230081321d681404c45e77f40028063b1c006e331b6800288a31c8002ad23ffc00140242d400160307b002e2080349108a8f480d2535728000289ec04004608035ef00b3e880200815997000218800a08007c30065ac80080cb4625000004802401af0c002a08071ef00057880123c3874002a254680002808000ad0cdf508032080016f2fef7c8022080666100229880440e8c00012408018c705d0188294081af53000e70809c08004450070f8804a0d44ec004083f0dc01860801afb0038e8806008bba80026080120d04cc2480300918ac001236023800100239280080,
  0x800071082830800e080229f000674800419917c006c0487ec00c20800e174142f0807e080903b002e54800c080006b0358dc805a42608800100820d11000a3880aa0808281004ebc802a0800b234b78a0800a08004e121d5cc80a8084e9f7000174800208089450003e881441b5a100004069af8001e08000ad08001cf03318d006838d49400b202f5f8015ca85dc00410080101f0195e0800408005a793df98804e820d34003e0801741086800806a075f0c013208de3850000488060087279700007880203aca38005a09b98400580809f7d000924804e0800a7f0875b880500800985089d3880d808022390011c880402c8ba8001a080038f021c0480540c0da430000048048dac4ec016008059ed029c1c8008094466d0000148462081627d0001e8803ac529d4000e080172700b2b8808a612cdc000c1d6b94005808015b50055a48026080051504894080a8d5079000be12f9540002,
  0x4ee58000a44c6b58002e2138c4003e0801f1b000f20802e2b9f5c005a0801609001230802c0800f4d00ef188012080052901efdc806c080062300794c802808026dd036654803c0805567011484801e088e565000048800c08091990023a08012080075700ec4c800608046cf00075080ae080392300b994801e07903801101443f801b60809a0f00065c83060847b8d00008081865ff2fc001c08002ab0de3b480362ec050001a08003ad01093c800408006076b859c801a08029e90037a0806c080a65d002278802e08003d100e4e4803640ddc000900814435002a608006080006d0213fc80a208000f121c870804e2baf4c000c08167b3000d5c80080801051014bb4801e0811135000130805a08002dd014144801008825770000fc801e08507d30000c0808a08011270030e4865c0818e330001cc8070080030101be34800c0802a9d002fdc8060080107342cf8480300800829011e1480c208001750174c8801e9901fc000c023c2c000a,
  0x47d1000280801319012c008054081758d00031880080809d9f00a588804e9d6124027409553ef00000c814a1cfbf0000e2c0854002a0807d53001e408010080002f1453208014076d6800480802267003218801c0803e870447f08002164d34000c0800a85031a2c800a08000a302298080622b6f34002468ac64002808379d5000714801a08018ad000cb080280801091021120804418f778032202ee6c013408029ed0aa4a4804608004ff00a02081d408034c9017e08801826b66800f00584880068081ba2500054880060800f2900250480420802f45003a4880280208c8000e08f8279000044802408004270800557008ffd001e22c478009a04b45c009e0801b4f04aa0880340824151000900803c03e568002c238c9000540800f0d23bf58801008007b500463880360805fe7012a748128080026b02a9bc81080807f33017324831618201000620490fc000c05ed2c030a,
  0x8014b7005ff8802a08004550094ac80a208010e71909d0807e0956e9900001c807ea4abf800a602907c004405d2d4003408052270017ac81760838507000430807808085f90005e0802208021f5122a2480020d51880028080217d0017e880aa02f65c004e080092b21a6b880c401da90001e08002bd1a5d3481bc0801583006204816e038100002c0803b450008f8802808005d10035b88014080010f01de90801608000b5cce9948030080de3b00018c80320295c002ca08011ab1404dc80480814f57000d3c801002fb5c001e08000490800053065f41004415bd98002a0325b400be080060d920478805a08b9e5500003c800c23a18c0012080083f006a6880680803bff0087b88012c4636c00460828ca50005e8803c08012b500d0808008080007109e57080b808001a51b9000803c080079d00a428800e082c0c00180801a3f002eb4815445c36c0062093c100352569d0c0048091bc630000248026,
  0x80024b27b844807e0804e9500106880260c654df00000480a2089aa390000c880160a15bf300000c80140801b2f118d9c800644a4780004061890001a107c0c00de08002e38f9a808004364c080014021c7002580287e0014a0801645000d1c80640800ce3601d1c806208001b10fae80801e080025f03148c800a080088323d450801215f234004e09014a700003080200352f000b2080445301509c807a080061f003958804e54e39c01a4038ccc0144746d2c00a608001df0485a0800cb11cc800360800a570554648012100e1800060805639011d0c8068080144d04f5d48094080074b11745c80de0802a970019f8815208021b30a641482ce08003a101f458809c1131c0004e080142f001bfc802608000e90a1f68807c080001fc526e080184b5070000208000ef083b6c804e0800c89007430808408000c7352e38809a080227f070b24802c08000fb44543c801e3740c0001011bc20002c,
  0x8009050f8024801208006110061a8803608119e90041bc804208028df00606882bc08009d9160620800e0800469004e648018080071f017ca480ac845f94013802ebcc00c634ecc0008a6be53c02cc21948400400800059080009dc099e500025af730001e02371c0022080015108003e5015b71010e08003df01ef0c802c1f1c44007e084877b0002e0801c035b68014014fe48001618495c00a409c3d4d00001c80363639c800a61991940020080002b2383cc80582b54d4000c08000253ceed480aa080034704b0a0800c1ad748009408000471519e0811011d800000a28cca400320801241110038815412576000500800cb5004640802a08008e901a4ec803673f580006a0800d3f0013bc80900833e5d0000cc83b6080028701172080060804369008fbc800a0306000024080018d059628802c01bbe00040080013d00f660800c080002f04d32880b408006d90a8de0837e,
  0x301700018735380003608533530002a480161a8f98003608043c70105e480024abc58003a0813f6d0002f481aa080092f01a8508108080028123fd6081a0128e6002c20846f2100003c801809a89c004e08002a10deb1081ac14ff7800460800acf5ccc7c805047a02c000a0800e75007788805c0800e2f0ae7c0802406f44800288fef38005cced3d000a2195e2c000c08390890000f48030029bac005208002e7008c708030080002f08000670557710024079f0800500ab83e9000008801e0800ed12a599c80520800f31005d4880124459ec00e0b0f8540058cb442c007a0809f53000ee0803c64b2180232080489b02dc24810804e7a403600802fab011a8480205f7604004009ba9d500000c801e08069430005e8804208001b703630c803808000670faec4804e0801fe702c82880780800f29068458805208c334006608001f73d0de8802a0800175080028d074a0d0044,
  0x47cf2c007e4d3dc800541af560008808007d30413d080189a47600042080ba25000abc80661875900116080299b0072f484f8ce00a4001208000290798d08034082b0e10000788066080121f00801c804e080006b0738c0808408b09800de026154007e08004d50ceb80800cae82c8008408017a5000c608014055fd8003008052db012148800c080f99d0001c0804602ceec0006275538004a080263500263c805e0800c950a4dd8800c084a94b0003c080540800821002358801a08000d309c37480360e55f801680920a802a60810a7b001eac832a08032b301ffa880700362e800300363480012080d7cb00279c80960321180078080be790016f8801208276170003e480608949e400080801ca3019544812008687af0001cc804e053be800160800115080029302583d002608008f53991408070080d141005fa08054165798005608006a30088cc805e7332900050,
  0x8f693c002a080ab89000de880162f8fa401f2071a4800e0af5f8802bc085bbe30000308012083767f00009c80081fc354002a8508e8000c6799d000120c92b330000048006080006d0a52c0801e0748f4000a0803ee1009930805a08008e105565c800208003a100921881740805567000610823208000ad08000c56b210540ea3cfb28001401a150004815266000222771c4004a20fb18003612b89c00ee080e6110003c083240874980006022b3c00264348a000280323d0005a1982c4007808002230074ac80d42b258c001c0800b650171fc803c0809c970006b4802407d8ec0026310fc0001c08002c58c9e98800e02611c00544aee140022080574d002700800608000c5045e04813a03788000640800025081828807e08016d900363c801a0800061262508805a061534004608198e5001878803208036370011548030,
  0x8009fd02a2b88036124ca4007a080bc3300044880760811d65000204801208ec38005c0b2f00023a085ff710001c483a211223800240800049080017f302b01001608001b108002f9011e2d004843b2340008080062b01999c801c08831550000fc800c0259a40032080045d00a78080760801445003744825a080c8ef003b6080cc0506f8004c0800445080061f0078f100661002c2f001ca4801e0801145003f78802ac7b6b400240801e71002634804447909c006a438150009641745c00140800529480d7c804c0800a57082a648030080b663000ffc801a1932b00054bb94d8002408008dd0029c0803a31c7dc002a08036050376f8801204407c00260800eb10022d88046080003b080006b13f3bd002ac67728001e080ac0900b8bc804208022db002dd8802a32634c004e1d1e2801e60804c6701de14807e054150009608000c1015504809618d69800325f182400de07e6380006,
  0x57303800a211e2d400b8032d9c003803a91c001c05ed7c003c080051700e4e4802a08003fb09f060802008001a500eb60800c080269f002f6880640800f5b4b828080504a94a00042080075516c27cc004020f7c002c08001d3010f0c8016081f907000a50808a17382c00c004dd3c001408000b3080028701b47d003c080160f0b24bc8198daff44026e08001994f0a1082b41d1e98001e080802300025c8052080161906541880ae0b268c003cd2894c006e055388001e08005bf29d194803404f3bc0036080049d230b98800609d4f4004e2069a0000604a304004a080060d3e5f408022080087102e77c804808063b3001df48014089eb400b8158964008405de1c015208004a3019508802408000e31ce0e0801008004c124c0c0802c0802c81000bd8803a0801c1300293480e60803379007a78806a08000e301cc7480200800b890064dc804e02b3480028,
  0x80220302f7a0818608072d700268c802e6625f8004223a8ac000c093a2c001a510718000c207790001e08006df004a24804e12fa5800f4080894d00081081320c434400aa083425500012883163ff9cc02720803dcf0041d8803a04655400aa01c400003405bea800560805117003aac8046082cb010001e0801808257b300009080080804ee9002c20801621b55c009e08000fb105238802a02e19c000a0800f430035d0801a080af99001bbc8030080086903218c80480fe98400b408145e7000e74805a080119b3c8c50804608004cf00828c801208018c7077ee0805a080038f08003df003f3d00984eeecc000a01add800a4088791700002081f2080df99003eb4822c0804115008cc480180802fdd004cbc80120296d0001471e558002a081acdd0004ac804e080037103f188806c080444b0043a080462503bc0020a8cd840028030bc4004e5887080410,
  0x81c44500139880480805f9900034880660c9d4402ae0e8f700010097cb0000e03412400361d7f98009c41cdd000427e6df40078080074f0144a480f60800277006e5082a008002810069b0815a20193c003c0807b8b007164801e08112ed00010880d81078980024080c09b003930803008069bb0014d0801a08080ab00421c805402185c008e337458003c0801e95002b20823401c0f8000808018df0040188028a961e80032bcfe9c00461b47b8002609b2a55000014806c080035500ba6480d6080131900ad888012080138729133c804a1bfca003c008002ef3363208276080041b3a3e048022080077300b850802c085a3fd0000b88028b3f3e80026080e7670024f4801608002b30521d0802a18b934005a0c2d780018081d201000af8802a0eac5400080aac8c0070080c63500021c801203f3f0003808000e504d5408042080e25b00206c804e,
  0x360d0028611414400a20d76a0001a461294001602e2c000080800761021550802a27c52c0064960e4c003c0801741000bf4800e080ce99000b008040541f80008c08021730025d8800cabe87003ca40374c006c63d194000e0801a4d01d078806008022a3071d08801e090874002e86f8b0001a0df5d40022080edf50030788018080e4cd003c4880240810ec1001380801e03222c000e01a6c800d2dab2ac02525a99e0000a08010c11e2d0c800c13848c002408003a93ccbac808c4e235c0112080011509d410803803a840007206508400400d9cd4002a080038b080045d00dae900140800bf523a6e08018080a59d0002508004d6f7e800380713380054080406700083080fa0803d730009848162081ef0d0001c8802408000ef04ee10800c082b54100016880480800943a1ff288020082e259000098808a04f00c00a6,
  0x7839c8002408000c1b46e008082080361102be6c84046aceac0004084529900009c8008080010708001fd03f675000c01b02c000c1f4ddc0018082dafd0006dc80400800f070282cc813e08002cf054d80821e0296fc020e081b22d0005e8800e282b54003a0804c15000f7880440803577004e50805e06566400140bf26c004e0802c3903d4508004081dd6100073880060c420c002a020f8800660800359030dbc804a08007d343ee68804808005fb00e5d880d60a1e2c001208000e500fa98805c0800859040bb0804608002c517f16c81b209f8c0000614b11401d4092b0400dc084984008a7b0fc0010206cf6c01da0803cb50005e880c6071124004e01cce00020080143301ee608184080010d46baf88002cd26ac00160202f8003e0808225001064801008173d70001a480500ad9bc00120fef780060088dc800241443800108,
  0x80226303d464800c5b623c005c10a23c02ce03f7e00168c1c2f003c202bd8400240800dcd007364802a333d90001e5453fc00100d722c002a0802813000780807a0822e1300016c8052173a780074b45000000410c968003008008a515e8c880080805e13001388800a08006f181ad1c801e0832acb000168806808004431622788004080011b0d22a0804a0cd88c002401f0640016a9ea98005408707e300009080f61d865c00fe08040df00c9f880ee06d224020418128401be31b158011e087af4500012c8014057a6c00483273bc009c2bc054002ab58a88001e1817bc0034080549d02793c807e01b3a8001a080e02d000afc80d6080113913efa8800280c7bc0094041dcc005c0e188400940bd06c006648a8f0003c0800f4f0241f8802608074b9005d948040065bec0002,
  0x824f7f000fd880083741080048080890b007a68801806fa48005a2ab4f4002a080671f00a4b080280804625003de0804a1ef944013008016f703789c813808001cf00ae9c801808376610000e480120801c81000978801a080dc610001b4800608035dd019298801851dc280060080158f001a388006080002f284114801cd18bcc008cc5b6640010277fbc008608010870108d0809a0556d401d6080a70f00cc50818c0737d8041408023b1040af0808e087b4c9000054806208016090fc3108012503e1c00160b56e000300802e33000b4080500800295106c60803008002a1053140800407678800263a2b54000c08025ab0b5fb480305fc864001e0933bdd000028805205daa40006426df800480fe628001e03eb5c000c08004bd0f26f4800c207504007e080247d001b30803268a4fc000a01aec800264c0574014208006a1039af8801e,
  0x93c40003c08021e501c358801608005511344fc801a034738009008012df03ae28802e08005ab0131dc80e608016d3012ca0806402bbd801ee080480700b354828608010fd01b5d08048080155f0037e080600800313010ce08014197e28000a052704004a706cd0020a08cea1700001c8072080161907a498822615f834002a08000ad029ec8802a0801b2303b25c803214e780002e08009ef0062f4800608f1f5d00004880800800d850056c8802808002334f3fc8806208007cd0506a480160813ee5000af8800cd31dc0002c0800ac101140880187b7bc8000630296c005208c930d00007880a21f01f400a808000e5253f8c832a0800283102de0806c0802c0f0134b88014080011500ec608036082e6ff00009480780bc29c013c57ec9401887862d4028c080006b12d74c801a3bb150001e055b64005a080079d02bb8080060800599005eac800a08000df0b59e08042801f9c00ea,
  0x18479800648ae220007e08008dd083bbc800e79cb6800100827c070009d88036080c97d0001d4802c08007790d2de480b82f49e400260257d8003a08003a90ed6b48072478c50002a080aa6b00051c803805c15c001608015672b33e0807808039a1042b70811631a11400940de3cc002c11890c002e0273d800360803f0b0004448044247f3400640809557003cb480664eed6000080800e7d01fe50834208007f723ceb484361af16000241fdc8800140ebe70002a028d0c0018280214001e049310008808009c7002760800c08d10d7000018806e08023d5005174800a08153910003788030038b08000c08013430f31e080620d5d54000408016b50222fc80e0057704008e126d08003608023dd002cf48042195e88000208011fb002fb480f0096cced00001c803c07f03400060fd1e0003471d978005c,
  0x800acf00e5b080fe08008711941f4812608018d10556e881360229a40174081fa6b00074480781870a400180804bcb0016d48026080222b000808800c08102fd000710801c0e9478001423ccf000348694480012080368f0004a480260800c6103e82880482edff8044808000c738cce880980832e7f0003e88004080356f04b90080262180ec00160b36b800300801741008838804222f6740032080361100a940802e0800b8d00ef948080244e7c011a1c7e7003bacad6bc000c23e63c000a08005bf238c50803c2b7d48002c0892e3300004080280808f71000930801a080058103fd54805a684278001c0803071002190800e080efad000cac801c1988f400180803b2300bd548168080383501e87c803c08003f10071dc80aa14bc1000400800c0b500f10800608011c5014ff48012080062f04da0080424d10e4005c080c1330006a482e208447a70001008114080221b0009988078,
  0x80005908000650726010036ad73cc001a0800089080009516daa1009a0594cc007e08015170e6910801e0883ec0098080108700787c81380849f810000f4801c0800a3900719480780804813018f54807e4fca700144080015d04d6288024073c20003c0606d8000c08008333996308014080050900b5b8808e08003770181a4802003b374005a0821de70006f8801884777800225efaac000c7ba95c00560262a000345026f80038198808004c236f70001808003b3005f4080b6081505f0000dc81a4080025701ea3c80f0080003d08000b5094f0d43ac0800161080036d00fd5d004a01e2c0003c080136d0194088022080016f080050900db6d001810866c005c0808189004ad4815002cfec0018080d1ff0003f480886dad6c000e0800dbd0039a080044fc1b800181dd318000c080011908fa30801808000bf422220803c08000ef0332588098626f3800220bcbd400260800c11002488801c,
  0x80035b00993c8012089155b0000f0801408001670199d880301b9598000a8848a400ccd146fc003008066970003848002020168001e16453c00480802405003d64804217a81800ee0801ae30075cc85de0800623808450814a08007bb014e4c8016083f8a70002108030be7a30000c08113dd0008b8805635725c000c024464005e0800859002e08806c02c7c0008a0b00f4000e08019a300395080300822cc90003b080765e5dbc000212dc4000a6081447f00054c8006537a38002c08001f7017e70803c58cce800220809d01000ffc8048250464004e0fc0d800240800251043920801a6f2e34019e295a50014408002c505c61884380800af103bcd880601000a85003058800463561000780802441001140800c53bd88002cdd04b00022043df40032080586d00e9c8801008015c1002028801ebdb6ac000c01b2c4005a,
  0x2c30000108857e0006e091a82700001c80341609a4005408012230ecc94800e115ad800186d8a48008a080683f00076c80769d0d5801a0d2ee5800fa0a5f0d300000c83440800bdd00166c82340801ec50740fc80b20800139025e6080620800f7f01177480360409f0002e0558fc0002085058d0000d0800c08760c30000f88018080a379007ec8803608008290b9f5c800a024138004e0809b6f0004ec805401b4bc001a080002f04c130805208072670020ac807a0c9cb8000adb66e4007e08004a31fadd880660d7664006c2eb24c00780801d870016bc8276183be8029c0805c2f00029083fc08003fb36b098800a0801565001fd4802a0800013080016176f8910018664020001408631e70001a880940b46f00050082308d00011080060802fab01cdd480360800565019a6880241b57d000100809cbb00a5308018080010d02aa20801a08003b900683c80100805fbd000654800c,
  0x9ffb38000a3617dc00740968a0700002c801e02e990005e0904ec001803102c003c79eaa4001e1035f00060080ab4d007ef0829004c1900202080024101308c807a05bec80252075b7400220805179026550800c08000b5239718804408000474acdd0806408d048000201cafc006408044f900038480180a4694700000c80082b06dc008e01c74000140801c1900b758803a05a06c0098083ce2700010c8060080401b0037dc80ac094974018e08029e30c72408052040d640128034d8400ac0800da3001cd4816804266c02c40804fa5015a8c803c087ebd10000cc80240800c910024e4805a081539b0009a880c8025258003659cf74003608029050013c0801e02032c00282191140008080020b01dd4480843a364c00100802db30774e4801a0803ae1004aa8800608077e100256c804e080011b080013701f0a1002a8676bc0066,
  0x174a0c00c407d6c4004808008f90ee584808a02f5200014083326f0007b8803c0806037019840804c03370800140808edb000d00802214f43c0072080289f01861880020888f0100013480280806efb01c62c801e12aa28000e0801f1b002c1486f405a42c0056053a6800880800ac18a775880a408007eb06c4c0802e0800e750232bc8014030e44006c21d91c001808249d100010c803008000b3021a84800c25b34c000a08d06e5000048801e254a24001e03fa50007e11715c001e059d78005c5c8dc000ee0806857003a2c803808530c006a050460009003168001f40990f8011e08051d30031ec82d208171310002988070080064d0040c88024080b9d10020d0801208002c50ad604800e0a05d00030023b9000e41031180090080009507c8b8803a155ff400120803b03002790805c05f258008404a1700024,
  0xd19a90000c061f38000e33d124001803e0cc00fa0e9718001406d550004809270fd00002080a62d2db400bc083c1c900007480beb606a0020c0800e7d23c0c881b6080035b01a7d480a808374b30000c4818c08016e50009dc8024735ba4028c0805c33004ee4802609d738001c02f4f00042080246b005d54800e08001b705605080280bbfe0002a13752c001e22c1d0004499cf080040080062b024d088030022d58003e1a3c6c0066b6f56000120cc9e4900000481180801a2f001f5c801e1153b0045e08040250097f48004080042d01b21c8036080078b0fd5608006080b46500162c802407eedc0030978e0400020800095027e48800c9b1230001e08055630132ec80241f744c008e08023450bd3308086080787900023c807e0804c2d000fc8800a087d4b300003c800e080057739e9d8804cd0a8e0011683cdac0054,
  0x380430004e58bf9c002c6a885c0036081a3b100121080420800a81190e148006020f80003608a0be300004c804e08d782700008880240860917000130807c08004a300481885c40800b9b5cc25080667f9a7c007a06fd90001e37c5dc002e080041b013098804208063f500ee2c803cbad2fc00420800d69002148803c50cb200026040a6c005a080dae9000260800c08002c54bcff8802a06b9d400125796d0004008145c9000150801a0814e0d000334804808026350039a4800c05d6a400b4081dc5100022c80c4081b893000294802a0800f6b0027f0810204ceb4009ec1ea700190081263b000e70848c080c81d007f688042081a2c003804ee54000605dd18003606adcc00460450c000440800067079d48803c0b4ac0006a169adc004a02b178001008002950589c8802a02baac008608008c395b2c880466b6bbc004e,
  0x90b4000800df34000700801c19043aa080a206807c022a0285b800ca1cfe6c02d8080195b001e5c8034408d14000e0802e3f000880802401cc78005a2743cc004e6490e8001e8b9a74002e0ba6f0000eadf864005202fdf0004e0800655002ebc8002080006b08000c50338b100b80809ef5000d80802c0805c6f0008088130080bd41003288815208000e902dbcc81ba08003fd069630806c23e4e8001408a6b000f0143e300064698958001e0cbfac00480806d2500042c804e07f260000208004550060c480160800b1b010a1080140723880046087788d00006c802404a0c4000e0801fbb004318843213e904020e085419f0000a88006082a1970000b4803e10efb0000c081fa030009b880424f9e1c01061cc158000807569800dc08089b3013560803c044ef800cc0d2810001eaaffac0012,
  0x8000b52d20e480580808ab300453c801a0800c83006880804c08009f7015b58808a021864002c080153d0f03bc808a08002f507154880280800083026c28809608006a30024cc819ac0690805f808006d9093a38807e0807cd500057c80244bde6c000803f3ac002a0803541000be0800a080024bb306dc8036952620001a1737ac002202a9a8006008002094a18e88012080028102d1d480322aece0000604e0c4004608001c90094c880260905d4900001c804608002d702a9308038080002532c00080280316b0003805aa400046042b04004408001df007da4800a081a64b000138809e08185cb0007e4803c08034af0055dc8118082c5130001a48116a42b98008e080015d010b6c818808001af30dce4801208001d3033dd880fa8ebffc000c468e4c00301856dc00183eadbc000808009f700568c807608000b39b3ca080860d1bac009a0800191080025f02ee610014082e0ed000218807c,
  0x5cc5000b4209df800dc5a969006a80800af30044a0800203ad54003005ac0400360801d5d00601080640c2c5800140894271000020803ab952e4000840dca4005a0a829e9000008802208e88c10000248042080085150b5608072083eba30001d4801e08095bd00084080020801391001abc801819520c001008004e101a49c80180801b5901ca64802c080052f04f6548028095afc002007ab2400461a3508000e424fe4000c0803aa9003d7c8034081eb3900110480b66ed740026208000ef9af8b4853a0800c730739f8806008000ef019bd880920317bc00060800a63010b08804e01e9d4007e041900008a0e9c6c002e2edcd0000c0809f91000ac8802c0800a31013120802408003c7516b98805e080258100a77c80181587e4000c01b77400a2081f4ef000750801aae40e4005a0802f4d02bcb8804008000490d6ae8801e0806737000e648044,
  0x5418c01165a187000a6039e4c000e08002ef00590880462ea0dc01e2080052f0eeef882700800f67020f68802808090c5002e0880540801c810033c0802408c8bcd0000488008411898001c0801fd30375f08090080210d01e57080360841bc004a504a900042054df40060080010d0176d4803c08007e100515c80060800841007aa8803408000df034e60806c0800ae51530d880660b7eac0062899ab800ea238d24008a080004f04b1d081fc0800e7d5729e880c008000490a07e8c0965034b401d4080003b03e544828eb3bd580024080023b0da5208062029fec0024945e54005a0800fd947be20802408002dd0a9df8801e05493400720807027001708800a08001af17f79c8006aacb98004e025eb4005a080015b00a428801408001bb076760801008001df2d9180809602add400e09e029c00064b81e800188d4dc800100800dab0060788014,
  0x8000c7020694801e08001df009f3080660805e3900198c80080801e490bf9fc802a080003b15de2080160800061236cf480060829f33000798801e080111505ad8c80060801307039060801e7c8b64004e086e5390001f8800c08005037ed050802432101801a4080041900f1e080360801f49000bac806e08001d3075a1882860800dc907722c841a0435a801b8080f5210001b8800a0802875039e7c8020907ffc00061ece4800180804a81026e18801650e014000e0836b0b0002b080c47b049800ea0801d1b1c31f48036080011900e1188074936b20001099288000549810d800060800841453a8c800837789c004e025760002a0802011001e4c80960812acd00022080665f15140010204c0c000e08014450119c880120802ae300073c80420801fe107efd0803408088d3000e88806e082e417000a3c8072081091b00047880a8080028108002a500e00902a07e29380004389c7000662cd86400b4,
  0x8000d313e90c807408011ef055c248046080014b04ec90801217edc4003e062c90005873fbc0002008000c5055880800402a8b8002c08007c3008920800c051f28003008068d1012e3880a002d5e80042080c4990002dc806661ee28000e03dc4c005e0801a1100a5c080cc061ea800f80800b0353874881ea080022d13914c806c080011568a504814a0801edd026e6884d4205b90000e0618c4001042891c002c8d586c000c0595240030643a6c001008003770092648012081858100048080300e0e200002080be6f00023c802408a73bd00004c80060807e91006178805e08021f100d644800e0af150000cdb524800280800527005f5880244a934000fe029fd401f8080ef9f0003c484200806e1500285483122fd7d000041d69b8004e462c6c00140812e1b000ea4802401ba7c001e08001990454a080060845d6d0000bc8004,
  0x3f2b4000c0800fd9011354802e035130000608008ad141cb4801870da5402580800529006804824808006f10f1a0c8012080023b07a5d0803c086c18000c0801079033c4080640800419003af8800c081f2710011a08012080052f00a32c8078c54b4c00120800397013f38807201be4c00180805b2b00dfec80326d0cd001380373c001fc0d71a800240291000086080128f260894800608040310189088082463c2c001258254000f6080075500de24803608048e500e2c8804408005290321e080300411800054196328001c5f65e00026059a8c002210f8f0000c080023b0d0b48802408004c7281c7080185eae8000260592ac00b41b805c01e608000d36670008160080001f41424081a629ee6403ac080002b08002690fd285001e03fba0000c6a5e58001a2d2404004808011a702929c801008013af1b0c54805a080095f00cbd08096,
  0x810f1b0000e480200420c4003c080a8fd00b17c8024703b7c003603992000960379b400821000011511bf0806c08094130001c8801a081d8af0000bc80ac357e4c00c2081f5dd0000b8835a081b0310001c4801008004a3072c0c80b60801693014b18806c39a63002dc8d97580034080059f044550807a08069290033648012159e98003a080463300ec7c800c08008db05e11c8006148aa000780819f7b000bd0800608044db00aaac805a08013812727f080061109f40002080a673006b2080460801d75000f248030348d5c004a0800e2f001660816c08000df08001cd0a03c9007e08008e92ed82c80c60eac0000b6126fac023a0bafa000b2170bd4001408053fb002e64801211ee50000429041800120edb4c003898f884000a08000b5a5054080680801fff013a50802e08001df0118bc809218ae1000ee025fa402a8080224f003614800c0802285007d448024,
  0x949b800ee08002d72600ac8072080089b00cb28813a088dc1700004c823a0800133193280825203731c002e0800595a14180805a1f72bc009c747c84002608002770217b8803008001a500ee48801c756d5000200c1cf000f40525d80018080103f02359880a20800a6f003e948026080aa39000788805e08010f3003ccc8080080214f000dac803c0a643c00480bdc8c017405566c00180cd73ef0000048016080082100384080322712bc00700801da50081cc8062028348002808014e3067db8801408007615f71c08028080007f03ec10801e0e3f940036080008b08000e305b81902103fa1b805b4033bc000120802d070541b48016080052900dd70803eb5b68c0046080003d105468802408000c708001332756a1000e0800dd5047e9c805a034eb0006a0800b9b181e9c805a277e7800440812af900074080480d8d10001609b24e900000c80240a3c6f900000c8014045ebc0004,
  0x1f0f800cc0351c002120800a936e810c800608098f500211080120803edb00158c80480aefa4005e049da0007244742c002604b730002223df9c0018080b98300072c800208001150269f8800a07865400660d942800c631f34400a20800445104cb88066455544013a0801c45002a88800610000c11ab03480400825c4b00020480c808003dfd0269482bc08013070e187c8252080467f000b70801a08005570214fc8006080143b0020b08022080b5fd002784804a080556f00f33880780815cad000388804e0d2a3c00780f373c00480800c9d144974801e080f863000bf08058080042d086c40802a0802921004d04800608001c90a39e0804a0807c3700d004802e0dbb70004ad1434c00109e11bc004a08080bd000908801c85bab0004a4e54d400288d29dc005608001910e6320804e0f1d5c00520565e001b808003b3004150803408002651c54388050,
  0x86d49900002c8040a20b4c00ba0800409003d808032080067900a1e48048393104008a081e887000098804606c0240036080008908002e701b4810078080033b25f950810a083a8f100054480b808002f503e22c8044080326f02402c8468967ba400244e7f7c001c08007ed09fe048006088b5e5000048801e0800c410cedfc80360a5d80004e0807c0700c6fc80201abf0c002e02f5380036080ee6700042c805005ef54006c0800257b0557c801c02fb44009008003d72c24f4808a0808341000438811c0802bcd0013c080d00800ffd218520807408046a900cbc88028086f8c30000d8806e08067e50092e480a0080fdc90004a4802009a00e9000014803070e4e40042035c18003a08001c10885b48102100035f4ae2f0814c0bdcf802ce080017b14a83480140804751000d84802805c9f4002a11e53000425c5b9c003808000b308002cf09d75d00060531b000f00480d0002808005db23cd008054,
  0x8009490bfa6c801a021860002e0800b3f00336c806e341218000436b2e000201a1ee0002a0ee4cc000608000fb1ade00806a1f47b400560800049080024b0c698100f4080010da1f7a881fe08147830009b48024269d3c00a4548f2c00122e8698006a0398f4000e1aa90800e4155810001641556c00bc080051b4d03148036184c60008804a1f000320420a4003602054002c4308678001208002950df1748064080221b0347c4805008325df00049c804608001a31a23e0800801bf70005e962034000c0800287005b8c80148c975c007e0d3d3800587a9f28007a0808c5d00196480400803fbf0165fc815e22f468027a0834bd700006c80b4080102100c234804a3aa488008408008e94cffc0804608018b900db6c80084bc614003008004cd043db4801c087e6f500006c8078440c04000608034910025b0800e,
  0x8000ef054894812e483b38004e080127910e7e480c6023bd0000a02a4d4002417dfb40042080085f08bdd0801288ccec00326c5e48002208132d900071480060802203001d5881ec087b4000f20808663006c8c803c08011d100223480160800ddb32d768808a29781c000c2ef9a4001408306c004e084ae8008215935403d23aa8e0002c0304d8002808009fd00862880c2b1383c002a0cfee000040974e8002c08c0e9b00004080600ba9800018082ba090001708016080008970c254800e03fd78003a080b5c001a1d09e00022b323a40002869768001e08013670035b48018609c14002ac3fb18001e0825cfd000d0c808a09bedc70000088222082e7c300005c812a01a7f000620800d5500b84c801c0800cc7011d24801808042f1000414807a08018b303db1080a002799001d48ac1c8032a,
  0xabfa8000060800083067b9c805a08038c9010a40805c154b8800b409d7e000a0083ee870004e0803c0faa58006608005a702598c802c60e11400600a3acc00060855c390000c8801c20d24000320f14240028572304005435eb9c0012dd0040004a0800871131c848088080110b0088a4801422f1b406600253f400465137380038a63f180070080062f004128803e03fa94000603fb900042678a0c002e081202b003cf0801e37f80c009608006f70daa488036080018501aed4807408000a3080022307222d0028080146f0070bc80124380c0009008044d7000f6080300800083c27540802a01f014001a57b608002a4577d400520800067080052f02a3c10038ac3d30001008063d9001e3080121fec8400300806b2d00191480869ede6003ba2bb34c000a08000e5141ac8801808015910c3e28802403c1200066,
  0x80011901772480140cb3b4000a01fb0000780800dc903a53080c808000c7823780808e01f55400264707f800460800185012f9c803805a52400180391dc006608001fd0db1a0801232a3f4003cbc0ef4001639a5a80050080fa0d0001188054080c27d000cb080464256c4006c0800c31a0e4bc863608012793df8c081525bbbfc002a080835700194880120801db3003c14802a080038f006250800a08003b301952480140800e6b09896c803c513f8c001208079d9003bd880400800ae50fc5e8803802d988006c082a1db0008908016296724001e08013ff0055c880120f9abc000e080025103c8f880d8055b08000c0800067080007f054c41006c08012410042f880060802a4f0008e4800a0da268000608007c32d4524809808001d301159c814a01d638024c3d5d6000340800aed00a00881e2083825b0000bc80fa1329c0007404355801380243c80034,
  0x806317017c288008027a5800100800ae701852880740816b7d001f408018080051122d4b0806408010510056e88042080003d08000d30ed775000c0211d400147bb46400280801039022104807407dbb400400239dc005c081b9bb0000ac800a03b28000e00802ecd0065c081360801e0700c984859c081b5570005a4805810788c000c40409400ce08e6729000028805a02833400120801345005560802808076c30122d080420804859003d5c802c088f94001008005d50275dc802412258c001e13f8300020b13dd000162982b40030080334700095480020800241084c40804604a64c01b805fecc004c08001252ab91c803208349af0000c880e8080ecb9000a0880620801ff301340c8384080006508c38480780801ce116c22c800a0800071052a58806608021950009b4806c08084f1000ec4802a08177d3000150804208009ef002ed48020080100f00e63c803a0803979020658801a080025fbb5f2c8004,
  0x1703d00068041c20014a082e1510009f4827c0801a110a67e481681992bc005208000bf01cb60801808047cb01d2508030080010d18561080200da410000a028c14000805e7d4001c0800ec31391c4802029fd7c008e0801091004668803607481400540806e17000e1c803e0803b23000a88807e29d4fc00fc1c6fb40046080900700571880422dd074000c080114700189c809608011ef0012c0804a044f4400100802417008a0c80989dc034004c08005bf002d6c8006cae528001e046524000e080037303e660803608036f7004cdc80d8068194057004cb44000418b34c003c39b4b4001a0802b4f003a70801c08001cf0fd788807203777c0084080998500090c803808063b300157c803a08053ff0002e8803e0801d6300bf548102064a08001008122f9000fd880140800aed00a8a0800a0804cf1002a54806c0806bff0026f480420800fe9141b10800c,
  0x80aefd00168080320c52c4001c16fb24007e080116f0d060880b00802fdb000c08809608017a500341c81983586ac0010081c0c00bc080dac00e408006791a827c800a0868a59000078805c0715000046080045d329dfc800608050ed0016c8806808006a10254d8808e080018d080024b04d2bd01025de358005001a038001c080122b001c20803608003c7006564813a080c979003740801801ccd0004e2385ac001694a088007e08002ef080031301a545003629cb20001206660c00300f8b8c0024082023900084c804a0801237011900813808077e9000230816c0800cb90a2768800608073e7000d5c807a08015bb02f8b880b208065ad0003fc800c08e6a40020081a4c7000364802e0836aaf0001e0804808007b500219080082e7c00014e080875b008ed48036023688003208c09890000a480b853a4ec001a1f65100118080035500ffc080e6321ba400040804b2500c534807e,
  0x1d4cd8001a0b4a3c00220800df32bd790801a17dd4c0016aaa5d00030a7b6b0002c0b45980058093f98100001880563dbc7c00240800ddb001204802e08006831d53f880080800b3f5585d88022080092f0dfa0480920801e8f00350081c2080636d0004dc80cc039ac40048080884300a0ac8022aaceb000364264d4003e080015b00ab988022080046300455480602a2e44011c0804de1001cb481aa080012502916880cc0801297124a00800a080115f00270c807e080258d020e5080e421fdf801e208005ab002eac80040803ec9015834801e079020001808171bb000570800c8bd898003c08001eb0fada0809c08016390017e8802a0802a5500540c81880fe794007c6ee65c00d842279c00180501b4004a0806179028658800a0802ed300600c8012080041bc199e0803202dc440066080766900029080340800e7d00e50880300c51a800324b2e9c01a2,
  0x802e3304bca0814402c908008401c3300006179ef400221e6e40000808028c1003350801c0811c5d001ba8803e0295b400520801087002bf880140811d8300083080a008103630006f0803201a83c011208173ed0000a881b008004630034f8806e0800b1535bfc4803a080036d0592c8800c0800d8502c6a08032092463f00001480522df6a800fc01ede0048c080010f080024b00ea19000e083be090001fc801e0801ad5121bd080660726c400100805f5d02054480aa080025f284a10802808199930001e080aa080010f080012532cc25000c86339c00120d8c7000581328a0008630e72c007e08000e501acf8811e08002e7011514806e08003c71661c0801cb302c8003045382800082791b80034080293f00483080141f8628007808168c5000118805a080023300a9248028080068500963c805a2882a000da0800d0100221c80161ce300008c0816343000848830408002a100afe081ec,
  0xc16e8c00f408016e1020e4480600805fc50028d4802c052ec400a64079d0001e0800107230274807e8f79d801e2c66f1400600824a4b0000748018b06d4c00820437a0013401d4e800160362ac001e1ee73000120803b1b00558c80020ea33801b60b3eac0198080c0bb000734804608000a70e3040806e083464b00011c82340a4bf4004e0801f7b0038e0803008054e9002c008040057480000c08097c300e0e8804ed6196400a808016c302376c805416716c0030081a8c300048c801e08001150d7358809c072f00004801cc5000d440e1a801e0080161b002528801c080009708000c7705f310030028e900018081c98d001740801e0806fcb00270c8030080107b00f99c8012080065b006780802408000ef50b3c88054080c0b5000270801402a06800040800ed50c94e0807a08002657f951c8054cb696c006a08055270340b0801408b2c80054,
  0x80a5c100102c8008080041b005fbc801e08027b305f6a880540800a49003fe08046167afc00aa10fc000010080250700be20839808276f1000070805eb67b4c00020832a610000b080d68a57e4008c0800a3d00a664801e0803cdd000bf0803408001853a9d2880e0600d78001ea94bfc00c404a84400086e911c0034080001f2caf24806e084a0bd00037080369abb3c005e065e08003c336bd00042031a34003805cc24007c6567b401580807bfd0008cc80280810fc000c0800f0d0125ac805004e494007043d2d4035008085a900033482c40814d53000544802e08008211fe1988062080017b0f18d480100a1a3e700000c800c0800b99003a5c803608004e1259f20800e0d1b8400520800c73001860805a0800841051aa480da71e9a800240f647000120807eb900287c804c081c9f70000cc801a0f5540008282167c0036056eb0001a,
  0x80f7b100487485c21987f800381f97c80022080a9c10002ac800208007d300679080306f3950003c6e9048004c08046810062a0803633fef400c0d04e8c001406a83400040815cb50010ec802a2ee8700002082f31500007c800c08012d110a794804c080091d0075e4800806ef24001012cf6c000608000ad08000e3079e010036069ffc00b4061d7c00ce0a2df001800bd670001850ca2001e4080260f005478842208002f900517c8064085761900003c80d4080b8d5000844801615dcf8003256dc740022983d30002016f030006405089800780800a6f005d4880121bb184000c080005908004690435e5000208007513ba428800a0800ad9068f1c801208024a1001860800802ed3000100361b000a808065f300606080620803037003cdc807008017b30019bc80120b68c8000c08001a502cf40805608e84c01360957a45000018802a,
  0x2a70b800c008026ad0143488004bcb0e00632083844700067c81b008001d301a6fc800ab3ed88002008486f50000688010080014b0b9e388008080017f00c7b8801e0801ba70374cc8016081108100267080182189400068084d5810002f08028080052702e260802a0801e95001b6c804a080207d001a08803a53a4a400020bbdc0002808012370023d080503077900004080016f011298803c08009590019b080540802b4f05422881382deb08039e080292100079480b840b6b4026c80fdd4000630e0f8012a1c48bc000c5e0d9400360b3a300012080021d03acbc801208009050075a8800c0800151013b90801a08dc83700001c802e0800043080010f9a6261007e0802eb104806c801e0800425019b1880204f79a80006128c3c002409012400100800bcb00d1c4803e87c6380060058498007c08001b70174c080560801db7000f448042080035b00673081a891b0c0019a,
  0x80ce210023b0802e0800527064a94802608000b308001e7014429000a0c6f3c007859b6ec000c0800a9f03afbc805693c1a000340800f31000eb880b00802bf30a08b8814a0847aa70000bc82760a508a300000880a60800a6f3d9554801804fe3c002402267400065dd06800140800da3270e20801c08008298b2df88002080181300571c80ea080715900f010808a0838c0b0002848084080189b00e6a480760805245034c088014454fa0006c080c39d000578808e0d5a2c007e10000253e51108356081b00500011c800a080096b0c3150803c08002dd02c208801e02e41c0006b03f700090030a50007e6ced0c00980c650c00ca04bd50005c080275301e058801008019a3047fb88018080055101ffc8808048a0b8002411ec40009a08000f1040bfc808a33e988002c0801a350255208036080fcb5005f9c8052080003520cf1080a408011050116a880769abd440014080204700245c8006,
  0x82203100009480120d7ba800660a2b5400a8020ca40064336c54006208002a1bf356080280800049347f1082781be3e0017e02151c004a0833a3300007080e2083649900036c801eb62cb00168080092f17f9408038ab2e3000660800cb5001c9c806cdb275c00b40800d010747ac802a080571f000350807e32fef40004080049304b9fc805c026204010c0800dfd00405c805a0800b9304cae8803808002a500f6c8804602775c023c0814a350002e481e40920ac011c080fed700047c802e5aa27800080816f6f000338801208b32fd00001480463d5a68004e0ca974024e60f6a0002e0693cc00500f460400120800dc70b9a80802e072084008408151550000b4800c052bcc00080a167e7000014800c242a74002a01faa8004e080d6bd00137c812a08001eb62c898814009ad08001e080071f101d148028129ef4009e,
  0x728e000b208023dd0445d480320f9bc8003c081e200054080222b0006c8803c626cc000100809931005820808c080033b00c8c8800a73367400204d82d4000a11f160001a080173300262c80180227d4001c08000fb0800611022075004a080013908002a5034091004612441c01b8080290505139481e4080118300839480aa0674980154080cee3006b7080600803ea100153080500c52d0004c1a5c9800b6080084101c4d481c0080043f05373c80323f4558000a0828d1700012c805c08385c100011c80282f604c0026c96d00002a08023270649fc803a084337b000348804a080808f005ef4818a080363b06909080e60823b7b0002fc80ca080bbf700375080440308a8016c8269b000320eb04c00782926dc007001aa840042081b2a5001068801408011c51e28f0804089241000420800e8f1fd8bc80540807dbd0003e480724273200002080006d065af4c018,
  0x876fc002608003a9137e90800a082890d0000e48056143870016259b34c001008002e7004f44805c06593c001e223378000a02879400180d439400428a7b90007808017b30023a08026087374d00004c840677cb380066081b9dd0010a48014b1f9a4002a0802ccf00fac0803014b72001684ff5100028080001719b54080080e7490000c0800e75143048802808000ad015f188044c9a840002e0802beb018e948012317ac000f203524c006c0226fc00ba051190014a085821d00005c806a045288000e1ac03c005208003a915a06880180800dc702c328805056a39800940800083080010d03a1d1004e31c644002a0802065005d00805c080017b08001f30581c90012089bf8d00003480ac15a95c01820800095037078837c080107310a0d08038024f2000700800209007f80813808000a30800101038d91016e08031270037ec800c080002508000f11ad205003e,
  0x1c72e00038074f90000a08004ff01a70c8048080dac3002eec80060805d6700324080920800b7b0328c4801e1c4de0002e0800ce30115bc802c0807cf7005d7c8006080263b004e20804e78a16c000607e988004c090f600014080036d144d5880dc01c200001808000e9114cf0801e936ccc003008002b300e964804e180000d7548d8801e080e3ff00495c80540883a40006080004708000530b290900bc84cd90007e0501bc000608001d301484880dc080007f044f70822a81939400961b4850020e08000a708000ad620b75001e08003d17e1d2880540812f310032d080428fe13400020802ab9007d488070080229f009ac8801808b01d30000a8803e0801a3f00100482ca03624800043c7ec0000208005cf02687c801c0aa8bc002c3a80d4004c0c5dfc005008001e7027b8481f62b21680048064ae801400a49f8003035a548013008006791c4208801e,
  0x802dac00aa08021130143c0800c08002a100cf3880121fec4400040e4cfc003608001cfa53990801a08016a9002aa4804e08c5011000040802a03ed2c002e557df000022fb15c0012080135711d848804001a35800600801b3b135b28802a21966c00080664f4006608115070018c8800a3e0d0c00440801a0300e89480340800a130bd8dc80c82f33ec01240f192c00f620000053c915082645dcdf8032602d1c400181e844c000aa82838006c08021850ac80080d2226d34006e0800125119180801e0814b8500161c800c03f604003401ac040042052bc0000c0800b4700d608800835a688002a13652c004c1db0ec00aa0807c69000f9880dc0801da700216080604e88e0000e0805c3300151c80463979c8000e76b62c00a6081912d000270806808007eb69b3808118080acaf001cb0817a080d1990012fc837e,
  0x821bc50000dc802a08020b901ee0081aa080134903d35480460801139011be08150080076d3a6c8083c0080003523400080da0b0aec00de253e50001008000a3bf3790801410d4e800ee8a0e64000c0806113002f1c801e0800089080017b09670900020800dbd12f77c8028033f3c00081a4d3401020dde70001edb3dac000608308cb0004a8801c024e7000260803dcf005f3c80520381c0004233bd84008c7ac78c03c6080090700a3b880cc0800851169e808048081ab55000d7080a01416300012080da7100383480de080022d08002e3045511001436b2a800ac08001c136ec708002081b4b7001b2c8004080049d05ee24800e0522c800b20582b4000c0802a6d00d8248020088478b00001c802849040400b40871a85000024805a0800665003600803602df54024e0802395021ed88498935f68001e0814bb7000a7c803a08003010095e88032483a9c00c4a2f624000c,
  0x8005e70081a0823e6ec84402a8032c140010084aa40014080269f008204802e08005156cd590801408063770004d8801e08001b11b619c801606ea6000c80802b9909d8d0801208027b304ea34801c43d124009008004c7194acc80243e68d4023c232e2c001608040df000798801e0800cc700129c801e7bbfd000060800aa901b00c803e08403ff0004888022a769dc000808039a702d55c80600437fc003c06538400a008005b303e69480ba08032150302b882fc415510000c08000a7044e5880a2046cc4004608004250e173880426a9e54005486169c00149a414400480b242c001208090b90072808034397b180080086794b00006880580800841001c98804e080026b0300cc80060867c0000e04fcb400180805dd300c7348078080220f0900148010082c68f00077480741606cc00d00828b0d0000fc803c0ddfdc000288bce00006,
  0x7cdf40020470be4001609d7d002000804f07010d3080d808006cd293600804e84a7cc002208080e1001560801e1268dc00ba08003a901263080ae0d34f4006c4d306400cc08030b906068480b40802ce300768c800608009eb01851080020800259080033d005edd002e46c6b0008c175df800161587cc0192080048103f348806c0800c7700a230800e08ee1c00ee0800e955febd8801408f506b000010801e0802d9d02d8b4806c2c6f8c0046080045501ec30818e08084cd00799c81d20800f310884d080140813f270000b8801e0555ec00780805a5b001f3c800603b8d0004ed492e400ca17688000620800949006df480280800eb100126c800c0806c7700120c80a808000e50b7e4c800e080094f63c5088250080062f5de26880f0224fb80158245ff800041ceab0003e2ed324005a080503503b980800408013ed01ba68801808000df08000e50103f900380820761000338809c,
  0x602f4024208383a7000680804e080002f06cdcc80c60378b800280804b0b000738800ea0493c0010080170900668480c00856ec006e081110b001630804e08011ef00a79c803608006f1b2ed18803408000290c5700806e08041f9003d648004,
]

theorem S0 : RSFrame.seg 52999638000000 52999638997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110514104500454144545104555044005105505145115145441504554144155105045455104141101154555555554555545555555555155514555545555555155555144145555505555115555155145155545155555555555555545505555155155555555555555545555555155545555555555555555555555555555555555555155555555555555555555555555555555555555545555555145555545555555155555554555555115555555515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999637991808 0x0 D0 8001 = true := by decide +kernel

theorem F : RSFrame.finOK 52999638000000 52999639000000 52999638997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110514104500454144545104555044005105505145115145441504554144155105045455104141101154555555554555545555555555155514555545555555155555144145555505555115555155145155545155555555555555545505555155155555555555555545555555155545555555555555555555555555555555555555155555555555555555555555555555555555555545555555145555545555555155555554555555115555555515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999638 * 1000000 ≤ n → n < 52999639 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999638000000 52999637991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999638 <= b) (hhi : b < 52999639) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999638 52999639 RSData.cov b hb hlo hhi
