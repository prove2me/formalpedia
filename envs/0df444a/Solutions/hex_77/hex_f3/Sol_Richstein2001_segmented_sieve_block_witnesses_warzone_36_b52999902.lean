-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999902
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:40.507371+00:00
-- url     : https://prove2.me/submissions/c1c07b2f-262c-481e-b275-605e0af9d1cc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999902. Every even n in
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
  0x93becf000018803c084e59b000090801e0211a40048080001f08000350b14a5002a02b8f000c00809f2f000270824e08005ab019dcc82881c09fc0048089bf2f0000ac80a6080348102f508805011ae1800160ad5ec00f8977ffc001e0800ce30f48d0800a080010d016ddc8012663498000e080a3010004ac805a08021d70068f8805808002510093a88048d141f8000c1330b000184511a0017c0801af30887f8803c5503d0001608ad33900003c801e08039cd000bb88014045e20001e08007510062d48058063dec002a080059901ad608014100006b460a78801c0800eb1361680802a080018d208f14801807239c0006063510004808002396cdb6080a808004c11f4eb080ea0c6954000806eeb4006434b21c005c080015d0f1f248028086f1c003801d344001c081f80d0001ec807a080011908001bb0350c100900800ae55355e080060800bcf12aafc803408989890000e4949a,
  0x946f1100000c80f00804aed000c3c8008434a1c004208006ad71e0188088165d0801345b5dd000ba080ca75007d6c809c5cea6c0060080103d015ff4800a0887fdd0000f0804808003771dd180800608003e5028044807825a55c0014034a24004608029c3006c30800c049db8004e08004c18d19d481a40850ce70001d480e0080335b001a4480300827bc0028081362700030c80d211f940002c0807af500c8a88210087277b00003880700807901013908803c0800371029a3080240800fad1958e8804a0800829254c2c8004080273500fa44806e0800a8b40dcf0800c79da38004008003a90041888024d8ba30003008ed40700003080c0080004704da30802601f0840106080c09b00070880bc08bae0005204b30c000c0851a5b000054800c09929400320860047000218810e6d2c94009404aebc006006342c001a08004ff021fd0809c1a1a58000cb2b8e0004c,
  0x801aad01988c817a080181d0c7d0083a80fb5700072080044f00ae2c8016c575a0003c2a2658005002349800120800dfd2a950c802a022d90006a081988300021c80300e7ffc001a080fa7b0002788018080010d08001152e7b29002208013ff02c784801e0801327007db88020038b1800b20803703021474803c6801cc000608024a10048f08036080373f005cdc8030555b0400a2080159b008dc0804841b7d0002408011a70412088030080624b000a38801808047990026888098040aa8002e19aab400d20802069004b7880b608008ad0066ec827c024ab400420802653002b408004080025f12ceb88054db081000060fe34c002a0d89f0000e08070c300a84c801c081d02f000fcc801e0800761002ca08066080052700408c8018daca9c001a0800dab005750801c080a0210032b880988a12280004107d000006c0a014000e08000df013e5880160694ec0018,
  0x751c940040179ff4004ab728d8000a08a89402281278cc0122035870000636b35c000c0801fff0015d4801e08044230013708010248070008c0801345008698802a0800b290c7d4480180802d430017548024080010106190480960f6b800034066438005c4ab8e0000a0c8db4006e08001b70696d0808871c460001408141d90001b8801608016f7006174806c6feba40026044e1801ba06390c041a0800137053ac08020080014b05e400801c1f27c800680249e80064080006d17cf708006080085f009ccc808a08005ad0181b0802438c838005006c178001802552801780801ca50059e8800e080215900151c802e08006658d9d50804401d3c800a80801381004ad8800a08a502500003c801208006b9012a8080380d8290001e05652400061b12c800180495c8004c080004708001f304bf010014080118d2b03b88072,
  0x40d9f0005a0809a25000644804c311154013808d0bd7000054816a0962000004030798000e08007ed8d1084806601a5d0008a08040a903027480167ecf90003208046cf0004dc8004182a3c010e08012b50050b8804808007790263b88002081b9f7000b8c80300806f83000514803c04db0c0090080026b023ca480960802a8b03edd0817202658c01ca3724780286089c869000084805c053a5c001c0589ec002057ad8c0028080038b020ea4808404287c000c153444005409d90c300000c8018080025f00f51c802008398270004e480726e85b00022a7670c00d4042b2c001e7061f8003a164c7c00240807dcb0079d4806603c3c000ea0800a61002ebc801a080cf1900138880640801115003cf080086222a000de334154006c080011b039acc81300813bbf0009b4809e65fbd0001c3a7ef80036ba49d40020,
  0x8000290800097088c990030238f38000e081b965001c4c800608005810332308022080052900a3448008080f8ab004a9c80ac08002d71a4f8484a40870b4000e040180005a025444002408001a346ff64800408008cb0019bc801a080018d037a78804e13f24c004c0800c0b194e74802c0808db5003614801e080201d07fd80800c080356501c1d8800c63cf7000707d04f000325b360c00960678a000302ef2800010085d1190002a081760800053064d6c80b21fb7b00126043df400185c0b7400960817beb0000d8803237960c002808287f50002648002082155d000b90808a1cc88c0040080fa43002574801408008417ef6c480c008028ed00ddb4805801faac03de08013f3003918806e08005cf00592c801e0567d0002a092b4c005e0f28e00056881e9c002408bd11b000014803002f2b4002e02ff70002401ccc800200404c8000c,
  0x80033d21f980800c08008e1002cf8801008233b70000a8800c057030003c080061f002d788018019e78007206630c00aa46af3000101c63b000ae08b7d51000024807a0800a57009a608172080028701343480f008004eb01d04c82e208018e5005088805c04786000cc25e75800545666e00006080895700228480f408001af87d0ec80060808d290044a080260838f830001248016457db8005408002bd08003290080410036082f8a300006c800808227fb000d84801e0a04d800824a71bc007a080154901c5b0803c080543b0041a880460800b5100399c8048082fa1f00023480b40e0ae4006e080119b06d828810e08059d1000b5c814a08032c9047308815c081fef70002508132087193900004c811a0255f800305d6568006401c17000388a82600024057b48012a080371b00200480840bafcc003c02d6cc00360800c8300628880b4081aa67000330812001f7d0006c,
  0x1aacc001e08000c121db308054080033701b888802c056e3000a20800949015914800402697c003034512c001202f9400030456c60008c5e3c28009a0803d330034a4803008015cd25c52480c2080a2f7003cb082e80800d3d784ea08214adcf28003e7fc034001c059574007a080411500a250802a080582d00b1f480e22800005927f78806e0809575000604800408003595c8c1480960545e8001e080799300d3148024080e7cd0017348008080363b0038bc8006088fb9f000128803a2e64c400fc0801e4000607ef90001801abe0001212b88c007a080020b022468803a080139f0e47bc8008080472f01124c8076086054b000228806e0800e35003d9482c20804091000a6880d20800cb30017dc80d82eda2401941f226c001e08010af007900800608008ad003e4480b20800b1b0242d0800e0815c1900147480c0080109d2b72c4806408261f70001d4804e08008c300a3508008,
  0x831a4b00063080320272bc000a08000fb029088800c08000e903e04080120801db70561b4801a0af48d7000008802e0389340074080f02f001cac80040a155c0006986f70000c01b978001e0800277092574801258e0a80078398d48000c97d4f0006c07f968014408002e702b3b0811c1d00080124080555b0004b080de4b471c00300800851004614802606b58800480800b8d00557880a2080425500596c80820834d6f00009080120805fcf02727c80541be13c009e08002e302a0b880960800329051224800608013c3007090801608006b902e20c804e5cf598008412dfe000083373d0008808003d16909c0803008000e5daf5e0801e6185ac0116076b8800fa21f26401220670c0021c084ebd70000c88054080c28f0036a08180080ec7b0002208018080061f05d9b0800a080067f35a48c801e0800a813a0260803015720000180537900042,
  0x32e980044059150005808031910060c0804208000b539cfe48036080017f32d81080720800cbb86760c809608019fd0ab84080385c8010004c082757d000408803648be74005671f360003a0806343004e24805c095711b00001c803c082eaa7000074800608038d500bef0801c8460a80056044c5c0090080dbf700043c808e210750038616d38c025e080036d152338814408008f9003680802a01c8c4003a14f718002a10266c004e08007bb06b1d88048080004743864880440804333005110801007a790004266c51c004a032308000c08001af353ea0801c0805e6900f2e880480800ab570ce4880180800223080024b00c4f9000e08001bb016d5c804808011fb38af2c8016035df000120800359db39cc803c08269410004ec8054081b7c7001fd481640800137080028301133d462403d4a400300805a1f00be3c800c08097370018d48058080029301be7c80320800b5720ac108048a3cca00028,
  0x3effac00446dafa4001008150df001404802a0816a810006908096080001718b33480b60800427009058811409c802b000010800608098bf0003a4804e0800e8f120088801616b75c006c1d91cc00209c52e40064ae10ec00780804f09007734810454af3c0010080c00500047480c20800647b23c0081180d93b001bcbe8d080048057dc8004e972c6c000e08015970555d080240804f7500dc5880280800cb34fa418802c4897600024081451b000958802a08001df008c3c80640abc0c002007456c00d8c7d674011e07bdb000a40801c27003938801601fa7c00960800035734f10800e060cbc00900800eb7002d4c807e7cab18004e080094300c4fc81fc2a4464002c080ac370001e480760809d3d0058e0802486a378001a0806e330003dc809a0bdcf0022808008210f1c20807aad2054000c0c840e100000480ae04a9f80040,
  0x80007f03ff008032083dea100016c801e01d4a0002e0ad82c000c080040f00620480140800b5700f28c81fe0b7788001004bee8000c08002330202b0801e080021d0345e48018080019100969c806e0f8a28000646e95c004e088c143000020802a578bcc002201b798002408007d35a6540802c404858005e1788e400f20804061015658814e098f34018c12ef1c00500800a97da76048040080077342efc48018080114503660c803808ba4270000348060080bf8700060480040807b170002c4808a080023b3e8ba88050080075701244880ac0801c2d003780808c0800ad90041988004081d4ad0008a080780800641029970801e02fe5c001e03be6800320800fad027994805a0817e15000160807c09012df0000488044080514901252081cc080295d010248817001b188020808004ff04f578808c0800449004340804808007ed003e308078080aa71003d408052080078d0ef9f480200387140028,
  0x7b9f000445f5c28004e080079f01c7b4800c09731c01a40cee4c000c08013ed0012048090301c6c001873dc74002a0c79f0001e0800047042c7480dcae294c009c08001eb080049d00a71d003604474800a8080819d000dc8801a01c1fc005409e63c000c23072c001e0a14e8002415f4f0000a114324000c08010510757d4809608004cd0203888020081ec43000188833c81e5a00238080062f011fd081220800be1005f3c80520805d3101a3e8801a50335c00b4557cbc003c8670d4002a0424a0002208000e555197c80680807b5f003634800a0807b3500046880d8091e53d000018800828c808001c0e1f00004a080336706500c800a08000650561d8803c08019a3005ca08126080efdb0002dc804808059b10010a480781966bc00080804c99009e3c80660827b59000c58808e5c5dc402f416631402400800b9b27f354805a,
  0x800083080011901c4d1018e409de4025e080031305e238803c08016af002060801008000615730008072080c34900042c80600229d400800e0a04006017b0dc001e080092f05f4e08054080058f013688800a0800c110280d48066080039708004b10062e9005c0e54600046040cbc001a0803eff0067a0807e20ca9401e0080279d07285c8018930d3400460224b8001e07415400e666f460001e080195b001844805208000970800281031b01001808015cd036630807e0800d8706faa4804808011833a725c804208027c100e940801408211e1000c8880160803be10427d480980800d211529d48138081d587000e8c800a08018fd052cc8807405bbd0008228701c00ae08027730008d0809608017f50009fc80e402d05400d8080280d008b8c802c18368c000602a9e8001637cb84002c080098500523c800408083b9000c5481aa08008e1057108819808032f906ded8822215afbc0032058ff00010,
  0xa3ea8000e0800e3b002b1c800401b804000608d0f4f00001880180800851530508806008002ab22d86880381f1ff801cc08004e103999080e0256f1000041345c800660802d49006fcc825859d42c018e092f923000010804015d8f000ce09c1bb500001c804c08002f901a8bc8026091678b00001080280ccc000092053744005208051d30007f88036080146f0042fc806208008c300bb28804e080307900939480160800c31011f40805cad6ea801aa080106900295480b8080071300a0a4800668ac18000c08051c10004208002081427f00013c8006080534b0113f0800a01fe3c003e29b60003e822e21000bc0800ce500453880a02d44e800c60804903003864805412d76400a842b634005a08000491101c0800e55cdec00067a9158004003b298003004720800200a0cb8001215574c0042088ae590000708042687404002e,
  0xbd408002c31eaa000880d62f0000e080159b1f6144802e58f3c8001a080651101b6d480460815503000168801e080467f01002c80840753840048084433900006c801e08007d3002fe880720906897000024801e085a9e90001088006144d5c00263bb27000700833971000390803008001011786b0801a0800e5d00790c8064493dac00326523300060077a700018579f80000a080019907401c80021feb18003008015f701373880960fbbf400fc08008ef7c723480183dd91404fe0529e8025e080017b00b61480543d56d40010080f1930006b48018080027700d8248012080130d00fd2080081832900106080157f001b6c80020802395000740807e0810cff001264800486b7c4004811214c0024084ad6500003c800c0e22b4001e08029d70b9c10800608014210baf3c802c156a64007e1fe2b0002899de60005690d874002e,
  0x9b0a0f00001c8010080aae9002d3c803c7f8294000e080f5fb00380880360801bd10015dc80060802ba9007360802212efc400de0800a3984f1208020081def10002608016bbe2c4005a08001f70c0c0080561e8584002a280d0000600800c73268e40800c09e188000c08094b5009370803a10d22c002c080a6df000c1480402fac8401b0039e7c05360800a9307829880ae0714ec00401856c400300a0a64000e81d8e0000608180730011448046aded2800080e880800060806fe900040480a80807807013b948012080144500246880161f2c8400020804e0b008ba8802808002e75195588038d81918005a0802e5b001c34802a08016f9044c80805208865c003801e62c00180800871014c3c800a20bc680014081ee1100110080540236f8002208001390b95d4804408008bd0033a4811a0806e29002d6881561068940298046c2c0222,
  0x3e1c0005c086f5b7000058803a0809e2700fbf4800e5860e800460804831000324807208045ad000888801a5f02cc001c0854e51000354801e1985a0006208001cd979a14805a6de638006c033d70019052dd9000b6d7b07c001c0801cb501a814807e02a510001e0803c85003a2c803208178210008f0804c08c3e8003c080089f008520801803d6b0003605f16c00020808f65000a00804087018000da08024f501157c833608009eb0b1fa081120801567001e54802a080022d354738800208001330dfb44800c36cbec002408002590e13d4801608030ef004338804208018eb009e04800c080017b090aec802606f8f000460eeeb4008cd181a40006080f1b70010c0802e5c19e4003608217f900148880b008002ef006608812c4e37c0000a08097c3003ffc81b0671a5401fe2a9ab002e40801421001508801c08000171c9350805008037df065b308072,
  0x82338f0000e4810263b640002a08085eb0039248098097744b00001c80e20800125474168803608006b9002514805a0804be5001188827008023dd01cab8805008553f3000058806a083363700009c803608efa17000018803808022030979e88028171198009c080141b0023a08020080017b0e8ae080a8082fa9d00005080de121ec400d2080c4b70002b08030045470001c08000c10bb7588086709b64006c08284db000a648004103f2c004e08009551bf330823c0801e95010b38819e08011ab0ee54c800a080cd090001f8807e0800bc30047dc80385649ec00540800ed501c594807c0b5fd4005481cf0c0008080c59f002f6c8070823e54000c080029304224c80720833b9b00004880680800c0700f9b8803a08016f9249654801205094000c20821df30008ec815a9569b800204eb8a80028981408006213328c005e080163d005718807408013ed366a70812c0828903000e7882b608145df00044480c6,
  0x82a3a9000ad4807e20d0a8004a05323400280808eff00402c8038238f3c007e3d50c802d62f0abc0058081681d00048c80fc0807b37002a6c82d223174001240800f4d005808800608025f9001c5c80720801d350286c8800e1c0cf4000c0804c61006d4c803c418354002208038d5005aa8808a080015b1f33148002080dbcb00058080363098ec000430db24001e080082379d730802643a4f4001c080127102b26c80ae392af000261cbf4c00280809ef90003fc8116d61fa800880800829006fd88012208df401640806b95000c6482e808003d7004e948016329af0001e4afba4004a734c2001ae0805243032ebc801808028db000f54802608009d9001798804008a7e430000a880920800a490323fc802208006a324af20803c1579980044080a4c5003e2080280c2df00062080004305684c80360aec20006c01fe880052084942900006c8030,
  0x800071080020b035f2901ce080135d00981c803201a4280018080886100edc8800a01af340062119410001005a5d000200800bfb005ff0803a031e6c000208012fd020a08800c145ba000340462d8000e0800f4703290c8048080154100bfa48036b79a600022035454002a0b58d8005408000a301c560801801cfb0005608015c5000ecc805a1439b0000605fadc0012070fa0002808004c119c410804811904000080a2650002e04e30c00a40800c2f22e17c8010080e65300324c803cadea0400ce05a3980174080011b24457083f07ad41000cc080009d01a168804c08001eb1784a0803c08000534819088036080281300180c80781af79c004402085400700802b3d002de480300801069064374802429f8a40050088f43d00001c80a008001010189b4800c0800617012bc48014080074f14e2f480120800089080018d075749004c080727f000660804e,
  0x946964004637ace8012008059e3000438802a0800e87024834813e0819aef000168805c047ff0018c0801597001ac880160800209007d6480483a029c004808001c1032934804409a78c00601cdddc003c1d31640010080ffa90003e480146e29c400120744400082ad8ca400b60800f290265f0817a0800cf10053ec834e06604000a00801459040680803c38c5380042026a54001208000670385208006556ee40002080102b00ee70805a01b74c008203f4f80014bf3830005e0800d4f01a01c8054025a340038022424005408004eb00a4e4800c0818fad0001cc803a7f7c28002c08051cb001030806608001f349a36c80b8080044302184c80920878ca70000b080060808f3f00026c80347d7144003c4d87dc01160800f6b0eb2588016080ada500018c802a20728800120802479032784801e8e78c800120801bd900902484fe,
  0x80018507c4f4803808005c9026f8480120800175080026b02fe1100040eb18800082560480054080385f0040308040080109d005e5080140807cf7001a38800ca917d0003a1657bc003e081f675000140800a0bcc64003c08000a3108e34803044630400a265a0900054080015b257c88808602da9c004c080078d6943a4813449435400168e6b9002121b7acc049009a884300000c801a07a0c8008208000df08001c919b90d007208045c70047d08012602034001e080013703a8908008593a2000a2093d3c002a483268007e08da94001e083a9b1000470803c08016190247a880040803661001290805a6a7e8c008a0800b0303d5188014080621d0190a0801604db44003c08002e31b6f54800808020e300076c8076080006708001fd06f001015e7e2bac004240ef40005a72113c026208056ff000b288068cae538002821bec800540800f4f012d80806e,
  0x8007ed029ab4814408f07e700002481a01262bc0162080634100e50080a8080028d080033d00c0d1001e080274d091a8c8036426ad8001815ef18005208008830326f480780de1d40032080009d218c20800408018eb00f64880307c0338003e3ea11c004203437800580726a80114082fbc70008a0803604497c0018029064006208028bb02684081ae0b25fc00c208001b108001f70b3c21035a40a67400060801a890047608016080c77f008d5480500800cb51d9e6c807c4522740056080092f5140f0800401ba38001a2e520c0048081b3530019248028a09b84006e08004fd00a44880340808fe10001b080560d609c001c86efa400020806a7b0014c8802213bc0c0012ae288000201af440001001e96000540800949790308806c81186000122c310c0036020130009e0800b0300c4dc85dc16dc5c00821615f8002a,
  0x800c894790848006b7cca0001208005d50426a48058080109301bc24803c0800e7503143481b80cccf401f25d34400018936b50000a33b214001a636ae80004d2fe400030080370702dd208026080016103191c80466af7b8005c080404504dcb0800a09bb2c028a497de8001e080039700646480160ce4c0002406b598003604cfbc00321c0d7802586711f8019808047fb0049e880b806edd80006080007108002830203dd005a08015371c0638802ab8d52c006008168e30004a480140801a3f0043548004097f4b900000c802a0ae48000442ca15800ca3feb2c003003f15c001a080050302c990801e080e1710021dc80660803edb001dd880342df8a0001e02f37c0006080028d00823880a2604974006e080014b00c23881d808029ed01bf1880f20248b400400801e89014bd48002043ee0009408035650041e88096,
  0x57bb400240802cff02e694812c0800a1f843a64806408001f399771c80d40800ac1502424802a0800a7f078878800608054910019dc801e08000d34666d0808a0803277001a4480660809aff005b90830408009ad02f1d88110080101f0038d880180d8788003c08002ab05fc60803c04f4f8002e08a8ac0024084561f000384807805b6bc001408019fd13cbbc8004175f740078081f9db00042c80500fff4c00540818e6f0000bc8016080000708004c17b0c01003e080227501ad8c802e08013c330b6e880ae0800737001f4480c85339cc00160800d8537533081161ad6340172080076d030f0081b054ada0001208030c7004a1c804422de5400540800883002f14805408000a708000d304d93d0010089e02100006c804e080e7c500280882044e8fa000900813f6d000240805c0a349800220d55640002080bfd5001cc08034023ce8004408000a7080074b016991000c0800209008168803001b7d8010e0800af30320b480a8,
  0x8005770044488022086a57f0001ec8030080068303819c80328cbcf0001c08017b901bcd8800813910800340800e571e8e80805a12d4640020080403f008ecc802a0800dcd0019a8802e057e04003c8c123403240804c330011c4850403df74001802f934000c0802e93001164802618c38000065fbc64004242c1d0001201d3ec00240308fc0018db943c000a08047e100b940807e186cb4001a0abf70003c1496f8001803299800280bce98000e01d33c0030080cce90029a4806c235b8c0006080062b0085b8801c61ab80003c080c577000b5880080a9d08001c08003f10188408068080327500d010802a080268f000df48054085f74f0000348018082d0110000a480240a2554000c0800a3d01d2cc80640801d9500189c802a10dc28006008329b700040880560803ebd0004b4801c080010f080015d2bf65d00d20801a210015008002,
  0x802a01004b9880d6131a6c0066056dc00038080b04b000370800401f0c80006080083305373c808a08e578007e084bef300015c81c808052db0015cc81740e83a40114022134007466725c0018314c9c008802eac40074081f7450001f4808a0ee9d8007c18e85000b608198650001ac808a178430004c081bcad000a088086091c15900004481140800d0319fed4802e082b8970002b880140473e0003a0801eef13883480b402b0ec002ab1b130038c08001010c4dc8800a0800ddb0011ac80120800fd10041a0801408051a1020648805a03cc94005208002930b11e080082d09b00034bfa5e800e418fba0004e08000df080062f0190bd000208001eb154b4080480800e5d0a7050803c0802ddf029438808a0800aed0024f4808a0838d610001d080160801159002ea4802a08002e711f3d080620d38740046065f4000020808357002b3c80c4080d721000b64803e,
  0x270144004a08051d30037308060080015d0f34f083900814a0100163083960806b2d000364800c287f6c00ae08037f700d330802208108cd0036b4800608005a7039000802408006832ccb088018ced888000e01a9e40006080959f0001a08004080b8af0008b8801e080046303e82c801808005ad00752480d4bda97c002408c4f970000148004b9c22c0036a6cd58001a0d13b4000a080025f0ec1c0801408003b919fcb88076285ffc01020810dd1000438837408018b31262c082b2bd4244022e08175850003808012080f6970002448028083c05b00003c800c9ba3e4001e0806c65001488807e0808f1d00096c800c0804ee900fe4c80020800af300fd60808808077e900f750801a3cffac0004080010d020ab4800e0802a7305c6f8809c08002e73f1400800a0800a850268ec800602eb600006080013d8ffb74802a0800be900558080780369f00024080f4a3001ff8800e971e9c001c0800e1d716b8c809e,
  0x80051504464c80481d3fc4005608062ff0022a88034080046307e54080024816040046087a8ab000030800208007ed020aa4803a08011fb02cec8803e08000ef080094300fbb5406404835400feac2478000408007bb024f30802a08030550006b48036651ab000061705a400ea0865a23000030802408003a10089288042063bdc00180802047056f4c807e08005170c7308802a0803acd000c3c80065b0728007408000d384031080400aaa90001853952005760f297c0030080c941003f6c801e0800a7b253a8880aa08005650120a4807e08bb169000038801e080003b28502c8040080118d00a23c804a0801af3032a0880660801697000bd480180800a81003464805a14bc280042482e3c004601a2c8000e26fc0c000c36b08c005e0440880090080534b000888804802b368001e080d1e3006b1c80080802a83090d8480400a1ae4300000c80440803be3021fd4804e0800ceb00f1a88082,
  0x81cd6f000670801c0ac878005a080b1e50015cc800808f138100004480060948f8001e4d3fbc004c080358f00d14c802002b90c001c05abf4008453367c00da39404000a0897d80003e0807d5300313c807802b8ec00164ecb2800260802e03005d2c80486580cc010e150e900018a0124000100800a6f046620807e0800139138d8c806808001b100fe0c800608091c90004d880e80807b4f009d38806c02382000181e1170009008040f700039080b00838f002a626baa400a8da2744000423109c00e41a1fb4002a71f01000060800a97021ffc80080216d4002e08022e500e3b8807437a230008e08014b10f75548006080092b002ce880e601c5a400a20800a990277b881440800025080022309449100600800c730a9970807c47d438001208000df08004b101062d002a080f20f0002a08030881a0000080800acf05f0508046,
  0x80025f00635480060888a83000078801208002bd0cc7d4801a08054a90239208024080005909c8d88030081c19b00074880406765a8001a0800083914bac808e08048e502a648824208006a100a2748016080127d1702c88032080102116790c809a0aa52000140803aa90469288198080b0cf0067d8844a05c314002208001750e4f908018080037708005b3004501001424a418004008016eb0044588012136d3400264ad448005a08004c100ed8c80040490ec000801b18400580800be92789ac805608146030013c08004429b28002a074694005a080263f07d550800e080050b005d64801008000c70128f48018080dbb90018548006080033b016d28801261d364000608018a70019388062a4f9440006080068501a468811e080480b00a16480062cb050000c08011150026b8801a366f7400040803bff026c04807e0ae2a000c80800c5b30e6b0811e087441700018c80720800dc711601083a204f20c01ee,
  0x4980c001801afac00720803923008be08080312fe0007c08001150286f88050080057700765880ea1cc93400720811401000a308120080007f080016109047102a60800095028c3c8006082c26f000358805e82a4cc000656b29000240800107025878802c0d9910001c03e6b800200800407020a88805e081883b000f9c807adc0bb8021408015170db4808024081c7ef001de8803c080359b01a1c080507b9860003601f15c004608001857712b8806c08002e308005e7006271004812f54000380bdad0001e0802113001bd4807008001af2c68d4848208000e3044dd0801c08021c7002ce8801208011831558ec806208000ef15a5d0802a0801cf900dfac80720804a23001c58802e08010af28008c803e08000bf01ed00801c080561500688880120801dc512fec48002303c200040157c2000140822895000178802201b924001e02a01803a438ae5000168a8ab4003ebdec680082,
  0x803bf50098d880280825cd900049880d2584c3400840808bbb0014dc80180b9814002c05e9c40042633010005a0750c4001211bcb8001244f7dc001c080366d0015fc80560803d3f014d50803c1d35d8012a08004bd00801c8104070264004c3513cc0150640464001e080335b00a51880080f1588002a0800f6b0060bc803608010af001468801608004ff24057c8012081bd2b000af880ec03ef90010008007570069f080260800985005ca4807001da24005a0805bfd0059108122b1407c01ce0800a93036c10801e0b96d99000004800608083a7002158800a08000650886ec8020097f0b700001480040800b6fbc04fc803008017c91cf53c81f40838f3f00055480100809e5f00af44801e611808000e29aa3c007e100001f30cd908078080009d080011901ff010018080bd350097f080940805723000438807208008830b58fc80062a5f580078081495900025882b2080ca250002948018,
  0x8313190000c4804608038a701d5e0807e03a6d4003c6be65c002c08001cf01cb948040081dabb00059480ce080006d080079d0241d9009a08006cd013b0c81d408005ad0245f480da02d1d80040111c4800142c4d0000120800fe913ce14801208001fd0097888010089c06b00001881260c570c03860820a5b00014080640800449193638803c080001f27f600802c65496800040800dff014a60802c080089f180de8801008004a9015b28805a124f8c0006028218002c27c97000460804613004884809808019b504d38c811a081c8e9001420808e081e5cf00048c80c2080099b015380800411abb8001e9b7aa4005ca890ec0030365d7c002e080027720f4488032081fd21000854800a0804bad00c630803e02312c0004094cfdd00000c83329103b801540735c0014a0869e7b0000fc804808190fd00177c80320d2128004208d085f000014807807b14c0046166ae80080,
  0x3d3d80096a0283c001c27b6ac00c8938a1c002a1800005c412a0804008002f50cff608026080183512508c800608004a302a158803c081a6d70002f080a238faf403e2080328d010e18803824a01800e80800611485208800215de1c000408097370017dc802c1cf8bc000c080028d091a6c803a05c448002a0806869019c5c803611dfd8004808017f32090b8801e0fe664001e08003a103093080e0080006108000a37c99f1010e6a1434002408007c301bb84807202a09800281d67d800560801e2b0184fc801e0802f450007308070080073700f9f080380856eed000040800a0800ef900266480ce0807a11004430825c080112d002cb8802a080095f01235480084a1ca400c4082874b00015c8026080095505a260828c08e7edb0000488032080086903bbe480060800ce3069b18805a0d1ac4004ebb605800041ca640002018908000540351c8004057d2180056,
  0x801625020aa880120acd7c0038080edc0012084411d0000e08070080017b1635c0800e01c0c4002a024c70001803952000062a2d94005406fba400040800827003ccc8020080050b36fd94801606c1980050045e78010e072e3c003418ff6c0012080fdb7005f10805008007cd6bbf10801e071a04004824978400100802f090565a4802a08003010a7c70807a02e2dc001808062e900034c80820367c802bed8a4dc028e080003525ca70808a08115b10020dc813204eee8000208000e308002a504fc55002808000431aeb54800208561f1000040801e085129f00032c80060a8068001603ea6c008a08000ad08001371ae9c9000ec168140016081fa3300183080620835d5f00007c8042b59ee8001008000e303670880622294a4003008000d303fdf4810e9cc2c8001c08021a10474908014084589300008880527f416c00500867f4001e,
  0x183f18010430d6c002b6af0ac401740823b7900030c8026080071f034ae0802e3d4964001452daec0094169a64001a0b5c4000224462bc002a06f40800080800c5b169358804608066eb000c9c800208020b100425880243de64000300576e000ba54d3fc0090032da4007c1eb01c003008024bb0d587c805008006652ecfac800c866e54004c0800fe92b7b148002b581a000580800095413970800208017b900655481b608020ff059800807c080135705f32884b20635cc00ba4aa290000427b778000808010c9006bd8803c08034d3005620807008004c705e140800e0803b11036a1c8016080a8b5000168802c100001fc97e208010080007f385e00804a0800f470173bc8058080043f003bac802001badc00223ce958006604905c003204fbc8018a08005d104730480ae0801c4f0013f880b608269330000648070da54dc053a,
  0x8000bf325688800615626c001c0800a1f171804801a2c7d70002ab76e84000a3e86680062163ff4008408000b308002f502254d000414ea64003008040bd002cdc8032cdadd0006608037a3000acc80184d2b7c009a14b8c00024081e4c1000888807a123874005a4cd470002808003cb1ef780806e0800eb900b5f4809008043bd019d2c8058080cbd70003e48032041290001e0805261008c2c813c0528240078034be4012e086e7000d2080189b000c1c833c081230b000134800608002a501b518801204870400340e0cdc00420804291000d988054080006708001c1028531002c1a7e4800786cbf78002e02d6fc008a08001af555c78808408006a100a5308014901c4800d81e6b08002208009430296ac8012537630003c0819c2d00079880780afd8800240800115064ce0802402dfa800e006fb68000a1d1ccc007e,
  0x287a5c004e0800443093b2080223208a400541c58c40032093446500001080180833c9b00022080460804df900093c80a8054eac00620fbf00006008001df02e0c0808808000bfc7c3b0835cb6e5b803520f14dc000e08050a1000fb88010080004f04d50880180818c5b00067880242662e0000e08011590045948030080036d0723dc802e0a0158008cb80e50004250fdbc00100800065054bdc800c08021350037d48012080014b080098500b131009e5a37fc00360800199018398803408000c70309c0801a0804159001234801e0819783000190803a064f5c000eb4fec0002a4abb1c00b853718c007e0811e2b0010808008080f9b90003d08016080368f01643480143eadc400240b165c00640e0d6c008a0803f3d002ad8802408093950007b0801e3403a4004a03092001421799f400d208000b306925882a008b64f700004882c4080048b111ed08044,
  0x11894c0018080467f0115cc829405732c006a083c4910004b0803009ba300036080015104e4d48042080004719cb0080060800059082cec80780a6cbc005408098c90004bc8036055cb0008a03f53400ea080aac50004c881500891a7100007880480800185010098803e08012d1004c24808215e80800060a82640026080044f03ad00808e080a83700a5b48050132874001e0800481009538801e0bfb6c004608000a721534080200fd400003a095b14000808003552b18fc804c080062f05cb2c801402690c0090035ca4003402646c00c6080015b1b6e888050080d685000538866c029b9000420800409004e8c80280817d1900009c8018474a74004e04f290000e08052bb0007548030021f2c002417c6d4002e080da5d000210800623e61400146c95bc002a08038d5000b48801c0800455004470800808022bd01ba608046024804002c,
  0x1b6980066084f3970003bc80c60316f00018122ec0007e08000e90161fc805208002ef20f2208020cf2e6000189955d000ae04805c00120800aed23131081ec0e1d78026801bb28005608f91a900001c805e0ce520006608377150004ec801801caf4001808079b7000324808c02db7400045db01c00081ede1c003008067850006ec800a190cb00032c626b400c0080166f00134c80e80ab2c6500000c801408001b10134e48034080fca70000e48024450dbc002a6ef13001e00805aa3002f7081b80800397058dc081680800a31002810801c08000e53ef5f881040814435001c70803603edc400100de68400200802ff50038b4801c0800097080017b01a16d008408000ef00fffc801255ed8000660827bbd0001bc80420800b57013ef08038083d4ed0001c080a808000fb061270801e17a68c000c0802f6f00c95c80a60800167080020901f1d1004a657a7c0060,
  0x45bed800c60810f6100136481900805ced000414803e080018d08002c500bea100162da1c400082d7594000408015cd006b3480062fd4b000120572f4006008001c9c27954804e0801bc500ec70801208006492be51c801e0800095080009d0cee51004808005090cab60803c0804e8b005598801e080036d08004b100ec65000208ab4e7000038801203b584000a08016e10560d0801a084c1810000bc805408076c30027d480160800d3f004ba8803204601c003001c0040028080445901035c80dab8f0600148281a3003c621ad1c006e08036370007b8804e08003df6332e480300d7a8c006c080039703d13c800c080975d00042480dc0f13ec017a08156470021f0801808104ed0001208012dc6644005c080877f003bd4801c78b1e400360876385000060806006d56000200800ce3009ca080ca0823ff900072c802680708000601379c0007208c04d3000034800a0803dc1002748803c080010f03b3708044,
  0x5dc84008a08341870000608002080163d019d8c8010b6db04008a05f1d8001460d70000fc08023450223a880be080034705150482ca08000d3050448801848f678000208000a73a0c648072080233308f7208076098461300000c80060800cf100b0e88014334e400006a34ad4000408034190015fc801a080a6250021f880c62aebb400840800b7b0015348078081cf4b0000c481a80800925023bd4813a0805441000950801008000c5061d70802a4b2cc400a208011a100c4c880da63aa74036a08001df00df5080080809221011fe0803408e0375000018801e0530c400ae598b6000320c9c4400843df5a400300816a810002b4802408d4aeb00002c804c08059990003fc803063642c00180802c9f0011ac808c080871d007a54802a8051c8001c8127000014080800f00c26880d80e84f80372080ba6500017c81620804cf102c6808010ce36a000728c89d4001a,
  0x808a5b0041e8806218d81c004e08005ab024298801e08b6d17000014806470704c002c28cb1c004c0802f0b005c1c8012735cf0008c1537e8000c0805f330008c0800a080051b006fcc800e0806faf00079080d61f160400140820f0900029c811e0801a51001c80807808004eb2d3f308068bc7ac000780821deb00067081aa08146f5000e3c843e080986f006e00803c080eee1002be8801c0803749001ad080ea4764fc000c039204001a0800593057490803a08008f52bfecc802c0833f65000344800a0800c891980f08020a42f700022080017b0800623015c3d0024030bdc004208000c504fb00807218e9f40024080005329007c80120803367015f30800208225b9000154800a08003b3014b68800c082e075000480802410f3f8003c0819e910000c0804208002ef054ffc8050081c0ab00009480b4080823f0091948042080003508000c705401100c0080036d01721082e008001a522f890800e6ecf2c003aa550a00036,
  0x8006c501501c805a879f8000600824d31000ec0801008001bb08006b9009961000608004eb41eb3c808a100000b08000293aab810002671bdc003a1111f8004808019b51cc848805c07244000160810cd30005c4804408021d7003cf4809c33baa403c00805a7702a13c81f6089bd19000078820c080b32d0002508004081d8cf000b888018080076dc73608803803b4c8000c080872b001810803a85b534007202491800028da89400460800761002478803c081b9190009908030bb42b0001218818400080800d790040dc806427912c000c7a808c005008003fb8b199c802a040e38005a0e8fac007808023c908828c801608e9380050037cb800580897cd3000108803e08024fb02857c80be047df000b00d81d0018009db40500001082380a062002d624bcac00ea0443a00008080017504c6d0801c0802507000738801e08d8481000024802c035404008e,
  0x80037700a85480260801c4f074ee8803410dee000a40814a80072059fbc00161d2fc8009203497c006c609e2c00a608000bf080011b0b8c81005a697704001a080315d0243388058080193100748880683caa68003c0229600132080017bdd3f1483c4087251d000024803c08050a100fc0c813424b7ec000a27dbc0000e24c93400103811d4009e0a2cc370000088064080095901e180802008007571e4c4080541f85a8000a08002a50163a48018166ca400d20821553000090800c08005770f787880aa08015cd05fb5480460800071080007f02eab9002c08009054303608030080b1b9001a00801c08078a10124f880ae9c92ac01340824db70007cc804e2eb00800ac080552b000e7081286f76c000c402cef8040a08033ad00a57c8006b3f2d800300d088800788bc1c80016126e1c001809c6cc0078130f4400360804633000ab0806e,
  0x28256c001e082942f0000c88082656f1c0008080541901353480660ebd9800220402fc009c191e8c00140800c2510f0548064084094f0005dc80440813edd001bec800a0839bd70002a0800208046a900058c8028080011b01f11c804808010f10740ac81c20800cc700c5b88098797288001203430c0094082bebb0001a480bc08067270013ac8018028cf400340a5b01f00000c80561ea0000054080ece90029c88010783b88000208011c300271c801c0803e2300549c804401d2e4002412362c005408077a700052c80ca2d087000863782cc0010080417700e9ac80680805c2f0234bc8036080121d03b708800c08025010f14f0802a1079d4003a44fc2800320850b73000064803a0435f000c8080023b0800293012bc104d28736b400060803bff00045080f0084f83b000030803808024f5001ac0804e2ad40c006a0801607015e70800c08003fb011418804a6a544c0028,
  0x800a7b22d934805612332800060802c0f0043cc80243c7bac00280803e87017fac800ca210a4003c080031d1b2f34802a083e8000120802fed001584806004e9cc00b00b897c01ae080007fa067a080423a4db40044080280d001f64801004e9fc002c0bed6b500000480603267dc007ecdae6001245b558800e42a7650039680b9a4000e080107b02f8a88006acce64004001cb5400140803d97018a64801c08065710061448026080097703d0108022ade0ec001208004cd00bfb8802002fcf8000c0800d8b06eb3080220800cb5010c8c80a40d03ac001208004274527208040058320012008022b700c1e080b608003fd00ebe4806a0283200066080293f00215480b00803c4300118c804c080010701473c80c208d443d000058800a08199cf000234810402eb7400f608003cb1d8b10818a0801b6b00bb8c816208005bf0070c8801208000ef080036d0142bd00c8,
  0x6042c8009c0802327100d5080220804a0f007adc803c08028d50b766c8006080027701ffc8806c09196f900003085c0080023b3f443080ae0837ec0046080011901db3880180c7ea80014080b9ad0094d0803c0801567002888805807b5e800260800107080024b0160c500701fe65400c608595000020278e40022080eb3f00064880120a1426d00000c80122af1200030080425500cfc08054080046994dfe880143c5f3000ca1a04e4004e0800d01795fc0800c08007f7003738815808535800640801a1100fc9080060641640008080079fc5570c802e1e6c78002a0312540080080534100148481ba0801b910179d0818802c8a00016021f540038080028708006f700adfd00164cec18009c8c2f20003202dfbc005e02fc4000080823f590002308058080061f0040808042089af19000054812801f7d401c2240428017408004430154c0803a261984000c,
  0x89ee7001780826f4b00036082480689b002ac067718003a080083f0636b4800e03dfa800600859e190001b8800a10e30c004a0efbc00018080ab01005c508054550fe8003a080011b0c786c8008080040900b79480248ca21400a608001330114908012080043f54087c81560802db5000780801201e36c001a0d4b18000408006650071a0807e255aa4002608033f1090b08804cb54c400108081fd990001b080a2082589d00006c8036ddf580000e01b4b400460d24f800b002336804fc2edb80001a0802ac500625c80220801c27004878800e080009701f274801e0801b3b1985b0800c05fca8003c080008b8a8c2080a00aa820000e08867c00120800ae7002f208030080003d080015b03cdc1001608045530024e4800618ce58003c428730001aa6d1c4009c2ccdec003041080400de13e278001208155f5001e4c801e,
  0x80878500088882961cf5ac00f00938d99000014802a0800265010bc8800a11f514008c0800599016a3c80c60800a750253f0800a9c18b4000208009f7001ad88010083fc6d0000d8801a2fe8a40004080350900051c80669d08f0001e0800061100007107d1cd008a0800f31001800800e370c3c00480803a130683d480101627a4006c0fe184003c056664002a67be7000022fb85c00480801613000f1c814a083118d0005f884c808020c509b468800c08043f10409c08028047c700018080004704a940800608000c55050148012079410003e03738400167f31580030206ef80036127af4006c17085c00d20847dc500012080060cedb40002080028d026b10807220650400280800053036f0c801a080224b00084880640800b23016260800e080213505359c801208134d700022080a0080f9a9002160801208002dd08008c3005a3d002606929000e2080448f0178ec800e,
  0x9387800461086b4004a080003508001990eceb9015c0803b1100665082ce084b1b100030c800208004cf0458b0806c080062b065a6880b40800137060e50803008006fd7cd2d0819023a1b000020801e4f06278c8118290c3400a808001df085fa4802a313b48004808018f50c3be8805cbe5b30002493f4b8000c0311900010091c09f000030806e085356d000124802463f80c00100804d0503f5ac80660809c3500a9e0807a0def5c0022080060d002928859a0bc0dc00c60801ea100e178801201d76c00205cd5140036081ad770005488006029234000a030f4800120800c2501920c803e08000a303ecd8802808003a90ffbb8800e29fe24004c0806ff7000474802029a8fc00480527fc00106977c4002c08d00e5000034801e08047e1001d30800608008056c2cbc804e0c2cc80018080051500734880844deab000300802e1f001a30801e0800d8b0020ec8196,
  0x8000b508001a5021141003401e3a800540a83f0007a44578c00dc08004c74c1b5c803ca2240c01682d96b4008c08003c72da76c8036043df8002403d8b00036032c5c00e202ae40031e115b3c001e0aae98002c6dab9000100801d630016b080024445bc002a0800c11002fc8800607fd2c000c08001990295f4805e981a38006e080462500079c801808017d5002894801845c134003008000df08001a307a2c50012031c58007e84a0b40054609194006008600a7000044805e080004f03e4d88042067e3c00260803367010558800608722f3000044801e08005770844a080822b7e2c016e0801c2b19be4080380801021003430808a03b6bc001003b5bc00d2080ffef0001c88006b585c40066080031dd17420802a0eb8cc00080d0fdc00060822c2d0002b0804808aa01d0000a080181638d0007e11155c0096,
  0x80043f5b8d008030a9112000e2063ec4002008072110002448012032ee8003408001f307959080541983480038135f880004191c10000e049c9c0036043ee8008a048b5c0036080059f012088840c73f23001880806449002840816e1c2ebc001e0800115018458800c2369f0000c0522080010080068507e37880360424d40006080089f002e2080242c0ef800380805c6f001b58803a080175d22917c80421a3bb00056080045d01165c802211eec000e63d5c040006088cb2b00002880161f9df4003008018490d823480300879f9700008482f008096a100ab7c8372080332b020d8880ba08033fd0006c4801608004e1085638805a0802bbd003f0c8014a6c6240094080144d17f8bc803c0840fa9000054800e71a0800028904290007e03d65c002a0800cbb887520801e455c7c00c208005ab042a60802808069710034b08008,
  0x80a1e30006cc80e4080411104abbc802a45c5b8002a0801639104f7c8012092d6001ca0812e870003dc834c080e37d0000fc804408511a900017c802808002392cd7ec8072080eef100013880302f13d800426f033c000212a250005401b4e8001208cda4000c138fdc00240f05b4005424676c002e081e71f0001e080f803667000241fae88001c03549000f8080010701798080cc08042dd057b38807829fae80010276bb800660800c2f00126c806c0803fd300102c800c0802ba5004f4480320800287080028d013169000c080399b0016a0801e080777101867c8024cbef1c002209f004b00001880e69c619c00b208000c50741d881e808016db0050c880840800cb9005a10807008001cd50ca9081640800089080009d02235900be10dc04000cb9e674003808041350017e480660804d1b001a68819c085da000f0106d40001a0803e290003a480040818f490001ec8002,
  0x805897000af880744000002da9c74c00c0800d3d0090c880120802d610018ec80a208002bdc0ef8082f811c91000609d8ed00090080f5630010b0824e04762c0024081b11f000224802e08002770064b0801e08013810025748026080602f0006c8804c0800d218c2dd080320801de1008b3c800a3b0c280066080073701226481da0800d010b9478800870ef0800240800397d39d00800c080031308003b90134990012abbc2c002e228fd8010208014a100183c80569dd6d800043fced000080dd720001279103c000cb7785c0142080006b08000b50710a10302b07d6400d82b525400be052470001a08029230046ac8006080150b11a67080181e46c0000a080071f014cac804a0918d5d000038807e082add500013480040800e2713aae480cc04f644000c08006530282fc80184a3b1400680844ec300038c801c74edac0032080759701b418805408002e30094a08006080edfb0001548190,
  0x8f269b00003080500e1c700012dcbf7c000c080076118431c801608002d70cf5e880560811d350001cc8012021c08003602bc1c00062e010000040200e8004e039e7c0246080011512f030808a0800c73001dc48002957208002408028c1000fb08054080116f4bacd8805a0571cc002e08c783b0000488002083b8910000dc806c08069970101cc8004080017b08006a100b4e5003e08000a303f32880b814938802d6525e34006c37c8840014082d9eb00007c8048080b0bf001b7480ae08014e3002230801808033730075e0807808000a708002cf03b7d10030098530001e03a6c40054020f74003608000530800115046881001666149400867320980118080035f0160388026095d4ff00001c802e1c7610000c029b080096080096b0031ec80206445dc013c0806c6500123c807255fa70029668ba2c0018592e34001639820800540802d65000ba0803c,
  0x800161080051502ab8d03d2cf1840000a08b63450000b48014080775f00c54480480c5a241000004807008013270023f4804e08028070058f880060800097bb99d4807e5222d00072408d740006130f8000140808da7000b3880100800239d5955880140800097080033d067bb1008208017b30301ec808c01c69c0016023628009c8664f000720800053123ce4806604ce600018080107301dc70803c081b4f70002e88050065fa8000a0b31fc002408027b3000aec8056079bd0000a08002b3062dcc802a0b4af800500806ef9000238801c080004f1ae7d0800808000c514b340802e080232f001f14802602be8800b204dbd4002a07e1e000500801b2f11cfc080940808eff0063d8824850343800100600180054094140004e08016090012e48246080599f01fff883800800089088bf880763680ac000e0210b00016080904100e67c805a080499703a410801467abe8001c,
  0x23104c00223972c0002a0800bf567581c807e02d690000c09e9e8000208018d70014fc80580826a5f000bc481ec080064100419481285a8174001893433c003c081cb430007548030082cd3b00011c8012080008301e050801c080115908d5888072698f4c0038080a0df00160c8016083de430000788014a2b4d0004808207a900062080a00683a0003c087e2e700004881d61d56cc00fcc0923c00460800b470c1de8801e1bbb5c00301d7f84003837a2c4001e2ca230001e08cf540046080e8eb0010c880ce0803feb0004648276080872f0090a082042e8a88003c080087108e760801c112ae8002a08031f70004ec801e08002ef0073c8800207f144001002e674005408025190017dc803803eefc000408313bd0000848026080015d08001b106434900400805c3300130880a867ed08000c03aaa000122f93dc003c9f3b7c0050,
  0xa100400de0801feb01a8f88014a8e3b0000c080d211000b988082056c1c003608021970024d8801e0a03d4900000c8042a400e800140800fa300d3a0801c0800cbb00a248801a0802c81002014800a08001bb128ca0803805c2d0005a0c90609000004808a858ea8003a2e36140032080020b036010802a08004271c016c801c07a544002c08a257500004484f64afdc0005608000df080016113964d0264022dd400a8082c8e7000064800a08025b103b718802a0eadd4005a08055850006608006080062f0c96fc800206d15000942df5e800742ca44000a603c294002c085e90d0000ec801808014a1004264808e081981f0000f080086bec40006a259ddc007209f5b800540b652000061ccee40014080570b000e14801e41ec10006a08004430d451480f00802a1d00cbf480cc081ef130006b480a208000d30fea6082120809b350014b4813e0377c0001e,
  0x2dbcac000e03dc90004c337db8008a01f9bc007a0804723033b308094080220f000be8807a08004c1003994801809f65c00720223c0013605e674000e080043f0038088048080032b00aa388024039da0002a0ee06400e80ace3c02729d7a3802880807ba90043e880340837e250001e0800801f3d000103ac770006e082c76b00097c803c9926e4001c088cb390000fc8030080166f00b7fc803e45e5d80006097358700002c800a0800de70087d88038080b893000268803a0c70d4002408007cf097e54809277d7b8016641b5e400321837e8004c08004932fdc908002080018d080025901778d009a084115b000318801e080011901f9a4800e0800083a82300804c0800ed1016cf8805008e286d00006880582114280012080008313851c810e0800a75074478828e080ca55000c0c803c1dfa84002c2cabfc0016080043f006cc081ca080033b008414819c,
  0x8a67f400b80800943026e5c8006080013d178770802608867cd00002c810049407c01dc48bd2c003c06160c0412080189b10b750800608085cd006684800670ac5800d80801afb056dd8804e080007f02417480c008005ab0c9e64802c0815b47001cb48004080005921d8e4800c6a02fc0018a5f2ac000e022e0800d8080556f0011388004080052f018ff0803e8143cc001808069e30054d4804002bc44000e0d5358001205215c001e08001fd01b4b880480ffec800c001ab28001c080074506e2e0849808000bf066db0807208003e53c926480020801181103ce8801802006800900800f07001a08803c1463c0004208a9ba700001c8042080149f005548801208013d90c63c4801eba0698004201e32c000608000650714b880540800175080028300f521002408d4d9d0000688006052d3c002829e104003c033e64007a0800a3d0063d0801054c3f000a2,
  0x3b6fec0018080011501a23c80ac4ecad4002c433db401ba0800097080051503de0101880800ed1003e50831808021fb0331c0801e0800e0913b0f4804008005d5074d54802a080089f01f95080140800977b5bd788036375d6c004c080028112db6c801ecad4d800c208009899c2a4c800607db18001e3339ac001c080081500287480420800b0304b2408014082427b0005f8801cc72a2000500800f530089c0808e0e9f1c001a028c3000a208001016db4b4826803b904005c0800bcf1e7c2480160808951000648800208027170074b4804cba2304002a0801c09066d9881f40e672002aa0dc614015801deb4005e0800095636f6080b002fc80003c080259702c258802e080040903e0dc80180800565035574804a0aa312b000008807808027c10034888064080f0c50001508026223e7c00160822ddb000108805a08004ff4abc5c800209310000369e1724005e080050356bea88026,
  0x8001c903cb40800208003a1006164807e0882577000040828e08098e300a264822ecd4b2800d6080008305bd04801a0801f4909c0b8801605ddec0012080013702848880860c653c00220809cfd003df8806608002cf05ea4c80140811d4f00026c8018081237100244c80d6081f787000108804208001cf47fcf4800e02dba800520817c650001a48054080cf5500078c809208000712a79488070088ae800963ce1e400380c4d5c0010080074f0fe5d480ce1f2110022e0804207001454809a080170f15b6a0801e08001fd6f0684805a32c190000c0918277000018802c16f04001cc0801db703b478800c95ff10005c031928000a0a923c00300800dc702a60c803010fa4c002a08002a100b4f080320800137034594805208044230021a880bc08000f1080023b03c7d1007c082362d0001f8807205d4ec000e082a52d000388804e06520c002201a8080026cf6c3400105455a4008c,
  0x801877008940801408835c30000f8802e080063d07c98c808a2504e800144490000006080334700216480220805d67000390821e08dcf9700001c80100644c40012080149f052650805c3ecd0800180883a5300008880300800bfb014c988024090f48d000020801e084706b00009480720811a13001880810c2b6b7800080802755009478800a20889c000c0801655000b0480ae08000711556708056080838f00152c843c080010f14460c8044080061100e6d480d001cd04002a080076d06dad0801408001c924b90880660809df100089c809a3e1378020a3a776c00020801b6b040f30802a4f5d7c001e03ed20001808003715475b0801008003b90057908012080179f000e048066080076100fae0804e080a421000f24803e0818b150002788012080285b00127c805808098bf000744806e08043e70006b88012041e3c007e0800ffb000e18804c08043c7018f60800e664c640090312814004606bb68000c,
  0x1950f40198080041b01b72481cc0dc35c00fc0800b5109de9c83140989ae5000014800a0811d110030c080440806377008858800608f13400049d8084006808008832fbb648006085efb70000988010080597500e868800808076850160d8800c0826189000b80802808007e1334ef0803c0800305017d48801808000e30800191053e39006617e29c0014093ddc001608020ed008928809c0ea930002401ad18000e0800dbd3bef9c8006087bf2b00004080360807be900021480c4084528d00039c805608020e3000820804e0802f6f000ed48010155afc00240800d0f0ffbf4858e080004f080007107b60100a8501bd0000e2d7024001e081073f0001d8801e43035400728ff94800180800301006578801604db74002c0800407015814800608003df4337c880460f16a4004409c79c001008000ad021ef480b4080189d0027848020080808f00f1048030111d34005a0800a6f0181e88046081f1a70000cc801e,
  0x81972f0005d480281a27340092080e1970003d0811408000b3080011901c22905623d59840078046254001a08008bf0036e0802802a750006e0fe2e4007208084f7000f70801019e990001a0a9e3400120800bb93f34e8804c034a40003604a334003c981aec000e08398390001c0801e0a817c006408042550004a4807e0906c00018080588d000930800c080c07d0098b88024a6e4b0002608000a70299ec802a0803607016c10803470c7e800ba080a585005fac84320804ac3000d50803c0815dd9001de8803c0808b1300522080f204aa8c009a080040f03c10880501e69b8002e03819c00d80800f59004434802a082b85500022880260718cc000c0805a1700f314801c0801945003da4807a08024f5006ff880240801aad0193d0802eb1639c000e3bc488004c3f0ea0000e080233507e8148024088ecc100004c80360800851017470802e41e8fc00bc,
  0x819e8b00049880203caf78001608005e7006e4c80e608008150020f081d808ee60007408061e1002af8800a080011b03465c802a08002930679b0801e081d7550006fc8020058f1c0096087a65f00005880041711200066080a603006c848002042c100028080095503aa4080080800edb03d810804808700cf000020800c24b7b800222ccd3c004208033b90912c0808c0843b800d2837db4053a0800161524a1080a81001a23003d40801c08000bf080035f02c569000c08016eb004650804e08001a50800251025b5500141c0f5401500800167a1ca4c803618b2a0004001ff200006267c0c003c3f62c400144f8d9c0016022a880002080713300056c8082080c46f000240804e6dac04008a122130003284f5a4000a2239f8003c08000350a0920800c089c1ff0000788026065774000a0802a890010988024080033708003fd00c9610096751bcc001a0807a2d00d480804e,
  0x20d54000c79476c00de081574f0000c0804208038d70007a4804a08000ad3fd3e8801e08006fd00514c808e435a50003808006850271a0801e73de94005e6d4e6800780895f17000018809226a944004e07c228000a0800fb500213c8018082164006211a350002820ec20003005d900003808f8c170000108004071a18001a038974003ab65fe0004e080aa950015548068080835d000bfc8088080374f005c1c81ce73f9f80044080006d08001cf0b0a41006456b00800f80806bdb00c778808e08008db040b3c81caa111a8009a080022d0a5b6480301fcdf40020094c24002e6f6d0800140801a0302ed8080b80801e0b0119d080aa08021350039d4802808000710361bc805a080820700064880b6080026b0142ac801008000a30574a4804a02dcb800420821fc10002e4807208002f9022c10802e369e94044c08000b3080022d023745001e080681700af00801c,
  0xa643c04c2080c1e1000548801e08dbe8f00002c801608008f5008610800808002810b4b00811808005110057f080060800a490230348024ca1c64006cb1cce4001e08447a700013880b085895800400888a8005a0e64b4002408030cb00135c8044080835300034480461aec3800060812ec9002f348038080f6cb00065c801e080612d002cc0802e0800b3f00b34c8050083fca1000424800c020674003a0800c5f06b5f8800e73da14002e030fc000c0064ec000300800443016da0808007f5e0018645011c012c0642f400a033c66c000608010c901d8b080740f1f18003c08032e9005690803c08003e5814c28808422b17000585fa5a000d219d28c004a08044830077a88096082fa550000a480100802225080a0c80ae069cc00024597e2800c208005090c02cc804003be1400fe0800b9904a64882bc08000ef011700801a2433f400dc,
  0x36b66800281016e800900800233009798804231bd5c001408001851b7934803c0802f7d017a5c80280848ebf00012c801e5a0ca800300802da1004b4880240809991002d30806008069df001ef08048080167503fb4080240801d87057bb8803e08003b90356ec8004027e1c006c0802987005d248030058c8c0012080220902e4b8804a0802eeb061ec4823a0801b6500a61080120a2ce9500001481ae08001fd9b2e908248085b80001070062000720800713046bfc80326c62d8000a080cc2b00570c803607c9380018082e1800200280d8007e0d11640034080076110f80c8030080abdd00030c803608012b90110b8802c038da000420805e7500220c8010b5c944002c0801d7b038a448004d37d6c0066cacbf000900800abd2fecb080e006515000cc080026b03123880460801cf31167cc802a08016ed00283880240c6750002005e21000941a78b800e6,
  0x80089b02443c8022026da80008081174f001538800a080021d0a5d44801e08017e11eab78803201bd84003c0e1dcc00a2109d7800a0123ee8019a973f84002202caf0003c08003a11d8e48800e0f2a5c00120bb82800340cc4b000e402c808006eb04f64001602d1200042080275f01c20c839c18168c00b407086c009821cbbc004c0c1d04000c09b14dd00000c80080808ba300026c800a10a47800080800071233fa8802808002bd08002e700a129006e08005bf79c774803c08007574adefc80a008118ed00090c803e05d9f80040080107b0679388086bedb0400666f67100084081ec9b00051881060813a170000e480180e823c002c08005cb018aac8016387168001a080156b007e7c805a0800e95616e8080cc225e78033c0875af10000d0805a084a24015c08000fb0134d4800a08009357c11908002149b7c008a,
  0x8005bf006710801093d7100036099c0bb00000c800802658400d0115cd400560801db3139388801e08128cf000284800a01d9b80042080be9f000a14800c08000ad080016705c73d00060fca50005499e5c80012080023902fae4800235b700002404cef80006745274002e080134f1dac9080c2128474005e08000c73018908054706a8801a004452803e24d984402360848313000218801841a3f8002808000e3066ac8802008502a5000038800403bdf0000208004930c5f44807c0800251019644801e767b08001a087d95f0001048016080d8a10024788002080038f043264802e0807d63002b98804408022250030b0802808007130056a0804a869704006a0863bb100004880566207c4004678cfc0001a16a06c00660800a57001b40808804aaf0000c0800305080079d005e3903500743680114052630017253502c009e86c5d00012,
  0x4b60e4004a08002e72e7ef080042ff2f8001224d4ac001808015d70169d4800608002c520a19880500907b19000028801cbbad30001417cae800dc096b1000aa8b666c0124080107900120c81620389100008a3bbe00046036d8c000808083d50013c484fe0459f80018046fb80028080040700a818803008000ef02fe68805408002f97cc80080080d7830003a08006a305b0a4803e552700003a08003cb16be94802a13de9800420e31e40038080b7290002248090054fa400b80800ac12bad9c805cdda59c00963c119000403ca2f00036b805b4003804ba0c006607cb28001e7885ac000a08000df01c8188012080486d002acc80600801ad5000b3480420803d91051270800c0800a1393cf188012100002f08000890b97e50066083a9bb0002e880a808004a300e80883fe59bcdc01980800d2d011224809a3391080044,
  0x8012d123d4d0801203effc000608000651ac240807820fc50002405787800180662480010359c88000c08041f9006ba0800607a4e40078080023302dc0c804208005bf00426080f8081e923000b30831608020650a886480060807e01014ef880a2080035502cf4c80020808eb100103080100804f8700f6f0800208056230012d48018085ecd9000134802e080008b4f308080d4118d68001608019cf034f8c8042030e5801ac08023ef000650815a732f9c001808001cf007d4c80cc0aa9d2d00000c802408011ef071a3c8002080037717a3b8801808173b1000c2880820801a211e696c80500803a6300203c80301493a4001266e9f0005408032d101cd48813c0800301006f90825808164a1002b2080540800bcf024348802c080107b4152208018080191b02213080820801c8d011dcc801a08024fb000c9880a209fc70900001480ea08001a31c0760809012d9c00150097d85f0000208154097fbff0000188056080003b3ee2348004,
  0x12b3e801d608003d702026c8300162064007e0800a7f1b9bc080242038180004135ff00054080075702548880c60c7614000c044e2c00060800fd300f3d88006bbc98c003602a5a0005008037df04f900800632a46c00fa08000f101830080060809c2b001af48078080070902efa4800208039a702f000801c5c7588008408002bd035040800627690c0014084239d0003dc810808185ef00032c80a808056ff00060482ca0801d4b06345880060801bd1000f8c807008015f7000abc801208002330d39c88026084ae0d0000ac802808006ad00504c80720803413021a38801214463c002a0801021002970802a080101f03aaf480246f822c0152080042d0f775082ac0844605000178800c0800bc30103a080421730cc00227ae4e800360803637049e8480545406cc004207a2800006990c9c006c08000890254dc805019298c007e0800dc9019700803405c5f803d4,
  0x83fe7d0000ec806a08002dd0089d0826c0811015002c38801c0800bb917874080b00288e000d83088100034100022d16f75880500800d7963150881420b4024017c08002cf008d94805ad56ff8007c08001c108003a9030181005c032a2800220b15ac00240a4ed40062067168002e0802605110bbc801406571c002806f0fc000e0852fc30000988048071318003489997000f6080314b0169bc80cc08052ab00b7cc816ad2030801fc080019108001a5009cc100ce15164c007e01b448009c022d3000ca0801ca300905480ba08013870305b880c8956ae8000a08001152baae4800c084d8e700003c80360870a810000c0800608067df00ab54807a0800b6f021c408084178e08009a08003470800647008ea500b0d2692c001208001cf00ec80c02408029e9001438805a08084f101640c8016043a5800a203f1bc005669f7b8000a086f3b30000e480e0158c6c0016,
  0x8000d3179c64807e08001510157e0876808002239a4d90803008000537953308014572d28004834ab480018080def500024880120b0c14001c047f7c00263c96e00060080078b155f6080728a66bc002e1175a000303bd540001e080134f004b24805a98ac90002a080023b00b99480240802c6900083480140818d31000f14800c0418b400100800dbd0043d48032103690002e1d204400bc05bba400e21ace98008c080151f006dc0801e67444400c008004b1d6d31480840803dc900130c806408059ed015654806202341000703967b000e608220af000afc808e434da802d6080f28100198c80a80800455005184803e4871f000280808153009060801204f08c00980801b41002c2480360886a770000e0800620e1e400121be0b0002e12a0a4000608000970225d88020465328008411254001000800949005dc0800e,
  0x8013eb0726b4800c45c4d400060804f81000a988036092e03300000c806e08004630c7f4080662d460c00240800c730061e4800a0422e8005008003d7080043f003e09007608029d5000e7c800c2b517401760833b4100023880600802bcd0020a88016080906d0004a4807e969ae00024034428009208000470e48a4824c21340c00523686e80020080c8db00065880a03c154800140803d73005270803c03bd38002a02bc7c0414080179503a11480d808013af018a1c80280832e390002f4801a08002e705642880520af434001401a4a4002e0803091001380800c2c5998001e08001eb60c69c80d202e338002a0276240008080489b000c9480b85587a40060080018d08001fd0435e50002080511100053080280310e000260330a4003408004490056ac8066080092f030060809608053410118bc80081832e400120800aa9008fc0806c080871d013438800c0ea1f0003a,
  0x1355b800500806053002908807c4801800054174408002019e688007240b7dc0060690c5c00a608203cf000bb880480eeab8003003fd68026636dcdc00a80fea94003422c50c00125641b0006001fe30007e084b71b00018c80aa080051b01be00801008009d90023a083360885aad000024801a14d440006003f08000125d37240012082466b0001b8803cb26c400030452920001608020ef006a2c80f808078070093ac803c14a41c0046080010708001b1168241001ec23694000c0819c5b001c5c800e08517eb000170804c08004fd003a9880440800425194c508018080032b053680800a080f0bb00057c805a3d9cc8003203603403180809ded00112c812ab9f13000300805ba300e9708002171d9c00d0080298301163480140801d2108375c806608004d501b12880520802c5904f88481404788ec0010080521500030c80b4,
  0x8023ad002534822ed19da00352080430700051c800861f6ac000c058b4400163fa3f8001e0ddb5c0006080224b041be0808c0801a87005528800a5461a40072417e1000260800685006a6c80460800b51b0836880de0da34c015222154800060801e8f00155c80d208194e9002498802201a24400024b57a0009608074b7004bbc816c08064c1000c9c816408025f705f0848010080b8c100021c80540803209000b34804e0800c250cbdf08008083156700032080400800c11034aa0802640bfec000a08005293b04008020080016108001d300bfc1003a080032905b1ac8006080024ba0eb40800e4258b4001c04cfa4000e09bc0770000108060701cf0003601c2f4001c15270c01ca0800df35b5f68831008010af039e28804a273034002a080010f0722908034082b27100010880c808003b30800469006239003c0509e0004e092a040022d2eb800038091353d000050807c,
  0x81de9f0000e48042080002906ba00808c08007ed0052e8803667d7f400360803067052690801008059bd0007508032c9c4fc000a0812c1f00046880244979d0005a1ad14400ea08011d10c5ad88006080021d26b1f480a808074b100570c80061713c0001848f1b0000c38dac8001851ff78008c08042f1000770807008103490006908276080013750dbc481b86371440168080220312d7848018b0a31400220e409000ce08008ef266144808242381000aa08000a308001cf26112500040802e5700260480180803c8502e7c4804e027948003608003472941bc80da91203801026f034c000c08092030019c4801c0805aa1013a4c804e5f6328002a08992bf00003c804e08013432bde98800608048a1017f1c802c0651dc00467ff9380020080157f000cf88012ac1b340046a21de8000c08002330121b080440551d8000a48846c0038ddac6400b4,
  0x801e0710c7d0807e08000ef0800175272fc5000eb2f3480022531bc4004e0800313071d1880bc08089b9003820802e0800679008f94802c04b77c0064080254b008cc4818c2aaa7c01800800397004d6480cc08132f70003e48032080e61500575080584cf0e0002002d2e0004e0800035241e04805408003cb1948b4805a0815faf0000e881a20804327001e54818e080177b152ea8802a06769401200816aff00233c801c0abd46100000c8014081b6a1001eac8018074ef4002412d2f40018090db4300002c80461886a000060838d490002dc8054080025706fc54802608000e501a360805a506734002a085ad510000588024080e72f000130804608003c7008dfc802c34e724007601e000002005b8400030080157d0013608066113d74000a08006d301758080120800335080037101820500ea0801b7f008aa881160a91d402100809521001054834265d068005a0810567005aec802434ceac001c,
  0x8058bd0009f0828a07553c00765fead0004457c6c8001c9a32f000380800425005f20807cbaa63800380596d80018080009508000f101e24900d6080a9370015fc805008026c902f194803c08077590002148046080041b0b74c880300800089080026b054769003208008833e4194809a8d4740000608d50400180800527008964802c2de0e40016047400010e1d7e64016827fd440044067acc006609cf400316080009d021b4c803e0802c0f021bf8808a64486c003a031050003e0351c40022028cb0004a080021d045bbc8034080380500bf04805ca0c7d4006a08e6c8007891a1d8003c08003050a12e080143c4b080034032af000680815a4b003280801e080062b0fbccc805a027070006a0223bc0026080003d04a710c066080299b000e9c80a82233ac00f60800a6704d88880dc035af00050080013708006ad0126510040,
  0xee4e403c008020e701f66c80302cea240052c77ce8005002a7d80016204dbc000c080016f10b72c8036493ed8002a033a2c00480802ff90899c4802032a20c00640803df3001b848054278bbc000e0802969000bc880640d98900030080074589eef0801408000d302e5b8803a0982d3500000c805001bb4400460800ce300f5e880540810903001080801a080102500533c80828d250800aa080134f00c13c806a080002b080003b05676103800800dd501a860812acc4be4014a080e875000288800635481c004208005d1170868800c0807efb0006f080980826c0b0001a0809638a794008808000e34384ec80020801a7d00412080243de878001e462124000608000ad0329308030892cf0002a0801e4f034ad4803022f1440028080d50d0004148002054aa8003a21c2c40078080011b0537cc8014080033b08003f100b8ad00d8080227f000a24806608009051eece081a8,
  0x8280c70000908008080083f0251008016082ae6f00005480ba0ee020001e7e3f9c005ad2b6d000206245f00042080259d0058c4800c048a6c0048080d69d00072480640800e6b07938c800608325d300039080f60833cc1000054802608031430004b8802477afd000a031f950003e08000c707f4cc81980802849001fc482da080f72d003e7082720d40cc001001fbe400680c89e40004934bcc00021d56f0001e081c919000104802a08009ad02ea2080160abec4006004b6cc001e080026930c348807808013490089588012080454904f3d4804a08017c90f3d30806418d8d80012105d7400260bb408001825ecb8004e08002f509d90480840802479005e7c803a843ff00036080044f061c148006081825f00124880c008001e7080bf880480804eaf0005888056081b9fb001f04801e080703300fe6080402fd060008a0801ad7001efc816a0a6ab75000008816e,
  0x8006b904ad288004080386503dfb0805636c1540022027c00000208005d179bc74802208713f5000198805a9b00f4010a080952d000410801825a8c00028305d3000301223d0004e0401dc00a80800883dc322480aa080004708001b70e52b1003caf139804da0c98ec007008014cb009744803c0800a1301ee34805608000a70afea08060080018535a820804e0dfce40010080046301b21c802c08042e30007f4801e080323500b4d08016cdc8e4001208003cb0e6f40806e0801b310039dc8064080fae7001584800803406c001c5b9f4400244d883c00420799c8000c0801597001530806e13e27400b208070910064508014087128d0000c8800c0803bad002950802eadd54c002c080247d0006dc808e08002dd016fe0801a08089d10001cc805801a3f4032608001b104b7108058080a7e3000240806c08001a508001eb057fa9006633c7d400800663dc016c7aa804005a,
  0x8b99770000a48034080038f04c77c801a3272380004080085901e4508054053238005602692400780801993016f0481d20800cc7292ea882be0c5f04002a03c5b800260810c79001c6c802e2e91100038080008b08002f5077cc1001e128efc00220a98c0002c0800407104e48803c1791b0004607d8ec0060055e8403028d3320000a02fe8c000e0786b00012567494001816252c000aa34268003c08f0d00008080094f02bb808048080146b00b8f0801c0802113016de880260815bab00044c8034ba40bc000c038ea4004e01deb000380eab2000fc08002239fa268808e293bbc01100c2181700000482740808f690001d481a00865029000034820e37c9f80044205ca0001c08009a9009fd880140200800054080b041001168804c080acf10003c0800e08004ff00383c802208001a5066a208018037bf0005c,
  0x30a7c002e12b4d800120800329b39d6c80622632c0001e01d894001c02c4cc0212191d08005408b0945000080806a080025909cf3c801e080017f080037102b2910020081040b0007d080840801d230049a8802a0800af30c6bbc80182a54ec000477b164006602c670000808029d7009bc08010081e1210004e080020da80400c6080300d00a670804601a04c003c1558a40054080cd1f0028bc80329af700007e080015103319c80fa3b9550021e05d14c00286d9c8c0062d1c440009008033eb000b6082560800053080038b0452050030082591f0003b480180b9cac001e0706c80074315bc00010080023308005a701506100a408028bb02292880ac0800097080076d029b810062081503d001354803c16d3b4005a08026270a967080720801a23001bc48016080025911088080540f8bc8010a01ecd402380801cf90d79ac8024080cb590006e4800e0800c8940fa30801e,
  0x8006d9011b70803a17e884007a06182800120215a4003c08073810046f4804c180000d5041d4803295c6500018020de000360807169018374801e05ced8002a080151702f72c8018035b1c00228d429000380801ad51ef440806a080169f004284809e0800119080071300e6910066080290303c614804c20d56400080aa87c000c01de34005e0810e17001ea88038875bb8003a0800a8b00a11c80de2a541802a2176e040144184f6400880571a4008c0807a1b00edc4800608d04410000288028ab7db8003c08009856d650080780800107780c30806e080033b04f7a480400808321001b0c80740807fcd000c1c805a2d3868001c08006170175e0806e0800f070267ac80b8b49a4400a202f370002c080097100b9a880541c127000100800a130107d0800208010f101043c80360800abd0016c080f485b88802fa0dafac010e080020900bdd88062,
  0x3cd0d00018089e9ed000020800c080050b31eb988046116f7c035c05ef0400220800e9b0159c080021b8e24000a5323980026080f2bf00011c802a082cd190001b880126f35bc002a0800305006e50801e0804e2b0011e4803a08001c91bebe080564e4b440004080017b08001b10de6b5052e0262b0003208139c90004f4800608069710141e0802808008050206708020080009708006b901c5d1010c0801a23151ff8804a19d11400102a957c000c2201f40056071e4000060804bb5000cac8076080060d8b7718803008001f308003a90098590050086e33b00002880901ee918000a0803ab70028d4801a0800095092c2080460802c4109b67c80142381740090181a54001810c22c002e080021d042300806ea39b1c00a6080019900acf880de085433d00024c83a2082f9e9000318802408005090a329080ea0801b2500c744802a08022db00883880900427c8001a081343500099480220800e750376508200,
  0x21fca400dc0a8a1400c6080017501e078805008002830f2e1882ec080298f008c408006d369bc0008080701f00c61c80060800dd5486088805a08c184700002c82024d1ea00056060e0c00361cd858010c08246dd0000f08002080c22f000d94807608000c7039e40804a08002f50205048018080524300176c805a080033700df2880340b27a000200801525002de08010a4ee00001a036a6c00124ee7e8000c080006d2dca90800632a44c002201fbc000c639210c0096080024b080026b06f1c9005a08003cb051da4806c414b6400ea0806a7500028880c6124ca401141f3b9c02dc08000650236048258080249b0949bc8002cd4d88003c0844df70001d0804808000894e280080227a526c000e080821f0002e08028080055d019290805010b310000644422c001e0c6d48004223ab0c00728f1d00002e08011a704dc34800e3f1b08003c,
  0x8794ad00002c809607b55000c40dbd08000809bfa2500000880662df10400cc109afc00b408002c5005d648012142808000a0c911400a2020070000609bba4000e08350f9000368802e0801eef02d12c80140800cbb143c1480940801337006a7480c208002bd00af5881a2a3a64c01f40803e0906575c803a080356f00bef880482b2bb8002c0862191000250820e2bf944000809d84c004c0800eef03e22c805a081be170004f8803008007b53f0438801408015830038308124080267b06c91880b408001df287ac08014080134900af48800a08017231c63a4804208004e1018d8080720801e0b030c54800e080704f000e80802a0803c8500a294802a08180a30001a880242425d0004c099cccf00001880542f4c30000c7ae338001e0815db7001a7c804e8bc260003c8adf380032471a64001e087ea99000058805416fd60001209a46ad000014805a2b88d80066,
  0x80011901c5fc80020808293002810800a08002c5009d2c80420802cb7000af8807a0817cc004e080cf3700018880fa0801e2b0075fc8014084e78500031c80220802b4b01621880020818bdd00010c8012ccee00003a78c33c006eace59000480839e23000260801c08008f50052f880a8299fe800ea0234b4001e0eb518001e5320bc00060801d7107494080060801c1900095480260b3b1af000008803005a02801060874bb1000054819801dde40174080010f080027701c89d0408099fcc0032080122300a0908010080997d0002d08050080b2fd000730801606098400140833ec50003dc802ed1508000505a67a0008e080008945a1648002363ec0000c681bd80010080038b06fa68803c0801813002850804408023d5014218800a083ed290002f4800e0800175080017b190929010209dd3c005402549c00600800bf5264ae4804821e69c0094019f140026c969f80006,
  0x7ab6380018080b71d00019880362c538c002a08020e30ca008800c08001b7230e8080380800b111968d0800c0800449080051500c2d901202b1068013c080082700624081164721fc001c05eefc001ea4c9a0008a08003e5003e4c802a080df87001e788050be9a380022080040906ae5480060800ae53b0088800e0824d87000434804c08031730012fc80fe3e1e4802880b3d9800be1e654c000808041f3000ba480540a879c00240aec0400160ae720000c0809941000a3880420810a7b000b7c801e45328800da080f2b1000614808e08014a1070c38800808026c900074880406cbc2800481ade880050082746d0000b8805a0848a0f0000ac800a08799000720305f4003c4fde5c018208003b300715084380d82600010080010d476940802a082405b000084802a90d9080072080020b00e00480540dfd340032080154101a588801c0feb50001e,
  0x8013bb21417880581d50c8005a12ad3400660800c5f093f488024041910006c034668002abdb24400540804bbb021c2481f408005cb00aa44809021cd64002803552c00920467c000d202e49c00ba080006b04e68880b8080011505a408802408090410004b080080802f8301f2e0800a082a5bd00098480b441403c00141be44c00540800dd500313c8094080002b080010105a74502c4c255cc01640801a4d041ffc805408005f30186c48004a94e14001e08001eb00b01080de794d240038021f34003a0806b59002f10802c08045af00107880960ba7e63000004801c080c8930017348050080040703f494816c08042850007ec8212084d8df0004188024080003b080005920fd51000c850a38009408016250645f08020164a50003ac3c33c000c08025cf02c514806e0abe98004c08000df011d3080cec0e8e40252708b3001c6080013d08002f905154d003e0a92ce70000088010,
  0x800a39003814804202d320001608000a702205c80209859e4000a080183b22dfa080180afc50002a08000710588cc8002b1651800165e64640104080076d02ffec81da0335b0007c080f66700364880742b9bb0001011df300036399c3c02dc01fdc4003e09a630000a080036d0fdfec800c0800a7500d80c800e080019915f5488054979ca0003408000710800293078b59001808010b10dfb48805c086713b000190802a083d1c30001e4801e096580004208003fd007dbc80960b84f0002208065c5002e74825a0800e71111158807c03ace00032081ccb1000b84809a4ed48800781517e8001e06486c00624ff268002217da74000870fd9c0084080103f029e34841e10c2c0008604da74000610ed780048080058f17b2b8800c080275f001300802e0868ea30001d48014192ed400100800b29004bcc805608046e502c3308054,
  0x805c0f0239b8802410f5300012d4d20400a803f264000e08002390698e080120804c8d0160f4800a03bb3800020803c0d0401a480221bf0600038080c979000170804e08046f90009dc802802c4e40062080074500c580807050f520004e0803707000a8c800c386d9c00124a4c78006c0800de7094ef080980801b9100604080040e8ba8003208085db00387482e802910401620811ddd0049408024080035500ace880041a217000d216965c0008080075109a45c80460800d2b0bf31080120802335055be4803e0804bf1001db0802808002ef06324080440c83a8002a080a9bb0029cc808e24ea4800d20808495000e94817a768450006e041b7c001e0deaa800300800a990efe78805e1eff84004422d2c4002808015d70267b481228e03a00124048c78010408002d70672d0806008004a392d170806a0800ae7002874806c080008302ae4c8020,
  0x2aa578000806ac480022081805500144c801208043f10035a0800609d434001459edfc00180811237000524803c080443f0003f48076080f0790064c8803e080161b026f9c80466f1950007808013c3003d208326029c5401c808066cd00098c8240080235108348c802808017cb00e844808436cce40032080cdd9001e088006080689f00181c807e083283d000200807649d0ac001208000670e5470807208018f500261c80180886d400020801a7d00543880280800c83013b78801e080051b6e5d3480020b26483000008802e045294003201d378008407378000b408000addc47688078091998d000028821a080020901fb548006051ca80018809178003c01c2c0044c0805b870009b88016082dccd0000b48008089612d0000a4800a20ae58005c08001c1080060d017de100e8080006b05a750804e7c4b74003e0800f0b03eae881ec0802273009260804e02030c0052080031300ed608054,
  0x800313067d0080426b2f54006008dddc006c1872640016059568000e78886c00d203519800067ac57c003a13b4f80080074018001c064bc000b41df388001e08001b139a6bc807e08002a10edba080384aa8300004027ca80078080008b0ac368802c08000bf080032b0cb7e105f2080087100a80c801208000b308000e50477d9000c0201c0001e0800509026dcc80541e248400380329ec0012062e48003408013bb00c4e080c629bdac00200800ce502c704802a0805d79002b40804c039c1800206c257800120807e67000704804020aedc00120b14e00080080d951000160802e0af14c0014041aac003a08451810001388050080075117fcf8820a0808d3700c524824008b769b000014805a08001f300e740825c080044308908880261279640016224af000d29c09fc0042080082700241880141633c00034,
  0x80909d0002a8804e080577d000b448004a98f3c00c6082b80700007881748819a0009208092cb0009a4800608006a310c3f08004080066501c1b880fc0801bc5000e10801e080e95f000fb4800c08001613abe64806c08001e771de6480e00259b40024021fd400340800b03007e84800851ef140046080028308002e300c0a9003e08024c50139f4811489bd740048080632f0002bc837e08028810006f880b80855dad0000a8803c0800d8b01c560801a4901bc001c0256ec01b008116770006e4802c0800565242ecc80340801ff3048c2480200802e0d066f7c804810cfdc015008007f7152ee4805e50000038b0ac8803c6d1d900030b0a3f00038080136d317f20806619c7240054080089f0068e4803086cc8c004208003d1021058803c24ef90002e080115f0233f48042080064d00f69080ea080007f08000df055375006008012df0f0a8c84b008d597900003c80d20800a970c14588012080007f01d97c804a58c2a000f0,
  0x35901000020e4724008225ced80018080143b0b3b988002080049d00350c80b207aeb0007a080008905623482dc0803b2302456c80e8080f82700138c800e11e378002211cf64007e0800751168978802008001df00f1b8803c88342000160800061080011b0a6d3500080997dc0082083d67f0001e0801272e5740344b35ffc0024099557b00001480340809ff50002f4803c08036f7010a4c807808007cd00c03c804e08176890003c0801479128800540858f190001f080306e2190004208009a91316fc8048080f8f900599c800a2d28c8000e884554003a7635a80026083c9a700017c80160862603000060803008003c70aa280804a39896c00604bf08c02a0080033b080059300b00d0030080010f06d40c8064080035b07b444806e080722500c23880be0800d2108fa0c81d608027a7013c4081200819cc9000380802e081ecdd00015c802c10000473f85e4800a8ac1c8001e08037010760bc8002,
  0x8089fb001af480ae3e16f0001aab5dec021c44cd5c031808014b109fe24801604510800060805989000b04805a08001b70459488036053cc400781e2f34000e080007f08001fd07ad71001e080499700680c809a08002a523c10080801800005527800805e0800e3b39dcec802c08212b30006c4804008012fd002ebc803008006a11ca214800e1a3f3000040816b410013f8801e1cbd74006e6fa150009645c97c00060804dc900e828804e11e0c4002408015f701f604804608495df0002288036080128f009cfc80d8080ec6f00027c80681d8ce4001691ab50001e1a22fc001e080155f021588800e0804b7702b04c805a0800b470039b880280801bd1001e1881560812eb1000924807a080e25b0001d88436020454004a63c48800be0a2888300000c80180809b8d00024c80c808002d7012f04807e091a40d000020805e036d1400360800c95016188806208002e301d6b4801208008db0022308040,
  0x126ab000320960f79000014801c74c1fc00e0085e5ef00007c81a40e4694002413481c01a8cae0fc003c0800df301dc1c806002220c000204e45800460800071080023b12f9e5000e0803aeb05d0d080880800737049980804a08280f900016c811e0717f00032089f97700008c80040814aef00023480620b4580009c1749c80004092dc00026080037102deec80d63a8258001208008ef198e7c800c080387100e814804a086198004008008150049688006080625300afd481c870aba40134295eec001c08002a5006edc804a0802653008768831ea5b72c007012957c005a0800dbd318d38800801fd7800300801ce101af18801202f714003c0e62540018081a20d0004fc80e2080683f000fa8800c08000df9b6f4080327291240028328e6c007808012c1015dec802608002510071908066c94e4c00640ee0d4004e0811c03000ba0802a,
  0x8000e901a1d080a80800d87001340807e295c7c01e66b77b801260801b4f1ab024806c080028708008290060ad0318080096b322ff480d208043a5000380800a42adf4004e043d1000080ec5400028080005908000adb125b1001408009a30059388040080009702f5c8801ebce7f4000646fc80002a0802443000864801a0ad4bc7000008805483ab50001008000490dc350801e4dc124005c2d105400220800d214f01e8802401b7b000c613ce0c00d2081e5b30004808138272c70006c862908004a01c4a4000c01d884008a0800ec30031588064080123711bfb0813408212770001b88310120a68004211fd3c0002080034702432080100801a2317d78080360803d1b001c7480560800d2d0012688024080ba550045a0801c08006830023b8800c0808867000390800e08005930461bc803c02c04400543d1a7c008a36cb8000c60f27dc03160806caf0049f8800c,
  0x80eab30033c0801470521800700800ae51292e8804a080086900725c8006324428002408000b3080013d0886d1009408003a972d7588018064308001e08002ab08003ad011335011a1631280030080017501b978803864a2b8000c05302001061a3bbc00500801f1b00434c800625c3e8002815e268000c08012af02c880802a029c9400f208013930055b8806005ed080022080501b0023f480245e3d64003c51372c0008080008908001af1537c5007c083d6af0005c4808c087036f00002c827608051350262588120082c5bd0000c8807c0800bcf019d4080ea080177b16c734805408034bb020a9c804808008050136bc800604dd78000c080421f023a30809c08000e9065e6880cc0800f6b0059408066080049d00455480087675f4002401a714002e0800e75004a40800e722d34003404c89c002a080055d0d6ae8801414aec0001c0a183800a80226f8002a083bb5100012c80aa,
  0x800823048508803634fd840006dc7210005808003711931a08038080d98b003790800416864800c2081bfa10003048088088720900009c801ecab3a8000608001eb26b7c4802608095e30004c08042026bb400a65908b00008714e600010036b40049409645fd00002880b80fd8a8021008019a9142d58802a0800067072fcc800e01cb2800c4092c10000608005fb04250480080802a7302d2a48036080244d0fd178802e0823f3500006c802c26e5740028080a87d00123c803c0673ec0032051328001c080010f080036d015bd100120800c2f029154801a0b445800780814e49000218803c080f8a1002ed0804208006c503578c804e0809f73000890802408000bf08007cd016889006a020724003ebd563800820801ec512d53c80120b62b001aca7a998017e080025901854c8122081273300011880f40319b00134024e48004c080351d001530805a11055c00ae,
  0x8025e10015bc80b40804f670247f4815c0800dc907ce748058dd787c007a0e13f80010130758001408bf30f000020810e082001d0001248016080076d0611e8808a12fc0c003808005f300cebc8360082748b00011c80780378ec004608019b11b796880060800cb305c3f4807e25afd0003022e0300024221bc8009e08015430192dc806a083597d00004880320aadbc007030915c001e0803a13060798804a24182c00120801aab026aa0808ac194a40040080189b009c3c8036081960001e0806d0d00027c80740802bbd004994800405e1c4000c0416f4005c0800251016c3480be11ebd8010e0801d6301382480c0a904dc00ba3610c803501041e80036d26ee40024082482f0003bc801802d004002819b96c003c080480b0045b480022f8e58006c19de700076080038b01abbc811c01ba6400040849861000054803e,
  0x80156b080afc80140846b4700017c80780808cab0055dc8084080075153d0bc800a0811d4d002d90800204132400220803d1f0024d8803847ba68009c0800d8d01748080220451d400b4080041b163a7c80603bd9cc0036080015b0800283059d79014608021410781cc80be08022a3004560802a103764003208017e90019888030021ef8002a080fdeb0036dc808208000f10800133024ab100f0080d99f000210804208015d700110480143c365c00604f7024002426a82c0022080202d002118800e0f6b5c004601deb001142629f8032005e28800181370d800404691b8019208012b5006b4c800608cef7d000078802a65d39c00260827e990000c880c608001df0ba7b48018081b569000efc801e044d500028080009708000b56d638100bc0d98c8005808000fb191b9880c04c72c8008c08001eb31d4408016080063d00c5dc806e119bb8002e04263c001e080003d080015b19d761001a,
  0x93d85d00002c8016159258000210751c013208044290004d08042371dbc0010168b7c000e0503500036242a14000443445400b6c2ff300010080004708000952b8bd1006e08000d30410b4805e08041f9008628824c01c1a0012e1bd684007c18f32403208c53b400060807ea7003f4080120811c170031fc804c082524006608000d30800565015b59001e0c5364000e27a720008a08141d30013b4802a200518001008009fd0270d8804405ea50001e0d051400e80800f6b01aff48030080029300f0cc800ed979a800160800137021fe4801a243808006c08005bf008ff080220808d2300ff6c80140801633019274804c08005d5080088300293500920800463019dd8809609f81401c00bd99c00a20804879000c78804478119000100800fbb007230805008003b9582bb0800a0b35bc03f608d830500003080440800fb511361880541be200002e,
  0x6a2540072080005903cde082180d367000c614e9dc002e5d1488005608077f90018bc83ba080f961000268807c080715f0003908006080028108003df00dcbd001808012af006174802a080782b00fea080ba0802db50048e4800208019ed008168801206d27c005a080012537e970800a080010f5959d48048082f1eb00098480266bb2a0000408001c9080028d020ef900060b421c0030080132d005784802a0800047085548800c08000c106ad40804815b7f0032661da64001c1fdafc002431b504002601c1080016080079d0026c48008085736d0000748076080a5850091508014161d6800ae08072b3009034806a0800c0b03df68800e0e8504003c080d34b00016c801006fc0c04e004bf9c0104080753b003134800c0377bc000a5e8f30006c080059900dc388036d8b85c003e08029230b60b0802e080055700ea2480720d00b0005a01a22c00240802a550005648008,
  0x32dbc009408262c003018f51c0024062244001a081a6e70000c880ac2ef98000b65091f4007e0800503003b38801608007c31d715c80bc08f429100001480282dbb440018039c540060949134000c080009d285eac80080807cdb0027c4800c080091d6d061c800c50f91400040803367002c948018020a0c000c08005e70077f4807264bdf800a4083e600034080157f0018a880140dd1700010775470003c08007e103982881b038809800981458380162081d9650000ac81c8080017b075f5c81fe05c7c800dc1c9e60003c08004490120d8806e072be4000a084a47d0002e88038061558002a08027b9001354800601d16800a28051740048080023906c65c801cb3f9ac001e3c1fe0002a02db1c00200802ecd095cd4801c080ae71001524810a08005170245c080220b117400d277fec8002a,
  0x575d0017a67a1e400fc0304bc007a91d4100048080e5850028c0807e5c9324001e0803e41000c088012080a34900068c800a08011c50033308096086843d00015c81100324c400a825426c001831193c0024080bf8700037480063f751000400803c5b0006308006026b5c00240805683001d4c801208001eb007638802012fdb800300803161006c588060082263f00090880180800d3d61dbe880060807c1b0138148120080759d0042d480480e29f40012087a25d000088800a36087c002403d70400140800a8161101480ac0a39bc001408001c914666c805408019510022b4806a080033d6f06a8812c0800137054ab080661d681400200801e07006304805a080f9310007f08288078e000204080475d000ff8805401fb1000101110f00018100002f247b00803201bd24004e080204703d4008030587fe0001608000713d66d4801408005b3046dd48138,
  0x8000e5014270802806ec40000602e5b4008c08512ad00037c800cba8c54001c1b76ec001e169350002c080067f025688804c0802b9902cee0814a0800259029e4482c608132d9001300841a08028bd034ccc8040024624008c01bd0400a8082e74b0000dc801608000954dd6d88030d4afa80012080014b08001b700d4f500362770c800300807dd5007e18800205545400060b9a58004c0801a2f2256c0805014a5e000300800c95035bc08028032790003e01c2ac00400801583000d8c8086796b28002ab5d05c005808027d1021324808a3093f0002c081a32d0000b880400802c690337f880660800779a191cc808a60f648000c6bb9800096084000300021c803e08003010086c88010021eb8001e080485500408c800e080636d00e8a08028022b30000c032b08001211fe1400420808ad70016b0806884068001660800c2f759dec81c2,
  0xc1130005a0490dc01560800d3f001270801e4782a4005208017b31fc770809c08016b504e0d880201df4980046080193304a1b4804e07c5f0002008003d1411e50800c0801139498f88801c08000bf414420804a04f5340042c54e780066082f6270000bc801c089418f00003c800e023f98001c01ac10001a8d9904000a06e298001e06939c002c98bf54006a266640025e3aceb405ee08003a100e1d88032664a3c000a8c0fd00030039210004a118edc003cc11f54006c08005fb05e0dc800c1d2cf400060615f800184996a80054020fb000060800c4177287c801c103b8400200821b4500013c8024080f74300017c80044f367400e42a4104000c3cb55c0008083b1fb0000d480100d20cc000e08001e707d110801e56bb740006080a3e50007888090079088003c,
  0xcc8e7c004e0800aab0068c88004080030100c60080480800bb701d9108044080f8dd004978811e0802921006dbc80a22975e8001808222910001f8805a080a0e5000a4480320800139050560809c08003b300aca881f80802b3d0019b88028035b08001808013df029e38807208080d7003c6c80020622300010080010101e2d08012057144000c08000f10716c4806c11939400c2080399502b5c8806a0801fe10050f482900807d1b0007848126080089b003ce8821c01f1600010080348b009840805014bbe00010080022d025080800e0af6dc001c0800f595180648048080170901245c80060379b000200800b9b2d3670804c0801549313bd8809c038880001a0eb604002809773400500822c85001414800a080108503aae8800c0daa90004402f28800360e22040046080107b016650801201eedc000c02651401ca0801855000d6080160800be11253c4813e01cf380434,
  0xa19ac023a080002f129b2880420988140012b3d8d00068080038f01d02080e408665770001b8803402f4300008080358103d9a08034080229100c01880983e3228003cdc1a70001e5d609400280801433079614802c08004690148c4809a0cfd9802360a2d04018c08363c00720807c93004030816e080b0c001c06c24c00060443100048352aa000260beb4c00e2080cd9f0008d080684475c000101c1160006008090c1002b20800c08013eb062aa880120809463000bf480e60e3648010c0800cfb04b240800e0804d5103b234801e130b08003c087c57100013080a6442b0c000c081df9900012c805c034564009408000df03d82480980dfc0401c28b6138003a66635400120804bcb000ae0803c08003fd010488800c1a42d000866213ac001c0a05e40050274a9c00c6080055d1163e0801e,
  0x85aa8d00018080241060f8002a1366bc002401d2bc005c38fc5c01f604240800a24e539401bc0804717019fbc80c803d78c001608006a34dc8808014092082300002880fa3be50c0002080059510742080300803623017c0080460803e5701002c80480800f43111bdc80304ba6a400020813297003680802a080bd9500019480300817d0b000ae4806a082c3c9000588807a081ded300026c804e08000df04a138803c02da3001241cbc18003e33503c00f6021a40007e0809b5900203c80d208008ef009160803a08007d35d05048038080016f1698f4800410938c01200800bcb0041dc801e0806ffd0009d8800c080749b002160801408009eb003bf88034080110b028c508090080062f02fe508078080607900a08080d408007450d0d688036080151f00cc64800406c09c0002087dbe10000a080ea080013308001d300e78d001204e6e8000a08e0ec000c170874009c0800029145f8c81bc,
  0x8007f70031d4803808001cd0095e4804c0801db700420c8006127668000808007550166a88006b4fb6c00040800a754c29848018175ddc01e0080007108001b10337ed001203813000141337d8002a045b54004e292ef800180805527004408809a10000475c8b9c812845c76c016208001cf1e75a0815a980f64004a89a538015a080013902f75480ba080594d007710800e180b54006a08340000842af67800260cb6ec001208321fb0000b880160f666c001808001a30cf56480801fb08c001208241a90001b8805208000e308001eb0143dd00260b934800160800443019fec80aa22b1a801ba1fd064030606874800140801867000f7080840821497000758801238cc5400820806b410006c08018080089f02efb0805c08002cf009aa8801eaced7c00880bbd6400203dd134008a08740a100011881ce08000bf01d89c80464068f00048,
  0x173eb800ea814ec40016080277f0afc08801408092c5000640800c030f28005208085b70006b48060084589f0004ec800e037318000a20afb4000608011d10026e880980807f31017258801e21f59c001e027b60000a08001b701f70480440801c09017ad480d00800a970032948162080008b0be7a0817a0801b3b0049d485301329d40006437f0000427a9be400221eae480044477350000c0803071003f28800a038ebc00560803d2104ab7880300801bd700d0a8800408007610062108012080e4c700120c80680342440046080737f0025b080620cbf409000004800a0800d81004848802a02625c004408015650159f4802e1789e0014c08000bf080013313f94900d67ce84c0006080096b0071708008080166d057380804008000a301c8008038082235b000c5080600809f001ae068d9c042c080b07d000e7c809e08009592e3a60800c0a0b98003cafa270000a,
  0x5e348001c16c6e0003e0802b69000764809608034d3000da8817202c28c010420412400cc4da494007c08efad1000024801e074ac000f611091c0306090fc450000188014080050b01b3e0801603d53c0008080b80f0002a48012080035f1eadc0803c4436a80034080094f445860806e080af13000e54805208004b1144120803008000e9080064901740100066ebb54003e080690b000fc88016502734005a0800c9d11ec68802a0804a03000bac80243116f40012080080502b6f880200820d010002f88072b13e1400ae107588002801e49800421f69d4006e08006790258b8845002f10800c45f3880003c0800167024408800608002e300de6c80b4089e95700003c80123ecf70007208000f100ef7c80560e8160000c08269bf000ed8800a081087300210c802a0dde2000300803e0900e100808a08069d300fe9480d40801b37000c1c80783012f40036,
  0x229f64003605dc68003453d5d0000801de400078581c50002a01f4ec00b408004c10b5124816636f61800b06c17d8036c0c77b00006080a22300ee34801c08012b342438c807207e34800020800b990026bc800408004630035048054080016f02a1448060080495500230480060826ba9000df880060f1fa40026080010708001af01d2f1008402ded80022396b6400120800e09161e20803004a4c0007a08cb6400240800377068e1c82dc0fa29402e8081564d0002b480108bbf3c0014092b1c000a080017b00d0208018081630004e06e3c4001e21e268000c080016f056e80801ebef40400606205d400120830f8b0007e0806047f520018c0800d8d0133088036085bf8500005480060801e95000a5080440841665000098800c08a441f00005080123cc2cc00400800db734ba1480140662e400460802e0d0079988020,
  0x8024b500a85c80540b8334d000004802e081d0800bc080c7ff0024d081d8080046324db0080cc08012310da718801e080605f00035481280800287029644800a080260b0b6d78800208002ab01b04c801e37cad80058080148d00a668800c1017c0002608011c300319c8108081581d0000f4801c2920ec017a022c68002c099d80f00002080100800053060cc0808c080002b249c58801e62aa34008a04af68000608046a90041ec801808cc14004608707b100003080200800be103af70802208009850018548006080052fa84800801413e7280018026c4800540801feb0bcf00800c0800f4d01a1f880b20801169037cd480fc03a23c00360812aaf00036084640801b3b052478800a81846c00380aad4c000666bb88001c082650001a09b644000408041e701943480d20827881000270800c080e837000168801803dcf8005401c8c0001a08121b7000a2480c45fe8e40170,
  0x800e2f001d20801c2800005cb87b8800208012df2ac3ac802e0799080024082740002c03f038003c094a5000c05b3330000c03d40800ca01fcbc00240801a69006b1c804a0800259009ba8806c080a52b007e508016b7c174004208002410079e0819235fb5c00de08011590013808092173cfc02b285d2e800a20800649009974810008002932081c4801a085748500008080cc3e6588000408086cf0007e08026080004708001391751ed00ee0a63f8001e0803a1300141c80b0086b6ad00002c805a082f4e30001488058b99d48003c08000650273c08014471f28003a080014b134f34800c08000e5024a8c803c08002e7307434800c02df5401ee083301f0006a080160800059080015d03708d000c6918b4006208000c10e4728807608005a71a73b4803208066f5000b7880460802173024e348066080085d007cb08096a083540008c23f8c006a080044907a520800608172a9000c6c8014,
  0x84347d0001bc807408006d90127cc806007f91c000608c5eaf0000288004bb6bc0000617f28c000ca671e4005a0813f870002288026081183d0016e48004906fcc0018080106900255c805c0800107080034703db1d00960800101080018d014501001c080009dd0384880680ebdf8006608001b1251f9c806c1d8afc00660802b4b0100e8800a0803ba500a7c4804208042830118508036020bbc00ba080006505271080e4081321f0001388048080177b01d628800c08040bd0505208084105858008008000610267b8802a0339a4003a081d59f000150801e111aec026c080bdcd00188c8300024734000a18d3c800683a9f48000a0800b6f001fec804e449f88006202353c0012123ec0000c0388d8000408baa0001a033d9c00525c5ae800600804d0f002cb882a00800e8f00e44880202c6288004c0801997001410802402b5a8001e095ebdf0000248026,
  0x1d0ea0001c044598000c85eab0006e080059900572c802a080006d080007f08e061004201ef14005a080058f118bb88016d17fe4007a3919e8002808014d50072a881980800b9b0af0f881220800269066ebc83decf1f18001e0800d3f037f0480280490bc002a2e840800246554a0008a651294000611c0400008090f049000010809c0809cd9006d58803608017b3000c0480a00800e1d0084cc801e080038b423db08080080d7b100023080340837679000318801208018131665fc80540af1dc000e5662c000701c5a200012c22134006e0806695001460803c08002b30bec8880341000005080012554600100d20800e2f0221648080083abd70005ec804601e750000c080038f007b4880081bb1f800dcaf017000ba0a0d640554561b2c005e01b768002408003ad341670801a080131900421c804029bd3400480bb8b4000e6f87b0003a,
  0x800f6700135080c0080013302cb508170128e90036008016250e03f0800a080467b001efc804208008bd001ea8803803f518001c547ad0003014c490000c0800287a89a98801413039000280835ce7000540803e08012fd357c64801c0801afb03eb44807408008ad7926dc8064080064700a47c80660810cd500195080cc0223380026083a8490004648012080114705a7a880a803a7680126080071f1195248138080392f00c994801e14c3c0005808001df06b1f080060cc5dc001e029b68005408096ef0002a0806c08015b500a84881522d19c4022007da9c03320808675000500803411a7f8005cd747a0004008006f106c72080020965c7d000014802a49a28800700806e03009f18802610db8400461dccd0000618b9940006080010d080011b16dec90018062808001805c358009c080114517d1208038115090005e080040f035cacc03c5d63cc000e,
  0x8002ef3d3c30809c1c2dd8003a03479400120311a00002080385f00202c8030081813d000dfc80460800f5900195081d01fb59000ee08002ab064a4c8008b759bc0058b9e3d40084c04b6c00324d2588001c0808dc50083108018080006508000a7095ca1404832d270000e0805135003ecc802812fe7c0056080632f012e388054120970001e1f738c0046080586f0142c8800208406fd0001cc802237ac40001a08003cb0077ec8058082491f000f6c807a08000bf080019901efc900cc01f85002d00d76b001d4b73a7800160800c6d2c47a4805411136c00d81ede54008c6d9cfc008a31367800120800529015194801c08558cb00008480241193340006081809b000438801808000b508000e938a679001aad8cfc0040223bb4005408a100b00002480b008002ef226cac800616e130000c0800d3d369998804c080139f05928080180441f00060,
  0x22a38002a0806f0d00020c802e0800cc73dada8808416fad000d4080b569005e78813e19d78c018a080032900b4a880420800d01002a6c802c054284001008286af00012c800807a95c001e3375d0004608131a100015c8078030a74008c080021d00df4c835e0807f79004ec080180801a35006b108056081ce89001c34805208000590800617035c41007a034444001c186624003e0857d5100008880ae080357700090482d008685400160800185080029305cdf100781e0f00000e0814f5300031c8010102e94005a0801a51000ff080180800a7f0130e080380ba1d00016080009703e1b480f2080049d01936081720870b3b0000cc801809fc47500000c800e04caf0001034dd9000183cfae00092080118301876c8088435ce400440bf7440088080467f0417fc809211a59001fc4bf5e801e20e81b4003a159840008408c6193000018801aacbc64008a,
  0x8436010001e880240800779005050801c0803c850032e88006080ce7b005ff4810441186c01440803c0d019a44807e0804bb302522084d4080009da2cf38805e525da4008a395da800060800e570099cc804831e69c003c081490f0000b4800212eb10004c02ee48005cca5940000c3f804800160825d890005ac80300815bd100045c805008007cd011fd4804608000a3127530806e080f91d00244480165f1ac8001e083c7bb000054802c080022d236ccc800a08028c10009c08020080ff49002a80802a01cb0401c88b043c02fe06936000182c08b000cc080052705008880f8021598021c08000ad08000ef70bbb100349eac4800126c84b4007a09d5e71000010800a0f0684001408003ad02f41480ac0805d4f00054c80240775ec00080801e7100097c80600801421007244800a13707000c6082c1bb0000fc81388d1d7c00420800011a8f57080020802d3b0037cc8012,
  0x8002512171e881c208007cd01499481fa08093550050f0800a080122b001374803e0c7fa0004808001b7033f5080b4022328000405fb20000c080283d002c88802a0908cc5000024800c0897b4008a080ddab002e9880260ac51c003008035a10026cc80a608c3100054159a3800a40810ff700146081ba0801505001cbc8006a9ea20001e20e2fc000e0ed8d8000601a93c000a0803dcf02a0a8807a08022a30030bc81540803d030051b4845601b4200048080894500d83080bc02f4980030080395b005d9880460d661400a80467ac004208fec8002c08038e302c000809a14322c00080800107080050b01d36d000a08028df034008801239db8400380806409001abc809694970800060800c5f0054ec801208002690076b88040080a39f000948800208da31b00004c8040219e4c0060080c7bd00057c8056086616d00002880ea027a3c001208019a30198b0800c,
  0x8011a505b844801e080ff2f0044608028ae0ed0004abd238c007c140b740002080003d0e2a0080900800ceb00dae0801008957d30000c080a4816aa80072080046300b56480b20814fe7000690806e08033c104b2e480464c1c8800a80800d0f001bd8803e12ec74005a0eea980034085a4bb00006080b0151180011e0800ce555cbcc80380211240012083953b0001d0800a9eb6d4000e080038b016780821c08004b10a6ac881cc0801a6b13761080ba08001c900c45c801e080049d00630080324c6fac00166f5e50003c148638003e0801ecb03ccd4808e08006c52921a0806c186588001a06eccc009ca7d6c4004c080025704cf2c807a9116b000e828a3400086080207716ca8480180820cd1000754801c080028303537c8026080d73f001100808e08009ad00ea2480fc0807fb500bdb481823cc4480016085d8350001a480aa080015d00dd6880181434b80028,
  0x801d7b099b84802208000ad051a808084080d9ff002c288150080152500b0b881e80806e29004e38803c08003a105a0b0801e080a12f0019f4801608011f504e4f8802a0800191064d4c808c03614c00460800f4717a2d0805c0805083000e6880460803f67004e9c815c0827cad0001bc8312080022300b5b0803808000f1011e6080064bc364001201d2d0002a082a2270002bc806c0800d8101c934800a04af70004a0b04c4003cb0a994003a71b8300354249fd8000c0f4b9000140b5fb09000008804008048cd0007c8802c080062325bc70802e0802593006b34805c0804393002404803cbe68ec007c080010f08002330141e50134d093040006084200700005880060804165046a5c80764c110000ec11be98002a0801115001a5481603f27fc041c081516100025c80400800d8d001944805a080075509d3f88060080074f021d08803008052c90007688008080032b32ecb880760853e5700015c800208003598c0a288036,
  0x80827b005cd080300801b9d000c90802408013810096188044080156b004ee0802a0804c9900058480423471c8005408000a712a360800abc51f4001215d7e800120800b5d0016bc80720800101080014b035ee1001861e15000720b50d4000c0c2964007e086f043000078802008214a90004588058a0f1b8006809f338002e08077c500030c81560b05b0054e083afff0000dc805a0826ac70000a080300808da70002008096151b2c002e08b42db000018807e08003599bcf1c800808079ff00520c802808084a900060c80380800137023b34814a0801471032ea8800608013ff35beac80340df11c0002080980b008ea08022dd58cc00360890653000030809c96e148003208009a300437c803ca69a840060390f8c00120aab58002e20dbdc001408003710122748016080057701b19880a208017d526daec801e62bab800081f8d58007c033240009008d6429000060806e,
  0x232af4005408022bd003cfc835ac0d488003268e214004010e354018c16040400de080366d0285c08048080011b08001c9010e91001a08a304005408417fb00055c80422979d0001801b5e0004e025744005a9ebbd00034080003d08003350e28a900600812dd5000348800cbb23f00014083c78015a0fc834001a08010bb017600804608021c1000c3c801a0800db700c440801e366d84003a1eb490009c0800fe90a24388042080042508004270133bd004a08d3df30000408036080296f01b28c8084080004708001df0b16ad023a0ef6c8040e6fe27c0022081dfc30001c8801e2b20e4003e7f30c00010080215b0009608086080a70f00716c80041e1a64003e0802f7d0340d080225b475400780ee704007e08000fb0800649027ba1000e0232640004080320902654480140ab10c00400800bcf01dcc48020449d34007c080189b00093c802a08023e30007f8803c,
  0x80b9d1003bc4800c0816d590000e480021479d000761095cc007a01c03001a40471c8008a1d2b74010c0802359002ae4805a01eac8003608013c300ffcc804a0801931000b9880ac0800f4f001b3080180800133336f00808c92c678001c08359dd00015080440804f8100782880940804997000600800c1c94b80002080051b0adc9c801c085751b00030c807adb64a8000c080010f03b1e080360801849093cdc804c04091400c2080611b018cf885f40816f69000310808225fdc40048081f3bb0001d480a80618fc0026080007f6f13008018081fd2700043080400822d1b0002108024080074539e0288060080013703a54880489071b8007ab23a6c000603af48001c137280001e08ba6b5000024802c49c934006054c18400841358e400c60802831013a9881ba080024b00f744801414d73c001c095b16500000c80240800f530513e4804a08101bf005428800a,
  0x3eb59c00e40286a400360850641000030801805e02000026428b4007008221450003248026080010704d5308064080659301e258806e1658b4009a080959b00064882160800a630093fc81220806ac9021f3880160ba66c00363b15700036080474b00063c80de080a3db00043880a82c830800020b7b74005a78046001021467f4001608011ef0737d08018080010700fd8080c208009550237c48066024590000c080628d002d688024b1a090000a0800a7f030984803608201d70001b08042080365302490c802008011d7363e5481260800f0d42f6408054080b0e90004788408080dbcb0007a880840cfb8000dc09434250000188044080020b0de940803c080189b0025a880400889efd0000d8808636efe40006080031300cd90809408000a702467880240800089043ec08042328f14007e0b694000180805111001cb080680806ac1000bc0806004f180000408000130e13788066,
  0x8002bd01aa4081c60826f0f00032480cc0818041002a0c80540805a1300e72480060800d4f001bd880184faa78007408003e51e42b082d6080071f006a6c805408008c3004b5c800408009854f224c80a8080051501476c80620809e33004960804212acac000419c50c002c0ba9ab1000004801c1cfb9c006c01cfbc0002080610f003cc8800a080015d01e3fc802a0800e7d03090080962e5f24002a04518000321ebf14000a12913800aa08008cb01bb74848608072e30004a882c408004fd6762e080160810f7b0002f48042080a14100e9d0802a2d7ddc0012080003b0a3c68801e538a4c00420f2658003810c228001202f90c000a0800283008d308032089202300007480040800d3f002784803c1aa60c00ec02a0ac00a20801e71029950802208001c907f434801a08018fd00b9c880040c7170003c29791800143d9d500024080051bb8f3a88048029998000a,
  0x1ea0dc004808003ad02f87c803c63fc94000c081d861000404803c08015cd0016f480880cb46c0018080007f1f6b6c804a08006070673d080240800ceb0048e88040080015d0ca0988002080819d0015f4803008099d7006a4c80060439d8009c080157f0f4c40807c08666d1000048802427d080002c080274d00447880ba080052f582014802224f690023a201d8c0486081c5df0004508026d306e40052043b00005676c2f4001e081a7ad000268800a08334ed00015c802a0f393000620802581000934801e0803805006f10805a2fb6cc008805cacc001205a7380014080032900652080120804c1b00060480a85acc7c0006da4220002e08000712923a4800e0aca62500000880300539180082082283b0003b48006b61fd8001a07cfcc00120800f0b01fe208010d343400024080028d0088f8806808001910173088040080524b0017b8808c08083350002b080a8,
  0x342d5000a408074dd004e6880ac08000e31e2c10817608002a5015164802423a424003ab4bad8001a0242740030080a80b0002fc801e176108003c0802a8b0011c0803408003d1080076d0074e9003c08013af0403e0804a03056c004c080001f08000f10d4dcd007e0a4718042e08013070100f480c60816abf000d10805208a0a350000b480080800d3f3ee69c80160801727002c10804e08011fb052fec80208200640070080109301029c80f608d2e39000018800608c45bb000024801a0801297001888800c078650005a03885400460800db7054c3080782ec74000501e57a001aa0807dfb0018ac80880b139c00d8080e17f00560480c2080154102ada8803c082718d0001f0803002c3b000700348300068080a4930013008024020f180004080033b04a0d080360800239007fa485c40800c5f171dd4803e081ca150001408022080483d001cec80260800373005390807608000c104a40c800c08dd440008,
  0x801afb00170480020226f00064080023900b0b8805a0906b4700003c804820000074eab6c8060084273300027c800208003590f8d4081060800d2d24b55c804808991c0036080006708001510c199900020a24f40082080fbb1000c3080c203943c007e4f79f0001c0801d1b0f286880b40800685002c70802426b428034e080057702cde4822408001a506a1d4802a08109c9002530803a2b98240158080048b38a59c800a0583f8000808027950007a8801c4024b00002083c07900058c801208154930009f880160800e1d0404ac8002080463d0076a88010080156507fc68802c1121c0002e08e318b000024809007eec4002608074b90018388004065790000e0393940028d79c6402340800f250010ec82180eb42c00a608e320004401d7e8000c08009f533958080049c3f78002c026320004c44fb6800020841f3500008c8046080002f080011b726529003e067db40016,
  0x258844002e080771d0003c080a204643402be0800eb71f8a8080c803b0f00018080102b070fc0807008008410bd7e0805002a44000120805e0d0009f4801006c1bc0038080396b00364c8018414494004e0b27c00028081aaf70006f0809608000b505ae94801a080112d03017080220f43d4003804e194021c08011a700244c8082557460000e2357ec004e703ca8000403b3a0001e0a104c007e0846297000078800c080b50008c08007ed011d08806c05212002dc8163c8007008058c7002bf880a8080078d06019880020757e4001c2ea85c000c0804ac5028bfc804407172c004c025aac00360804f3f006dc8801208011690062ac800c05bf5c008c0471340046080cf9d0002e880241d8470001a09da2400120820429000188801008004eb023e0880180817d19000228805c080206508ddd080407766d0001e,
  0x241a8001202a3bc00360800d4f20b2988052080ed8b00093c80600801da70c948c8012080009d05e3b080060a3d1c00380805dad007b5c80220801675019fb0808021fb90003008001f70c391080220801dc5156354804a1804580022029f940014080380b0061c4805a0800185080051b02027900580800029080004fb96dd90110c117380384080078b0050e0802e080240b029b1480062397780032275804003a080012508002090107a100b00802635001640802aa263040070080621700a0bc8048080030538bfd482de03ba4000360802b3100052c803a4f6e60004e180384000608000b5017a188018080047f8d5b988002094a1e7000014803c08001cd010504804608000c5038b80801205ae1c003e066da0001e08007cd6d8db48034085a571000054800608008050081908042080a349005f1c802ca79ce40022080016715d1d08084080475104ccc8820414820000d45ea198001630d35c00c8,
  0xb3dd400400801105009d14805a601a1000140800fd9001da8803a065d9c005431ac94001a0800407080047f0040d90094036a5000b4080090503d578803e783dcc01600d9824027608001911dfdc0805a08041ab005d9c802008003fd003f8c80220e8a880042046374001a0800a390e7310801803eb6000f6080507100116c801e08027b90052a8829808004a9016578801408702d7000020804034c320007202928c006c081d20100021c800e48f8080030092d58000c080d81100031080100805c7d0002d0802c07bab800225c4ffc002c08002c525d9b4801c049494008a201f3000329b3c9c004205af58002806be380044080175d00133080ba0800edb00151c81b4080043f15ecc482340cf0cc000e0800377b74870804608043e70021e4809603e0b8008a08001df4f4ebc817c08ce99900001480820807d8d000e888018408ac80038,
  0x1b0900072d97784002080705c001e0814e73000170806c2ea408001c05a3c0002a0809c0100098480300800ffd000e4c800e0c99d0007c080071f021df8803e1a8de4012c8d5464000c4d977c00480804cf1008144803a01b67804b67b08c401bc084f8e50000e4801a0803e1d051bb080060804d5900f644805802409c00140851d4001e05c83000940814cc9000258803c1ddb70000e08159c10000f480420800d2b0048d08040239e5000ba08006a30292d4800e08000b3080026902bf01005808153b9000930806e0807dad000274803a0800047080008b1c4d01006208ac3fd00001c800c08006a13ab8bc801612ce580038aade180034061da0009e08687650000348190455a8403b001e50c00121471c00082080006b18e5d4806208002c5de1be88052080af0900102c8036080303b001cf8809241b3c4015c73fc24009a4001e8001a,
  0x80061f2ca67c805a08045c7000580800a319a1c0048080461300f72c804a02ccc8000c080137b08c0508052b74b3c001e0800259022e3080ce3731d40136080007f03c468807408041770004a080b40803761018a28809608002091a10dc840e080044f1df57080c0080240b007ed080cc04cd78005a71d8b4005208d54000200807211005b008030636aa00016080103f00231c800c4cb7140044b51204002aaee380004cb372e8000c083ba7300015080303a31d00012080016f05790c80240800e87003984806c7bfb3400961a8e0000480800b8d693ff0805408027d10c1c38803c028e9000c27fa374000a0f90a8001e899c4c00600802bcd017604801e0800c83103f808054080585b00283880840831805000210811608205af00010c85f208004a30206408086022ebc002a0800b47013ba08018080138b00b390800a08011c31028c480120a1b380024,
  0x9503400964e5b50000208083e7000a648054091304000478ee2c000c05931c002c0acc54020e11fa30017a02865c001a080b5bb001e088024469100004822b1d0004608318b300011480060807673000828802008000a305af288048084fa710001588016083074500045c802c336b9c00480801537006194807c0800ef904c25480ae080385300d26080240800407004cc88080d1b85800820806ceb00048c803e0803c89003c688012080017b0369a4802a08022b700eda081ea04ea1400261e9dc000460802d1f00ef94801a08b83cf000080803c08004d571fc9880700e2338005408000c10800139048d81001a08000b31b8a1480400806ac901403480b047395c04b40b1d2c001a026570001208009c7043b8c800c25bb74003a179a60006e08026c90c1654800441ff9400240fafbc00360800859106b18802402d0c0007208001372676e48014,
  0x80102506ab5480e02ad9dc02580b7e1400fa080033b012e28802a08018c1002db4803008030cb0477e48086080007f0229b8800c08002e30800397006981002208009ef00282c803609d950000214fb64003a080269b0526c880420801c55138aec80540ffeac008c043edc005a30436003b2080296906c42c8006081005d0006308012080357b0028ec8008080013d082b0480162b1370001a08003370150ac804c0809d2700108c80123280e0005c083da5d00050880d2080153d1e9a348058889644000808015c1001f0480d608025190010c8822e08492a1000054809c08895450000248032096d597000020802a0803d1f0511e480120868f4d000038800408030ef003ae0805c0803ae100b21880a8080d42f008108801c08009f56db960811a4fd0ac035c080280703ff0480240800b7b29634480360800f2500388080a05f10c0000808248f5000730802208007510025d4800e080006708000e3176d11008408052730008988030081b5650001a88046,
  0x80011b012cf0806e085367d000154805208005f307ec3080ec0593c8002e0eae64001408077cf000ea4800678197800dc08c190010808005a75d63c081bc16e9480086a45edc00280800907003fb4800810994c005a2e00b8003a0ba264039008168ef00111c800e4a6bd8001e1fd75c00400822555000174803c080020b03a4ac801a03ce5000060ec5f4001c102a2c0050030c5c000c08002a5181b7c8096080708d000a2880540800cb50178c080060829c0f00049c80120800d030af670800c081a9c90002f8805241679c005608a418001e080a2a9000164801819415c006408016550043a48024124944006004c40400920800f17042dd8801203448c009a0800eed00d65080666e07cc02ea080006d08006b902cfb1000a08019b50021fc8014a628a40064080a039000744803e0800bb900155080480343c00060081b000022,
  0x24b2000100803517028c8080269f9664000404cf1401a408016ed044f94806c16db2c003c080049302f81480123cb67000180801bef0d5240805641f42c004608006a3397bd8802a9aa7cc0002080035b00ec50802a0802c230aeee4804c0cd88400145e28ec00287ea4dc000c0800bc300cdbc80303eef2c0018084a90300045c8008081bfe50005d4803a08138110001e080d230393c004e08132cd000f6080969f1254003682e228001206642c00720801549001bc08024080007108000a7114a690030080127d004b18809604d06400180f97d400140800a130018148028051d5c001208124750005a08098080031300daf0801c080153d300138817a03fc84000208023c504a9c082b285242400cc02b9fc003a074af000b091ba10007230852400b2080007f08000950ac00900de0b0604003c080038b08004690073d500d408c084002e,
  0x800f6b001a0480aa039418025c080013d08001eb067da100120800599008f04801a065438003401c020003069abc000020802a0102e5f4805896d1940002080012503d4788030d254b800c40895ff3000060801408005d50b0ee88096080c6550001e480180800b230a2c7c802e0800115019bc08054082554d000108801413c25000040823da1000798802401eba0002008002ab00e7e080ae080285b0010fc80a68ede38008c080871d004ba0832a08028490c970c81600c4f440224080005302b0ac804608212b3000078806c0800469005a608024026bf8000e08481db00043c80d2d8b638003c36c0a0002a08028510ae4848012051818001608242cb0008ac805408025b103d08c80080826fe90000d4802a0800b7b43ccd080542e99280004053400005a195774006c08006475b8eac8002086bc9b0000708010045390012608000ef080010f0422f5004408013c305788c844a0240980024,
  0xe75e0005413bb3801780c93d801f40817c950000a0809405f718008c08022e1001420806608008c3002e0480ea080045500ff8081f8088aef500007080ea03841c0058082061d00120c80300808105000bc4802003113c008e60a110003c0901a23000018806608000df0148a4803027c474000613866000060332c4008004c0b40048080041903a7448004080121d00d4ac81fe265b000084081f0390007f8800801c35802a40800815002220802608009c70261dc800604c688003c08002c501735080520801d7d0010a480141ebcd400221331400234080020b918df880686cb1880016086311500018c803c0800aab0022d480680bb2040004ce03f400120812eef001338800808e5e8007c1b6720000c0801147008928815008a6d8003e0984dc002a3ddd9800460807255000d4480381f63dc000c0800edb29f8dc82ec,
  0x1ea900052079cd4006609e9a0006e080003d08000ad0d030d00ee035c28008a080275300267c809c1d6a54000e12a640004808000e308002cf0972710054cae44800300801ddb00212880301dcd38007c080cf79000210800e0c303400722ce310000c0807a15000248802801cff800061a6b5c009825571c00a6a3f9e0016a08000673d15e4800a0e3f580002080078b00496c802a08024b50180e080220802027000dbc80a40655b402b01db71c003ccf510c000e0801b6b001f6080601833a000542785b8000a08006790eefa4801865f7cc003c0885d7500005480420815ce50000d8800801a7f8000c080098f0198d0801e6956ec00a00f19d4003c082211b0002f48014080059300b224805e080d4c5000978803c083a2fb000300804208029470a1f6480560803af30011308030a19b1000040800313023ce8802601defc001e,
  0x80004f080010f061b2100be080615700030c8086783f28006008007f700381880160808e7f000204800604fb60001eb5dd540002080044500b72080ac080092300ff18808a0801003015fcc804408017cb0bbe348054d709d4001c080ed5500030c804abed158000a9295740044080642b0011d48010433f2c00aa2e373801360802cb7006a448018080679100c1a4800808030a300ee348040161274001a0417f8002a32a2ec001e080085f0422c882fa03007c03280ba5dc008a66c7e000de084db8b000174802a080201d00dbf080261ec8fc0024080044901879c80182c636c001c0800137015c0c802a08027b30324c08044080227300e498801c080065b07b60080200274c0004008038c500bac08036080a72300ab6c801408000f106b6ec8016080061f0052808084080eb09000108809608009f706678c809801ef340100051b9402be01cce000de080020b05925c804a,
  0x8001bb2863008012080d20d0005148022521fb8001208001190ef244801e08041ef026da880080977980022080c09b00435c80780800bf50257dc803207f45000640803d2d0034988018080004f08000891dd2b9002a0800233a592f480500bd77c001e08058ff005438803c04c630004804f520001c08bb103000078808c0800b3f00d9d0803c080452b05070881e40808ce9000330809c08180af000ac8839603036c002a0c78a8003e11307400340817239001974801e08000a3124d8881442207d000240800f4304b58880600800acf52ff0880aa020a44003c0621740018c9d15c001e2d39b0001e080e9a10008e4804208000e52de0b0801c0804fcf0098e88038100003d262fb8804c08128890002d08014c7b1b80084080002f08000654d0901000c0c3808006c0ad6f0001205e6b4003408016db007be480d4080068501f4d483600b9b3c025c2d170400380217cc002a,
  0x4956c4008208012af00df9880780804ce1000618800c08016f70d6f8080305b13a0000e08007090056fc80424a2180001c06e688003c7911f000020800eb9004ed480182c5d9c004c110f1c005418582c01826eed0802fa0a82a4006a080042704a670800650d81c001a080017b39cf108076ae4ca4003c43965c005a8b1e68007801cd58002a96e7cc018e0800241006b1881560806e8100a24480660802e010052a0801e0801fd300914c802808002a100bb148044059614005e0e9730000e08017c901328c800a43e1e000060801f9700195c801407654c003ac89a1800b40801aab01f5f0805a8f372400da0328e80016090fe40014080244d05768c80060f32a8000a0fc72c00363cb8f8000ca55c700060023af0052abfbec400de0cfe60016808614cf00007080a8,
  0x81e23900084080e60815f850011fc80726859900420096022f00001081c601f014001a0801feb0623f08004154c98000e03be1c004c106cd40002083c661000050801609f052b00000c80660803be1000ee8801e6b1abc004a0487b8002a820eec00340818ebf001ecc80c6c042c00048080a931000f3080260805d67003b2480360803e570004b8802e08000ad022f7483c808cda8f00002c828e08005cb0105d0809c2143480004080004909945080420800923002eec805a08002cf085d88800c023820000c08002bd04f008800c0c7410001e080d2350001d4806c08170db001d64804408011832641848070080115900222c805c0777dc00100809f6100021c801825b204003c096e04700000c801208023c902991080080832d55000500805a31971400cc14f45c00460800dd5001578801a086dbc000a08003e569e6a08030083580003e1df54c001e0c5a58001e,
  0x8000e50dfcdc801ebe6b580054080648d0004d0801e1eb00c000a0800425098340802c023dc8004208019c718157c80120808687003640804208722400a027c3cc009024bc1c004e080007119f14080c2848e6c002e08002cf38676080f8025f9000ae080ad5f000704809c0800eed008aec800a08003df1ce618803208004c1003f048010037e0c001a080009d0262f0808208002dd01b60c80680801ce1000a3480060359300052083532d00011481106ee594014ab13ae803dc080d6c3000120803808017b922535080880800281525420800603a50c003075438c0006080072700abd8801811fe38001e08011a700adf48002033248004808004cd006cf8802808002930258a880302a1db800480b3118000208084a900b92c804208006fb002c608066080005903ffdc80c6cf695800d003682800660803c6b007224800808063b300046480640805f6500039c8042,
  0x24e588000408c76b100009080240805db9015408803208000e504cb5c805a08197870001d0801801f28000a00d43400054727e48003c96312000441b5b480012080e4550003a4805a0800305015d40801808082c7003eb080064a6d1400d208004fd0042a080820a8aec02e40800fbb01b9c481c63e1d38002408191dd0024c08002080031356d48480a80878ef30001ac800a0806f170004f880140a88b00046080028757791482220e35200018b955900014080f341004a4880360800dab4535cc80c00c0b9c002e0e9340002a08004fd24114c802a090f11d0000188038080bafd00020880520803d1f0018e480422fcd000024b09c8800140b56f0003a08005770094a4806006c5f4001abf4cb800a00532f8014a08a03c039e08070ed000a78800c080881f000200803402b158000e10777c0028080028100f4448002080013308001e70157e9005a,
  0x800b158d9300808008005e70184008010125d6000681d2eb0004c080a10f002dd880b611fc7400522e3c3800e40800209092d608012080beb5004df4800e08008294cf4e080301b2600003c080eaeb000118801254322c001808187490000c4803a6311400008083a0b50003d0805a0802a9700083c80420811fa50000e8814806c0d806026490c4000c0803923001b74802803cf0c000809dc9c002208119e7000138800802324800344934d00038021340002803aa70001e080078d8028848048080552b00f36c807a080a39f000a1080220854f4000e070eb000760801837071afc8044036d0c00340860f0100012c802a0800b2d10b1e0804e04392c0068a1f30c006c0801b3109d60480240802f83023a4c813845d18401cc080025f0ffb7c817a6b1a38025819f06800b0190288000a0800257034ee48012124a10005c,
  0x23928002cb4e090002a2e18940022080020954a848807e359a54004a8971a8008e0420cc00360809a4b00036080140e47b8002808002f90d3998805008008410030f8804e080139107e37c8052080022d149a7880b4083f5bd0002a081704ba9c001920807e43000efc8256082207b00135081280802e19000da080100800463087d80801e080134f001c2c806c1a871c0032065db8000610cbbc00640800097018c0c804a08001b1080022d0b4f210070bf82c0000801cf3000100800607007230808c080004f0800257081de900422a887c001860b89c005e03c3d801e60296340234b3befc00380ad104004804879c0076080277300220880cc6d50900014894a88002e0803215000ccc801408107c300434c80243750ac008a080bbf9004b88804e0558ac0066066ca000302af080002808002413ec790800e09d694000a,
  0x80089f027774809e08000e500f8908060080139f00f1d08006081d64d000094803a01f290001e916c14000c080078b01860c8038087161d0000648036047c80002408036cd0033b880ae0867de3000034800605bf90000c088d19300003880c60852991000334810c5b86fc009208040250051b082e80f4fa00028396f30000642eff400120807a9f00162080120800f4701b3b48066b7d8f0003804cac000d80286f002c43f6f5800c006bfc8000a06825c00123a0bf0001208000c708001152fddd500300f0fe400360848007000060801a0811f4b0000f48004080022d815d0c80140870c9f00010c800c0815a0f0003bc803a080038f0c969080241e7368001a78d29400a608002e71623a88122026da402da080003d080004904209100d2080397900989480140293740022080020b080049d007861001a08001f7059f7482ee08021850e7ef0806408010e70048a8801208004fd90cd5c801e,
  0x801cf3016bfc8012030a08007802cbf802280800119080026901858902ac41ff40002c080266f0ed1b880189559a80010096f367000018805608043cf00370c8024080023308002f9007d3d000c0b7eec00160802195000ae0801404c208004c08000bf02ac60806e08017a503ecec80160800277007c98805a080050300347482be08ca1bd00004880680806b9500044880060584ec0018cd50a4000659cbf000188baea0001808074e10007f08012080476f0006048004081147100168c80141cbae4000608003df09ba50801c0802a1300a42880480801f51002508803225ca2400d66fbfb8008002fc48000a0801d21017cf4812c080feb30005048020098174002e08003c70800425003b1100020807d7500376c8024081154f00173c80ca02391001a408001c102cf8880c2b860e400a6450768006201bf5c002e0a11d8022208070c3000384803c08003fd2b96d48014082ed5300058c8004,
  0x802f7d000b1c801e08003df29a30080062a1134003e77954800840805bfd001eb0803a0800133062d54808a08002b3005598801813c368001e083409300005480aa065ea8005808001b100c64881ce097674001213b7f800200800089a49d8880121915040054a1eb140022489ca800ba08032c90033848206080220300b558800a1b9174000808000711911bc800c0801039527ecc801009a0fc900000c801e12141000140807e0500312880f40803e650069c08092080016f01ea2482460807e2f00055080c0080241900ca90800c06f21800040a60b0002408066010030a880e6080d2830005ec800408259c005a0802ee7000c6080200991600190080009508001eb01a0410066080229102b0bc80d8081033900248480b008fd4fb00001c800408003b300b634807e08001f70602a0800e081b67900037c8024021f7400360800edb003af080100d3d70002c0357880060035768002e,
  0x801d2100ae0880340800dfd1656c08020507100001608014210037bc800601bcd800140b3060001808094450008308054080a6ff000298803605c41c00ac0800101080071300efdd01080c456c01da08000830cfcc0821e08002d71be50c80761000049a20c18803c080056517bda080483b4e10027c080028708008ad005d4900bc17e0a000040800b7b1efc48803208018a700595c8046080105100c6d8801402fc80003c0809881001cd8800608001750714c48052080067905db88802006855800060802a6d0084ec80a00800fe90312b4801a08001370352488010081a0cf000258800208428950000748046bbc51800aa08002692044ac836c0eb7a400966cfd3000345dce8800d208009492e110c80140803599034454806408004e1362f7c808aa93980003e080cc4100797c8016033ee8001e081d25d00024c801e08016e10ae4e08146022c0c009601d33801da0800fb5019504808ad1f4200052,
  0x8002bd05a90880a8080074f8f0db8800a0793ec000c03411c002a08077c5000dc880300800acf0bd1988030080443f00052880080800dd5002188801808003473737a880122202f400181c7eb4009a02a390009822f2e00004080005908a288800608033830465b4802a0815ee9000a3880c0082739d0000d884740881e5d000030835a08001c108005a700c93d0012508bd80012022ddc0032080aba7008590801840a7800006080d98b000644800616c3e800240800511ab3a60800c541b980016cf2d3c00566d17d0000a092d240066080051b0b9a30801a0edb54002408e03400181b3cd400420800709006520803010e04000dc05545800ce08006df532954800a759b88014c069dc000280800a1f002df080b60800f5301fa848358080013d13854c806e06480800dc05a5400014080c07f0018e8800408047fb0399f08066039d5c000e,
  0x1bac4000a081405900019880660801f1b057684800222865800488571e8006a080007f08000efaa3f3500120dd730001e02af24003c1b2bbc0038080044905bfb4801c03084c00240834fe10000cc81564f5f60012e5f3e9c00280800061bb358480ce080030502c188814e0802fe70008c483e40801723005124800208ac50001cd77138000e14374c000a0518b8003210067c003403c8f4003c08115c00440a21b4000c0800aedb48a7c801e0473f8005e06dee4004a3ef27800640225900008080025f0352008046a0bf5400800338cc00f408000fb013464805001ad4401e62d54200348032b70022243b524001026549400120271f8000229fb6c003cc0da8c005e08003730bb110803c0807027000eb8806c080023908002dd00cd810006062004005a0808ddf0087c0802c,
  0xd81200020ab4f714003608038ff00048080022c1014000c082a97900022c80240823d7100011c8016a73eb002d0080319100087081ee1752ac00106fa4dc0008080013302c1bc80465fcfe8000e08025f901e694802a90bd580090038578007e32093c003634b14000f60cf7e4002e0802197000708800208000c13617cc8024a34bc4012c080060d24c34c80d6d22118009c08004fd0075f0800201b2ec0028b165ac001e080478302a12080120a2e6400562bd5f0000403cd080002080157f001a54803408005fbacd214807e2c29e00066dd93340008cb604400060e555800a00800a63046518806829675800521abe54008ca7033c00841da1c4008a035570032a0806ffd006e8c8348080336b03cc1c800c08091030085c4802808030710004bc801e080032b08008290054a900065d120c0050,
  0xad580045cdce1c8000e08000b50148e480309d93fc001c080a1a500056480b6080bd590005f8801c0821f730000f0802a080076100c4d48006080048100d770803201ca3c002a38f5b800220800b93001c4480320f8fb0004c06cb880062d1672c000c16c5ec00540801ea1006b5480120800133d57f90803009623000120800cc705789c80ba082060f00042882760813a0300016c80dc121a94003c08035330005948030080051118e07c80c832c3440460080158f072b1c8012339d9800440806b39007600800404bfa8000c0a0f20000e0834997000214802e0805507010a28802614f6ec00100802033008004800c08047b100b61c8020081a98f00149c804e026ea800280802da1092fb8800e080686b01cab48006080615b002e90808a9f49f4002a37c28800300271a8000c3ec650001c03fe88003801fc88001c080004308000bf0637510168,
  0x803db5022c48800a08110c900125480200cb0fc008a08027550040d08004105558017c026270003a080057700db24802a08008c30342a8805c2cb4900018080074f076b80800a06e9f400180d3fbc003c08002e701362c8006092e437000018800e0426c400060278f0002208002dd022cec80020800b15002948807813374800ba083b13b00017c80be0833acf0008e884823f952c007208406f7000080801608098b9001194804e08003771c6548802c192460003c32e9d8002e080045d00ab0c801e05a570003e08009f50018ec808a01dfc000be2665d40038080eb010020548012080277f000770806c08007b55539a8800a5b845c0008080135701138480462b61b8004808006d9b86c08802602fa1400a6080098f002700801806fff0005c551c98001e0a751c0016c0843000c658d61c006e0802af1000fc880e808499750001c880fc,
  0xc4836000421000025080008b0cdbe5003c14a504000e144b08001e04bc7c002a0818f590014f8805a08010f10528bc801c0803401002fc480aa080055706bb2880a0080006502f178823c102f40005410bc6800540709f0003a08043bd013c2c800808030850125bc8006080116917f960802e4fcc5c0078056d24007808755390000b480366c5e38003c08003d1004bc0804206dfec000e0832e07000260803c0800d870416d88028080058100f01880080819f510003c880ac080026b03747080800f2ab0000c01df98002852ee5800180801a51004c08808607822400d80800823002024802e080181300444080c875e03001b401a1a801080800fd1001de88260083c737000068800608038d700205c800c3323a4007208f65000040800a13041e6880ae0850c9b0000e4803c02433c001e4cd8c800840800b6f00489080ae0322a4003c0203ac0032,
  0x801127029ab48032c32a10008208092b9000264802a25dc58003e218f5c00060800623003d10802a10859c001806ca24003004ec7c011e08002770095d080fe09058401241aefbc0014080c03100028c80a8a2c9c4006c13e3a4001e2e0ea000363275fc000417b97400c03bb0140044081a2f30017a48064045e64001e083b9410002a080605414a001b20801b8300773c81ea080a5e30005b8803c043c50000c08001fd30ec88806808002f900f2c8801c96d41000120bccdc00320791a8005e08001b701cc5c802c7670cc00902b727c004e08000670228588220031638004489149000a2cf9c14013074e89c01bc039f24001208002f5039d50809808010c9003c4080a0080a691000180827208002ef09dcb4800610c0f0000a080058f066e4c8012062a180026025d140016,
  0x816c43001d2880320a01bc0042080068385f570800c9ed21800c61dfb6402e214b168004c0202500018048b40001a02689c001c0809b590001d4802009c646500001c813e06839800a20bb87403b405a7cc001c08003f500a5b480440800d0f002af480100832485000054801818df740020430ef4001c0800db76b355c800e080169f002b88800a03183c001e1159c80006282da4000608fbe0004e08002770163a48030d8b724002a08001fd4df070803c08023e3003bb88044081f3730009b080127dce1c009608039910004408208080ceb700015080ba080013d08001cd02e52501d00bf9bc00ba6e8b980030080016f011ed880280276a8002a080346d06e10c80500709c4003001b95c01a20812a01000d208180d428600026080052f003904804e0b03d800160802f57016fec803e5d6cb0004c0804e3d0025f88012,
  0x2dd60041a0809ebf0010dc81c0080010f080015b030a5d008403f3b400fc0800443135ad4803c08717cb00008480260305f8001c080004f4efed0800e0fc25c00e20941100080089e91b0000d080400ff6f0004e080067900245480540802af1016974803203add800100a93080018,
]

theorem S0 : RSFrame.seg 52999902000000 52999902997172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014414104510404514004014510404510404114110000004404100500504114014114100400114400014410104504410114500105451414004551504554004450510505551455155150455514454110550514155051554451550514414115450541415451155550115455415555451554555411455550555555455555545555555555555551515545554454555555555455555551555555551455510555455514551551555555554555555541555555555555551455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999901991808 0x0 D0 8543 = true := by decide +kernel

theorem F : RSFrame.finOK 52999902000000 52999903000000 52999902997172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014414104510404514004014510404510404114110000004404100500504114014114100400114400014410104504410114500105451414004551504554004450510505551455155150455514454110550514155051554451550514414115450541415451155550115455415555451554555411455550555555455555545555555555555551515545554454555555555455555551555555551455510555455514551551555555554555555541555555555555551455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999902 * 1000000 ≤ n → n < 52999903 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999902000000 52999901991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999902 <= b) (hhi : b < 52999903) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999902 52999903 RSData.cov b hb hlo hhi
