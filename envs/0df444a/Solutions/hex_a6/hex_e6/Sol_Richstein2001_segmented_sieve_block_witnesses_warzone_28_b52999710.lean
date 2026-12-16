-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999710
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:29.363528+00:00
-- url     : https://prove2.me/submissions/69493f82-1f85-4928-b9e9-7ab369a9be73

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999710. Every even n in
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
  0x8000a30232dc800a080055d008cb880300801079003318800c080016102d24080121bd1f4000e08000e303b800800a084f895000174802c5a5bac00ba08001eb3d0060802e0800a8b01e834806c3d2d5c000e084401d00011080a208032b702bf94800a08002390f5058804405833000340805da900049880624a66740028080b9a70010d4809808036e301dcbc806454ff840324080446f000f0c849809af8c0006d2d18800263204f4001808319a5000344808e0800eed0e496080a40800593b88278800a0379a40038080470f00df9480121622f000420cd61c00a205fb1800ae0803c6b0008148058080015108002a10574d5002626a070001c08000711be98880146311f0006a57a9d4000e0860cef00010080180808bfd011230801c090df80008083018b0003b880660d712c00162b3f500038128560009c04e30800121cf8ac0046079f381620,
  0x38aa803621845140280ce00dc0270081c3390000fc80020827c05000080800a1a337c00b408744590001bc801408020a1008aec803608001b701d570804608008e1002afc804a15f0d0001c4eb1780030179ce800060800511046dc480560800bcf05c300800c134f08001e08000c10191e4807e45107000280307e00074080c2e30074388054080148d0173b08016b3b4c4001427f934002808a6ea100003c80aa05b92800360dd20400280800167110ff4804a08012970073d880ae3b5444001e182570002e08038dd00177c853ca1b964028e08004d500fd00802a0808d79000c0480045e212c007e0801b4f070ea8805a15df5c000608000ad398e38801408003d72407c0807008098b1000ea08002064da400d0080875b001134802a0804a03016218802401c7a0000e0805f5d00d25c801e6756f8002808050ed0086e880a827fe58006e,
  0x810a4b000a68800e01fbf40004080035900e55c802a0811c3b000540801208000ad021ccc804206f1c8003c0800b110ad3a0802c9e4da800c408010b1001bc0804208006d303f68480620a69e39000008802808009c7002d488042080b08d003d44804208004c101b0608008080184d01bdd08148080001d08000ada0500103b00811b2d0001a0800408032cb003588800e01f0fc00a601ba50004a08b723900002c801c08009fd005e74800208004696bbd608066080038f0040cc8222080003508001af049611014a0800dbd04946c8096080323509bff0803a0800f2500762c806008006fb4328c4800610001a301815080364139ac000e0803145020348802808066b90004c88024080164f01ac10807e2ccf7c006c04b35400500800d13277bec809a0d492800203df3e8004e080002b072e44806008003a9004ef48064080254b01a45481460d2ba800540217d0009a04155c00b00800977002f14802a0800b6500a0788016081b947000cfc805a,
  0x34fec00420802bf90965d08072223d1c00c80846c430001ac801208237430010188034080011901fa70802a08022e50006fc801415bd74024408001bb02580c80c608000d30e28c0803c080038b01e9788002087763b00011c80040807e43001c74802a108768002c08009f700a27080240e10c80004630cc0002607d63c00120807dd500091083ba03ca34036608030c7001250804e0806703010e7c807e12abe8002ab0bfe4001c713454003808016bd00190c801004d5440008082767f0003bc800a78835800320800bfb340b4c805e0935d0900001880380803d21024e1880406bb338015c0809527000a508072081a54300042c80800d871c0028b7147c005a026b980078d4d318002a0fc02400626248800048080074511db30810e0d5e2c0004080ee49001fd481fa0807721003158804608097c300f84c800802bc0c00e20448c80060,
  0x3c6078001a0800a9325fde480360253d8006408002b308002ef011461001a081dbbd00089c809c01d114000a08013273a30e0806202bacc002a080010d183aa881a8661c98029a08004fd00657c804a1c04b0045414eb1800d23ac6bc000c0a2cb40056080089b007b20806c2b986800520801e89172c4480360911523000048802421e4900032052bd4003a080015d047bc880069b6eec004a081bf7900008880040800d00014080ef63006a28804253e6cc000c0808861004114808e080150b001710807a3d0b14018a0800971d34cb881c48cf14000be0805cf90006cc800c0800d7910e8dc80300800d2d31e1ec8008080986f000a5480660800827029270800c397e8800780800a3d0e29188028b88228005c0255200060c9e32000120e0d0400340818581000a1481b2080170f0515b084360801e3d001cec8002b1d2400030bb2e600046,
  0x2a62cc0246080028d086308800440c2000756080044304434c80060800647193c6880140801f01002f60809601cde40022083f661000090800c0802849002b6880502622980018080052714e5c880340893a0000e08028d5006224804c24606c0020080151706b0fc805208023b1002fe8800e112084000a08184fd0000d88066080076d08325c802001a6cc001c080213503c3fc803e0825109000c28801c08001cd00f1e080144eb67800fa0800fe9072204807202766000080807edf000790815008b91000b803618006c2080058100f52c805844c94c000808000a7053f2c800cd4f24c009608001df033748803001c858002208018b3047ab48030025fbc000c080228502634c801208004c1009948801e2799e40018080e14f00069c80320801a05007748805808117ef00073880420806ff1009a2c801e080181302a618800608005cb0320348008628d5c003a0800a610393788030,
  0x3d2b100054083cb800600800ceb0037c8803c083118d0002d0803603ce64002c08177110006d480229da4780012081503d0001a48122050e6000f008011270028008036ddc24c00400800347049f2c805a0801d23089d60808442ea7800120800a850015248024be0b6c001e2ebc90009c086c2b100016880085513c8004008003d1080043f008ce9000c08ed5bd00003081d008225bb000d1080060f3c74032a036ad003c00800185055f70803a1e060c000808418cd0003d480fa114798001e01c674004811ca54000c0800377025f5c806808c8ab300002c8018080754d003634809408128e1000fb4803010000a76b331c8018a94f1c000808029d500bbe4804e080363b032d50800a0800f6700132c800608002930066f08038199600003a08aa2ff00009c800c08376570000b4802c047d0400400800a7b20346c801e080010d02f1608090a734c00030080026503c5a08026,
  0x80707901abd4805008091c1002dbc803c04a62c00460800517549f00802408008f902089880d21d9c34001e080099b0021a881820800a6f34bc04814e083735d0007c8826608052c3001f1c801e81c6b0004c080a74d00373880060244bc004402ca8c006c0802e9307d834814215487800505e8c28004e58870c00640209f4003208233dd001040800408002bd011ad8802608004c70245b48016b2254000f808021c705c1108138081f7870001a080dc2b6ae800f01aa9d800420a76ac00c2080917b000440804c08004bd0048a88096080085f137a54830e570c2000100ca14000b6020ddc0136080006d4e25c8808c0851a5b0002308084183818000c080ca01006bb080300c6dd0001208111df0019b480700887eb30000fc804408002652da06480460804a7d0005288066b4a74c001a0801a3f07be18800610a51c029a0297e800582b9458000c,
  0x3f0d4003a0359b800180911c3500001880560802f290004e4800608159ad001af08024021a480082080164500adac808a0801795009c30800c3b91d8000e42effc01329300080016080346300341481ac105e3c002208039cd00693080420801e130c5634801e6425d0007a081c30d00059c8186080569b01b7d08190080066550f7908008080e2190047e0801208cf07900002c8070080036d00722480ea05d3d800081aecb8002e08010fd0142d4803e0800c610074e0803aa923840006080319f026d60806c08f8080218a3cce802400581a801ea080038f02c004801238f160001a0515e4005203a908012c051db000307bc1b00056080247f005b34800404c50c004201a448000e083400700005c817207a388001465c8d00096c5bb5c00a20801349002bc0802a08000e9017204802a0800239459658801008005d10c0eb8802a,
  0x80004707b048822a924b0c0058866d5400084e433c014a0803d7b000c808012080106905b91c8040a764540080d09d3c001c08009c70199a4803608116ab0000d8801e08240f70005ac808008000df0378ac8004080014b0136ec8036081193f000288804801a478002c080141b002720801808083cb009ad0818a441f6c0578047984000a0800923064c68801a080006508005ad06cc95001ea3fc88002e62a054004208011fb0978d8802008085ff007d18800c4769f000c40801f4b05e03880a8080134f0510488054080083f00f8d080121c7d0c001803312c003c024eac00ce08000ef080043f03bc19000a08003b30058d480f00802a8b006dec802a080003b238f80808001dd800090080d1590030e08006080565d0104b4803c05ff8c007c187ecc000e080017b31f4c8800c0800281064190814a0803e0903d52c80de01f6a0035808071c9005b50815e45b0a4004c107c940038,
  0x800a7b241e2480ec6701540088080c1ff0065ac80ba0800283028cf8811a08007270c72fc8002099f0ed0000108072058cfc007809cc5a700001c802857a10400209327f40082cecb38006808018f500c6088082080dabd000cfc8038035e1c000c9dfde400a611ef8000fe0800d3d01229c849006131400260a662f3000008800c17ed0000040251580116082eb130001e4806a082b2f700013880060801b6b00165c8038163654003608000830800095037f9100a05956b001ac08bf08900003880068ec8a4003405ba04004802fe44009208064850004308010be1c10001e06756c000e08000ad42651880520b0b44021c1f5324000c6b7474000608006f100aea88020080609d000578803008006bb08009a90024390078d02ba801bc083122300017082aa09a8cc00360ddd30001a79db6c00122acb9800b20da0340096,
  0x8078dd003dc88068203fa800e808000bf2ec908803c2234400134167c98004008001c12f4ca8802a0801c270b31e4807e0800a310fb0b8813e01a724014a45a45802fa080068300558c83560800d55789db8800605f5dc0036121ee00006080a039007e7c800a080079f0f5dc0800e7c58cc0010080096b89376c8044060f340036080e29d0003d080340802ba900f3a880381effc8000c08025d903aba0804c0801aa7007cf880480800359018c18800c08b7a0001408030fd002c08806c83ed20012a08004eb07746c809c369eac001a0801d5307c420800c082364d000188802a0807b0100040c80dc6327540134d765c40118080017f080019900c39d00ce06636801800800409056ee8845403f2a000122a50dc0048080092500f30c80080801ae3002584803ccde43c002a08007730034d0801804742000040801cb5001e1880a2080132d01377c803c07362c00fc,
  0x80338300070080ac047cb8011408000ef37fc8080500800167158560802206bd6c003208067df00ba58802208021e50028ec807840e72c00ce0800c5b002ae8804c080116f06e190801472ec7800180bbb38005e107a5400182068d4006c080017f009d44808a0805bd50017a0806060eee000320805fd50060ec804e0800115450da0802a0821bd50009f4800a08012d10258a8807201c95c002ac015c0010e0b32a400440901c6b00001c800c082d3dd00067c801e0c4658019240c99405dc08016970b0d04803028d3cc000a080263f003138800e080075100a96c808208590930000d8801808001b18deaa8803808100330002d880a073c84800a80800773002868800c08002f505601080ae1e6d14000e051bc8001e080048b021e74800608008dd008710802a70538c002808baf1f00003c80540801db700423c80120801ad501a3a080120856cf30000b4801882acc4005a,
  0x28f0400040806367001f448032083027b0005b080d808028510138a0800c283c2800460bf964008a08c358005c08000e501a59080960cf13400949d6374017c37770400fa0800071056610802c0acee8001c08031f700e6a08098083c500034080096b3f2088807208c922300009c805408768400aa479e1802f4084883f0001c0833002786000100800e570119408014167c18001c0802bcd00d0e0808c080161b013e588070080008b1f27c880ae080c27d00144c80543d39a4009829872c006c0800cbb001fac809c0802395001a2480a6080157f04f1288012082cedf00054c801801ea7400124d99a0000c080307d008a7880b60803bb7005aac80dc25a9c400120800ddb022c808002082762b00034c802808005e70774b480540c5d6c006806e4d400460222d80288080228503dd88814c642b80007e0819fbb00019481da0635900168,
  0x80040901358880523eb9d4000c19c464005a0804109001b18800e05552c00108c211c00247186bc004aadecf00004081165f0002e8801802f178001ed5bdfc001e232740007e3b6694003c080078b10cd34801842827401022ef6f8002c08019990262c0834c080063d0045488014b48e000082080009d0a005c822839f51c00cc080002508003d107592502e4080010d199b5c804022269c001433efd4002e0822f9d0001c88062050eb40010080006b0418448002080042dc6e620800cd966a80016080552b00087c806008000e903d64480301e7e240032c2cb88004203035c004e0808dc5007f888052181eb40044080e8a90016248030393d34014e0800c91010fb08116081d07b001b5c8082858660033608094a5000a5c800801d75c003c08000fb080044f015225001608001df08002cf038a01002c0c74d80066167bb40030,
  0x804ea100b1848006b027d000240adb38003e093074d0000448016473160006e080a42100386c8030080007108002ab14498d002401dc5c003608178cd001b50806a08be71100002485240806e9300025c8046080a0d9005f5880060803c5b0003fc8020080961f001c5480420800a396f3818801012c2b80254080071f01b670801c08026270087a8800e078ea400160800f95002610803808000972f8280807208024af018cd48040080020900fb1c800e08003d700800080160f9f540006080eb010059888018667e180006035afc00c608068bd022200804a0800eef030dac80780800397004ec4807e080006d0800167026c8100240809c010003588088080233507c2188518581a080042027344030c24845c00f00865bcf0001cc802a08005ab003f8880120604dc001c08001250800445025b55001e0806f17000ab0800c22a358008a082523b000984800617611800142c7f10001c05b3c80002085f66b000134807e,
  0x25b97800e408001bb2174108036080022d0800595008e2d01f8080094372dcd4819470fd2401660801a4d003fc081f4080010100f3e8810609ef26900000c80c0080041b080042d00552d000e0802dc7004450802a16f274006608000b52294f0807e0803daf003134804208001a3013030801c080120d0030788008b58a88001c080322905121080840340f8005c2e669000060f70c400065b19d8001c080026b00990080200809b45000d4080a60800b23063f9c811a869dc000f002412001b00803217025200832608fbfc3000014801e025eb800400e1948009608013570020f480aa0800dff001208801c08018130c9fc08044080578900af28800a08018b920457c8008bcf66c000c08dd24003008029c30040f4807e5a05e000ae080c82900270480b82e7b5c0024d31a2400f2026908000a345b34000808011391ccc0c810e21bd2800caa6bb34006208013f9001d3080fa,
  0x8948af00001c80225eca88006808000a70b6138801e7c2a3c00340801cb5000eac80180802905043d04800e0c03f800242925400004085acef0001c8800caed7a000120803dc900162c803e0847533000100802801d9100024080042d01afb880bc0f731000040800025080006b0b5d29002a0800db700342c808a08104f9000180804808475df000150805631081c000a3ffed007140801fa5015cd88080052648001608001671d7b3480800b0414000460f4a4003665b908003208026f50b62fc801e1ab4980028123f48001e08004c100492c800e0809133000620803c0800b890e72f880240806227001ee0801005304000440811e5d000178801c08024bb00438080aa30f05c001c03f8dc00380804f7b03a2748042150400002208072cb00027c80d2080009d79f728806e5c8abc0042306d58001c26bf80003c6db828000e34855c000a,
  0x20586c006e1389e8004608011390017c480203a435c0006080173321d180800c0802a6d001f888046ac980c009c3edfe4003c0267fc03ea08001390246a88062056804043c1058dc00506f87dc002406d8f4002e080046900fd68802c0afb800024080223902a818803a3f7614006e0dc3d800e4038720000c0c6cf8000a08004190208a48014080156502521c801008024190992348006080273703e5e080740600680018080023901cda8801e08040db01c3648010081c5bf00012c80669a30e00074637d78002e0822c150000fc802c0404cc0024081dfed000f04800a0866d01000048804404ed60004601a514001a08001a325856080780242b00024083d06f00006880a6080009d01f55481b20805a85000aa880ba0b1404037808007f783659c809010bcf4006406126c00b608031ed00e680808a08045a3014bc481b0,
  0x810823003cac80840800e71002c2c8010083108b000a1480140513c4005aaa16f8000408006cd1a259080180a584000600b088003bc08038b70086d8821c08006bb00a690819e1a9aec01304b90b4001a080b07d000700802202d75c0036093ed0006c08043af02e8d8806c080300d081ae0800e02971c008e094a28007e08004c70071ac800808003a969952c805e74e86000b6201b5400184b2aa40016087e113000078804408440d7000250801008227b90005d080120811c3f00027c805608c1a0003c0814141000c88803404c680051e19b96403841b394c005e47d480004edaa1440084038d6c000805933c000c080028300cf5c802208008f50254d0800e1340e4003a01c7a00020d192600094119b08003013f1e800060800d2107401c800e0800be9096890800c3df6a80028981048002a,
  0x8263b90007a480240bae34004804932c00124f4370006e0800869157c9c807c084f9af000204807806a0440020037b4c02da08032b707c0f880080a3525b00000880880b06b8034216f1c4009c120594000c08001b10156e480120838bab0000c0802a08adbff00003c800ebe7b9000640800d2b001b488060da4be8027e112654002e080a30100033080440ff6e8007e080010d0800167010bdd002e055950002c64c898005402fdd000760824a1900012c8072080008b021cc08114100001f4c1e688002062af4003c080a3e1000554802408006df00b0b480542978fc00be080683f0005d081a6080044f1ab3ac812030b38c033a6d57b0000c0814167000d98800c08001cf65a480805a080132d007e0c801a08000bf0800125017799002210ae74003e0808207005378801008004a30af5788020080bfad0001e88016081069300107480b01cda0400b22d7cf80086,
  0x26ee0001808004eb003330802a08210a100039c8014080306700101c800a6c2760007808122e7002af080622062e40250157bb400360800049040e60802c61fc4801781b5fb800b408e83000060817c63000954808008018d905f50c808e080011b01189881bc08002e7008a90807a0ef0ec0012080010707be6880a20800c5b009b3c826211b2f000680673a0001e5e2d1c003005e814000601abe800100803b21002538800608633e500003c801815d44c0062086b0f500018880062b04ec01b09221ec0040080263f0025a480140813cbb0000d4804e08199070001d880b40803d2d000440824608003a9010294801c0932c0100000c8006080b5fd0001b0804802436000b6221ac401ce08005031d74e880100800e710165a8803c0a104000301bbfa0000608000bf0800985014c4d0038080020902b7b4800c0807f430001dc80660ae40000360823e210005748004,
  0x800c410071fc803a0806983000300800e080069d00435480280319ec005a0806b9f005ee080500800a61de16408078084eb00070080013330189080e00800a490227b0806035537002920803ba5000a5c803e0745d002f4080155f0075f881f6080e423000354801e08029e3005ac0801e08006070028ec808a08009890087f080260d7f0c002a2143f0000403880800540800eb900156080180800287082590800604005c000cb56ecc000e0808d4100193080b805b5c001ee59452c001e08f9aaf000058805208029ab004944802603f69801003201d800560800ac101946c802e08047bf000ff08050024130002a080a829001dd4807608006ad0192308044080877f00035883a815822800220202a4003e04580800fc0801343015bc0800ca609b800885e51c8003c162f6000180800bf5a870b08032080526100047c800a0800427006b8880620806ff70005e4806a,
  0x115a6c00780800b6f009344805a080102b0013d8805801c57800180800af301fd58801e08001670180b4803e7410b000360800cb500438480c4080586d001104848608037c900a470832008023c90021b0804c080062f00b5f88122041264000a083c49d0000c080720803c290014ac801e08007e1007920802608011d700cb5c800c1b43cc00780803fe9026554800a080040f031ff8809e08000ef9770fc801c08013ed00b39480240c4b9c00060804f7b01ee10800ecc6214000a080157f1524c080560801d7100760c808a02f780000c08002dd04f2b8803c080d98b00019080b208003970330e48038186704003a0806c7d007ab882360807be90013dc80b417230403fc0801183002bcc82e09a398c00240806a4b00ef4c807a0801da70025a0801c080c4010003488020080061f0038d88088080017fce2c38801e1a75dc000c4021bc00140800c6100616c801c02f61c00180805da90009cc802608036e9038978805a,
  0x801c090038f0804618936c012e6a67a8001208008150027448058080a98b000dd485a208017d50424d0820809348000f6557a5401320878c2f000030801e0800c5f1158848006042978002007afd8002e0bb2cc00020803bff01ce58800a08048e500ab54801e08009ef005898800225744c00b445596c00102816640032084ba25000388803c080013908002a500e771004808000ef08001cf018b01001e08005030291948084081444f002c0c80761ae9b0008c03a6d80012081fdd10011b4800a61db80005028ca20028c568a88032c08058a30181d083220808a4100546c8042080148d00bdd8806c0800959044730805621620c0028080224b04370480080800f3117aab4803008174c50002e4803a08e4d00002080023956e4ec8016613a4000600832e4b000900803e080136d000eec806c08068d1003a4c800c78a7e4003c080ddab00067c8018cb615c00408745840020,
  0x94086d000020802e081183d0000fc80420800e17105180801e0800449003da48014080020906a6948072089e0e70000988036120d640040083506f0003e4801e080033d02f010819868e3e000de080044316250485e808001e706cf54805408a8145000054800e2b5770000c2ef8b8001c08000472382c080140e92d8007e08218b7000434804240c508003c0800a13014da0801e080079f0039ec80420316a000281a955000620810223000284804c20076c00440b224c000a05bd58001a17048c0028080135d09d23c803c080092b0182348002439748009030dc2800120a86dc000a027cc0003c080ac39000198800808003710f9f88806c08006fd0be420802a080062303e83c80720800d87004048802e32a0b4006e118eb0001e035fd4000a08020ff003a20802c8fc31800280801ea102e90880a80f0318004208020c30099b4802408059e902d8948026,
  0x800cc70e9fe8803c080006708f9d080540800d01008388801e0805399000f24803608026650296408054088ffc3000048801a0801741000bbc807206ce0000dca55a1801b00800ae500c4988012080062b33db6c80600801bef002d9c80660800137418188801816d68800a8553cf8016a080023b0666a483a00822967000dbc802450fa0c0018080576d007b24801a08ad13b0000588052080040f0264e4804405398c004208002d700b9a8804e08db4a5000034804c0a5109b00000c800208038e3029630801c0802e7f01d898800608041b7004974806008002e30d7604809e08001cf01ea30803c080283104a46880180807939007d488078084510900003885f8080a64900016880080bf03800460acbfc900000c804219c39800c222a67400be081d30b000138800c0802a2f015f9080680d6ac0003c08010870128788006c2115400a0051c0c0026a9c5b000ea05979400165b3f50000602943c0062,
  0x8109990054008306080136700a37480262b32e8006c6ddd10001e0800abd16d75c805412304c002e7cd13001be17d65c0042a34990004608015b501c764804a02537000ea01c3e400062137900004080016703526880600847f80068080069d006cc8805a08615e30001e480ac08007ed0eed7c803027b694023608001bb08004cf009da100101cd4000036086bf7500002480060802e01004e48803c0800853194010832008000fb0181f0803c080016f060c9880040800dff085170804e100016708880c805a03d50000300801f85025620802606404c002eb617f800602dbec800620802b13000c5c801801d4f4017e25414800600801a6b0025f880200805bd5000bc880480807c07000d2880a608001d308002410399cd0090156ad40038053d2c019e06caa00252a4d53c0108238bbc004e08048f70013108022080045d005634801a084ceb30003988028,
  0x500700152082577100010c80a2080f877004cd880220800593007ac482e40801df50113d4805201d53800720800ec3018fcc801803f6fc002410e75c00123a8fa8005c083cb3300004080cc0805b4901a00882b6080615500108c80081b821c002208d48f10000188032080090708f57c80221182c0005c7811a8003a082a22d0004bc802c0806e3b000a04813c0808f2300090c81940804b1f03001c801202262800363e0164004c080091d11d21c80e008015c51c973c82fe467508002650b394001002aa5c00126c5988000831cc48004e08018c117acac8022080076d06a7888056768404001e035f30010609bb2c02ca0d563000060246e4000e01a0f8001008005db0d1da8822e9bc2440042abaae800380800b9b029798804808001df0803a8800a03eacc000808091f900080c8036080610f005a3880362b126c0046,
  0x85bd59000074802409ab5970000148036081ebe1000278805e22e74400680800cb527c94c80240c6f7c010011ee9c009e0e8688001c0801ef702c4c080aa0abeb40190060aa400680439b400040d9d4c005a08588d30000c0804a0c64240042080101f00f2c880a6080fe0500206480d808024fb0070bc802a737ef8004484eef0017e0800ddb013b248398daaae40010080703901a334805c0806fd7005bcc801208009230f7178807008004a90a85e880ae08001b165727c802608001af01e260801006c90000061a24ac0086080340f0027c880ae5ad51c01a40833d130000f48034b55ef400240800095120714804a0800377027800800606881c021c505924004608067df0002d0805a0801e4f0958bc800e0800df32a8660805e080003d08000a7045cfd0068080358d0303448064024b04000608005110030008024d72668001408024f7005570809011239001f0,
  0x848889000078800e0c2804006c08c21f70000348172093c30044a04f254012c1232ac00020810b5f000f80801008030370325e0800208000c508001f705b695001e08052db0044208040084514f000360804486ee38004e080bb2700134c805a06065800c00b5010d00000880240800029188000806008017e1001c408054b2056800a242f00400ac3420b40002209378007808024d90e27c88004080ad5f0003008002092b6390000148016080091d031c5080321e554c00763d6f80011002336000d80800f7f05e8108018080bd95000380804208016750b128c82680800c310013bc801208120f50022c8804408013af000c808004893178000e0800f4f0d270c80900c88e75000004802809633ab00000c80060800f952969a080060833e5100018c8074098f34700001481d809856b700000c80b4d51c5c00060802351003888802408018c10ea480807208003a1019e0c801a087e3d700003882800cb56801d6,
  0x8000df0d360881767aa5cc005e038ac000247cc5d800060503ac000c0816589002934800202ca50005402b5280022080011b0610d48014442784000a080227300dc088038080247d0ac2c8804608002e33367a480c0082fdc7000654807808225490008ac80aa46f2f801e408004a934dee080900b208001fe946ecc02480b78ec004e08021c100476880120801337259dfc803c0800355004b948064080033b0075b4802a36f7e00026023a4c000663fea80030080025f0ddc68803a10de5c0012080267b098b50816207752c00ba08006bb002da880140800509004550800a0f2ed4008c15aa7400060801d210514b8802208007b511cc34802008000b5064a8c805436604401723de738008a01fa1c005a08002950068a08012080001d10d2a4809e085309f00008080427bf9ac00181d25340064080edf7000ef48098058bec0046,
  0x376ff0018401fe4800200b63980082509c3400c89e20ac00c40815c410001a480300322d40014080186700614c84560818c71000308825e74ca94002201d598001e0817ff90000fc80b684f350000c0b8558003a080049314975480189e5ac400da20dec0000a0cc714005008018a71eae9480b21c5b88003008bf08002c0820533000070801e08011390035cc80340801f010190ec8060798aec002c0800fb3001ccc8082080259f004770803608030ef004dc48038080096b005dbc803a0807d6300066080420855df500006c806605a4b000020800bf5007da4800a0d21f80006080a00d0050ac8038080ea11002d74807c0807ed30104c4800c21878400d408002e3023a94814208001e759f9408320052180029a3c265c003a08063b3027618801a0801b6b02125c80100fd9bc00022a8480006a2b3ac4003602c040006c,
  0x803e0f007ddc804a080067912a2b8803c0803c650035508022080c7f9006f9c804a0842989000038802e147504000c01c23c000c236db4001a0c4448026e38c73c00020899af300009881063576e400a408275710007b4804c06107400360803899007e60801e01ca94000208002cf01c160806608b034004206f050000c0ac508006c1dcb6000222cfcc4002015e8e401300262ec02d20e7658000a080337f000744800208eac0001608001eb022a04801a0800f593bfba0801e037b2c0028080116f01253480e605697804e4080040f0066c080560800e950946fc807019512c000236fc500082081a35700027c801417f23400120877a230000a080161e10d400600800b8d0074ac802005e8bc002ad928e0006a2002bc0050080172702a11c80040ae30c0012080035f03ffc0803e875e34002a,
  0x8005d10644a4802a0801f01000f50803052fb10001608000291a034c80300f26f4000603b02800060816eaf000474806c08bce33000054807a055280009a3cc7440072080044300364881ee069ebc016e02de30045008150430003508204080dee3005198802a08001679ba17c8004032c04004e07c41000440df3b80018020d680030080d427000128805808003d70205f8804e3a5114000612c720002c08018f5012128804001b048004808001bb032d18800601dde4000c7f40c4005a04e1e000482707b0001a0802683064d84800a1713a8004e180000791fa4c80b4080033d08007db00735d00360802bcd0a60088048089c18b0000188146081cc810001548136080045d014cd081222daba4005e0800455003690803c01d7d8007e0800815018b648278c03214000a08006b9b3a9a8807e13152c001e35f2200164080021d4affc8802e,
  0x80038b0bc198800401a370005c02bc18004c0812bbd0001e0802a16536c00200850f5300032c80301b8cec000c081c3610015ac80c408014e3051f548198094460700000c83da0809b9f000698801e0801343049774804608001f308d42080120803ec305277c80440820f75000a3c8048a62b0c0052080521f004d40804401aa5803309a8bf8001008011ab016c088006871f2c0068080046308007db00454500180ff7ac00040800cbb002fac80ec156524007008003b306cf84806e080f86f000230801e7d6dec00041a14ec00060809f430003c0806e08006ad0437748034120edc002a08002d7292998801208105d900110480c003a6a400900802ee7003ef48086088348027417d9f000a4080a8fd00015882d60826e69000f8c82ec04b114001801fcbc003c050cdc000c0dd184001401a8340042c59428000a08280c00683c4d0c0018,
  0x87127b00014c803a0809bf900708080ae080094900654c80ba0800277080036d025711000c0801723000c78818c080545301c080807e0800b6f0186548036060558005c080485b0021208030029c00001802a1f0001257691c0072d1075800100800425040f3880500800f47003ef8801e0803853000c44803a4d6508000e34af2c001c083c9fd00030c801408005a70035fc80b812da64006e0266900022080089f0eeb3c8002088fbdf000028803c080191b041a50823a0b219c01ba08547ff0000a8805002beb80034080013d00ed60800e1d990c004208c7d890000408028037890000e1bf6ec00961e0218003407a1c000140aae880252be9cdc009c08006a300a24483161216500002081f00d000914802808000c108000c739ed3d001208000b5024f188020033628001608859430000548012099768001e0800685c473ac806e08007e1003b908052085c2c004a,
  0xde98c0004080017b1eb754800808001fd08005ab00c905001e1bb750001c1a869800a40524b0012a16b714023a080005902ed88800c080130d00165080069c6a8c002008006072df0dc817e08074390015a8808424ac800012081036d0024e4855808009230239c48044034ad4004612a5180002319a0c001208047c300f8b0802402ac58000601e9c4003c0800a7b0a4d94805408054c00280801d75001c14806808969c004c9f8f6400080803379003364806008003350319cc810608479db00016881580800067080028d0974d9016228d6fc0010098e0b900000c8036789978003c256bf00014087c7a700009880240802afb00508080107463a000549c4338001a046ec40036115b38003609f34c002a10000432449d88216080220f00cb7483e2080bc800600803bb7000768806c08000a3103710800c29d9780024080018d3d2570803e,
  0x801b2f04167c8044088fc4700002c80060803bd1008c30800a08000c10a470c80080800259005f44806c01a0cc004079f92c00783cfd74006804be5c00dc08101230006e481f40421dc00dc0f4584000e0819b23001be0805801dd300072080071f00776481ee05545002a40802b3f00c7688164080061705aaa080540fc8d80012acc3cc0016080b27b0002b88008080446f0005d8800a08095270021cc80382207d400ae0800c9d0022488046077c340006051960003e08003b30bcf84802a080100f270910801c0801025442488815c0800301080062f0065a1000e088776100010c800a3cd530000808b6a0001c08b291500001880745e7140013608005bf23b22481407161ac04aa08b580002e0800ce500cc5480261c71f8000a033bf400260801c730464d8805404a87000220822d1b000a74800e0801a890afc70802e080098f0253a480c00b48ac0008,
  0x801475086c0c80163532c80096080040f153c24807208032cf0007c8804208008bf4fd49c80381f5dc4002208006a3031530808a0887fe9000114805c0a6dcc001001edd400ae0800047080004f048409005a072e4c008c08040f9006934811808003710159e4804e0bb6b0002a4b6624003808000b51552fc804e10000ef023e7083d808000536edfa0804201ed9c0082098aaed000018809208008f5516c7c802e08002e73668e880183819a800320807271008cec80b808004a90949148006749bc8001a14279c003a08208d90011a080aa080d9f7003b2c801051003c00a4cbe66400040820c1b00018c80120810217000438800c0ff420002415061800eca432c0009a71d0fc01fa0812931001be880a608b074036808029e3000674800654fa7000160823e8b0001a480681feefc002202f430001e080014b41673c800e81d20800b44064f00166,
  0xa77918001e08020890160148012080144500127880380703a800180800119066718808402164001fe08216ef00009485389fae0c00260dbaa8000a0809cbb00216c8014080f11b001f94800a39d278003e080153701778c80280d9b84000c4b00e400a8080004f080006b0a38cd005408070a5012504808c08052eb00c0d480220d7b8000680620f0001e01bd7c008408000650d5cc4810e097f70004e0802903009acc806005fc9c00ac0801b9108127c8036052b900018100007f214e00804210fc8c00ba0805e0700034881160805f3300248c84f008069170005c480560801d87017db08042080286700151c8042276ed80034080016108001af013c2100dadcf60400e4084af570002d48022080036d0cd7a08008080028700ac3080640835f9b00007880086e86a8000c0ef1a0001c5460a8009c10a85000ae064e54002a0800035080014b686a01003208007c306dc04800c,
  0x8004c102b0ec80b4080dc9f00126c807e0ac9e000b417f1d800544404900042965ba400c60809a5500054083560805a9d00a4d4803abe64a0009008080a5000d80803867b47003a008002f90156f0802c029f380006080bd1d008f8c807839d12400b402e4bc002a080004706d9c0801c080007f0f55f8800e090cc4001208030d100bd38802a0fa684006c0803ba500247c80642da79400720800d85002b50801408435d1000298801c114510003c19567800021cad4c00c6080010f33078880340805fc5000360804e080d7cb00480c80fc0810f79002bec80cc09838d500000c84c4870f4c007220cac8009c0800529038bf0800a080155f0010bc801a022f480028482028024809758800a208001bb116bc48046039378001201af4c000602c6880006080028732966480120915f9d00001880c2081eb5100034c800a0825b9b0007e0800c,
  0x586c5000c003453001e20ba49c01ce02ed3000420800bfb003a84826e086550000c0800b8949b018805a0800ddb001e6c80240800265774444804e081794d001200801a5983fc000617a34000cc08154b7000128802e95615400981e996400484daee40022088d191000048803208020630031548088042d1400720800233023a90800c08002811a4ac8804808003d178a78884f408005030047e0810e08068c50079548336050f180006023354003c088a091000034800a06e340005408018a71fc30880069f1cd400de1ea410000e8876e4000432de04003208040bd0124e8800a7f1a2400180a762e300000c8074080170f20221c80240bb603f00000480221ca0d000aa0801d990a27648004b3fe140002027d1000104b0ff000360802d9d071e7480620800373a27d208024219938003c0ed020000a9618840024,
  0x800a9f08e6fc805a0807dcb000320801208024dd0015c48004023e14003e1d6f98000a08008f90040148032080049d214fc08006021f5c00ae02165800c40cf7b000aa02662401567251d000280d3380000c08044bf008658800e2413c40018b74a3c00160308d00074394568001e04144c0142080284904987880380855b8002a131834003650af38008838d3a8004e08074ab015834806005cd0c00ba085e1ef000168806e080038b00687483ae080011500f20083ee095d39300000c80320976c00006085c28500007c801241ddf000160aae440006080011508002a10a1fb9000e08002d700719c807608004c700e430805a02946c002608005b302e130802808003e500a5008036021504000e080062f077e8880ac08000839df6208014038ba80004080107b002310800e12d5c4010e08803bf000038805e12c2dc0006,
  0x80321d001590811a01b75c00ce18cb6000225fc57400200e7724004e08027c5002680801e06c8d40048022c940006029f6800eeb0466c000e080913d000ef08336080034700ef5481d4026bf40102080cae5008188800a08004b1af1acc809608002cf3b7018801408ac127000050800408000c702f178807e038bbc006c0952ba900002480200804eaf002224800440458c001e0803d1b001470805a29c334006e0858d390000408028044a9000180800f4d002340802a080015b9aa7cc8066106aa00012080017f00a71c81e201ef580262080092f0391148026080085100bf68815408001c14d2b00801808003550370b0800e0d76bc001e872098002a080043f0045ec80540c8c6a900000480040800ac10022bc80ec09d5f4009a020fb800e0b95508010c0800905001ef08102b242bc00de080455501c6b081d4080048b00adb883486cc8b80002,
  0x8035dd01fcdc80220800295058080802008003591627408064088131d000078800e0804255003224801008043c7000924800c0800b7b03a17c800c08149c50000e480080853e25000094800608037f7003c10804269412400060801a0320f62080940d0038000c08000c7012a20801208248630000fc80e00801c4f002204803a17b5d8004e13e9cc005c7175b4000a08008e11040a0803008050b700180080fc89cda800260211540004080926b0012e4806e08accf3000098801c08022e1005820815203e4d4003c06221c005408028df013a5c818c055324044808000ad31c04481d604f38800580800d5507a4a8800c08176ad000540801e080029569fccc80240803e4100d41c80028f7b480066032584001c22ae7400740801433010f64800408006fb4fe48c802a02b1d000721d6e44002c19cd0c00828099d000060800fd9007014800e3b796800480bac8800c4,
  0x1e72240008a9445c001608006fb1896d8802c08008691bb7d0806c80e95802fac5fc2c026ab3cb1000c008001df00803080363af1a4014a080277f0367708016092bbc005a080009d0294f08036080033d02a48c8072656a60003e022114007c8901cc0014080904100025c80362bdae80048071ea800040800907012240803c080050906bad8800608004bd00693c810e08004072590e0800c09baa8004e080758900981c802a08004a300c408803c0a69e000420800241211f44803c22215c0048080038b009dbc800c1758fc003c06d8fc004208000670800119083a0100184a4e70001408175d5000808804608003b93978b4804408002ef005654800c4a7e84001014958c002a3bfad800122a19a40096080254b07bd0880180229f8001e0eaffc0014080026b080038f00739500240bc83c00100824f0700009c813e94434007be,
  0x12c7ec0272088cad3000038804c0424b000420809589003174803214eb28005e080103901c17c80b4066b640600021f0c001808efe5500006c8008023e84000c0a4fbc006c08012c1000d4c801e737938003008002090afca88070080355100bf28803c0800355033e408038080100302c630800608011691a0bb4804e27d5c80066b83c940004a47e340060080003d08000c729ced5003202d590001ebecebc0010349be4003e0705c80052080024101652480ce0c2e4800c00850d97000058833608001513906a4805e08000df08007d301461100a2080013d047b44804802ac0c0186050d3001fe0800c91006f9c81c20809b77002bb080b60d50dc00180800e9b038ec4802a01dce0000a08052430010a480320cec48000a080003b08000b505bfa5002a0801d6901944080503268a0001e08d124900002c802a10000f10792d0801008023630020d0805408013d52078b88042,
  0xc22b8c000a0801afb0c8ac080aa080365300043c81540fc2340002ddbe4000222392ec00060800013975810801eaf035c000201ae70006001f75000460852eaf0000848042037f200042080119b07290c801285ce48002a080011b0c69e4804808b3315000084825a0810439000260852808003d700d45080940800a7500853880c6080004708000bf09702d001e080092317aa20801e081ccc0036080f8710020b8806808019b1008038801809f2f83000008803049f8b800c6a1d1ac0082026aa800060803e0900057c80ba09e86800260d301c00640805ebb002d248024080da3f003f2480240800985102b4c807a0803a51006bf080060569a4003408371530000b480020800989015c08803a4ead7c000821f55400100801cb700822c804e080cf1900031880441998d0005e080022d01b024801208000c7279210808a080a6bb000564800e080c2b3003e608010080017501eb40802a,
  0xa3637500001080d0080028d025770814c02fb28018009cf3801ec08033790185608034029bc8002008feae5000038807e543cec001c3f189c000c08000df08002830b11d5000e080188f129a70804c088bb8f000078801e1d0b140012d8d5a8001e3fc8f4000c08002dd0d7b2c80183ebf2c003c0802ba5016d4c802445a7040036051d980120080042d01af58801e5dccb40012080076d0390a880860837b73000074806443737c0134082a485000b9c8028d1d20400203919dc005a4fa638001c0927300164080177b045a488048080074f006a18805204161c003c080783501a3648032080040f14a628801034d868007408040f7003fd08010020c10020c0800c2f026648833c0800a3100374082040a13e2700000880160800ffb00558c804e5ba5b000e0080ff9d000b30803007b8900070064950002408034c900ce288066080100335cf648044,
  0x800257080065b0072cd001808008c374532c8020080009758ccfc802208068c500d0c88002c158a40018081792d00013480361109f8001e08000e508003df0322b5000610229000900805cc9001d308054b1ebb8000a4b6dbc00080806fb5000fdc80640bd3e400660802573000cf0802a149064010855910400360218a004400877e970000a0841220b29c0050202bd400b417cfbc002a833aa00090d19d80000a0a664f100000c8020082354500017c800a6bd8e80036228dbc001808000f121d32c80b0081795900197c8012019f58000608002e3065e7c80165625c00068849ad000043d6b1800181e02e800060823cb1000954802a03685800540f6a500078080062f362640805a080173301899c800e08006230141d0810e0800e2f004bc4800c0435bc0048035e3c03a22a72c800783b6d080030444c380054,
  0xb582c8001808000ad02b988802408012df00bc00802208020ef002cdc808ca0624c0048c46724005a487420000a01aff400180804f6d000624803c8e893c006c080096b01ca9480020800dab00e96880060837c5b00067c80667ec670002ebb1c040020100b4400ca08003d1d20240803e142aec00a6080022d12784880200808639002068853261b1bc027c0804e5f00975c813a3757b8009c022630001008001af028cb08008039880003a080139d00c6fc807245430800140801a2301760080100804111008520802a2f6694000c08006d3002c64800e08043c7001aa8804c080037700bc40808c08022e113635880720b0b4c004808002590800427022205001208054fd00923080060806f1f00aa44806a08001eb074a90801e0800d1f0db63c810e083168d000078825808007c9015f1880c601b00c01320bd888057e02fa1c000c0b8724000a02d0900042,
  0x4997c4004a08169d300017080040802dc700fdf8800c9f8c10000e080024b0370848010080035bbd68ac803c5d21540068b80784004c081c6a30010a480aa0806371006f40801e08e900b00001480d0085fc9b0001ec81040803e57046544865e04f9e0005608001a5011174801c0800ab5001704802a080060700a6c88012081cbd90004a480ba058ad0002c080c551003fc880523619d4005001fd140114080941300409c804e9272b0000c080e005000b6880221cd10c003008044db002b148014082b8dd00025c801008075a1001f448014c8329400160805c770004388048024ee80042c94d1c004218e100001a24557c004001b99c00720800f0d001548877608080e700041c80400801c2700a68c803008001393d25ac802032375c000c0939f7b00001c801208003d7025ba0801c08000c1080089b012e5900360801ef7013584817a0802fc300457880c00801e0b0009a880bc0f0650000c,
  0x1157a4002e0ee3e0001e6fb3dc00186d0bfc0042397a10000209c7b40030447ba40078d0e1fc000a0e2c98004a08001c906b9e484ea07a160008408000e5034b1880448983d0002a068054005e1a72400240080167507d040816231fcec007201f698001401f990008208003d70188f480200803e0f02ebec801810cc54000c0803761000a6480180800a67033214801cb8acdc0032080395b053b18804e0809b45008bc4800c08055e701101480581a276400960800fad0074b8866808000c10def5882a001b66800160804be500267c804e1ab77000300804159003cf080200801bf70008308058080036d0a19a0803002298000600800115029dc0800e058e5c007c06936c002a08004e100e598800e1d4ae40004081e21b000684805a0802d9d00eb8080022475f4000a08009ef0790f880120800469031e548030,
  0x91a5840006080010f2fba008048080e1ef000d70804608038cf002f1c8066598db8039008296d100037880380800ddb0012e88244a1400003660804a6b00102c805a0e8080000208076db0002848010081cd1b000894800208053f50013d8804e08045ad0024ec80040803aeb0013bc8026080010d00db388012081b30d0000ac801679beb800020813db300046c801e0c76e800c008006df677798812c06bf00001c0802485007218801a06a244002a1663400018080038b029530800a01ae5c000608003f510ce30803002af900048080bedb000f008050080f961000be080180800301011cf081120819f3900105c80e60803a7904064081f6080819d000bf480da082b28b00016083c608002a500799c805e0a7388003e08007c900d7b4807c08013690339cc804208000110d12e080180a0170001e0803dc10070148038039c74001c2ce74c00740800a9f0018ac808808011274868f48012080046900fbd0801a,
  0x80007f080027703a62d0378080051b011094828e08001f7010188808c0806e9f0008e080120801ac90452b4803c075c8c01740805bfd0003748018099cd4001e020a1000160802acd00344480021c7680001608053950330e480ea4e3480003205a07400160800b6f7cfdd0800250c72c002408013c30077fc802e296a780036080005308001cf082d65002004aa74009608003d734ce70808a0730ac009652f79000e208016f904f3ec805493c3fc000c169eb400260800f070225e080840800923032398800c080005905344082a0080028d3d600084b00807f39006e60809049a780006abdc8dc005640000028ff494c01608004ff0d6fbc803c080b1e50002648024080993d0009b48014392374000a080467b013ba8803c080050300ed60802a0c87e4004e5119b0003e84d8d4004801da34001c082ae6b0003fc805402712c001a08000bf08000e90216b1003a080eaeb000c3c8068,
  0x801a8900985c800a08006fb3e0820800644ee0c0038041b7c00343e6a3c0002080036d042c28801c08016e1000a80800c100368003c08001070109b0801a08001cf08002f502f8b5003465e1dc00a808031990148d4800808001cd0a10ec801608000df029928805a101364008c514744008e08327bf000060800c080001d582dc880321e4f3c00580807277005754812e3f587807683944c8000a08000a3018984806e4626e800160800773672b3480480801a0500a6ec80380802b2700634c801c08194a7000aec801a080048b014300805e6139440038080783d00fa24801008020c3004e848054080512300435c801e080305b02c190807e0235140008080029325652c80100fe07c00442d9ba4004808001b11531fc8012d91d3800100802b550327488006086fd4500006c8006860d3000d2080201b005ab480780801a0300201c802a08003fb3e6f288080081e611000578801c0ad2b00126,
  0x86edbf000078806c0800c95005a608018108450000cae4b18000601e5dc005008028db00062c80129cf8180052080094f00e5ec802c839e9400be89dbd000300953749000030801aa4f7bc0034082697d0004ec801e4fcba8000e04e454002e0803bd1005fa0804a0ddd14009a08003b9016818809208007c90354ec823a2663c001c202677400100818ce3000294806eb05540007c36952800360801e170011c481a008006a103718c80a8733334029e01c950007a0c202c003c30722c005e08003130b13a88020081f73f0002088034080074f00ccc08006080629f01db5c803608001a31410d88048081a43d0011e8803825abe80028080162528e49880f8093472b0000388070081ab8d0003488050080020900b60880b88a43f8013a04439c0258082071d00012483d008058d50014c48072080066500a6b08092080c1c30021a480b2724578001a,
  0x94770002604d7c40036db6958004e08019fd0168f48058080030545126c805c0801d09003d64800a080022d23ce80803c1772e800080abb08003c03b380001808000c73eb7b0805a08004b1027334803644b270007008011d70a9dd0826a080091dbb866c84340816b1d0004548054068404001003360c0038080dd5f00786481082054d40028513654003008006bb007014800615d410000207231c0030036f8c007c083fac700026480260802af10021e8802a128ac4001e08001d3080078b0096990010084211b0000d880543cdad0002608000ad40937c8022080050902118080681ae6f0004c0800d791651c880060822d410000b48008080006d80acf4804c080022d14b08c8024080006506c00c8050089874300008c803005ebf4003c0801693003484803c0a3dd401f8080085117bf648070035cac00ce0a85c0059412a3a800640a8c90000c,
  0x8005110631dc801601f368000c080076d0b9850800e03afdc004608bbe3d000018800e0a94240052080080500376880501cb5a802ee9df78c000a08003e50c412880740801807005e108076080300103c41480f63b731800720d881c0018080ab11000414804808072e3014fac80140825bcb000afc83b2080005308000b3bea89900200800f1702d278801008069e30086e880180e5158004408225d7000230800a08002a537c4f480c0080069d004b9c800c165f0c00f8080747b0013cc802a0807a930032c0800408006f70031f8800208013bb23dcdc803c0802795003f5c805e4d8b00004a4fad64005e080136d0190b0824208080cb0010048094080bea9001ecc81740b9c94002069bc24003c0234d4004c4000003da5a6c802c080229d0007fc8436080065300dbd881441f6c800060081286b001a40802608002ab00a9e4806408028ed0009cc800e08178510001f0802814754000200807a59001c008058,
  0x8002dd006d2080240800821002e68801e1ba74c00143e56ac007c0802fd1018a8c80fe0800469007600822c0648d8001a080011b00eefc801e08035d50717c8838401e9b00016289bfc007e08000e30140e8801a18550c01d2216150006208050c90002cc800408011d1012dec800c08008bf005ebc80140871a79000044803aba5fd0004808014bd145560801a093cf1500001480ac09891c0008080069dd380c48012316660000c08006f16524f88036080042511200c8040b56e2400fc08063ef00353480860e9fa8026a080138b0016dc8376069678000e080263501cae480520808261009708803ccb4f60003608003ad042e34809608010030ef688800c79fd100212080279b0079cc8022029e98001a08007cd27a45c807c08002a11393bc803208012290a401880040800df303e9d08048080c7bd0081608008081ad710010f080880801b910cb10080ce080059f01d2f48040082e0bb00033c8038,
  0x19f9d0005802ca6000c008002830266a0800208085090001dc806c081ebc900136c803c080141b362bc4804208109630000e881c208002c503556c827608027350032a88318080672700084880d20250e4001608538370000a88006080098500177c802401e54c001408069430032ec802e08001992097c0804a080754d00aabc80281d2a3400300253ec00440801655000d84803a4f0f8000540809bb10003d8807803f16800ec08016d300eef0822c08be9b100004881e805b6e80064080864d000660803c045348002a08042610008c4803008000e3071eec8002121c10006008000476ff77081ba082a72500006c807a59fca800223e4ad4000c08026c30425f4805a0805ffb002d7880cc62982000a8cdf4d000c81e38c000580802f09000870800e406d9c006a0800301d4bb60800208003a90dd99c804c080102b00354c811c18c0740006086b39f000040800c0800d1302fa588004,
  0x80c38500085880cc0800d13097bc0803208002e72a47bc88f2039d08001a06280c00067c93780010080247f03eb98802a0802ae306e0c480420800c890e214080140aa228007e08061e1001b7c80060800d69057710804008003cb0597308018080019125452080200802e93003160800408040bd000558801e0805e0700540c801a088cfad0000288046080016100d9448020130ffc002e08a900002a08061cd00936c8054659b5c000868c90c006a0803ffd003360802a031e0c002a687ee800420896d3f00002480b00801d89001ba4830a080181d00318081f20b1fe4031802988c00a2080004908000b551037900683ab2c8000cd36e4000285680b0000271c65c00240ff8e400fc021ebc000c08001b710ffe4801208000bf31d35080041453c8004e5fa00c0012080079d0421f8803c4fecf000080809e51003e20800c177c0800480d353800b4,
  0x8277d900079880141031900004080283d023388805001de7800d208007e100d49c802e080092f00874880ec241f7003ca0414fc003216a72801540836f6d0007b0801208071d1009b7c80080800565010d9c800a0801273003d68803008052810002b88042082aea70001448032080013d018040804e08c03e900001c80460cf94800260b94ec00040801867000a2c804a0940689000010801e35b2c4017208025e100e1308002080096b04a11480529668e8049e080090511bb8482720805aef02a2d8800c08054530003b08010080d43300501080540274080074417a000052080002b0a0f8c8002082f3e300036880480841a7f000128813208dae3100006480ae0264c8001047641800540ff2400044027ff8001208003e514c9a4803a0800aed0d59608078087f300006080026901d6c4801ab59af0000c194788007608030fb0034bc806c080004f4d87f4801404ea1c000a,
  0x413a9c001418d964017208002690dfc68803e080024b02bc6480340802fab05ee3c800208050ed004000807c0800751180318800203a55c000a080023b080035b0384f10072172b8400a808024fb01eb348050080163d015b2c8148080015d08001b108c0650026080005308005a702fb410022070374002422dc940014d2fbd4000a6d2bb800180805f95000e2880140801dd70063e080a601cdac0516080556f002418802608009d9004c6c8034103614008608086cf0085a8803a1ae0ec0074080d3550001b4802459b63c0018d7a314000a0804f9100030080960809a0f000b34802c0469ac003a08000892c1e88803c0800edb001b308198081eae50004208006c4dbd4001825d934001e080986f00a278800202d80c0028080042704f68c8008085e69900002c82500801aab01395c8224020e240004a0f73400080804b1f0024a4801c02b9ec003808e8e7f00001c80180815e390011ec800a,
  0xfb128001e0805dd7008f24804e080329f001db08318080c3ef00020081d201a94c00740801d210577ac800a08001a3020e2080121b159c001e1fb9000008080443f00f050805e082356100018c806e039368005e080060d039b04800e080004708001cf073b8100a008004c1b1a74080660800095037d4c825e0800e6b0cb3b881c2030f84000808005d544b58c8048cbdbe4001e096988005408005fb0140b0801c0802513037698807e0897159000054802c19b77c0016080018d088f98804a08004b1a282dc808e0813991000258814008002412f2358805a03328400180809ba1000f1c8090080038b02728480a2080016102f080801c562fc800060800a6f04920c812686a27000609f2f70009612e19c00900808f69001c2c802c080236b016eec80604f9b1c00720e2688045c0803d03003d3080160800115025ddc800208006fd1e790080e408046c900be28807808007bb02910880460800287080078b007c7500e4,
  0x80076d12336080c603bd54001a080001d115fa0801008001fd0099c0807a085e76f00005c802e08023a7008e50802c0c371800420889be5000134806002e8dc02f483629c02d0029464000a0800d1f01baf8800208046270017e480100989ac00a2367590000825534000243d30e800100807de9000ac8806e1512ec01ae080002f080004f0866a1004a08026dd00349c801c08000530300cc8062027830001c2b5dc8001a03c2ec01b60a7528001c6b5f80001e0802b55000924803e08021af02cca880100810651000d68805a05505c005612aa78002405320000ea088b2eb000124816c08005991a9d548392087d10001e101e3c004e0802d1f035c78800408011e7003090801a081d023000334801605b830003208fc7bb00001c80460a8000002a02948400a812bf7c001a081be2d0018e8804608010910446ac801e028860002c,
  0x1470a0050e0292140078080303b00090c83ba0665a00044080c2a70041c8803c081b9eb0004608028080187f0fef10800e4fe314001e297f280022375f240024080001308000b30da58d000611e0e00014080035f0ca7d880ae9ef5cc001c96267c002a118a7000247d2c38004416b680001808005650203b08012041924009a0802543008cb8800608009d90026ac801e0800b15345b708050080003d08000670f22110048080f9b9000f80801e0807dbf0003ec804208080bd00c5c0805a08132cd0019ac80de08001cf1c78708256159d2c00e61ec42801a80aef78009c080006d031d10802c08000a7168ad8805a2c867c003c144544007e023ab0004004ee1000a8b2b600006c25732800140802a4f0029008036083260f00005c804c08036f700261c80e60853300220080025f169050801a0800e3b0c4034800403fabc00240802a010931448066,
  0x753d7c000a08000fb02c850802c09113800100800551002d48802004da58000a08005fb740e148054082515f0002f480c6340bf000aaa6850c00460825345000b70802a080076d240c2480180800097030aa4802a0b2368000e05225c007639f390006212391400ca30a8a8015c08000f1011760806802e2d0006a080050b343794804a0bae1805407e773800640830a2b000420805608055fd01c52c8022080b5990012f0803e912f94002a6eb2e0005808008232f94f0803208000bf029aa480120800bb90037188072020534008808405410000e48032080065b0ee4b080960813af50004cc800c08013f3000f8c8016080bee70028208014228fe8001c029b800104081aa730004d8800c0803e0f0005e080120c9a040118080008b080044308f0ad001e0800c73001590804808008330162c08008026110001cd8a0c8001e0800d8d3819b48014080175d0653e480ba,
  0x7273c00280802669043dc480422228b8007203336c01081c617c007e8f5fc8006608022e5035034802c1585cc0018035a1c04ba0701a0029a1636ec004a28b238004008018671b88f88026412814000a08000b30e91d8802008008ad2a61a880960801999009d3c8052080034703f348818c08013ff009e70800c117168000c08114610002a08038080a175004c90801c7aa108000e06eaac005a08002f900c8f8800c1104b0000a0c2e2c0030b6dda4001a08272750005a880060802275000d6c801204649800060807d3f0002a4807e053ab000a604cfa40032386bc000220801b551d589c80141ab1cc004e085419f00008880160a70f5f00000c848e08994f1000050807208001e701ddec83f6083c167000160800408000950c2b38800c0803db5000900801e08001c1080069d00ff9d00440800ae50512e4800c07fb1c005e08021d7000b588032,
  0x8121210003e480140802dc700115c804843b73c01ce07166801aa48eb340052232e900020080051ba53e50802e089971300009c83800385fc003a13a520001208009859abe4c800201df68001075ec280042080184300f15c8012081bfb900015083541956d8001e721a04006e0801a030052908006cc5d4400283351e4007a08060bb000260804e0aa88400280347c4000e0804f49000bc880300a98280034b75c7000da49871c0028080035b004314810219b018002c080074b0a6670801208005930195bc80fc0800d13001b2c801823c81c009a0801ebb001bf081ca12dc0c05223fe03800180abc08001e080fe1d000484800c08006fd00251c8016080015b08002c5018cd90038374608000a08023e3003abc80380811d35003bd4804c1d6c94003202c3a80028940638000c01b33000240801bbf0578b8806e,
  0x8047cb00125480a49e640402280ef7ec000694a1b0001e01fe8c003a080062b0039c08048081f1630000f08044d93d78006408079a3000360803608005e70043ec806608000c10bc658829408005a711eb00837a080e5cf001b748004c4cddc00325cc0200060324be0004004a5e0000c06fa68000c06f7b0000c08029ab05cce88038080253d00b428809420a480000c087b1f3000078818e089e3690000ec810002ae1c006c03015c003c080059f0365dc808016c204000c080179b056a8c802808045ef00264c80f22bcb70017a07711c00960811291001d30820a65cbfc014e08000a30460e080060808e9100bc94810a0779c0001c0b91780042080016708002dd01fa1d00f002e32c01f408024df0432d4804c141b1c00320800b3f4e2b408082082dc73000294802c05681c005e0800bdd01c758802c1e83b0003a080006d08003591051bd0030,
  0x2cbb0004410461800340800ae5002be082060e22d4003c08012b5053e9480ae08006170133c0801c08002d7006528818890ce68000a09e9c40026080062b0044c880280800a7b23b728807808021f5005ce8804208001d30800425007fa5028a08066b50004c081c674cc4c004e080035b37d6888012080022d080032900de55001e08046d300058881462fbf1c00180478dc0084027e84004829c02c00521434c00044491d2800d215b1040264782e4c00ee0802ed30010b080020d83dc004c081013b00102c802008001f3015cc4800a080060705238080449549f800160b28b400e496477c00c208119a7002680801010c7a0000c087e9430000a8807e08001cd08fb2c801a08037f703b3c88178ae49f801f208009d90e6c4c81640801b73000ee480120800c2f0013e8801c08017f50041a0802a080077916e9e4801a08002d708002f9015779003608004b1be3e3480060800b650153a08046,
  0x74e14005a0558c0002a081f76f00009c802a080048b05797880128a4a340012080094900249080a8022800012e27f524011a3dfe7000a00d9e30003c08002f900658881500806ddb000cd8820a636bf4000e14aa88008a080bf330001b481860247180094081d5870005a08014080074b00fd48801e32bb94007208000bf01ef68804e08157c30000c4802a0800151031e3881368daac4006c080f06b00177c80080bb9f400400803f8b017514803808003d10041148022c9c8a00008083426b0000708096089c77b0000a48012080229f00118080460810213000834802606cb78019c08023ad014cd08098080019103af4084ded24fbc00060e5098001808006fb0022088020080f4550004d88054132fa0006c080172300281880b4020360000c080558500b2d8803009fc4b100000880761f29e400264d1d1000ca0390e4004e0bb7400018,
  0x13599400108d40ec002405d36c002608083a70057688010c9d458004808003cb18aa88800c0802db5000630802401be5800781004b800b029ae680400080801d0033a88158083d18d0001488088036f7800324ef3bc005e0805cbf000948802408016b507041080b00278f0001c081745500178882be03c1140014317ee40006080f5b100089880160800fa711814c80240800eb9113904806610000351d959880260800b9b018e3c80420800e6b1931c8800a8ac4d4002447bb840014055fdc001c080c3d3000dbc803e08871d90000a080640800cbb12b35880c804fad802ac0811f8d003350813e0ca0bc9000004828208002bd0053b0800a3a42a400740c9e3c0058c668c4006808013c3006ca4822808024d900ad14807e066698001e080c623000c9480280800599077c7c80328da1f8001c080014b080061f018fc100244c75f800180800c41052d88802a,
  0x800d815853c080920bbd8c00820810c8700043880324200a401080800c771d8a24826208000650eaae085720bf90c0016030570003e117a6400420802e9d06d750800c080e4eb003818804008024dd000a3880260686cc0024081dc5100020c80160e0448014c08015cd00c860801008007090033c0802a080055d3d2ad4800c049e3c00020805cdd0008f0800a08002956434c4803608024f700e7f0801e080c2d50005048002556810003602644c00220319e0009608002ab00de2480c011d7bc007a19ccc00052088aa3f0000e480aa0803b5901d288808203e5ec06503e4cd400b40800b5d0026d4803a080943f005958801a080660100032c803a090c60000c0800761834dc8802c03eff0006a0801c1903d8cc80bc080130d00228480a208085fd00f3a0804e089e767000044801c09e64c0036080102118d020801a4eacdc00184b07fc009a2d0b58000e,
  0x9043803ba080080500579c8066138e580018080465d01198880020800dc7005a14801208001fd01dd40802a01ff7c000a080152500502880027ce2bc002809b5740026164b58003c08006f1015040801c0800fe9008178806e1dae9c004208003a10800419005009007e08001c1018ac480ac08027b300b6c482e40800b03180cc480e81489ec001a2e7ea800ea08f4b1300001c8010074694002a207fc000440800347004fd8808402cff000160802bf900098480148e7eb400309e358400120f714801f8080698015c0824827000070802e080159b03d074806e56a638009c08007f701c040804c09aa88007808002ab12b178803212802c002808000f14ca61c801e08057070138a8802053af38001269742c0022542be000240800e5d043b48800c0bf6400056021e74000a080ae49004080800208004bd010f5480542ee5bc000a,
  0x96d0fc00e415824c014e042138002608000710800089da1de500583187bc00060800233006600805a08003b946670480320e3338008a726484000a080008b08000c1446f41003e0807d1b0007cc802e08003290094988014080142f023b40804806109000d00e943000780803f59001fe08350080521b013d00808408003b30076e8805403b0f000221dc10c00380855c250000f4802e4c0a4003f0082a3df0004e080381fbe30002802dde0002c0335780006c76004007c030b1c000208000e519eec0809a0800515003ce4803210251800180800577013c488010080028d081c78805408003a15cf31080062279c4004a080025f00619080280800191010d40801a0c69f40006020f800018080df5b0029f080fa08074a700051c82a2080113901ec98817e08010af4064c4804a048388000427288000320826c4700064c801626fbb0004408012290015f88208,
  0x8000df0800125015b91002405561800185c751800060804dcf00b5cc804e080038f6a5bb0802278e8ec002a234e58006c08003553de42080aa08006b904a53c8226080bb5b005880800208029ed0a22e48024b14cfc005808227b1000204805c0800aab037c1c80167b576000ba0c60e4028a0804459002ae880040800101080016703ed91005a01d25c0044027b14000a473c40004a080172300196c806aa418e8020c08000a7080080f017b410058076dd000b6080073700bc74807e0a18880022032f34000e08008f903792880060d4324003c080254f000c74805808010c100ac2c803808025e1003f2c806a08001c90fd8f08054081d5e50011b8803e080006b08007cd02347500360844c001f2070fac0166080136701167080083800002ba9fb6c036080266502acdc80763ee15800a8080018500adb880183af3c800060563f401da11512800ce0800a7f003d9480dc1fc43400d4,
  0xe3cc8002a08020ed008ffc8072080394d02354080220800067080035f08f7cd00360800233cc2b50800c4ec37800aacefdd40022080001d08001b70eb9210138080431f003b108012080042d0055ec801a27f908001c080113900a9e080120845fe900038480540801697022c5c8018274f8c024e0b10ce700000880d202270c008e01b198006c08006471f62908384023d180020080357102c858806616dc54001c080001708003fd1031dd00261023e8000626200c005e699270014456f89800120801bef0212dc80680809c97001304803a080023b080045d018661006e613edc00107fece401ce69a48800720800095085b0c8038080289f00dc64802a0894d470000e080480a7750009c080010da9323881301727e8011c0800151014ec08060080b54b002b00809c08067e50008488070080008b08002cf063dc901980331f8014c0801af3000c2080ac08001af0202c8806802cab8000418df500020,
  0x14678802040800abd0120a0855e081d951000214800a080396b00099080500800449b04d108004101ce8000601a49c001a08014d51033b8801008105a10002588002129b24000c028ef4003a08038c50014b880ec87da600070080123109498080080c4030002a08003fb030494803cdc1a2c005e08064f7000318809608006f745defc80060804b07029c70805a283e6c0050c428cc00b8080247d0012cc811c0402c4016c08006ad146fdc8030066c9c0030044acc005404d76c001a080b40b0002c080349ee4b80002101534000c4865cc003a0801d4b000b28809c0800209b663d08150275f700018080105102dcc080ae08000b3080031d07ef0d00243090cc00020783e8004608004810c21b4809808018d9000bfc805a0951b801980807fcf008098806c08cec8700002085a4a9f158001e08000e301b144806c080008904688480020bd2c00024,
  0x20ce0404ba080094f0173a080120801c1308c49c8026080083f002e10802808008dd05f520800e080042508005a7005bc5001205c9e00084273518001202757400220801163008b50803201ac6c000a0801cb70184688024080031313f0b080aa0811f4b00431c80f420c58c013a0815557000100818a01c11c002a0817edb0002b8805a1f53840006080275f0017e8802c083108b000680806008006850076c08034080058f022bd8816402b8b00354100003da5d7c8821407ca40000c08025e10029e880440c9da0001e081bcc003a7048b0006e6d2914002a31da40003a08a556b00003c8008321b5400522ba3b80014ab77f0003c0800e170a2f588012081449d0000f480e808673cd00003c808a08008cbc45ff080360807ef7005ae4801e0351a8000c080c6a1000e70806c4b301800c0080e369000198806826b888009c03cad0000a04a3f4004a,
  0x5588c0004080074f0052d4801208004430039a880120800d4f0136ec8320083c4df00004c8016758208003c100001dbab3a0804a025eec002208005ab3dc42880421f99a4021612b6e8001808042c500829880428eca04002008023c901e85c801e0800b9b0fa988800c0809ff50019d08030083c8870000508054081374b0000f88088080394101a83880c8379fd8015c40775000060806fbf01a7948082080001726b020836208003d105e5c480580fad6400a4086351b0001fc801c835c5c001e08000ad0800335030cf1006208018b90068e48072080efad0007d880481bfa4800c627aabc01507b7e040034080089b052a94802a6d5e10004808004eb25a100806c08021fb060048800c04d610001e08008ad01896c8018097b18d000024812c081297f00312c801a0d05f8000408038b70027908018080002b080010f0f8e21003c0333480038080833500105880e808001390163c8803208000f101ff048138,
  0x7521ac00d20800bdd2e6d80803c031e080042028784001008054b302bb84802c0809cbf0076b480340806ff50003848020080722f0020fc804e08001bb74c54880040806631000840800e08001fd007cac805408033c1001f0c809608033cb08ca1080580801777001c208086080300d0010c48300342dc4003a080047fb10c608002081b8a7000134807e08001df2b05a0812c109d6800244800002d13180c16e441254005e08017ff002f2880060a32b400cc11313c001e0802ab90005e880120818f2f00261c801e08013eb003078806608133c700020480326bb6a803f0080138b01b518812c0884b15000040801c596e38001e08111400668f5380001e07304400b0081563d001d0c8040080e00300200480420814d550004e080980807807008570805e0804c1b0266648032080051700331080be080025f1142648006412b480030080161b00334880560801ecb003e5480100801669002c4c8018039f3c002c,
  0x1fb694003c085eac003408099470002f480aa274238001c0800eb106ce108042085bce70001748002082aacf0001188022082467700009c80b0084342f0002bc8052080001d33c000844c2bc0e801aa4b5abc000608001e75f1c8880960809c6500032c8010055dac001e080f60d001680804808010fd0038d080060476ac0006082af010001088072080026508002b302ef5d00320863bab000070807c0395e800c837f568000a373f440140078bfc00240801e2b006a4c80340921e400181921a402e20a581000d80803a2b00066083c008001bb0f8ee0800c276e88009608001cd1cdf04800e174a40001008002518b236080501eed800028521f70002c023908004c0909c00008c595d000a20800167080032900c63500780800d55042e3c80b8080063d00354c8032080062f564da880306b8948001083fd48006801aee800482432f80012,
  0x8024c506f014802808009d9054f8480301557fc000e03e95000461aeb84006e08895af000038822e080092500dde480ee082dff700087081100801b3b07d11080b40800347080036d004dd90066109684009a080006108000c7186859000e4a426c0088960e7c00b6245f9000ea0a72cc00220800b2d007f38801e023c64003c0ab618900000c80c80808c9f00568480ae210b9800281b961800240a8cc000060827d63000414807201b8d000c295105c007608004252c2c208030021900001a08000290c508480880800137024e64808609635f7000010812c14238804f60800649040ecc806008039ef054894818e073d30001802d760002808001c900dd1080500800107490eb080280a8ea00012361e240008080a03f00122c807851fa8400162249d000723bc0dc005402a444001a06d570010208009ad0540dc80280cf96c0140,
  0x8027ef0a79108006080206504b74480480800347006abc807808020c3002fdc80067873f8001a02338c000457ab6c000e082a9350000e080100489c00600080040991efc080361ff704049808011a115ef4c801271b200000608112690004d480860800b1500f5388028081f787000c188020080061f0029d88024b73310000a5baa5400081bfadc00060800dc70047208018080028d02cd50800403bd4800260330040018080c6410017ec80060800751009a60804808d7f000285765400014080045562a8488082080264b0010bc802008002810086b485ce025d2800bc0804787007040800497fea8000c0800551091da0803803e7b000120be4bc000c0371a40046094908005c043610002a080405d004054805e959a600060080024b009660801808012470028b081aa8cb05c01640800883c55c9c803a08000250800095130fe100660800a9700297c805c,
  0x59f6140076035c7001580f77e000486bbdf0050aae1db401e6060b3001600800259064890815e064454000c08074b100352c800a0800dbd078d38800602d5dc0030080ff2f0001748006277f500026080089b09c214804ed667a8003408001af00894080260800f590391ac804e08117f7000268807c080d9ff000de080060808d5b0007d4800c5f166c001e100000508000d3c57001002c081e3550004e8802208002090356f4806608007c91b9d38824208009d9910e2c81060805a0d00250882f60825c810007ac83e21ce5b80048084d78f0000488050060ff8000a02dc84009218a9700016099534700000c800808001b102e52c800c37ec6400480486f400041eddc4003cb45a24001408741f500010c804c043adc00360464a0007a08010f309a7a4803c0800dab00286480780814927000f64801c13b11400726110b8000808001c104f3a88004,
  0x88cac4003c08014d5003e7c8014082ee790004e4824001b9040018080287500254c80100800aa9aca454808a08002bd1366808014080006d071108800608002a1080031303b14d002e080597b003cf080ea0b7fe4005a084bb4b000108804408008272243608010087bc1f0000c0806e08001b108002b300bd65000a3a9a7000020802573001784801241b8c8005e19f23c01e2080536300bee881d403628000101970a0000c01f248001e08006830e31fc8018029c94003c0806ca9002a54825e08006bb0a426880a20800eb94f7c1c81a4093dbc014a01df58009808109db001e98801c08001df009720801a0fdde4001e0802149001670809608016d301d554801e7ff0d800540881200024084793500029880a040e9180002080050b050b04800c08013df00128c806014764c0004c978840014471d7c0016080dc3f0037e0801e08005653063fc8036094af35000018801e0803335040df48020,
  0x80258101a67c81fa2661b0016601ca7c032c080019900a214804c01ad9c01ce358ae8006e091815d00003480340800bb7015f9c803801c08400280802bfd00cb3480aa0800acf6bde60803023cc80005408020470932788060080156b066db880049189f0002a21f65400181966ec003202ce780022136ecc01ac0d945401660fb1c002e40810dc5001f888006bf8ad40018080028d03928c80100800035080003dc50a55000612cff0000808006bb060e8080ae08971c01b6147b980180100002f7da7e88028080099b017d48801e6e38440056029680000a1a72dc0012084e15700010880480543a8003608013ed00bbd4809c1b600c00080800a8500f94481180800e6b00db84800208000e9289e708046080003b0d2ce4821e13afa800e808007cf0368b88194083555b0001708010186c9001808c241000f208001330125848004,
  0x91217c0108081453900046c8016080b2c30005b88030080090500c4f880562070f4000c7f6a0c002a0493600024083ee19000058808403881000040980e8002c080508300a010808808001af45636080a8531270044aa07c4c001208002f92852b88024cb01f000263f1da400102f120400020687e0005406d6480006025c2400780803263001c0c8112081bd5d000288814a080401b0003e480321e1be000124dc78c0048084b293000184803008176a70006d48006088c9d5000040800c5b952800b408003fd6b7ec0806408071d10019c8806207370c00ba080150b004e40803c0800551005ff880300318c8001e080430f01a58480480804c0d00b1a480820800cb3049518804a087f09300016c804cd2237c001a0808617002008801c43908000180800185020130800640ea14005497ddcc007a439e8800120846c3700005c8100,
  0xf0774024608848e300015081c20800dc723675484aac6e928002a08024c5053dcc8014374164002a04b248005a0a301c000c0bf44c001208007e1002608803c08bfdaf00002080241b75580060047dc8005e1b48840002084c6c700011880180801af30015c8801808349c90004e8805203b6640044a596c4003c0803d1901940c800a080067f78fc008018a5d05000440311c8024c0805449011f508006080018d00d894801c022be401fa0801e01007408801e08024d900fc4c8024693c7c003a0a3f800024081ebcb0000d880180800c910045a8801402a6a00028cc87f0025a08872e30000bc83760768900014418c28009460c960001a0803f6701c004802876ec84001414a314007801b9bc004608071db004188801408092c3005d1080280800e2f00e70080c80804973000710806a08004bd1b59f4800c21a0140218,
  0x8003d100e538820a0804919004f2c80500801849034784804806581c0028084a1b30000e48012080001711b350801a19bb8c007e08001c1108e808022062ba400200805c09001b948046a53570003208021b3000d34806c0801f9d0f770c803410f28400480ae1bc00da07f50800b40867e003e208df0c000e0806c05013b408034022a88001808010fd011028805408067130003008014083880700005880360428fc02220800e4b3cff0881f603eea4003e080096b01354080de1081e400401db95c003e30d568001c6d2cf00048080005304e0c080a40c194800360802c2300789480220803dcf0151c8805cd9c49000640801ec1013ba88036080048b01fdac801aa07fd8001c63e5500096081689700165c803205b2a000880803c710083d0803e06d20400040807ed300060c802408bf74000201d080000a08054910010ec8078,
  0x2f8ac005e0299b8005c080074f0808c080be0803fe9024cb4806208007d34f8c80800608000710204d48018080051723ef6480a0c4266c003204dba0000a0802f5102e584800c6a1e7400300802309003954805c0800137044a7481b6023bf00256080b3870004ec807208002cf0055e08018073d1000de08002d70d1ed484fa41f68000061fd90c00340807d3b0004a48030356a240014687e8c009608e1067000028802208010b10027cc800e080019918273880240801f010142908006083cd6f0000dc801e080013d08001f7010109000a080caed000744803e5e9bb80010080474b0007c88086081437b00020c802408087350057ac80460a2048000c9b67c0001408001df06e708801e0802be700d7148016d443900024059208034808001370b497880c2452cb40010080001f0a58f4801e0803599003348801a0801cb702d314800608006f10953f880540800d2b6a2cd082100819ecd0014308184,
  0xd4cb4800100803275000dc88048019ed8002623327c002408008a50bde3c807e0801723035908801c0800301016f2080506ba140012408057d100520883d204ff2c04880804639001e5c8042b4a940004e080003d75703c801c0800b7b7dd8f480300801ab115f4bc800c479b2c00020802513002090802a046874002e5ef740005c076ca8000603494c002a01be18001808044530040b8801201a90c001e080187f00b5e88010080064700e508800601f47c000608004b10d38608066081643900153c800c899e740006081b965000870807a09f73c002817856c001a02def800660800ef902d08c8034a59a5c001a1be0b00024406e08008808006a12a9108805a0a9d94030210000e5064f00850409c4b0d000008804eb92c6400340827517000084804408020b90090948034080050300bdfc804249458000120806ac90004448014,
  0x2d86b400d00812ea700030c84b804c184000c44f5fc0052080050b04732880028d506c005e08001910628f8808c08001f301a0808010a1e020005645e32c01bc1e0a7c020408005030072c480040801f7500a8e4803808041cb00cddc80460791d00012080139301ffbc803c0822ad700009c802a08005810111c0800e06e734002e2c6988002c080064d0117d0800a4aeadc0054080051700978c802c08020ed00f19c801e05132000c601b10c001c08099f1007e84803e468b6006fc36a64800040804cfd000ba0802a080178d00309c804208028030502088026c8c7a400fc58f28c000a080003d080015d6f3c91001e0873fc0050080151707376c80400803a1f000f84801832624400600800c890ca4dc801e080006b67e3d880ae0801dd7006ffc80360800a1f0626a0807a0906c400063598a0001c08008230025c8800608ac84002408035330005dc803e,
  0x97920802aa15654c009608eba810000488008105c980040499398008004dba800060800b8d35faec80100816849002d9c800e5155f0002a083012b00008c801208007c3031408802808025f9016cf88048081fed100007880624b34c4004c08053b900f534801208008ad208f0880c8080045d016cb8803408001a309daa080a8663f30010208001b116130483ea0803571016308818608ebb4003008022210ffce4800ed849700040275250007e080042500f60c8062081f3fd001250801609479b5000024801417bc94001208020ab000a58804e08004e109ff4c801808010730dde24805a0822d8d000158807e0800b650444bc801e0804fdb00118080540a1348001821d7c8006608037a3001e14800404f1ac0024c34efc014a08000b56c5b3880181caa1800380800e7d002fa880120b8154007801e0ec00520852d0b0001e080200826b670006a0801c084c4510000788002,
  0x6bcdc002a0800e1d004920804e0802e6f0007ec80148071fc011a088c0c50000288004080c4550038a080a8088ad000260969bf700001483420caac000d808027b90293b0829e080e21900047480020801c13009490806c08248b90003e8800408020e70083d0802408003ad43eb58801e021d2c000e08039eb000830800408d9d8004208001cf01d5d4801a1337b0001c0809d9f0001f8805677f464002eb1f3f0000c08003f5003d988026c5cefc001c0809133000d748006045198001808001f3045288807407919000240800a93039148800408001cd08002c500b1c100ae0805fe30006b48018080022d18b9ac804257cff00024095174d000018801e08002e30065c480c608001bb0157e080c60852b400980a943c000a080dcc7007d108230080d711000a90833a0862bc00060800c2f0046b081140802273000ca880080534380066061684008209ad58002008319e10005f88030,
  0x800883027b5880360fab9c005c086d3cf00007480460800529004b18803c0801b31022410804208002810061bc803008001a5020a8480980906bcb000014800ca5973c0460160584033c08019490050dc80120801c2701039880500f68f80034080013745f2408098080004f23083080341560180036084b87700009c801408014e306521c8016616bd8003e035144001008081590005f4802a3c3d68000c27dc20000631fe9c000c13d5bc000e081ecc7000620807e02176400d6080018500d068809208003730158ec803a0800223045de0805c3f680800de08000431411fc839080c764021c0802027015134801008025d9043d648032080157f02549080761d262c0066039198000815264800100403c8004e080059f008b1480c8124bc40046080110b00f030803008008cb001d1081b2080011b02971c80120802e9d004228800a1ed38c000c080ab0100462c8054,
  0x7b4068004e08188c30001ec80fc3e184c01b271f5f003900800529004ab0809008003590cbf30801eca67740040478cbc0074086810d00004c8010051144004808011694c412480060800455004b30800c3f9dc800360800e710041ac801e33963000420800c310132cc8020027d8400640805d95013f2c80261171280184095735b0000308060081c7b7000f90800808042190005208006c36a6c004809446c004608535c700025880800802f7d01d1b8807c08005cb299d00801417bec80096545fb400100800dd5239f04809c27bf9400060801951130d58802a08002c502ad4481a6081b5290016e8818a08000e901f9a484620808f69000c30814008018d1029b3080042c4a680008126098002807f8d80008080055d08a598806c08000951d8f00801e0a6d5c007e0ed1b80042274a5c008a081affb001b708006078674004e0b3217f0000088088,
  0x8acff8036c02f27000581d87400042421c2c001a08010a500158880460800d3d0153cc803c080706300a65c8006080006b3d7e0880200a7a28000a080015b0fffcc802a0800bcb0038d08030080139307fbf0801206b364001e080032903f57080260938a4001e5ede2800044adc00006c05c238002c8d26f0000a3b31cc000e080280d0637a0800408008e10046f8805004b7b8004ca3f4a000421422cc004a8ac3f8000cae2db0026e08003b300717c80060800dff36a1888050a24c88004808237e500011880907a1478004614cbbc0032080a1ad000278808a139f240034080009506aefc800671c280004414fa38000408013d90264f0802a081693f000594801a080058108007c90033b9001c08002c52664f0801e08016db002eec801a0811a3b004ac080101595a0002a0b786400a8080021d0807b480804413ac006a,
  0xcfc6a0002a080071f01130c800c082cd9100022c804208ff391000050803601a21c0028179994001e327b28002c0558a00028080038f2c4870800c021f4800b408000e5027c90802a08015970010148030080008b416e14810801b5c4001a0489b8001886220800102bd92800669d9e9c01020842e2f0002588384080050902f2b084320804f2d00513c80cc080021d0271d480380af5a400061670d8003a08054eb026064800e01e748004c8eddf0007e21f20400260800a3d002098800615ef240042080a7c900918880640800581007c50801a080013700d034803a08022ed001ff8802a30000036b15acc0080823251000704800c4aefac00300da60c000a04e64800680802d8901361880be286fec01521752c8008a09637c000c080015104bc948030080062300ab948010c1031400420805b250009d88338b45a980180,
  0x20fbfc0076081de870002708014135de80066084646900008c803c080101f00481c80840803c4f003634800a0801e6d1122788008083cbad000118803c01a720001606cedc003e08359b9000128805a08017e900109c80400809e6f00755480020803dcf00f8c08058027db0003250cec4004008008db0fba84833c0800b3f00189c80120800ce58f9010865ab66f9400442db47c000c08017090016848072084cb19000088801619977c002006f34400100800125024924802a0809f050048a8805088b05800e41da050001650cae40002058360003a0808bf700d0d4801e0802d1f09fe708002c0898c00161332000012c7b894001e08021dd0430e0800c0800e4b015948802434e5400012d3155c000c0803eb90535d48066080ae610050e880020801d53003754802e0dc1b8005c0875fd1000020807e9d0d240034080039731e78c803c0800de516b5ac8032,
  0x80041b08004d5004dd1005a27bb2c001e080099bb9dc00808008006f100310080349e095800080cc958001007039800300a00929000018801a064e2c00ca0800175211740804e01b6cc004208003f500a0e0803c082af9700091884d40807075013b00801e0800df34b59c48020080041b0572448084080e6b70041a4801e08002570edac080221285d4001802922c0008081531d00010480700800ce300f96c805c0802b690022f480540617fc0046080028d057930809c080199701aa7880f608001010232bc8096081842700186080ea05a87c002602c0800060082ea330001c0800c08064f9001dd8803606badc003c0800a6700182c8036786c68001e080044503dd848072029b48002e083467b000084853c02bb7c000c0c16c4003c093bd40052084dbf900003080e4081f861000078800c08029a103447080060b1e9400320805df10007608042080e3d100055c803a08008530078a88026,
  0x800a7b01ffd0808a3dd674003004d404009690fbf000ee08007b50441cc81461acc4805681c1d180060427c68000e9d253c00360e2070006c10632800220800481268e6c801a08067310013608022080629f00033c8012080c1db004ba880f804c4c8004e0de82c00c00805455005dac803c09183c3000014803410000c1044634802408025cf00969c801432fe9400161ddd50009008ca3bd00003080fe0800cbb68760480460801c3d0044888018130cc8009c0800a97007560805c0800655011c3881e008043bd001a18820208002a100d5b48024089919d00003c8012268b48000608017950465fc804408384fd0001dc800a9d8f90006c080156b047b08803208021d70076ac806c13840c006403c80400200800e0908d5cc800c094525900001c802a08003a9214c78844a0dcd54017a0803853006a40800a131d0c0002080fef5000458800a080004908000e303e9c50012,
  0x800db70f72f08032087b69500009481d40800359021d7c8016080ba7d0035b885ac024420006c0800b1b03223880087f9c480016054774005a0801885001a5880560800c61015aac807e3323b0007c26ed88000e4882ac0024081273f00259c80460668e8001a080026906176c80103f0264003c20fe2c002c14b4ec00c40801b2301d754803e047da000580801aff017610800c02260800022540bc0004120c84003e6c9c10004008078a1012e1081d01be21000060816f0f000124803a142770001404746800280c637801640a5785b000010801608015d700ae2480d40800d0f029a94802e0801145002ac082fa08001c1375bf481b04b0b64000c3bee5400720274b000380801faf019600803008008dd00eda080240e01f800b803f37800120cb5d400320807159000460807008006ad0a218080440800a7550b2e88054,
  0x75f5ac00360816a1b001dd0801e0800e3514e8b4805a08040b10062a0805c84a618007e0800d4f00724c8004080205f0044c480260800dc7050a68806401a85002180914fcd000020805a17ba84021402619c00901adabc0140088085700016c80820800065080014b2588a100140a5ec8000a020304004e080007107de08803c08040610021f08044083028d0000c88016121bcc0050c9b50400be15444001a00803b0301fa008004080008307336880302d4b7800260805d0b00c0ec80667ffa8000ca05ce5c00080465dc018415da1c00c22ae3f0012a1db53c00d40806b8900be4c817802672400c208022e502a02080fc08001c108002930242f90060080cd97000118801c26f5b0004208016e10011f480180800d8b09de0c802a8fda68009601fcd400442c0bcc00c40869d0d00005480ce080016f08001b100aa510004022d2800388dc3b80034,
  0x80332f000ac88162158d2403d8080011b5be24c803c0e265c00360b5b00001a0ac76c00065a64c000780802a4f000850807e62429c00300800ce5015ecc8034080180701ad9c81980816403000c548264104c1c005a02fee000080df970002a08004190413fc800c168cac0006085581d0002c8800a3ab86400200355fc00481a36fc00340fb22c000e08b6700048080279b000820804ecc3c94003c080026b080049301d3150034080032b00b1e4805a08009e329de70826408008a500a3688354085eac50000c080540800419010818800e0aeb5c000c37a9540024080015b03122c803a0809bcf0002b8805c026b10002a080006b03274c800a08005a70055688014387820002408d6025000058803c0800ceb00a72082ac07022800a808227b90000c880e808001c900c0d8806c0fe79000360415bc004a0229f000060800251041d148004,
  0x8006110e2a0c805208051490044b88036080039708003cb005a0d00740801cb50008cc80222aff90002a08005b302ac9c802080c14c006610f2d0002e04b834003c08007eb618f3c80d237831800840d4010006208b695f000064807608007ed0037e080720801ee3079c14801403fd6c049c0800f31029a0c801208013af019a28812c06a0e0004a0805b2500082c80ae01e890002808000c10800161089fa101be3d0a2402ca08000b56d031080482c920000041692d80026059f0c00281823f4009e7a7e200034080019900a5a880060879ea10000848006028f20002c080d67b00222880520800c770040748020080092553500481ea08001a30a15b082f637de1c000c854f84003403f66c000608085a50048a88036080058183256c8074180614001eaa58980058080092f001cc880420813e6500123c80080fb4bc001e052d380024083c8150000408034,
  0x806e17003b2c802a08001b1016148805e0800ffb01104c803801a5f4007885cba4003408006d3006e948012080006b02dd20803608000a308000ad0412a500120800cfb1b90f080140804efb004898801e090f55300001c801c0800373004d1c80840813b25000144808c03efec025e504fc800900fdfb8021a3b0fc4015e0801aad0e4bd8821008093e50053788034080002506cfc0800e0800d2b045544802e0801af30008e8804e0819963000954801808014d500caa4805c08012b336666480120806073003b20804c26faa800cc084a2d30000308048080068300462080080809d010003108058339d20000c0800acf03b508801a57da74000401aafc0024081ce73001d048002b0b580000a02970c004e0800923004c50805a080022d026eec80900801145132c6c8092080050b0f86f88106082b28b0006548026063b8003661a899c02a00800097173d74800409545d300002480260806b410062e0804605e3140014,
  0x8166fc002c081278b000364801e77c17000a652b1a400480801f4900236480a41ef6ac004c08010c10099fc8008080006708001eb048a7d00a60800c5b00316880500f9bf800240806227001810801885dd8000a05ed040001e6af584004e08000950d5dc88062080015102b55c81020819fc90002e0808e25dc94006e080429d00ea8880220649bc0026081a25b0016d8803008045ef006ab8803c0d00c0003c0a8b38000a080204d00864c8054200ab40008080357d001514802a083796d0006f881b4080002f2a15c080c608002c50062c4811408010c90aa4e4800e0815145002390804c08015d7000d38808c535c4001840800f4d00409880ba102f9c0446080305b007c18800a08005090276fc806208000c7012520801808000a305e930806a19698c000808db1f70000448072066da8000a08011470024b480320800529053770800c0a2ba990000088018080796900a6d880f6081cc130015448270,
  0x69900007802ded0001208169970001a4801e080007f7460d080020805341000af480600a82a400900bfc2400061a3b4000100224a0002608039eb006b2c803c080011507d644800a081381f0009a8803e47aea4001ebe135000245e2388007837e4e8005a08526db00033480f409018e70000248044078a1c007e6c0c08032a6c251c0460022e2400420802027045c60802604e5440030080db1700814c801c43e2dc001a957178002ebb8ce4001408007d309da6c80520805ddd00042080240806d61000648800e080397902c92c80d00800fef1b62dc8084203cf4007808006d91f1934803e0812f97001708802442982000040f4698001e081b101001e9c802608013f3005f308006a191ac02e00807d33012f6c83d43cabec0010080db3b005d84801e08025b104e8408018081298300099080900801a3f011310808c072058000a,
  0x8062ff004f4c8054080121f00a96c802e749a780054080a44d001080805a729e3400540803dc100c17480140347b4008208005e70cf07880cc5239e00026080057702281c80940800529104ea4805608006a100cdc080240839780036081d3c0118080849500cb04803c1e621c008608c2c05000058802402777000b21fe4bc0030080833f000bf4802055381404122effc80024282c6003f205c31400369244f0001c0df12800320800eb911f9d480420801d690065f0808204f0a400320801f8500c5c8809a0b63c4002008010392f629c802808017f500e9f4801a41a9b0004ebe376c008408006d94ea6c4801c41031c002a0569a0003c08001a54b3e58808c0800095080010d1c2911005e08048b90006b4803608006552dd6f88068573928002a15408400b404ad8c05bc080611b0005ac829a08001f39e0b50800c0290b8000c,
  0x8005fb16cad8801c08007c9a585808002080b6d700035c802a81cf28002a0802ccb007ed4801016bffc00620802f4d00cc7080520800bb90042cc80365036a0000804d63000587940a0000207192c001c10908c0098080006b0368b4802e2317f800b006044801d4080103f00d69082da0805a9d0003e480380891d3b00009480f4039f2401981000043bff5a481ee053a68015a080008b034cec806e0df4f8001c0804f81001cb0800608082b1002d54800804a1940010c9321c00600816fa9000e34802c08011f50087bc802e08005bf09bac080260f2ce4001e08028f70b74b8802e04bccc00e60feb70009c06e3c80012084395500007c80ee4e6d08000e05845400300803f5903c16c829a034d38016008004eb0036d88036c65d8400b40808d790001d4802408002570e694c802c080043f1333cc803036aafc00160808e510018a8839e,
  0x8015bb00120c800e37314800100800107066648800201cd4400300a84940034080102b0050f48380083e4d90005fc80f40b0fc4000c944064002405f8d400c2080109103e7d0806408f50bf00004881d40800c0b08d300827e080462500049c800a08007db00627080440a1092500000880460802383002ab4802c052b8c007008001990ee7c480360805ae500316880740b731000240dfc78000a080164525ec84803e1255d800d2162e54000c5ee34c005a0c8ee80018080988300cc58804c502d40001a03e404001608005db0cae60805603704c000403fa14004e080070016208000b3054ec4801a5574b802c401ea9000160801999009204803c20961c000c08005d13ba5dc8042080037100ebb080207cfab0002823fdc000302443e002120b0e7c020294ff38006c09a92000120804cfd00039c8002,
  0x17aa28002e08003590b5bcc80660801c1308679080023a175c002e080004f08003050480f100369806940030080305902178c80a4c75a3400725ec7a8009c029320007e1232840040080007f0af47c801203ba00003003c960007265388c00b008007ed903a9482b60486f0002c0800133010ef88052080051732eac4801e0800dc70b9b68803655e5f4000e052e10002e036b04009c0800b0300a53c8008177d1c001e076b70006608001d308001e700c9a5005e08042f10091f88024080103d00168080540800337005868800e0803ec301948c80040550bc008c0800f7f00e1a482fe1f75e000840800043080009d88ebb9007284c1ec001e045378000601ae8c001e10000133abab0800e0859f40012024a30002408071150002488016454b9c003e080179f069b008046080025f00bf9480120800d81028d7080fc0803901001578801a0800233034d5c8070,
  0x65986c00220812ca100058880de07ec0c00321832d801c001d6e80138874308002a05106c000201c97000360804919025e44804832f104003c080073700efec801cb9dc54000628222800620800bcf324a54804c08005d51169648462107a4801165d8624008e08003b90053708020055bb0008808006530a88a0800c080397d0018d88072080106923a6fc800e083ff800401d113800061fc07401dc08078590003ec80cc081758d000de4805a0805d5b009ea880040286b000080800b5d1136e0802810c2f0000c02fdd80012083fba70000b480020438b0003c0801d95032e58800633e9bc003c10000254134ac805e4a338800d4080181d03bd50861e815bb4001c52f02c00b6080377f002710803401d118000608017630ee74c801e0b4060005a0a1bd4001a0800a4902781880100800e570066a88020,
  0x8000c50800529030c55001e096ea00014160ac8000a61a8d400180c207c0018bc38bc0026080265901f0b880040801087075c90819e85ed74004208026ef00129080080807dad013de080280802615002070800c080048b20fd48801e08002cfd79e4480c6080015108001b101af71006e31939c0016313668001e0807d4d000414802c080431f0048148096080241700b91880180ad772300000884020803d730015d483120e9b30012a08052ff00d20c80260801aab0252b080040802e85022e18803c0d93b0000608010af0b7f0c800cbfa12c00061ff800000207547c0040080f11b006abc800e08004c12f8e2080221d6b4400140b9a331000004805a1684400012080236303d7fc802812771c00480803f7d000da4815e083504b0005808288087bb9f000050801c084f201000048801e08020ed008a6c808408000f147348481e2080040f00a5b08006080075701b394806a026010003c4678f8006e,
  0x8004433c6dec84e608038e10026b881dc080006108001a50401f10018a5452000220667d400320a0b0800062b675c002e6443d0003e0bd98c006008004c7080062b006b0d0022678e700024080227f00acc8807817e728001e08144400663b05b000123016ec002c085ff4700005c801c0983dc0026220190007808073e7002360806009575d100002082ec0800e1d0c8568807e08015c1000a4481380836a5d000834811c080066534bfbc810c08095b9003f24810481aeec00520802be702da20802c080146f004a988036083bb8b00004c8012080364d006518803a51240c00360553f8000c080010102afc080ec08008c30160a8804639024c0048ba8d9c0012156198002c0807e55000c70801816646000540801381010c5881c22b4d0400b2080021dd23b1081b807756001d8086bb5100003083a472d168000a0c46a4000e08015111a9248802e,
  0x920a4001e02f170007010cf50003261ed540030080040f0037b4800c0a304c0048396524007e2cc5180040082fba5000288800e0801a231cd0b48006080022d07d8008004202728003c080a837000180800651771c000e0804e0b0190b8802805d378005c40ac9000f00806791002cb08180084244500013080040802b7b03f558800208009f7003df4800a195a500026d39ae4000a07a910005a0800e75001254859c08014a100340c821c02106400280801eef01f41c80240864840062025cf0000c0800f6b2916e8804e163ef4001003b544004208009ef0797e8802603a42c004c080029302c634803604b3a8001840d95800a8174cd8000e8d952c001c15afec006e127b38002410c8700054080011b04713880760802c6902457c802a7dc088001e08067270013d48050080041900480481fc,
  0x800ce501e64880023769240036025e98000c08002330149b0803c08002690d2c5880e808519fb0000d880321b6104008a1c92b000b4080247f000e388774080008901d320800a08001df08002ab0092ad00180d03ec0038080adf5000434802a62bbc800220eb94400180800ad90067148104080729500025c802a08006d900b10880040802a8b00ee80800e08dc5ef0000348046080008b03df088006080013d00ce4c8024080161b002ae4801208000fb08006b901332100385841d0002e02fbd4004e0838aeb000678804a3bc8e400a2080ae4d0001a080940c8bc8015c082ef070003c0803c02fb98006e080102b000f8c800c275e0400280801367003234802a0c35100072080444500123c824e1ba970006a0800083064e6c8224083783b00055c80880a7ea5900000c801482bd6400280800199039da4803e0800985003070801608ce29100005481528843c0005205093400a81721040050,
  0x2eae98000e0807525002dbc802a0483c8000c44fe60004803b4b000288f6040001e1ce414018c0a37640270080fe9f00017483b0c8ac5c0018027e440066038410002e080004729dccc806608000e302d0488002c66124007c07f46401a02d865c00d6425ca0000e5626540012080002f08000c5952d610028115e9000680807c37006440803008023c5000d6080dc08215ad0002e8800644694c009c0800377033354800e355f580006afaf44001c0f720c00323a7c20002a082126b000f3480540805d3100f04c80ea0800083043b10837604ee4c0150a6e8c4001e084450f000198830609d7eed00000c81320817e5b0002b8802422eed0002c0a9b5800e208004d5006234801e44fb38006e028bf4000c19200400100817a7d00096c801817835c0008080767300035c801228c1000004,
  0x7f66800360801b3b00147c80660ff87003aa08004c1081004834c0801ad7005214803e0827b59000d8880420848c070001f4800a0800185022a10805c0811c230005a8801008010c100fcd8804a083a1930003448028189bac0006133f6800065192f400320fdf2800dc080303701710080366c0024000c08011d70174e4804a080074b0afad8802408ba85f0000a080181dced0007c0800fef110dd88036cf6ef40098080553d01ed64807235a6280016080991f002814803008321190005f480660800e4b00186083ec08079730017a88094080023b040620801e0800151024ccc80240bc88c0006082b6fd00057080440807781003508806c081040b000d7080be080509300c68480f00ca314013808096c100023480260800281010c4880b2080018d089fdc805a123d8000b45b6c980054080021d11547081340545380048102ab8008e080051109411c802645389000241210b80010,
  0x39e040090080020908004c7011de500ce06a900000a08859630000b4854802903c0198080c86b00017c80ae0803d79014cb080226ecfac00420800a8b008aa8804408007b575f880801e27c5fc002e080026b00d06880060802e0d000b34801e081d4f1000120804e05e92c00aa07eaf0001c08000b508001df112999001e0ae81c00120cb0b8000604b8dc00720801cc903d3c88018373b480048089accd000048801a080006d08000df050fb50022443cd000081184e000c60800c8949df2c832e080009517200882c00801c8b000e4880160804e17000dd480480800101289e9c8062059e4801060801e2b0188dc806678cd20000601b59400c2080163d1837f080060803d2d001a54804e08033790005988046186a4400320a29f8001ec63524002a1800011cc1988800c02fdb000460800e17013d6480a87dc10c0098080031303187c800a0802da101f5f0804208007b50058bc8042,
  0x2c7cc005a081f271001608800249ce2c005208003e5067e60801e086e1f100006c8006100008312f9a880180800f4d052ba8802c080078d1ab390802a08031ed0702ec80d601daf0028836a5c0000208004e1100bec80060900a6f00005080de08028bd0a18fc80100800107080010d3c527500140d3e5c0034d87b9c0012a414200048209e500012055fbc001a0dad88001e080adf30002fc80240801dc5002b0c80f43a96740072080035f1449d8801a086232f00014c84fe0800c0b0339688060080096b00ee8880280a3a28002a08003c700bc34806e080155f020558823408e9fd7000010807231687c001608078530069008050080045d6339e0801c03acf800060809dc0050081eac7000ddc80280816b17000c5480060800e71033ea0808a046284006606a2c0005408004b1005088801a0809bc5009074800408039410259ec804408001fd025fc480420800469008650802808063f5001b0080a2,
  0x104524004e0935f370000108058080183b21af20805a08001e704cf2c80e60801d8900c26081620800da320e3ac811208009053fa9c8803c08000d3042f008162191334009608000e50eb83080ce06d3c40024160ce400420803a87000c08800a080016f03e544805413a8a40026080042d009b60843004fbc0002607cacc00940804e6701692c8026081474100188080480b99b00040080158f0014d0810a0819c2d0005b48004148f74001eb16b2800ce092464005a284c68001c08010910572d0801a01f5c40096084eea10003d0816608085eb005fac806e8d744800760806d27001cd4803e0819067002020806c0822a1d000c5880040800b8903414080ba0d398c001408112270003ac80160804aef04411880140801357002b1080300809257002030801c080050b002e0880d20d440c0092d544b00040080b4950010508072080013d08003a903bb7502e402fb3c02fa08187f7000170806a,
  0x56824000c080cdbb000fbc8016080e5750010c8806008000a357ae188030c5a618003c080358d000a80800208033fd003fd480e408018850025b482f22610f00024075e280066080455500065480120b9f58000e08091ed0002a4804e08001f752de6080340800bb75ebbe8806602e884004209fa38005c080f0a3002150808a01aa7c007c06eae4008c01def400040f009c0096080115f266b3880c808008ef4279888280082e0a30001f880f2053584000a08001c901ec3080901ab0b000080804783001a60802808005296f0930805c080b1d3000db8804c080011b182040808008013c30031c0802208016cf068f7c804802fff4015e084e1e5000110811203629401d008005db00478480100801511000c0c807a3752f8000c0212c0008a0a24cc0012ca1ee8000c0800089080074b0353910028080091d0337208096080a373000e4c8008080152924ebdc80220804bcb03a260807a,
  0x8084650066cc8054088e3130000848012080078b00b7488030213498000e100003b99e80480520802e9d010c6881b208011a50044cc8022080b15b00330080081af9f0005a54d774006613ef1000060804897012404800a0223b0016a080683f0006a4805e01f5c00396080008307fc8c8224173cfc001808187c9000314800401a214001e23d018005605afa4004c0867eb500003c80620801933059b90802408036e9004568804008006bb82cbd8802c09044e9000010803a08c1cd500003c809602cb500054080642100145880900800a3d057438828a083f55d00020c80062d2cf800360664940096952570001017055000240228a8008c08054c500e0b0805e54abcc00cc512f4c003e12fac000ea0800d3f0327d4800604e8e000ae29b11400220806fd7000cc0812e0800b510ca27481540807a59017e4480f897fd8400ca087c7d7000078806e,
  0x11fedc0028080136d0032048012080035b2863b0809e080023932365c80ba08001af00a480801e080033d0055e4802408098a700033480720800df30169e8803601e7c400222358d800de08000c50372fc81500801a2103744c802c5a220c00280803901033b3480c2041c60000608012b900250c805a02f02000180d36f0000c0802c0f001388801e08008c3011224802a08055670134f8802aaca6bc00240800ae7a1d484804608011c547ee60806e080661d0060a4807208257690000e0807622e3fc007e090bb801e20901785000014816c44726400140e4dac00222c019000200800fa7021c50800aa388c400201adafc006c7c879c014808036d1002ff4801a076e40002e62208c005a0800287030b1083560805a9d0038ec81980bf50c019cbcf604001e039f600038080a56d00a4b0800c0801c8101a73880461ddd7400960806c190002a08006,
  0x4dd0b4002a26cbc8000205137c00180aa50400e802a1d401bc08090af0008dc804a5424b80022080003d080065304961500260800089080085f0202890030029a380082077ae400ce0808321000218829810762800c208069f70004dc801c051c0c0008301bac002e08004c75589c080120b16b4000808022db000d0c803c29aa040028061b8400bc03e08c040c0802a6b0b3bd481c8080003508000efacc8e5002a087e3cb00015080260803be3006e8c8078080808f0002e4801604a148001e0e07fc0014081721b0001c480c408010e70046bc801402a2fc00460800b8d0ca8d88006081e9670008f480cc0800133080035500cd45002a0813c430002d0800e292f1c008a08c7e8b00002080060802fed0232348024177eb4001e080cd090008f0804c080059f0a921882fc08850ff0000808082080c101001c2c80e41fb1ec044a25062000080800301017d70802eba0b4c0008,
  0x133ccc00220801c3d000a08801a0800e75001d3c8004081af8f00024c8014080658f0065ec80960afb86b00000881b0043e88005889d918007e08042c50310bc801408000b508000c70154fd00d808085d3000484802e0800abd43c6c88012096784b00000c80143ab8a4000a2093e80054780f60001e08004cf00c09c8044080052924c7dc846003bb1401d008078bf001ebc807e08001250580c080300806f1f001ca08060879b6000100afc8000905bcc2000120b3b5c000c0801c7314103c80ba0804243018c90801e0800f95007224800c080263f00348c804208021c700cd0880f00800e35020b08830202570c000cba44ec00120bc9180040080f4850003d8804e08030cb02072481b80800d3d164fa480ae01bfb0021c104fa80006080ddcb000104808e0801e1300aa70801e9b988c006208000ad0b5a908016213f3c001e0838ec700004880c6080076101647c807202edb80006,
  0x804aed01f3b0805a6a1b5c001e080017f56a9008030023b20001e07f884001e7270f8000e080102500ea64807008667d90000fc80260801393033aa0802408004bd0b32d880a016e07800b0080016108004a301cfb9004cafc26000080827dbb0002f080220803f91013a7c8024050cac001408caf400640800061080006b0ab60d001a08dadbf0000208004080e4e9000c7880ce1b8d1c002e0bbda0003e02f47401020802d1d0019a080480854e51000070826a081d4910001548186080069d322f3082820b69e400100840b2f0000fc80060800191219180805408bbe5300004880de855e1c00489407f40012080374907438881440800133043860803681273c0024cdb624008603cee00010080582d00540080500800617168620801c080146f000d08803e08036e300734c8064a5abb4017c1012f401900801e25007efc80060804b6d004740800c0adb08001408069b30053808042,
  0x802b6d00071c82c80801871005f948024081855f0001748078087a8670000548072299d6000120800e5729070c800e08002a505b82080ba16a59400ca14821800b0080ad650003c880c09f26a8001c080003b07d4c0804a08007db021874801e2539f0003c0801a7d000d188060740998007008000bf0a3db8806807a6d800d0081172f000c188006791ebc003c0800ffb00621c8054080a67300063c81a608000c10a67b081de0253a4001408665c000a07033800064ddbdc0024080a7230098c4804411a3f4001c195294002c431a7c004e0800119090ad0804c1f210800a20809185000834800c080b38100086480aa0800859005eb8801c0b5b30004a02b90400421acf4800ea0224e4001008000d3080010f1dde7d008c672c9400780808365001f5480dc0806f53000474872e0829c7b0003688024081d6f300070080180844a470001d0806a08024af01cb6c8006,
  0x80281f01b48480640e93940050080d4810005ec801e22815800340800b2d2501708008080129739e8a0804038b320004408007131c473880042a91b00090614bb0000c650298002c1117400168080d7a1002a7081140359f801a832dca800300800cf1010848800808208510007a8803a08008bd04620c800c080012501467c80de08000ad09f540808c471bc8002e08334df000114802c10ee3c00300f7db400300fd0e4008eb7856800ae11265c02340807735009c8481ec08012d1022ca4800216c258003a0800b890024cc804e080063d0573d88014080067f20a6408052d1efd400c205c66800580802f45025278801408001910e864080ac08004bd04cf9880e06effa800040800425327ba0806e3f1e7c00480800a1309952481da7c8680008814ec50008c130e5800a678972c0162080ca39001398819448b420002a,
  0x808293012b4c800c08017f528be04802608013d5001928808409322a5000020804e089257b00008c80300800aab77179c8016080bae3000348803008156f1000378801a08114df001c04800a08003cb02679080600803481001590800808002f500ba808016080002b0c149480300800a81002b2c8014256984002a080205f0a9e98802a0260cc025e13211804f8332bd801ae08003f5322ecc8068d1f80c001007c164000c08000fb080040f03d85500420a1430001a08f024005a08030d100306880240800445018a608012080058f007754800a080d16b000c18804208025d901a6ac80420800eb90311a0804e08026dd0415ec80180801777087f54806e0812aff00015880343ff81000122537340042080a6f100073880140844605000040804606e634013a08009c7007340820e0881221000114801a26081000d0080102b261750809808022e103bfe0805a254b4c01e6080035b0e0ba0838808019ab00cf90801e08005110805a4802c,
  0x80002f08000475b66610132059ee4002208051f702e848802408001a3080064d00a7710012081ec59000114800c080015108001a5119ebd00504dc95400040243cc000c080055101c764800e023c98002208013eb00e46c802a04dd00001e13fa4c008604fbf802e20805bc9008704842a08000350800049051a21002499bb9800967ace74000e0d6030007c4d96b8007a46333c000607ded800400803b9f000408800e0320cc0010080147104c9bc809c9c05040090080035502855480961973e8000e55826c002e088443f0000608008096993d000010802a9a5a84004e06ece00016041664005608006fb049ef8803a090c84005a0b1f60002a0c2d6c0032a86e4800ca6af04400560801ad5001898807c0800481052950821808033b90028408150244ba0012608008330e4c7482020805cd700a590823a082969b00018c806e442600003a,
  0x1eed60020608009f5b24a1c80280800b1104016480300803dcf05e8b4808608001370936c8804208040870037348082080032983ded080e60802b7b005e34801608008510b029880c609bd3c005c02fd8c00400800fd30036b480240a55dc00081d9f8c000a0800e75003fd880ec21cf1000185172e000660800cf7001324804605ce68002002f168004c0801a0309e7308002080006d4a30bc80460800347137220801408320030002a88048081a453000e9882280cf128000408000bf401e50807419b75800280816c37000108820c081c5dd000080801608001a3b51184859608038d50006b8802203fb94001e0824e0b0001f8801a05f924001c08775810000248036080056501cb9080060904bc002a08000fb01a130802a08038cf0005c48002087788003a08034af009abc800c0e12ac004208002e712c078805a07f47c002a0800773006300801406b948005206bc94004a,
  0x8122270014e4800a0894ff100004880200810763001928800a080098f004524803207882000fc0800e7d0289b881ba080017f080022300a68d002c0fa79c00462af57000480804c1b000b40804e0802831000ef4800e0a3018012c080195b02ab3082740800fe900520884d0025568000c080071f005770801211c974001c030ad4004e0804d6500b89880185105e8001a0800823001e44800a088560001809457e3000030803008000352d51908012080198108fb5c80180816637000504802060d2bc00ae080021d1166e080520825a4700029480140800c9d7e449c8034080333500f23483aa082a6310002a88084b00ab000460806d25008d8480260800905038ab88034a9d610003e081018900115c80403428f4001e0800b3f28612880b40800083080015d223f5100cc09ba67900001880421c5e6401e608d8503000018802c340ab0000c053cc800120e078c003c0da83400fca1c69c0052,
  0x1ba8001200801a2f0024c080020f92a4001c06369c00180819783002244800c3e31b400180cd50c0060713ba4006008247a30000b4800e08023d500223080401c4d3000a408178d5000748812c08410fb0000d08102080722f01921c80280c2c04002a052ab8001a0803209005f0c802e0803cc70515e88006832494001208277f30000a8800c081675d000e10803608003fb080051b005a250012080002b1a64c0802620ff6c003408919c000808051350083cc802808001191c776c804408004cd55f174816e0800089244198803a1863e4004208008330510308002a3f5ac00b8080024b059a3c807e08003730113a0858a04a24c011201c518001408b7a4f00008080420803be10038fc804c08005db00f1bc809e1f8aa80088028c98000608046c900597c802c08000c519624c8042080247f01b3b0800408002952c4a088074080044f01a3c080421405dc003a2ed4a8006e,
  0xa607a000020835b2700010480467844700014080009d1efe388028080010711f8c88048d9273800020bb4fc00540804c15009c14809c3f034c00101be61c001e0800c6d05b3388008082226b0003b8804c0812c71000120800608002ef07f5e480145010f4000a08028f7001d88800c080138702d6008008084773b000190800a08005bf0093e4804a0a6e5800cc05ddf000040806e8002608002b39fe50c809a08003130083e8803602f58c02ae01c72000d8163730017a080082123898483c008088fd000cc48022080475d000a08804e07cd1c000c0a9a15500000c8062045880000408049630005e8801e45f1bc0012080110b3706c8800631733400140801f51000ddc802808005f3194634800e081b9b90013a8808e0e99640030d549d400020afec800280800175047628801e15d1940006072420006c0800b47007818802c51cfb00058,
  0x35aa80000e0824e090000ec8034d4505c009e081541f00314080300712a000302fe3000006080115909e6e4800408010bb03426c8018094e61300000c80f2081c4270005088010094f9800120800fbb01787480180eb2540042080017f08001d303b46100f20804bad015ff48054080092303b29c801208001254e527080820802063003f9c802408002cf07188c819e08001af008cb883fe1f7314004e762c7000244715980004080191b000e408006082de710001d480483c3f0c00ae6113580018084d3890001f8800e081cedd0007fc804608016070a3530803e01b68c004e0802593047a0880120823d4f0003ac80280801c2d002bd4806e0801c3d07a9188030028918001608022b702fe2c800e083d3750000e0808a12fc94006601c400003a0802e0703f06c801e074070002669853403600315f400a00810b890005ac801e08151510021a88078055c38057801bb680004,
  0x5628c00320801db7010d1880240806c65002080800a08646eb00003c808a0800101019b7880fc080006b080006d0475e100500800509006a40817a0f6cf400ba0800ffb5963388082080028d2c13548006072fd8008c080b28b000d70808408001a500bb28844208013af00381c828a08004270a6210800628e7b40022080055d236340802408019ed07a9e88024080151100a470808c0558c800040800b23015030800e0818a4f00230c802e080004308001671b41e9005a444a74000c08003b33b766c813e08046790003f0801441ce78003c078d90004601a4cc00242e23fc0014cad50c0004080247f007674804808408d300003c8002765748000c080ce6500538080180b62d000220d1eec001e0801b550ce7f080b0080055703b8708142080001f173e8c859008077410034ac8018a257440226080321d0066f0805a08014b1088bb480320802345001dc8801803ff3800820802ff90064a4801e0b97780024,
  0x180258028208163f9002cdc8056080c81d007198804e0806d3f00ec5c803c09965c000a0800097080020b02b8f100060a4cf5b00000c806c218de4027e0803af300ac30811a080bbf900068c83fc08008590b7614801611305800140802eb1001930802208010c939b8ec802a08b08e1000078803608002f500b76c80c6080046901dd608020080429d029620807612ecf40020080cd67000164801e0bed6800c408001d31b0210800e738d94004208005cb0d10b0803a0802983013b2480240800a5705e08c807e0802c8702b8188026080841300ef2c804608020c30057c0802008003e518b00080404f60800096170cac00a8080017500db84801e6a243800241de3800150083164500042080e403de4800e608008ad08e12c84900802267030da4804e081a96b000090800e080edf100181480060e13c8000c840490001e01da7400640dd2d40014044c14000a0800b57024db080364c6344003c,
  0x6f6738000e08000e5042ddc80ea5d8f4800aedb1f84027608001cf0245b0800617eeec00f0a44ecc002e0804b0b003f78800608028030893648036bd20d0001a080c1150039948216080099b0ff95081f82a0e000010080009701b1e0803c244f98008a080184002a0801f01002400800608003cb080041900ad35005c0806db10019cc8070080c893000174805006e9cc00100b7624007808c49d300003c802a080486b0175c880060debf4001808e5cc000c080ca25000bdc801408027550009d4801ed3c22000101fe780014c327ce802381f34e8010e099804005408012c114f724803047dad400062eab98005410ae20002008004a308004ff00362100106fd740002608015110094dc800410ba8c0024080325d0008c4803e0811a4f000fc8800c1083500042390014007c080043f01d4b48056080a309003c68802e028a340012,
  0x4a0140011408ba317000028823a08601f10001cc8130085f87b0001d4804a0c4d500010d1b6b0000e1dd13c000a080002f08001a5129721002a100002920934c803e0882a3b0000b0805a080136d003eb4803a0800da3005208808a08003a9093a1480320808d5b00ffd080186d7140010e01fccc0178164bd4023008075eb0019ac802208004450049b08288080001f1588808030057ba00020080040f0077608016080269f000bc48030339ce401a437788c00cc04022400500801eef0945c48004a4a534001a080bd0d00399880180805b67011498808e08091f90008348002538438002402540000660837f1300008c800a08000250dce608020080a2bb001420800a0800b6514d2f4803e0816f370000d080b40879dad000038803608061f100de048052142d2800480726a80014c7cca001903a8c0000200380c0009008013570015a080220848340030081345d00030c805a,
  0x8bca6400240806731000d5c801808000bf0689f48024080074501197c803e0853c00034080002f080035914fda9004e08017bf0252fc8024080dab30002f48006080205f002e0880324b829c00e48581b400420805e9f0025d8803408001f30f4650802a0246b40012080107b01c81880200359c80028028b78006208182cf0007e4803a038790000c0800119077718801e18d404005c0241b4007608001af11c9e880020803607000964806c4f4e1c00724b2798004608007550366fc804453aeec001c11bc1401880800313648ab48670080e1ef000564802a08017c91c3398800c08001fd08003b9011c71009e0a450c000a01b720003006720000540800de7130548800e080003d104bfc8066260e3000660807835001ea4803a2674b0000209776c002808003b30049ec804e08002a513bb40805c08062e900026880120807b2b008f0c8064aaba7c01742c3604007a,
  0x800301008724807408011ab0017d48016080157f033a20803219a6bc000a080001714b1e880124242e4003208001670141e0800c08001610421b8803a19a0640030080539900399c80420800f07085230802c26a118007208030d1045cac807608012bf0421f8807a1af59400c0d983ec05fa0394600258090215d000010800aa80ccc00260663b00034081b0a10011888006080bacb0012fc803e0803215007d608016080062f03099c802c080277304e554802a0801669215228807008b46f50000a88026080033764eefc8054095e64002e02bae8000e080575f02c7ec80c40800dcd00f474803c7e7fd4001e08011690198c080140800d8b0077d8801608018b9001adc803c08000f104acc480060807d7500d4b8803c0604b000060800557008d3c8036357a38006893c188001c08010b1170250801ed583c4005a0645000012080091d01413c82ae08000ef0800305016881039c081387f000a4880a6,
  0x8002c5878a3c80122d56100044085688001e09fc28f000014802a0800685002ba8800604e7cc01140c1e14000a08030bf00b010806008002f504be1080020801387017bfc80160923a000d23f37a40062a1dc3803662736ec024602236001aa3d0874006408007cd04ea5c8030b2aa9c0014043fb400160e30d0003c0800bc31f6d2880f004e13800124b1bfc000c4ca784001408006a300c6d4800409a20c00180803277000a5c80060303300036b64d1400320800137a67e0080f60b8e3f300000480c6c532e8006602c464005a0825c4b0000e8800409ed000036081921100015c80120804d270004b08054082add5000b88822a6ae91400dc08ac1f300006c816404aa14024a08000950d0020804e080413f006ad4801e08118c9000d68807e080531502481c8050a67a94006a080015b0697f8c05008246130003e88022,
  0xc94e30000e0ff13c004c0800fbb0022d4805028a62400243f613c0012352b70000c01ad88003608003130d9a2c8010080015b00acbc8020081a30900025c800608a085b000020806402ee1800680872ca30000588030083e6950000c8819e0233ec000a08f798d0000488062080a7ed0040b4804208008ef048dd080360801df9042454801e0aceeef0000088016920244003c08008dd003894802402a9cc0050082d46100008c802a81309800060800ab50603dc80343af9bc002a01aac0000c080370700439880508e75e8039c4052b003421a409400101c6bfc005a080025102dbe8800c8cffa0001208060370010bc803e0803db50053c080300802a8b0118608010080492b000fc0802c134d280004021ea0000c080010d0122e8805a08085ff001f7480189b2adc000608004d5849fa8804a18d574010608007e1001c9880120800af13adb5c8060,
  0x80023b036a40804c08e6f8008c2662300216080092339640c83ae07181800cc08059d101751080ea0800d8b030ecc80520800e870af75880840810f030001b0803201c1fc010e0805dc7004db080e40aaed800161d8f8c0006043f50005a4936140036cc4830002a4d2af4008c1f3f6400100800e1d2db8ec803c080ce99006d74804e0ab4b0003c080b8f90001f8810a080074b0236e4826a225eb000b208004cd0134ac82de42ffd00040080d3550007b0801e175e0c0006080244d00f28880120800679014cac80020804fa90289c08028080149918d7d0802c0802fd10018c8800c022100005808007eb001e308002449a940004080673f0005c4803008363f10000e4800c2b37940006310ec0008a10ef8401560800dc702b20080080800e751cfc708018080006508000f10337410030080061f96442080e87274d002ee086d379000084823a0800a7b6e30408138,
  0x800bb70043b4809c9940340028080033d012b94809203a92800060800199da418480287053b4005a08001f300acf880540805efd005c10800e08013c3279f4c80280801025002514800e0838a43000188802e81c294001a05dbc80042081ffff0000dc8046081774f000168800e111704002427202c000a08009d900f0f0800c0800259341e3880560e3bdc001608052b1008700805a08011c50057e4801e0801357002c10806203d214002434db64002e080017f9a5858800e08013070f934c819e0800cbb01d93083c64a4cd4029a08000ad078550801601b834004e080269b0dd838803c080099b57ec7080540800043058488807e080b6630097a480f02bba740020da8c0400160801a050613e0806c0702a80026080022d27ee94803a2e14480024080a561000180800808004693c4af080280803161047ca0802a036edc0008086684001c0803ad5001af4802a09584c70000308038,
  0x1acb8c00120800067b9a3f08012021e1c000c0804f75000ef4802a080356f013d408018026cd00036050b74002acc4d10008c7255b8005808001a3383328805cb582500022080e7c5000a5c810404f14401300d46f4005008008210049dc86cc0329bc004c01e62400140c40b400400800a6101607480020800f0b3319e8800a0806e15000c0c801e081be8000e0800e7100211c8052080467f021c78804803baa8001a08139d5002da480b8080006d08001e704c35d00060800295430d58800c08000490459c0800e03f6bc00100800a75002ea4800e047f38000a0800b93198744808c021a04000608007cfc6a750805a080197900dc3c802808000b303366c80541981a4004a08019ab0d02b080061e8fa400880e6244003288b85001206dbbf0001836ef0000580802b6d000870858e835aac02d02f6ae4004e96d7280002,
  0x3611340008025bac00040801d230622d480680c6dac000a080bb6900027080600714f000800bc6300124082cb31000378803808011f5003ae881c0081690f000108828e081ca7100015c80440800b89010504804008004e10214d48062081a9d500047082a4b58a08004a08033fd0112e4800a4c50600056082ffe300022c80160800905c4ee88800e08ab7730000448040075c3c0024080013919f1948092080c719002e40803c0801ea100c1e88022084e6350000cc80180800dc7001fbc8014080fe690010fc8040080047f01329c8032080156b0b837880460413dc001a0805c2f001b388096372c5c00640800d79003324808608269a100029881ba13251c01767510880462106f6c004e080082900260880340801ca500a6e082960804c790012f480300807c3700fbcc80040800a1f0037bc803008007cf01b0b48002042de800220803a1f00141c803cd2bae400140804d9b00448c80600814783002c848028,
  0x2db34000666432b40122072470000413a5f801d608006ad1ec3c480dc03084c00140801d4b0011fc807224a1c8000ab7459c001e03e4a80032082be590000d480100800065032cf48014080e0170014cc8024080258d00a21c807c0fae6c00e67d1cb0001842d480032213f524006208025b10007b8802e0a0824006c1374540198080ece9003f0c802608016f706c218800a0800b2d065c0480140ca5c40028082d9eb00005480384191ac004208131950005c8801e08016b50045ec80d20806d73005ca8804608019c701f734809e478160013823b310016618d4c40150080083f5b8cfc804a08032f900b5308010b72610018291f99c008e090ce4d000030814c021fc8011805c11801940800185a5580080400802eb701788080260802a8900eccc8048674534003442a3bc000e08b0bbd0000208064707e380036,
  0x802e850a17b0806408ebf9d000048804408038d70005608124081ee170000d8825808009071b448880140803e2f008300805e1169c4005409df14004408032ed0534bc80300800301226dbc807c080033501335c80da075ff800481b8d28002e1c5bac00b097109c001c085c33500009c800c7708ec003c080afa3000f6c80260d4ca80064186120016a4358a4011408767c002a080015d080031d017f91000c039d48014a080009508001d302bf4d009a08001e70b1b10800e08000a705077c80580806b570105cc803203958000a8080267b06589081180800175080018d0b2e01013a0663bc0078da2214025e0800277080034700dd61005e2c532c005a0fb790003c081ff6f00019880a80848280192082ecdb00018c802408011c300a0bc806808072110124ac80120a7198000a35703c00260fd5c80070080277f057648803208008a539d154807008033eb010adc802005d6bc0022,
  0x800097080018d02ed1100c00802db30097b0804411c858004855f5b8000c0ada40006c086a4150000988024d15c6001fe08044a5000d94810808ac7400280355bc02be8dfac8001e028e8403b44faba4000281cb60001e0804c9900a6ac800a03ecd0004203adf4000e0e0b900036c0910c002a19b1300018242a400040080041b0660c080b4082308004a56a5ec002848b0f4006614cd180014309e80004c080373f001428830e080045d7d0df480061013c000228d143400604c9b9c011408338950002ac81be0800493010dd8803608c12dd000044801e,
]

theorem S0 : RSFrame.seg 52999710000000 52999710997564 0x410400000110500114000114100000414410014410104104410400110114510114104114505105415554515555505505155151155145151054554545545545151145555155555555555155545555145554551555145544115545145115155551515555545555145544515555145145145555515155145545555555105155545545555155555105155055555155545555155555145155455545155155555145555145555555555155555145541145554555554555545555555545545545555455155545555144555155545155555555155555545545554554155555555555545155545555155555555544555545555555555515145555545155555555555555555555555555555555555555555555515555555555555555555555554555545555555555545555555555555515555155555555555555545555555555555505555155555555555555555555555545555155155545555545555145555555555155555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999709991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52999710000000 52999711000000 52999710997564 0x410400000110500114000114100000414410014410104104410400110114510114104114505105415554515555505505155151155145151054554545545545151145555155555555555155545555145554551555145544115545145115155551515555545555145544515555145145145555515155145545555555105155545545555155555105155055555155545555155555145155455545155155555145555145555555555155555145541145554555554555545555555545545545555455155545555144555155545155555555155555545545554554155555555555545155545555155555555544555545555555555515145555545155555555555555555555555555555555555555555555515555555555555555555555554555545555555555545555555555555515555155555555555555545555555555555505555155555555555555555555555545555155155545555545555145555555555155555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999710 * 1000000 ≤ n → n < 52999711 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999710000000 52999709991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999710 <= b) (hhi : b < 52999711) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999710 52999711 RSData.cov b hb hlo hhi
