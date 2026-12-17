-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065392
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:49.597675+00:00
-- url     : https://prove2.me/submissions/ef92f9f7-5b23-40b6-8369-e5add27699eb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065392. Every even n in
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
  0x80185506cde080cc080d427000468813a0813cc9000c7481ccd303bc0090080015108003d7028a05028a08016e107e128815620195c00faac44180006080005906a4dc801208126ad001488803c08046330117c0808c0800c110b40f880427a30bc00180614e4006019d524009a021780003608020ff10ead480020800aed0021b0800425f1b8000e0829bc900007c803a080015d08001d30c0559001408c01c9000050805aaaacbc01180806fb500adac852a0818875001a3880580800f671d49a880ae0800e3b6d02e480ea06769800380f70b8006a08015252f8d34809643744800081d2fd80066087e81b0000dc80180809a1b0004b480220803cbf004008803e08a4d650000648004ccceac007208002a157ef10800e3636dc003404797c0006134e80003e080a5cb0004f480300800043080022d2cad1d001c080b10700090c80065314e0006245aa8c0012091438000a0808fad004d949636,
  0xd5b6c0090080b89300376c81660860100032080445300085c80220852ecb00031880180833f730001c880ae08708d300018c80c8b14724019802759c013608006bb06c75080660800e6b003d8c8002080184d04930080c408003730245b8801e4fd1fc00680803ae500bdbc8030079ab4006401be94003e08aa3d7000058800a8e89e40042025170004e3c860401880899a4026e080dbaf000a38804e03a0d401103409dc03165682c0001a15d62400161735e0003c080b5e7001d8880660802db300087c80261e7210022008c6bb7000090800601ffa4003608000a3080048b043279000e09011c001e249bc0001808000ef17f8d08030080075101c7f0802208002ef0200f480309f9edc001a0801a11000bc880f008008db001a98802a1e25e4006417604c003e28892000060800a8100263c800c080015d0800265017aad00be08000490800223034bc100f0,
  0x858a9500003080248d95e8001408028bb0007c0801633b10c002009e9fc00300800373007ae481900800a13042c8480aa080009708002e304060100e82b72b0002a02d2ac0038027394000a5200f8002009374801b601a75c00040e50d40006080009508000f105593900c008012230508f8803808008e102bbf8810808040bd0023a8810c01c980001e0800565002bd480a208006f72994008038227d700186078b84000408028df04ba748044080015b7e002c80f40f060c01940801d6901b7b48124025a1c00e6085bf7b0000508028080008908000b52d0781002a080119b018fe4807a76c1a8011e0a8534000e392a200004c7d2c8004803b358000e0814c11000574804601aee003960803d9d0196d4805a0500400032158f84008ac59ab8001813ad98002e08012970657fc80089bc90c003c08013d504a9a4806008000c77afccc82ac,
  0x1a06400b65dd4f0000a316f14003008024df003e34805c08009710032b4801208149cf001960805a14d0ec008203feb8020c08010bb00185080600801c55050e9082d0481330000401fea80006080121f1f42748086091dc95000010806a088be7700006c800608bda9d00003080185b4e800006081ddeb0002648006080020b03e328802c025150021a08efa4003801a6a4000608068bd0022a081bc08007cdb2c1d880281715e8010808008276422e8802002c8e800060768a40028080074f15a55480540344c400420801b310468c08048087b700150080df85001a7081a00820533000a70826802f580001215906c00a23985c800080a3708005208038dd00099c8002088ddb1000020801c080125306718880148813000030080110b02ae60801621cd5c0008225124011208000bf02f34082d23ab67c00063c3d900070,
  0x56e71c00120ca1100002362af400167a28c0000632f8ec003e080156700e768827a08005030ba99c80ce0801b5911da2880480396c800fc02c720004608004e110b8ac80ae080044f1e0b5880d40b16700052419ebc007e39e49003f20d5554005acebe8800480874c83000118800a083879b00021c805cc385c4001c080006d12348c801e03fd68002608031f700757c8046080ca37000270804a1bf4ac015a096688f0000188066d09314002a3596b8005a021b7c002a0800125011040809e08018a7000f74803c080ed1f00010c80a20800751077ea8803c0801271000d108150083527500005082560be74c00fe03b0f80042d9eaac00040800ab50015e4807808012cd372414807802130c00c60802a97039f30811c080133703cbc88018080480701de88802205f34c00200809ff5000a5480e4080050900310c819c0801529002ed48144,
  0x80025f01140c80240d55ac014408002c5005cf482360805a13000500805409a7d8003601df1400280800347834e1c80066ff210006808012bf068540804808008dd0153108130142dd002180afd2000dc0b58d801ce206d84007408443750000c4802208051cb001620801a080588d001e2c801e21a8b000d80801807002b008058080181d0018908042019764002057bf0c001c08314a10004bc80fc21a14c008a08008690e2c68809c0802d1f062370807e1105bc000808004490214b4802408035170240ac80a60800295479730802c080139d02826880220800d2111b7f480060801d7d016b1880120941ff7000024801a2fe930009c08000e932ff9882020800bb900d26c80aa08000b522496082c8080064101c2f0816a080491f00032c800c08000b503a05480280801f99000bc4800802a9d4007e31b3c8004601b264001e11c04000240800493011c288096088b109000024809c,
  0x8538a300012c801e023d48000c080749b000d80807a216f040024724264008202ae4000c0a7dfc0003808049690190d080420801bbf03883c804008003d11810ec8020080055701203480760801f0d07bba0804208012af000e3480b0083dd7b00006482160c08b0030008531e30000d081d226457c00380804f2502cc84802e0804c2102256080180800083233cd0800e0207dc005223a2d0003e2a45c4003a08031ff03e9408078bbac10005a0800d4f00111c8030080014b05d45c8024050a9c00500800a3100f3ec80c608022210016788042b8cbdc012608001250278d8830008001a500d4088004213570002408008f5001e788008080ab73000c88803408000470462308068270f20002e1a71740030081fc270011dc80aa0805ea5002ef080ca8221d400120346080096069174001810a9ac0042b97978000c080023901cb60803032f1c00042,
  0x8004ff55a898800e080015b01405c807e4838c0001208000c108000c701cabd001602751000b408020ff0956288078080357d00994880a40802f1101523080d80801db31185a080ca56463c00740835a0100061c8010d05fe400540800b237246448048080121d0518c4808a12eda803200824e650005f8829a01f6cc00f4080016f00b2bc80c00f486c00440822d410001348004ae44f40002427288006a723c24002c100002fb18ef4802e08001a511ae40800c08049df006eb880020800c9523789c80420800509007c60804e141d64008e08b7e2300007880f0080700f01b46880300801b4f0771d8804a0801efd0d0c948154080144d002afc807e0800ceb007770813a080576d0006c481ba0ad748017c08027c1003d1080b808000bf023760806e08b0bd3000034803c2753fc0096076ae0002e08046df00060c80ec0811b810011e4800a08000c10800151128569005a0b9334004467f70c01180bdd14000c,
  0x80003dbec620816858dc700002021164004878754c001e0803373001100835808006f70791d080440800e5d22983882165d305c001e080023923b660829e03b034001e0800fd3473928800c60de300038182360000c0452d800520804ed70006e480180826a9700036c802008383f900008c807006de6c00560eff98003627ebe400281ed7c401200801e130b86148066051a20000247c29c00a0c33f5400720800745005a1882fa0800d8b00111c80361d6a48001e05657400560803bcb000af08034169c6800aa080a7bf000304800c0808eb1009424801008007f70414248002bd5d680006094d84006a0488e8005608188830009c4814e08001670800335013c5104ac4481a800180816f80018085fae3000088800408033f10037b0801a26251c003c01b3ac008e042978004a081073f001b5c802414729c000a,
  0x1b544400d207a36000d207f2a40102cee798026e08b70eb00006c803808005fb003214801206798801da0805633020804806c08000a3080017501b1ad0030028de4005e0801f91021720800c0800223042d088036081198900107480249c2ea40024080019101a25c807a1272b80016080079d0053f4801e0a16100014347378002408085d3000a0081267ff214016617f0b8005013bbf8005a0805c1d01496c802e4f73b80272080306700146c80040e02ec004a15f638006a080183711a30c800c0800c95008c6480260800175089480804c08002518ab1d8806c120ab000aa0800cc702a8cc802808e4443000054830808167f90024ec80a008081af000354800608016f7095cd0802608005170141ac806c080dcdf00062c802a0800dff002ac8800a1e1a64003c047d3c002006d2d4000602fe4000b2080911300fe04805046b2140054a38b84003a,
  0x8009a91f6e9c80020801e170019a8805808058ab0079f88008083cfe9000118801208010c1000f2c80240275fc003608002a509980080d6033744002601c9a80004080001108000673a92010006080229f00c7ec802a045de000620801393000e2480161bd590002a08008dd0330b4801e0886129000060806c08009ad1c87f88008080052f003548800ace5f2c00780ed42c00c60c26e8051608003d100fce482520800f31003ca880920800a6f01dc2c800a0819ab70010e0802a08046e5005a84804e0802753006f9080440803c0d003c088048104ed8000a081c94f00021c80323d9820003608012bf2224cc806c08002e74032bc80100800cbb001ddc80181670f40012080122b0f92b880c808000b308000fb03ce39002ab8c984000c34726c00120805f330133d88024080009d03560080c40800259c0a728807e080006b4994048080081f9a900011c802a5fd5980028080055173d4a880021f1024001604bfd80032,
  0x8065f3005a54800c68e37400a4080052f492f3480040801241027d8c80de08005278144288024d9c5600026080397900248c80705825dc006208029e3004cf081386dd300007808000433e071086e818f3c000420e3dcc003c080041901497c80b004ff9c00280800133013a4c800e44f4c800d608031610021cc805a0816ae30001c8800c08016ed11df00800e07f004003608058bd0002988004082edb90006f0801a082004d00167c8028046d4c0042cb9a48003004baf800245592c0001a01ea9c00460800d0f08f400803c019b7800420800481bea154800247710000066a819c000a5918a0001413286801240807381001ef0800808e016d0000208016595fec0078063c54046a0800f5325085083f60802ed306eeac8144254a1c00289c473400241f4c040090080327701ca64802a080044f132630801e1e2e2c000c,
  0x8b48c3000028810e1be23400660825fa50004d0806c18df58003440e2d0000c082ff6b0002e880920802531000f14807608000b3080016f01cf39005c050ff0003a05cb14003808091270009d48010041514003c0819ce5000564800808bb940004027534005008007e1492314802850aedc00bc082e00100006480c602cf4800189a3ec8004208022bd001f3480340800641003f8480a84b04a4028ad396d800042f5320063e0522c4000a08000b50447f0800c2a0df8005a42861c004808314f500018c802408171bb0004ec800e04e3b000180800cf10162a080c404f6f8003808041bf00084880300802a250198b8801608005b300ff3c803c0800409015054800e0268a8000a6f1fec003003a0a4006208053f3006d1080040461e8004a078f7c004c080062b0272ac802608001d3040fd0805808085b7000960800cd3cd58001e,
  0x802149000fd880502a129800ac106ec000f0080b791009360815840d2d0002e5284140008702bbc001004b1ec0036081b09d000e58805c08477d3000080801803509000b80199200042080250100aee4802c08006bb00971c80340ad01c001404391c001008004a9d63a9480140800f590024f480ee08001a374ccd082120336f400540819e7700014c809408000c50ccaec817ca367a401cc0c1c1400e0083620b0000ac8040080efe100014480b003d604000a1b77280146080119b40e9bc8012080186700b3a8801e0de62c0052b2ae08007208001370fc84c809c080166f00819c805405ae94006208024f7007700800a6abedc0002080553d00e33880720802405000754805204a6a000540800dbd0120d88032041e1c00180804d1b00c9bc802a08043c701243084f04146900140058a50004001f0b0002a0806f790017ac8032,
  0x80030500a01881080801a1701e17883547a4a9000f409d0680198039ee800440354d0002a0ce564002a031f48013008006ad08b698807e08018d1008acc80140a05f4001803d15c005e2246e8000808001670800269017ea9002808079cd00214880d4080113900121080240801d7b001df8801e6e051c0064084f60d000234800c0807efb004704800c0800b6f01173c80bc1c0f84000a080654d0089588036080009d068f048060080078d00378c81020800fd10102d881b20803c4f0004cc84f27abf3000f40801e2501a148801e08003df25032c8056080067f01a2a08004083d999000048806208044fb0006a4800a08065b9001680805a0800d695931fc802c7fcb7c00040585540018080274000c084cb7900027c809e0802aeb06174880160801f0d00714c804a0ea598003c8b9c90019e01a1f400520b52f0000603dbe401224ff88004b41e35880030,
  0x801b650018d0801e080308500181c80e408018a7000adc80160800a8b0b6a00806051ad400056087a45f00004c801c0801cf900dac4804808007f7002604814a0800d4f0013088062086ab910001dc80480802ba50016f4807c0300cc020a08001370f6018800808007eb014e4885680524e8007836f8e80026030c64005a08002f5aec0b880828e2e34004e0a0908000601a01c000e0802fc3017b40803408000c7080017f02a379000e1550bc005a0ba1180004080770500030080020b228c0034080154300ec9480020f5ef0007808007b500b02080ee374e740066085ae8f0000a880fe7336fc0078b44ce402e048b0c400360802a8b0784e0801ab718c4000a090efe3000048806213e364000a080079d001d40801403a018001ec270ac000c0806e7500ffac80069cdda8004e0801e3d00089c800c0805ed9024af48018072cdc006a080043f158880802c,
  0x8201d700033c805c080003d0449e483420df51002ac060fc8004009111a50000488026b8ad440040081265900372c800e077b30002e080130d09b78480500805b2b000b6c801c089c5e30000248012045858000c0800133920d0081c8080008b080029308bad1020008001370108b0c05403578800c4080048178e4c080bc0a8306700000880dc080206501a730807a310d6c004e080018508006df00bd8100180801c1900f1308028080009562c400806c4c042800021391d4010c3c38f40198080071f1e37ec80560800b991ed4508006080032b07376c81020800d2d015e20801604b834003c08000c73201cc8036080061f457bf08008080aa7100020080580816f000080800313045340808ed36ecc03de08068d7000bb8826410a0a0003208046b1000404802882f614007806e874001a1704c800040b8140002009248000540804e37023be88036080038f0ac70c800c088ed9900001c8012,
  0x87be270000c0801e33f744001808018551a5c148056023e18005a32db8400100801ad50c3b0480020801433004910801c243c18001e080676f005b2c801e08ade0003646974c011408006a100dc8c804a1e90b801a4080035b69c0b085220820db500016c81441e61ac001e08004c7003808800a2f56a4001a0801ebb0080608064080003508001af18f0a900900e8c98004e08114df0005dc803008013d50065ac802a138828000c08013eb0030f0803c080a463005568800c08003fd048480804e5557d40024073824001809cf58f00000c8026394360005a352b7c005a08000f1248498801ec26f3c000c0807dbd00e8ac8070080972b0015b4803c0800bdd02aec4803801ad4c00641db1f4002a080008b07de8080425c5b3c001e08000530fef408066080e749001eb480c067f5e40138080028daf518c80440c58e4004865ddcc00241ef974001c,
  0x295090000c0801b5500378880100204780020080005302dd4880340800067080016f2f637100140800d3f428788800608011390044748024a6c384002409298c000a0800d81030408800e31a6d4001c0801ddb00761480503b0f6c0484081ca7d0000fc805043a6ec00ac080002b080003508bf7500301c85dc002009aa2ad00001480161e4ab800423d398c00380432d400120800b8d04c060800c3d5f8800100819ab1000168802c47fa10006c08005ad11a3e8801c08003055346c0800e080051506f2e4803c064d1400220802173002208800601f2e40026080005908000613b027100d008098150002d0812e0dc2f405148efe8400da0249c801740800ddb3eda9080060801a0319f05480244636dc002e08013af002b208104080009706e348807801bc380016335c940008080016f015b4480587ac82c000c12fe1c001202c280000c080026b063a388054,
  0x800f590010e080080800f0d0193d0800c08047e10008988030086a0930000f8806a20985c000602dca8002608109db00086c80ae0dc390005a08013af004c24809c093654d00001c803408c879b00003c803e3e8840009613fd2c003a08024af09e520808a996fcc001e16569000207c4ed0000acfbcdc0206701ab00048080fc01005e6080cc09ff75f000008812a6dd55c00260814b790004d8801c0806f9d00a470801e1879d4002003af34000a08028d90018608020091775100002080880810549000810843e0800a991d603480860232d8000a1035b4007e0800557004f98801208001cf091fec801e7ab968000c08000490ba60080269f3ca4005a05750000960956e40006267d78007c0308d003e40817f350001088054080051103c660801a08070c7002b24801e5cb3f000484029a00036aa5bc4003003d8f40012,
  0x6c9c280114680350023e1e6684026008027ef00148c811808017f5006b9480f04c2444006c2711c40032721058007e08015292b5f0480100803d2d0554c4800e0800ce50634d08018080db910030e08004080247901f878801a08000c11d5d9c80540fbdbc00420818df70024f8800c0a6d60002208017c913ea448018089c04008402dce4013e32b758027808026c901664881a20c32340020080788b00080c845a15498000380813bc1000af0800c09e28d90000088016adfd2400140537bc001e0801795034838800408001f7075ea08018080016100abf080500f5390001c080115f0089588068160898001e6d9ea40018080094f05aecc802808000e506062480de08091f9001d10803e055e2c000a08003e512348084440800ac101393881b6125934002638644000b8c39930004208ba4a300003c806608044fb000a8080020802d3b000814802e,
  0x452b8000208004e10d04fc801c03fe1c00440802203001a1480280800e21008d8480381d39d4001086c784008008003fb7df64480840652fc002a080adf9009e08808a08003f103320c801ed6bc58004641eac4008608021e900dd60801c0800779004e18806e3ac25c001002ce44008c08069c1010e7c8052080002b08000e5163f510012080322905cdfc80482b131c01f80786b403c61854c0022823691001ec211608005608010c9001acc801e99b330000c11d748003a080046302c8448018080003d17978480060801cb70075a880800800c0b60d22880180838b6f0001d8801c08001c908002e700bb81006c0d08d8000e06efa4002404b64400240804807004264801208011c502a5c88030087516f00002880220800101075d5c80180960c2500000c802a0979500008d3ece00042077d34012025dd1c001e029b60001cbc0c280098,
  0x80275300c22080dc0802443000d0880cc08024bb00c69080200217f0008a65597c000c080753b0045ec800a0800ae5013650804a080224f025844800a0c9e58008a0801df90990b480628dfd10030014f21001ae0c4a3400f2080649f001bd081060824d6d00060c8002080109102a8c0802e08005a70c18548098080c7570092d4803408b2acb000024808680bcc0005a081ffc1000634811e080066500525080320801c2703b5dc8058080013d08003cb00ce95002a02c1480008039368003c0800821d4816080100808fb300024080b40810ba90011b880380804e05006bd8802e08003a102ddd480de201870001208013f31523f48018080491900036c80802d879400420800c2502c33880e226f1fc032608016070f197882bc066030006604632c00740338b400525023c8005c082083f0001a0801c0805a11000bb88002aa7c640076080080f72efe88050080015d03fea88018a35a180010,
  0x804d3300973c80b408290bf00005c800c08fd6f900001481de033e8801b0080070952d4d8801e08000f1c0f0e48014112f24005405858c0072082cd9b0003c8820a04abb40004083dec1000144804e578ee000300800a210a320080c8083b34d0005f081ae4c9f140018046344002c2c3bdc005e080970d000bd08038169fa0009c08473a7000088807c08002f900501080d80b418000300804cf3008d60821c08021950010c88026019a8c000cc96194004c39b5440096080173320d6c0810a080592100f1e4809c726d0c00fcc833bc034e08d114900002081180802273001c50802a0a55dc0066080135700ae9080260490340012086528b0000e080de0810d1b000974801608157c700010880128b025400660e53c8002a08006fd15c9cc800611adc800a4103960007e21b68c000a3aa610002a42690c006608002dd00993080c8,
  0x80955d00040c8004675654000802015c00160255f0006e87988400d0045984019a0801625071d408226265df400620805fe300349080a2080026b00646480520beea8002a081770d0000e481280d0d2c01ce9de578002a0480740088080023908002e701cd05001e08000654956d8800808052190005d880160809fb3000294800e5613b0001c327c4800601e5838001e0815001000c3c801a080021d400138803a3fce34004e0801b3700e80880680802dc7000d7881c0113b38018e08b1c17000064827a080038f9ff7f8809e288a6c0088037a34000608469db00006080180800c77003c30800c080493d0165a8803c08002933bb320801e080004f11eb6c800e068b18007608000fb08002f9030c55006e0803ff101780080580b9cd000c6080468b001584806e043e8800f408035a10039008122081b47300038c80a80800c0b0025e48018615bcc006a03c2580062,
  0x8035e7011120801608121af002a84804408014cb0023b4804e2efaf0001e94588400220461d0004208003d7079a1c800c0801093000dd48224080338304969482826489f80174082f4cd0008808052080201100311480680800515089164802a6b1818030a01cd4c000208371e7000320803608008c307c34c800608004270e9c78800a021da4003608990ad00001880e60b73c4002e2c1780002a080085f19055480200293b4001008019db03e4cc800e5c135000601fa27000e886a8a00012080058171e56c802a08023e301d83880200802e19018f28802808003b3a3bd3880080a9568009408010c10b27a0802a0802ba30158f483fe0971311000010815497f398017c05927000c6081a64b000b0c8142080cfc50002a0809e0800047141f4480240fa78400480586c40046080003d03cb40808ab313e400e6094e95d0000208016080004708007bb04f52500320810be50007d0804e,
  0xdd6e0003404b9d800781070e8006c185910001408000c50261c8815a0801faf006ad4808a080298f00bd0080841455d800441960d00256080008908000e9071ebd003c76749c055801d24400ba090e43100004880080800b7b3091d8800c080067f00fe0080107fdbe00002247b3400060800a97bf1910802831cf80003808eca2900001080060800b290037dc800a08018430301b080320800283080064d00cae5005a08024cb004a3880360806be100b8fc80640800083b77cd480504f2d8400c40801d87005ba480c80811fb300010480120800e5716be488010083c86900010880860806cf5009d0c80400800071c51eac80021db088001c0801b0500ff60800801c9d0003423041807da7bcfe4001219f5f00002021704002a31b6280046addbc4000e1429f00070019f50001408273f1000668801cbb683000560ad80c001e064af80024,
  0x80062b022c688050080176302613881020b4c64022208d3f1b00002085a008001b104de60802410a6080016080232f00570c800c665004005a0301e00038640190003008042050004308046080565f000c0c802a01ea50003c0801dd7013f38801808000df08003f5061c6900182b92780024a85e50001a08001a500b5cc80960800529008570805208054e9003864801208001993e9b08800c08587cb000150805692b49c002a599cf0061204166c01da0837dbd0002d8809613f6e4006a09d6ca7000018801436299000107862700030080c457000b10807203b7b4004e1bea90003e09b044000a08038c9005340800c080107303325880120c37d4005c051ae40004082b7ab00018c80020818451002440801c080098f23c7188006066e4c001e080078d2d78c0804a39352c0028d565dc010e08000d30b85c0800608029a70080c4803c3d46ac000e,
  0x81b8bf0001a4801208230e9000a0884ee1041f400540801543000dcc815c080a075000bd480243543440004a5dac400b40800c25175e0c8030082635f00047480080800f6b00326c802e08002a50800a670054490068080142105aba8809a08018b9000dec812e8e17e80006d066dc001e0828700012080aef5000584805e0850c4700009080320b7fc400247e418400dc36ae3c001808006530022d48014080f5b7000cdc803a8bdd0000180800cc705a09080120800089023bec8006084798f00006080246892680080268ef801fc080023b00c8a080a8082743d000090823c08004bd0192588388080001d08001513bf899002c555310000c08087710001b88066080c12b006ee4802408007b51c700c802e790788007e64ddcc00d2184368009002b9c800240be320004808029d7006a50801a08128cb000f748066b2ccd00004050328000e01ec5c003408001bb88e1a4801e,
  0x81cf8d00156c804802996400480800c07001a3480a208003a1046d5880a803ab18003c0281100014081a8090006f880240ab14000220801a7d057d2c8032080abd30051e88016080d43b0003e4801408058f101cdb4801c1293cc00d20338b8001e2f00f4004e0803eef00f2d080140800b4700138880546736c0008208002f91aac6c800e44e66007aa0800371712a8c8066c87a00003a31ca7c0044089387500004c806a080013301aaf0801208165e5002e44803e233290003689a1b40022099d20012225fa84000c04ab1c004c0805e8b0003fc802a05c808001e4a1984003e97f460001008047c30003c080860802543016e1480040805a3b0202a48018050fc4001e0800b899eacc0804208000ad02b2e480f20804e5f021ea880d62a933c003008ab18100006c809c701acc000c0800be900300c805a08032ad000528800e197fec0088,
  0x31a3dc008c08e05a3000034800c08020ab007184801808185e10026ec80b4142e44001c06cfb40042bc4ae0005406b958003001b0a8000c080134904d100800c12db48000873d558003a0807fc9000294801e0f43f8002a07158c003036eafc00a20802635000bd0800c13e738009208001338a9c74801c05907c0060081f36900027c803c89e92c00120800fef007aa0801201e744002a08010c901c9688042026bbc002c080dd15000404802a081c0ab0011988076080649f00726c802a246c18020c047e60008ec4415403e6080b7550020d88064035190002a98ce5c000e0801fa5000a40801e0807673000b14806a08002a50168f08002080170908be4c801c18f81c00660b1708000608008334fdbec8072932d48000c0828c6d000c608036080a21300ddc4803e0ef858004608001e760b3dc8078100002527d83c8030,
  0x1b738000808063c10056488006080044f08ed0c805438596c001608000531fc188803e080030102cb04801071618400866a15c000700800fd909a3208092080269b0071d4839a0af998000c0801a23218bb084d4080016111500880440803b11002240804008000bf080010d036fc10038945c700048c06ac0001c09583fb000018800e08d7887000044801c080023b05c274809897245400061eafa80078080c1ff0016d8800603d1cc001808003fb29aa9c8010080008b020ab480720800295a515a8801e02502c0014c8f224000404647c001a019e0800280801a35002c2880500800293080035500a2b90028082548003203d4d40046076608003608021b5100d6480020818af300024880060800e6b012fac803a0801a7b005bf8804a72a17401d40801e4f001874801e08002090106d080460800af30030fc805a0800cb9018ab0805004303006e4080183b00a4c8800408006ad008760801e,
  0x48e2dc001ca087d406de0805f990004b081700800aab1973b0800602908c000a080f835004f50801e1d7f9c0038072c040084708b440096a587b0002808057c50013e0807e0800e751273448072080059f860d00800808001614ccf708004080157f000cd88038080017502a87880cc0806a2b018c20802e081129900012c8002082f1d1000080805221b73c004208000a332e4e8801408145ed00037080780800517004240809a080015d02d93c808c0802b55000c2c8004a1cba4001a080e6630031a8803a1fd9dc000c45e06400140800dd303d31c8088080051b0103ec805c052b1401b4080020b080022d01d64d01b2195c70034808038cf0328a0815408027d1025ba8804e0402540014080a59700152c803c087ff750000dc8078649d44007c080565d001704804a0802209009b808028825270007e08004071f57a480189adb440084034bfc002ad50bb8000815074800a0,
  0x8029a7033ae483760dfe0000140800241007f288016080899b0013748032080037110e398801c0b1450003610668c003e20b618001c886b300008304ee000fc0825b1300092880100800337084c48804803acc800120813faf001974800c01f644001e0576c00084080322901e28881400800a9900216881720800d6900705c8020058b4400240802e5b03e2c4800a082341700007880a80801e010042d880aa0804337000f7c847e080016f080034700d2a900d2bc6ff4004a90bde00030025a80003c0801777000e388066080101f0a165c808808000350637bc816e88e630006008000b3113370803c0841ae5000168800e0805035001c4c805a096718000a451b3c0038082a187000064803008135af00128c801e3dd1e80010046908002c080020b6a60f080160800a61c7671c806806655c004c0801b0501a34c80320805e3901e4d8803009ba58015a0a77e40050,
  0x80b66f00139c80162f4d500006080350900048c8056080c6a90055e8800a0dff8c000804451c0030085a7730000648012080037300f2f0805412e24800a204ace4001e080035900bd08806008009253b2b58802808000b353a7c880360802b8d00060c808c533c2c005a0800551011540806025cd800022097395900002480360800115080052f01f651023c0995980108080028d32dd88801c080e2750003f080986ab56000460bee6c0038082a0b50000dc847e40d14801eedb8e840006037000001208008e1002bdc80042ba9340030080184d002f1c803e5faff8001c080003d3170408008862fd0004208002a50834f4800408002a10164dc8048080071300371480b4080727f00be148260846bb40096053440001e3501d4009a0331b0003c08322e1000048802a07058400260a475800a008009f70097f8803c08005cf1b060080aa3c762401e0,
  0x1b4554000c081098b00039c800202f950006c4d7958001603b1240024080021d055d34802601a918002298f13c0012484d10002a092e35300000c804e0800c5b0947a08044274da8009a0800209009f0c802a08040f90013508056081047b00373c800c100008b3ac874805803285c00661302f003f09fb19001b602937c02be08585c7000078800208001f308003d102068d002808000c7018f3c808a08006790488a080da0805a7f000c34802a080de29001f188076c912b4000e083308f0006d0801e082e80700004c800c0815d31001534800608000e95cdd70800c7497c8000a0801ef71598dc800607d298002c0800e27007fa0801c080008b059808804e0801f1b002a0c801a8bd31800180a90180096082818700022c8070080e85100030c83d24face8053606607c001c080114742afa48008147424000437245c00261487f00048c4f0a00012,
  0x10cda80060080954b000428813e8911f4001c15417c005a01ca70008a069ad40156020a3000e008fc300088080007f229200800c1c114800620dc3840070080135d00d7948002b4fc400004038238003e0801237016b3480300802ba5044e3c833408030b902811c819e080015d018348817005e2b800be03f3cc002c08003d7006f948040080043f08009430041f5003813574c0060080c919000c44803a080016707fce080180800593086310808036281000460199ec002c0544b4002e289290000208002bd0e122480240800529024a9480342f1e1c003e08001255f66c0801002f8e000a4023c7800280398e8003c08006530041d080ce080148d003064806a0801d99003f608062d10aa404440fcfd404680807133005b1c802a27eff0005408005d5831cc880040bd780004208003e57d7534800c088ed6f00003c803c,
  0x8019451ac6bc802206ef88001e080029503e7cc8098023e0c00584ffdac0060083343300005480c0602a8403aecc6ea0025eb09724001414935c0004078cfc003c080018d038fc48002080132d000f0880360d798400fc035c1400186b252c0018a30b2c000a08018a7018ae0802a08046d5013c2c802a080d5490067688012080555b00c51c80ae0aa6e800c208003f500644c8072ae8bf00028080001d08003711bba010020052fc0007e02c8e40018080013900e7c4806c08005b300398c805a09c5073000008802a2e3ad400280801e6d10a604823a08008cb005850865a08011a1014244802049a3740060080008908000bf0813f5002a08008ef015428800c080a247004eb0801e0801ab10024dc8006104c48004208047cb00b9848012080399b000860800605d35c0048080005304a45c801834a44c00586db7d4001e8ddde8001e08c1c6f00006c801a,
  0x108d10006c3ffc88013c08000530df9e0823086ddc003160812af90036e4801809bd84f00000c802a081a78500009080380800b510078a0800a08016ed00344480aa0800025100003578606900b204ff8c0054080038f02fd54800208900d10000888060081b59f0015b880220803e1101eaa4804208009f7002b20800e05c75c00060805b2b0002f8800c79dc2000e208001fd0347f481040800d8b0e37dc802208001a30570f0800808004fd0b5cc0805a2b082c000a08001df00e8f8804a08001af6ffeec806008001d326acdc80be08001bb01f6f8c1880ae582f000008823211f1b4000608067ab0007f8852a0ba67bf000004801208001af3f4f3080460800d4f1103dc80480800095756a748012080585b0002d0803608004691b1a048008105b14000c089afeb00004c80780813c1b0000d48088080006b080008303ea6d002a08001a5049c988026080066501aaf480160211500038080e323000b20804c0800ed504eaf880260ac6e400ba080026b008e488096,
  0x8007ed03f7c8809607ef5401580801085001754808233fe8800620800a1f00279481d408005cf33cd7c802808022e5000ec480203cfb44006c1ca2dc00460c64f8003e25da0400d2c2c878000ac5d2ac006c080009d021624808a0800683011478805c0804e53002e4080dc0801169004b7880b604cc9c017e0724e00230080059f0eb2408022080103900726c8002020eb8008e0802f81001b3c804805ddec006c0800869022944800208001f7009d1081a806c960005a43358400480bba940048080db2300039c8026036380008e080064102f7b4808002478400ca1375b00050080006d34ebb080283c77a000263ab1dc001602dc78000204d1f4005408014e70a868c8096092328d00001080d6019df400660b46a800788445a8004e17b47c00da080122b09afd8804001978801dc080067f011c608018,
  0x9b85c0036044bf8001407d81001082eea40009a0bdc24002a0804459010488805a07017c002408016f9000b7c801e06cc000044080009d08002f5017a39001e1f2a6400700801613010be480620800757006268806608000d314b1bc822605118001b208011ab003844827c0800265080026906269d004006b8a4005a080486b000c9080b4921708001a08060230040c4800408001d30b478c80120800b51004d88800808000c104841880a0080069d016ff8807a0800bcf02020c803c135914012c1d83cc00c40800295080052900653500026c0bd8000408004cd039d80802c291ba8005a0806817004c84806a01dbe0002602baa400580804025002db480080801bef08ba6c808202d9f0008c080653f004e28849808011a7009fb8802808001f3101b688056080023b01fc8480520925597000018803c01c410001a737ffc000c0806b0f00067c803a08001c1080020900bb5100060801a1100e0f48006,
  0xb1496500000880900a7488004c080b1070096c0804a04e10400340800551139a348054080028301242c80060c0d500026082d4130007fc807e0800ae503ae98815a121c2c00e43bae7c004a16b0c8008a080064d002594804857ac3c000c080080f0026e4800a0800c5b008118807e0813c1500038480de5f0d90001e171e7c00120316500002074abc0042080263b01aeb880c4080030579d640801408003a111de9880220800b470020ac80025919100048080551b02944080f0077fe0000c03686800880812b1100025880d208000bf08001d305feed04280802bbd00dcac806408003fd04dbec801a02a6e80058080039700a3f8800e0810345002494808a0841897000118801e213eb4001e080458f0052d080ea9e2a84003a02f718008008000bf54b0c8807601a9040024073df40018448c74010e08008510043c88054080010f107a00801a1623f40034,
  0x80448301ac608054080512500030882940800ef9004d508028081423d0000c0803e5581b4002e280578002a080008908000c7057415002001d38c005408017b900259c8022080599f0022988002080c665000464801e0802a13004e68804c080076d2c32b0801e080007106b274804802631c007e0e353800ba0a29fc011408007db00cbac80e00807baf0006bc815a08004eb0128b88030080315d006498801808275450001f88092024ca40112c8b320016404b3b8005ed71ccc000c080013309378c805032436402fe146568000c080026b08d51080ce080033500d3dc80460809b350005e880187e2478002008004b1003f38801e0801091006de4801e0800425018a00801808028d5000850801002a8d00044028748003c0800dd3009fd08030080e84b000190801e080307100e5c4805208010e7204c90807401aac80096080434f0003dc80f4032754038a080017f7f4ee08060080003d080006d44e3210014,
  0x21b37c000c080429102fd84801e0800dfd049c0880089ceba80070080099b00a90880268b00b4001c0800c910aa0dc8012085d7990000608018195ab00008080b52d001ea0802211dccc0030041db400120800167084fa8808c080028701900080642f032800185a71280222045d44006e01a7e80022181be40014082136b0008cc8012afaa68003008000b31c9f58801c1000059303b4080b4080c99d003f1880fc2a4fe0064408091f9003b78801e083b5930000c4801208015f7037c88800a080037300efdc8006080041b017da8800601a7e400560800a811cb1a0802a08003050f31b480100806689002dcc800245b66800a203edf400061ceb0800220800751001e6c801e22f0c80006188c34002c08002cf0138c480520805b25001d70813e080acf700357c818e0f0118005808000ad0800125053c59002c080377f00107080064138c4007206a9c00330,
  0x119498006c08c660033042b3c000460849ced0000cc803e0801faf009538801e0806803006eb4800a08000b30b1cd8840a02f03c0064080f475000ccc809c080811900030c803c080065510a43c801408006df08ce24801202e5b0001e03dec4009a1fa8e0009c0897613000048808c107a500028080260f020a0080380800745260bd0803a0852eb500023480120802fab0007f8801408007c90133d0801c1c8198000c0800133351d80802a421674005a7f2ca800120801ff30641048048900a8c00ec080090700304c800408071cb00135c80960800fe9003ee880420807b37011c1c80060249a800600800d01070c388002bc5d84001c080125f000ce4804408057010027d48054279e0c001608001cd024b70801808007d3001ce0806608003ad1a976c800e080089b1caca881fe0804f87000854801e080128f000e8087800800047058280801008096a1002b20800c080050b024f488014891460000a,
  0x783d980018159e28003c6bd3600036080017b2978dc807a0847c000600800f7f03548080660800599009a1c8102080067900a690817e09066c00f20801ce10060b080040804aed0009a88002a5e8e400040800e870b9784809c8459f4000e080db25000db8804e1adfdc00340800f250095dc809e080543700047881d80802f110010c885100800ef904bca8805008152f30001b88054081ff0d00047080184b66a0002838000038637f0803617763c001404a1ac0006080e95100277080cc0834e800065f159c008e0618f0004a0800d8b005e3c805808006d32bd57480300d85f400440801319002e94801e0800abd001d08804c97da300038b988400076078114005a06066000f608001d3106be480c808321f100028480040801871001fec801e20dea0000e0807b770167e4800c4b0a6c00180802b310029e4800608000ad029c5080040216180038,
  0xda878002e1de6ec0048a1db040006025b300048080017b0800199057a810030080c5db000120802a08054d102a2c480960801813000d2080bc0830aeb00092880220802897035d9c80120825d11000b408002080f7cf0000ec80e208006ad63c468804205b0d400ea688c2000201a252000fa08012b9003ffc83c20804d59013798809c5f14100060080158316e010813c0801a2f13b168800c2ee360001e1c83540060d57a7c0168080337f005c04801e08237370000a88050080ee630030b88004080003b1478d08020080033b05a2b080cc0800e3b383a2880f00422f800340800e956360f0801201b8ac000203f7780034080f8dd00570080c60854e030001a4820c080727700a6b4811e08013f302076081da08015430052a4826c080db6b00683c80280800acf09dd1c803c0802c59001b9c801e080011900fe70801a06a2ac00b408141370002bc8012982df0000c0800cb50cfff880a804d5180010,
  0xc4a7000060803b81015eac800e08000c7026a2880a20c3c1c0066080157d002188811a08001fd020dd4801202e94000700801cc90a81e0802408058a90039a8800804a318009c08007bb0436d080c408116ab00070880e00292b8000408024df006f00809008000530a43a0800608001af01824c800e0821c4f0000b8801206935c005e49e0180092081408300319c80de6351b805c8080474d000b588030080085d0b8b78801408000950420e0805408005513b3c18809a0802a4f00267c80180801039101d84804204e3f000141c6d480016072d440002080031d0e82e8803a0800d5546c8b48002262580011808000b50930f081b601fcd40032080a56100118080280802cb3050190800c3412f800080812b7b000c58801c0800259017190807a08003ad01a3748018aee9840054081e4f900090483c608005b30026d8839c01dbc0007208041e700da14801c08d27a500003c800808001b1008dd48006,
  0x36bd8005208000714475dc804808011fb057aec80121e40b000020804e0b000374801e08008e1004130803ac404dc0080080163301067c801e5e780000fc067598003408002f50069608002080013702bdec80dc0800c0b5a978c8324084bbab0002dc806e0801a0500af40809ca8855800760ffb1c003cd55a54005c05177c006c08002c5006434805a08008a50c14208052080046900363c80384531340016080125f000ea08044080076d0cc718800a22b7bc008008016cf0094dc84c0cad3f4012808002a1055474804808000d308000fb023165001008002870504fc805408003a9042e94806236e818001e08005b3007e2c8094080023b08002f90217d5005603a3d8002408001fd0eca4080640cd1b800c6080092300e8a4807218e5f80038082b111000068800a776f4c00321331e000340801ac915a248800219bd7c01900804a6b000bdc81c20f6ff0040e080010100de6c8012,
  0x8001a3027df0800c2565e8001e08064f1000d348052872358000202167c001c0800e1d13da0c8002022b680030080085d002a98804202a9dc006008004cd0d4e0c8028460c1400065540880014080018500df70801c080f04300619880d4b85bf0001e080368b001acc800c0837e3b0000a48048080172300b5e48030d40e1c0094180000533642c813a0800ed54cf750803010dc500474080094907e7b8806016173801e4021d80001e120d8c003008007ed05d78c808617d2d800284dafd800f6080358d0010a480c60801b8309c750803c08237e500010880320800175092bcc801e08006fb973dd8800c97d9200040080115900792080b008000ad749500801c17d348000c0802719001590806210cc6c005408118e5000ee481c8080144d092d34804008067e5000d8c821e0811cdb0007188060080321705bf1880fc081ba130001c081de08001fd1e57e4807205aae0002c,
  0x48ec64004208335b70000f080120804f91000cb4801e08008dd8ced708002087f9a300008c801e768310004608217c1000654801e080009715b058803207849c0004464f34003c0807be9003f6c8024080dff100189c803ed01780002804f9b00024425b68005c1a2250002208007bb01425c804a6742b8004008024a10028f880b661396c028008008db00dca4800e1bf9d0005e080099b001c4480480236dc0024080013d33b01c800208002dd1b8a88800c1b98e0004054db60008c701e18002808001eb08002ab02f2c9002a4f3a940030052bcc003e080007f326c9880189c20f8000406f3f000500815c65002cf0806a08008ef02964c806008010850015cc805c0801e8f00987480e409288f700001480ee0a14c005e2099564d00000c81bc01bedc015006503400240f3534008a8ad3f8003e0806ff50003ac803608383710005208018,
  0x806c8f00cd9881640e975001480800283009480801871eb30001408059d102126880160803821000ef4809e0800c7777c840800c088eb8b000038803008006f100e788802a039d1c004c08f861100003c804404f58c00d604195800a80803607009a38801808009852de47880320833a400224671000002223d3c004e08049550005e0804633dd0400a401ad8c030008014330026d48454080127900b664805c16a774001c08016690085ec800678157800540801bef0105c080500f9f200022c1b1a400300237e400804c474c002208005ab39b748803001c9f8004a0800c5f02921c80120f602000280687f0014002ec9000121979cc004008024f7008f04805a080c29f00031880ea080004f08000c5171535002c07d24c004204fd7800f6080062b051934823a080ce51008b78855e080364d037e7c800a080098900d008801e080044f6767ac8024,
  0xa52400102505efc016a08003c71a0a9880a8084dd79000338801624678c00060835c530005a080801e9e600004064a5800203415a8009a676dac00140800a7513591c80060800b3f01a99080360c585e7000004802a0803749000550802a0827ccd0000a4806a39bbc8003240f66c004c1781ac01b6080aa350046e082cc080021d0e6878807e08026050562f4800a0819b0b000198803208023830382c4801802f35c034c0803fe900d65c80a808f646700003c80dac94f18003676acbc003c0626d400c01c6774001008016090994bc80020800ceb2e7b00800a084179d0001748012080118d046cf8802a08000df0d377c807405993c00600c53115000004800a0800fb3008fb8801e65a9840056081d401000370802a7f09c4002a08085a3001cd8807c02f370003c12da58011c080101f03fc8080240245c8003401ec30000c080008b038fe88570,
  0x1dd58003c365ce0001c080014b036ac8800e08000430800049056a1d002e080007108001b10417f1003e04921400ac082be590000fc809608547610000308122089a633000044800c0800eb70014cc8060478b8c004e3ac05800c0688828030614d44c010017fcdc007208003ad073e4880440d70800046086020b00024c80200804adb03a094800a08047510017a0806c08032cb039018844001ad38001c0845b0b0000908014084a90500027880b80804505003bb88002085f87300029c801860e434001608002a1064a2880140570d00012081e22f00041c800c080008b080026b048f950004081997f0002ac8006026ca0004808007cf011730800c01f968003c080229d000a80808008013f90257808016894984004a0801f0f0036408018080d9510001d0803a08000c712aa34808c8089dc00a20898a2f000040825805bb5002aa07e24c001a0800407003a48804003ebf8007e07e1bc0126,
  0x8016ed0508e0805602e4a4005e080089b00e8c880141037300084088299f000028800a080014b03d5548054049eb4004a0801a2d002ee880226456e40224026e1c043808127c900044c809a0c484800068c051400208e82d4000c08b3f6900001c800a08077f9000330800e15efcc00160848a0900025880260807741000284810e0520a00070080033d009240801e24efdc00200831f1300004c801008003ad009a2c803208b19cb000040804c08baa0f00001880081701e801740800035080063d04c191001006fbd000184093200006080003b0d94f4800207a630004c08023dd00820880061ae86c00548aa0740534080137b00b0f481e0082b03300021c807a08004d518a43880120d43140004080003b094d34804a1b4d780018080794b002b1880e20803cdd001adc802053447c003002a4ac003c40e26c00643608f4000c1a5a7c0032,
  0x37c1400decb248801d4084bdb700009080680809b8d00dbe080060800b8909ac0c8018084c0210000c4801e080cdf7008708804809fa48001e1d4c4c0022138f78001e0806bdb00024c803881286400303e20dc000c08003fb008b7c8010156abc0066080024102dbe880321ea0840030080010107c024803408025bd002754801208006651a1af8803208001910397c4801c08117f700018c80ce068e4000f001e0e004cc08003fb00ec8882cc082a96b00007080344007b800501147e8005408059e90006808006080059306fa548046b8b258003e08035330006bc80103c0264000c081177d00459c805a10428000c0080051b00660080320800a85001b7480100805e210155c480545cf4b4006208009ad009bf080046dc45800085a70b8002e17067c00140800a9301fe7c800a02712000980802395002cb08016060f840302080028d00b0008010,
  0x8087c7000e30842608013910ad0fc80040c002400060818dcd0000f0801e08027b9005a3c802c08034ff01e79c801e021d60001c086df5700004880080850a2f0001b880cc931f40010008009050021c080541e6d9800320808bd90004fc801c08009230018e48008056914000c080af5d001c9c802e05dcd8001808006790049f88032187b64001009dda4300000c82ea04ff300234080025f0a5ef88004083626f00018080a8080031d0084308002051b8c013803df34014a080296f005858808808000bf067908805a08e59d500003c803e4cc9b800a20242cc00040800ae550baac80500800b6f00791c802e080092f1148a080b0080f8ab001540808e1c335c001a08043bd000790804012fbd00006131d9c0054a020b4004208000890394c880061cc8240008034c7c002808011c5061aac804e080285b02f0d0837e95f52c03d20800259d350f080443571b8003a,
  0x1a006800164f515c01520a854802204a7228017c0810b7900058082800818985001380800801f1f0007e196d5c00ac080010f0800293010465003c6a2c3c00140810e89000e24804e0800595128e608022080009d08001cf0edc0d00440395e4000a08003a908006fd006901001208011e7063edc803208685130000988078399758001811c7c80046080069d0546fc8056081309f00016080281100100078086fc4700006080ae25f77c004208046c7000900818608206ff00167482ae02f70800c635bd3c002e50e05000422a8dcc0038483cbc00be0800869205bc0808c01ea2800580c4128004208001250170dc8044088c55d00011c8024082afc00d208000fb5f5e8080243590480042148304001e080009708000ad15bf090028086b629000168811a080050301f83c804408c79c300001480160801e2b113ac0803208003df94789c8094080230900c0e4802a08000b508000c54236610308,
  0x802ecd00e6b880320800509080063d005ef5002e0806e750005e880a8080079f02ecc8809611fcac002a0800a3100ca3880740801c7307a1708022080055d005b14805a080354100085880b40f9990005a08066b90082748036080071f02ae708036082473d0003b48020056a44003c082aaaf000904804e4ec07000340802861006408801e043cbc001481910c005a0336b0002e0802773012c3c800c0800cb5108ad480140a606c0028073fd40042292c80003205b88c01ea0800335009ac885640803059007380808c0d1bd800063d4a0400223cd8d800c2080657d009c948010082b9f900006c801a080004311f240802e04dd3c005a080021d02cd30802601b31c000c03fbec00180800c0b07438c802208000830e3f8880486d4c28005a19305c0026080227f005df8801608000e30800493011545004476b26c013808011d714c13480480800c5b032fbc801c03456c00aa,
  0x73d0d802c4080015b01f480849c08001150122e88006103c4400060801357001dd08038080008902fbc080363b2f9c008a4ff040001c0769f80062024cec0010085667700024c801e0801241028998802c2926d0000c8b3b980016080033b9a0944803e0801a8717e8108012b17d2c000a17b8d8001208674bf00003c808a051ba00014039d5800dcca48800006086a18d0000248074091dabd000014800a08000470506b880f00801885002aa880e6080031329997480e415569c02fa141a9001263a9f24001e0801f9707d308801c0bdd5000080d1ec0003a0800fa1004884806e080928d000470801008000d301a2b080060803c5300099c803c080035f080036d00551500660b868000c606ac5c02f01bd2dc01f2029630005e0383ac004208001bb065c7080080c48e0000424f6d80042080011900f6b48084080148d0058d48012,
  0x26215400780a67d4002808008e11737848030a2e9c4007208018c1223fb080120802bfd026fac809e080b91d0034f0800ac760ec001408017230014a4800c10884400721c6d78001208017e120b0cc800a02cee000080800fb5182630801e080259f072a9c803c153ed4001204631800f60801c8117156c805408001152415ec80fa0800b9b00273081d00800bf500cd30819c08e8e05000018805008013ed00573880e2080352d00a71c80ae09dd58000e08003e500befc829406c59c00660807019000488806408001679c1f8080540808dcb001038802c0801159000f80807c0801ae302d97880302d403800260805ed9003acc803404167c0032081a8f90007d0804e0c6a240010876d2c001808111e90004d4807a0801fa508bab080401512f000ba04545c004e0809805006c6081ec21ff48005c140c50001e068b6c000a028740003202e2ec002a,
  0x804ac3001d68804803a9a8000c206210000a15090c0030235d34002a080821f000a388032080161b12637c814a424f1000ee080175d027c5484b00800ae500300c8048098a67500000c804208000e513080080b4080349100121880140a55b00006084aecd0003448054027bbc00c4080abdd00132c806208000c73c35b08082c6fe640012b22078000c08001370412b0805604cf9c005a3f4090003c1f1c78005a08026f50015648082081b953000120800208005090047cc80660800199022450801e08020111657cc804c95270400020806d39000a28801c027e40001e22a634000e08032ad044a5880c408015bb001ce0801808003a92b3fb080a208168df00014480f608004a336a3808606080151132379c80660237d80056cdc724000c080b7ef005c54808e08013bb007ba88014b8b520005a08012b5015adc80280800f53004a3480080800b3f0344fc802a24e4c80042,
  0x50e4e8005c562eb000300804f8702ac1082ce080d55f00089483c008013490012cc80560e44280024080000d25300080703cbbe000121deee4002a1b7e18001a081500d0001b480700801f3900a62c8062080affd00473080540801fe700659880d00809c230009d8803e0811cf50035bc803c08044a500095c801008003f502721c801a0801dc50058408010080002908008530794a100620be5f4014418d1b404d40807255000a1c800c081156f00015480180803059001a9c801e080986f009098801c0b5890001208005c900e2a4804e1eba3000381fe340004c0c1188004e1097f400200f017c04060800b1b01a7c080180814cf5002d30801803e1600078080281f07f0b080660800b29024cfc80620800251029f20801003a740001a0802861000a6480220800bcf003be8804e5e805400960808aa3004f80801407ede8002e0d3ecc002002da6400780802ab9004f24808a,
  0x80069d00387c812e2814e001a208003fd0729fc808a0808f53000cd880320800313004924801608011631dbb188320057328012608001b7008dec81f208037a30470d88048080092f002de8800408024d90bb1108014ab98c8000c0800a9f00d390801c080401b010f3880aa080072708008f900273500e221f36000180805cdd0005d080480800a97656b20802a14217c0012080004708000c7058279002a08040f70005ac808a22254000360800c2506db6c81be08000b302a008837808616c300006880340800101012480803ca28028002a0800eb731658480020800d8d0156108010080035f0c765080302c841000380802c5901aec081443b7bd8000ace84f4004a080051502b81080a6d65f84001e08002ab3fee38806e1d68240010080022300ed3c8012025a28002a08796bb00009c8018080022d00e9f481760800251080033700b13902506b21580006085095300003c8030c6e6dc005a081b7ed0001c880380238780010,
  0x12be18004c0296a0009661fd04001206d8f0006618264c005a080799100099080062c4f0c002c034f34000a19ff980074080013d08002f5036dd10054369c0801c8080006b05dfe880a80802ea509231880d80a23880036082cfe30000bc800a0802831005b388048080229101d808801e08007d30e400c82d206293803a2080f17b00263c801c08004cd0039e48026080062b595c008028080455500a830802008007db2769b080348986c800020b57cc00d0080d7bd00048c801e038f88000633c7a400600aa1cc900000c806008006c50a7904801201a2380006080017f065a6c80b008007c3002a44800a8d80880012080092b009504805008077f9001eec813008073df008de4803808016ed07c67c802a0af5500048080146f048680801008a807d000060805c080086905cdc8805e919314000808005c9009f5c8010037a04000e080611b000d60808a2e51e40028,
  0x27160001608008dd002ae48012c94c50007aa2358c0012049a7800a60817b670010bc807481df94003a59fa3000187796a000789ae6f000084e08e0003a080c881000504800c307f1400080264ac0048029414001e09aee80036080191b002bdc80100215ac002a081136b0006a880020806f17002a7480400a581c000c608664003c03f0fc001202f2e0000e0814615000e2c808e080580f005ef880600800bdd00967880e008059f30076b88030523cd8003003fb3806fc080d157000290804608005c906708c8020095bfd70000148054180f6400044324a40078bf01840014080149900210480ca02faa8000c0835b0002408113dd00013880061d7b4c00e0080059f00e42c801808444c70003948058080033700927c800e0e1ca0002201e0cc0018080872f000324800c073254000e,
  0x5a7ed0001e0808db5000274802208003b9003f90806e08003f11f9b4c809a080536300d8c0802408061c7000fd881a008013ff0cdfe8805e080e71f0004148068024d640078080227f006544801c0801ad708db9480480803bb70052d4805c08055d9000ff48054075a24001608000a70a093880363800940074093de0d00001480ac0803a51006a74821201c0b8020404e91003c0080016f45c53080180d71a0001208151c300058c804602229000140e8aa80046bd0eac00120817263000408800c080582b0012c0801e01d4fc0012085592700012080920f1ab4004008049b500c2dc804208019a30073688024788f7000c6031f8c002a08003ad2b15b080c80801cc905c30080220e418c00084e58ac0034081f46f000e34807432e63c01f20802f81008df885321f9a94001e080d2c7000a98804808000a308006ad01f9c900ea08001f328ce84801a0800aa9005140802a080dd870005ec8006,
  0x80015d016660804c01a4d8007a01d90c007c07d31c011613e6d0004e0828bc50000dc8070083f21500011481160801b3700b3d8804865e0a800160800f95003c54800620ee000068d1a2f0001808041930017008040080001d0800683097981006e1abfac009c080151701f18c803c0800239007d5c807c08ab8ed00006c807e08008ad00240080f0059460002a080132700bc3482fc0800c950019cc81a80720cc00fc08000adc8bfa4829432274c001423bf04003a0800f4305cbf8803e189214003408062170002f48012080002b080013313d1c1001808014bd0139b08074046078004e18311c00060c9a0000306fe9200042081686d0004e4800605e910007c0832ecf0000d8805a080016101b7bc800e0800239151c18801e08001f72169a4818608005f302380080a62cdf5403740801b7f0f2e64808a081c393000118808208004a300cbac81086dded400800800c770438a4802a,
  0x80099b0272f4800c914cc40024080363701bb94800e08004930074f8820a0800f290039dc8474453c5c005e080020b00a38080240803bb9000648800608001850b40b4805008011450400c4801608007c30079208050080dff1000d40800a080017501329c80a85a3e940012080033d16ebb8801e021b7c00241a8c5c001a0800c890f5c8080cc061bc8014408002d704d420800a02c8d4002a080235301e7088012042c3c0084080023b1e9bdc8048080e791000e1c801e1d8e00001a080269b000fa4800481dd9400320394a00060080102b00f3a08070609b4002060800b1b05f9bc80d6081485b0001f8813e080a97f0005dc83ec01bd1c006a080032b06d1a0804a080076d06635c80400800337020b44805407a964006243fee00052026574002008008f9004504800608038b70039d08066080b855002f54800639de980046080594b0056ac8032080d577001498804016cb180104,
  0x20cf70007847064000bc0800101080010705d66901de02943c003069204c00b60802db30625c080820d71cc02f00801d3500174480c608042190036b080123d9abc00480197e400162097900012080a57700a80c800e01be50001c1bcca8005c876c40001c080020b08004d501429901ec47fcd0001a09cff40030080810d00101c80520800bcb0414d8804802f17800420800a2100525c803801a80c00ea0800d0f11d9a08066080003d080005310c1250030080122b00137c81fe37d3f8047e36f6fc005a08000e353c538803c2efc50000e0807d3f00539c802a043a20003c7146280088080eea3001338801401dfb00004082c8e7000948801a0803631000f64801c0801835143c34802ad8f8880078080025108009890071e900ae01bce40014080860f0035bc80040800709016944806eb4a99000f687d06c0088080161b27656480181030bc00d8,
  0x804d5900094880740803d37045470849208450df000154800a0801bbf0325c8832a5190b40018463c440014080da5900010c80060802b33009e20804804375000280800a3d02b740801408277210003c8800a62e3d4001e021378006c0800fa10258f080980800e5d002cc0801e09144400240800d5500241480be08011a50c1ec0806608037a90029f4800202c4d0005809d44000480800565007ef0803ed3780c0010080a6b5000654802008184450002b48016080004f08000b52df979008608114890004648022082bb9b0004f8801e0804d65000bac80262f99f00058080008908000adaf09e1006618638400303ce9dc009008005ad011b8c80f8080138b1406a482ca08103ed0004f080b4080028148dd78804c49fe300014080017f0fe998803a080266f0f930c8176d18258007e08026d506e39c806a04d4a8004e080025902223c808a02d438002c080374f001b50802e081de4b00102c803c08001750233ac8036,
  0x8031a900234c8104139c940072aa40a0021409e4780006080b6d700030c8008080be5d002d2c80361ca23000a2083df7b000184810006dc2c001e080036d0f69f0800208003ad11a9748058438bf4001e0801d41011d00802003f4c000580818aff00069080020226540028080c4cf00024c802a04fdb80018081d771001728802a0800443090dbc80540800b23002004806c0801f9d00696c815619012800680b052800b4080d54900218080660800065080033d073d8500fa08000e901d4c081e28268ac00640801e2f11bb3c801e08021b5008928804208039950008c480060e12b800120802fe70037a48074080729b0027ac819c07301400fe08708801a408011d724dbe0801801e8b000d20806fb500108480de08006ad033950801c0399d80024080076d1bd95080547fbd380024080188f2015a0801e079c44000e08017b900243880363befe4001003723c0042,
  0x2a6c40004e080051b046384803027f4b4002808174550006e4800c08061c900936c803608044d70072908024082427b0000788050080782b001298800a0801cb500128480bc17c284010e0877bfd000020800a06eebc03c20800a6f072cb8838208003a1017cf480140802209004c6c807c0804723014c4c800608000d312409880ae08000ef08003130196450002080092b0eb888800a080bc4100174c808c08013190146b480a6172140000e3fe9fc001205b5800028697a10003e0800c312742ec8004301a7c000e493d50003402d558003020c14800060800095080031d096055001a08008cb04aac8801076c66801580821cfd00038880100800fa712649880c008007cf0375a8809208034e104c15c814e0828f5b0000a8802a0ab96c001225f02000020800137ae172c802208002939c4a58803816d3d8022608002c506564c81d65e87d00024083aba70006b8804002a4c8005a080570100654c8054,
  0x80139f3023cc809408057af00099c8036080014b07ca2880442a7460000c3d6a7800be03bd0c0006080015b025080817a08068c500aa1c80203f64fc003a405fa8006801f4f80058b4d09800300800269229ba8820008004bd00abb8808a0c8437b0000048040080069d003ef4803808062ff007ed4823a08037df001480800c08002bd00bd3884500800a61023998801c0871843000090803c0800bcf00b898801e087a93f000144805a18c0d800140802c87011900803408014b10521b88008080de190001288006080366d000d7c80fa08137d5002358803208833400400f4df4002a08d870006e18ef6c0030080028702257c8012080266f001a90800a04356c001e0801549011760807808006a1301650806601a5d400e413a31c046412a454021041dfbc00940800fd353ef448020063eec0006082ca910005c0801e080155f000e448040680bbc005a13d3d000c8,
  0x80608500032c801c080004f081b648096080113915a4a08020080bdef0029208058046b9000180800101080030107efc101320800529002db48078807c6c00500801b65021dcc82160801cf31b362080d208078bf0024bc80c4088194f00003c815608251e7000138802008000a303ce18801205ba6c000a080044302403080141967f8000a0352740032083daa70000b0801608000c7080010f024205001e0820593000a6880240800011080007f94e30100261c6a8c00400800e2700f7d4808c08001332cbf4c80b21777f800020fe2c4021032e2a404ce0df138016808001a36841d8801201d6840004080091d3c9384801a080ab1900027880162b0ee4000808000df015bb4800a080016f053e6880d208524750000848042080052f070050805408de043000048802a85cbcc000c0b20a4000c47e02c004407f90c0204080013d248864801e0ad7b8002a47b72401d8080065306cb94806c05634c0020,
  0x95db6b000018804208009a3004dc4803c08007ed02bd648030059604002008013af00235480040803cdf00cce4805a08c61000480806c9b00168080aa08000591785a480fc0577040096080098f002858803c26eeb000de08000e9033154802450d674000a080013301b288803208202ff000104805e08108af00268880ba086ff4d00012c803c080a3a50077c480fc08017410e78dc8020080139100e8fc821a08062db0066008128080094f01f73082860805ed9016014816e0806241001248807208140530006248054024d140002080101f009628800c3c33200006080cdd300068c802208003471ac2b080241306f80002080413300193c8040080559700797481da0324f0020c3bf55800308ca66800180bb8b80010080067f01312880bc0d411000c008004272a5ad0803a06f63c001e1bd4a0006e080ec0b0003c48010722a84010e0800ceb0ccbb88182080420500dcdc80722ec1e0004e,
  0x80036d00a000804e0800dcd366d6c80460801445007fc88054080032913c0508102080358f000ce48134080017f0476cc805412137c0166080121f37dd908012086cc4007409405400301c71bc013e68481800762082840020080213509356c80ee080160f017820805c0804cf10041c8801e0d03cc007608003a109e88080aa08005ad0f3754801601a40000181ded70014a027864024e297b20001c08004496a5a388024146fa0003c08244bd0002b880382a40e8004e099bfc002a84abf80006695e4c000c0884cc0024080e3e100120482e80c321c1000004800670cc000052080de4d00012c80540aec6c004408000893dbbb4822802149c02f202bde80018052cf8001a3cc73c001601d088003c0800a7f02193080200801f750941f080300e1370007808004a304f06081080379d000640898680090,
  0x3c3b4000624babbc00a8650dec00963377000018067db000a8083b8b1000080803008013df0029e0801207e28c000cb7c08c00ae0a731d300000882d0362398009c080161b080a70801c13ed08002c080020b0fd060806602323c02704628cc000a0dba20003c08000e3013ba8803c9ad5b0000c0487380012358b0c009808004e1005474801e082476700093880a0081e1370005288020218218003a08004494228a4807208005c902aff080eab42f640144cddc34004e0805a1300223880300800d79001128800e05e6f400281596b400982d307c006001cdcc001c1483d4000e080a1c5003128803c0800e7d0022308232157b5403c60800061304f80803608039dd00bc7c80080800ac111273c803c3c28c4000c501c44005a0802d1f038d40802208048470149ac802c3a69f400060805539002848800c,
  0x8002dd99187880140aa240002402eac8001c08036350050408038080188f000a908004087114d000048802a0ef5bc000e080e8930004b880821d3b8c00420800c07002010800808d8c00102080014b00c27480f402945401be08008e102190880040807589000d50801808077e1001ce0801a2a64fc00060800eb723a6e08046080824f009c5480260c2d6800101878a80032080006d0837a4805a0800709004cd0809402c658006c778e9002e208513490000cc820a0d1538022e040044006e082f4000b4045238007208013c30016cc807e0808baf000248801eae5e6c00c008002ef08006f7007c25002a18516800280912393000018801e939a8c0002036a48002e0dd9dc003c1679340048080044587b8bc804e0997c800080810e470046a8805a029b3c00040c9c3c00322cce88000604b40c000a0800fa11b1a288024,
  0x80152b00ad4c800c0800e9b006fe480120909c7f000018803008000290f6888802c08014990d40208058080013381f210801e0800a99078aec80020817f35000290803c0800b3f4c27b88010080204d0bae28802c09ba40001808036f704c87080240ac2680120020fc8008e94467c0062080038f12db9880ee26f55c00e008b0fff00001c834e147490017e27905400244cbec40002022d08001611b65c00a8080040901dd6c800c09d05c00d80810b7900015c800e08026d502e358802a26179400060800071026c78803408010790a6380802408004cd9d42f8801e12d22400381f48e402020810693001668803c08002e7006d50806008010690b8530826a0800577009a5c801a0801f4b0286d880100800617005448803801dd080034080262701b4b0802008001a5065c3080ba08001fd01c1ec800a046de80008083d2fb0000588018080654d00045885280802cef00b6488082080a94300039c8006,
  0xddbfc009a0243f0000208005c91d034480160a11c0001408098bf000698800a838be400260801393112d08803c128540003a04c0ec001a57b0f80210080cd5b0072088420083ebf900053880060800503031bbc804c080098900b004800208016150076d08030082f3e900041080220801fe7063ce48036028b000048133e90000c4530d800600800dff002da8800c380000356ba80c090718aa0008a7494e400083c07e4000c0802429000d24800a080042507c1d08006081893d00009c806e0800f253c54c8803405a3c0001203a9a400601db0ec007e118e60000c08005c9006af8806e1e262c004c0834eb500006c808627066800ca0804a8900252c80cc080033db72f3482fc076e0401fc0852b1d00012c81d65f0c80001801ab70001c54f618001408000bf984bf08030081a3090019f08016bfb46400c0042e7c00a8,
  0x802be706abe480c004bf54044c0802e07002444801002712c00200ea8bc002a30c87800060804d0500056c800c08000670b37a4805208026c30006f08024c61c08000e08012230011fc803408000ef080068301736500180827b1100011481dc0d23c400581bfda4009803a0b400a01bafa4007e3b484000bc080045d0061d881380800ab5028d48800a08066e300d764811608020ff00134880400800ac106d698800802546800520a91cc700000c80080801e4917c17c80300b70a400780806e3b01a204801008001af01c6a480e4091cec001208003e50323e8802026a928007e166604006408002934aa75c800cd93e2400f8080166d00158c814403e6240198b65b34003a0633c0002a08006a1c63e6480ea08025cd006ca8825808005cf8ce96880620800b470024dc80ac08023830009fc804e080317f0021f0831e08000ef7787c4800208013eb1f23b080640804c7f000d088002,
  0xcdb04003007235c004831d1ac0070080024b72c9e4802a0800f310a6a58800e0802b3d00254c802807bccc00060290700056086add70000dc8106574d2802c6080582700127480280196d4005a2b8c78001a02e034001008000a7080031301f8cd001a080013d021e8080280800083080019106e371002a06a65c007e080457d0427e08006081dd3d0000cc80320806db10026908012080184303fbbc83fa08033f1020418823c02f720006a157f2c001a071e48000aafdf94001a57f170000415f378003808003df00b8d8800a3971dc0068210244002401ae3c001e0802fab030d90800c0801df9060d78806408001bb019e3080027b3184007c08122110006848036154bd800a83f220801260803a2b0017048032080a5e3000a58804e08082430011ec81360800047037f20809e08001c10667c4805208000adb70a80804ed46fac01b2a42780002e,
  0x80028730ab6080b408001670bbff8802c083228100026080300800c5f0f1240806a08031f700134480b6080011500de8080540488180172bed9f4007408020c51370a4801608003b342daa0806c28e2b8001805776800502991c800a8080c8e70067b881b60a751c02f808008410283d480c0c2601c000c2e91c4003c0281c4000608032350033908018167940001408002d7005018801008000df357ca880620901c3900001c80100800fa700834c809008004fd00375c807e7c67b8005008012b5010e68801eb16f04006a08009c70057a88014019d2000483f48d0010608178af00014482660800151025bf8804804b0c8004e0dd624006403b094014654dad800f00801867001d68828e8bfdec000c4334ec0040080016104cc14809047d83400562bbdd800100800065080007f265cc900540800107011cd08042080023900adac801208077030111a8803e,
  0x5b612800381f23b800120800fef0b6a64804c28d49c004ea728c00278080015d00a8d08046080033d2ed30482403b6eec028405048c02fe050640000c1ca628000c814050000e026834002a840b200034094bac900001880120801021024e6480309b8cd4007450715400060b32400048080a8fd0021b0802808064390004e0800209427c0054747cc40022075ab000380800f07211900802238d96c0024080006d08001b102dbad0014527a340028080071f0043d48020080025faa6e3c83f408002091229ac85fc05dd24000637ad700096090db3f00001480300801b3b0019fc803408001eb0f2ea4800c0803ec5006bc4801e080010f00f228800208022910025648082cfc780000e0800685009fac804c0800359046b84800820391400341fec0c0036107c58001a2a43ac00280808ab30128648038080085d00986c800a,
  0x3699c00260801a0507ea4880580803f790313f880180800b5d1cbbe880180b23080002046fb400665621a8001c0c4d1000a20805563003b0482300800a814db7e48150080022d748fdc83e8718e9c001a04c0e80018048428004608074a70011ac8066080002f08000e53f0fc1001e0800ec30052bc80320803a79009a60807810b17000363b4224001008003590ae81c8036080314500190880329d89d400460862ac100013880302f4fa800560800d1302299c804208000a704abe8805e0800f431336148110080280d00ac6c806408010c1000dd487b208000d358e490801c34c248000608db4c003807d744001c0939fc000ec6fad8007808006f131ec08800a215f4c007e147b280014080035b008b008010080011b020be080240ad778000e084647b000094805405a55c00040800ffb002c7c801204648800080800e2f00527880660800a6f00661c8022,
  0x83f53300010880cc0800dff00408080e4199f38011a0803445048f548096335358000c0374400024080010f369e5884ec080015b0c972080ea10c4dc002c08000c508002f5018aad000c34687c004608008ef85e3f0805008011d105ee7080401d9190000815dae00012060734001269897800360270d400486cf80c002e0800a1305b6808020678ec00006080094f011e4c81080802203011084800c055ffc001808049e702465c820868ca8401321f2108000e0800a63006f3480ac0d7fdc000208006110466f080640419b8003c0801835005850801208010e74376dc8048081348d000144802629581000ac081a1e30002e8808002dfc805bc0800cbb0013e0802008004fd1f18a0804008004097f6ce080261a2654001208015cd13939080c0079e70001e16a8ac01ec05f0a4002e427d4001160800eef04cd2c800a882d800006,
  0x80038f035c7c806e10bdb8001208004c113f06c8064080428900051c8060080d4950006e480480801475018204800c6c3bdc00068a95b8001802e69800120d8e64006e0814e430000c88052080071f00abfc809618e11800381d7a8801a401be00055e081e6370007fc80ba08018d70a3cd0801803eba000340ee938009c08000710258008008037d9000ba737194001008003cb13c5cc802a35a348009c0802159006a5080426a43f40012451a88005a340d04003c01fe54000808001bb0726dc800a0800067080009d24f3d900c6080041b00a9bc802c08005d5010a84801004f3ec005a1679a0000c083cbfb000168805a15444c002a036f00002608000ad02568480520801d4b003e708030143d90000e0811e5700136480101e4ca4004e0801079156978803608098b90011f480020814f39000338803c0802f090060508078080c8e3003b0080f4,
  0x449d600008080242905c8f08066702d54009423a5dc004408033670072948252c704f00088109560000c080089f03397882c051642800600c5f08001c0f2430000e08024cd06c7948016080059f003258800608009e3001c5c8008039bbc00660802e5b0006e080dc0800b1b083ce881940800493004cc081ea0a5054008a08043c700136880420fb51400720203d0001e0801df50063e48032107990002408099410027b88036080563902fc3c8204095d05700001c800a0804f87010f808014851008001608007b50038f4803008000e56dc9a4809695016000c8d29770002e06c39c004e01fde80044cf96d0003a07a5ec015e08000e902f86080ae08130b7000634820a9b35d000a80224e001d21a6514007a08007510bc1888106081a7010017dc8008080132d01410480180801a93001844800a6e28a8002431ae200036,
  0x80556f0003608018080391d000f9080360804e790002dc800608006a36c7458808c191a20002a0741940046bffb80002a0800043080008904745500621cbe4800ac08001eb017f10808407c728017c606d1000c40807d3900520880e4080004308000ad0bfac1000615c8ac0056041398012a0804c4b002b8c801a1e5d8000182e4e300096a4508401babc70f003e60802b97000e0c80420826b750000e080420ea4fc0016089c41b0000308008429e600054d4d6580030020308001c0801b3703a7a080180804efb004ad0801202661c008a2e72c800620803b3901433c800c080006d08000710279d5008e080031d02b8008020080543b004ac0822608017f503dcbc80b019aa64003a13c320002a081ec3b0007448120087798d00005482848e562c008208001a5016b008002081120d00022c801c139b0c00200804b590015bc800a34a13000120805f7b0032ac8096,
  0x8009e30040e0801a080052f0800653002e7d001e094d90002801ffe0002c06530800240571c000ea0c1324027408103ed00081c8026149d58001e080094300d7b4801c305ab400560197d80094aa53b0008c08049ab0036c88052080025f00ecac805a01fc8000c2080009773ab6c81b40800d85014b74828833029400841e9c3c00ae15582000020ea77c002808000c501d2a480080801319015a94802808b944000e8d6950001e08460fd00003480ba08036370018e080b82b3110015c0801a51002f5880c60648b400060806e81000ba0804a0970a4f00001c80d202c108000602a0dc00241c21cc0036080b2bd004c48809c080dd23000f50802808095350001e08008051dd00052042a2c006208000672fcab88084080c4330024e0804822ed10009c080f2f9000188827a1c1c9400500800821003c4481ec08016130012648046,
  0x459fc003e080069d13f840804c19447800060297b400561d9b10000a1dc70c00180800871001bb480720820f050000a881b0beec1802580804ecd0181c8820cb517a000940809cbf00b178801e09b99a100000c800208042f1001bc8800a02b98c00ae05d768002c096a1000ca13f41c001e08003b900d320803008034f1011dc08008080285d000730812a080091d005094802008951c002a08002dd00e378803c0822b0003c0800581729d28806c080008305b180809a080007f0a707c801e0800029243210800e08030e5015aac818608005d5011c08803c142af00034081239d000d98809008000bf270a08813a0818e4b00027482700801d2100147480760801e4f001608809649cb5400180fbba400240588cc002a080016708002f50364b100140801ec11000d8815008004d571802880be03c6e4012c04a01c00540862c75000024802a08032d10093788008082d1fd0005388034,
  0x65c904023a07eb100140398ad0007e080076d0e3e7c804601a478006cb237d0001a0805ddd01b3448006080144d2b0b108034af7a4800120808621000fb480780845a7500012c802a178b60000c20d6a8004a17afa401a8080059f0926ac833c08185b10007bc80129e83980014080015100eea0800c1104680004080279d065880801e0803d85000e04806208009eb003080803c08000d3054ed880ba0a3a5404a20801d63013110801e0a23540014291d9c006008000e5021c8c8046080063d0b7a208018080031d08004a3014d910014576e78000a232eb4001a080a943000500802a06293c0030080064900f97481260a4200009c08307df000208819e67d0b400180808351009a348016019f50004e02b91400060804337020f28800e01efac00be080999b00cbd0807e554cc40024080036d108204805a3105d8001408001c9080021d07a8f1000a,
  0x801843003fd48022043110001a08039790163dc8064080004911bd0480fc0800b5d00e97c8138b0964c002c08003970d99c4801e0800c2f02c458826208031c30437dc800208083b900271080f008b3b3d000050816c2e8e58000608000a3158a9c802c39220c00720802fb3001f1081c60b5614001408003b905e75c820808006f743fac48006aa79c0005a0802345028b0c801a08696730001a8801e10d7dc0004080224f0011f48042077e5000da080106900239c812a08013f300afc880da08013670014d48054105ebc00300839bb7000064812a08003b921664880540800e5d0188708206200000508000594f913d0034081300f000aec803240fd48000c0f61a000902177c000340820c8006601fcbc002a081154f000198805a09701cd00000c8008080d1bd00041c801208e3dad000050802208012230c3abc81ac082cc15000b6c8228db66740036080af270029c880880fbbc8003c080645d0035d08096,
  0x1ad54016208001c9008a78801a080a1750006c4807e057f68005a08000a308003fd0514c500b40b6c54003c029e5400369a55a8002408007eb026990808a0800f6b00bbdc853a080026500935881f22a3d4c00160805fe7004128804e080035f0967748048091b33900003c8002084dd8008e093015700000c80500800107080051b0169c5004ea154300030050b90000a08059f5000fb480540802b330059ac8006109ed800681d31080166080762d000b34802a08051f70204d88018080001f08000ad241759000c0803d430004b0801e080071f0056f480308913b4001408001750b1efc802a08008c3cd6388811a0da7bc020a04fa90022c0802fcf00313880120802ff502dda480de081c7b70011588050080040f04ebd88072769ad400821529100038082119d00082080c008005d500d120812a08000e902475c805c08be5ad000094800c07c43c000a0800293023bc8804203b84400540818b5900009c8074,
  0xb1ed000b4080a9fd003fd88002021fec000408025b1000dbc806e1e3a6000a2080042d0067fc80660800aa90044b0865e193434000c080024b0aaa0c803608267ef000270802408251590004f880500800821015ad8802e3f249c001453bed4000a08007e106f9f080629e8ea401a8080b5fd000804809627f81000320808b0701394c80120808119007eb8801c1c461000200800c0b4648308084081cf2b000cc8805810fe78001208000710800175037645016a1af0e00040059fa0000808001671c483080520f9534006e0800c5f0047f081fc03922802f6080080f00f6f480e8080ebb70011ac812008000a778056480541cc23c0026087ca5700003880a603321c0014080cd6700232c8036080411101f828802a080015b046e44808a0230e00030082226b000500804e1be5dc0004133074000608e475b00003080061ef2c400606f4cbc00142b54940058,
  0x9afbc002a6dc5a8000e04073c00245330fc005e037638005a0800047084eac802a080082101149080aa080119b00698c80a808017e902068c81cc0280740312024d50015cda458800740800b570030108268040860010e080503500162c80140801e4d05d53c8022080d6430039d8800e08033b9004b7c803a080203305bc98803c0800251013650800e08025f700061c80060819f7b000f28801801f41800360e0c14001e2d5dd00010439e900050556fd0000a080061f086034800808041cb03752c801008005272ed7848020080016701d89480b408012cd09f7cc80760800293010e1880fe0810079000d4c802e0800f29004da080e0673760001008000950d23008032089e72900002c828c080006708003cb03519d019a0804b13001f90806c82ec88002a08003b31570848034b910e400200e1d1c002e21c1e000620800de7045fd4803408001b7087654804e080f751003bb88054,
  0x20d4a400320264a00010080dcbd0003008006080045500f6b4802481612c00200d3834001e08390dd00011080a2945cac004c0800e95068574802008041f301a854803c08016af000a04820485a15c0450080016f6031f4807e0664a800884c6c08000608001d325595480860a21707000010814808001670242408096080238306756c8062080332f02a8508028080029302a3008032060f2c0166080332500a6b0801e40d604001e0801aab003ac8800622404c003c08004e1a59f5480620804b3100ef50801208011e7015d9c8070562efc0032080028d00708880b408c44003be049c14009808001a500c99480fa8c2aa0003208024df032a04815608024fb0ce75081c2080040971a02c81aa0801a69008818800a080e8930035ac8026093db800160f693c00140800cbb02d44c801608127130006a8802a08003134346048026080010d080078b0132f9002808116950001f8800c02bd100012,
  0x8008f500799c8012080051129be80804808039ef0006d0800a080048100492c806c04305c00120811cff000d2080308497800042080027721ce04805407dff400c0080017f1cf67480fe080137b31fe688196351bdc017c0808ddf0017fc81bc08002dd01519c801c080003d28f914801e5988d800500800529081e7880a2080164f000ee480640804c7f0044648044183a34017801c95c0104a7863c00ca0800fef000f78800237520c005a022c70001c0270d80032b4169400be0800d3f3017b8804ab2cb740004040d4c004a03fc380082024a5c040e0c94c8015808005bf02ac688004080059901c230801a05089c001e39e1400058046e30007e08000b308002cf02df8501a6099d1800b4079ea0002208008270e00ac804e0800d4f0019808038c1d83000c4983958000e080062f020fd4805ed052d0006c08001b7021f48802a,
  0x1f6e802bc0800061115980813808077f3000a5080144684a8007808220800168d6a7400240a421400329ec4a00042080075103f8ec808208000956a26a8805608001750755e4800c0351bc0030080199900439480304ccf04004c3800003979494c0060801f911086f0801808197830000c08038080092500f190802a08091db0005e48046082ec5b00009080740802f4d001c78802208006650023348078080361100996c846802e91400440800eb907057c80fa02143800380800269096d7880040801051001fb08056083ed470000d4801c081247500084c804e48021000200815cf10010d0802aa12f1c001e080055736f0408078080494500a4f080820d1e440008261014002a45ad48018a080359b000a2c801410631c00040800e2f165f84803e168298009411898000140bd0080106076f44018208058f900fa2880b4021520014aa2d7e40054,
  0x511adc0332080023b01b2d8814e11e254000e1ca1e000062d6ba400d60800f9501e888800e08009c70017548024081357d001eec80060bebf8001e1520a40004080005902d8dc81040804b07008a2c8004082f443000054841092baec00065806480066080028702e61c8076080004f0e004080146d142800100800313012948801a080098f0146a48004080903b000e04802452a814000e103c2800048d681000b416ca2800d21b24e40060080079f1ab5b4831408005e701b91c8006081a579001870802a0240a400180b4fbc001e52c3900022080446f035454800e594790001608496c700006c801e079c08003008002dd080035900c949001a080971500dcfc815ad02d80001a0800f5b052544802ad989b80094ac4130001e7a457c000c0853797000114808408001df0800409007945006208005518954f080162f3994033202f7e00114,
  0xcc98ad000004801008670d50001d4801429a124000608075a101207080ac104aa800060425340002084b3f50001188084080094f00562080300800fd90044c080360802719006bb480940807f6300081c80140ebd3c0006080b08d007408802a032fb4002a082db8d0009708082080e44700045c80262a440007503e1da0001008000b508001af02a5410060080017f03cd80800660fb1c000c080a10f002b8c800c08056e701a454801208086d7000360804e081c7630004748020029abc001c08000fb00f03c8020543f3400b2080003d08000591d58a9008a0308ac002c0b10f40120080015101642c801807c97c005418902c009a08001750fae90800c08005fb005a18800816b9b8002404cb400046080058100960c801a0800acf001580806c08006530058288208441f18006605327400c2285218000a080038f006e94801a04cd000058080422f04a8b0813e080138b061e54800c,
  0x5e004800646e5740002c075dd800ca080001f080012510f2fd40e60800b7b74fe7880049e5380008c0600e800280ded6800804b0ea806906850e8001e0851c8b0000348048086e17f00011c80240800241094b74803c08003a179ac0c80b249c8d8006806ed88000c9c90e000be0280ec00060806427001c98802a7fdff400021b2140002e0937ec00680800ed501213480107e5ff4002a0a0920001408017e90011188016625b0c001a08014451cd0688028080005308000890802c90170085f2370000888118080c2930001c8800608012df2ae304801208000250b18e88012080015103f53480440806b05008ce4804208001b700b28880301635e8000a0815ae700098481c4080166d09258481e4a8351c00f008046d300a46480d20329d000de080076164fd3482a810f87401541bf8dc000e08e7235000040800a26187c006c084d7fd0001448038,
  0x8005990128cc808e08029c300d9c880143ca10000a2080017531396483dc0804e67008cf48042080dc9d005b80803608001df05de7c80d4019bac00cc0802a5f0068d480ea08205af0004008060080048b00bbc0805e646cec001e38d018001e2bfbe400025245d8000a08393650002ac8012080009d04dbb0800608097b1000234802a04b2d0001208008bf00cfcc80e0081499900014c8016202f200078af8f30001808000530e214080140803b5f001be8800c080a6bb000a008040041e80017a0a6b33900000c815e0795d000580faaa000120802975003f6c803608195070014d080d80808617010ce08548d0ce1000c62f26cc0006119408001e05af74002809361ff00000c80c602b260001a32d154003c1389ac001e0a80cff000008800a0c0f540002080772d0195a080161ef5ac001e0850dd1000378800c08000712d3ba080380800871002d508054,
  0x8009593ce628812608006f1589be4808a08053f3029958801a0800ce330a51c80b40824a405c408f63b300004c812c08a583b000034801c66351c00200802cff000a9c802e6759a8003e08009a3043e14801e67169000282291a0003c080152b05ede880380808923000b98803c020cc00028164af0002c5063f8003408163150003f0802667133c00340801ad700435c807e08001916e91008096080017b0df7dc812208017b900677080ac080004f08001a31809790186080dd8900044480fc090638d00005481320800649004a10814a3ac79401f25a7f98000e080049d07daa480d209298d5000038800c08101bf000e8080305a1760001008001390e2800812e080127d0ddedc805a10ecd0000a08005cf175a3480080803f5f001afc8004152f94000208020c30767c0806408097d900496881be09beaf1000014810e081a1cd0019a08082213c84000209bd7db000008802408002f50f1030804c0800cbb001788801a,
  0x57bce800e0144008017402bfd0023e0804b25001bb4810425f64c01860805a01001a20802a08018c100e254803c081e9d700079480521313d0001e080020b011f0480240818e710013d480ea080188f0b3a18804208029ed0216b4816aa300c00036317e04006ab8b7800008080016108003b303de1100700801bc50bd150803c08039a1000d98800232e91c009408068ed0004ec80a4129be4061808035b70051dc804e080d21f000f0880940800035080020b065e51002a6ed3b4003ed27660003a081f3fd00015c80085574f40028640cbc004e0800b652a1770808408006073c7878800e10cd0c0010080316100279c800c0ae5dc003207385000280801525018d208024080277708ec988002d39ec4005802936400181009a400f608276530005e88098084a5d5000208802a05a434001e0808dcb0013788028082604b000918800ca036e000120800f5b00c72c8012,
  0xaa674027a0820903000558827216135c004c133bfc001808011c5019dc48012693a3800425d7d1c006608018e50008e880a40516e00042021f5c002a024da8003008000ef53ccf8801610239c00500807e9b009d7c800c4938dc00280de36c0032080052f11e4908012080003b079204800603b2a0002808012cd03c33080240708a800680b5d34d0000088016080620900830480660801ea102208080fc0805c09019c9880d20859f6b000084823a3b3190018c1e17e8000802f1b800d809ad78001e0a7624003608005f315e83080960800503014ad481000811fa5001df480c646fe180096161fc40150080c3830051b480fc080011505dd2c80261675b8001e0800305004d84805208000291e8868801402bde0009008003590052008012080277f06722c802421c9a40072906590000ca49ab800104658e80030,
  0x8379000500800eb10077f0802808001332d480080960f231c00260800167080079d00af2901060800e2700234c804e24d56000aa08007eb00611c855072e6c4000e01bdd0001208002c5080072700829d000abd8688007407a290005e08054610015fc803003062400e028ed04004c140e7400f0080001708000e58355550108aa099400da0ee478000ad6844400020701800094020dd8001208035dd001c5c802a0ddb2000080811ba90005f08076080713300033c800e01cbc800460800d1f2bac7c800c08003fd0ababc826c01987400180801093001b74809a0868f1d0000a880c89aee98002a0562640022080020b03edc082465b8b6400680800a1f005fbc80181202d400040803e2f000864805003ce14000a074a78000c0384600056303a04001e0447c80052084703f0003b480120800493003ed08098087222300008080a2,
  0x1c91c0018164bf4011408004450037b4803c080049300d804816c08002cf04b1ec810203cab003680801ecb012c8080dc2f278800620805a29013d9c80340825b7d000d8c8042604a2800620295b4005a0801475014ae0807202a62c003413c56c004246bbd000bc0f34d8000c08003c715cd40818a4f548c000e087d7c70000d080060818c970006dc8004080011907548c804803b7cc001e0810fb5000a50800e0273c40006080017503a7c8800465790000960a46ac004a080010d368b4081da0800d5500329c824406224400507d7e9c0066023608001c08001750448208008080038b06c61080225046e4006008001b7b54dfc8008027e3c005e08007b508dd808008a284100030083ab000280800d8b741cc081b21608ac002a09f45ab00000880240803a15007940802808000ad080010d03edf100120800ae500174c8074058234003a,
  0xe1398005a04978c02be067c880132080f4a30041248228080a83b0020e4802208151e5000750800833dfc0008e1c082400060800463021e58803c08078850005a0800c050c2800980d0cb8001008005a70093a88096080009d08001a301d845006808003370621f480d00807be9001ddc804824b604001a0825d650007a8801e0803335003a0c811805e0ec00024b5818001e08006f100410c8034aea23c001e100007f15aa58800611af6c07d41cb834000608002f5011b98800e0800ab50252bc803a5cbab8003c0c78c000320808acb00022480100802d65004ddc800e082aaa90004a0800a080006503f06c8038082824f000724801e080035f00cce0805e0800511085134801408008212cb60c8028d1d12c00c60800083080022d11ce2100081487b0006608005510099d4807201cea000240b0d8800041708b0006812974000780800c0703e75080220c59dc0008,
  0x293f800220ec364006e28b5a800340802d610239a0806c0800a7f007848809e080721901372c800a08004d50174a8800e080038b01e7f4801c52cd7c00660bd9d80056080038f1c75dc80780801613010dec816087f1740002080564d012788800a08012313ed27c800e5bf32800160806443007fbc848c16566c00081aec0c00067f2c38005406494001d2439d040042080030115904881bc0800469073620811a5b11fc005c174a0c000c08039a1002b64800608007c3277db08052080415902dffc8006b29560000e0806283017e3c80a208010f3010d80802e08003d1022ac480480800347a8e4fc80260800443003908802a65b424001e0803e870095c8800c4446e00042080159103d1bc802a0801d4b003c0880821df034006608af4db00001880324b4ad400ba0809c6700122081ea02a684002a13dfb8003ead9b3c001860a654002a,
  0x1be718001e0653dc0006afde50006e082bce5000344805e080207d000978800c0801c33006cc0802a08005ab03cfe48078080957500b994806e100002ba55a2080ac08010a300850883b0081b5e100021880e234dc34013e1a0bc800084b1838003608003010089a4803c30430400543b291c004c09b3640092080612d00055081900800edb016710800e031ea4004c171d44005a0803491026868803e08020e30d3724802e080041b0083d08050080240b0008f0805e63f534009862244400d608043e1008a78801a2074c4001c080036d01722c805617daa000ae109d240024081809b0006ac80ba0249b8056a08002dd04a0ec80280802285000c6c802a0807baf001290804408121b7000118800c082e5110007f0801e11e6b4002e0801ddb0193f880240837009000390805a0414840042080197906db7880980a67c801ba0801a4d0598a4804e6d34e80038,
  0x8002efbc3fa0802a0801d2302fd3c8036082e19f000060800883e390003408201770000a8809e13a06c006a08020ef0021a8802c11410000120802a8b0041b4808e080010765cf40807e0801bf7010bb480c8082c8b5000094834c080a301000594808c028f7c002e037b480038151d9800dc080148d009300801a08009ad4d501c811a08008f9004478811e080fe270053dc80680801f0100b76480249100540022080021d04f500804832a630000608057070236f4804a0968deb00001080580803fbf010e60806c29119801700846b79000428804601bd44007e024420002c0492b8002808020a1008538807408002c508005cb006e91003a0800133038d6c818e080017b116840819e3052c402521485a0005a0279bc009a08004c1010cc8802a070164003810000117b5ffc801c030774000c08017230c3a8c803208003d715928081bc0800a6f0468b8813208225ad0000dc8046303e280030,
  0x800d850025e4800409c7440014b7c79c0004081db250009cc805c01a9140054080236b00065c801808350a500032c80060803b21018f088078080d43b001e6881c202cf440010080a291000294801e0360d8000ca03770003e14380c0076747e28000c04305000123e157c00242af2dc0006023298005424675001b8080048100b780823e58158c02be0800f4700d8a880120803ae102a81c8008ba5b1c003c08293390002bc810c0f14c40036080bf8900049880d47e011000180869941000080803c01e3580048080008b08004b1057789002a322124008e05db58001a09af4c001c08cd43f00006c80380800bcf0b15b48022080e73d000558803c0c27f002481177a0007e05564c04e4080085f00b874805408332d50005348012080c8530001b0800808009357efa40800412cc18001e08022730a560c805003c164005e,
  0x800acf8979c0804a81f01c004208596e9000028803a02775c019e0801a0300772880420801021020c1c802c08067c1009314802abd73180024080006d080011ba5a001002856de70002602ad84002a25b610034024ba900014ae627803a2082e1bd00007480b20800c0b005640802028ef80002e084d951000054802c16e0dc007e07ef10001601ae14002c08066cd00028c8022080026b033d0880980c45b80016087710b0001748026086b8cf0000a0802a1da05c002e035c700056080485b0006148010080011b3ba894803e080585d00056880460809a7f008b8c809e08001150800493030b610018080c18d003b50801c0e6ad80006077b5c0024080690b00333c80740804679002a44801c955ecc003e05bb08002808000b308001b702a73900f0080001d1d1ac8808a080027707db14838608a7e9d00002882ee080153700529480180813927000164804e02d290001c04012800e6,
  0x8273890002dc80e00b24840012a290e0002a08a094002a08101f9000ad88076072a44013408000ad080016111d53d00660895e8019007dcb8004808cbe2d0000188018228798006608010a30c16ec820610fa60005e3c9e94001a4bd1f000065961bc0058084452700006c80f87cb85c008a0800e0908f950802803aaa00024d01208002608010f1027604800a163878005a08005cb010dac801e01e9a800b6081d1430000a4806037ba7c01240822e730006fc80a8034f44012206a540056e080e37d000b04801e08006850228a8801808921b90000a88026ae60bc002408e95eb00004480160803a2700223880147acbf00054080030108003df007029006c2b69d0001c3acb18004808005295047388056025a74007002100c004e369d200032746734015a02d1980012081e7430001148008080028d04e944800a,
  0x8000c74ae2f080020fd1bc008a0934180016d63674003e0800b110062b08042ab30ec00280e211c006e08063430006e0807008001eb03ba0080121bf95400fcb9ac84012c08003fb9e496c80b009c7b4001e08010b13c013080102be6300080090a8e100001080067b66d40054081008d002e94831e080083fcbec6082be08b63ed00001c806608006d9008de880a819c358001c0810f3f0002d0807208148010007a4806e0d4f50007608015432ac2648014555464003a02d258002c080871f009e90802e2c013c005c1d29840070397314000e05a7600016080092b52308c80300800949003a4480e60802027000e08808e0803d97038ff480324552b800460811827000dd480a21e946800de056bd4045286bd480064080000d4f227080662a9e3401560801cc9023da8807208004eb003f6c803208006a3005990802e080856d0005f48018,
  0x7028400682c77e40046080008bc9f8d08006086d22b00006c801e8600280020080386f00c328801e08b4d4005e0800047080004f1a6731002c080023b08005510069b90022080013908001af00c4d5002408315670001ec80aa67f17800220800c5f0011dc8014080092b2c9e54800c5873bc00240813c790001f48090d8d06c022208003d1094d1882c83f7338005c08051c1018f80813208252950006a482282b509401841ad4d4001408007e1002594802a17904800300f3cc8002808002230800445024f19000c080c917001f80801208001a3ab55a48002a2f578006c02788000160800b1b04acc4801e682008003c085560000c08002e3015c7880061cf6ec005c080018d239eb4801e18236800c44b8400016204f6a403c00800ad90aa7b480c6023550006c08000fb1a8098800e0c1d3c00121481d8001204dc44000c0808fb900d8a4801ea7d4600028,
  0x8020b9066a44802a080118d021c1881c208198bf0000e4807ab35df000d80800d0f19d020800a080345500189c801802f37c001e0328e0001205dc9c008c01dc3c05fa0d4ef0036ccc4b68002a054524003c0451b40064080ae490003fc800e182de8000a080235100a2fc801e0840e67000588800e025bc4000a27d0380018080040908b278802a08101110003e4804208025bd005820802a0801b2f040bcc800808007ed7136bc803008110bd000f1c800c0804d6b0019dc80160904e21000018800c0803b810121808024080bd19001c98802a08000c5a0e39c800804f4d4002207bdb00006080008908001192e881d002c080108501819c803a0811b0d0039188014080aa390074f0807004b81000860813c990000c480e206e3a004100805e730004c0827a080e9e7000234806808e6e4b00002c800a02e668006208215f3000244804608004930b9e38804e505f2c003c582804003c,
  0x2c0a9000244c9d58003c0800511047d308092080a79300229c8012ad59280084172f00004e080009704aedc807008000430b3f4c81e0080025f0081248062081858700010080060803f3701eae4802e08016d90009d8800c080008301ff8080326d7074003c0629fc0058080007f07af1c80180800dd300215483300800ce500e40c8068080045d038f8c801c08005810227c4803e022fa0001e02073400ba0897d75000050801c093d38001a038774004e4a4488000a07a5a4004e1336980084080626500c6f082d60924a6b00002482ae0801b370039688024081b4250019a0803c0819e890000c88018080cbd1001058803608005d1047384801602f760000c34552800e4030c000318019830001a0806d0d0002ec8016080004f0d6a10803e3374a40048201974000610002830094e88034080032b08007ed005e51001a08089ff007e1c801808007d35bfe7c801c080042d1731e4803c,
  0x800e9500940c825c08005e7009cfc801e0831d4500051080060828b2f000e4c837e0801a2f050b3880080c0488000c08005290b65c080100800a1f688620800e9e068c00240800115080065300d4450040080c72d0022a4806e0800d2b0041e08114256e58000c0657e0003c08012af004b9880be1c18a4009c0801ead000c84816a0800c1100b8608304020ad8003e080179b005dec803008434f30002ec800607aed0002a0804b8501403c8058080007f08001f726aec5001875308400020b9b88000a08003a12d4f8c809e2e6bc8000655ccac01f01a8764003208045c70067b8803a081bfe50003b48032212c00002808013ff00279080420ba7a4000e0801fa507cb70803a01c584000203b8180096064afc00060830a7900022080d6080035900848481ca083876d0000a08046a9572c00ae0839269000228817c080010f08004b1014e4100040800c95005f5882720800599002eb4801c08658c0006,
  0x8003df0f48308012080128f006d448018b7ab0c001e08003477ffc80802a0800cb3001524800e085b025000110808e080010d05184c800e1a42d8001e0801d7105be2c807c0800b15022cd480ce72a64803780801885070088801c081ab43001860806c064b7800480800cb91ae75880de162b7c010a02b2b8029a0256e4007c0800b3f31c074809c06b04c003c08013f900777c80721b4698003c084ade500003080320230d4000621a300002e080040f0708b4801408029e305620c803a080089f0190f880200802cef04c1f8801e08c9715000014801816ce44008201e82800360818c9d0003548006080100f0082e0801208024410265ec800212e758000a03dc8c00060801ea1029838800205d26c002e31f578004279c3ec003009909c02241b8f3c0126023fc0001c978258002008008f9020d8880280800449005808801e1cd5ec00ec,
  0x806dc30026648018080112d02d51c801408d101100005c801e08003c7d443808010080586f0019e0801a080122900355c800a080005908002cf07ce490300080e56d00010881fe8aac5c005008baca300001c80644933d40066026fe802640988e002463e2af40026085693b0000588012515504004e4f68c8000c0b14900072080025f2354448028080017508002e7029a3d0012070f6800320800061048434804821e3e40088080004f051144803c084fe9700003c800e04dc8000120802c35011d04800a080275f009a08803809e76800520dfd7c000e44a4d8005a1fb9ec01840432b401be08099cb00436080c00443e000400e8fe00096080019900bc048036085fd13000048804a6089140286080042d0086b880d27f2c24011430e84400f8080d5490044ec80300800ae50093bc802ab4657800280800727056418803802a7a8000c080021d09db208028,
  0x46dc40096167b98008c81fcd003480803c7102c5c0840014814000180832173000150801408001911d9d28803c0955d1d000010803c777188000a080065b03cad4800608000e3080023311fe0900241acdf0001e9e65d400ae08045a3005ce8802c080052708806080280cd8f00002052f54000a0814ed5000a3880180743e8001a43d7ec004208095750001908168084dc0900028080161eec1c0246216d38048c0233d000a20800fbb07f74c800e080a535001730804c080285d02f6e880b659989c001208350b70002088054061480000608002a501d72c800425ef0c001a08032750016a8800a08001f70814d4800c0800a7f28245c80440800c9128d44480a0080003d04fc2c81b20800623006e60801e08051710003a480420815c23000460803a0800139080014b099a75017608024290124c0821cb818a800be089815f0000fc801408011e71074f4806a0803c5b0003f0801a6210ac0064,
  0x8001c90e6b488030080b58d0003888012032c6c0018045e7400580803e230041c4802008027e305df2c800a284a00003c01fea8001408008e1214520803a080009d0603e480560804705004cc082081b3b7001e208b0a11000014805459ca1c004c577164000c0800af30079bc800608004fd8303e8809610968c002a08012b50029b8806e08090e9003ee4801e08004b13de370802a08009f500202c807008003d70800445006abd003c080103f2b38e480080800151080073701181d0034080ad3f0011ac80140800139108adc805408045050003dc80160d287000cc094d5800260800377036e2c803a07c4e800900800679011a78815019192800de0801bef00081c8026080012500d430809a08234c10012b4800e0800b897f2c20803c080dc39005e18802a03f05c00520803853003c3080600800df3134af0800208023f30011bc80480801a89000e2c803a080b34500b928805ccd26d0006622a7c401da0810ccd005350802e,
  0x80d195000af4829a080028101dfb080e40a0d5a70000088010080673f01f3f880360818df100087c8002080232702da788016083982100018c80240ac89c005a0834bfd0001b0801e080199317e88484a61729a801080802681008ff8806a081e9c70009cc80240800623017664800e080098f005080800c080032b0c78f8808e0909289000054801e080006504de50815035faf000b60800503005a1481f808161a1001654801c08001d30574748026d8815000482d79000028be19d000300801525041af0802c080071301a548805808008f51f1b0880b0080065300d2f88078080013d01eb48801607db2c0012034cf8007808000971ae6988068025bc801fc030cf0022802f2e004d6080257300dd5480040801073024654800808013c3015224801c2aa40400684c3f84001e773c6800360808a49013d0c800401ba2c004415412c00520803139006a08800c5182200006080015d00b8ec800e,
  0x16d720006406b5680018080741b003af880200b7458000c0330b000520800de700a6d480e6080040f12aee0800a08001510c3204802408001bb26d6e4803c0804e1d03a6ec802620cf80000a080065b00705c80429a1f58000808022030128a8801c0801709001fe0814c8e863800be080060d99b7fc83f0050eec0030080454901d5bc8144355bfc01c80bb14c001e08002419eed88801e716904000c7db4dc0020c01fb40010080ba2b000174801a5490100022081d297001a6480680808ad100025c816008051250026f48128080097709b17c804e057f7000180806727001f60808208a6ae9000054802646415000840a226a1000008800c0818e1d000a1080420827bc003c08003cb0085fc80f410f6ec001414ece4004045518400a208000470f6ea0804408028bd001aa8802e08029a700da64800e02ef60006008333170000e080e2211434002c,
  0x809ac70002ec823446016c005231bc78005a08005930067ec80060ba798005aa94034004e02e7b80024180a80003602fcf400740812f4f000e2c8024022d44002a02cc30000a213da400840809e270052a48044d6528c019803b9fc006674665000280802875000de080060801a2d00833480482ac45c001208002f508003770130e1003c11a708000c08132a1000870800cb198b8005c9e128000061762f4003a02a60000f0080115f057ea081bc0807a27005298800c10000531bbb508006080086900db24800e0a1ca8000604e7b4005202f83800200813a410002d8805408025e10b8ed0800a0807c8b000a44800e080eedf00016080760de42c01446e35a406800807a6900b434804808001f3b93ee480dc080028101e74480981effbc00061d7908000c0800107daa610800a08cc1c00020c72f8000c,
  0x80006d0c6434800a0801c99019f3880320803f4100e2ac802a080120d003370803a0966bad000024800c080110500a68c800663d968009e13a794007c05673c00060803d6f0012d880025f936c00960800b9b5d1f88801201b5a40022084371b0000c080785ed070004e08001b7030174805a0fd9800068bd5e900036083f2330003c4803408024cb05292c805c0215a4028608001d3a1df18807a080049d022b8c857a070230000c57403800740800a63b364b0800a1e407400440803145008eb48064038afc001e083baa90001508042042c540128080026b0723948016080040f0cefd080140924880078083aeb500006880120875dd50000dc800a081fdf9000b408020080f72d00020080580800295497eb0805a0e9cdc004a080550d0095188058058248002608025f9080e948072080086900bed880a608009ad00ae24801402ffbc008a08019450009a080960405bc0348,
  0x806157000b3480a2080110b007068801e0808cb100294c802608014cb011ec080426a4fd4000c080cb290089bc8004023214005a0f23580008080079d51737880280800d4f04ad1880480829d350000a8801e0802f8102cf3480420800095080015d2b969902ee08001df0078b4847608033a30075b0810c3417780008080a67300bb488022254844000c0ce88c00262daa6000b2080010d00e1b480f22f0c68008208005db01f074802a080002f23310080140a1638004002cfe8000609408c3000024800e08598ed0000d080060d06e4002e2540b8007a081224d00434c800c019bec001808034a5007bc4805402081c0042082487d0010608004ce9ef8002a060f24001408553ff00031c80a80800097080023308a61d002a080046300437880f6080066580938c801c1397c4007408485c00e20800029080038f0a804901d0100020b0124e8844ad082a4018406bbd4001219c7b80086,
  0x10744c004008039bb01fa948006548dd800480800b578b3c38803c0b90a000080805855000dd0803c4e933800ac08006851a2980803e3772f40010081ecaf0002f48002021020001c0800035080017f062839044c35e3d0000a0a5b52100000c80fc0d62cc00b6d5af18004c05700001620822da500009c804808269f9000c9c802c445aec00a09f6d44000208003d701fdb0800406cf780008309f380046731ebc00020802683013eb88036a860f400060800edb00dd50804c0833947000708804e029304000e022ea00028137fd000320801b31093e0c82100802c81009de48604080013d0492b4800e0800305005c78801206baec001269b36000480800f29003fd0802808000c1addd8080661060ec0024d92d44004806fb4c00260804193010f9080340801271010ea880980801733003028804c080b08d0001e080185ad7d00012,
  0x938c8500001c800c969eec008208029bf00064880c8080114722f9d8804e0805dfd013684811e02bbc000248daa5800e008006a30108e880700804b0b00520880b60800a9f00c1b481021945d803880aa80800a82216280042080dbf70006fc80506db40c000408005090951fc802608009e31d56f0800409d924300001880c60f098400026f0a58006408004d58ebc90c0326edb5400060807d7500eec080b2d4f82c003815f10c004c1b7344032c081fd3f0015ac800c01e1dc003c0c7e44005e080b54b0020708056073ff4005a08000e3042df0800a08053ff00423c803608000a308000bf0227d1000e561784000a08018a7073fe080440219f8009a3c440400c6080122b0fc348801a080094971b39c807e32a6f801c008804770000488116074054002a0801ea10975f88174080564b020a40834e08007b54c44ec816008001f703501c80320811539004f008006,
  0x2a8868000c08000a708007e101ba810048080796701629081be08011ab003a9480c006836c00700800dab2bf26c807e07aad8010e181d9400d498fabc046c080085d001a6480240806caf00d974800608c9280018bf0ef8001a088bfbb0000ac805408013eb03112c80167d3430003c3374580020123da8000c081b7ed0002e0802e0800ad94bfec480320800c9d01aea0805e4c3af4001402c48c01da08065c500045881c2084ba7500004c80660807db70012e8800a08f8e4b00003c802c1239d400300800b6f011adc801c080070900d76481a404d81400c030d2b4018c080affd00312c8038080a943004da480d60800e8f0be33883060293dc009e080033b08005a70081b10022080d991000c3c80140488bc002e08008a500a66880083a1ba8000a0a8504008c073324001e365f50002808066b9000ba080d8080489702b5f080e00801471038890800c08191cb000118802a,
  0x1f72b40300080026508002cf007b4501140801d7b028ad4802e2e941000b40243d80014186280003405bc08003c0383a0006004dd60003808003c717d850805e01d964007208000a7027750801e54156c004408000970c8ce4803c0800137080025700f26d002208024d90008d08024074838003008016f902dd38800204db34000c0805e2d00377c803072c2fc000a08002774a4b8882060bb58b300000481260be040002408005b30c3bc8821c0277c000d80800e7122bc508432304e940046022da0001a0801bef027dc4801008007cf15947480324b7e68000a080100308ddec8014081ce8900017c80360c7fc0000a080136700234c80740807079017764801c26213400061f6200001e081e0a9001584802c0458d4000408015971f650c807e08009250117a8807e5e42ec006c130c14000c08001e7016b54803039b2d4002a080534b0011888018,
  0x23de8002a08abdcd00005c80280482f4000251b95001e42d16c800720756cc003c08f6ac0012080009704d32880140801cb710c52080960800241012d7c80280802ea502439c80200801a7d0011d48034384f9c003808000d343ef04815467922400660802f11008e3880140803bb901f0d0801c3204d8049408004d54fa5f0830c031978003a080006708000a308640d0044080b0bf0013e4801e023800007e0ca71400062ec6d8003a085b1bd0001448006080052702bab88030080024b0800337034279008001ec08015c0800a9f0097a0800a82e95400060802abb0105c08024715ae8005a6fa644002c352eac002e0773d00036cb1ffc00240800df30283d4804e56214000320800abd00f094804608002e7020f7080240712080068082dc790008c881ec08361e7000460825203002c002208078ad000fa8801e08113db0006e4809c0803325007ca48038,
  0x80cd3d002fdc805a081ab4b000198800e08003b9042a6c8064209a9c000c02bb24009624f090006810ed40034652f08c01e808009ad005bf4808e4c2258000c0800c250d6e308026080fe09000cdc802a07db10002408004c701af1880941228e0000e08b3ecd00001c802e445a58005002a26800340800821b34660803c080a7fb002aa880d408006c500610083340520380024086306b00021080020bd664002a08004a30d50f8801608000c738dc9c801402258c002847a0e4001a080014b07ce20800408008f900a038803234dbfc009626b16800726e9674004007497c003e0a7668004609ea06d00000c80360250b0002c5164d801a40801c81007970802a4c3a0c029a847f8801e4080008b06fe40800608013af0c28bc800808002e3005f44800608207a9000db880040800b1504fc5080a2cdf6a400966406e00014,
  0x82449f00068480440800b9b0728d48028084624000c08000ef080085f0162b500120801867000df8805008e8f1500003883400f6a38058205c3ac001a1469f0001846d6200006161f5c0016080ba55006fd880c8074168004201cd84004018b13c0030abef64000801d8dc000c7098c40028081605700189c801e08000b58c820080180801ab9001dd080240800551009ee8802a093e67700000c804208002f953e3b0802c0960f80078151628002a0806f7900d3948012776bf0001c08000d30700f8802cb68c6000100800a930e6640800e080035500a91c80966dce98082e13addc00484e864400300bde287000004803408046270025bc800c0a5d74004e0636f000683c6bc00064080017b073368801e080008906528c805608000f12d67708054021658001c080042d19f770801496344800420be302f00000480460bd5580006,
  0x8002870e68988072085186900009c80540806e750071c4802c08015170025848006c83af800160800047343cbc801e0858e610000f0803c379308002a080051500d1dc803e0834a890001a8801232adc4001008001df00abe48068080042d4890ac806caf87dc00340847209000324802608001cf1e84088046088f08700003c808c08055c9001b1c805a9cc2f00030d99b1003de04975c0016080114722a538818e0839a1f00023c8360081397b00022480a60800dbd7550a0800208429c000401d0ac000826136400346cefc4003087ebec000209eaacf000008805e08005f38dec4c80181da5940024188c7c001e080161b002ef88038571d78006a6a7e440030080009502052c8032080010101ab00802e086fe53000024800e2cc0d8001e08099af0022dc800c080a8c10002e4801c01dc34000c2da44c0072cc9900010808a3c5b000030804a080266f00370c8070,
  0xa24350000c08001a30624a881260ca734000608018eb03bc4080f885643000420801c4b034b04803c08000bf080010101cb45002e08019b1030d6881b20ca294018008048b90008cc8250080674500155480fe0800851045ba880120800d2100329c800c080b345000304809c08027a709ccac80d028dacc0024080475100108c803802b264014e422e50002c080049300d3a8807c0802ac5084b408020080243d00b600802206476400e6038bf0002e080007108001190422f5004e167fb80002080022d02493480720478f000a602cdfc014009e41400820bea40001a08051b9007e2c80a029322c00860800a63036bc0801c3269b80006980de40036077f700026025bac004eabea38001608038dd0684848014ccc07c010810000536b208484cc08002dd5e3c1481e82ec73c002246e318002c1000035be84c0800a218904000208007f70020f880a0,
  0x867a630000888030080549d000b18802808000831090c8801208000710261fc801e1e0048006ea1b0dc009c0817d97001a1482d4080031300b88c80020801ee3001b588004d3f9e0006208000b301b89c8046865110001a08001c108001fd016655001e3712a003cc040fd802fa21d3b40010141a1400421000047d24590801e08017331c45a4801e0800347038088801806361800020806a070011bc800a0f1d100014031678006408008bf7a1480802008000c7014d4080349bf2c800b40b46f000361ed6a40018429984001a0800eef0301a080100800fa700138080120a1a88f00000c800c0c64a4001274cb20003201a3b400280a77e4003e942770009a08037f7015a1480a4084f6e500004c80280886d4700008480080fcf9400160c32b800060801567215c348006788af0004e080e1770009fc80060802e0300eaa880248113e00018,
  0x8011c5003bac807482112c0252147b900312080dded00410c8142080d4e10035e8807a0e7a64000a080bdcd000240806608000e50b84dc8012080310902f1f080143d0c18001e08002bd08003d700649500600806dc300ae64800408004c1c923ac80c0080010100f81c80545de154003208024290b5808802808e1280078026e6801aa0800623051174808602982800040805abb008c7080422f97e400540800a9f85a1cc8026080826f012bd881da0bd70f3000004808808002a50cd9748026080cab5003938820e3035ac02fc22951c00401815fc002608000b301ec5880360801bd900716c8022585c1800381a2028003001f5080094080122b0259e0801208060ad004b848020100004f080009d031ccd001c0804337001164800c0814e75000d5c8080080556301594c82820812bad000f2882080800d2d4f88288014085230d0000508016021c6c00061ff908006608721c004a12d3b80030,
  0x800e5900241080a80802da902b40080d00800071052da0815e08002bd08fcb481da083ebd5000170820808000d308001014e8e21002cd93e28001017b3c8008a01a6ac006e914c08000a0869cf700002480b61027d8002208002651976f4803801c2ac012a0800c5b211b90812c10b2e8000c082b9510004808014084428009c2067a000c0031460008a9d682c000431bda4003608014e300ece8800e7c861c004608016d3001b908006146ba400180800773012c2480020802b6f024890804c080042500e538814c0804c7f022a0081320829f1b000c7480a0441c0c0068019c24021c08013ed049b7c825e080025708002b301710900460801fe700231c800c01dde400aa0817eaf000460818a080226700b7b4808c229bf40046391128002c7b93b0004619dd240036080095901b768800808116c30002a8800a080023905f58c800c080018d080046901e06d0002081ad3b00072880ee,
  0x45d5c002c080361100997c801c232224000c0800265006894804208021b3001488800e2bea4c00060806a6900068080400800a9900e40081020800f0d01917c80140800eef085a5c826218c630001208004fd01218c800e0800c5f0013d080280801efd001f80818806461000d803304000d00800be10281a080241aa9d8002c08001f3010d808088086621100003080ae092c940066085e96900007880900801381046cc883740805d650034c0802a023c44000c0c34b4001c0318e4002c7bcc1400043a0c4400021b4298001c08005d503b700801a05a044000a080db670005b8802c08001190a4720806608010850e95fc802808009430c6f0c8002080e717002a40813c0889680056080026b01b33480100810f190041dc80d20ebcf800c2afcdbc002e01d8f8000e06176c009a080030100a818801a08001cd2be67c80180c59d400360813a810001588084,
  0xbba678002208025cf09de9c822a080908b0003d08138080020b05e1c082402146c0000c0804897003068802e08022250bc874802a080017f753708800c08002e304bea08060220aa0000201a8240064080019913806c80480805d47000c54802409267f300000c80140802c350005848010100bfcf0002c480c609372b5000018800608000671b7a94819a26807801cc080035b55afd080020808dd3000f8c80360baa600004080022d051eb8802c080017f024700817a29c764000a08004c7005a78803608022f7000e1c803cafa31c00060818901000168802a6e23ec0084080f35900417c8074052abc000a0f87f0007208b67400600801a3f066c24806209458800c401ac4002c00646c0003655dfbc003467cc8c00060d6ce0002043b4a00030080b5bb00014082f87b3f90005c09e6a8037c0868b97000060801e0800d21001a4c810406d67c0004,
  0xcf2f40080d6171c00040800c8902738480aa027800008a034c6c0256248c40009e0802afb0b24b480e80805e750062348200029e34019c0809a25001e9c81d02b544c00840800301a373d4800412210c0026080010d08004cf014301003008003b300a5a0801c0197e800363ecc94001e0806ff7000240804808006530335d0803c0801b23135f1880740802a4f06d3d080640804553000528800e082a80b0004648024080be8b007fe480760801e1700c168807a0806e0300076c80d0857bbc010a0aacf0001ca3f0c80104080051b0252d08114080496d0003b8813208017b9000ae482268c4b88004a03ca0400343a32fc00b608002c506625083460817419001f2c803c08039a7056f04806c499c8c000201f45000340802ba5016f388006467b2c001808722ad00005480300c1d7c008c08fbc4003608035330313e88018080009508001a501a58900101b673800c8,
  0x80056506aefc80020800b290dc780802208002770e091c8014035c9c053808000b5465834801208007270b9b80801808002a529d8708080130510009a083b7a70001bc82b208f67e500001880568f7dfc0046531d80000c1399c80024019ce0000e7db13c005a080135702efd080880800e874eedc0800218847c00dc0801ad5002094801208155fb0002a0800220de74003647f330009aa7f9c4001e0801d3f000d80804a0806ccb0004ac800608023830211a080a008007cd1351e080500839be7000700805a0456c4007005319c04760800bb71431808064080473501873880380d3a380028191aa80216224a3c01e8c96c4c000c08007bb0097ac803a08002830ed7b080360444cc002c094548900001c800608001eb01dd20808248648c0008085c54000c27b8e4006002de740004080191b009d74802408003df455b8c808008018a701a56c8004,
  0x80024b02e42080485d0490014e080311901d5d480240801ca3000bac800609d6200014080009701d2b88066328aa4004e0a7350009a04889400a810000430c486c81469e7e0002320802b130008ac80e002609c013c0800de70077c480b6086bc75000038808e0a1814001a084e0f1000118803608033ad0028fc80041d0d0c0042080383300ecd080b46852a8000e080de4d000c7c81c208001cd0137f880160803871001194800ccf686400a201d160009e38582c0064379e240128758d0400163c3de000fe0b9838d000004825e07848800ea080041b02cce4820403c424005e9ff3f0003c08004b1004a28802608070ed013b5c80460800287019800802408000df0fec8880840800f07053250820a080493d0014ac802008006a122d4dc8022080a26b0007c8800e08006a3007844805a118bf8006408004fd01bd80806e121cac000a03c9900006,
  0x80854b00064c8012080006b08003710397d9000a7ac1b4003c082d6fb0001a481520801e2508d71880180800151014738803c0801ff3048100801008006f70343e0819e08001c9008844830e0800455013f488010081a94d0008e8803c08001510e30d080980800f5b0016c080d80de070006aa6065c003013b3e4001437b944004c092454d000024800e08123d9000800801e4821ec000a0800851284df08044081d203001298834c50b110001a0801433006e14801e0802c5900686080480805beb0008f080660801fe1000a1c806a060bd0001e0800071116d548036b22c48002408029d7002d0080200a8dc0001c0801da70027d8809e8c7d8400045a785401b83c0cac00b40cef8c02a4080016f080035b043255003e33f838005a08035a100049c80b808137d500222c803008322810006248006082f080036082ce450002f4809808003f157af6480240806b590005b4805e0800e17006f48803c08004257359008170,
  0x3105c40058080b6590002ac80064297e000ec0811ba5002c388054070520003c391d78000a1000035080006b29a025001208031ff002b5080c8080016104e9208016164f64004a080098900d9a08004081497d0004f8859c080d5ef0020608028081ed13000270802008001330730f0800a0800067078a148054080a0b5000fcc800810a15c00300800025080092f063d9501a8080204d002ebc8272081a05f0009b0801608058f9006534802407a73c0050080902500412480240c81ac001c06425400262d4330001e081fa690000dc801e0802273002378801c08005150052e0801ead951400680802501000824801e08000b302e7f88028074a48000c19f4700224343f5802f82bb73800445b74d0000a5cabac002a10e6d80066080684d00039c80180a2aa0500000c804a5d0c5801840ca710006c080147100ae48816a0733fc00301051b4003c03bffc0018,
  0x80015b133ba080dc0800883372bb880f808000fb08002590da04900b2080007104ebdc800e2247380034aa9df0010808150df0009c08020080050b07ee0080ac0806a3d00760881b8a76a380322080e6c500024c806e0fd9e8001c080080537d82080020b11cc002e0801ae3004380801e0800655022b3c80a4081097f00034c80282086d4001e08004e1541350806e080215f001394802e08002cf082ed8806819814800540807aa10002c0802a0705bc005426824400460baf4800a4080254f00b5308156189b9c010206ed4000520801a23073e9c8062ae6e98004642b70c00200626ec0016080102100372080b40e1dc80066b1495c009c080ae9b00c3b481c208060e900c9908116023aec008409d8bfd000014810e2be76000b808020ff015f30804e08000bf01308c80123c2a3000262c227c00240639a4000a08031d500145880300fb5080026,
  0x800c913b2134800e08032e9001598801008538f10002b880240801d9f0378f080083af6a00228080adff00269085c8082a451000180806294e0ac002e080bb4f0049e080ae080699700042c801208000290f10e0c01e14c454003e17f0a8002e0800af10864e480180802a5f017e2c802608479d1000050802208043cf00186c800655e60000a4080006d0379a88036089912b00005c802a095344b00002880a85107a800106fedd8009008cf6f100001880360800af337575c801a0fdfb800180b1ff61000008807608112e50014dc8008080912700205c8214080026500812480020803d970016f0808e08110e100059481680811c1700023480d802871c034a055ac0003063fa60004e0714c40016080016704f998808c082139d0005008058080685700993080900801615090d508062080034770330c816621852000180861a0f0001b08002050a340024a00c94001c3553ec0074087593500002c8012,
  0x84503500050c8048144ea4000a080004908003fb0571e101324c0cd400de081863d0000c080081814b0006c019ef8004217939c00120801069136ed080121372ac001e08b2e250000508018080280d06d460801c08001f701e5b880500806d310040a88094464e20006c0800b1bb8e0a8800e08064ab000644801e241130000a0f08940002a112680054080564d0099b0800a08000f10bfd6c801a0804efb000548800a08004b1134424808c3581d4007e0803e11009c40869c01de18001001ab9800385aa6e80100082d07f0001688018072af8001a080023b009074803028423c00a20800059080010f61e31100a80913c0f00002080180804177001ff0807067e870003c065c58004208000c1080011b318ef500c00800469006294802408156a70002ac80363fc0600060080142f0253e0800e08027b309b7f480420803dc1001780801e08004bd0073048004081674100036c801208016f7087bb88012,
  0xb19cc00b408058a900030c801e0457680008080007108000ef087809007e08018c10116cc8010080044500fb7c805c03d8d400485cbdd4011850f09400b0095a7e7000014801208070c7006af08348c1bbc000040f6f48054c08047290021608036080009d08003130a05e5000608005fb004ff880360807a1500059480268b0e70001c9d7fe80024144210001408001af1f2f28801008586ed000258803eb14f3c003a35b4e8006e08019970b5cac801c0aa634000c083bdb90003fc804808006fd002cac803e169780009603e32c0046b1dc68005414b320002a080017f16cf7480364ad36000540807a9f0199f8801a081b1490001ac808a046310000c035608003c08000c708000e30990e10012080095f00fc4c80420800b9304334882bc27e6400216043ca403500800737d0253c80225b5690000ec0be9c00060c75c800e205517c0020,
  0x3c68f4014008cad4028e05f13803c609f88400780812ea50004348046032d00007208004550086ac803e080413f006220801c1eb088003e08001eb00ae4c80220870efd000048801803367800060800517075d7480720800a21516348802c7423f000281ffb6000020802cad001e448094080634f000414800808008cb0184fc809a08264a100009080181356c0007e0567b400187047240006080025703e1188086080032b6f530c802a2076280004080007164ce6080a808000431273b081e80800047552f80801608005bf0280ec806ed68ec8008408035ef008090805a0805671000d1c807ea07bc0017e09809e900000c82300706f400340804f3f0005ac80720802f270386e880b4080bfad003810803202b9f400067daac0001c1eab48000c080008b080011b0f16b1000608001b702493c805a16ac100030081307f000ab0805008004493564d0804c0802ee7002268807e,
  0xb8fcb4042629ac70000a0802b310a50b4802c08c9e4d0000748006c3d6d8000a1ae5b4002a183c3000a8080044f08006830041a100aa6ff20c00460800053034080803c08013d5150c48805008035e70289d88034080011b0800209054901001a080009503746c80720242680010084a1d30000a8800665885400ae0506a000a20800257006c848026080016702dfd0807802432000222a44ac00b6080189b0576508046,
]

theorem S0 : RSFrame.seg 52065392000000 52065392997746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410455054004515554551454515515155555555555455554551455515555555555555555455550505545554555554554554515451554555151555455155514554555555554511555555555515555555515555554555555555555555555555555455554551555515555555551455555555554555555555555551555555555555555555555555455555555554555555554555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065391991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065392000000 52065393000000 52065392997746 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410455054004515554551454515515155555555555455554551455515555555555555555455550505545554555554554554515451554555151555455155514554555555554511555555555515555555515555554555555555555555555555555455554551555515555555551455555555554555555555555551555555555555555555555555455555555554555555554555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065392 * 1000000 ≤ n → n < 52065393 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065392000000 52065391991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065392 <= b) (hhi : b < 52065393) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065392 52065393 RSData.cov b hb hlo hhi
