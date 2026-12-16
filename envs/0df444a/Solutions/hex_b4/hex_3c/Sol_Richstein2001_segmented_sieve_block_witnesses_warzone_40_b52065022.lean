-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065022
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:22.288218+00:00
-- url     : https://prove2.me/submissions/e481ac95-0c52-4216-a51d-edd2e88691af

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065022. Every even n in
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
  0x8016e500159080200b6f500058080002f08001fd0e1001001e0804f63006edc804a087dd000d847518001a808104ad0059d0822a0830df100016c800a08014450298f880240810363000180806c75b508005015b518009c27437000f40800d3d0060d8800808149ef00255880840800c5f006ad083dc1eb658001e39ea54008c0b1a1c00480801ad714cd1c802ad4156000040808c800e043770800580820651000528805c08079cf01229082a608009eb001aa481720804e37002580803238c5fc001c080134308d5ac801e1e9348005c080136902d3708012081ac990000ac80460e58c00006080294700057c801a08002510e3800801282567400109140f4003004953c00380bf8fad0000048010081e4250000fc801408088eb001ad4804c8419bc001e08d810009e02e99400100800a3d050a9c800e08de299000068801602f454009e724f3015fc,
  0x8009a91dcdfc80f0064e8404f4080010d06a93c801c77e074000247e6b8001c08003fb03027080020801f39007a44800c038524001e08258950002188028030af8005a9a161c000c080073702d2ac800802414c00580800f25028e24805c0801337010fdc803a0800191080028106f81100300800053080010d20a8d10006b840640068028c04002e080222b002dd880080813c390002d8803c0800b23003370808e0800b2d0d1454800808023330039a480301aaaf4001c084f54001a080095f2b154880be1241dc015008016af08b9d480440802f7d000afc8372080026915d15082dc080017f0a44b8805a0335e4000a0806c910088b0802408002e3357e5880a408041150146c0802e0a0044000601b4c800721a079c00425a7c50008a234c0c00b68bdb10002807ea20001408003fbaa352882ca0d15dc009a0818017001f5080481c2ba000147cc67800c4,
  0x800aab5c19d0802a0800653052a8c80886d67c4019208050710171d8803246d58400460800f07009498800c1be2e000f20800869066e84801202883800127b640c0048079a3c007e08001b765fac880780c9f08004c409fe000da29d4f4003a2013180036d26a8c001808024b50280ec803e01f2200016183ccc0218026bac035e080384b006018800e08039ef0140e4800a3570d80252100004f080005903ef4d02220abff0001206d35c002a080fe4100010880264d02540076103ec0003c080090708f4a8800e0be5a400120807a6500eb88806c115030003c080073700935880040800061080017b037711002c08009350f7838802e0800565005a2480180800a210707f4812608005cb07c2008020088992d00004080462b9524006e83346802e875ea88001608808250000b4806c08039b3008064804a0811a550001f0808e09e24400e4,
  0x96ef73000018808c096ebfb00001080a668130c00cc08cc9fb0000848012080050b0692e88044081a05f00046080ac1a458800020b8290f000004802208002b30161408002087a1b900008c801e08011d100410080340384a800da080368b03dd9c80dc0800373016314828e0800049080016103d651026c044998001c219900000808029a1001270804e08190fd000ae48028080015102bbb4800e0800d79002cc88052080552b000594804a08006f748bd70802443ebd800ae137474000a08014d5025488800c025da0000e0813f55002f848040080174100177c801a08023950f80f081721aa6240030080963b00162c80620804a3903464880fa7a2e84024202e2b000240bf528002202fd6c00861588e8001c044340015601d5d404160af3b8002a7702f4001c08001af0aa9ac800208001eb080043f0201e9002a1b4ec400160802ea30006d8809c080048b261ba0819eb3895c001a,
  0x803037017034809e08dc4002caa45d7401a461d41c0034080033709663c808a0824c53000108803c081070b000bd0803c080032b00b2f880d21ca8d40080080138100c6d4800c0800c2518ebe481561ae570003c2ff4080018080016f02880880047c24e0000c0a990800720800d69012d8c800e3c97580010295ff8002a184c14008a080031d08006a30098410018080037329871080020d55a4001c07674c001208016190469b0809016df700006034a9400c80801f670195dc80ac0800fef00168c835c0807b5501689482a415990c01d00824ac9000254801c08001cd00e4848002077bc00012080689f00085c8022068ec800180881197000138800208000530c6e44800a07e090002a03a20c00ce0813c970001a08070080027703bc40806608260ad0000cc808c08083ff0026e48024c13a6c001006d2e400300801a4d0021548014038d2c0232,
  0x80d3870018c0810412975800b408003d108004cd010331047a13487c0064080a6730010a4800c131fc400660800f6700f81080186249000020080011b46fdc0802a0800dab0760cc802e08009ad0064b0802a09c8c40026080008bc39070805208003fd5197bc804a2d3ec8006a0d2ce4004a08002bd04ccf080dc08009eb49f668803808ee68001608005bf11265c80088620f400c65b6820000a460cd4034e0896c0100003080ce0807cf7000334803a055ce0002a0800be1022f7480360800097026b20800808027b901cf108058070da0010e1800007295284806e04f67802267a06340098080296f000d3c801e0800f07660190802402d65800be08045af010704805a01fff8003c08002f91ba5008014080135703b068800a047b2c00200852ba300017c801804523c009008000710b2ef480360be0e8007608d75c007a0ed8480046080001f17dccc8030,
  0x8c7c3700005c80ba63c8980150080033b0727b8819221d1fc000a08003df02caf0804e01ca3401100814a290024ec804e04daf8001c072b4000420800ac12e056c8008082aae50004fc80940d42ec0030028d0400020cc1a000462c121c003c95b71c000c0bd59401fa324d10028c080041b029748805a080c3250003fc806c19dc4c002c7d668c006cae1b7c00b8080181302115c807803ea3c000e08099950004408028080090702c550802c04f018010283048c0016080a5a300031880082fdb18010e0341840310060cb400260800335034090802847640000080800c9d0018b0800c41a0b800b20801505000b7c800e08795650000388058083d0850000d880da0807c1b00f7e48082080186709e25080120802597007fec811c08aac7700002c81f208000c13d65d0801c66d3380042a12434004406743c0016,
  0x8e475b000018802c080224f068270800408006c50ee218804e08005811b95f4800812fdb4000c0800acf00fc94805a06649000580800e4b034d408002080016f03b86c80480ef47c0024080df550002a4801e1adb180054a6c8800010080080501b1e08056085394500011c802423b3c40004d673640026080410900ac48800c0814539000100801008063e9023be0804a0800955001c6480724c665800ea08040450077fc822e0800c31005b18801c080c905006f00800277086c003a08072a30082f880600a501800a4892780000605104c009408ab1750000cc803e0803f9100871080b4055768007c0802405018a50809813c04000f40885ae70000d880ce08016eb001bbc823402458400362d9458004c0800b47054c3080860800e87002744800408012fd01350c804201ac880002080084100733c80820800ad903237080680804bcb0050208058023fd000c0080629f0015f0804a,
  0x26f00c003608002a106dbe8800a0d4c7c0072422a600060022860000801cc700052080004736732c803608000fb0ae3c08066081a7f5000ce480020ad690000c080019108003cb038a09005407a3b0006a0800dcd0722948014963ed4003608001610122d8800c057e900018062680003c071d880046080082111ef7480262872f000103d7c10009c08013bb00fdf882240801c2b001150804608002390253a4802a08018c7000b1080a8080016f08003fd00fae101ca083bb6d00026c82c46e94bc001608003a9041d4880140800f4d0031108076104904001a080446f0374f0800a080071f1648a480500501bc009608074e7001690802e08100b5003e94806c080be2100705c804a080017f08001e700a0e9002402c1e00004040c38009875cb48001e0801105006fac809a080004708000ef0a2ca9006625803c00a8053a9c0354088afa100012c805c0ba13f5000004850808007bb009f9c8072,
  0x80e8a50005ac81c21528b0001408007e1200218802e117d5c020c0804f3f00608c812aae3a80000808008ad1deb5080ac1ca958005008001370dfe0880280803b210018d88078080120d2bda188036026bbc010a080aec50009888078dad9c80016080076104283480444d5e04001c0800ad900de0c805008b18ab00001c801e0e5900004008003f13aed80823002e1e00468080148d15ea5080160800c0b08bb54802a05c7f0000808000bf016c40808208003470140f4810e40faa000600800bcf0022e0802a0801ec7002d3c80080800d2b071af480280804e790003cc8002027448009a080592101220480360801b47001b188140080135d204868802e080052771c304804a0c17d80070080044f003a98809027730800c602c0dc002633cd40004e02080c00f4664794003cc947dc0002080035502d4c08018080199301db9080de0800161022394803a08005d51430a084ee,
  0x78762c000e08000e9012d7080180800f17181ea0800a080217d0042b4802a72df9800140e92d001c01dab10008a6a69a404a00800e350388fc81360b5530009008030550642f0800e080a24d00128c8012080067f312d10801808001991dd9808064782ec8002c08005030423a0805203aaac0020430c9400ac34fb54008c080133700159480ea080035508003a900b489000a01ceb4007808005db06224480360801de1022ea88008089a9af000028803c025940020a0fa004005208006853e76a8811408000e50cc42080d4081bf130004788352092b74005a0800edb0b4c608002080f4090035bc80360552b0000a1000029af1244801408036e900268c804c0811c17003fb4809c02745c000e080010f1642a880b2080016f1ffe84809c08001b701dae4801a093de8003004f778001008049e1004e7880420800dd5335ba48074080015b0414ec8054afbd0c009605760801a2,
  0x8f5c74017a080002b0728e88074080193300584080100806839016e6080382ef09000c0080f2ef00013080481f5160004c38731801440800d03004f8080380800a39002ad080120c3224000404bd8c00145320e40024080e0f3000494806002d16c0018080013708001bb00c17d00a6080486d01ac2880800800fa13f53c8801e461f14002803e28c0042080341b002b68804a07c5a4002a21f44000ae0c322c007ec316780018512f0800160835b0d0000b4802c0231c4007c08002810800469016c45002c154a2c001008008836a578c803e026a9800900620180078236ff805ce0d08cc004e08002ab080a0080c841e63000e8080bb4b0001e0815e041dac0004080eec100264c806241f49800460fa77c000801e60400300f8144006008014cb0046fc80c602a3d000280cc180000c1c9e48001e,
  0x2c1b4004ed71060002c50f1980204ae60400294080047f38b8e8800c08000951c7780800a080027708008330084e500720802225000eb8801208038ff0023ac803808557c004036fb94000c0951f3100000c80f6080138b01a4f0803c034f080012080049d36042c80065800f800120801d75009d1480780c55a4002608000f1080028d00f3e9003641b60c00100787bc007a040c78000a375dbc0372170af000184a36400098096cd00082081784900281480a40837f9300028480b408066f50098b482b2af4f9800900804c0d002b5880e8071688001803bef80024080035fd845f080541d6e08004276c26c0014080955f00bcd48004243a44005a080006508000d340aa010074080a5a700aa7880160804445006f3c802608fde0001242c964002a08004eb10aab88084966ee0005208125150002dc820402e46400e408019790109bc81c8,
  0x8a3cb700001880780800eb10766f8814c192fe00364123be80012a5468c000808012af003b0c805208005030ce040801402087800040896175000030801a7046440046080015b080040900cf31003e0c5eebb00000480761a0658014a080124102619c8396bc6e08003604853400380274b400360804c99000620801209fa8c1000014803605ce1000182a0fa00028085a44b00003080ae88d0f40050ab301c004e0806037002c38801857ec68007802d9e8025c37482001ce046f14008008012970113bc800c0803bff015d24801e84d4b0000405c4480042080016708001750614f5002a065a30001408017a50ade78804e08040a90003d4801208269ed0007e8801008000b308001eb02b2a9001a1830bc005416bed4007e28163000349e3da8001a08790b700002c8054080006508003ad106805011e0800bf50b5bf0807a080615500d80480e40c4d14019c,
  0x3fa4c002e08000f100ee38804a80dafc000a081adeb00015080141f08f8000601a80400764b5fd000081946000040035880001a60d024001e080095f2207908028b7354000184dfc70001e080357d00096c80260801ee300e5a8802e08093ef0098ac80ba481488001a02095400400803d9105f16c8104d94ac4012010aa6405880314a402ee94faf00064125f2800060711540006047e50002c1ee19800220800a850146dc80180848923000054802a04995000060807027000744804a0802cad008290800408019cf001ae8800e0809b5900f634803a5500c8006c0800fa10123c0800c080040700ccd880cc0800e59021990806240aabc006008018fd02b894800a080a8d70016c8800208011590b6594800a08361a30001e0801e0800eef0047f4801e08002232cf358801224303c0054080281f0ec3f4804e080001f080002b0b6d01000c,
  0x859c2300018c80ba0802717002220806808008ef001e10821c1ec178000c0800b0306658080165910cc001a0972ac500002080be119814000c02f634001808013570078cc8008d8ab04003a316cf8001e129c9c015608023a701b81085e4080281b0101a88046d8a464006808001d3080022d00c4ad00040800b6f00ff84801a026950001001d3d0001808042dd0009c080240805d7900ecb8804408052810008f080164560b4006208002cf007480800401a1780182080293f0190948024161254007229d4d8004c080462700135080621a94bc002e08098830002108002bafc5c001c1b126c002a746d00000e1e69d4006408017f30118ec807e0709e000260b9e5c90000048082080229d0020108018080118d000f60815e0b0f740346080f5510016f883001bd69800b4613c5000060800a63047154801a0802e25000f5080540836d800ea,
  0x3927c030c079014004a09b30800060cfd6c00880805315007d648062c9d4c8003c0800a496ee8b080460ffaec000c080570b0008ac807808023f3008034801208008ad11b99880540800c6d0014d0808a09324c00b603e510000c080201d00fe08801c12ab00004e0800e2f0285b480a4b7efd400582cf2740008080015b17546c80040447e4009202b1b0006672f8b4002a08002230b7c7080180c466000966d0a6c039a08000710697808018080022d01ca10801e083648b0003cc80ec0820b9700060481545537dc013a2b9460003c08b224f0000388054080006b0800649027d010052d83aec0008cb821400400800095125a6c806e1ee39000a808001678faf20805a08165c70000dc806cd99204000c01bb0c00120237e800a602c2740030127efc00602dccb4001e114b700066080157d04ef0c80a8,
  0x2793a4001c080672700624c800209bed800180809e470090c8818009c33e100000881e404a85000080889a0001c0802ba3000a98800e07dee4013c022be40090081b2ed00014482ee080103d01b01881ac080132719fb4080220800df30b0f4c8042134688002008006550024e8801203974c00ac080085f02f91c800c03eacc003c099e32300000c807808069b501c1dc80181dbe0c004208016150cf6788032046d7400100a5f3c0098b03f4400480807589016b64801869931400fc08242b900035c81c20801b8315f6f883240eba3002ac3915c800420d3ebc005e08002090b9d1880ae46c8fc000c080164f237b7c800e796d080010054b58006e080028d006724800408048a10006b4805408094c300180c8084080102b188a54800803a63c000c08314c300004c80240800b470c027480120802dc5001b208064844bd800a208865130000b48090,
  0x800515062c64801e025e90001808009d902a000807437ef38005e080006108003f5065bd5412c081809b0020348008080300100ef6c802e024e5800388543d8009c0b8d30003618d96c00360f46180108080d187000188801c0800a61017610801e0800905a2b7b4802608f86d7000058802a0831a4b000064800c030a54001608000e9740010801a08005ad003bec80a2022658001c080023303840080260801ead002e3c806a080004904566080181382d000a4212dc8003c0807d3f000b30801608002f92e7bd48026033098012c0659200196079f44000c0362f4003608015430131708774080438d03709880300801b2f15b7d8800c0800871002a90802002a5b000120cc0d4000c0835d1f00005c802e04d7d8001410f6d0014453957800040802531006d808042080016703dca4800e2eeb2000520807e79000b048032081ccd90006b880344f5b700026,
  0x80049d0127f0800a080002f66f06c80260801c990404b080060198a4004208002770bd38080040c5a4800cca0d6a000020800241665b848012186068000608079af016334801040d10c0032099a4800666239d4003408001f3080052f00e2ed000e0800b47465a1880180802a1d033638803c0804a0f005650806c080016f5ad77880dcc51de000c80811ed90016d0807808006c5003f20804008d8043000060805004f30000d213114c027c08008334b2ddc82620800d1f14dde0800e02272400120815cd70009208064039d0800083ce0d800e408005150041c080162188ec00369eb578006808044ab000bc8803c08015bb002660800403be680030116c280036066b94009008065c50028bc8024080170900ea3c803c1000043130c14803c080365300192c8074080017508002c5033a7d002a083c491000068809c5462c000b86f32d002fa0800fd100eafc81460800dd30012708172,
  0x73464000e080284900a918805e50787c00142000b400be080052f05f148804204cf8c02c00807a7d0004e4803c08016e1000b0c803a08001a30a4628800c082da930007e08056080d5c700082c80dc0806b750005348140084d58100014c838e2254e00084083ffa100025880c208013f3001474802e02965800080b7cf8001e2b142c0048020ef40040080115f0eae648012507d9800c69bfeec000e1b30b000600db29000ae0b64dc0114080c20500440c80ea0276e8002254c8dc003e080012508003010230790004d5c9f0006808007c30afd608078038690000408001f7080028300a2d9001e1b0174001208024190250f8806c6fc99000c208a8d7500007c801c0805b1f00459c81440803a790003cc84fe080003b32e410834808000f10190208012393924003e278240002808068e10005708014081a50f000e78802408000c5080024b05a101000a08004c109b784803e,
  0x468fd0007e0d576402f8080634100945c82060800d8101b128813608022f705b6ec80240801525038c048014080085d115a54803608016ed05de50802e5cccdc00320cd990002e56b2240080080099b00a4cc814e027978006c08018d9001a40802008b76cb000080807e0801cb501bcac8010080b8b70011f480300803cf701503c8012080021d00a3208086084547b0000ec8078cc502c009c8405e401ae08000e31d925080cc2ac9d8003cace6c0002c7cb9c8002808098bf008fb8803808023a70006c880c608184c30010e481ea089658025a1e98ec0088080009d0b8d1c80440810b830002b482aa08011a7002058800e0841f570000ac804208045d9029608801808233d5000248804008dc7a70000188006080a05b00606c804a01deb80060080017f042b4880d640dff40014080a0b7009314804801acfc001c29538c004a10ef88002e080b03f0042fc800e11ebb00016,
  0x802ccb0036f882b6080694f0022bc80180800905768024801a08d8cb5000058801e0811f2d001864803410d48400320244f0003a080074f2212ec800e972dc0013c08000a70800463024a0900186e4b88003c08137c50002a08026402464005a0249a000640802a73000ca880180800239215148801890d488008c63d660003c9be568005a1053bc015a081c4bf000900804e08025cd109d1c802608342770004d8808a03242c0622080a1ab00234080200aa78000160802a9d000d8c8008584d64009008069b300c89c8118112974001a0802c170008c080ca0808e91006d8c800c28a5ec00440800aed0ba07480286ee5b4008a08000fb01b6488008038848002e84432c00240802ba501a9dc80300aa0ac00921590700042080129700251c81541b7704007a085077d0000d0808a04199c006c0535cc00ac1ad3e400e4080074b0079bc801a,
  0x80003b7c1a6080c80801b65005e30801008093d7002790803cb31678006c0801367001f208026080366b0045ec801ea46c08003001ae8800540806737000610804c080007f0800161026b09003cb65380012e08000c701769c82f20800283d9b24080322851340060080387d0010cc8040080092f00662480cc08018d70044c480900802659002ff480a208007e1021d208032080513501da1c8024083715d00026c80906fa4cc006c08551dd00003482f837c2fc00aa0800eb700c398804c33d8600050081f585001880809a0803f0b02ff7c80960800fef001320801408214cf0001588012080807700053c80b2080024b00d1d08114081603300037880e60801e4d0041e48040080467b00723c80aa091f64700003880180542c8001043bf78005c080486d000aa0808208006fb135204803e08c722f00002080480800a9f03d5b0801008000e566459080c812caa000220804ec1000534803211ff48000688fd9c009407cf1402ae,
  0x100001f21321c813405157401d81b677400320a49d7b00000880280805fd502863880180807e730001c8805413f50000801acc0001720d6efc001808389b30003e4808a080015b07b6a88074080599f0010d0809c08004fd0135b880b427f4f0001c250a88004801990800440801795089f008024686108000623758c00dc082502d0002f4806c082d47b00006c80a208000492097d8802408225050002d08002080017508004a9009a55002e080017b04b030801e0801445141744810a051ce001ae4aa24c0008080af7f007e9480120a0eb000040e338800ae0808ba9001134807a08024cd004c18810e0b06e40316080006d2adb9081a61bca6c002429e46c0046679b30001e026f1c00540800e7d00dc2c8056080121f017000802813b930000608000e30f6d2c803c080fef3004d4c806825e21400340543e401161030b800b8080dcf9000138809c,
  0x2417b801107b1a68001e0aa624014e080092f0f71d080ea2adecc001a573608002408000970800623020681004e08011c500e834805a02dc70004e0806db700f35c801c08057050015fc8074080026911a05c806c08012b9001cc4805a0800425006f88801c088325d0000f0803e693cf4001022b9e4001a04f460000609eb9c006401b3b4001823720402220b3bc8002c0805f7b000ec080ae838274006608026ad0014c8801e3b068c000a0800d3d167628806e0380cc02ca08000b3019738810008009352b072880140800f17174350805830000039b8f80807e08002390259bc801e039978003211e68400cc080036d00763c80de080005316927080ac0807b190004f8802a0e5c5c0072080003d080028d1d4f0100e608000e505497c801008000df038934804408004e10d0054810c0801fe70007448152080033d00b75080ea0805c2900059c800a04b648006e0994c40034,
  0x3c2d54005c12f1c401d40b3dd401b007fd3c00162396e80030080add1000168800c025d10003008000710773d080120579b400660800059784740802a0800fe9004b2480440800419004024801605e428002008016750025888006080061f015d4c801c2e21d4004208095b7000f90803608013f30015b48002081908b000dc08040081a3bd0000c0801a0800de700355c8022524e08003c0f16b0001416a3a80262051e340194082cfa700038c82ee080263f00aa6080820380dc00ea08001255bf87880245d894000925642cc0102080022d0708e880787469c8002808033fd0007c880380822da7000638800a0eaabc0054080029305d744801e0fa2f0003201ea24001008002b309dadc80561e124000820814cdd00186c80145bb2a4000608014450d653880a80abfdc3000008808820f20801c80800bcf002e6880a88512080180,
  0xb004c001e08086c5007410801e0801efd0010d4802408109c000892d674001802929c00a6080161510e60080600808acd009e4080600800089080026902b98101380808c53004050805008005c90462b08030b0c1100064081541f00016880d285e864043218f540037815d3b0001a080015103db34800c080c8a10006f48040080009508eca48006080078d15ff18805401a610000e0749e400243740e400120a75b8000a57e37c001e365598000208006110158a480720801813001990801e08072f5000afc802a080a6510002808018080214901895080046cffd8000208086b700b02c803408005f30083dc806e43de00006c08183a90002f88016080483d0008f4808497e8dc005001e5a4004208075e50179308120afa750000605c204001008005db016134802a08033070005708030019f500054020778008008012b301da688606080031d028c348004,
  0x805a010022c0805408000bf01e3c88048082957f0000b88028a27008006033f9780156080e07100390c824601c8c0001808002590db750803208034c9003e0c801008027ef00849c801ad3ad38000a080115f029874806e08010b10045388036058ba4002e08011f5021a2080126f5304006808e695300005c8030a6a6bc009aade458002c0802683001640803419cd28004a080e705001a14809c344b94006c0d5a2400180801b730050bc80242bce9400420801a030fc36880042d5610001a0f35440042083d4090001188048083f06d000308801c0395d000d40236f801b48706600050080163305ba0081c801f75003e4080048b0ff2a880d2083fea70004c48046080074f4bfac8800e08037ab0024ac802208441c500031880245ded30003c0800e4b38761880420800067032d84802005f77c00662a6ad80046c0e3ac004e0802867047b20802a,
  0x1c4600010082680006010000351674c082a608598c70000cc802a06bee0005008001a340ad808046099084002c01b5cc007e0fa96000e807a5b0003cba38b8018c080a423000240800c027b2800988896a8000c080013d049e208036080162504c69c808208000f100f150801a913c9c004c080058f00558c805c20c44c00600e39fc004ccb68a4001a0805a3b01c8e085d40272880008080011b6a4cf8801c085d1a30000308084160008002c0802a250197f0809408002f50121c88098cf2738001008005cf00340880201ce2f8007e0801e1700b354801e06e660014208ae24700003c80fc06330c00f008047fb035c04800208082b1009dc080120801d4b0714d4800608016bd102af0801608005510075e4800e08000fb015088802e0802cdb0008ac80120800b6f442ba880740492e0004249986403e22281c800060800295170f348026,
  0x83ebc400580800aeda0848c800c6775d400321cd76800821248cc005608c46c9000028800a0e2eb4009008002e700537c8044048964001c31725c044c3adcd4002a225dd8001208464b100008c809a6a24b00014080006102ecb880040802c9f079b00800208001f787292c80160800e9b0055b0806608004cd025f8c807808052bb00033c810a25f30000346dfdb8000273594400420d4f30003c0acfa802ce029a9c00060800833069c9080860551440022080392f01146080240800d03006138807433de50005a0810b5f0053b4801808007eb0a54f48064406be4000e08032d10023a8801008000ef00f678811a1c767c0180080368f00144c83920809319002ed080600934f71000010808a0813b950023d480d808029050013548040080648500036c8020088ab8f00001c80180322f40022104a48001208003b300b9dc80c84a0d940012,
  0x800a390031ec80140800683005a8c80ca08036530038588002c94bac006a080006108001010882c100a41fdf080058080007f01d928801e066c54003c080133707ad6c806c080002f089364800e0809985005de08046025614010e0802c350480d8810a1cb84401a81a00dc0042080477d00fa5080bc1f8fe801800818ee90000e881200802ba3008e5882a6088af6d00002c8106080011508001cf07ff81006208068b100052480280801345001c2c802c0807c7300df3c800a08021b3008d008020080006d080015d36e2c100045736a8005409d110008a5f7d8c001e3a6ec000680a3bd00004080183b00631884320800623154074804e0b75e8005408368510000c080c2081329700037c8004086858b000174802a1837200026488d1c000c080076d00e5cc80120803367001cd8805a52bcc4001e63686800101333f8005a0222e404a6467d88000c125570000cc7bd88002a,
  0x27b28800246ed0b0000a0786b400782f328c0006080235100492080203e40a0002e080003d0e1cfc806821530c00343094bc01440808fd50009fc8056080175d001948836405b5f000200800869003a1080962998e4001207e4c000e8080033501bab080180808e7f00e1c080f0086f1bb00006080480802875001770802c0803df30009e8801c086e4250000c08038080079d0aef70814e081c60f000204809608037ab037a88801a2975bc00069a86c8001826c558003608000e5021794804e080038b080050900a731000c64c408003402d330000e08016a900315480420800d03006250801e1181e400547951b4000606f88000100bdba000660800293255f9c8542080090500e7b0809a08002ef08003fd01e63d0008478dbc003608021b50006a0806c08007db0c09f880d0107fe8002040e5f800d2051cf4003a31641000020800a7f00a864c01c,
  0xade60000408119ed0002288042081e6d900041480c20d5a100048084ed5500014080ee03066c0042025ce000080800c4100bc50801e08009854b09448048028f7c00a809a4b400580802e1f00486c807203546000540800175041cb88018080040f00748880600817aa3001458811a0808b130041dc8048080742d003d1480380800e17079d3c82be080fc3700372881ba280e3c001445127c000a0bcd4800023bb15c001c3dd97c002a09dbd8009223209400544e87a4002e18d710003e09cb2400120235f0001607c10400605e1cdc01be1c853802ca1d1bd40004045da400260800b23011800804608005ab5ed10c80260804679004978801006820800ba0802e250168b48012c9e1f000ea080162502e58481f408001e700991c80760800455011f588158215ac800309e8948004c080080f003ae08014,
  0x80055d0e97d4811a1030a001265d71d40034080014baf22c4811608000bf09140080f40800bdd00e418809e89bcb4002246708800265913bc00f60a13e0008808000170f0270801e08009771727f480060801afb0012488018082b60f0001c880a878a8180006a4f19c003601cb90000208362150002fc803c023aa400960d5478012a080035504b4a48060214efc0006a28fb8001808170e9000b588098725c6804f608014e704e804805c097a24000c080079d001ea4801c1cfbb400d21ef93000660801085000f548030080024100aaac806e0801e890054e88100049f38001a895574002266e5b0000c080023308005db007d290020d646f800a2081d0710004b4803c080045d00e74c803042364c0030080cd6700067c802a084722b000088800a081b0400120807771000a50802a080277f000fcc804805a7a400cc798c8404ca,
  0x3cda58005a04562401b20800acf08e160801608312470000b48020080062f29a2e48046044b0800842af0600024081682b000f788062080156500322c814208003f100a9b080d20805cbd00fdd481f2080283d00ca6880a208004a30a46dc803e0d87580006081adc100011c801ea3eac0000c0807a69002d28804ed56d7c0036094c5cd000020804845221000722f6ccc000c06403c003007ba54002e020b080056080023900edbc834602b260003808016af01a47080300804e95000670800c0484e80040080062f08bae8810808006530125b8815233becc0082080004908c280803c468d6800140814c75002260800408145430031c880320816a090007ac803a0800859003600801a08000df02196480b8824784003e08898c900002081320801cb500bc84815405832c01220659f0003a081ab8b0004d480383e9c14000a082fc6b0001f8807e080017f33f7d481c4,
  0x80008b08000fb0af495000c0800647007cbc8042084554b0002588008080e6cb0003b8808e080877f014dfc805c0211cc0012148ac0001c0801145004f68800e10cba4004c082ddc001808054df00041480620b7ca0002808020c3015bd0808008050ef004450821c07a4580022082fc950003e482301a058400580801a870483b4801408008ad00463c80527472b8003e0323e40046080254f0019b0803803d04000180812fcd000c5080d8c78760009a02946c0030062ab400240802a6b0010ec807e08009071e03a8806c03249001500802069004ad0830208001d303a15c8054263f24008e3e0028008a080028708004070208bd002a03dda00038080025700d430800c0807e9b00e6688058080058f1035d8800208459fb00014c8078081692b000af480c60800edb00494880de080c7cf0075d4801e0e04d000b40801ab103a678803a080016f02538c802601dde8002e0890b99000054805a,
  0x8002e7099c58802e08006ad06d58480241aa504004a08059e90009a0802e0845940110a7f19400100edda40002080025f080042d010f41002a3ff0140066080010f00f020821608345f70005d480b4178e7c016809c514004808005ab0fed948004080157f00f60c8006316668002a0802969016a4c80080801e4d001ff4801c09e694004a3da258012a082f69b0004ec80de07b798006e08001e7241b7c828808002bd0127dc802a080007f08000d3243899005808001b790b2f8802c098330003c01c618007808043e7003178807606d74c001e0800b3f154b00802a080015d0381cc8006080007f08000a703192101200802419004b6080060ff20400060804bd90005288008080bee5003a7880340802c390089d080300802a8b094d70800c0802735003d6880320801b4700968c80581c2f0c02ae2ed0f801e60800db70232e4805a0807267000f288070080047f0973f882120861eb5000034820a08000610586308076,
  0x802cb700093080b40d44d80030080085301ace8805018f2680082080071f002bd480445692f400041b6e04000c080080f3ced8480ae0801c1300786080ae08050a100444c80240802a130ad964801e2f4600003c081b9b9000228800c0803ba500069080360808da7001e548014080253108e8d48060236234005213f788000201e0c4006408002ab00960c806e19aa7000420802d3b07b28c800452bf9c004208000fb08001fd01eb41003608010a5045144803204109000b408019c700c17881980a56cb70000088006028214002e0800653271530800608004d52543c4800c13e504000c786c24006c27125400aa028c1801180b1b88014008004a3008ee8803a0607d40012080397d04f5c080720801a69004af484ce08033ad001ec080324e0cac001606cff0004208017f306d77c800e080401b004d50803c080101f031d68811460ef5000460804a1d001dc48026,
  0x84e85f0002f4805a0845a6900004880b408008db010c508182325f9400f60802221002da08130532740011408005c91bc948802a4f37dc01aa0806ef90004508006080004703e19c8008081bda30005bc800c03dd0c00280800b8902ed1c800e7a1f50000cc8c968008a080115f016424802e52b888009c08000ef080015b014cd1000e080060d00270480cc0800a5700def4800aa7cb9801c408084a9001040803c02055803d606fd2c007a161e28007805ff18012c0800e9500e3e082ac0b2a06d00000880060801dc504297c80a80806ff50030148016080033708003ad0055810012c42dd4001408024bb0085e4801608012b51b8cb88036081caf9000f2480060801e891153b080a85c61c0001e0889d4000c0800581084c0c801808002b354fa5c8006080005308002f51887310008080be150043608076080051100335480620800dff046ab0849208008bf048b6c8036084768d0004a08156080014b08245480400800a3d0049448072,
  0x1a27f40044080003b10c354800c0808f2d000ae480061eb84000420807f31009ba4801805b27c008405738c00942eff14004808004fd003f8480f208005fb1918188226095647300000c807e0807a15000420805c08012cd003598800c08003b35795308010075390001a080872f000994802243f57800aa6aa86c00600806d27000fbc80be0f2ce8001a56acd4005a08030e5010cc080640933780126087d42b00015c827c0abedc00c80379c4003008aa6c009a0802239007b3081ca0804859000ab482800c1c1400360574b0005408148a30020b8802c191e70001e18943c004209e2b73000010801e0f9fac0136946d8800200812839000938800c041a10002408003f101c89880040fa080004211bfec0068071bdc002e0800e2f029850800c08039af00250880480800053030a6883cc8b0d10001416db78005e,
  0x8039cd0278208048081023b001df08078080040f0072a080060717640016060048001407ec8001480800a6300c990807801b30000a2080a9c10021cc806c08015c50030fc80a21d1ba000380800bc3380350801808000e39f1d00805a637b4c01ae0d00b0007e08006410023f480d208e922b000030800270d99c003019183c00060801d5300b620802839fdb00176080535d001db480180a6b140024cd884400b448f3d4004808003b3004aec82a6182cd800ac040dd0028a0804be300409c80040800dcd29e6d4803002318400320806053018e5080ee08005fb00297c800c03dc44008a02d7f800f80214280016087cb1f00003c8012080edbb000b58802c114290001e03cff4001228c2b0007c0803bad019ba880440846c3100007080066c412400540815bed000c8c8102085e32d000028825c09e7c002160800419046bfc8054,
  0x9a5aac00120754d0003a081503d00369c80187c1754001a090da8001207c334000c080018d2faf1c803408004d505729480b401a33400060244e000180804bad007bf0803808105050005c0801608026c9001464801208000a7018ff0802c3c819800100863eb70000a88068ccc23801ae045cb40212b4ea680060080061f1a0d58800408116dd000ea0802403d4b8002408000c14545f0803608002d708004b10079ed001a08010a3011870800a08003a127c90c8038091d7270000148096080075102f800808a07be8c04ec080089b065bac80640807bd30079748090080834100035480620805713000668803c026b1000ac08000890e4498809c1a69a00020080006b080029312c32102140827d2d000678801220655c003e09da7ab0000088042080125f1918348004080373f002c64801a080010d0800355035309005409c8bc90000108034a53d3800ba08069f7006c8480c0c01efc017a080087102d1e08020,
  0x10e838006a19ef6c00d20800aa904a82080b60773e400660804d2700cdb8809604db4c002a080085307d8a880e20801e010025bc8014b2797400220802e030006a8803808003d10647f8806408013ed009d80804808002e708005a7010351002a0813865001ac48032080f8a10002c880305991e8008803910801c80805a3b00a81883f8cdeb7800d0052218005a080078d00243c8002453cb000462ce2b400440801faf00700c80220535380012080003b04f77c8026cfe8e800240800fef0249e0801803a8b000100ed2d000a404a108005a094fe4001880455400640809203000f84802a3877f8001a08015d7000a6480c02830dc003a08001b10088e0803c080059500d368804401e3e000e2080063d010494808c085bf403fa0ddd90038608000c70284b4807208052c3005de080520800b570075e4807208010514753f8800608001152a9e64802c,
  0xa6ecf300000880dc063990021e0a187b300001482922c66d0000c02bbd80014080021d08002a102585100283aa700002cbee27800181689c8001039fbb8000e080f5c900393480340800fd303078c80080ac2ac002a5afaf001920804847023054802e09269350000308038080dea1000580809a081d71f0006b4815e080bce100029080b41645e8003c080010d35eb5080283beaa000780867ced0000908048351060000230bb8400580875dc70000b481763238c001000800713246e40804e0849d6b00005481a40802bf900251481b008007bb01b51c810e080010d481f2080720801a8918ad04800808059f30008b48048080590300334c80121306a800520801a2d000dec801e71daf80026315b540030afbcd4000c1fe68c007608935ab000078802a0486540056080003d07a2e8812408016e10d34a080c808012970cac10823a42ab9400706a1e140032,
  0x337440000608643fd00003c809e080c41f00140880be08005110448bc83c208011d102ed388046080878f001be4800208001a303710880700800bdd0beba88056080039701e064823808002e70a113c8032020c18003c0993bb900001080240b87a800280800977024a3880e008002234032988034052e90004e0860b0b00006c80420804b7700135081da080008903c5ac819403f4c400240e4334000a3f1e18002a08004270067d480260807441011ae8805a019cb400160ef088003c047b80000e082b1050001c4808804acf402b20801025007170816a08028c10012ec80a005e374005c7838ec00124e5b00007802923000e2080259f01322480ea0be518001409ccb000240801f85010918800a2787fc00140860d400780637340124215a84011047b9dc014208003590b00d0801408003970a0ce8802808008a510d988803c5c3d00002c,
  0x8003fb00a87c80b410765400b80804717000684801e30247800920bad755000004807e0800c831bee18800a080074f18aa7c80320801e13025370802e0802209001824806c53bb6c005012fbd40034080c5d700012c801408008e103f6ec805408000a308000bf0529fd0028080015d00b94c8018080025100e514815e080ece70004e88022b4fccc006208003550bab8080d011d36000140824a2d0005d8840c0801ebb035ee0836caea6c80002085c0b30001e480120353e0000a29223c000c0870e830000248032ac2d10001c3c6d380032080317f01ff04801275cb30000a044a5400021097080028100009d073398822408002b30327a0805e3b59ec0008080134f00dbc480840813b0b0004ac806a023d1800fe1027fc0066059a70002292c45400b4058c740122080138121b6c08016080063d004c2c80540895591000024802608010af01bf2080660f755c000a,
  0x43718005a72316400460800cb3002b38801216c8e40008080035b3df6f480960803b8901a128800602f86c004c08003b9042fcc8044080097149ebec828c3cf9240302080a5df00d16081200216e0000608011fb04cbd4809a082450b000660802408008bf0e20f88062084c90d00003481c251a21000460806695002eec805a08008f55be390803ed522dc005a2211a0001e033a0c0028080893900057c80320800dbd0073308040081f72d000f90802408004cd013668800602a15c001408c62c000403af74001e0800d4f16773080180b3280001451c3580022080102b011acc803c0803c53001b54805c337bf400220536a0001a088971700001c800a083f3b90002e88074060a9000700801da5015e7081c22bb054041c089117b00002c82203ca8540020080191b057f9480040817c150002dc800807c0ac002a0800d210057388028bcb758000e,
  0x8f75400020a1113f0000088006088d5c300010480400806d7f00282c80860800623015140807c026628002002af8800280802e2d0130688008535358001604ee4c0026080006108003f50474110024089ba5b0000b8804208087a100caac801808007eb00383c800408f2b27000054801e0800bfb004b30808a08023c90049d481a408021c700f474811003c6ec004c5e98fc027801e97402be08020e7010390821008001c908e21080f40c4b180018154f68000e0800f5320066c801e08ad05100002080162335bc002c02350c0040080bab50008f480200800283014cb4801c080bc990018e4800892fbe4008a08008271461408004080103f008ec8801a0800d85002f8480520e5560001e08032590443f480a40800259009f5c8202080004908000530a132904d40800e7d0238508030196830000c0805c09006678800808006410176f8804e08092bf00134c804008044290045e480440812b230001c48012080f4c3001360800c,
  0xb4e4700066044c2c00760802d430129a8803c26bb00004e08009eb0890348036103548008a08057a90024cc802001bfac01500833b6900067480044e7cd4000c52f4c400180831b6b0000e48032051d9000241085f8001c1f76d0000c02a7f80102081b59f000abc801e0950cb9000018802a08070330029dc80a836f00c002055d3e401fe021488052e0804a03004fc480523b5fc80026080006b08000a303bca5000a0800025080013d1b3d990050080ddcb000a7881360807d39000834800c051744006e25b3f8000a08000c10267cc801a0294b000a00811bc9001890800e0cdf9c002e080235100073880600800a31002cb880600801e4d0007f880260365b401124eb4d8014651ba3400b8080058102175c813401f144007c08009f70ee8b48032080b6e30019188220044b680302235f6c00100802bbd003fcc80601014cc0084,
  0x5e2410006a080722500024c801a33c35801320802bf900e72c80b80800a390220d481ac081ab2d000184805a2135d800581a353800d232b55401b6083e6a10000488024080001d080010f0922e100140fc0b8003c0f5800001c075a680008080586f0004888036996e8c001808354730001fc802a0800ef9020dc8807006df0805d80dc5f80016772734005409a439b00000c803008936cb00006c805a6f51f0013208611ef0000fc80e0080146b000fa4804603012000260807e6700024480180800067022cb480120802eb7008300801e12130400240b93440022064218015c06798000623669940006081a0c50022f0806408003cb006df880240800685432ba0805c0803fdd006cc880120823d4f0004c48004081216d000d7480aa0801ec701bdd8802e11ee3c006806958401980802ce10006ac84b614fde0008208000670b42f4803e1059a00078,
  0x5c370c005008012b9021d3c802408163f700035c80e4b6a9dc036010f94c0010082b73b00008480560801fbb014ee8806408040df00144080425cf094000808ce0e100004480220809bf9000e588198190ed800b61300ac003a08007b5071a4880480800c9d118368801a300134000a06e880001a0c6e74003c08146a50000c4802204b93000180811171000120805008039bb05c8c0807008010f300b160800608078ad00102c80c604cf0800180875e2d00013881dc0805c7500bc6080160800bfb06dbb48012080018d025a70809808061390019a080c609b4fab00001c837001dfdc0074080005908000612816d5002814e80c000e08024dd020c20800608005cf00bccc80242baaac0106080083f003e408182080b609000eb4808e080092307e36080680803ebf01ba10802e080062f005d0c8096092658000c0315900012923a240012138d9800060bedc4001435ffe40012,
  0x85491d0000588010084721f0000a8807e080204d0064bc8014080069da33f6480064eac28001c1d90a000c21d239400becddfa0005008098e300268080520800565060264806e0804d9501c10080220fa1dc000c08015c1002904805a08004cf47793080140809f530071988136081439f0001a48336080982f00027080c82563a000c4082bf01000b2880c20803d3f0057dc81a4080a4570001b480d808004d502016480102fe7dc003603e7f000380233e00024078028003a08000950ac1f4803c48edcc0060080609d01a28c80540c4f8c0020082e5cd00035c8070ad340c008a0801d9500159080500802615064370801e102cdc001818fd7c009a08055e70013508020080059f00bef08036080276b024c8c825c0800257015114827839b084000a06d4e8008a080aefd00615c80681bac7c007eca35b800520801f970bdaec803609feb8003646cf740024,
  0x800853015348806008286870001c8802a080011908003d1026e4500020e39500010877fb00060080156505397080504e067004aa08039dd000c5c817e0800e8700dd40801e698994000e3fb82800581c9cc8004e08013191afd9c81863401700098d683e0008402678800040ebb30001e01ff14001e0801acf0083e8803e2ae89c01d4080041902ebec8006080f4a9000218800a08001c1028224805007048c00040813f550026648050ab8d7c001e08024850041b0802803bdc0001e080051b866f04814408002a10094a480a80800029143b74810e080007f070710812c08002b30155b8805c081a579000100840608001390253bc80f009bacc000672ef88005c08006fbae1a50807c08368870004c880fe08000c50cc58c802871159400200801915073424800c08022870f3b8c800c22a96c001e084fbc10000e0802808006d983613080081a420000ba080064900d0e48072,
  0x800ac15648a0801e035b5c0042080010f0b65e08072081e413000534804e080045d01176080440af23ff000008808e08018e50fce7c800e34afe0001c08c03f7000018803803c4b8003c0802fc302c080805e104d54002a775f500006081d9e10005dc8048080066501cefc807a910d600018186bf00016080032b037adc80120b1660004203b69400680abd6c03241ba36c028808002b300c1fc804e0a04a8000a08020fb00dc5c803601b678000c01cc80001e0803e110003e4809608008e1007ab880540802513003090800608014a100645c803008046d30090cc805a08a67d700003080020cd417f0000048012082c5bd0000e88102080dea700097482e83444bc000608fb249000028801c381390007808019a307b720800c19f2a8003c84b7f0000824ae8000060199e4003c78e80400900801079006d7c807c0ee104000c08139150010ec8012,
  0x3d34a8036c0800df300472080ae0a3d6c033a080016106c810802c0bd23800220800ad902f0c480380801813062c6c80040801e2b00bab4807e0818449000a80803cbf63e8002ca8b7d0001c08000f157703880320812a40034470fdc0038081fcd50001fc805a0805e1b000458800c0801b05001810803a080c7bd00027c800caeab3c001410bea4003408005655a258c80420804c730004508066080025132777480260395980028099d7590000188068915d7800420803c1f007bbc8016028fc800c0028608004232e53c003e2717f800840875600088cbfcd0000c0849db1000078801e080090701098c80980475b4004e080146b00a4b08058080af5d00b88083f201cdb400cc087738d00007c840e027b7800340803e4105a480803e4ca1a400100cee14000e1053080036080eea3005824800a7f2108003c461df00018,
  0x877ec0014080077907d5fc80ae080065b00431080e8c2fc40000808007c3517490808208008dd01026c801a0b3a58003c6ad480004e3db214001c08002b308002e701a5a5004808010f10187bc80200833ebf0000948042035318015c643460000c080461303603880be089abc700003c807808112eb00189c80a810a60400b405f52c000e807d28002a0800481017e9c80c6080008912ba58800c01bf7000c608001df9c9f74805a08177e90024b080780801a7b0033a084c22a41bc003a08002390800259054c49006608001c108003a10269950018143d840012081975f000f48801a0835a730002ec806a0805cc900cf008024882b88006c080015d00c060802c080143b013fb8800619a8640072285518001c0758a0000805f6b000060803a5b0065e4802408000d30229348016080025108007730067b1006e6cd45c008225a79000da0de01c000a239ad8004e2b27a400aa,
  0x801855070f08824e1000017080008b0d549500160800d814b756080420815fcb0006b480180c40ec001a080018d16ad58804c08582c7000060802627ebf4000c08007cf0054648006081845100041080c608000ad08000df0468bd03180508ac0340080037308004ff006e1d0056081907b001a788060080136722c648803c09bb7cb000010801214f684003406b8740036106c9800063aaba4006008000c7080023304e00d00080804ce100ee3c802208061c7000c4880ce08038e3000efc8028d3b93c00380800bf522e8fc8046080022d08002b3013a71000608018fd03a1c4806e38e1680040080020900c5b880ea4e5d6c00c201bb50008e08001a500f15c802408016a900396c80540221ac0128112cf403e20605d0002c099fb80010080a379004758800808003010079d8804803d468003a0800f950416ac802a0800a93060b108014082214d0013488094080013706a80080780803a2b00bcd0802a0810d89000e048276080359b0734d0801e,
  0x800aa907f158803c0803d79000810803236bd64006401ade40008080b39b00032c800c07fdec007208033fd03c9b88052080021d0800617006b95004e0608b800201934f800220803b71000534808c08210f1000304807e0801cb70177a080120801b3b1a41948022065d18001e0801c4f0dacc481500800f2504d94c849e08003c701ed20804409a568002404c1b0001208018df02efac801602e5000032a58f14011808263cb00006c8038d422a40028081653d000294810e08015431068f080f20804031000cdc80100803c97003e64800223589800540800665004fa080d008050c90107408006082e1510000e482000dcd0c001255db3000a205d8a40066080d08100070080ba0f8e4c00220e81280038b0f4f801c21c43bc028c08336ef0000b4801808004b16ecfc480781d418c001805b4c400c2067af8005a0528ac006c0a768400fa,
  0x1e7c7000522f50bc00680b9e5400a0082c7970006848006080015d013dd0806c08008c3391608807e080cf890002f4801e0801ca509942080780800923001f5080120890dc00f20800d810018e880060810d0f00341c80be0800fd15609a0800c6ed49800480be9f8012008024790285d8808008051d301ddf88360080413f0042088468080041b003fc88006b4ad9c001008002dd53baac80300800b2d00852c805a080002b08001cf0fb509402a08083e9001ac48012080567501a0108038080003b080008b2c6801007008007eb54f420800c0800281006558808c080c56f0064d080300804627000eb0800a266844006c04ddfc003864801c0010afc92c005408016d300234c800e0803145006f10800c8b7e78003a09bf0bf00000c803c080099b1933bc806613a88000de080613900359480560802a1d0241d8802808003fd00d7b8837408009c70153a0801c08004439ae228803c08002ab030570802c656018015c087d251000020837c,
  0x5c84f00058080098f045060802c082edff0000b880280805d95000c18801a0800a13008e6c836415d314003208363f50002488004092c10000c0808f650039d8800e0817a35000814806006aab4000a08015050013f880cc08001b702d330802a0800c730591b4813ed83360003c08057d100964880661c8aa4003008008e901434c804201c8d80018083345b0004c880d296375c00602d4cec006e10d438003c080018500ead080600833a570002308012081b90d00027480420ec6d8001208345b3000074806c8e5274001c05d54c000c080642100666c803c0848bef0000b4800c30ff3c001a704318003608003e500e744802e0d2930042805da0002100802113004e2081b61d32cc00067c164800043bd720002013e020000a08019792380d4801e0829b00048080ecb9000fc08030080d55f004560806e08004072890c4801e07de88006c,
  0x8004a90266ec819808052e5003b3c80d808060cd008b54802e080015b02bf98800c080b2a9005fd080140812605001fe8800a080316100a92c809e2d87c8003408001d31b97b0801e080020b0581ac803008764870000b4807a0801fa5005b6080284568d00048084dfdd000240800e0f1d8c00a60801a6b082338804e0294e4007e9e13c0007e081268f000e64809e0cb2a8008a25e0a4005208022a3047fd0802a1d8b540014dc01bc002801f674036e5ad89800065f93ec005251bd7804283a34f8004e08011e73ffa3c80460800067178980802a08002811a36ac80060815ac30001e0803241f4ec00040805d6700c534800e391d78001e04447c0016080083302c5b0803008003050800611005df10002080092f148444826a08003fb01602880a2080018d80267c804608007136f8628802a0816f6f0023c4801e082dd3f000198801e38943c00240800d2b018fcc8266095c78003c,
  0x49fb24002a08004fd0174608084080559700e988808a081f921000f54849e0800d7924c67881b2081e5400ac1803e4000c6c28ec00266b67c8000a080065507a27480320865df700005080720805713005e0c80305df1f400240b520400880802b990074dc82480803745000f44800608014a1003a58803a5c963400200807eb9007804800402cba4003e0800bb7006a408066083817700061c80be080125300706881a6d192ac005408151190014cc82460827545000118805203372c007e08002c5075498804a0802ba30017b480100810aff00183c80d810ec0c003003a8e4001a08610cf0000e080540800aa900e9688048255668001e082fa3b000854801c08004c10136d480fc10ad6c0080510f44001c080fe41000744828a19aff001a8080046326a8a0829c080080f00366880060809ef5000d9c80064ab9d000120264640046080018d03ae608044174058005a,
  0x80e89300342880066777f400240800805001ffc803c0dea0400420383380012b1b324001003a4f400320815a910006508046080013908001c900b6dd000e08014990016b880400800b3f00b148804208dfafb0000548002c670000040596b8000240801867004d5880080805f950002c880063aeba4005a1c146800300d53f8000a080b7290002ac80126542d0002c080161910b09880465929bc00ce08046a9004c90836608017a50154dc805202982000300817d89002580811c0661a801e00810979004b0880360666f4007e0829a000f008030230254c0800a080007f080017b066385001e0823f5300057080068b3b0c001e080f35b001c988036083aebf00051c801e08024b5001b00806008004810099c080e0082bcb50009808126b95c540022080023b0066f080260ace7c001c08066e30008f4800c0429b4002608005cb00711880520804577000924802a0801345001350804e,
  0x8a2c2f000054809e035a80005a05a844010608008db08724080cc08003cb011c288456084b37d000264800c08046c70010a48002151460001e08011fb000ed4806c6b0c24001671ef2000069591cc001e0811ed90028688006487a3400080800bb904f444807693f3f0002c03a7f8005a0800b1b2bba3c801008009c75edf9480860800bdd0030c88082080223900153c8308694754003418276c00140d4bc4003a0800097065b80808c021b380036081348300029c8006080051700695080720801f9d016f7c80240d4b34006c1aafec002e08006550067b08026188a8c00345cd93c000e0809133010ac0807808024c5029a5081ce0800449bf4244800a082d7010005a0809647859c003008082f1001f14803228a710002808004272875e080141b61180046080179b000da480720800bcb00b5088660080033b0051d8808a080759d0003548084080088300a5cc8062,
  0x80254f009548802e080046902d0b480e08f3b4c00040a0ee4003e041348004008000c105422880084a1958006408016e10dff5080120800d1f022d1c8078acaea4004408000c7350a7c808e07ce48002c08005ab754780801208029a706023c80d05d35f4005c0801c55055414801c16b0fc00c608107a50024c0800c080176300322880300801ba700c528804808003052c58a880500aae880018080020b0943488252080210d0ac8348538080260f00f5ac801808033f107bd5c8006080266906d42880240a14f000503c2530004006ee500032203bac00dc0801367020dfc8026a812f8003408354af0000608030031f800048144450000608001a3080044f01cc15000c0b8a04001408065570021748198080119b06c14c80283529740068021974002808c7fc002c049b7c00040467ac00f60803b59062e38800e0802a1300075480300893dc70000dc8040,
  0x205f1c004e0822f5d000d40808408009d9023ac88018081db610019b8801e03dae400180800e17008234808e08004d500ca808012080032908006830070ed009c0800b89002484801a0816e43000550847208023590b126483f87c79a400182c1d6c006415d94400360808b130016988024080018d0554708018080004f42ffc080b42d6cd80012080f7910007bc800e0803143011428806a0807db7000474802ca54504003c27e09c0042087757b00005080122c5724002e29a5d000120363fc00380b85a4003403438c00320800043b3a83080220245dc004450cccc013e2ad7080136080127300783c800c02f1b400380270a4003605f33800060298dc013c08009e30019a481ac0250f404f205aea8000c3c3250000408007550b52a8800638994c001208001eb047868803c04d9a000840801ad70019c880660802d1f001a648002,
  0x87936d00003880460801bef00342c805a2059f80014080ea2f006140805a08004ff20fc0c807603a620005a08002e708cd9c80623c368800b2083881300018c80c208029d700074080e4081aa2900011884506e2598003c080263b0094a0806a080d3b1000384804e080021d021450811008063ef001a90803008811430000b080280806079001260800c080033d315b288090080116f011bc880260802d6102a00480100801dd7001c8c803820456c000a8ff9b8005a08005e7ab2de480240802a8b01c944807a086a9cf000088801cbaf9f000904c341000780820a4f0009c080b40210d8004e080096b002424802608174a1002710800a19f44c011a01c6f8026a09006cd00003c827e080425b0006c8803c4491e000160800cf1005b2c802a080006b03222080780260d0000c0800df3003dc8802408fbb0000236980c009c08c523f000074800c08098a7001cfc807c080032b01ee1c8062083b13b0004008012,
  0xc58e6c00240832f9f0005dc80141cb6dc001c080025139dc14804a080040f4730f081020800bf50080d48076088fd5300006080742d27c800b2080085104c6d48110081154300031c819e23e2880004033c90006e083e9870000c4803008a72030000dc8028080247900945c800c0800dfd002a2480600800773011a848150080011b34db8c8026695ae00076998ff4004408061570022ac81a4080253d014e9480881167fc0062080594b001b1080f002e610010e082625d000aac82a01873540054a10cec003413c11c002a21753000a802b02000120332f4002c08001670240d4800a7821300038080024130a0a08010764100001e2aa6440036a4278800360832cf90000fc80ec02a8bc00ca03a98000980801ad500f2b0802830f900003e35c95c00280819b17000204804e2248f801dc0807169007960806a3c57fc0032,
  0x16000c00360801e010b59108006081b6c00a6100002f4e9a08800c0802b4b002ca0805008004cf00cc4080ca20eb0c01be05c030000c3e5018004e08011a706dbdc800a03bcb8003c080e00300087080840c223800082a05a80052080026b05514c800210e43000960806f3d01c334803c487eec013c080028700da34801e01ee88002c0802a730006808060079040001c0232980108cc60d803a24cddcc008408034af063294800804061c0016081556b0003f08006080033b1d8b0c800e08017f5004cd8806c082ec2b0003d0806c080009508002ef054ad900040b805000082a2c00005a0804f810032d48286632dc000320800287033aac800c080217d00404c8022084142b0004808096080039705ee2480143dda34003a01f1e80012080d04b00012c803c080025903186c8026080aa7100065080a008001e798949080aa04a69c030408007eb02178c8234,
  0x424c000a208026c302fbf4800608d13d7000050803a098ca9900000c8020026fd400be08006a1482c408200080044307cb40843e0805189004364801ecc66f800222f8af4000c239d5400720800907003018800c08000b38601f0803255d354001608004a924e2e0803008000a30800463017ac1000c1839d80024085ecdf00012080020804d5900c65c803c8e6c64007018fbf4000608605890000488036080020901df64806c0227f400500801a4d02623c80220802ecd01965080600805f09000ff0805008004eb454cf080040800ac1685938805408000890393c0802a0802737048ef4805a28057800080800a815dfc58805a08009710d964c80540bb784024c069c1c008208007b5002670804e08034c9000c248038c0a7b40012080078b22d500808e080b915001ac48078080637d000444829c46699c00ac160584016208002096298e0823c04d3c8001c0800c9d0ff7b08018080377500fcc08002,
  0x80154100112c807010af34006ec92f680054033170057c2921080048080c0d7008918816e09a90c002a08019ab142c18802e40832400060801d6306a9b08086b7763401fe080a37300c998808e080014b07263c801808181f700078c8006080021d10ce30805a0801feb0021fc803e06ef20001008080ad00048080420f4ee4001a080f50b006388800408000593570c0804e019b6c001e08c508005a1d958c004e7afb98006e080055719e4fc853e08001911afc4081040829e27000248802a0625b4000a10d25000602df4b00068205fc000ae080038f222ac481e6080017b143968806c084e757000040801c08006ad0652988012080079f003dbc80060805c77007de8803c0800557245820809008000c708004c7025741002a080b74000c080f4a30001148002080240b0722b0802431ba28001852cbb800220800827099ec4801864a7840066080015b01d32881ac,
  0x45674004c08010a31c78d4800224d0c0000c0802eb70233a8803a1a2e24001e08003b30094c88026056d7400040803d2d00723c80960882a5d00013880543964b0000c0811213003138801e08578ed00003c8048080279d004be48084085baed00014480ae3288480078080043f4460e8807801db98001aaa43a400420801a9300109080fa048a44000293581805100805d47002bd880040800595078c90803c08004451526b8800c0800f29002340801e08437870002f4808c080051b0ae3a4804c080421f0030848140086b9650000dc82aa08000132c3700803c57139800061f2834005a695fb8001a1bc314003c1755dc000a0803f79001458801a033f7c0154080010700e1b4800c20ee8400d20392d00050080222111acd0801601a7240030080683b0090e4805c0800a75001d44801804528c0004bcd21c00380802a0100685480100907ec0008,
  0x486fe0007e2ccbdc0010080055d0a7904805c080134f0030c48012080570500057880221a90c4000e0804a87003bf88036080006b0701ec80840a613c00a8080067f00ea0480422ab3c0002208001a303f45c801e0800301080035b01164100620802e0d00931c8186026e3000581d6c40002a0800115046f8c83b47829ac026c084f463000034806a08060df013ea880ae080341b001ac480425a0d0800440802e7f0339b0801e0c4e3c700000480100234b4000e08003cb29e9e88058080025f07f3c8801408002d701e46080221fbf9c00c655e2d000780811a23000120803c08004c704fcf8803808003ad0a122880160800f25001a7c80140d0a5c00182da34c005a08001510ad14081e6080f4ed0027ec810e080035900660880a2063c9400de08017631160f881e60466f401ce0820627000110811e082e76900033c8036d1fb9800240800161b43600805c080509f00093880227fe78c0014,
  0x80ac1b0006ac801834fda4004e08162110006688048064138004608001c900e1e4809e080021d0722e0803a080afa3001b84801e0ca5f000a408156c7000298804c081cd15000570812832080001500ba9a0007c022cc8002c22bad0007008024f500f0f083740839b230000588184080340f003cc08044080d397001b5880340801c4500207080020286240006080003b04b140804e403c7c011e8bff0800b0080002b6bca88809409e820000e08e22c0024080564d00086c803c080043f0155fc800c307c94003a0819ee50002e88072924e04004e08000470800097377c8901ec080f3af000420800879c430005808041bd049aa08014be7218003c1cdd400078082e19b0002f0802402367800580304c801c8080524b02a7c882f40800871007f208180028ce000482bed5000800218300034b51418000e0803c35000ca4801e0801ab100bb708018,
  0xc05c4005c08001d308002cf013c0d003c58022c002e0800c9d035d18809e054fd400166defc0005c08007450457d8806a0c7c140092080e22d00011080240804c010002f88058377088000637209c000e02293000cc3d22f801f004a23801887ec3b80202ad139c0012107c4000f0a5ada0000212c73c002204bbe8014408007db039570804808015f70ed1808032083fd400120c82480034080bcb70007b0804e08622d50000248008080019900b0548072505600003008075b5000ce080300800a815f0b40808a05d8d4009c08004a96a674480060800871006c98800c531cb000580800f59023be081a4d86918049e8ae04c0002080999b008068801e06e47c007c080052702b404801e08001eb0c0c1880540b3e800012080061f1fa87480863f8b9000b408c370700005880540803925000ac0800608021fb02b8748018,
  0x8001fd008088801e1c536c007e08039dd0018008014080005303a85880c40801f9d1600b080066be7ac0044047ef400fa080026900cca880b60b93fc00de490f6000820800685039f9c80f802f8dc03d6026a00001208003cb006c0c800e08063410013c080400804d590006c0802a4fa57400960a7940000845437000d8441200002808030d100969080800854d8d000130804c080041b120018804a0800f593c471480d209985cb000020818c0afef79000008806a02b16400260834b1900059880be08000c12db22c80480f61ec003208003fb0049b8801005f4d800180800a630fa6f8804aabb1ec00480800f0d00c29c800a0541500020be5f100034721908005a13719c00301f551c0030b78d9c03c802f8cc044402966c004008eb6c001808004b11a865c8048080010f0800409012da5004808020ef0010bc802608013f90b25208016,
  0x80158f03dd308052047e5c011c15c52c00189cea1c001008008dd0021cc8108080b6b1000a4480620810a41004ab081c2030a34003608618e3000200801033efa0004aa8f5bc006c08019450f1cb482560803661015a688030023ec80050025538002209511cb00000c8030080a5a70013ec802049ae7c000c225134003a08008db006468803c751aa0000626eeb4005408000e505595c8078acc1940042080018d25b61880060800c25621c9c806811a344015671c7d00244092298026a0827bbd00020480140801db30476fc8016080052f1a2980808c080fd6f0001b88028080108502f6e8800208023d5058f7c808420071c00b2080003515e8f8800608000fb0c7fd4801802f2a4006c293b8c002c055634000a08004a906d6f88008348458002a0802ddf00e93c801c02c21400501905c4001e080c72d003af08288d1e6600034,
  0x8cf0e8035c08042b500625080d606d8cc020605e26800161c1c1c002002027c004c1e48e40030081225300057c80027cb190002a35216c00a2080f421001c788022059a6c001aa9ae40005e0abc3c003806ff5c00640ceb2c02720804d0f00df488034567a8000300664e0004a080149900340c8012c41fc8000a084f39100020480240a8276d00000c803e081273900109081980d4ce0012608018d900506c80ee5557f800cc23646000f01a844000120800d0105c73c809c080014b08001910a22dd000e0813f6d000d288006084d75500016480280800133075b64801408008db1177e4801808770b3000094806a08008ad7b894081800800815003b40821c29d04800083187d8003c080226700a000800cabea5800640802065058560800608027a7003fb4801809c1f5300000c80060815fa30024a8823622eb5c008a08025f700086880b4,
  0x2573d00044034ee80060362a08002e080b4670001a4800e4e2830004c0540d801b0086208006c080003d1195e084aa080042d02b0ec8006080452b00078080200c7640003012d5e0005a0bc084000c08065a100ce44806c182a7c00520800d037ae84880420802987005cdc8050080003bcf86bc80ea0800061069520801c0802ccb00b928806e059c2c00fc0299a4005208000f10e03708032363dfc001283b888000c080396b00c5b080e43ebc4800c6080006b0315748022080061f0063788012042b6400aa089c7450000408010080035f3434a08006b29794003803b024002a0805e8b000350804208030790028c4802e7f4730006c0298f8002009d0c3900000884540d8e10001212c744008c0bde5c000c08003e58f2cc4800c0cce9d700000480301a0b3c001608019c703be38801a0804a5d0204a4803a080136714b0b080b4,
  0x8003b3081e9880940800cf70017a0803c08499310003d88006080052f7c52dc8008dbec2c000c21a6ac004e737c98004c7cdac00018080385303aef080200842ceb0000d0811801f920022ac85aec017e019d70007a03be7c010e09b6c001d8080015b080023905e9b1002655d2c40060080346900202480fc23fc6c007c080e61b0034ec800e0850e4900009880400208f8001ea6cf8c0012033a68006e080003d080082105440d000c0cc36a3000004813c0801079002b8c800c0221dc000c0800b9b042c548074083e699000544802a672dc0004608020e3047cac840a13522000d8080003d08001cd05de310118083904d0003c0800e08004450202cc803aac3e30002a32b9bc001a083edd10000c880580800b03007d5880020800d4f05df3481ba080258d00d38080bac0503400f0091efc000e08000a30203908024a5b0f8004002d3a8001a01a6fc0052,
  0x3e82c002a08014b1017658803c0800397076c80800e08000a30800185046f35001008bb999000024801e0a5288000e9241640054047ac400d2cc7d2000160800ceb643e3c82ae0802291033658809a02e8b4002c9582940070ca056c009808003df0060ac802e0801e6d077220800203c9c4000a0430f80026080157f046124802e2e122001501d6dc000ea0800c8360612c817008054490035b4821427012c00140800161756f1c804608006c5002f70800e0808eb10012f480460802897003fd880140537e0002208032cf002a0c80020b0e34d000008802402b9d0002801e7800020080ac9d000440804201f40c000408050ef000f5480b006d604006a08001011a4d808140080f5cf002e008054028a4802c8080002f04ef4880c00e4dc802c4080078d1e654080020cb35c00300823d71000064801c139914003216b440002a0801af303b9d480d2,
  0x906d15000010802403597800480802479009808801c0800bfb0224a0806808061ff000ad0806c08021fb095768800a08008c30240cc8054082477b00117c803c1d2df4004e92b39800780a6c0800b4080333500531083180383a001ac05657801de081fe7f0007bc81f208545570000a8805a100254000e01d33800420419b4000c08011a1001784800a0800e5d369138800e49d4ec005802283c003e08dd46d000020802489dc0800540555700010080006b08d2708012757e6c002a709158009808022db004e38801e082f21300023c807e810fd0009a1c650c01f4080028101550c81d80750240144080013da6512c83983e430400220801c19000948800808004eb453788800a02d21c00080801b37029f7480286c2fc401860805e75001578800208039a1002cec8022080069d146cd080620800a3900467c805a02c558002a024d7c001c,
  0x6e31f000500800065bfc6f087c0080089b0cb4908066080ca0900231c8060080152935e38c8080080281f003bd4800c08cb4cd0000148082047b08002001ef380030080101f00dc2880e4127c4000100808b0d000420802478dbd8000808006416c18e880060caf6400460a017000087f38e0001608001eb01d97c800604ec780030116aa800203ae87800704e81d8002025a15800360801afb001094807208003d10044c880ba080312700f3a480a201c8e0005ec1f62c0116090c0800a20805d0b00223480b40804c5500048486000802ba3024784800a1046b8004a096e3c003a13b7b0008a080025104bfb4803c08001fd00765c8048292af40006080152b06d81880566b328400280816c370003e4801eab9030006c08001990b8c98801408004c1011b30800a087c7d7000024805a072978003208009f501f78c802a080aa83000b508030,
  0x1e7d00003008060cd001ee0809a2475e400420800cc7014ef8800c08005d1011a30800c9145c800440800199019a508046080085f010be4803e54d0280048080686900b918800aaa2d7c007e129288003ec57214007e0801f97171cb083ea10a914000a0d6218004810a5f800062e1f4c002a0807bb3000258805c08047b1003680803a080017f080040f0191f500d4032074022e080018508001cd010569013e08005d1031e44807e0801ff3010a5080947a0838000208028030d083480040794940018080008b080017503dc75005c080149f0032a480220e5e300074084b81d00005880881151e800140801db30541f08028080022d2f0940802c9acbe8001e82417c00dc0803d9d03261c805a08730330000c0802408018df0b6148803c080002f080045507620100aa0810a7b000104800a082e88f0001688020777c68005208ba0f50000548060080c29f0005dc80726cba300042086c01f00003c804e,
  0xd7764007c08109030030248032131b10003c100001708000679289b9000608f9b40046862da0002c03da980030088d38001205ec0c000a081883b00081080420a3a91300000c80680952640016024f9001a40806c670033188578080139104df08800c080326b000fe08010bd2640003e346c6400720800ce502fa2080a80850c93000070802e46f5240002080052f008b108018a1bc000024080648501b78880762d5a540048040ac40026080017f08003d10202f1001015def00018080017508005170149a100900804a3900048080f8080cff70034d080480800107010a00810c9ebd5800a25c1fe400aa080529d0004308010081c69d0003f08122cceccc00dc1e5b740066080214905c8c88032080550700e8e48076053808002c28504000e40819def002378800408003b31ce7508042080067f005b2c808c0800059213ff480460a390802a205dde40042,
  0x800ceb0a643080180825c81000a60800a299c6400988373f4049c03960c012e08011a11c3a08800c180fd000a0082e477000090802c01ccd8008e2e764c000eb98e2000400800e1d2ae460803e06935c00040801db30058a4800808005cb00523c80420800e4b001e6880420802263000784809608009ad00f788801c0802969074ee080421ceb1c003c082c56900006c80f60801727001c38800e09654400183347a4001c08d172900003c8084019b840038b9f59c0100086d9690001448380082839f0003ac8054115acc029a08137fb000460800a08001a5080028d00945d00b6080122908d3208058080001129739081702c5910002a0a396c000a080045d212898800c08074b7003690803808004c705452080ca3387cc00360800fd3005520801e1d585400360801741004458800e74e624008e08001672fb140823a7f1004009c26e92c000e472e380036,
  0x8005c9005800865e08e49f5000024814608065f300bfd88012c56e3c001c08012b51469dc80983d8e8c00160837000018030990006008066e30039f0800608aa32d00003c80500500b4000c08382c90001ac80b2080015b08002cf02c179003645d5b400cc234804003213208000180318b0003a0c33fc002c08006bb0056bc805808013af001b0c80ec080173300407c800a08008215ce00880b608007cf1ca78c80300439c4000c080810d0102d4809607064802a0080a0f10025288148080008b08004cf02c719000c08000a708e4708096080012585ebc480c6080002f3ef8c88036024eac00fe12a9f000280800a99022680801a56b93400060801639048440800408006790182588078042fa8006208089db004ce4813e080e1bb0006b8817208003f101ece4805402568c001a08002f5025aa8807008159ad0000a88042a8d344004208080f5008220803c08011ef001008803208024fb000cac805a,
  0xb5228003c05bf60008a08006a3023b7c80c008003b308004cd00e74d00f00813d8d0000f480120801fff0a8368808a037c9c0022c68070001208043a5043ecc803c169734002c6ba6dc01320800107028ac880ca0800ed11246a4804e08000c11b0828808408063710086a08006080319f001e0c800c36e46c000ea3b22000d60cdeb403a819f14c0402080413b0005a080021233340016080a12f00cff080080800101012320804e08247a300008c803a150e100032081e7510002b480ba0336b8001262fcbc002a21698000180800fe9054850809604334c000a082e96d0000908036080008b4b24848032026540017246281c00020804f8100ac78804224e53c000a2d834000080cc2f0000c080129709deb88018b2c328003a02dfcc005c0892e40082566c28004a080a27d0016fc800c086920b0000dc808e0800e170125d08038,
  0x80068308006cd002b0902ae66995c0010080014b080029500e1b50020224324001c03b7cc0018081721b00009c8006080121f03a9f880266689e40052617ad8024c0800581a1a0c08078080184d015d5080320fe6d4000c080136701129c8012437b30002e0a9d04003205e09005c40801079000fc8803c0801c090084d081fc080c51d000738800e08007ed072ba4801e080064d208b208028080001f080007f3b52f10002080246703260c800a0802ce10010c8800e4de2040052ac9158005a08001b12d9024809e08e58370000588042080075104bea480b8080232901e5ac807e0c3018001a080064704a894803a0aef30002c4526380034081981f00039080a808052bb02d12080621e60a4002a0ed658000a0810631003b1c80c80807baf00045480fa19fd10003c0800e3b383658826a0800ae551b97c81bc02e05c00f0080229d000b648006080010108001e70ee2010020080004304ff40804834de70006c,
  0x8000ef03f160806c01a648014e0800bc312f75c8008b96eb400180800b1b016cfc807c03402c002c08055a900032c801002ccc40042080179f00fd088056080d5130010f480820819229000528812005fcb803480806b9500085883063322d4003c5eb2f40012080cbd7000a50800822c940001e3c4d54002a02ef90001c0494e8008c08ac9ab000020802a0882ac00be0800287022dd0800e0821d4300036480362d59680016080063d014fdc80680bc974001032c6ac0152088fcb10000e8800c08002f90059b08064080197910fd88804a080214f0054a4804e01986801e60800dc900bbb480340800c7300164480360800dcd011658806008007c90250f8806e080009d08000e3158c550070062de4009e0a5320001e0800f5b0042a48052080076d03a8008006706e0c004801c5fc003213c900023808028f7006510826611a86c0084080370706bc2c8022,
  0xcf7840000c08005090c9518803c0800dff00983080480889c2100002080a00807e47006420800c0821713001398808c09f532b000010800a02199c0024027114002009352c00280807d090001d4804e08001af00f9d8804e082c4ad00009c80d8b071a4003208481730001e8805e080067901173c81c409aeb61000014808403bfd4003408000f11f35e4807e1c1628000e0358c4004e080037302cd10807665061c00b60a199804d4097b10002a08021730323fc8040080062b3f9e94807e08001b126bec080140800095080010f70bfe9004006b08800ae22d9c4004a063068002803f4c800020802e2502bf64807604f2a8000608001f7027bc480660800463025350817c032f78002a088354004c0a635a500000c8050ba6584004608027af001800802a1c9c74006c080026910f6ec801a08001251dd5e08018025250004608002870278dc80cc08002a10814bc8116,
  0x1afec0002a08073bd0005cc80040808c4700051c80140800833006a0c80be08002d70411c08060164d0000f6080009508003fb03c83500680d5c34012a1578f0011023cb300004080125f004b48806e15a934000a081dda1000138803e08237370001f480166f8130006203604c00820801237042a68802c080811900a3d08210b412d003e80800095470e20802a33d28401160803ffd02d3e0807808000f108001c902d77100160800e21003d44810804aa6c003208f9403000010802e267b4c00120fee50004e0a8714004a502fa0006a364aac00540802ab90063cc800e0983d800c40800bb715f9c08038080475d021a7080040807f4300b5c8801e08044a502403c803208003f10389f880ae01b49c0016080001d5c65208018080ced70024f0803808000e504100080180938d99000010801c491298007a0f883c01f80801d8706fbec826808003050150248374094196700001c801e,
  0x1c3dd4001c119c64003c080428901db74803e080368b00278081907d0160006e080d7fb00038c801c083fa3f0002dc812808016eb2bb3a480d6331bf000c016aa9000c80340c0004c0800b6f008a488084080220f0910e0800808021970c98b0804802e100001603188400240803c4f010b6c819401b82c001e0800959001e688082080406d0494ac810808184eb0005f480d40800527bfe92480a0085687500003c8050080760301705c80e43ed1e4015a080062301c59081ac0803a130023a8800c0805281002de0800408006410038e880180800fd305869880bc08006493f1c90800c0828115000c3880a60801faf1773b481220800259021cb8808e080006508262c800c0299ac0056253468014402d8e0017202c694002438ddec0002080044504169080180800f4f0ad68080120a8e2c03c60c217000160800d811ec42c8018081bb3b0000cc806e04bec80022bbaf4c004a,
  0x831f0d00016080280800abd00abf08020bd1f7000100801517008610801431e638001e08002590061e4801e0805e0d0016d0803c080d37b000488807603489c007e080016108001750488110024080022331b438803c203370001803d140006e1fc16c009408011630055d48074c1936c018628ede8003408001fd0203a0803008082b5001980804216980c001a0ba83801d408014cb201ee08108080139103203080dc08006f71e97388008117d58009a080fe9b0006b48018161694005a08052450005d0800c987a38008c06b80003ba332a7c00040800fe9002f4c80180a3a7c004e080083fa575a880500df5e8000a0800955024c84801208767030001208074093a89d000038801e15e144003a080103d132be8800c080042d7e2490809c0800a3d02b638827e080a423000d9c826e08141f50001e0806e081bbf90015f4808a080241902c450800c080416503644880044388d00032,
  0x8000c708997c802605d33800220813711001f14802a080164f1c39b0800e080307100f3ec803c03385400240305cc00360f894800600842233000188800408001e793c540801e085c7c500015c80500801ac900098c8010035d9c000e080cd0900033880640452a00036080824f000a74803267db70002a0d5d34004e02246002d04102000118086a42f00003083a4080259f001aa880d617da5c00320806e9f01ad2880a60933d57000024807e080f7510008708062db94c40028024b040002080944f00084880540363100058080bea9000cc08024080235300cc18802c073420000c186a5800a61ae6a400320805c750013d8801608080d700044480200801fd301130c805e0828fc10009308176ce4b3c00c4082dc4d00087c80ce081ebc90003a0815031808000400800eb757db008080080022336a400861602bee4000c056454000601c6500068,
  0x80833f014e58801c086d90001e535fa40006178998000e08456f70002a4800c0800fb302d5fc800a0dffe0007e049fd401020395a000ec01e0b800046da280000e5575f4000a0800c9100633080080d82c00022080551b02ffc48032080004709f84880c402d690013409fb98500000883de0a28d4016208007130079a8823a080d5ef00262c804808004550f90f4801c333624002a01bac8004208012df0019148062060730006620d244001e085a0f100002880342150a000420802abb00f42c8042092e58b00001880b003b8a800040808353000450805a08008ad005214805a080683b00d518801a0801feb0e437c8046080015101795880e02e86b8011408004097aab2081360800bc301476c82580800463005244803e080071f8301988028081fff70000a880060aa69400148ad8dc00520358e003c842c17002320800883015054803c,
  0x30e9000280805deb002dc0816a07ff9c001c5179ec015c088d4c008608029c30037d0803608005d1002c5c80520801073136aa080180231300092080080595266c80220a4e3800140800977504b2080d6216cfc003808125a1000b748060046b2c000c5e6acc04fe280af0020a0800859058724802e08001390e6ac080500894a0002e944f04001808000df0db48c80d20800ab5061d10802413213800180a39c80020080052f01e5788084049bd00034080b2810006a880140809ba100116080281a169000300802069002af0804e08016eb000a8c80540805777000fcc80380800071039a1c8004080ecbf00695480ba080071f02d3c0801e470784008a090ffb7000030800c08023ad048a08800c0800905151a40800c0fb3b8003014419800020800883aabad4807805ce8402b8080326b004dbc80fc080703900109c801608002570114c08068b2ed300024,
  0x802a4f004558800a587e2c007a08741e30000a080400800167080037303e8210036080035f08004c701032d0032913630006690af9c03a0086357b0000fc81ec0800e4b00111c805c0806785005c14803409305af00000c80060800a6f003c00800c080543b0010f88038309ef800d81e6c58000a0411e4000e4c00880024081042100089080e48930080012080004303839c800a080073703d590800e08001a500955c835a080007120a28080c0100100001c080008304e91880240800761016680801e080ab9d00162c8150080020b895344804e0802333007ea8805608003f5080040f00467d00360872a4f000070806c1185c803d808003cb05c848800a08191110002dc8038080122b0054ec805808004c17cda5480149ca36c0040080c3c7001e848030082e27300012c8054078954001208002d70163e0800858a390000a080c18b0001a4801e0801b051de200801e080094d15570c80142a55e4008208003370044e881bc080b5e70077a08008,
  0x33680002805efb0000c1d5e1801f408034570010d08052080092b00225c803802b37c00469dc290002c08005bf0039c880420e95340066524308057408033fd000600813215d2fc00360c1fb0002a0ab2ac00362e9110002408084ef0147a8805428158000140da1680054080cd970008908042078b8400062d65e00012080011501ab0c803c083685100005c80600800223014a2c803608018df03a38880340800047182310805ad0de8c00680802a6d002dc480ba08004492a861884cc09066000680b0c30004205fe940036c3e3e00016087b947000024802408239870000b480140810d89000e2480460800c95192a0880a41726d002a40800aa90a2be88096038e8c003008001b74588ec80ae075f00010208012af0048e480720800cf7034ed880300800f3100a1e8802008074dd00203880540804cfd00ffd0807204a8040042,
  0x8002ef00913080a8c7db6000e4d7b0b8012c08001fd031600803408011c3017cb8801208000b302e11c802a12ca20000c626b680144080159b002b80803c08055fd030c18800c080d3430004b08008080b95100076080040816cc70013f8804408004c1177910801c082c5090000a8800c586b000012040df400183806f40002654608000a0f47c400d888a25c00c074622c0012080698900ce40808009b240016e08006b902eeac822e08075890029488028080047f09583885be08081c700096c80240803b1b004cec803c0807ced0073d48002c1a8b8006c097a6e3000020801e082d8b700040c802a1ffbd000540802629010418802227a0d4000e086cc8005a069d9c004e091adfd00002880161be4fc002608001d32abfc0800408096fb0022c8801e08000c508001cd03755500aa76b5180010080116f257cb88066080590300027c802a1f3518006c08000d3050b508008,
  0x80067906a65082420c0f6bd00000484c2080594d0002a880300810ab7000238803495ef2000120572ac0056081cab70001108004742878006006154800500814167000f0880100802cb7004c68800e080080f0b099c8064080110500c87c800608080e100070880a20800c730047dc81500baa44000208016a9001a9080a808085db001060800a019e8400e62b0c40005a0804bf70019e480240800cc700829c80960a2ae8030c79ad80011ec3920400180d6554006031527c0020080024108004a900ced5003a949da002940800463ca1868805c0816d3f000ac080160820f5f0000e480300fd6bc012e0406e800241f13f0000401e8580008021f38001624687c0050032d94001e08000952efeb0801c08009431088e8801443b4f0003a08020fb02a0e4803609a170004a080179b08341c81da06f0f800e82e522803bc080035b0046a08018,
  0x80fbc5001d7c80920d5ac0011224c6fc027e1498a000ac0802cdb0169f880140801091180160801002058000c6080f5470001d480a449975c002a31f5e800be0a46f400240806a0700038480789e1eac000208007e11f066080600808c8f001ee08006086836b00007c804208002cf81e89080340803d1f001488806c929cd00014080476f000488800408025cd00c660808c01cc88006a080283f0a4d6c818e085721d0000b881920800e8f183fbc82280800355008f6c8282080f0ad0001a080180800833010f7080a2084ba5b0000648022080029508008f5007309004a1df74c005e0f4f08003c119ca000480802e7f08fa9080260800c31001474802e31dd4800720520ec00a208005c902028080921162dc005228834800144a6170001c309918003c0801da7000d20801808019b100c810805a0816e07000504801e02c640000e08011c30034548106080004326c5c88054,
  0x1b2094006208123d90004d8800a0800a615ee80480aa08008bd87a0a08034bfaa9800e6080c92f000b9c817a08000ad2924088274080071f012150800c08001cd2b8a6880120807e6b005ff4800208003135b51308054080035f01368880b20800527103b9c80120804e1d014be0805c08013f90021088010080033d087ee880500800f430026a883340805db90096c0814c081c43b0001b880fa080037700da34800c080067905e3a4803e26636000180817afd000310802e08a414000601aec8004e0f750c012803db0402d40bb2fc002c080002b11ecccc00c08063c5003fec80dc08246050004148006065040004e0801003005e8c800c0801b230a5294802006fadc003c08011e700146c800c14ec9400e415947c000c0cf58c000a02158800060b0ff4002049e37c002e080120d28d7608194080078d00f35880460804d51038304829402a78c014608003fd039e98800c08173750000a0805e,
  0x8070630009248032064d9800220da874001a080264b0122f0800c08009fd0041088052080069d08006c500237d005608009892527b8802221767400420800025080004906aa4100020800e9b013dcc802e08002a1080061f00e76100a208001f397c3a480f8037d2c002e08000b502d5d0804241a9240048080050b07aba480a80800043190974835a029f280018215d780060080017b00c49881640802063014d8080dc088e313000048803c9893d000c608021f50394ec801a0c01f000100800c2f8a04b08032182e7c0024320b54004e128cd8008408004bd04c9a0800c034df8001e080f28100025c804c0cb394022816cd9401ce0817d47000d38801a04b50c003c0800eb9002554800c0641540034080a55b00063c801a06a46800f01bbf08029eb79174000203a2c8001c81f3f0001e08013372fa624806004cb84005008b538b00002c805a08003971d23c0803a,
  0x84ca7d00020082e6080623b00da1c800608369bf000258807821fc78005a08007eb668f64800eb90498000a0a25dc00083012ac00700801d630281648086080016f08001a30585c9004210d5dc006c083b18b00066480120801ea100f4d8803c08001bb04e7a08004183df800ce03b4d40036056e7000301cf910037204c8a400223269e8000e08067910002b480660bfe600004af5b88004208002512f7234806e01af7800d008af985000018803c08012533862e0801244756400f073f35c003c08049690078b4802a060c90005608001eb252dac8060080014b02e49c811e080011b01c0988048080b99900067880d8080107302e488817448abc0001408005ad0409e8800a080061100639c80080802ab90012ec80060599c8001c080060d00a3508038083d4cf00004088160806079015a6c805433955c0030080cc4100727480700800355236f64801208000ad18b2f8801e,
  0x83802100004c8024080160f0cb6748028080006d080020b04da6d00360800a7b01368080800c9980000c85872800060804f09001c0c801808003df06d94c80040b5a1c001a6465d0009c083babb000208804e0862f5d00023c802e080028703eac0801e08002a10078fc804a09e436f00001080780809caf000700803631ae540024053a8c006608003b394fe80805a0800d1f1d25a4801823a89c008a08005cb00ee588160080333503565882d608004b1006f54814a1b1ea80026080062b021d4c802a0800abd049138800c0803b450004908012693d540016044880002652448c002208002830811b08068089ae1d000020800a08007ed6c912c804208027c50006d880540ec760001e0ef64c003e08fc0b900002881ba936c24001408031270023bc80b43df204006401cac40122080093501ce38801c08007b500c4e0806e8acb5400a808006bb00a2ac80640800fa14e9f84803c023cdc013a,
  0x164ee800463faf8c000e0801b8300f110800c026638005809b6b53000018801a0cb054001808005e70efbfc80480198d40048080179501762c8012081032b0026208030080017508003fb0115c1002402fde8017a0d694c003a08000c10f4a1080363feff40014036af408b2080085f00f938803c080db55005320802237e2dc0038c7cb44000c087694001e3a46c80016080009d02bbe4803623b3800036210d8c001e02b3f80024082cbdf000270803c1050d8000e08055fd0002ec801e0800259080051700e6c10010080035520bda0801e1b41640038080263f03a04c809a080337900084081b0ca27e0002c07056800640807e790009c08044080ffef0000e880340801f7b017e50816e0805d13016404818006aac400f606ad8803780800a31098a188054c0fc900026083e2c70001f4800a082fa550000f0805c09e4c8002408029d70687b08006,
  0x80021d080041b00bb21024e04be54003c080a29500a4a48024717f14001c0806e95000d14800e062330003a0800a1fdac76c80140bff2c003c080001d08001997973550094b4eacc0018032a6c01ca08008210048d081d80800115170640809e0cf9a402620800c25312540800e03778400120dcb80001c05db880090d237680054080004308000df047e81011a0846c3300021c80f80859f45000044800c08010790010f48030061c6c000a08001b11c5510806008005db00c0f0802c072818009c048280001808000bf02f8d0803c0800f3141acb880220804417001ca48050243dac0142080033d08003e5006391013207b17404da080156731e34880d2c5f34c0038081f16f00112c8042ac9ac0001209290f700001c80662268d000280801b73002e808080170d80009c080ca9d000178804002bc38005608006650036bc80c4aa66ac001208000ef01d4f0804e091e9c000e,
  0x871dcc001211d010001208d7d8f000014806cca4cbc007cd68e64015c04077c02c0430a24000a080560b0051f0800637530c0020085b79b00004c807668f0880012080023b27daac80ea0830e690000c080a2081c35b0009cc803608145390032d0801408001c946556880240f796000303dba40000606b5c4001008004a309371480b4080215f003b1c8012081cedd00064880260c1e1c008a1fbec800f408002332d7a4080b0080100306ab20807227871400c6080138700875080d0080dac3000ed080360800e1d0f67bc803e1f7018016201f8140160755ea401a68d4c4801320fb7f40150080ed1f00019c80460800e5d01c128801e0800137080016103d0d50012080032b026bc8808a0801db7008304800c27f69c00429fe898005408377570006f08080193390010c080b56f00202880a40801bf7001cf0806a080062304df04806e0e3a400010,
  0x60ea000068128b90009c3f798800a285a4d40096080cdbb007f78801620d48c0006080076d05a2d0802a0bfbd40024147fcc00360996001000018802625caec0076080064d00b370810408014330e0318813c0bfa30001a2357bc00340a08e400300828ac50000b480a208000c1123210808c44daa8001c080b71300690080140291f8000c296d40007802fa100012080103d02bbc480b8080058f0f924c829a0845f95000168802039231800a60800209b2d64c80ea08192a70008b8805a080fb3f0004a4801ebd5058008c08002e385da20804c17524800020997ee700001480780460b4001c080f93700141c803e0e5a6000de029294005a08010f3004af082681cf4a0011c080477d00054880120800a6700af3c80580589d400500806a690012a4806a0859c9b0001208038604eb000180802287000700807611f37c0020,
  0x526b80016080dca900030c802a080015d080048100fd69007a1369cc006c09920c0016024870002c054938006401e450003c7097880056080a1c3002e2480ba13701800760800883002b2c81580800af10055cc85d006629c000c08a0e8500002c801c0bec44002a08010af1ee0288012080035f45e6c4801eaf2eb800c68d063c00d2d1c958001808047a5000318806c0801b6b01cd408032a3712c00dc0800071080045d059f4d000208004090274a08028d91a90005608032f908dadc805a051f50003c0847a530000388088080a26b004728803c0800a1f1986f080e00591d0025e21b47400cc0808fef00ce3c80460804f190055b08006080018510b99c80060842703000078806c080279b000f60803c0800cf700157880240c5d60001e05fdb4004208000650ad520804a0218fc0040032b74036822ec14000a08001e73a9d28808408073ab000a208030,
  0x80004782f62c800208109c90001d0806a0801537124b9c81a008000950800773027f5d01e6080007f0c5cb0812408002f5014a188012084207f00003c80082662b4004608001df26e1b8807208000e9080029502ce4500260801bd10947c8804608030d7067fd4803c080002f255e7c803e0800a67003cb88034987e10001e02f49c00720800c0705d8d080240800599112c388018105f480024080524b01c65080240264a8009009bad8001204c0ec003008002c5233afc8072080009d32e6808054080013d01de6880fe16cb74003a080094f004e48806c08004550be650802c4aa4b80024080107900bb1080480801af300bea0802806b670002a080259700552c80020800373007c28803a060f0c006002e6ec000e0b4658003a08013d5003624804408008dd719fb480e80800cbb68d33c864a28a7580016080e4b50030e4802a04c548000e08009c7084484802209a64ad0000188182080083306121c80040e55e4001a,
  0x9ae543000014800a080fb8f000690805004867001b60248d4009a080010f010fb0801a0454b4002209cfcc9000018800c080064151bac0806208005951a3fd4803ad69818000c0800c890012f0800c0800371006858803c1dc0a000060de774004825fadc0024080155f000b94801a0204580030099668000a09ca8ab00000c8114080a04f003a2c801e121e90007866138000740a2c2cd000008827008004ff0915e8801e08011a50028848036043f9000941000011080016111a37900c2ad237c02860805e07001338820c087c7e1000040802401b5f8006c01a4e0005a0801a3506769480880801f01033a5c802c19893400280800ac10bdd148086073688000a024894005a0801c4b157560802039caa0007c95b458001808000df041e68806c03246004280805789000490809a08010bb007e8480903f35ac002005be1c006c01bdfc0058,
  0x80004f03a2f88022061dc4001a0800823001c3080100802333007e908030080008b080028112243100060842b7500006c8056b5a24800d208006a13adc5c838e06772800502b1218000c080120d009040815c8225f800345531a000120801bbf000e4c802608025cd00cf108034080017500a3988078080058f347f88804a0d3da40082046a4000360800dfd005a9c8078080223109c42c80200c367c01f8070a2c01540800aab003654801816953c00182e8504002008001fd9a024c80120604d8000a196524001e08008cb002628809c0801aab0a38c0801a08000a3080017f0b58d5002e080003d080007f0651310014645118003a080031300dcd4800c52667400720800b8d037548801808000893786488056080e09500031c80ba0803c1100138885ac0808bbb004870801202fabc00dc080319900198c804e080460103d5d8804a080205f119ad480344191fc008a09f95c1000018802a282b7c0038,
  0x5970400ee0802e07014fe880740800191080025105bed10078080213511ec008184080475100049880440800f31004330802808010f3184b60803e3b0be400460801bd900bd7880480802267012bb880e00800ed51561b88414080cc2b006b2080120801b25009f4c80043f3fe40006114e28000c07b99000800800493005050801c08000e5130ed8800e0800dbd01097c80ee080263b0097e080320d4e04000a029ce800da1a0c6c020a080092f02aee08064022e48004a022d2400420800089080028301db01008e08004251854548024080150501a5148024081485b00213c803c08009c703897c80120800bb969a8a88026080065b3528ac801608404290000c080240800a7f01c84880541053f000241da7c80042080491900d884806c14ad2c0078846c24004e080004308aa208048511f50004408001df00c5f8804807fee8024a041a54014c08014210197bc803a080109300ed4880360a548c0002,
  0x801e07004de08028020010005a683b1401fa098bb80148080064102083881e208d896700003482922d3f90016422476800460803d03003ef4801401fd44002a706a200028080006d39f5d0801e18fdbc000e0803f41039488800a0330fc000e0800bf58fe898801e04169c00480801163045cf48040082f59700027c80240800943148df4803e080e3fb0020788030470d88015c08006cd856820800a100002f2db36480f608042070044a0800608799c00d46714c403b808000d3080026b01fbcd004e3f3f60004e0825c7b000834800e08190090002d881140805d47000a00806c247e3800be1919ac00200dfe4400763544800002c00b0c003a080979300c2e881641352c0001808025ab009cb0801e0812ec5002f3c801e0851c0d0000588016b290bc0018081cb8b000144805407872c00e0062894008808027c500075c80660803b450021488122,
  0x80041b381a448020082825b000e3c801e047468001c0801f510e4cf0800206d034002a080060d1001d880c608e424011a0801e13006d78800a08022db01aa3c805a0b8e300090080042d5f0430804a08003130447d481e0a64204024a080afcf002e3880240825c2d0000608018022e30003206136c00047ae76400320801c33026e608030080016f019dc0800c08309c500015880ac08004e101ebd0801a082fac70001cc8034080403f001fd48026080e6630001b8801607df94001e086f06b000180804e08006b9007b0c81ce3f463802d00803f91017f88800608007eb007d94802008006410026fc801e08001910dfa2080721c41c402e00802c93009bdc800243bec801f210aa0400dc97fbe400680800cb502680c801e080001d08003771909d10004081514500127880320bab51b0000048070080018500e13c804ab33650006c344c08001c08010bb014be0802a0848f590001bc8020109d740036,
  0x80044f1e3d048280080016700c51c824808006bb093f5c80220800b5d20277080ae080015b01a19c816a744b6000120800d0100e95480d008002dd134fac802608356390007708036dac9d4020e08008270050e8802408227ff000a80806803aaf000ca08008290022ec804a0807f3300056880b401d260000a080125300153c806808067ab000b84807e019940006c428f4800940800089080040701e3c101b8080109111d23080160f4494002408024df0027b4801a3067e8006a0a0f8c020a08002ef08003730192c101507f05600368080035f0066d080fa080136d07c3bc802c080016708002ef02c4a5000608002230f1a1880222e605c000e28b7d80072080768b0034648012080009d08002f903abb1005203f504002a080096b0c0b8880c8587ff8005808017ff0018a8802a08014bd0077ac8006080003508000b31541b900800455c8014a0808eab007ebc80780802ecd005f5482ee0800d790c0c288022027234004e0800d01029a18805a,
  0x14421400d01a0a6c024045e40c00200812be300026c800408d5c40074a723e400b861ff5c00ea8beff001140800139080074b01681900140802f8106b60080060a1ee8d000014801e08149590000c8800c0662e0006c0772b80012080adf5006544800680532801200801d23001268807608000b54699d480120800f0d0ba7c88110085c651000028801c08030a903ebb0807808029030006008066073884018006c9840150080007f080026b03be5d4224080acbd001eec825c0800aabbdb274818c1b906c00380810bb3001c9c80062e0900001803ca10001c0dde080062080bafd00512c801e0806c73001b58801e10912c000c0800bf503bee4801c0800977ae144c80960800773032820804e08000ad08001b7019be500860800dc9001e88803c08b45b7000040800c08051350010d8807c08014710862b0808c0455f8004c2763000008080109d29ae90803a080386f00d3a48014066c4c0078,
  0x2d898001e5b633c0018100004f0b035c8036042140001601c9440044080102b5981248172080667d01abc8820c09d750006a2871cc00686ae41c00167a6c40000e294bd400721db840004e8a4bac001c71040c002408000a30f6084806006e2440030d79c94021e082b29d00011880dc0800bb9029310829c0804d3300464880880804b85003eb8802408000c73d4280802c046a08002e080025f023ba48020081de21000094802a02c9a8005a29b9fc009c08000df08002e70905750028085373d0000b4800e0257e0004c08062510066a8800e77b1440256080070907818081920800dc90b7a2c8026080041900ec50808a0837a6f000064804e09abe0002208328550005ac8080080215f013cf48046100001713dc1080320c4d740004080235300ee2c80060800bf50041288068436f580058080c8030006d8803c41196000f20850239000364812c,
  0x8b1d0003c0803fad00bf588012081c8c500074480180f060c003608018fd016308800c08004cd034da08030080001d08003ad2e9e010072080f13d001d94803eaaca20004c05d40800a27e4e5400060802141022b18800c183120004e295f4400d4bce954060c0801a7d003134816c4a8644005c080aa8100032c8042045790003c080144506fe78803a081c6130000e4800e0302d8003c7e87100058080b8eb009600805408003550329e880bc0ca5a0003a080019108001990d1c05001e18cdb0000c2dd1b8002408035a1006750805a08020c3014f7c802a080009d1a2548800802f708002ecaeb64006e08848001b4080affd0036d8804808002f903f0d8802a083c8e90001748008082efcd00005c801c187194008a0901471000048809c082cc510008a0813234d42404da0802be700a03880120447b400088db5ac00220800d870030f080320805315002a5c808a,
  0x8007bb028a3c8096080008306f658803c032b9000f0080092301a81080c00806ccb00dd308016c3dbb40042080193104d760804e080d06f000804804208002e7254a0080360802da1002a24823c0817e97000bcc82ce08000c1074880805454e238008a080184900f744801e08ab4ab000078803208003291e053c80483a954c000a080d247002e80801e08005290069fc815c08057d1007bfc804405b7a400780801723033fec802208001eb10bdb08092080260500289c8048c8c9a400462f8410003008a51000f2080016f00ba7c815c3ca4fc002a282440003a15fda4002a0813643000348801e0800f4d00756c800e064720001e25994c001c0808717008ba48122112a0805580802e930132b88120816388001e506a4c000a080014b0213a88002080444b013eac804609a4e8000e0806a8d00046c805a7dc6680022081ea9700033c8056080402b032c18805eaab74c0036,
  0x253d80016027a7400440806d390160dc804602cce8020c0800bfb06f550808803e6a001ce10000a706afa482660801e3d0011c882740801d9f058710800c06e9e8000e992594000c0af6540022080091d0507c080440444c8004808283c9000068809c08f75000840803ca70109e8801c043710002c0800a8b05f6a8802213da9c00b07e51ec001c019dc4009e080110b0772408186480bd4002a08013570045a08070080151f009c008018132e700024cb7a680012080102b00329480960801807082c3880f27ed7b400cc080563900674c86003cc1e4001c020ff40012061da0000c08e180500001880240800593040e008006bd8994001e6d39c8005a256884000e109d0800ae0800d1300803c801c321fcc001814db340072080033b006e408014021508000c0800ceb168a0080340805413007ea88062,
  0x8002cf08002d702e46903520801ae300183c8054080413300087c80560800281037e40800a02757c0006048120003685abd400c601b9d8002608072d900053c826e080099b0765008198080017508005cf00e791003008000a30ca9b0800e10a95c003c1f1234000a080103f0020b88012080db250003fc804eaa2f980024080521b0006c0805608025ab011864800a0810489000f00802a02eb9c00202905ac0078078acc009a044dd8000e05bd3c00b4080fb4d000b148058080b8c70083f4840e08000c1012f78801a1139a40018080445301574c803c0800eed00203c80101f250400aa0c65c8005408015b5017b0080a20801f7500143c8054080183b000b44826a080006d041fc08088037770011c0840229000068804e05ab54007208006b9005f38802e08021f100dfd48018529c740036080023988cf808018100fb00008019b40002808000e50c3ff08120080023302d3f08014,
  0xe361000260b726c0042167480001608003d1008e44804e0810b83003d9880240801979077fd0813a102ed40060566b04001008008ef012cb48102080636d0003a8816208012c1000d74800208178bb0002508018080959b001160800c08032d101d1c880e408578830001c0807e020edc001c0802aeb007d0480bc07d5dc000c3f3e9c0076080009d01f3b08018897720002606d8a4008a06b30000900826ad30009e0800a023f340096100aa0001402d328001e02942c005a1edb280136442644013208005d10fb928807a15625c007e08017ff04f7f8816c1d6970002a0491dc001a0800eef005b18808e083eeb50003b480b062c02c01720806c1900bb3880240807121015fc0804a0801a1701dd5c81ba080cb030041288098082b7ab00033880d201ff84004208636000181274300088140220000c0897c0f0000788068,
  0x84b6a3000070808a217d0c00040809a75000174804e2b87f80012080003508000a73277ed00500800277022a74805408044f900037c800a0800af3765dc8805a0804ee9004a3480120d69e0012208001e7030704865e13f9e0001e0801e2b02715c801a2221900088080015106dc20803c08024dd0007c8806c02ae70000688e89400420800bc3a15380806ea4c92c00540801d2301e23c81aa0839b5d00036880428576a4000a2b0e3000123c26dc001a208bf8007e08004a347309c806424921c0036ba97c8003808000e302f19880580839ccd000048803e0a19083000014803404aa8400260801da5002fa8800a08019ed0c5454805a08000610d04d080c0080079f002610801ac719cc01440803a6303c14c8436080002927562880368c883c0012198b5800083d82180046083316900047480324de79800300803c6500107880660800b2d43cd44805a05cb480004,
  0x800293013fec80fe0801ecb066f70815033077000ea3cba4c0060080833f002ef480a815b76401aa8e8d78011403cb90008441fea8001e080160f036e548030080303b002774803a0803b53000f18801e081056b00080480180855e43000174800caff4940006080287500133880480800065076c98802408a03a900003080c80801c4f003bc0800495df1800d212ed2400122593b000180802a130948c0806c080049308fc88800c088042f000150801808010c100432080420805e9f019ecc805a0821a3100010880ae25ef2400f00801b7300324c8272080518f018c388040049c0800ae080012500ed54808c032d2c01de0806ff100a84880180803f0b0019988026134dec006c08006fb00887c805a4085300078053b6000788b0d30001c0803eb900ea4880f20800d2b00cb5c80b414b43c0036039a40001c04c69800500c4918000a2ca8ac0032,
  0xa87f400a8083d1e70001f480d20800233029e00841a029e3c001208006d302bc18802256553c003c08002ab087f54809801e634005a08365c3000148800a080116f0014f480182822f4001e4c5348000c080015b00e1f0803c2800005cd4478c020076e6800060388b4006a08011a501e91880d8081ad11000168800c0445500002034b94008a08003d70079d881186cff18008008005f37bc5788256080013d00c12c80a20aae38025a23c93c0088083295d000864806002600400146019c4002e0ef01000f2080008b05057c821a08008290181c8804a08098c9000814804601e2b8005607501c0004027954006e23e5080004686100004808005171590f0803608002c567b0848014c92864003032d4f400127bf81801c60800397010efc80bc080197903bb6c804608f5bfd000018800c08007b50e3c7080e4072558004e,
  0x80033b0199ec8048080fc95001d1c803013877400140827d4f0005b4801e0803a2b000410807201a2c4002e08014593763b08026207904000c08919c3000064802206e568001208000e51b3a5c8138c1812c004206d8300096080650b004bb48002080833500c460800608b928b00002c80602e196c004e0802335008788803c081a0ad0001c083fc10e09800c408060f5001140801a0800dd504fad480240802d9d00076c805e0800c0704fdb880120801c81035a3c804208005f301c620800208024dd0086248016081450018e080312d026f0c803c08b7a4500001480b40a600400ee3e701801740804df90004b080840801609010ea8802603695c003a080052701f848802c0808e2500079080a2082dc310000f4801008000670800083044305002c02969c001c05f2ec004208061b500e028800605e83c00441a77cc0042db0940008e080134907ed74828e0e94780176080b1790023448054,
  0x80043f003c38804c080286109a74081b00724e0002008081a70010a0802e0804aef042edc808c05ea240264d4344402d008026dd00103c800a08078a10008d080246f25f8003e097a5400d00804297007bb48072110538007e080098f004d0480a2080d2e3000528804a11a23c005805f8a4004492c53400120803af3046d08814e08006bb2d1bfc800c0875647000084802c1fe22c00103c6fb4006e10ef1000be087822d000174808a080cea50025e080066b820c00200805fbd01578480b2080163d00ccf0800c080008b0ecdd8800e080008301bf04800a0820ac700166880140646000040080262700ee80800618ed8400420800151080055d016ad1003608000c10a9914804e080044913372880d40804f7b000ac08126ad1b440078d8e684002e0807b550009788018d90c0800186dee8800e408000a3109c808108080011501cd708446037dec010008002390097d48060,
  0x101ff8001808085a30005f8806c0803b89014390803a818364008c66b87c003408003fb0130bc81ce080007105346080260311d4026e0800097042318807207c41c00662994d8000e0903d40006080022d029ea080660815f0b00016c8048b46524003c080023943ea1c8024080b687000604807c02f244002c08001cf0526f4804608007b500d7e8809827a8f800941208d00020724070016208000b30820348012225478005a080edf1001274802a043460000a0800209009c6c8036048de000680a9f3004720800d130115448050081ef670006f4803a1de7b8002c202b80000a26cfac00c608010a3026160823c080042700a2e8805808000b30800529016c3900843d18b0006008002f9008b5080781b0f0001080800fbb0047708032080017b52c4ec80480800aab00169c8024080037310061c801208103cd002330802a591ba4002838601c004a,
  0x8070a5000250808e0800065080010f053c65001e0800161a02198800c080811900516080980800a49004a5080a61444d4001e093378004808001fd948e58807401d410002a01d434007c48f84c016e08006a3475f6884e0274758002408002390063c0801879b1500014046fa80060080280700f928802208001f704adb4800e2795c8000c3ebd500036b0ef0c0034082e04300030c803008000f1040ecc805c080024b04d9cc8112080017f0541e0806e0ba8fc002208041f30010808054080138b368f288122083000500065c80060dcef8008485e08000222f4b340056080183702f5d0803013bb30000c3fbee80028080006b080009703a72900e0085738020801e31803a808198af000348805008061cd000a7880660c508400069624d0002a4048cc005404a51c00180809ba7000814800a050df0003624d1c4000601b7980020,
  0x4fac34001808002e37dc94c802a08f52000180802f11006d508060080122b00b130801202199c00560324a0005436f59800066aa4ec005a08016a9017308801802f048002e080067f0318cc801e436530004e0807d1d000594801403574400160801d53000fc080180800529009d50800608002dd334c14801808013f90ce3348038091d5bf000034801008078590036248048aad90c006008091030015fc80d20481b00020080bbdb000550807056fbb001e210d92c001009280ff00003c820a080049d00805882c62f4e440118080c6550007ec800c07617c00e0081aeab0005ec80160800371007788800208079d50016f480d00801549007cec8018080160700c3e4808008241ed00061480660801459046768804c080189d1377c08068080b2c700061080180801d9f014e408010c46560002608006490058048006080040704cd08800a129b64009c0802173059d2480260c2cb00150,
  0x2c710400c008000df04513cc01c0814e5d0002f4802a80d3d800a40803a7901e89081020807fcd00023c813809367c004e0800de51492a080340802d490058f88008346a380366974134002a063028004c08025810b71b080120818c3500009c800c0801733066d8c800c080163300258c803c9259d401ac1aeb7c02320801279003cd8804808aaae90000a8807e10000f113cf2c802c18e80c00400801c3d00156c8006080139122225880420800c83862e3c80a80802803000a74801a061690005eab087c0020065be4004e2c6ee8005ab5467400e20801a4d0020a0801a0803121000ba4800a639b88003e01fb5c00100807b1700024c801a59ebe8001e08013d500abd4805a5ec49800460d90d400240800af11efc6c83140886dbb00005c80d805faf403c643ec2000cc08003cb01b658803a08004d50b6f4c80740816a410012648034080267b0032648090,
  0xb798400b60394a8004008001af08001c1066df9003808023290aa8b8805e08103ed001a4c83de08001fd080039702208100b003a2e000420800161040664809608013bb021110805428fad803301ea52800821c1f4c005aa7f2b000080804955000a6080041988e8000c05a180006208040a3017a04801e0833605000380803a4bce7c005cb4b6fc001c6cfc3c004a08008e900e42880040800097080028706c781003e0bece4003c0801b2f014bf4802a07ec0800a008011d13a3ed88066080357b0035f480e408003fd02d57c83b4260d54004e0800d4f048ea080384d01d0045a861504000e259be0001205fc6c0016080010708001b7197011006209502400049ede1c0026081c175000608804602997c00322139e8001c0d971000080802f0b00218080cc086f18000a082fda30000cc802a08000df010f80802602a25c002408044ad00190480b4,
  0x80181d1d0aa0851c040d08000c0f3ef000282a08400012080326b000564800c080032903542480060800a7500db788032114cec002e0801a2d10fb48805a08008a500242480300807ead006fb4801e08054df000858801a082f8a30000ac805208008530020d08020a5af90001c081daa300007880183aea9800149027400028133d1000360815113000d44802c08df12d000044803a080065306f2e8803c083f3af0003c0807202154c0090080abc500306c80d208001b108006fd00ac3900d408001cf2fdaf0803a0800481003324825408010c90e9d64850403412400dc080009d0800115028a1d005c08010033b0254800c176a5c00102ba25c000c0841a7f00003c8002080006b7c680880340572a000060802dd300279c802c080b3c500041c8024a4aa24011a080251301e4c0801c080021d062a488020080152b009548801c08021e910a8b0800208003730072a4801c08b168300003c800c1dcb5c009608006a301afd0801e,
  0x80009728b4c883c20803eef0005d48052080024ba362c0803c085296700004880180801b47024a08801e4046ac000e08029f300f5c0801001a8e000fc053a48003603747c002c04c3b4009608009a90018b880a60801bd7000c548012080024108005b3007459003208050ed000584804208005cf49cc60827a080298f00384c80264335a00030080f0f10005c0802e87bd0c0054573714000208004c7112da880164b09fc00240800d033e717485ba0312500024080007103941880540d3a200088080100f0357f0808608055b70025f4803a5a3450001a0801e4900644c80c40802dc70297cc80142c2d2c006c0c11bd1000004800a01f3800012083663b000384803c465474001208664f10000c080e608011e700f584809a0805c39001140801e03129c0008080150b000e748028088cc650000b4804a080017b08003ad02d25100c63a990c015c081a02900071c8054dac05401140804f870013c481ce,
  0x8000ef011d2480c808007c303110c81246616ec038c08030a900293c805a08123bf000170807c05707800064e4a7c004a089018000a032cf400f6080003507f15881ec100002907bc00816a106eec0006101fe0002e08002590559448074048f1c00300804ecd001f94801e15cdc0003c08004a31647f88016080727f0008ac800e0f518000764d7b34001202b4d000506f8c900346080032b00c144802a100001d080002f911e5140020804bd900f6d480b408003710fc32c81020800455011a80807808000e500fb90800a100fa4005a080067f00601880542b0620010a0826977000064810676ec00001a084afc01e60802cdb002000804008000fb08005e700f181002a080002906bf94806c0804973000f9c80aa0800dbd07090080280877ec1000030802c08032c90067a880160405e4002608023f30180a0801c0800e57074a18800c08067310018f0802008009eb8205b0800628a3fc01ae,
  0x80010f13e81c807e08016190460388014080217d01d4808066082694100026c82261ebfb8006807314800128ab8b4025e07daf80154022f500024dae038003623e2b400381fc7bc000a11a0d8000e063a7c0054080317f0039d480280801237002c948002703e4000180800617004390802808003130453c080900801ef70008a08084080065b7e62b8809e088c75500001c803a0800c6d126df882d2080007108002830b80dd003408000d3075d5c805abeccf800540803df301530080840802f7d00340880a208017f3000e7c809254edb0001e080468102a73c804c5466e4009c0a38cc00aa08072fd01abd0832e2571e400d20804801007c5080260804dfb00556c80660812c6b0000e88042080006108003a9048f95000ab5518000260829e130008e4800408128dd000bdc800803de8c0028080035b0219e4800e288dd0004e0822a7100049480700801c2b0965c4800e08009850018088082,
  0x800a9732e16c803c08011630076c48010086341300003c80141ef9ec00520800713212bf884027a492402b84ed854001abb10c00046992fdc00122a08d0003e1663040004081dff50000fc801a12897800126f742400543bd2840066028f40000408000e50a4e6880b6b7fafc001e08000a7080051b0264d10052082c6cf000bc48012080181d22846880d2080007f08bf7480bc08004190096a4802e0800e9b011d3080080a4440015010222000cc3efab8029a104c9c007c08037df002e5c801e080032902da2080b60ca3cc007e04391800280ee098015602040c0008080092b0083a4803a552d98003c080089b228b40804808100010000f080020809cf100028480a608000355761e0801ab8adc4006a0801541000f78806c080020b0c6d80801e113cdc002a3a7af002a27240c4010c02d684002001f27c0058,
  0x9da6f40014080713300146c802e08003290061c8807e092874003e0802d49009d00804253990c00520803481002418804808017bf00fe5880380cd9a8002e01bec4003c080025f14991c802602b588007e0806415000b6c800601d45000c6a33604002a01bdd000640efd7800a4082f4d700044085fa08017a50019c4812608009f5004b8080168ca0cc00ba0800269049020801208001df24bfdc800c080109d5355fc8054352554005406614400361635180012167ed400360ae22800361b2fdc002008017950796e4800c0ea55c00588b4dcc000c081d0f300104480140802f41011f9c801208017f30192808052043914001ac9c9b8002e028a04001e2489d0006e77bf4c003a080055734cd40800c144f78007e08000611148c480481135a4004202d108018852e068017e06258c0020,
  0x800da301419c8024385464001208000a305cc70802a08002650277a480120fcb580024022b9000240843547000078801208671d10001bc801801cf8c0042080555100dcb0800208005654fdc2481de080c3b50026d0802a753b0400b44396bc000223a7f00030196270011a0800269028144800a3bf568003c263df00122080f7550063ac84ba19f3f800f0080022d03e02880020a8f44002404e944001208001cf024cc8804c0e9cd0006ca10fe800060801b9d00138c80480806ffd0004ec80300b07cc00382b4a64004e080019100953080060813c9300018480520a64a00014080020903c4d880840804787000c70810607babc029032012c000a08009498ac4b0804a01b5b4000a07dc280074080d523000e6085500800d8b13fb00801e0825da70008348048031f5c0060080009d08001af2eaea50002458f30001e0816a9f00076c801c,
  0x807e41009ab48084084149b0000f4801e0801a3f02d740834e080acab00196480ea080286101d81083460800ac152e984800c080bb4b00a05c8012080037700a9f88066026ab4001e08013d930a8008044080065b08009490026f900880800709002fe8800e69ab6400302000005b9bdb4803c7d0b7c001c3ca3a4002c080040704f8f480e802d2ac0012080008b066f90804e080a9d90004748048091d040006080ea35000198802408006170027308008103ee0003c080a6c100021880d202f5c4001e0801127002578806a176e7400020800ad90124d0809a2166e40008080207d007a14801606684000546d6db8000608047dd00060c80565f01e0000c21471800ee080011b5d530480180bbac400620804021057b3882d6aff63c00d2080116929504885e20800b030020cc803a01d9d00062081f12d00008c8030c9e4940004b8c3bc0030150cfc00441b48940010,
  0x32460005a02a9540030080c6b3004374804a0801b0507d7e880760891fc00a4080832d0019cc800408c664004a080af9900047880100822aed000c488056080546b00171480900421dc000614f15000040807d1b0001f8807203ec040060081109300024c804208003f502bec08026204c8c003c3a3e9401f012f41400180800425007d1c801e080033b005d3080660810525000a44840e080089b1a14f882900804307003bf8800a0807ed30005948036495708003208001a302d70c8034083506f000204800e08001b7049940800c035638001c08027730102908110acf5d0004608003d1165c9c804a7464700096b785dc0004080e717000414805408002f50191ac80300805297000564802008213e30000f4800c21e9fc003a08005cf03226880060829c230000cc80b4156bc400240829dd10002c48014080f791000164804089372400060800b1111536880301055e800aa,
  0x7e0f5c001609ed180044080038b00ac90802a308374009a080009d022f0881443127e0001a3141a40042756db80070037008001408002a53969a080120809a25007a44811a0800355034658827603a2ec00a0050b8c000606765000420a2972900000c802605d88002f803717000e41b6318001212bc340068080bf71003e1480242becbc000a080b1a9000798801808004fd007cc881040827fbb000c40800a081f3bb0000e4803804fce400228ddf680062080010d02f83c8028080394106f0cc801802891400ea08002f90e2b60803e0f5fb4018a08003e501d730805a0804e0b00036c822a0997e80022d398cc001a0cde500060035e90004e0800d3f0017e4801e253aa800284873680062080c5470064b480127a0c800552080254f07768c801c05169c0002089c60001c0801d39027c488084,
  0x4ffb000440801f9100966880540802f7d007520807e0801afb01725480101650fc002c080094f003f948018081a101000254806a1094e8003e08046a9013d6c8022080007f08003d108a28900720804d27002f348068bf6e64002e080319f000a6880380806295000478801008006d90cc588832080f54801920800fad021f8c84860303b800129e197c005e047c8800800804ad5041f7880228db6c400304d165400060802b330023588018080007f0ba5588098080060d0299688022d91c34001408007d303a02480100ade8c006808007278a6c64801e0803f41000b30805a0809085009b248028936fcc011417177400860800f17036278803c643760000a08000fb0e0c948014080465d0006dc8004080031d00f80480f2081bec30002688294048a90009a80dc2401ee08008f562b900801c08003a1009df8803c0801669000c30803205d05c018415078c00549fa79400ec,
  0x32568003c0803173092af0811c0800a1f007028801c074b8000bc12ffc8001e0801b31004184800408001c100ba2480060800f250130f8808c03f9200586be28040008221d34002216adc0001435a808001c08003a1093ba080fc08006470448088024a83ea001380721b000d4022ca80054080f319000260800c02406800581d77c800140de5f00022080011b08001eb020605002a08007cd003a088018080179b0046088006050cac008a08014e71b9168800c0820f4d00015080800a59d0001204a4ac000a08000e5080045d021f49004a020b7c004e0811a73000428804ca833f0010a0800f7f002cd480d808ec3f300001481b6082e89500034082c8030cf001100800c8376153082c2d02f5400cc1e88bc012e083791b00042880224d2fa400060f5f58001a05fe9c000413995c001408017f3022f1c804001a3ac002a,
  0x813b1d000bb880ae23703c000808003cb004924800c2b003c00060808ac100089880160804b40002081b1f3000098809c030ac00004887898013292f07c033c088e211000024823606cb500024087a84300002880940b2680005c0dfb38002a05ee1c0058080069d0adb748018080a913001ee4807e031b7800200f77c8002411f8100034081567f0009d882b41dbfc00060080017f08002e3009e8100220a7715100000c80140802e03009e54800c080163302030c81728f2ba8010a080229d00f80c811808011e70375b4803008018df112aac808c08007790b8bec829a3b5dc80058080ae6b00913880060800599002bbc802c02152400280ac4c400240824f7f0007ec8024080042d0063848176092078001801d438015a08004cd00350480f208000f10d408080648f3388000285cdbc000a76db20000809044410000508052185f940042,
  0x81858802ac0638e001ce080016715881c80c009e98400a0080023b2c613c800c0a8565b00000c80140806fd300dfc480420390800078165ad0004e54eb7c00100800d035df42c801a099f20007008001eb08002c5008dc1003076782000a2080049d005e2c80a80435e40048875364002406bd0c0020086c5400768cba580006b5ee34004e0801139057d20803e87403c0064080b5af00342c801e088440f000060808a0800083023a9c80420be3f800c00873687000078810216374c00843a320c001409b45f1000014801e080058f032258801c08294d900006080020800175080f5c80340801d69002e5c801eaaaa0800d40604700486205f4c00a20203c000280e80b00078080045508004cd005d0100084f5c50004208012b900556c801e09ffbd900001080d608031c300069c806008664b100015c8038080316d00af7c80dc0197dc0132,
  0xa48f20001208004b173125c804e0801c09010b60805006674000162dacbc000c3c5a54001208003050214f8804803ef28001a0802f290055e4800c086f33100008c8018026c24003a0802e85003108805a0c2f040056080006705e7a88004b26d70001e09f4e3900000c800808029a10ad674800c08010a5111a54801e0800b03004cd0806c08007ed00d2c880280809c35000348806e01dd440262064c0803020802fed017d04801c0fe37c002408df8e3000054801e58fe780032b24c2c00dc080aabf0001bc8300224f04007e0899c2b000090803608018430c72b48032985a60001e0b41fc001208b6000046080038f00a01480080800419038e9480460800a8b007cc88074315710000a080144d251dfc800608000650305708036080074f002e44809207e2c000160801127117c9c807e080160901c578800e0800aa900f97c806c0802fdb002e54810e0800779002f088108,
  0x366de8001c04e330001a0634040022a4cd7800200411b8002a08095cf00046c80104f521c003e0802eb1014ac88022033ffc003208007c3006380800a08012af01e2ac800635dae0003c0801f7b011e688012080019108001e700b0dd00d8080df99004fd4806e0802af102b20880a6080091d118d34801e080010f18a650800e0287ec08325d2fd0000808006d31389e080220370740008080293f01cedc800690c340002e08210710013a480861581b800d6117624003e09a63000240803653002918801e0e95fc0040080236b014484805a080047f125d78801208006fd77d78c803208032a7016ed08024468608000c08002e730d4f0805a08030910108ec802802673c00480821640026080999500b810807c080548f0008b880ae24cf3c00a4cd7824031805cc140456088a4ab0000e8804c5388600072085d94001e0803ad5001c808030,
  0x8142db0000dc808a01e5d80018081363f0026c88024031960000613d794004008083d500f8c4802a0800ae500f3c0808408003d700a0688030297f4800900803a1f0354188012a41c84003202b0d000c43800003910af881b00805c0b0133f882880800a81011748808455d25000140802b130283e8800c03c6d0001e0446cc004e08148fd0005c8808208002dd00803480120809cf1004c508132080282100608482e2cec32800bc0800035080064907139100a8080055d005380800608003f50247548022080048108007c90056d10050080398306f35080340804b770007f8807a08006a11871cc834808cbc3f00007c805a094c5d3000010802a0800fbb05edb4800608003710079908168080055100fdc0806c0ae028005e030a140008080335b00071c800a0803b7b000438806621f45c009609fa50001208000710821f480840809e6f000504807e0803c11032dd8814c0805035001db0810c232a28005008001c9016df88048,
  0x8002693caca0811e1f0194005009b35c002a059630003a080195b22d5bc8036080063d00f0308054080009508000a3ce60b9006e06d39c000c03184400700b4eac0062080e4190005f0802a0b8215d000004807e892ac00016027ccc00cc080cf65000fe4800e373820000c04daf800ac080002b08002dd359251003c019968007803cc4800600ca1b8007a01bcc401b02d0304033608004cd007498816e,
]

theorem S0 : RSFrame.seg 52065022000000 52065022998260 0x410400000110500114000114100000414410014410104104000000110004010004104001545004000445510450410454410115455544551154515555114514551551554514555551515555551451554555555515545455514454451455555455515514555554515555555551550555555555555555555555555555555555554555555555555555455555515555555515555555555555555555555555555555555555555554515555554555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065021991808 0x0 D0 7522 = true := by decide +kernel

theorem F : RSFrame.finOK 52065022000000 52065023000000 52065022998260 0x410400000110500114000114100000414410014410104104000000110004010004104001545004000445510450410454410115455544551154515555114514551551554514555551515555551451554555555515545455514454451455555455515514555554515555555551550555555555555555555555555555555555554555555555555555455555515555555515555555555555555555555555555555555555555554515555554555555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065022 * 1000000 ≤ n → n < 52065023 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065022000000 52065021991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065022 <= b) (hhi : b < 52065023) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065022 52065023 RSData.cov b hb hlo hhi
