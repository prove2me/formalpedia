-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999777
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:54:00.72357+00:00
-- url     : https://prove2.me/submissions/b2023476-7ab6-4697-a9d5-32379c0f145e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999777. Every even n in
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
  0x22ad2400a208a0e770000788020076298007008b1c7f0000188050700c2800760802aeb0077348002100408001e27cf44005408004d5002efc80048207c400120800f0700cbe8803008001fd40d898803c0802ae30c1410800e01f2f40034086386300015c8036080009708000a30540010054562e780066080035b15a86c8068080b82b0031ac80d60800cf7005d30816a08023f3000f04871a053b780006799c040016080727700645080a86b77800024347fe8004404cb70003408007ed007cf880240803481025800806e08005a75bea3c8028080003d21591c805c08028970078bc803471685c000e0800af3001988808808c6e8001a523564001c080004f049a4c80420801a690a26a8802c06944000040803659015ee8801208058730040ec800802d73c0006d148980024080138b08f6b0807c0944e80056080ea6d004114800a296d780018080022d08002e700aa891628,
  0x382480034091c90f000030804408006df0800757003369001e08393c000408001f300ca14801208097370020a080200800a131b7160800a0803e090074c480560375a000c6100013301fa148022995f100096080121f007af4800c080004919c25480a81443fc000608002c505c190846e01a9c4040808001390a1844803208dea4b000020801c0806ee3000c4880060800829011e448032032018003c0ca900003608020290008e4807608149f3000528800e033a6c001c0802069002f04803008003e508ff34800e0f3e78005a08342770000748012080007f02200080d02a7ce00026b02574002a024a400004082247b000378801a0800101010f7c8016168af8003082ae38000e03b374001e02c960004c080010f3a5e5880180e446800d808001850a4da88002081939700021480303880c4013e08005d1002b28843203c8e4033c08000fb01769c807008023030008dc8060,
  0x8069bb00d604800408057a100051c80120803413000d988078080056529fa1880a808002f501d7d880420ae324000620d8e8000e0832f4003a080064d0025988050080204700e968801e4aa6bc029e080033d290d30841008000950274308010267ed0011402ec680090074aa8003208037a90228ac80287c11fc003c03e43c000208043cf00c508801808000e904dea88018023ba800161d6064005008004bd00b84c805e0829cc30001b081020801f4b0010d4824089badc0114cf6d740044602644004e080012512b7e08004648a0800620802eeb006a848010094cbc008c08001f30bcb1c802a08003fb00f028804eb728cc000c08052db00d9e4806c1cb76c000a04a568005008040eb010448801808007eb00c958836601b1940096190b2000100800b8d15f3c080b6080a11b00b2848090038494000608008e9023fc8803a0801b590008dc803e,
  0x8000a356e53c802c0818b3f000ee480120813c9900078880166a2edc00aa2aaf88001808016e5003208806014eef800120800a6103155c801e3b589800ac0804ab1000d50806801d900002802efb000840403f801a6080098969a98481a2080007f042108821e364bbc00fc080a5cb00137c80249d16ec007002055c00749f7e7c00ca08004d5008ac080da03df24002405eec4001c08048310003b480022289f8000608000a304630c8016083794f00009080421015d4005c08034a500a8d48034082d4ff0000848066080032b9031e081581652900010080a5a7003bd080304dd8d000320844e7f0000ac80527cb79801fa052fe4045a0808eab00c7808012091c14006e501880001e4aa6f4004208003550086c080040800abd006588801a0ffd540028080011b0c4bb480140c80cd7000004804204f01800720801b3b0026e48078,
  0x80cca70043748012135c90006e080020b08008db006cd50012033f7000100801127012c308018081b11f000720807e2718540042226aa00002318d6c0160081567f000264801e0805f990008a083602c78a0000e080085d005f0c802a080840500467080d2088ff7100001c80a6057a8000840800283073d28800808004b1006c98801e080120d0157fc8072079dc8000407adc0023a080246700351c803c23423400140bbd2c00060d6d6000408e0ce00038028a30002408065b901af688016472fbc008007ddd4002a1a31f80082074cf40276080494500dcf8805c0800d130104c08006080049d02e25c805e222c18013e08026d5001b248038136ff401f66ba4e0008608008e90079e4807e0824e710006b88018080042707f29880a8036dd80154058fb000d8080238f00c840801e9e8d7c00060800ffd1438f8802c9053e00016,
  0xfdd1c02dc0801ac900adc482ea0800611046820803408cc4e1000048804202b974000205fd7000280637e0006630227400120800eed001d1080c20804193002c8c8036082529b0007c080dc0e40d8000c080552702fdf080321a1d64004e0809b2f00b5f0801620f2ec009e08001cf014a68810608000251b9b1cc07801e3fc006e0800617017cf0809008036d100fd3080361056640006120658016807382800be09711e700000c831e0266d0001e563c340008366d340058080a6b5000e7c824e1a23a800160800101126a7480f801d02c00ba227e880028095d663000018807808186e5000af8804e0804de1000b94809e03a57000780807bd3004e20805a080817f000a3c80220ae1f800440b8ca000604a13a000d20800445007f24838e08014710e2320802a0821097000ce4802c180000b56729c803c0800ddb25b1f48072a080580022,
  0x5d8e4010e0802077000bc0816e03918401b0b7bf2c003a08001c100e3d0805a0801e950061bc801208008ad00ab48804815e3e8004808052190043c88014080045d0ac0708016028134001e302ec8001242155400d4ddb13c006401ad84001a080035b01004080040800cf7035fb880420fa08c000c085b1630001ec807401b59c00fc08023dd002e7c813008034c90095648150084d82b00003c809e08000c5094880800a080e42b00216c8048088dbe100003c8008085284f00002c8040c156b4007e0b50b003440a64a190000088094145f200080263c20000a08043e700038480181884e4003603e5b000200b15300018cbf0800042080d259000b5480d00800641128a0c8018080042708cf3481a6080247f000ca080600801fff042fe080541023f801a40803c43001490809a1da7d40018080031d827fc4800802af44008a08000b3063608805e,
  0x20d940054080205f002494802a08001fd220c40804e48023c0046114768000e03e39c0052080092f101ce8805a08299270003b480445ff38c00661e6b500208080002b08000b505874101be080460100240480fa080875900d6b0805008acd8100005080c608071ef000bb4804c8d702c0042080263f0025f8808006caa8002808000e3025938802408004c1258cf0800608090c100a35c8002080c7a50027e080460804679031be4807a08001d30f03e083a04243e0001e03c15c00080800ad918b6cc810e080036d015a18802a0800d87015f8c801637f6f8001a08029ab00346c8030080b26d00202c805e22e708005c0310f0005e0950f40060080062fbd3f548230175514021a0506a000140819cc900021880120b3074006c08006d340210480280803139000894800e080178d005890803c27eb5800340804b13000510800e08003b30456d480784eb48c000a2c4810001a,
  0xbf74800a8a42f38003601ef9c004208b81930000a884f8092b080030662958000c0802d0700159080020803fbf007b1480060800e59004940804c0867ea900004880e40e84a0002008a5191000020800a06843c001a0800eef022088805403155000780826c000c608009ef1459dc8006b364f80084097d600004038ad80036080186700f08480980800fb5034454803a0e31a800a408005db0aedc0804e269044009608000e908003fd02d759005a06c67400760d8228003c46b420013208001cf395fdc821608003592dfab081fa0800d010106cc8006080059500b1d080e8c0768000d20a46bc900000c804840512c003c62637c00540803d8502807480d2080563900ef2880a408002a501984080061d3ffc002814e26c0002a80160002a0854b51000094803c08035a1000b84802e080143b0032b88138080275f02a9188018080078b002cb8806e,
  0x827e23000a80814015b20000d8080132730067081181967a002e4082b4690000e8801008061b5006108805c0a778000280812faf0030308012066a4400020800e5d0035c8801e023c540030080854b0008fc803003b29c002e0801bef0fb1f0804ec967440038de026c000408001cd0d40648006026c70019a08324a900016c80220800fd90588788026080de830012ac80906fc16c035a080add1004fa883780269a801260e18bc00d6165db000320302540036080089f007840800c08002e7cd58d880760c552c002608889bb00005080402a0cf00018090fc0001e073d1c008491341c000eb619e0010e131f84002e1145b8000c029070000c08014e308224880448056d00016081b4970003248012504120004e0800161080023904d79d00367f95d80086be720c019e10837001062e58ac0006,
  0x803c430013ec80540802ae3000e94801e08061f1000a68804ea271ac0002020e88007e08019db0179e4800a0800821020c888020080013d0937a880100801fe10456488050025358003c0825100018400000282cfc0c2c20800049080031304b50500480fe22c0014267884002208005ad4384808036080260f023b5c80500807fc3001a7486a006aa9400120800dc70b5ad0803096a5f0002c080686b000ba880040800c310049b0801e1e900c003e08104530006b88058080000d1b4b18801a3ae3bc001208018770b5550802a0805dad012bfc803601b6d0000a08016d300105c803e080203304ed408012084522d0003048004080015b08001991766c5006c0805213001e3c80303358d400200359e401241a91b401520c7b50010e0806f2f002e0480de08068ff00036880060807beb003194800a0eb4b800b416b990001e2bf98c000670147800a813e0a800800800b7b00d0e8801c,
  0x8068d70020b8837e15e3f4010e05e1700488046160001e08200ef000284801008121210000e480380802ac5040364808a08145d9000380801e053aec002403dd5c0048331a4400120a6aed1000008800402cdc0002609f524003c08005cb281a04800412d88400060803ab7001248804e0800b2d06be5c80660800359027600806c0806719000318802001cc78000c08013af002e108012392f24005402b4b400720921e0000604d98c001008053ff0290f48020c4177c004e08d7135000028804e06e674005a0800fd102718883ea0800841178234803a0815aa5000480851e0800aab0052cc8010081e45d0005f4809008066b9006864807e04771800120cafec003e08009ef0028b880040800305024de080c20470fc0030080014b08002d7070d8d000408629690000fc80180803173036d8c8002b615c000123ce0fc00160cce70005408000ef01c2a88006,
  0x5d69000c00e2b30003e08149e10002248048100003dcc2b2480100800eb703e45480c273df60010c08008a500211880baad5fec0066048a08005a080144d00abcc80189e4ffc00b00800de700134c800a08404c90000f0800208046810004cc8078ca225c007ec69a4000602a8480001202773400340803bb900195c80562aabe80082080179b000ce480480800d1f00432c82cc05c11400aed21fc001ce1060dc01023ac36002641c2fe8001005e6c8001e080010d08001bb0348b500a401b87400220800dff0010b0800608001e70089dc809c0803e63061ecc809008009a901251c804e844350002a080115900de0c803032b2e4002a080a1750004c8801a0800f311e89bc800a08003b3046aa0800c020ce8001408075b5002860800a263364000208048e5016f4880106ec9b80050080732b0004d88058080177700319880ded728b4008a,
  0x100002f46691080de03a39400060805e2b00c0f8806408003f51cbf608032a70a1c03d23e5088002e08003d7004734803008029d701cadc8026084592900005080480800d3f001640801c22cba800080801ecb030218805a080e43b0006bc8028081370f0007a4801a0800595002840803a0800fb503765c803c2e43c400440632cc005e0cd53000b40800b5d015288802c45f5f0016814c9800010080004f080009503a6210104050af8002408000e5080015109b2d100ea0803a6d0049b48324080017f08001d30f0be5003408003fb0470048020413d8c000a02f3b800029ee43c005408620c000c0ca4a4004004656c0078084162300024c800e1b55280034080017b318a80804e08229c100123c8018081dd25001a9480ba080005304eb4080ea080c37100024c8092080bb5b0018f8838a30e0a4000a03f72000602167e0002a39e844000606e10000240f2a480054,
  0x80e893000dc880120814bf100033c808401d45400546c1b2400060adce80024080121f46adc080083ae1f0000a08001a32559e480200801607057ea4800c5c7e8c01864f667801960800293080030501aa3d007e861330019a0bd109b0000048378577214011e08003290153308182082c2ab0000ec80040801981248b2c8014081473d000184801608000ad08001bb05c49100541a51b8001e221bec001a4cad8800362df8140046b547c00024037398000c0fcba00030080006b08000b30cd501007208003ad25eb4c80f0d0d5bc004a29b49800b80214680008080139100336880220804bf1000cb4801808000ad0bd1748020033e8c002a63fc20001c0807b17001158800c080b1dd00b5b080060808ac7000e04800201aa40005208008dd02f1e484c2755058003c080491f02ec20801209bdb4003e08089ef000c808022107e7400080aa4ac001e,
  0x9cfa7c00300cee6c002a080160f0201208064080082720ce9880500800133017728803408014d5003b70800612756c0042080169300c480833e769c3c0418069054016a080101f03fb00801038c1600020a12a6000840800a4902045880040800241028c50804a02e73c001c02943c006804e19400720285b0001e08487e10001dc805a050ba000280812fe9000f30805408007ed01ed6880020ad63c0088217f14001208000df010e3080420803413005e5c80260800175045260801008002e79e3d00802aba37a4006c080d58b00714c871c0801fe70019f4823407bab4008e3f952800420805eb7024b94800242a0d0003c69a2c8000c250700006a0803857003c3c803c0800527007e54800204bdd0004e08019a324737c800a0d4d000012021aec000208002932f9f18801604d3f4004408017cb19eca480180801c190022048046,
  0xb40084003c083a51d000534803c31c764009eb09fc8002202d534001e0805125003d38809c080368f00348080120808d01001704803e0809cbb001720803402653800320800ac1003314801c5609640084080153700bb8c8006080245f000fd880060800af332b14c801a027a88037008000df02c178809e080259f005c54816c28d88c004e08046c9009d08800c47796000c8080f2930004d0808e08001673119dc81ac1ab8ac01483ade8c00080804c4b01235c80423fe3a8002e08005512bc884801e0800b1b03a7a080c2080277701f21c800408002a1008f64803e0cf1e800540800b29002e70803c080052f0a60d8804608054910009b480f03f46a4005603322000760d1b4401d608010510302a882522a55f400ca6a86900036360ad40002083d6a9000320801c0f92e8003208011c300367c80880800ddb04818c80561035380034060a200026,
  0x80019900e0608016117fe40006080586d007c688098020918000c0800b65002320808202b734012206557800120802eb1000514800c0819e31001924801e0801349009f20808a02b214024425b0fc006c776f1c03180801a3f000ec480de080ef6b00018080f008006d31f1460804208068c50007d4800e080120d0656008010080390102ee60800c08299570000788030080017f00f648802008022b7045da8800c0851125000130801e08034ff0009d4804c061824001a0800175192a7880c6583394001008006a1003c0c8002067688009a08018e50009e4800e0802f11014d58800c274390010817e9a000900800b93056e4086784d2d90006a0ebbcc00203ef81c00c0067294004606e7f0003608026650222e4805c4233bc001c0801a35000bc4803e08033d3004bc880300af9561000008809c131a4000420801db3066ae480408033ac0024080119b00e4fc8048,
  0x803263003d2080500800925001b4080b40806539012338810e0800371004a0c801e072580001e08411b900010c802a0800139027bf082d00355700004080016f2e03088096080490d000a5c8008ad84e4009408000c502646c8054080029599e2bc81e0362c64025e080000d08000116cc3c1001408001610160a8800c20ea800030080b0cb00212080660800af30015bc804c0802ac509839480cc0834aab000084803208018b300284080a60d377c015008008dd005acc809c0806c29003ffc801408000e9078f1480945bc8b40020082832d000794805a08029f3003958801253702c005a08cf60b0000808024086677f0000388036c74984000c08056d5000424801e0809ba1000d48802a08000ad080028d0185cd00063ff6c800540800c31021650824402bc98039e06aabc00781dd95c002e79c560003c080026b0248b8800601b24c003c0e6e740068071ccc001008001d3071e44802c080035f015484807e,
  0x905f5000600807e7d0003d0852208093d700028480220996a2f00001880300e1708004e080078d003fe4804a080962f00185880e808032b700694882060662a4001c080017508002c502ac9d0014042554005408035bd06fd1c802408000fb08002090208dd0022082142d0001088032132ac4003a05817000603f15300084144ee8002608016090379cc80281820dc0032917ed80028080015100b7d8802a0800d8b0cc45c80620800107010c608010127740001432a8780072080013777437480c415f7ec02a80800821006e248010081cc330000b480080802b6f00223481bc3b18b4026408e483f00002c801c080069d11555480a20402300068dc65a0000a0800a310397448072080035b010b18802008010a50088e880a00801dd70075d880426a791c0036518838005a08264050000e4803001c83c008c25243c00b41fa9740058080006d080009d7a450500360702a80054,
  0x80002f080007f20cb15000e0db3700058080016f417180802a08006fb00291c8018025434000e23d4a000e2043164008656e090008e0801ad500399c800808028bd0124c4805208002bd052a40801808000b50353d08006231f6c001a1a41900084041368001008001b702b338803895f4b8002208028df000aec802a08039790005a0808610dbcc009408008bf0235a4824c08011f500c24c8186080637f00043882fc9d17d0002208001990ba474801e08468e5000090800687017400b00a8fac016c080163304754480120a7c2801340800bc30b5b8080040800b158a1398803c08002b30b760080383090d00048080006702c900803c08059e300087880420ca5b4700000480280801a4d04e15c80140801537010ae4804c0802c390020f4800e08191170007e8806a0833ba100020480500ba3f40022057ea000ba19383c00080801c8b0046cc80640f654c00080794b4008a,
  0x8081c7010be4804e0429d801b808033a1002908804007f33800320800cb500163c804e2cdb9800221a38a400560ef0d80064080092504803080360800fef112a94801a0800f25001db0800c0a7a35100000880a21887ac009c01b47c000a085ae800788d8e98003e080152b003364815408a7ced000024809806dae40696080139f09b398801c08010a30040e0802a01cdf400301bcc6c0086080008303c760803a148d040012080314b046878800c08001754a85308048080132d0020a0804208002bd076cec8056089095b000070803a798624006208000ad0622788040080565d0015d8805008005cb002768802e06e7e400080800223028a84801608004c1045d8081347ca2d80004080021d8855d0814c081c0d50017088268028488006e09860c0076084d5cf000120801805c4f00020080668b002390807e0800083030c8c80a8a1ac6404320923805000040803a,
  0x80035b01349481f2022218000810b178007c080a47500033080da08001c10180c48030189dac003401f464003689be7800060809a0f00ae24802cd71a9c00420829591000140801e08007eb080080500283d00220817a1d0000c0804a02611c01000a4b1c700000c8044081e38b00109c823269fe40002c30dd6800be081f13b00044481ee080010f080013712f1d100c66287fc02a6b7c788003c0802b6909bcc0807046a0a000aa08019151f83bc80a008093ef000f3c801808000a71b2154800608002a57af0d08014082522f00089880700201a8001408000ef02dce0801c081037f0011588014041f0000162292fc00120805f7701f950803c08630ad00016880620800b57044bf4801828597c002e080015b02d9a880480b93e80068080048b035e4882920802fe70764c480a201bde001b20803bb903d424829a4901c800ee4d6a6c000c08025d9020844803673d718002a,
  0xad42a00102360864001a08001a5080026b045029000a08002d700ee8c80d4080062f05f2e4803a080510d004938818801c9580124d72e6002a8152350004808018f5001f0080366567a4002208072430008d0800c08057a103292880300800c9d002a48801a161f24007205864001b6080250700247c801808075970001fc807c080040704a274802a36d5a80026080017b04fb3480a608025010035408074029a6801f6080758b00636c800208003f108a6b88040612168000e080377f0384ac80304c7c8c003a08036b900b6b8803609dd3c100000c803c08021a100144c8020080771b006424800a07be40007408d9dc50000288090091f9b90000388010080016708008ad00bce90104080062b00d7508048084a2f30002008198046af000b20801bbf047c94839e08013d900517080d808000b308000b501d3810028083bd5b0002d0801808003b90a98008006080127304ba8c801808001670145d480420b6940004e080080f08008590028a50054,
  0x80d55f00016480240817d110007e480700514ec003008092410039e4802a080094f00aa7080240802291007158804808851800085f4dd8000a42198c00480874ff50000b4801204314000740815b77001468801c1e4620003e14f0bc010c086760f00005480600c8dcc009828e2cc087c080b04100069480840807ea7000c4c801c1b78fc00020b4fe0004008000a708001fd02f6a10038080187d012e50800a08028f7002dfc8006080161b12cff0801e0802285012ad4805007eb440004080075500ae6c803602b680002c0800b231ad66880160803dbb00fc9c8008100015b0273dc806c29c0fc00820a0d70003008000430480f0801a058e7c00100803f5900297c801e10000972a80a0803608010bb06e9ac80380824daf001144801e0800b89601328803403c120002a16c404028a294d1800a608000c50800139068e5d00a8020a0c004a0813045000cb88010188e080024,
  0x8ebd4006c9aa77400a62a0438002408007eb85476080a20848ed5000054802a080ef27000888803602297400aa08002c5022318800c080057706fe508036bdb954004c080020b08003d100ba550314024bd403225b9c8001020800ec319d814805604639000640808ed3001a2880780802a2f077658801208009592de85c80480800b7b0410948014081187f001594804616d25000140826e81000098801c62c8b0004208023950de48c80e00801e4f120cc4804203546800ac0807ef100555080360a533c000e080c365000418800c0807f33007fd0807608050830027fc80740803cbf00301c8046080179f016bf08038080188f01edc08022080013708001bb1025f5001a0801aff005ca88076080b0cf00185480b6080264b00b630805408006853c71a8800a04fecc010414a67401623a39b801bc08009a906e5d0822277e774020a080139d2b068880221e4aac00966afdb8002426a2a0004a,
  0x11dc0400300810c8700364c80160895711000018806208000e3080058f0375dd000c021314007e08009a32d5660807e0801a230013b484d2080061702880082aea50344006a0801091048990805a0800f0d47ac0c808a0273180036083e8150000e4800c08139d5000594800e0fba88003408005290e97008018080310901431080c24f343c0016019e600008080022d00bc508022150abc006e0802c93001d90800a080598900186c80960912f0001a0800f95016d6c800c0920a4004038aa8c004208006f1006ae0802008203650008e0802a0809d2d000724806a1343b8007a04afd4016e08022db004c7880b8080010d0800133273fd90092cdc84c066008003a11c6024807661a118005c080001717c7d08058080011508002410cb2810006080348b003744804e0802ba300ba4880140e5990005810d100006839e75000420829183000104800c09dd5c00526c76b0003008004695399108062,
  0x1a1cb401d608536b70000e885080830580014b9c78000be27cef4003c0805ffb02076c807a08211df0000b88004080c68500015080540810d1b000dc880d208052090352d4806297478000d00805bf1003ae0802a080125f0c1d7c802c08001b7399d1c801208016f9000b508060cbe910003c31296800a20fb98c00460ee18800120b45c40002077f60001c0256f80032080645d00b114802e08002e706e68880b4080014b0445808170080045d0283a081e601b51404b48e82f4006c0800b11004e84803208021f1003070805a080011bdd839480160285900044080195b026bd8805e04bf0c009608128a1002a6080142a9148001c079980002609c52e9000014803a08c1c0003c695688003e080026904435480220801619002fb880180805b4b0105788002080107309482c801263cfd0004801cde000300800259013e4080be083c1c00e0,
  0x801d09122d6480061b8f8000b808010b132cd30802403a4b8001408070ab00c560809402f778023608e516b00005c840208010f34197c882b2080051b0dffdc80d24a7200001212fbfc003c080014b012c04800a108f9000481221c0002ccd4378001805e778000a0b8c74004e08000292cf9e88018081a17d0000d8807e0800a395e509c804a08015b5123398802208002a10185ac8032080007f065aa0804c0dea9800084cfee8004c088d8bd000060806008000170b6e2080540d7328005408007570e211083f20800bc3068a648204080d5970010dc80fc01f144001c166e9c005a081f2d700030080200800a8b0445c080220802f51000a748060080c51d005b2c800c080465d03c72c8024a52ff4004208000fb0f0588803606099c003208000ad02bf188004080001108000e35f1001002034dd40002408000e50f2e1880d0080187d002988801a1f9504002e080062b0072d88072,
  0x8000a308002f904e761013c2fb908036e0267f4002e097a700018084868f000480810e45dcd40086080070902c97881720719040020080cd310020ec80280b8d3400cc080031d01161c802002addc000a1a23680014080738d000370801e01ce1c0036080135d0040e880285dbe08000802f6a800280800c770021d8801e080757701446c8006100003508000c10f24f100b60a21d9b00001482f808579dd0001a4849a111b2000480800bf526453080520e3604001e07f590001a08024cd00203c803404d724003c08035c3025bfc802002d904001642cc9000260247640010108aa400ec08038e3015dfc8010a5d764002c0905a9d00001c801260d6300030268db0001c08224a5000a388086080035945b39c802408083ff0001fc805a081f7bf001190800601b43c004008002a50072e4801e0be8d800380809bb7000ec8800608001fd01aeb48030,
  0x28e24000e275018005408002ef781fa0800a23a02400240c16d400060800133cc0df880441dfed0002a21212c0034087ebcf00002480c008000e9028d94832a08226610002a0807e7becc4011a95ee90005c0811645000cc8805a0801e0708504c801828e2440066080065530d658800c080163d0d1a50800623c07400460806521000a0880608de3880140789a48022c08004b17eae008002087ac4004808206030002ec80360803000048080021d08005ad007491000a0800a9320a33c80680c306a30000048006080076d04ad80803a097697100000c800202406800484451c8006c0800511029ea0810c07d77800025b01e40028a6a52c00980b8d715000004802e372408000212477400cab0f730002a030834001408007db00de74803623ac98002e0800f4f08f96480501d32cc01f808019450056148142100017f00b478802c,
  0x802f51009f408034080008301f9c880660800bdd0016a4802608003050157c0802a0800557051cbc801c76faac0030081a6a1000c54803c08006650881dc800608000e9013b30803c0be03803620809c11009434810c093ffe500000c81a6589df00072082b77500023c80b4080152b0e272c8030080017f08003b303ad2500760806ceb001428802a948ec400420800409005040801e9b7fcc009809c46401a8094e2d900000c806c27b13c00d4103bec00060800161080031d01605900407e0dc800120802a5f0218348032080184d15a750803a08021b3000ec4801e0800493030fc080020800b150139f48016081bad3001cb081161b1424030c0808d37002d94813889287400a80804c2d00091c801c0916a400900822ac30000fc8054080039708d474800209324f7000028800407ae8001080800aed0193b080aa13ee5400ac08000ef48608480540ae96c00080817357000b3c80884999440018080db230078fc81d4,
  0x1bec6800060a5f2c0054b58ff40052080007f080011905e561003e080652f0008e480060807895006da880400800c5b003f18800808003b902e6a880521463ac0012021480006608061b50018fc8114080d217001314804a2e4f080078080785300c66880c40800859192480802a08000950787bc80446ea46c00ba08001bb14a070801008046d500285080141e8ae8028c0801565005bb083f2ca7ddc006a402948002a0800ec3006aa4808408000e508000f13ec185001208002ab0718688026087d1c0046080183b107c40801a191bf4001803f9f4005a080010108ab6880181563b8007808024d9009ec8802a08906ef00007c802e08018eb005f28802a080391d00063c809234466000ca08001f3080023b086f4d00e4080164f0218dc810a083054b0001f0806c08006d9016e58827c083c3310003e08160080003d080004f0835e1009e27574401e00806bbf000e548046080107902923880200813db30000c8800c08ce2eb0000808060,
  0x34a28003c0800d87026be080380803f37000530800a08012d1000c9c80d2bbf338005c534440004006dd400086d0319c006a080079f0055e080300800515aab380800208003770120dc800a022ea8000608011d1004ca480020de3680006080046934913c803c060064005a03f9e0005408001330181888084080368f0115f080b803f000004a1626a4000a080026b2d379881ca0805315006cac804e08008270412d884b00589480048080058f4b3d18803cb002c000b208005ad24db24803201c018000608447e300009480280e99040072080297502c748803229d364001608001b7080024102479900180800ae7017e98801e08000650ab8048012080040959a40880b6080401b00d684805e093e077000030804293e7b400441bd2a400ca08000df03687080c6062b5c0078080d7a10003b480e408015c504059c83ec082a34300079c819608002e70800653009df901440801ca3002a0080a4,
  0x9f26400860c3158001c080006108001c9117ba1000e080071f01aaac80960802921004078801e6171ac01b6080036d00a150801c0828a110005288044080062b00adb080542047b8003408016f9013b6080121f473c007e094f8000540809b93004a28800c02a9c000780796b000cc775908001a0803a15008384854c08022db100004808e080006720bb30c0c608003cb9515dc8012080024b46e1e0800e0800c5f0053bc8016083b7fb0003d8801a45c25c000408016e50ae60c80140889dad000094806a7d2620000c0835b310000d880b00ed368000c1715b0003a0979c7700000c801a05cee80010080071f0566588054842b2000240802a25021048801408044ab020990804648b6c400182f5adc0036082eebb0001f8800e067c6c00660800883039820806408024a1001758801a08000f1024a54810c0800bcf003d4483f608000df080016f0d4a61035c38a718000a08011e7054b7c801e,
  0x53bfac010e03e0380294d16170028208014bd3583ac807c08000670800191048dd540e6cebf4800d208126190001e4801608022670144d8801274d12c0002041410000a58da54002a03f4c8000807f0a800162adb3c007e0800823094d70801808003a94d658080743a9bf800105db988007e0795cc0018080010149464c8012027dc8002a044bd4010a0812b3b001f40800c6838a8001641fd3c009c0803565000b7c805a0800083080034709141100ae282aec00060b425800320803373000f6480be08005d5016ff882060800c6100207481a801a37c00065dcba0001e6f456c00184a6b44001e08068ed0033788060080c4bb002fe88002048b5c0072433630011402dde80264080727101c5e081560800f07669224801020e284002a148f8000a80800955006bd080323e1b9c008218000490d1da88012,
  0x530f4025a080274d000748806403cde0000608012fd01f554803c093ed0d00003c81ee26bb80005e08028c10058bc8018025ee400081b709c007008002654d373c80260830b870003e880180802303066908800a08093b300b7cc815008000c71bed2482243ec6e400a0080007f0ee044800e16fc3000160a85f40056080095f00c0f8807808324fd0007a88046080005906741c801e060540005c080247d0048b88120080082100f93882aa02eb2400ba0800371dcbd80805c0800a7f023ed880040803a6d015e40802c8a97e8002a8c6a7c00402676fc0038080022d048724803c4d74ac004020427c004e080080f1cfdd0802a40f6a4019854fe1c016a01c4780022080052f25b99c802a0802051087960803c0802dc5011d7880620ef084003c080215b00a8ec801008000ad08000bf0a491d00080800f0d308bf4801e7878800012158f24000408060110002ac8080,
  0x30f60003e08013eb00160c80720814077000100810802c2f0027408005093727388192080d5c70019bc80305e707c004a080017b4db970806008001c901da1080a81acba0000a080c59f001c8c800e080102107f730803a08959030000b4803c080f653000dd4812208075e500028081f20d8614004202d7b8012608032cf00aaec80420802cef00060880100800c071688e880180ce598006207595c005208000f1080020907335100120805c47012d14802a08004cd02164882900800c5f0139e88202080017508d3548164210cdc001c8147c400480805e85003b4c805008178c3002b348028025fbc000e05ef4800760807159000a74807e080026b08e410800c0826fd1000258802008000e306fb1880240800b290d9af08022080018d08002b305586d0014080227500292481c8080090739129480ae16034800d008a7ce30000788014080890b0064f0804602628c009608000df1ee628801e179a6c00200bf95a50000048190,
  0x80007f67f1008006082e8cd000094803c0c2fb4001008000470c5d548072080abf500448880180e2f080012083c4f700003c8072080008b0f5f4080260c9d3c006425926c001a08000670a6958801e3c3044001e08018e5040780800615238400460800bb701762882700801d7500feb880060800959287d6c80ae01c6e0002c2d8d38002408000a73b5d00800a23a9fc00188750c400600413dc016e080007f0283e083a268ccdc008a26c6e800740802f410a1b6080060228c400c404d27400bc080010108008db0120150036096bd8006608000a3080015b02995500060800c410019f0800c08001675f0408800c7407e00010080002b3564c0805c080d169001598801e0800eb7134ccc80880800257027ef48110123e140040080f640012083a9910001f88002081ccd900023c807808076b500029c81aa080599f000410804010e630001e34d61c001202e2300078,
  0x3504980082080016f09768c802c08008c37e7c8480104991dc001e0801f1b001560807e84782400300801e6d003b04801208000e308001390376e100189598b00008137d2000126539d40018180364002e0819d210004b080660800a9f01f3148030026bec004e0800ab514c1a8802a0aa85c0048080883700228c808c080028701219486220801ad50251888048080041900a1e88150080009716e978808423c1f000380865e8b00004080244dc34800760800ec3006c6c802ad103b8003201b4640030c710a4006625b74800463d1fac00ec17825c001808000650581448058082704300078c802a08017ff000bd0801a2001ac003c0325b40124080003508000c5bc3a25001408018770154cc80160808e1f00088880c208336c70004f4802e08093f700193880740354800172080051b5c5f4480ae08001b7012cc0806e1e4e8c01a2081159d001260825a08002ab080040f007d7501b6,
  0x8003130106888112135d5c00080812dd300010480840315bc001e32dbe0002a080abd700020c80880800e2104a664803c14bf2c00360f4c98008001ac080076080023300cc9c80080800dfd19340c807808022ed08c39c80220a1f28048e10a9d400a208043b5000cf881840801d09040a40800e9bf704001c0800a1f406014812608000bf01f02080300809fe500e640801208039cd00e7cc800e083a25b00020080180800607004d908054080684b00d718803c0f4ff0008e080091d0ae69c8024125e44000c0800805032d2480502ffb94001e3a1d2800160833ddf0006b48008035284000c2ddc84004e081e029000158800627a3840052080002f0d4418800e08002f50229c4809c0800a6700616c852c1df814018202c858024c08034e102af10800a080026901c914803c08000fb0ac41c8092080096b01fc4080100448e0002c08118a90006c8800608048010010cc8012,
  0x8000e50800313025db900f28ea804002208002936d5720802a3a8324006609f780006c08010e73f1128800e083d9b500005c809c1a79bc000c080052f00c8cc801208004ff1645b8801803636800400802bfd00f9788092568cac022608096650063188194246310002408096fd0002c8800a0800305068cdc803209543c7000010809008013bb0065f080340803b450005288020080003b0507c8806c080353b089350803c4472f800040808eaf0029d080426cd37400b41e9894001e080137b1b56e880a408000c5097780803a080d1b1000d2c803e1081100030083479b00059080e80875a33000060808a02a5f4005007a974002e0802f8106d170823c08002690676d882ec08009c798cd0081f8098610006e08240d70012c480a6083515500013880202491b8000a080015b02484c800836c574000a0954f0007a409b7400183cecb4019e08044230003d080040801b7303f2588038,
  0x6cb200058080fc65003ed0809e02638400040823f09000114800c080961f00c78c80180800b8d008154800c01fdc400120800011080059918b59900981011e801f86afb38004e0800d8b00478c804c080505300180c802c0822855000284807e021b0000106b32e000c80801f010041b080be0927cc008c080f1150007fc80760806a370005d0801a0806341000704833a0217f8013e455694006e19de90004e0c5224000a080036d0401a08036b90e5c00360ba9a8005a08002f9030bdc801808004c11f56fc80200801d410c3164806a08032c90109508020441a70010e08030df00e8b48012080af43000cd080160800ab503e03480300802a9700dee4803207bf2001e408198eb000df88306080017b026f7c83b6080eadf000b608022081ae9d0020f4803e08008c30026e0800408000df033b28805c083220f0000a080480810f3f0051b080101bb370000c071ef800148df3100034,
  0x2e78bc001808270230007ec80021394a8003008004a34b254880400b35c8003008001cf115008800c02ed400050080247900062080124d50e4005a0800a3100bab880040414c00012080803f00105c803808007790090bc80645f7234008408007db00e4fc801404bb2c00303433e4002a0800059402e0081ba1831ec012e081023d002c9080be080038f00d374828a08031030855a080ee08006530063fc802a1c6e90002c0801159126ea88042081408300023c80ccd43ef4000a08016eb29b9c88018a600380030036768003c08031c7041fa0808a080128f0575dc81fa047f380024080279d02927080120802519006404801608001190b9dc08084080240505cf88804e080033d0113dc80205b6f34001e0800fa72dad608024080158f00a1c881da99b74c01fcc8b02c00f805ba2401d80843dc900003c80080800f47001f64803601aab0006a04f8b4000e,
  0x80123700a284806220c08002280800d0f006bf0804208035bd001e14869008001f3039634806413a2a4004e080300d0005b880240808ce3004320804e2aae0c0062080eef10002808046080021d043b84801416e46400524abc38002a08000d3080015d016e0d004e08010c1001d2880322c8a0c0030044854002a0805db9004820803408002dd07c1e8803c0805cc30035408096080c77500090c800608031d50169688030081903d00040880020c1dcc001808551830001ac805897aeec002408000ad08000b34188b5000c116dcc0014029eb4001808026dd002f5c816e0802c3901ad1083360815edd00019480c438565c01c80a699e700000c8024080004f080008b03af5d001e0801a0307852880900978180006084e0400440800dc700168480040800eb9259b8480c61a54a0000c080002f08002e70728e9004204935c00e608002870204288024080215b00209080b80819a0b001740805a0803c9700282c803e080024b38d6508022,
  0x80148d00161480a4049dd40016131388001a08457f100010482f20804801007ec080780801e010017d080240805dfd00bce880020e6914004e0802a8904283880040d2060006004ea20004a0b6c0c008a0883a8004808036bb001f58802eaead940014063de4008a56d6b0004c0802f090102a8800608002830099fc805c104bdc03a80800a6f00226c805ebb9668024c08006a3325f50800c0801de10ee248801a0804e79036bec800a080df0900219080140c5d08005a0852f270001ac800a133c8000020806e810119cc800c0801cb700326c8082081add70008a0802a035d8400140800b3f005b3480b805180400140c0064001008005d50db1a4801808095ad0007a480f6380bb00090080033501bcf0800c030a98005409cab0009c3800003707268803608009ad03f9fc800e0801537007c7080840800071080042502bb89003005d4d800cc0801bef000bf08016,
  0xc59d28002408001f308002f900b18100187f46b0000a08018c104c0ec804e2000003180000d9a0c61000826845004ec080f551001b0881c00819ab7000d68801a36b81c00365b87d800b82b02a8002008022670027f880d808134ff002008804e080032b7a99fc802808001b108001bb0842350038073d3c016607ccb0002a08013ed01958480120478c80012080055d84f1d48020080891100b4d480584f5bdc006e080033b24fba8803a080051b004b24806e0c29d800c4033f300132084d1400a208003ad187c0884b204129c004628a418001a0800821141874800c08054fd00723480168f31c0000e3f34c4000c4d669c001e0803db5004ab0808a080094f002d7c800a0cd1e8001408000e3199c008112080179b068db480f011f04c00260801a6900131080301ba6d0016c3c8e68013208004c7bdb72480020800be960d1f0802808043ed000b40804a08003730d97448130,
  0x80041b01c170804e08006df032334805c6ca7fc05501114740042080138100de18807802fc58003e0800d1f043f6c801c07818c007e0803979004d28801a0803b590003d4802aae6590000a0814ec00320421e8003001c0e8003003b5480028080464500fdf8800216c1b4001208073570103c0809607dfa400043b142c000808018a701d164808203fa98008c10216000540800d21081c58800a0800101158acc8060d3e5dc015808071050099f48024082d74b0002bc807c8b755c028896b85c019208054eb031a40847c020ee800101a7d08004a0800f4f0096bc802802b4dc008c15fd0c00120741f80012082a2ad000a348024080202901ae94802265f808002a080038f50eefc801e2ef24800142dece0000a26ad2c01b278b548000a02016c004a08001674ccf008052080037304086c804a,
  0x1bf12c003e080844f000820835e27b0f4000c5eb0cc002408020ff000924804ad7879000b4080061f010d48806c08000531e8f5080241b5ca8000a08034f100251480180800a130075fc801204ec000026084b9ad00005c8016080069d02a288804ea34e5c0014995b6c000c04f9340016020b8000323567ac007e34ece000060791d400e251699001260a261e900000c83fc0800cc700420c8252080009508003e50572590270082d54d000558802608000e50e333c800a0801b9d0064c880023b58ac00600cf32c0046081824d001fc8800232e18c001608167b3000d6880740804f190005c0800408abfbf000048800808045ef01f838801e08c80c00480553e4004806a49c003628daa000d808082b10008f0803a08008db8a9e1c8048082a991000444801a0801fb5003ef882dc3521c0001208e45400401961dc007eb37ea00048,
  0x80a3d500024c805625ba0000100794a0001e08009350600cc803e04778801780800bb70ea8b8812e080244300472c8048047044002a07239800583ac18800140801f9901c1e0801c0254b80464080078b002fe0814a08017231ab63c802e98481000360800cfb002f648024080b2c7003354801828425c001ac56368000a0832b1b0001a480ae080002b071e388024080003b073aa0808a0b90c40020080a7ab000514801c054d2c001abb9f6003004b27a00060080052910a6e0805ec35f04003208002699b164080c6a45ed40034027fe400240804735000bc480060808ca7002bc88008080f26500438880dc080b56f00939080800802659000eb080461a82cc004405ffcc0010344724003808041cb0314848034080c6f100207c80ba080017f8c259080780807091000240801e080269b07ca0482de080b9ef004e6880d801af48004ca470000072,
  0x8003c70104b48078332354000408053ff00aeb480560800d3f2cd53080a205351c001c08002f5747e94805408489a100015c81347e9fd401ce080631d000a588184072f00000c0800841005748803819b5180072082b6930003a480720800c07002410800a1492bc00d8080010788f104800608023ad0d8ea080440803b230003c88046c364d4011c445c1c01480800043080009d03cbf501220463c001a8093a4b3000030801a7996cc0054080110b1118d4802806c1a400865cd548000a08001d30e1aa482ae03915800d0029988007e08003a906078c80b608002338d3c40800a0803a67012c3c804a0805ca70055e88036332374007c5d14c402e20bcf700020035050004208001e770ec7c8042035ab8000a08007eb06054c801a0800097667420806c0801e2f14510882ee0802ba30686748034080001f893ab480de945c4801560800f0b0c6dec800608000fb04f0b08012,
  0xf4d34005a08c0a1900001880381b0508001c080131901f3e08110080ef93003980819e956b840024080dd170007e4807008043690019d4800c084c3d90002dc80263e07b80070139cf800629323fc002e084c3cd0003d8813a08001af0b6b6c82940805cf9001dbc801c0806a6701b59480ae08001af39d788805008010250135f8801205a904000a080e2fd0003f080600800115011bb0802480674800060800409004254805a0803659026868800c08137b9002f70803209f7b40010440844002a08004250d8888800c08300830003608074080183b01c498800a9f237c008413b6cc044028165c01728c4cd80038080cb3b0003c880060d40bc0004045f3c001404ee0c001808189bf000dc4801608001e7009e708054071508002406e28000d238b83c007a080265309086880340807441010c8080082ea7b0000a02412c003808000c5080015d3307dd000c,
  0x4fc20006e02f7d4000a0800a3d0cad70802a080f7bd00495c801801ebc4005a08002bd176418815c08055ed002280802008005db0047c08022033ef40018080020b04809c806008005a7aa933480180941a19000024806608020e70067b080960803d6f057834801208002810636c0801e0803a510063e48012022560003c0dea0800e60801279002a9480340800a310f7c8c808a084bcd10001e0803e20e42400ac08029470ca14c8182085977f0001188244080004f08000830b1e41000e08112b700460c802e080469d0048a880500c92480102074314004608001a501417880545e62f0000c08956c500001880a839ee3800bc0800287020cb08112cbf3c4008c082387b000d4c802e49fea801522882740138080c4990012d480a801d6240036080eea3000148801002ba58009607aa0c005622a270006a08052c3000384804e035f4000060803e810276cc806808021c7027b9c81b4,
  0x36c5c00069ef2a0005467d168010e07429c000604a470000c0800b9b1f6e288010080014b011bf8803c08022db025b60803808009e3004990803c13a5480064081259900423080420800463025b0c80c208695450001588064080094d024d20827e05fd64021a05fcd000120800761029afc80321bd378004208475df00011c805408029a70012bc8034080176301566c80540800a130155c4804e0807de900f9308030043e900002080277700070c800a0941b8000c080114700dec080367cc13400680fabdc0028100004779dbd480aa05b1e0002a0ffa04005e1f2690004a0f6614000c06a86400e20538e0004a081c14d00064483be059130006e13e374000a2ab0a0007a080149930029c8300470b34008a080181d00d3b880cc0838107000040806c0a85a80016037bfc0050080d74d0001e480129fb858004c,
  0x4bf4b800407322b800020801d7509e23480a00809feb001c4480da08007cd024760801c080e3770002588044080aee90094608046191de4007a0800aa9022ba0809a080142f0bd054808a0800e35000fa8809e301b6404c60830700012065bbc001808004cd026cf48036028a1000020800af316ee8c80e40bb3fc00ba0800049080010f047d5100b49ab418010e08004cf059c74804608003d700c48080ec08002dd00a98880120804cfd0005748042080048b015700801c080012503e0e880f08589180008451618000a0896bff0000b4805ad8aef00036088a78b000024801e08023a712a1e8804e080cb87002d6c804e0800de50020d080961fbef40048065de4002a080008b0698a0802c039d1800640802ccf00090084280805e31001190800a080018508004ff025e25001e085ad630002a08050080085d06ed40801208000890206fc80f426cc4c02480953b4001e4c02f80034080004712a980804a,
  0x800a133bf970827606b9f4004e3d3e180050bfccf8001e1183b400f6080eb85000f80806423c748005a08019db0013a4803608010a526f5c8805c082ac7d00082080401390e000080800a210096108006081067300023c80360805fa101c0b8808a5f819c003c087758100017c800402aedc0006022c6800020e1e5c00600801fb5001d1480a6084acb70000a8802603627400a8080431f04bfdc8018089d4050000ac803605c630001e08006d33ee8ac80240801ea1000d04804c089d5f50000b4808c0802f4d036e84807c1c295400800aa5e400280800a7b00e70c80de081c05d000108800814466800e40800a610015e080720800df300172c806008026ef001acc84c2082332d00137880e20800dbd114b7c80440840b01000134800a0803085006d08801408216910002b0801c0495480012086656f00009c803e05d3b800d009cc51300001880a40800935008330812a0800f5b0bf8ec8062,
  0x3067a400842a4c4400980337c40018c636ac000c08231c5000eec804e08003fb0800647006e910114080496d001a3880a80800cfb0022a88010080015135ecc88002080f2ed0001cc801201a3f0000a01f4c40018273ccc000887c97c0078080e135000514801809b27c003608000ef030310807e08105a100020c807608013370093488014020f000048080010108002330102d100f60811713000334844e0805a290015d880ba0416940020a13434005e0804c0d0065588108080913d0085688036085ed6b00009c8096080cea7000ed080a20802b99007f5c80063000003607e80808c0802395008278808a0800bdd6f58dc80060800e6b01c41880100834fc3000078806e08007db56b274801268e0880024955220005467b3b800360802d4d00624480d00805bd5000654800e08003ad697190804c08001c908005b300b839010e08cc1c00d2236dd8003c080023bdc62c0809e08019fd00b14c808e0800f4d091c08830c,
  0x4e0548001c08025ab005bb0817c0805ba3018548800659024c057604b680002a080795d007d44802e08033d30013b08066505e540096bb8018007a1a564c001009f27c001e080008b01a0b8802008783590000b8801e080114503ee1c808208005d505e2a880c60800337020634803002db9400d20988899000018805c0ad840001c08011c5050748800c0f7e900048024de0005608d881700001c8010ad339400240e3a6c0002080b69f003ab8808403b540003a08009c7006abc810403c92c000c4a74f4006403aeb40018080241700bb2c802c2133bc007e08024c500706080161eacbc00c008003b90bc4fc8050081f66d000194803a11fee000b602fe64010608001df051d9880120800e2709c204806c08005cb8478e481e00ff6cc05285f6964003606f9300018080014b00c60080860694dc007e04f5b80016,
  0x6771d807f4c242c0005e461a6c0002080095f791080805e029a84001e080201b02e5a880080e99980046080043f144474800c080317f001b2480140810583004d248010bfb56c001e167b50000c080138b003c188012080023b334cbc806e08003fb0246f880460800013154f1480a827a53c001428ed0c002e08b0fd50000188026067a2c00d0113d840026084eab50000e08072080079f0cae8c800a0802821002688803205c614000a08011f501161080b4037698002a08879e300005487d61177b8000c080cabb0080908024430bb800480801bef000a2880ac080ae9b002e8080384a2bb000ba31731400040826fb700006c8018a36a340008028294002826acb4003c08002f501a4b4808a071538001a4c40a4002808c055f00009c80805afcac008e08212650000a880ae0870d9f000114803e080098f091a008028080003d07daf08104,
  0x810f730003d48018080395b00db7c800a0d657800626497e4000643b298000657c21400220458b8005058fb0800e8117ee800b40800083080016704407100f201fec4001e4b86f0004c080020902d978803c207180000c0800a7558f188800e0800f6b001d2c808205125800080808771000598804e0806449001d2480400813adb00027c80300801d6907fa64803e01ccc0021c0d77280576c7fe2c00164105b000086bc4a00028129930005608000f10120ec80060800e3b00aaa8802e0805c870049d4803c0802b8d0006cc80da0800593003d308010c1f53000680801025114e608004cddb98001e1596fc003c080d9eb002b8c804208045ef007860807e0281640006021c78005a077f4c0050080385701264c8046080079f2ee34880500d6ee800360f586c008213681800862ff4ec00ba2ac0580040,
  0x1f780025c14aa3800320800097080049d01c595007203b98000100800133080033d01296100a201a9dc000e080166f00830080040807dcb0003d88038602858002e080013700b7fc800801bbbc005a2e6f280040113958000218d50400280fbfac001e09a77c70000188062080035f01aaec822c084633d00009c827608000b501c470800c0804c9900304880260807ced005044803608001fd009e80807652ae2c0516080055d2558b8803c080762d003870805a08024b50018cc803e080121f28d740802e080001f080008345f5c50032080021d0226008012084c44d0001dc802a08002091b456880360ba12150000048030080d033003a3c805a0802af1008828802425d74000060800d2d02a70c801e0711f8003a2b731c00060dad48001a0808eeb001e5c804202b340013608011a111b9bc815c089455f00005480a4052b64007008022670007748030019e8400aa0800acf012940860408b05430000188026,
  0x202f800aa080148d003724828e0822d510002788012354a1c000a0b3880000c2f71380038080335f0006588004080045d096630806c08000d32384588050080010108002810b24f900c60803b1b000b1482400800fd301ad1483a89e708c004817f5dc002a8c7c08001e0fb8dc002e0952e0005a0801edd00c7ec800208008690722c8800a08076df000894801208052bb02d870801803f18000087990d0000a0802ec105bb0c804207de980024080078b02a6f080b4189f180036080014b36fb94802a080063d002aa8801808015bb004fc8800602a954003c0807f150016bc805408001b7080033b0345fd00380742840082872c88005c080d171004a208016042924005a560a00001e080076dc9180c80e4c910d4009e08000531aa040810604e21c00aa085860900016082c83ce5500008b768c0002a7a528c001c0aadfd500000c8060a65bdc01fa,
  0x9c038500001881be08011a1002c0c8018082640b00028c80e4081b38500058c811208000954005c084a40803d91000be8802005bc88001c08001079bd900800801b350001224afe40036bb8b20001c080156700c378804844cdd8001408f6169000010802e0d263c006633439800fc143fd0005c0b35a49000008801251e5ac0058088ffc300003c803c080010f15570c803c3f94a400440801ba7011254801e027bb0009a08000650459548056080560b00059081ec080011b03851880c0080128f001a0880e20802c2f00642c862c19c75c003408613a90000b4802c039c64003c01d6e4000a0804963000330801e0812340036ac54080006413634002c0815c230007cc800408089f5008f4c8002080163d10aa888004081ded300027081080800409010bc080020a9e74001c9f5f9400320410e0008223393400069b5830002a08008c3004254808a,
  0x281db4000602a1c8001a08003a100d6cc800602000800040808dad00633080362a873c0032080059f13c0008022080047f003d7480620800e35007eb8800c0806079001460802e11fd24000e083a7ed000308805a080401b002444802a0800935003260804678fa2c002c08003478f20f48018031ea40084080555100159480240879cf900017c801e082fb8d000640804608013670014dc800203f23000d208003556ae77c80c6080a72d003700821008001150174a0803ca139c800be081379900179481d014bc2400f6a5dbe001da081d18f0019c4806c15ccdc002208003350cced0803c080265300c8b88024080018d61edb080180850e00018d6215000a40804d0f010ee880be108d1400300801afb00ce7c8008510c8c00ca0800529002e6880501cb8080012080202d0303d480820800c8902c8e08078080183500d2908006080035555863c804e08000ad096228802408000591cb9008054,
  0x80f7b100218c804c0800409006834804808001b1744c6c803c08000671536b48018080df8500044480300800241048e4c8008080081501976c800c02147c003c41c1ec00660e1b800030053da000942ee4380032080009708000ef06629d000c0800f4302acd4802468b6fc008202aed000f008013eb219b1080360805411001a648026080f121001c48807087ac9800e6083e4c05704256d401cc0801c4b001a1c800e08001f3080064d00c17900480806c9100075880645faf00000e08005a7445eac804c09b0dc0032080062304274880840808d0d0043a0804c08009c7004698801e19ae8c002a05395800080800e1d005ba880225f8a94001208056750003c0808c021368008e81b28c006e089a6330000d0804603fd1400080811a25000104800a0800233a0938080902174a0009602471402ca08001a501722081500651000210080006b52ffe083cc08004c10280f88012,
  0x80293f019a0c807209bbf00048080267b00ecc08036019e44002854453c002a080003535a750801432ae3800280800c612a66d8804e088fb7b000114803c08006a36b94cc800253c320001e0800161420acc8052080163d1c38c080a20e01cc001208145cf00028880240c3c9000900803f650203d08030ce031000a408003e5007f28803a24bd2400260801b2512cfc8804638f784002c08009e334c1cc801c2f6bbc002a086ec8005403af50000c080055d0aeee880120805c0f001e6c80180800d2b0cc51c803e080cf5f0001e8802208020e300104480361c05180002388ff400460816c9100019880240802b7b006180800c2918b800bc038d1000760808f8d001adc868c0a6b1400f008030d7006c648180064ff40046045180002a04e444005a093eb80048080100f49c63880021aad040042080b53f0003208070168d800032,
  0x8000a308000ef40c561002a0802c810005dc801e080ec5d0013b080660801ba701c98c803208132e9002aa080120e2964004608000e508001b1012b1104da0430140014085aad90000a4802802ec14002a11631000721387d4007a080149f01c5e880287e74580078080025911aeb8800e17fef4002208f1585000018849808ac7c3000048801a604244004025284c000e0eb22800060800653048de4800608033a30022608016058974005a0801c45002280801a14a0bc002208001a500e9b880745775a0046008039830266a0808606deec00241e6494002a07d61800845fec30001c0803fad00a5788018040848005a1f7784000e081507f000bc8809a67d1b4001a080150b0011b08036080105105cd74800a08087cb002eb08014ba43b8003a295b6c003c08aa42500003c807a020078000c080050b003290827c08017230ec6a884060806faf0022ec829c,
  0x801247008e4c80340800c770f080480720802485000828800608005650151748006080416500a50080180a251000ae0801ab1093b1c805c084d87500017c827a0800409065208805a080011b049d1c80740fd00c010802eec4006c01b794002e212328004825f4b800840848dab0001b0802403763800ce09a634024c080e7e9001034800a080017f7446c0810408002cf0088e880e408000ad01adb0801c8f70a800560801951000b6c801c04e54c000602092800680809041001d48803c0800a67001880800a081dbbb0005048048080167509a1f4801e081d71f0002a0801e080410b00072c80c6080063d297108807836c31800aa080047f0156ac80640809e510001bc81c46147940012080650b000760801cb4ee980072080360708088c80060f5d48002c08035e705c660814a080079d1f7f748252714398018c0800f9500e9f0800a08022f70df34480060800bf50843f0803c080001308000b53d0e79006c,
  0x89f020000a0806b1100060c80140db34c003407cb54003003d0bc0096084412b0000908212080007f06d3b480340800d8500cda4804a4038d0007c025de800f00801ef701366882ba01ee74001e0f7cd800220874281000024804208000353a8540800208011ef00ce74806008137510003ec800408002950800335006865003ed35bd800407b8f8800540d9830002a08000890bc16c801a081ceb9000b1880780d347800d008006550037f88006080061120cfdc802608172670005e0806096f3a0007808000c59f7690855cd5aea8008696dcf400240800b0326546c800c0800d811f8e24806a092dd690000188144617550003e0c094401aa08003fb009e2080161930ec008408003d7005934803c4d1f6c004e2fb15800500da2a8001202f74c00180270f4002e08009432b2ac8805c026e70001c6eb1580068184da80012,
  0xac8840006527b38005408002830391b080080802029010220800a08c4e7900003c806610000078a45008236528e0c00040811a790000e48012080043f090fd8806808005770039e8800408011270fea908018066060008a368274002601dc000036080028704096c80300839749000154802a960ee0001cb831e800500800d2d032ca880a00804bdf00061880780800fd90223f8808c08001b16cdcc08162536cec000a080012508001a500c43900362bda6c006009336eb00000c807e080006b1bf6c08230043c600018080e1bb0003d0802208011ab00c8f480361b0480003e76508c003a01de50016e080325d005cac8182042790018a387a74004a7235680058087b1eb00007880800806f11001bb8807c080038b013260804e08f7a2d00003c80a4080814300890c8010028f14003207c4480022080033b027054803807e8ec00dc08007cd002d3c825a0800049080009d2c39c9003c,
  0x810007004f44802a0800e7d008700801807e930005008019b5000fd080100800c83002850801e080017b08005cb01082500ea0af200016408004270293d880480802e57005ae881600800d691fec188014020fc0006008017a5084d0080c60827b51000c2c808e0800083601788800c5a51c000300574e0018e08029c301c10c80d2b34a6002ee08011d100167c80c4080062b0378cc80142212cc00040802f4d00636c8018032544005608000bf031fd08022080046392b64480960660c0001e040734007edbc228000c094110008408022db002f888014081293b0004c0801209711d300001481180803dab04df1c80200ac78c002e080452b00183080ba080160700ab9c808c1cff6400ae08042850013a88060108e3801da095947b00002c8264087b5fb000064803a08001d324ae48800c10d6a001a408195d1001608803c08006410d8360807803b5b0004e10bd4400021c0ed00016,
  0x289100034089d51f000048808401caa0002c3a3738007e080179f009b6c800a0819b0d000858808008017e100792880060800de72335dc80be0611d000240ff3a800c80801da7002e78809093be88006406afb0007a20a65c0082080478900c648802c07cae0000aaaceec004a080092f003238823a759aac0462046dc0007008008cb73e96080241677a8000642b46c00a821fd740062080063d74e8e8800a03591c000e062d880004069e40001e08017c918486c80184f3d04001404f214027c2d952c000601ec980006abf3ec004e08013d500650080f4083743f0000488012080954b003ffc801e13f99800ea8a963c001e081e407000b2880440800a7f1146208124080016708002a5011209000e8cbafc002e08000b3239ca0805408014990032888278080792b016b98801c08010794d2050800208003f17a1d54801c,
  0x8003fd1999d4802a0800529004428805a18c474004208002dd08003c7007d71003e08010f3001964802a08000f108001cd01c601003a0800cb300189c801e0806727000c30806e0816a59000c9480641da98400f001f89c00d40800d2d3ce83481ae08019790034688002065834001008006f70022ec8026644608005408004810fbe7080960800d0f017e2481cc080095500404480b0080368f00515c80280800097a2fcfc807e0801d89001d4080a4a9220802fa080040721ef6c801613f7e8002408009430048f0801852fb60000208003a100956c80a8029614000c894bec001c0966e400080824ecb000154803a47a73800140850077000130801608081a700279c80f0080002f0c17dcc02a9fa89000300800a3dd7b1d0819a08009fd01b10c80dc0800d3d17712c80200801b9d006614813c6cdac401920800043a81998824e08003e53d5d4c803c08013af0038a481a808028bd0047c4806802d9bc009a080006b1212608008,
  0xe846c00180815b41000d04802836f24c009e08001eb017c00801c40435801be080038b062bb4815c08125150004848064c2cf64009608004550194a080260d92c4004008333250006e4803608002390095e880200964d800360b54840198080ae590061b4831808053f300196c80f6080111529f0908016979fa4008c080032b007514804c081258d0000cc807a37f82000040bcf88002c05f5c00016a4847c0012085bcf10001b0809610fca4000c080024108005f30107ad004e0813649000810800c1d29c800480807e2f010d28800608001cf0dfd1c800c0354e400da2d6e3004500805b67000bf0801c349ba8004e080010704c344800208bda80004821730001e057144004e59ae88008c0818e330001a0802a02893c0040d7db1c01be03139002b60801139159a748032cc9b00000422b37800021114fc004c,
  0x1089d0001605661c001e259e78003c080023306531080180806cb30007e08014066d880046080009509fc24803008002090189cc804e080d565000e1080a442ff28002408061c9002260801608045bb04c68c809c635e14001a0800d8703ec0880a6d8efdc0018080016f681144800602b5c000300800c5f0382e08038040850009008050530083b0803c080c3bf007fe8804206080c001c15b03400384ae634001e08018c7000f7086b408012cd004648804c08008f50040b0805c08077a70007e8803408004ff0039f0800602b41c001e08000df0144d88026083bc110001c4800408000d3085a64805a08045050010808008080229f004c9080340804c61000858802a08002ef00849c807208002f92ef5f0806e453fa400820425d0005a083d57f000354803608019db151230800c080017b12d0c88008081006f0001e8800a08180a300282c808401c794003027f44400082f74840030,
  0x8fc818002e39869400120801ac90a27c880060811be10000e4802a3b57b800202a4948003a03861c003c01ec6c0020086a549000034805802f10c00ae08012b500ba008024d79358003e12b1c400a00ecdb400020801e4f0032188006080646700413c80347f5e64001e08f7b41000048803008008cb7d3ef8803e094c34004e08016ed01fa9081180286e000ea232d7c010a0800fbb00552881561c6144008208016e1000d3881c2080307d0228848198041a3c00320979f0008a08010b1002bf480160298b0003e56036c0132a38f5000f008004d500a6d08024439168000a01d25c00360800c4130f5b8805a3c7a4c00608ec56c00800802ce3031144806a0806b050017a0801a0807163003b54804e1570d0012008097f700023080640847a4d000078845e08041ab000e8c80048075c4006008065110009fc80aa,
  0xd60c980024080901700e280804a25009c00240803f8b0099dc800a0d55d0004a08458e300014c800a083a3250000a8800c03edf0002c0806943000ab8804623b92c007e93ae90012233cdf40156080149f00fe00801e084149b0001c4800a14985000060800f0d3484d480060b62f8004408001336c6bb0800a14d7bc00b40800409c3735c80300800853004bb480480b1f9c01380802d89004e9c80961ce2b8001e01d58c003008002d7080037301194d011608000fb1bb5c0839a080015d0c2f048002080fceb005008801008002418f734880500802ba9066e6880040830e650006c080440813b8f002938804808002dd166b9880600803b8100c058801e080082909a31c800a7ccba8006608020c304989c80068fc4c0004808001d301905080180800293258480804227ae8400c20618980036209f74015446bc24003e080bee70001b881b6ac025c043e0803f7d01fd008054,
  0x2cad8008c194920017a080f175000374802a080061700c96880301ad27800341a2e3000120cf57c00480800161058fd4800ca7a93c00428c940000380801813009670801002f2b00084080475101063880440818e290003208018080009708000a7037971001c08216b30004988060479238003c080010d020c40803c0838c4b000198800c080bf4d001ef081924ac67c05a82eb01c00301368ec009a0801da503a6988030ae0df80050394388002a63735400b208041bf02b4d0801208015170034d480480850e9f00003c80180801b91001674803801c3f4001c2095d4002c08046c7001e4c80460802b690c58808092a34b6c0078094508b00001c8006080136d2b6de080180806253007cd081ea08ad08f0000848176080217d0024708240020750045601cbdc0016058db800309e140800241525b00006090ccc002a068c700024,
  0x800ce3028ec080a808002b30ce9708008080008903656080940810c8d0000d8800608016d9022f2c8074080063d1be6bc80363cea280022080047f0227dc800e09581800a8086946d00002880941e378002a20a6304002e08011ef220fe0805008000e509a540800608080770042748028135c0c00d85fa0b4018e0800e270028188124030cf00314080357d00e1b88018083572b000268801e080d6d90049cc8064080085910c53c807a02b8800010080398b003660802a080008956e19480c602f58000444e60980004080036d163170802a8eb36c006e08002a100a6c08064065028003608026cb00206480ea0826a350000a880562b649c00b42a4aec0006080f70900285880303cfba800521c8bdc00420812bed001d1080506f7cf0040e088ff2100002c801864ac5c003430b6340006080025f00eb5080ea08013d90590dc8024080f5b7000294809e0800565003ba88070,
  0x3438c0000c028e18002602b0ac001608049e50224d080261d82740048399544003a08003e507e36080e604130c00ca042600004e081739b000ce4801208003373c66c0803202f14c005a08005ab003578805e08010bb08ebcc812c08049630038ac8426087cfd90000d881520802a650007348042080067f028a20800a4d241c007208021b501e678804408245750000a080221a94b400b408000175f86d48062080130728c1f0803003b6f0001633cfcc006e0801cb7000bd880240d7c00000a081209b000804800c080062b00747c8030080b393007d1c8042c78c90007233aee400143b643400060809b2f0006888042080016700a0b4803645ce68006a08006bb39860484c408005e770ff948138138194010c2cc7fc002c4d1acc001e729d70006003d630002a0801a1100484c801c080051728ad0c804a044bf0001808002d717b0a08010,
  0x80281f0873188386088abad00006480462c1690005011e6d000220803a150058a4804a273d58002a0800e350171ec801c0803f65000f2480240217bc0018d5f6e40002080801d0054b080660e1dcc00b20801d6916d28080a2080586d002fdc8014230d2c000c0515740064113cdc004e082b0630004c8804e06acd4015e01f04001de1feb1c003c81519c00e00834f870000448006086b0fb00004080400801c810060c080140e79f80034080011512477080800766d0014203aa1c00d82fcf4c0392080568f009688804c0800f0d01a0408018b02350002c08685730000388004ad94f000386085c0000c080009d01f0b8804808004b16343e8800a080855d000c248002080091d170a80803a62d9cc004e0800971001ef080840800c0b0a1b68823c080327b096430819e080102100b404810e08006b9008068804801a1f8000a02772c005a,
  0x25d1c006c0802b2700594c80442dccac000430c174000c0800a310015e4806e080111501d1b88004cd4ee0001808004070267908014103f28002e08001a504f0148074080af33003cec80a00827905000954806e01b028007e1ad40c000c080164f00e26c80c608002dd29a60881c60488f400ea08013df069a38801408004a901e080809ac8db640006126cc0003e080008308005cf029f2d00040e87f40038395b0c005e080067f028dd0805605bb9402c86d18ec02ae080026b20bca880240922d0005a03ba1c000a080c28f000138803853aa48001807f7f80018080c8dd006e18805208055c00122d0270003e0a2c4c001c0d31dc00ae080015109c9c0800208002e308004eb0080bd007208177950004188028080002b07b2b88006099e8dd00000c806e08028030057a0802808000b312abf084100ccb30002e0802fd1003bc48020067e2c00a6,
  0x8a2d090000e4802008018a700f7b4801e0b2d8b700000880903c621800281ca1a8000c080184900609080aa0c209c004608001610cff30803c0802fc300052880260807d59014d7c800408020a10068f4801a080ec290043f080666f7b4c0076212bf8000c08000fb05fa00800e0b2094000a0805419000b10801a080016719d9e48036097d90002808003f10046e08012034e24004408012530065a480a804b3f400420805e450002e081f8892c1001aa08050770002ec813e08014b10121a08052082d3dd0002c48006a97c70001e09f45c00120800779040e90803e0800f7f03fd7c80465e0c68005408015170199e0804206435c0488080169700508c801603df20001401a548001e14f23c000c080e5cf000814805883c8d4005a0802467051e4080440807efb0120e8800a3925740012085355b0001808042080098992a08480a4424ae40126080024102cac88352,
  0x6e538027208131c50003a480a6083d480056242584005a080e423000cf8803411d4e0000608089db000f248050082d2470001c4800c1412fc00b2089510700001880200802e01000578803008016a901bed880d204d0d4003408047870003fc800e08008c3008410814432bd7800100801f7508f2988008080624100210880a00801d9901090881f40801279001b50802e08332a100033c803808118cf00020c808208181d5000c00804a081019f00269c82c2080016108004c700e6b9000e08023bf029c448052316c0800440ffb60002808006791cee70811c0800af30054588048ce9588002408002950071c0805e419c1c000608042890045d8804e4e47f4002a092838001414c62000b8080491f021090802608023c5028684803a080950900e790803272a2a400045870f400e408708b500015c8008080bab5002a9482ee0801fe700145085808c2fb0007408004270056f880060802b7b0032148034,
  0x827df900020c805806048c0054a2054c000e103fc0002e080136d009ad480301704840032269320000a05fcac006643c44000240984180054045c30003c0950e800620800ae5004c94806c8f21a400a808085a50001c4807e17e270046e13446400240807133018e8c810ea29550038ac2b0b40052084840f0001088006080215f02d864801808001bb046f448032080069d308708800a080102b113b14801408005fb0082cc800a08082f9006228802a1009bc0078080010f0404648012084950d0003608002080336b00137c802e4cd4c0004808010c1019710803ecb96a400121be3900100be42b00048080ac9d00078081560812125001ac4811a1094a00060080052f0436208140254fe0000a0d5084000ec4c31000240802b3d000e38800a0800c8900ce04800826484400600807877017c2c8028080de590002f4840e,
  0x1bb64004208f71800260887540046d4a6f0005608331db00021480521cf5c0002c08001eb906f88801c03f3f0003c08004bd006f78800c0800bb9007ce0814006c3a007d408002095ff4b8800a171cfc006638db280018080040f068a7880c67192d4012894a08c000c0e68ac001833c7cc0004113c4c000c080035f034b0c8054080d3b1000324807808053fb0159e4800e0801b0501c8708028083d18d000060803808001df24247080240268b800360800c2500446c802208eadbd0000188020080ea710030e880346610b00002080238f004fac8022080048b03493880020801e2b0116848016094f20100001880600cbaa8007a08007b502f8b481620820e9700106084d8400d70003608038d70461c481b232e9a0001008000431e1380802c0802813000f88801c0808df700d890801e080043f0ef13c8008178984006608092030088b8802808005170c0be8816a,
  0xc8378000608002e709b2e482e20801c4f004b08817811d3d8005a08001bb0800599010ddd043208693b5000150803c0800a6100b688800e0333d400520a963800801a4358006c5e6be0001822ded0001208007eb01afec80300802b6d0020bc800a0771780018185388002408002b300f5a080a80822855000210803c0802bf3034ae880060fdd94003608003b9005160801402004800842248900082335e8c0078087b7c006c0800c9d006ce482f02aab5c00b498cf9c00ac69419400440265840036080031321bf50821ad231d4006c0801e710bc124802a059f7000080810f330006e0800408004ff603078803c134be000680801c13013af08034081db7f0019c8802008a592f00009880580831721000348800c0805387036ea081160801edd000d34805808010e700cb1c80660802f7d03d158803e08001c10107148006a146b00064080043f162ca8801e,
  0x6c0e4005603ea40001008000ad0aabe080bc0826a8f000178802e082d94100005480383b752c01bc086f0110001e481f80805e2d00050c80ba0831355000700801e106c6c00720810003003e60805a0801393215044807001aff4005008003d700e0748192458f4801c808b440f00006880228db6c4001e11b788004e0f0fb4006608026cb006330806e666fdc008e3749280012080562f007e8480a208005170321f0803c6611580096080014b080044500cdbd000608000950800265100e01036e080bae3002bb4808201fce0002a0800025080026b09ad950008c31fe40010080008b01a40c80240e0844002036638c003008118ed000244803c0e347c00340801aff0073a48032080db25003cd0801c080000b0800029b5afb90072080184d0beac4802401d5ec0066081d077000fc080c008388db0000c0803808271510007d0801e090b97d0000148064080a18d0004ec80680800a970029ec804e08006650077e0800c,
  0x80005908b824807e08113db000120822a080041b1607a480d8080030102dbec802208000a30285d8815e6d2ea4002808002b301ee7c801e08006fb260730800c5348e800140801b2f0194308028080366b00090080780383d0001208025430007ec800c083045100024c8012160b30000808002ddb6cce0800c0afc0b100000880e802b12800240813ed30000f0800c0abc18005a02b9a40032089c75b00004080f008a2dc900002080be0805c330006fc802ad54ef0003036315000300801085001770803e0654ac004e0800c2531c01880e808003d1106c68801e05f964001208b8dbd000078804e2bbb0400240802c810332dc800814588c0066029578001e041534000a080696500b6e88026082d5d500007c802e06cab0002a0845be900003c80782d52440288080091d012e348084b4e7cc01ce08025970010988060093d31b000018807a0800b3f00eefc80040811a950028d48018,
  0x3e79f000440807b77003c2880040b1480003208055b7004ffc803a05f088001408004197b15808042a86aac00661dab5000163a09d4001e0b3a18001202d9240018080ae230001ec8042080d2590002d0804a080685900099480b20817d0d0000d8803e1a52f4001c73f41c00d208015490035a08008080b6b1000eb080ac080357b0344e880200816bdf0001e8821c01f9c0015cbc064800760800419006234800e081689d00160082562548d400560819bbf001198801e0800f6b001a74802803194400600b41ec01500800427043fbc81520caf28011a492adc001608011d10110b8801e0801a6b002124806c0803127044bec80020516a00010080051b004980800c205f08002a2a56dc00800bd0c4006629a2f8001c080807700159080804761b0018008110f5003590802e087cb4001804dfc4009c0803ba503d8b48018,
  0x10cd90001207d114006a01f218002c035060001003e4000006081116d002184805a0549c0003c25bb880012256794001e4c4298003609dcbc010e080016776da6081aa087c9ff000174823c061274006c0e71340006192050003c0800c910033e880060fa424018608034d308d5e08084080a6e7001e9882040804e9b001250801020e17000ccdc52b800920422540058080035900600c8002898900002e08025b1001dc4800e11e55800b208020c5005724800624d668001e023b8c00323961b80018512c080012146edc00222e9c2000420cf33c002c0a996c005e022e780036086618d0000e4806e08005d5006100803a08000bf052ecc80020800cc702453880ca03bb740044028754014824534c041c04025c02580816e730000d4816019d0dc0012,
  0x1f04dc00620d3d90026e0809b2f00137480781c50fc004e1258c8012809cab1300000881ea53652c002c0856d3100009480240805471000464801208000b54591a0800a2afb4c009c171f0c002a08004811fc980802c0800371019d78803a205dc4008a0800097080040f034da100081d11f0000a083227900051c800c15302400440c5c37700000480780804ecd00d78480160800eef11184082d808004bd01f7f0832a31f0e4000408005772286548008080139f0a760c80f408009ad00521480240cb214002608005f300c30880040800139080031d030ba100840739080030086259f000048802440db50005a080107b09f24c809c057c0c006e0800373080052700bd69007208014211aed248082080041b01e0c0805c1aa29801082cabd800d20815343000784826a08aac4700008080e8080287500225080d8080013339210080140800577009128802201e7d4004e08ab39100001880420361440002,
  0x800dc900252c806c02b62c005609244000540800c6d00ef688048081ade30003588054095c60000a0d04f4004a224198007009c55210000188038080227f000de880120b794c003ca6654c005a080028d08ed988054956e30003408018b30013c880320800c0b00433c81540a60d40162080da8d00010881dc080017f080025102908100180b6bd0000c0800a315660f880160e267400a801bef4003c0803cd1029b44802c08e784000603ce6000f00800233b72f00807c08012b91538e8806e3083d400e45c705c020e33d758002a08001330ff384801eaf0cf8005c0a7e0000660805dd70288ec810c04d1e4002a08002bd005d188152110714010611881801280886a801c2081106900042481240611c4000227d7c80040118a58001e0800f170350dc8002080132700110880460819def000294800808020770008cc8034,
  0x8002c5171b40808628a41401240570cc00600ce52c001e08148a900267080080b3320000c08001f70363f880780fd95800281937280050431cc800044cc0e004280801d35002ff080dc11ede8009003b7d800080800581072f3881f2085631d00002c805411e6dc00060800b8d950030812408013370090d88080080cc890002c88036a315ac001202730800040821fbf00027080061023540048438d7400142209f400acbba5d4001808005a700561c8002031ba00094080061100cd988092af93040022091cb000b002087000f4db4de806ae01f41c000601c26000680801a4d010e70805e08003b9010e0c808a08001910ff000800e01ef2c0024080008b047284800c0805fe7000404800c0270bc00b20811eab003798801e12ce94006608391ff0003008018080010d50cbb0800208055670028648004,
  0x80051547caac80ca08011a71253588032b2247c03d0082e0010000cc802c16b9f40070080019907589480061486b001382de040003008000bf06e820801208087770022d48042030e28000e08648c003c6988fc000608021850010a8805e2ff874003e080bdbb005960807814005000160800b650028ec80780800101080025f01c91500060800c91026d48801a01b62c004e080029508003cb00d259004c0803a03028260806e08002f909a96c80828a2880050606c83c004608007e1456c1881a008045a301b698801e07b19c008e08023090007b08006af2c3c001e02a138000c0800dcd1a6670808c0e71a800be080144504967480020824d0700015880700800043051eb8811c080010f01ad40804c080c4f100235880600800175055848800c0217b000129a545c00081c004c008e2f3280001e0809007000b7c806c0800c2f008e8c8014082b6af00050c800c053b4c0076,
  0x3091a0019604458c02940805747004464805608019b5004a6080c0351ee00094081b6550017e880f00800dc7001428800e0c85ef10000048006080ac4f00037080127efd6400ba080124105cc088022080027761e03c8038080b1650021f4803a080116302e05080a82f6ca00156080052f198bf4826c81eaf4012c096a37500002c8066032d38002205ad14005a08002a500f0c0800e475904004c080082702183482d20847d610000c8800c7c8b9000640503280026080003b080008321f495003006c284004608003cb0e21708014080067f783c98802208004cf8608148024083355100006c802a080025f074298802a0800eef00c444805a01e540001e080078d7c4664802006f454009a080d945002d308024146028006008005f302bdb8801802bb1800c85fcae8005808077ef0007c8802408000fb080013702a69100060aa3f400140800a670304fc8100080018d4407b4808a183a38003e,
  0x83865700020882b00800107013b48800c62a1b000120a4e74001412227c009a09043d1000030804e440dcc0014080691700213481187aefa4003e0800593007dc08084aa12a8004c081ef77000960826a08007bb003b1c802465355c0014080a6f10002ec80060800c910167b0807c6e4af8001a14b93c000c0801327054db4801e080003d0fcf5080280810127004c80800c0a29780432080c8d50084b48342984a80007e39f81c0006080405d032bf8800e03563c006008004c1019f1c80280808687001ca480380801c4b00562c807c087f0bd000054806808039eb00d8c4803608004d5007f28801e1ff7e40094083bb6d0004ec804403e27c000c08066f501589c801608372110001088050080385f0558b88184080a41d001770801205a36c006e0a2290001008011ef0057f0800e078e84010e080a3db0004588024086b30002e083bf750000b4808c0803aa50140b4804e,
  0x8000c708001cf16b5ad003c08004550800821004ca5001808004930ae5f4802c080038b12097c803604b2f0001e6df3fc000c5a992c00900800a3d03961c801e08001d309d060801858a21000de10524400ba1af540028202ad040070080051b015e1c80603fcb7c001eb6fb200030b38e000038081ebc90009d0811e0814cff00012c802c080e75300158c8012236458003464b030001e0800fef00228c8042080003508001af82e15100b4083ab5f000168802a1d4aec001408053990015d480fa084e55d0000a881be0800f2500159482b208445fd00005880520800acf005d84803c080675b0007448036067fb0001a08013ed01ba6c802a30273800b205d8f40032080268107e4a08156080279500802c807001bf0c00ea080127d001440801a02aeec001c08020e300165c80d208005ab00d710806e081647500072480be080041b1092788020083783b000188804205817401440813625002bc48132,
  0x7af42c001e080575f0059b080660801145018cc4805a080022301111080305d1e70001e080098905bdec809a01b360009264f744010608b59001380801393104940800608005a700ae24804e081cd1b000108800638000034dc23c80aa08020ff02d9c880c603acac004c0807e710081fc809809e43e700001481620802329001b2080ae081bab100045482280b084c001608ab48d0000188006096dced00000c8078080062f2f334c816a09ebd80034663f3000c808007f70af580801608068e10230348044082bde90004848066580000271aef0c1c00803be1011b80813801be7001c80800c254abc80802a080013702c604805c08aad4700004c8004082daa30002c48020081000f0019b4801897af24001e08001a322e74080106df920006e23026c00e40800557105d0c800a39c37800f00819699001ed880e008017b9000ea880280800b3f0e9b988020080b8f9003878814e0802f5701b36c81a02443b40010,
  0xd3fe8800100823c050000a880920842b9f000154805e02c47801ee9fc0ec00402472e4001e08007515b81b0807a8b33c40028080014b00b40c847008000d371afac80fa9bf028000284d1fc004641da380006080006d08002cf05052d001808051b900338480628e5f08001c0803b5f0035d0805008001af1ebc308054082dbf3000148804c7c6110015e085cbcd000094801008000a30a56b480500801df5002fcc800606114800ac08005110094b0808cdde9e80094080079d0031b082d808024290252a082bc08006170516d88014080029308004a30061410054080006d080007f034bc90012081bb1d00008c80a80800065080024b03cd1d0048046e4c00120802c570134b0800a08bd04000c039864007216212001da01cb0c00ae2fefb0006602d33c00aa08013f300365080c4080df1f000bb8803c0800265007ad0804e089cee700002480206f0a04005a08427490000a0800c091508004e,
  0xd3db0800720826f03000b1c804e08000b508001752f113900480801391003a68800cd423b0003c6f4068002c08092d7000520800a04800c00f008977db00009c828208143fb00034880c00ae37800c05bdc8800780c7c980054080009d08001d303e4310050c943d00006081a540060065af4001e0800d871605088004080994700132080d206060c0062552b3800600b43eb9000008803607f18c0010462aa400780800a7b009d14801e0800239015000801a06d0f400c4080119b034404820cad7c2c01de08006b90a8450819a0806b9f001b3480fc12df9c022205b9000022a8327c0008080003d0800167070fcd0034082f7af0004a48012297ae0004e039fe4004e09b71e70000188060060fa8000e06cf4c00100ffb9400364159800092080323504d05c801c080026b6f25bc8048a30e9c00781aef4400080891e5f00005c8006,
  0x80018d00a350818857c460020e080083f31e0fc806232f2c0002a0800cb9325ec4808a08467db00047880be0800821154fec80b40711e4000c080033b1f64f480a808e7940018080020b1033748002080028300db68800408002d7314a30802c083b0990000688078045e7800120800dc928dfd48030080026b00f23c8004100f14001a0800ce3001ee8800c2be710003c0948b8010e782ef4007808003fb00727481de02f7f0000608371d50002048054080049d1026cc802408000a701f70480e0bab5dc02f40803a270009f481800800e350209e48084081148900332c801e8705c800a0080c9d9001428801206f5ac004a08032ad002c30800a080165512c8dc800611aff0001a13ed2400220801a2d007db8800c08077e9001fe080b42540b8017c39ee00014408fab8000a0804cc0018080021d1c88f48048049b9c0084080534700072c8014044b84002e,
  0xbbe180030081140b004d288002080b327000e248078080042d0601e4809ac14790018e082cd2300019c80840801e6d128bac804c0808fc9002e2c8014080026b469d6c808a0ee1f8002a2adbf400960803841000a7880b208060650065c480240805b1f0030e4803c0804f7b0009b480422a6cf0004810a4c000980800623538c10801e53700400f608009057f4ab8803c082c3d1000230800c080463d001d4880120802c810a585c801c23034c004a08015f7000ef880a805dea805ac035e400070083942d000060804208000a308000e302d21d003e08001510b3ae0808e08001b102520c80bc080a23100cdfc804608cf40005a0800551015534803e0814e7b0002f08046080131901ade480300e9424000826e97c001e338ee800160800f2502f8a4801a0717580006361a840010769a9400020a2298009c129e5000460808d7900710480ba080e25b0007b083c003ad100030,
  0x7ee2080012086874007e080422300a1e8806c08007790064e0805c95510802da081025900204c81700802a8b000554801201f81000e804d52000600d9c200140159760017e0dd70c004454560c002a08023030d5098801c08001f78e2630803c2ddb18003c9575a0007e039bdc00a835b65c005008003fb100c24804c080146f00cb048038122e0c002e48c8d0000808009c700df40800405b96800060caa64005c0802417001acc801c0807877000594806e0802821000e20803c080088352ed48812608013d92f96fc801c08000a708001fd01820500c208009550247a08004080014b02f7a880064d30940012080268100bda880060250d4003c080276b0005c48038052e8c02980800a81011d0c80fe1ab7480094080031d0358e0806e0723bc006614727802fe082e02b00036c801e080002513980080660833d03000384800e080004908001b14da5c90010,
  0x399120002a06fc0c000e78797000184ad6800078026d70001857c9e0001c08c58fd000078806c08043eb0005d0801e08003551b4f5c8014042a3c00283a8c54004808000c50137f480140803ed700088480303a3454005208009230c3d2080480c2190001a0802287004fac802e080013308001b7050941005a08006d983141482f602b5e0001c084453700034880180818ebd0003a88086d4e91c0022080144d006f48803e08004c70615ac800a0800dbd03a5188024080059903a1108260595a5003ac080011b08003cb05e75900c2080206906c08c803c0800da301d42c80240800acf0793348040080010198985c802a322fe0009208007f700da5c800a08004270322f880a208004251f94ac80027224e0003a08128cb00066c806278e768000c09631000340c6ac8004e040bcc004e44d450004ab72f4400541c5d34005e0800c25048f7880260800101cfeb1c800a,
  0x8ba875000014800407bc9c0042080014b080035f0324d900329b1004000a0800059a8750080661b549c003046b5f4002a083693700018080240b8878000e081a95100016c80300f56a4001c08192af001764806608005cb0039a8805a08017f3004e0c80d40800bcf026f6c80480804db300209c80d60800ed10013e0803c080024b3cea78811408225e500018084200891c002d80801d4103de708024027908005e080130709492c800c081a7e5001a7c800c081886b00060c80020801693075478804002641800060812a4f000414800e45acf000162ce764004444435c000605afd0006c0800481007b6880460aa4e4007e0277b00072080010d02fb8c801e2974b000087422a0002a0803f3b034b1480fc080b50100435480c415d77c008c080374500b4dc80d223ad7006cc080163d064d48806c08004270319608006633f5c003a04f4a0001ac0a5dc0046,
  0x800e176758408032080024b059614800a08181990001688008080926b001078800c08032f90263e0803626d994007c07c5fc002a08000710250f880321094ec005a0805125012c50813606f414008c0802eb706dc0482ac0858f7b00004c830008fb7c004cd19ab4003608000e9080010f03a53100140800577018dd880a0080e6830004c8803e817f240196037e60000c08091ed0001c881346bf62000181a2e50006408017d50075788014254e40000a0baa8c002412f6240002549b200010021cc000660804219041b2c800c0836dd900048c80320813af50004b88034084df5f0002108008080db1700070080061c5cc4004c080c34f000e94804e0800ab50020408096084ed37000264808c080abd300cf6480e803f3fc03560816405002b0081f841edb0019202888c01621837a800c407cf20001808095e30005d080b008002ab38deb080046920b80002,
  0x80882100200080aed0e08c020808000c1043344810e0802d1d012d08810413dbd000040801d95004848800228c834005442c4ac0022080b8210004f88038080cc910001288388080201d007ed880260634ac001801e13c002e08001b1029d60801e1c44540018080183b00096c81040568e4001c080263b09b46c8014034a74001008092c30016a48002d9a46800045ed5200014081da3b000ba88010080007f8d21d880480800cb57f21988026081345100157c812c06f28403ea399dd001fc30d428022a04ff0c000402d7740042227e380078080020b0800293058069001e080153d00eeec807e08001c101a310801208032ed028e5480065662e0005001bb00004c2e6c380026080089bcf751c803c34e5740040080023310d2ec809202f00000280824c79001230800e03fdb4001608170db00085880921e0c1c000a4431300078,
  0x8032f30006d88078080009704aef88014168e00002a549dcc03360800a8b04a6c080de0800de54882cc801c0800cf700266480661b01800008063a30002808000a30178208026a13344000a08019c704ca40805008006232379e0803a080095500cc6c800c080020b01557c80120800c2f07df10802008003471e0cd080460821b9b00092480080e8e1400280208ec032c080758900079480160482400074082cb1b000058802e080046301b21c80441615e4001655ff6800360bda440060083479b0000848042080038b023c5880301f85b8032c186820015608003cb05f8b480062c2088007e0858699000194801808049ab000484804008004a9008e2c800c0967fd700000c8024080007f77d59480660800943226e30804e080006d028c44802a080001fa4b3e08008080080f00b95080360800ceb6dbc4c802e227568003208005090a832c80340800fd10b05bc805c08030b90039ac80a00d059c0122,
  0x4c7f40006a991580090080023300feb8802408535fd000150802c0800301004e28803a080068500c3b4807a0801085039f108142080109118017480060801b4f00bb8080440801fa5000928803486d030000c080ea7d0006a88002080c88d000214802202c7f000200800cb50081b08034a0a08800fc08000f1929a3082e2097ded500000c806e01caf0005a3029b4007e080037307da4080ba028dec00d256cd0800b2080044f0ca80c81d4782c4c0002d67ed8002809dfc8000219ce940022056880008c0816b3b00012880a6080016f01a97c801a2d6478002a080dd5f00118c802a0806bbf0064c0801242ab4c006a080040f4494a8801ad91f740090080a03300a784800a0b0be0001a34dc8c00a854af6c008e080011b00f240823008005db0459a0813672c354005001eee4002e08002ab00868880141611100012076474000a,
  0x1fef30003609b964042eb74618006c265b10002208016091088dc8014080003d470dbc804e0805e8b000a588046080078b036c84800c0808ab3000cfc80121b6b4000206e9800006a080279b01c0d4801401fedc003a7931100024069dc800740802719029ea0839603d894000c0d67540034081490500011480080803e0901e2e4803a01a070000e080163d001eec803a0e51a0000e0264c402400a5014015c544a6c01860ef8c000160800c7700927c801e08003b91bab48801408002590fa1908046080281f045eac801e4de6f800a208003fb00de24807e082a9790000a8800c08000df01e2d0800208002691f1444807008001070b559c800602922000666af43400420808d3700d0508180080bb3d000f90806608021fb0006fc8032080044506fda080760803379001e0c800c0800b4717c5bc80300800f7f05b61480240800595039c54800c08003a101368c800c,
  0x8acb83000030800e03278c00420811c0f002750802890d68000b008672b50001a0804e080173305281c804e3e988800703045d80042081fd4b00090c8002a99e80003c0557f8005218bbd4003c3053c40006a78260000e329a2c007e080727f0027088078ddc518013c07c7a000388a4a3003a00801eef000ab0800e089464500002c803a59b6e0006e0804c1b00049c801e0800e71053098807202807c000a080188f05757082900800c31a1cc50810c8240280066d394c4005c0802f510044cc8064080002f08000ad48d68d00f208026ad09eeb8801c08018f50bd7b08024080125f002bf8801a02692c001008000df08001cf05c2ed0018080038b01314c806236eae000240801c73004468805a08002e700a33c857008086f500b4148018081222f00011c802208000612f65b080060de7440012080033d02d720800c0805c330272e8806e08086cf0002a480460539a00018,
  0x801d5d0122b0803c022ac802a40800071080015d0c89d100b0cd7c30003608c055100003480040801e6d051a5c804203e35800900803929000948803e0806011005dec808208009f700cbb880240917d0001e022d1c000e0b4825900000880e217f64c0260080161300559c8054083c8ff0003dc8082acde08001e02ee84002a923208003c080b569000420806229d0bc02a00801855023c8482d6080004f080044304fb51001e082d0c003402fc1c00060808a5b006b4080020801cc90751ac802808002f9080036d019f8d000c08058ff0010ec80480802c410031bc80060352c800800800abd18e678808401f6d0004e08003b901c66c81240801849002ae481bc0a653a300000c80128efd10003c2732b8002008079f70039b880460807a5900761480420416b8008a01d274006ead3ed800a208051c100035c80360801ff300113881bc4e16d001ba0bd27c01620804087034ed88054,
  0x1428e0001c08e010700007884280237b800360cd71400160800a57231540800e03bc5c004e1b4898001078b5f8005c080016100cfd0806608018eb005c848010378b340018080015b0543fc80200803f0b0024bc800a0800a93001d4080384875b000048f47f8000806384800ac082620005438c118007e0915475000024807e080008b5cae4080a4084242100018880720a8ba401c2093c8cb00001081c60803b0300054c842c7ba494002008192b30017ec800c08027e3014204803608004cf68e2e880908bc618004e0801e4903749c80820800edb115a58801e9a725c004e11799000200800277005c308034080030538ffe8800c08b3b000bc1aa5d80012968c14008a080037101d4e080e223b704004201cdb801880a65e0700000880f0a724f8009c080046915fad0800402ffb80218023818012c08006d3709e208018,
  0x800ddb00f24c80240800209007c748020080063d0eb07c802e0886dd30000a880901f91e8002601ad4c000a1a16480188086ecc9000058801e0803b2100758c808e08000fb080041b02f6a100e4080043f12fdf8801a01b80c000a0800c6d006150817c133e0802d40803f37056c108032080364d007cfc80529dc9080026080137b00163c802e08006798694c080720800eb90ed69c83800291d400b4084ed67000034800c080672701421c807c0800581007e6c800e08010c901f3e8800c08025930027b0801e01a91401120805e31000810807e080008b019a648032131d7000040805b4b014d78800e08f5d23000044800a3ed5580020c5c4e80064080024104e390800e0813d2d0021dc801c080556f01b504805a4379b800080782f8007cc6f12003260802813015a5480040800071130ecc80440802333027964802a08012230034108114116ea800821069a4006208000e308002690475010006080b2f9000374808a,
  0x80033b00bdb080ee08012af0a15ec807a0801843026d4081ec2e0a9800ee080028d2e593c81383810fc006005c844006e081812500110081ced6cb4401b0080425500499c80060806d7b002078800acffc3c009679b168006608201ad0006cc80120800c5b0046f8806e080198101b7ac801608009070693c080e008006fd39770080100800095129c6080c20800329007ff480f60800eef01c250819e371bf4000a08124cf0001208014084b38001c0804c7f007140802a08062a5000804803c143874000608008ef0e9c28801208001b103f6fc8036177018005a08033350036548030080045d0279fc800cc6f51c0032080101f072cf8809408002ab011ee08054080221b029f8880b0ab9d4804500803fbf0109d882403b8fa8007c080040f021a80801a1f732c000408070a500048c80501e94e4000a1310700006080009707335c80785be65400300800269052854800c08063b30147e48018,
  0x800f5333f218825204e914021608031ed022168800a0800b51a3df1c8030080bd8f004d94800c0800edb003954804e095010000e080224f0175c48004a9350c002a08000591f18c8806c0801bf711c580803e080071f9fa90c801608c4187000018802a0c9a5c0086545b5800164e3e64000c08025270012cc803ca86c3c00da080004708000650ff2a90030080085f003a28802a0800dbd0046b4801601e408000608005990278048042080016108002b301066900a86f72a8004808008596e2f9880420800c11014dfc82d208000830ac6908214081589f0001c883c808121b10004e88034088c39b0000308074080021d0098f8801608000ef08001b10212950012144678000801b8d8002e2b3c2c0072080cf19008808800c1a77500002084fb67000224800c75ff04008a08246410000e081182eed500026080017b080018d00adfd0016080b9ad006c7880087c4f480058021af8002a08407050000b480661cbc780044,
  0x2550d00070080003dc4b7508006082b8400960800b47006f48800c0800013080030174e50100200214400010915a20003cc3b59800540277800066238164000e08017e1036278800c08002410098808016024e7c000c08021730067bc807208001e7017c88800606c24c001a081a2c10000c8807608002dd02121c80368badc0001e1be124000c0f65c40012080614b000d68808c0947721000010829409770801c021a2780494031120006a2da344000e08030590081508066086714007c0806a070006fc80980d981400300332540016220830002c0805b67000448802e0803edb0003fc8018a210bc001401a0fc0046081237f0000d880cc703740000c0bea2800720802fc3049e0c804e08020690e2548805c0800d2b023e7080363a554400780aecdc02b25a09700280081e0290003908020081e44b0007308054,
  0x1c39c000402580c0008080501b02b03480160800bf5003c18803e08baaab000074803602110000b8087930003c18c49800de080008b0206c4801810b30c0096080521b000c00805c0800283112768800a0bd3e4022a0d25e000b40802b8d03c338800408026530092708096022194006e0304d80006095f2c00180804e1d0010fc802a08797fb0000288058160068003e3e1afc00c608020ab014f2081cc0859e9700013880c808002b30d07188174080aa5900041080040312d8006c0800ddb18f5d08048080249b0031208014077e2800646d2d50003c085b0cd00013880140803ff1000ad0802808000b308001bb04fbc1005673f5640082080031d513e70803c08720770000788062142424014a0800821309ac082b80823269000070800408004bd0dc7b8806008024df060d08803604425c000208005ab0313a88036080035b289f7c803a0804a03001cc88012080d94f0007448032,
  0x54f6c00603a7c9401e80770a4006406171c002a0800377013ec0803091602000540800481075b28804408005c90275b0801208116410008748006461f00001221e44c00120d04f8007008010c900100880205333f80004080006d08001259fc2d100200800b47784d3082be0aa8f4029e08006d900715881340801cb51c5d9080e80800f5302d7e08020038c6000a6080001728dafc80720800097080022d04c8f100a80b95e0006201ab94004e040cc000a029a600002008002510cc4c0807c08027350068e8800620664c00080d2e1400c412540c015e08160550000b88078080e189000a58800408038650025b0800c080011b080059502adc9002607e8fc002e080232f0909f0800e106004000c0823911000974805a179dc8013020386800d84f846802e410a3b0009a03806400ae0868c9b000120808c08008f50030b880d80591680036,
  0x80977f0027ec80540800061080015102df1d00960d3a9802700562a800a002fce80176080424300ef2c808a04c6a800b20200dc00660820c8002a830bec000c030b0400600966cc00800f77e400ac0857a9700003c830c08000b56d0524804408037f7001244803422effc00140859977000064800a080004f063ba080140c17c8001c0f4d40000e08742e700002c803410eb94006208000b5014af88046073b9c00f20800ddb0014f882c208021e900cd8c80bc0800bcb0030f4800c083f80f00008c80220800edb012ff08050080975100043080540802c09005468800a0818dc008c0800a6f001ec481d21b4a8802f61bd39400345373e40054080147500d2fc80060826b190001b0801a08085ff00193c8028070bfc0008114cdc004208004450800647003bf90012279ed4002e0805d9500cd68800c6572a00032099450f0000148082080ff850007088306,
  0x382d000161dbb6c00ccd3efcc00500809103004a54801e0804903014d508060080e833002f508030cba0500016080014b05ec74804a4de5b0001e080d867001e34800c6ca69c001e08056d50047e08096304ae40054535c24003a08295430000a88020080023900f8f8804222b85c000c3a1134003c17a1e4004219b98000100800f4f010920802c9e0ba8000c04a8300012083a7cf000074802a043cd80318082a31d00090881543161a0005c08039950031b88004080018d14eda0806811acd000b20802a4f000d5c80ea0820b5b000e588266082816900020c80240803d97029264802208012c108508080420800a570214a4802609b6ba7000010801c0800029080002f56a109009e08064c7000d6c800a08005650300d8802408001b70eaae081580818b59000b30800a4dca3c0006082f0e10008d08018080091d0e256080b40724f8002c02e2a000702517c0001a,
  0x928d400720800e59003030808c283da80018084b68003c1cb4d0001e0f6484001c0a3494009031035c00260800c6d0058108012081a4ad0004c4802a0800ef9016dd88006080008b02747c804208003d1003fc8801208006070a23448154080ada100267c8122080079f007ee885200800d5506fdf8800e08002dd028e8c801608022750f4bf0805408001bb0f0c788036080184d006bac80aa0803edb00194880f40803e1d0009c0803e080052917602c80060801951001798802a17063c00240646ac0016086e46b0000f080660852d0b00017480087eba940034080224f000abc80207fa7bc00ea083599b0003f8802408018b9173f508012080363100098c801c080003506cc3c803202ef90006408009f721c618823a0862a4021008026270067bc81f820eb5400f601a358002007de88005208007c942b91c80620532f0002a7b45d400340804be300629480380800dcd001e8c802a,
  0x845dc800e80811c3f00028881204b59880020bbee0800ca212f0402ae129c8800a80848a09000148800a6cad1c013808009597a33ac802c0823bb7000cd481e4080e7670002dc802408e554003808000d31a0734802a080e789001d78806639a66c004c178a7c00720623d0008008025b1005930806a0b30dc004a08030fd0048b8803a0801b47002364805008000c71f2494809a08bf881000060802603ab1c001e137bb8007608003b92b23fc806625b1e0004e16fb0c03980800dc7071714801c083535100005480380802b13000d3c80041439f4001808011f512b64c80381b955c0082080cb9f000300845234793c00109cb094006c080122b000da48086b91e9800340800a8500d95080240800065080021d09d4b90068080118d033778803601d6840060080031d01d96c80120813e6d0010488046080062337c7f4800c08004552c0b7481980800cb5001b9c80c0,
  0x8034f1047cac803608032d1000b1080ea087d57f000054816a5ea2b80048c3f7e8003c0802f0b00520080709862e0001a0c4f5400a803737c02200883e49000054802a08002c5016d888012080038b011874802a080157d035c1080361baf5c001e080ede300046880720801391001a4c8008c91ea4000c0800dff001c64803c080098f00590c8024b5c564005a080f7b1001e38800c080f4db000230800c024a880006ba616400880800c25556944870e080001f6c4800813e081c92d00105c803896346400122faeb0001e0804339000704806c080110b00c9a4806606bbd00046ab94a40002080066529be808042469cf4000a23e3f800320753dc001e0d0868009002cba8000a0801069002e74800802d5ec001c08112910001a48048080366d00438c80a808001cf04c7348002080025f258bd8804c080481d000f3080200804e3501bc108022080312d006a5c801a,
  0x8000b508000df2ec22901c60800065023a54817676e380004c33949800a408007510033a08154cd1058000e08489b50000ec803415decc00ea072ea000660800bb7037adc8014086b2a9000064805a089d50700002880a208443870000d4802e0803bcb0366a8805c1b8aa000ae64cc1c00d6032bc8003808005a703b3d88030100005969bed880280807ef70039788024060690000c0afde800b6046cac0058080035b32b2fc83025123680072080082701249c815c0f1154018408012b518009c80080d8e6c002a08d5bf5000050801c024eb8009c08002090e1d8080f808001df00be30c028a4f1c0001ec5ca84001e08069c1005b9880300b8a88000e08370e500004c80dc06f5940116080010d0282b8800c08026270262108088080006dc6ffc0804405b5c8009008010514b2518802e0801867013e3c801e0800a75017d008014080144501c8288340080006b08000895edf59001e,
  0x6df2dc00121a8be0000c087a839000038800690ef5c000c03f1e40010081e335000084807805da8c008c0634e4002208004a3090a6880380800aed011db8804c59a090008c77a748000608014d5276f14801c02028c005017566400060804513000458800a0800b9300144c809c0273e4015211673800347183b001c4382d78007008000fb05b9988050080a6ab000178804e74d964042404755c009e080062b0229e8801e080013d06688c8004080462702adec80120827ee9000840808403b3b80030080026b02d2b880c608023f30008ac815e0800c5f001e5080046aa1d8004201c7dc00089d87fc0004080263f003654804e080092f1cfa7080980e94e0006608006fb0d9a2c8054080080557418c80a6080042708009ad003ae101200d82a001b808024cd009e9080128028d4007807d7bc00160800a8100369080a2080327500141c801a,
  0x2d3264000c0806011000c9c80080800f53017b9c804086b02c004a01dfe00042100d5c00240a37b40012080a907006e308028081c9ab00192080a208006b9011634805c0800a9900163c814a05a070065a01d89c003433a7ac00a2073470000613584c0048080e2c10069b48012a91d30001a080108700509c803c040e44002408002390680ec81de440640001408180e50014488016a9d2ec000e066bb000043fd9f800c2c886dc000c0819345000a9c800a08000a708000ad053299003c080033b03012080a81000017080004f145bf100120800db7002a6c8018080059905c19c803c08039e5017bbc803608005a75c4f4880384cb81800100800dcd3b3f5880546299a000428c445c00540807589014874801442e5fc00d002b0ec00aa082b2d90000f880e80812a0f001ae8804aab8a94009a08004432abb808714090ebad00001880a80494880002,
  0x8005155296dc81000a9479300000c80024933d8000c01d480002a0842e630000a480cc0801ba70047bc801e04cc7800fc0800cb30696e08076bea97c016402147c00060820cd7000aa08016080144d155eec8042080010771e29080c20ea42400e211cef8018008001f3c5df188138039168017c080b4c100ac408190030ea000e0602c6000461178dc005408515e300036c800808d784001e0882ee50000a0800a08008cb01845c802c1bc65c00101092e4004408040b10005cc80100802c170026948018080134f007e0c8002080cce900057880840800fbb0373108012a9892c000a6539e80176629aa4033a53e4b80198167f2802043d9f20000e08018e50a8c448042080134902d70080580804b07000990801a0800463006b1480280800fe90bc43c800e080023b065d70819008041090007b0803808024430052a080a62dd86c001a08041cb0190a08082,
  0x80018d15d554802608015430017488034080f403000450809e080446f03406c80d60800a4901ad48803008002c500a09880e408005adc4b4e08044112c280024259fd000460806dc30100bc806008001b700cbac800818b8e40016080193309de1880020800dbd01eac480423f77c0007e07ffdc0018d0b85c00781677ec004243c2a00102a0041401068e539002b2087bb4100006c80cc02b79400840802027003b4c803603fd20004aca3a9c0036080067f008aa08042080dd8700218c808e080004f08004a90dbd81009e0800bb70965cc800c08016e500277480900f244c004c29976c0138301c8c014a089a4e90000308042c5f43c00c2a27868000a86e43400560805d190034188018152498003006f33800400808e01008508804a0800c5f003104800a6c0210001a0800301005aec803c08032e900311c80b808023830098f48104080098f00eb6c8018,
  0x816127000a7480023840b0002208319db00015c80200bca34009a08001f7010db8802608002c519018c801e147d10000c0800e8709a058806a4a130c004401fc9c00a65d92700068103b80003c080392900beb8806a0800a3100306c81f408000ef035a44804602e44002720801cf30122b481200c1481100000482e60803661000e10804808b5c0004e0800a85008b74800208028670168e08028c64b90002008000e90800295020dd100460a966b900000c80265e4918001071ad98003208000c506381480843ffe44000a080024101f8d8804a13891c00b4d5496c00f404dc040146080586d016b688004a587600002080d04b00382c802a081073f00080880120b818c007815186400183768d400062b6808004085d7a800060552e40036080011b03bb808006080132700aadc803e0802ff9001fe8848408007730058b082d630c7ec0030,
  0x6ff6a4007228c6a0000a12a2e400e40cd8fc0054605a0c003808045ef03a8048016080c719000a80805ab191d4067a2f3e88002808090b900b65880720801fe708f844801404eb54009c080f01700017c802808000a71f4d848036080031d0586f8800809fe68004c089c22d00006080324ec37400063a1d5000360800c314b7234804608774a30000a8800c080052701806080540800b290035b8805a25efb400142b47bc0022080403f003b5880420a98cab00000c806e08276ad0004e88004080004f08001e711a451003c0800b2d002ad880020807a5900026c8018080cef5000484809408095050065ac8056b419d0008208079ff00f444802c080010701ffdc805208079d50017108024080042d0071e8802a0800bc307af0480260304a8001c41367001a408020c3027f1886900807a5f014ce880061e9234002c0850cf5000214802e08006a3bd99d8808008043270068a88006346bbc0004,
  0x2f6730000208026c9001b1c802203640800560800ed100215c801e08000fb08002950dc00100180800241013030802408062210112d880900808f4b00513880c4081a6a10001e0829608abf1900001c809c4701040040039924001409c2a4004e080194500d138801c0801f97181b008024080155f013db88086c8d6a4007e0980f0d0000108006080366d0182cc802208007799338a0814a052d7c008c205f3400300c68b4030a0b34c0003008011e72274608056080006b080010144f42d002e080289701f068805008033410046788058080079d0830888018a3d7780008ac1d6800160258cc006c46f4c40008080127900207481920803307064c3083de080187f00611c814a080011507ae40803008ede8900002080180800ac1013750800a080169f00c6b480020808d0d00b8a8804c0dea80006c05d19800240518a0001219389c00427760e8001a7b3bec007c0813f610032f48104,
  0x801f39005d20801801fd90009a080247904811486b40800d850043ec8030094ab9900000c801a08723d7000040801808556d3000070804802de00003609344bf00001c80180439dc00120807669006040801e0801d53000d3480122771600004d3cfc8006c6798000014088d253000028801c0804a87001f20803e08000bf01895c8220125cf400501b4b7c00063c3a480028080397d0212288002080606500048480840804a41000cdc80640ae03c0012024cf006840805cf9000528806cd37b50002c024958001008008e110eaf8803295f47c003608011ef017b48801208062fb00071c8064080fe9b00099c800808006a102971c80400800e1d00c99c804830f03c001a08000ef1d3a088142029ae40008080058f080074b0035fd00160813db3000c488024020280001407efe80024552590003a05279401220213e80166083047f00012c80de054d500150,
  0x80d5c10040788312037a5c03c6080017f0269088016080115f181fa480060801fa503744080600ac50000080817aa30000b080be0809fb300204c80ce0824ddf000cb88144082ae050003508024080adf3000328804c4a6490001e08000fb08003f104e8ad00442eac9c003a08001f7103128805a08011ef01ae8c8014082a6050001f4801e08000a307486080160800d3f00900c8066080107b2940d88018468618001e0801e130076ec80420802e370b72e8807e08048ef000384808c854d140094080089b01eaa4822a0804c7301374880dc0c393001f4080243d120448800602245400540814ec700046c801c0206ac010808167b300045c801e08100b7000b7080240801da5002148802a0800653009804802008009eb0ecb04804cb5755c007208004ff0e671880600800455005d4880b408054fd0168f0820a08521170002dc800c080009d08001a303c9b5003808010a52af4548036032df8003608002330db3dc80404cc35c001a086e7310001288084,
  0x178818001a1c4d04000a080457702dbd08054080365300dcf880440802bf3000a00801e0802b55000adc801e0e6d98001c0805683000930812c080321d01f3c8805408006d900a770808a080161502682c803008006170026f4802408a00c700006c803608000a312b298800208011a7006af4802810334400540801933004284803208154ab003538806c3e2b1000280801bbf014e20809c0800f7f01acb8819e0802ba9007c5c803808002cf11668480060810e2b000dd08018085ac7d0000808054080a09900a3588636227cbc00345787b4001a0807d75000eb08046080040f068ed4800c0800f1709f7448048471bf400380800409092e64807235aad800820fda0400381bb1740030262c3400540694840010080023900c414800e4ed8500094080065b7c0038802a09b700700000c803c30692400c0080150b00171c809e1fd1e00028147e10001a08037a900253c80460807ea700ecd08014,
  0x8191ad000374800a081451b00036081280802ae3045cb081740800ef95cc308807201f4d400c62a813800d00802867026c28843a1cf36402d6080715900a748800c08000290a56e08028080033b00a9b08012149cc4006010500c00180803a1500072c80240803f79000e7c80300a3a64002008a15d500001c800a085179700024080300800a21a8b8e0803caa152800083d2b3800b283ace40014083569f0000ac802e080085902a4b08036a1b3a400060800e35003108804e080046911b83c807e0803cbf0007208038783f500064080b9e70004688050089e4800181dc758004608014cb013b24807808005f300e37c8036080b015005310808410ad1800125f45dc0062b04c8000d60801e4f000cfc80306722c4003c053b14003c3ffedc002a08001fd0c4fb0802635d2bc03309e51fc0484082d4850005ac80560802e8507e770801e1e7bd4008e,
  0x411d3c01fe081966100033882f80803275010c68800608052970003e4800e0802e25017c808058518970002c16d58800f0abd97800183f9638011e082c569000114800e21dd5000d21054fc006403234c003e08014b702c0d8809408011830264008024080142119b468801e08063eb01766480180802a1d08958c8038080031d095bc480c4026cdc00861e90c8005e23efa40132b8da78000e0866f1d00011c804c080bf6b00015c8038080006b68fe8481ba08003130596d0801a080244d07195c855c056f7c002c01bebc00605d9ddc00042b862400e6165c98005e080243d0009b480600651fc005a08005c9005c28808603c22c00180c8da40070050fac005601bbc0003a080015102c70c800205877800484cd61800d04ddac8004e36a7ac0006080062b0051f0801a080748d0002bc80040b745c0080,
  0x8574370000cc8026038690000697ea34002e0800dff661b78809208007e1064f6480482db44c000c0800a31020df48028080020b01785c801492969c000608003ad0048f8805834cff8004a0c904ab000004800c080332b00c014801822b46c010801c9fc0012025fa8017e08000b5016704815e081636d001760800a07c49400267e2980003ccdfb6800c00a69b3700000881960804261001cbc84763f8db0001208116a100043c800a0a9908000e2a09640030d11cbc0022141d680006071bec00180800029151614802408002c500882c801e89a0a80002280274006a334620005c890fa8017e6d6b240080080139f05dc64809a08027a70005b8805a0800d55168bdc80080806ff100232c80061640f8001e080037306871c80700802cdb001194803620406000c608108a700057c801a04802000d20ad6b40054,
  0xedd3800480800ceb0e5c68800e080486d01accc803003f0f4000c080bdbb001a0c8024076534001c0db0fc0020080001d080011909068d00661a1e3800be0801db701cc7480b4082464d00048c8230080a17d0062e481e60807b01003e48809008057af001168834e9c52cc0024081ce01000f74804208000955b79808022080008308000c71b4bcd00060800097025350804e0800c1101d2d4801a05c3e000044bb1180098078a28009a0808153001b548014080062b2be694801c080ffc70013d4802a08046c7000cc08060080238f0985808048888cf0006e04a5b4001618be98002620727400a003c90c00600808ad7000204801e08010f3047a60802a0800b2d015324800e01f69000be099627900000c817a087a897000180834e03b1cc03ae07a148004e16005c0002080009d080017b1ea52900760800da301542c800c3cf12c000804bd9c007801f4cc00460800313170838807e,
  0x8371650001cc807008145d900015c80e408005770808a481e039fe0400660851ae100006080b0080015dd133c0802a0302b400d20758c8000408052bb0009c080500801d5d0061a0801e080203302156c80105fcf94004881e07c004404147400b408001eb06efb48172052260004a22907c009a08059ff00193882000813373001a1880b40800427770c90802a080686301730c8016aeb6700006250ecc00d4076ec4000c03628c040e080032900dbc8800a0800713019b2480300803bd1003e94803e0283b800280800b57001548801208001a305742c801409ba7cf000014801c081fcd500090c80ae080161b015768802a6a79f400122047500024080246b02d64880200801aad03126881383b68880190080082700709881ce0fe004003c0936fbb00000c806c08005270032f48012080033d007b48804e08002cf00833480840ed33c0044080963100055c80041786a40006,
  0x54b7c005408005ad01aae4802a5e17a80030020208000c199830000c08038c903faf8804208001c104b7ec806006acbc00120802029000bd0801e1bf984003c023a84004e0800503016f80801408116b3000208803c083514d0000a08012080013301348c801e104a800052080325d06a20c802a083eaaf0000a88062072cf40052294660003008137c30021c082640800469065058815e080cb6300047c806c08030bf014cbc803008083d700613480780801c3302447c80160800293007d28807802b368008a01d124009208010e70425c08396080004f08000671394ed004c0bd51c00180819dff00018c80240812adb00045c802408002bd04ecfc805405cacc0042080c5090085b08068288dc000483c19f00040080147100273080e008020470128b080780805617006f8080d6287b4400e408001cf13f68c800c080c4f10008048098080004708005d103a05500120800dff019de080b20802cb301962c81f4,
  0x8003290141e4809608ca25500001881340848d9f00004080a05ce5000062027ac400dc08183970000b4808614fa0800580afe18000808002d71abaf8801c080062bccbe80802c01cbb800060819bb900010c80360813c69001df080c4888e88002c0802653001c10810c08001750272b8841a6036b40162080008b08000b508d3c100144ed0e802560816f9d0014c4800c080052701305c800e3b53e800540fb230009c8a120800040603f000c80808a6d0036408030087bc130000a08058080002f080019106b191000608024c5054324804a08000c11af890802e8c0cdc000e08009f51791f8802a080059915c2b480340800557ad4294800808008e11182bc81920804be5000f688534080d8bf003dc08172080078d001e6c803608039ef01bff0802408095cf010c38806c08007cd045bd080b00397300046080284900429c80387429dc00720800f5b1311b0800c29fe78006c080653f0003a0802a6377d40004,
  0x80023b0ec4b4806e0800b9300782880480491c8004602b44c003c0806607001254801e080002f12a3f8804e08058df011ea4800e0807b8b000890803c2734280082093bf4001492744c0010080008b1042448036065a0006ea0800b3f00d11c816e0771f0002608009eb0c077c80400800377004b8480961192680062d5f64c0012080172303c8b08004164f580012067ee400440807bef000c74801819f5d4002a080013701cec880040806c3500c150800e080156b0af484806004ca6c00ea0e2e800070040320002608002f50c1e8c8024080074b00df3c80480804ce100116c80a80807af500284c801e0740b0005e080033b00b76c801208008690ea150802a25d3c4002608009d9d19930801e5c05e404360800a7f68d048814008023c5042988800407dc40003208000b506e914803004c23401ba080018500cb288008080262700da9880c00e5b880052,
  0x80307d0032c480120894d8000c0800b8d164f7080aa080059909d04c808801c8cc002a1bf6a8001208028210050dc8036080025f0b2ff881be0806779000c1c81b00800679079204802e54a590001808000352ebcc080740a8875b000008800601ed1c0018082f04b000a94819c088f62100003c80a8080017b19f65c805608005150034b8801c080002923865080021f5e9c00585f78040006080201100b790816e12e04c001e080010d080023b1102f900a4080040f0800683004a510048080016f0f1b80800c0bcc98004c0dfad0005a447f24002029abe4000a0c2808006c08022e5000cf0800c1f5888003e0887ea500002c85ee080254b001b80823a08003f5035cb4800c0803aa9000cdc804809589c00101490c4002c08003593c39ec801008001a300f564805a096078002a08004cd005c04801401e5ec010e0e1580003c1300b8001602e65c001e0acce00006,
  0x9004ed00001080bec8ba9402ca081db57000480801a080a795003db4802e15057000ae25da24004a08004630c8b00800a0800af1acbb948012080094900d8188008080007f18d44880060800295027544804e112910003a0348b400da08163800661f2d040016080001f0cac5080d825c2c0004a7b27ac003008039af0484cc800c811204002a0802975002d2080360801a03001c24801e02e378007c1c4f40002008003f1003a0080360800cbb00157481300ae60c0116080394d013cb88238081123f0021d88042061aac000e6b27c8003408001913edff0802003c710008a27815c00120800527009a588042bc4194002e290928001e0800a3108a5ac802608006d31cc6d083660802c810171a48046086d52f0001388002080051100f17c800a080020b0099c080aa1b425c001809d30f900001c81da299ae8001611fbd4000c70dcdc000c,
  0x8560cb0001cc80340a2f3c003808a16c00e8091fda700003c80f20846d47000038816008003d10188288176082380f00011c809c6334c402ac080a9bb00335c800608001d30458e0800a0803821000444801e08abc8f00003080620d47bc003a29dd0800300800e75020d48803c08001cd7e7e0080d405a39800540803f6500595080100801db300da70804808009d9189900803208011d72cfbc480a099c93c012207e87801ea080064704292482880805b1f0005dc8050080490d004fc480040871e690000248008081cc4f001a5c80280872d3d0001bc80382c65cc00520839b05000078805408003052140508018a3b3c0018808001c1014410805e3097a4001208005270bc7308038080094f49c060805208001fd502e5480800ba70db0000048042105a580024080063d01ccf080cc0800233007978806c081881b000e0080ac080b4e30033a8818e088578300002c801c080032b08004a900657d000251a0100024080100300a978803c,
  0x8003a908005f3007319008e21a5fc001e080026b014cd080960801541000a8c80a2080006b08002e709120101462409ac04d408012d1003724800a08094c3000c7880ae0800985073494801a1aa96800ae0807bfd00045480e80d6efc002c0816d530000ec8040093984007a080102b34db908046085717b00003c80126b1780000e14e294004c08010c92514b48024089f437000054803c531294002608111eb0001c080420818a3f00078480400ab834004e0801fe10dc3208066080507100152480500814c7500214480e2080005304ed50803c080d4930001c8807a042694003a2478300146080430f009e74813c12f69c00a413da040262080062f0eeb00818208023090a9eac803c08041f3038cfc807266fbe000c665d74c0114b6b474000a080043f010128803e039904003a087a5f10000d8802408002dd113220801a080049d00503c80a008017cb22be4c80b40b29440018081b1cd00009c80b0,
  0xa38ec001825ea0c00181cb284000608027b3058e68800c2041d000d08b03500072080181302cafc80060811fcf000d8080240800a670cddb880424d808c00148a9cc4008252d2080054164be00006080290308e56c80122a5eb0002c08036e9000478814808016f7006d3882dc47b5f0006c08000f110240880500d199800a0080451300052883f2075bfc005a08002772aea40800a080007f06c084804808001b100867c800c577f2c001e0801d7b0027788078118b7800382a9dd800b40d0c00001808087a10006d0804c080098900fe88803e070a84002a242fa8008a0cd90cf000004803a08026c90187e08036080cf5f00011480082477a400340811bc30002ac80180a28c5900000c8098080029500c10c805406d42400360aae480060080023b080035902cc79001806dcd8000a0806ff500048c809c0829bc008a021e880038,
  0x86df8005a0259f40052080067f0ac38080480803a03025d708404080538f01c988801063a278002a862dc4005408003fb14dce480301d85fc00120376680080080154100e82882040801517021640805808009fd2df9308014081e4f9001898801608029110069fc802608000f108001070c403100160803e090013a4803809e05c00b8635c1c00380800c7710151c805a1ce4400054085c6470001288024c29cf0000a767e74001202305800200a52a800dc08099cd0001e080c2080074533508c80d8022b64013608001df99ed00814a0add54015c0802b3300072c81c80ab7c0500000c81700805a67010564808a11ef9000121fe8ec004601db80001e293f1c0032080008b193a60803c0800bf52127c88064080011b2f9ee08038080138b00a1b080d8084085b0002808090091c1a90000208004b1b6b8000c08122750003c080a209424ff00000c805c08057610103348258,
  0xd06074000e1752b8000a0800025080010d06a5fd007e080002f11a648800c08002ab125880803c08014b70256c8800812612800180783c8004c080013902a5d0808a0824b650001bc8038080043f3499548042b61868003032f2d8000408003b92d36c0806008002f5080065300a801011a05ffdc021608049e500036084e608031c700ae54817408000df080016102cb8d004a9e8768001c0803dc900252080140805cd101ea4880120804eaf000424801647d8b800500800b1505a128803408012df14f5e080140836eb30000b8805a080e243002c5c8042080002508000c506f041003a2c709c000e0808f99002050800a091b8dd000024801a08105bb0000f8801e42d96c002a080023b062cc8801c08459fb000120802049ab6000c00801b7300092080a291588c00360812c71002db080162ed5ec00d42492d4013e022e2000be4b0f3c002c0806b3900131c821c80a3640022080017b03b2b08018025b600044,
  0x6e9e800141a82b0006a080b3cb0004ec8066ddea100024a5085800c80802fdb00e548800a029c4c00e0080431f021c0480240ca183b000004802208006830058f8801e025eb400740802605085864800c08024cb001054802a0a1f17b000008803c08849f70000d08012089d14003c0802a2508069c800a080001f0a050080320802ea300116c80221043b8005408005db002bb0806608016d3226f1480f0080b82100030c81bcb6fc0402400809fc700189c841a1fd9e800e4080037101da308050082312500085080101e40500012080a4b90004bc8006080034700b460801a080064100e9cc8004d164cc00140899f9500002c801817a464003c4204ac00660f1318001008018eb003a98802c01f5d0002201fbcc006e05b01000840601a8005a080383500f604853a080008308000b308258102a0058fc0000408017b904a8688080081ee4d0004a8800a14aeac0030,
  0x8103cd0004a4803c44dc3c0074080009d080015d01f505001608000ef021420801408053870009b8800602ad9400360801feb139cc0801e0801c09001cb4800a09309000b0081d9ab0003508142bd6ce4012e01e0d000120800bdd002d14805e080013d27e73080061000035104b2c80200800b5115cd24806a080143b001bf0804208240970000fc801e22be70003802b48000341900980006081a75b001a4c808c080163d000f44804c0813427000a44809008399402040708540044078f1c002a08016ed042818806c08004a3005a808016080003b080014b0441b5000e080269f06b5d8805e72aa7c0032082a3b5000638804e0808047008ee4800c021b2c004c18c384010408006830024ec806a238d1000500802737045190810c080728f000228813e0814c1d0022ec802c0802813059d4c813e16c2580466080010783523c80b6081fd4b0009b080041766b8004a09541c00228a8730000c,
  0xb5c5c0012035f88002002e928000408001991b0f608068cde070005e08028bb00306c805c08017d5000d24819e08810af000020816e4546e402f80800aed294edc802c9076540052080f2ed0004388066085d52100024c800cb25a2c000608007450afed8804e09243ed00002480064bc600008a362424000c08005e7421efc804408008a5018d648052080007f08001c9039e29002c08010a31c8f70801e082e25b00040c80040281c400240244bc000202e7c000a0080071f1b918080201114c000100a116000a204941c0044080030100f4f480ca0800bb907f4408048112d100038b621c000ae02ba140120080095901cc6480ca0800f1700edf0808a0800c6d00e4fc801808001910acfec800e36aff0005411b70800523357cc00188b3f8c003e01e758002a08004b192d094807608007cd492bb880de040f1405e4d6946c0004,
  0x85bebf00012c800208002cf3c2ea0804c08004fd69f6a8800c0800af3004dd080782a4680002c02e858005808007b5149fb880ba0b5aac004214aa80009c020148006ea1b1d4016c08001cd23a90c82180800c3100431c831067cefc004407abc4001c081f8ef0000b4800c09318c007a1e4b98001c0800fe90c2340801e86d0840030080064941292c8110ac73a40006080045d01584880346690900080cbdb90021408042610007f8800808004190f06e8802e08002515a09cc810a080036d00b248802a0800653054a64804608657790000a880440208000058083b6a700009080ced21b6400a0c81ad4002403cfb4000c0803c6b000f9c80d2059910001408001bb008e48804208003a1005e3c813c194fdc00f6080009d07062080500800313d591c080ca080051107c5cc8026080368b004e2082700800061157600810e3b37040040080a10f00027c800c,
  0xb9972c01c203886000300800067039b00801009fde0004e08001a50245c4805a08062d50150f0801a080083302cfa4800a08006b9056418809208193db000164801874434c002e6ef298004e080a2bb00804c800c0800c73571884803202d680002e,
]

theorem S0 : RSFrame.seg 52999777000000 52999777997174 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414415541104514455510554545550414515551551455555555510555541555555555554554515551550555455454555555514550554555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999776991808 0x0 D0 7610 = true := by decide +kernel

theorem F : RSFrame.finOK 52999777000000 52999778000000 52999777997174 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104414415541104514455510554545550414515551551455555555510555541555555555554554515551550555455454555555514550554555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999777 * 1000000 ≤ n → n < 52999778 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999777000000 52999776991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999777 <= b) (hhi : b < 52999778) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999777 52999778 RSData.cov b hb hlo hhi
