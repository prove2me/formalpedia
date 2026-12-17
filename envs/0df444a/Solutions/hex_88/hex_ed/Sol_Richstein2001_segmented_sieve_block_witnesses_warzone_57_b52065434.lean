-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065434
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:30.250477+00:00
-- url     : https://prove2.me/submissions/de551c2e-f018-464d-9fbd-c38a19984490

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065434. Every even n in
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
  0x8388870006e4802008017f3005a64802a0800c25003028805a07d1c4002a0814905000c208076080a4d1000bac8012100008b08000a7023551003608013df21ffb4802403618c000217e478000a0800e0900117c803c341b44007e482eb0001e050814002a08008f5941880803c43c8a800180800f0d0084d880240800083096c30802a08009c71612bc804808036110018e4800849b97c00580814e750003fc80c0080039709632486980821bcf00008c81a81155540008211b4c002e080c881000180800e2d3a6c009601f6b80010080094f0eeab8809202293c005e0802597036f48800c08000bf080041906d1a1008a080006b118e3c805c080259f020d648046080003b0a3bd88008084c2df000038801e08d3f85000044804003a7ac008408005cb03cc24800e080068300c808806408616b7000030809c08178cd0022088012851cac002008073610038fc80040a202400680817ae90002d4803a0805b250012489618,
  0x905a60001ea24be400021959e0001c0807be9001d8880266524fc004808bb3ab00001480842ac5b4000a0846a1d0003f080300800d690400b0805a08003ad008994801e0bf2200012023994003e5de6c0064e27ebac008208009851ada208006081a9a70000b480140802f27003674800c03919c008414dd6c00b24cf818003c08221470008d08060082fe69000390805c0244280078951c08004e080618b003bd4803408003b97b6204801ea81f38001e080007f080009d0bfa5540360800bc30316e08074251638005208004ff00c5dc806008001d3018ec4801a08ef5c7000020802e1858bc0026080136d0c1bc88070080065b01678880a423bcf00060790090065408001cf00de08832403b0e000364165dc0046b1f6180036236b8c000808038cf003f5c801c581f1c000e080179503e2e8800a0806f2f001224800c02883c0018,
  0x841eeb0000e880e8280000308000896e39e901140803d75003cf0838c0802da9000e788042080335f0018d480220816c8b00141080420c3e1c00aa08016eb0960b8805e081e76d00024c800608030fd029730800e1e51c40082080cf37008e50800e230e940076631398016a0803bd1057fc4807e38da1801ea2374440060080045d0132b4801a080006b09e570805808004bdae7da0815008004a98eeb40801a01c87c000c028b9400303a29ec00b408005cf00350c80362b3e400004256d58000e0595b4001608023c500345080182463c000f60800107017cf483740803daf00070480189a3ccc00280808b210009cc802604af60000a080b3e10006cc8096080069d22e2a08044115e980040080597b00349880b05c43680174080033500aa5080ac0802e37000af8807a080112738a32c801271522000945150b8007a08001d30800287039e85003c11686400520808fef0006d88024,
  0x1fbdf8011408000bf08002e30dad910020431d70006408047b1001578801a0805123000afc8016080b7f500016880620817e5700010c80220803c6504c8c08060080004f03db00805aae2e74000e04e6d000a61687d4007808017bf063d748002080003b061c1080fa080d59700012c8012082b56700091880420800e8713df64801a0800b1504b46080220808f530001bc803808022bd023e9c800a0800c6d4c4b688036080277f012924813a68e1a8061c08002331251c0816402b388000602de8c001208030950028e8803c080085301d450801c0800b3f0de0a8802a08034af0255b48096107b0800500841651000128803408014cb01c350800808001b100a10080120c7b8c0030080c11500144480100833940060086014300003c803c08061930004ec8048040104005649073800f4080097100180080260800a39006194800a0c1b60010808009c70b9f70802ca735d800420800301006bb48082080155f04d4f08134,
  0x63d28c005e05ba5800ba080101f03a3ec80240a02540042041f28003e080478900c874801c34899c005008b4373000014809065e15c009008f7c2500005c8024080245f000bb4800408cbbc000608017a50028f8800e4469ec002e1c15e00060080015d069960808c0eb438009a0e1e9400680801a7b096e8481ae081d7cb000738855202565c01260806e7b003a088014080079d172df080540800337009848803c087e22300007080b808001fd009c00807e0c4944004208001b700a9808044082138001e04ca0c002808007cf012f9c801e080135d00c6f0800c0afe48003008004cf0d07e8803208a7fc300004c801208005b30d93f0800408746bf0000488008a84358001e080152b255664800c73cc84001e080045d02a7a8803a01b99c007491b5840150080078b1a9024834e080443f009a1081800988d7f000010803058175000060802fdb000e6c8196,
  0x31ec0003641766c008a080438d002340801208105d900030c80187cfe3c00120800935004968800c01e63000ae05b014000604cb48002439af8000305ca0600054080e639000318801e0281dc000608000df098af0854208038d70188cc80060814263000aa0801c0826c1b000e2880020805f33006eb4825208001252ed140804c0801f4900ead8800223ab8c0078080013d028b8c800a05bf20001e080082711304c8008080663b0027748028080e0e3000dd4804801a6ac00080804be9000a64801c08009a900d10480560808c1d004c008028080071f0c2550806c1246c8001e94c6ec00d426705c016e07596800487df458001008abba10000188038080351700323880220809a7f000174805a16740000481bb07002a867f52001a2bda8cc004808000f1216bdc808c08004cd005924829e08005fb184cc88008ab5bd800a01f56780032,
  0x80009705735480740818af70013c481d8080072700cb048434080093501193c81ae52adc0007808018850030908014080568d00eca88028088e1fb0000d8801e03983400061734900006080011900cbac80020800b6f3a3a008016084d5db0000548060d20e4c004a0808fb900128080249a4e58004601aacc002c0422b4021c080edbb00535480369c5470006465b548002a0314ac0012088d8890000308006643cec000e01c8580048081e8330006b884260939427000034800a023fb80012080027703170481082593a400c208008ef023f2081080800833037db08096064bbc00167017d80014047d7000400852a410001508090052590003e7f3b34000449b38400180242c40026064190001c0971e8002a080011b03fffc804e03d3c8000201ebcc0034093efe900000c8002080d0150041688004080284908ae708048,
  0x38bae8005408173d700027080484aebc0008c23661802ce080232700090c802a086898066e08034ff0059ec803a24da2800240575a0003601c1f400140800dff01a47c801808014bd0027bc806c0802e1f0054ec8012391d20004c02671800140800757003e6080240804ccd00d958800408009430fd7d08008090571900004080dc080033d03c3d8800603e4fc002c08086a700021480580811a1d00056480480807c1b0006b4817002400400400800de5008ea480420807a9f00348080200801f75078ec083960800aab0040c48282d81ff0017e08000951305b4802c08031610007cc8010080753b0001ec80142b70d40018be2cd4001803a2ec006aaa0f4000c81a74f000660803a1f008764801c4a6acc002a0d09f800480801b650039d88006081f1ff00185480060354f0004e080083f218d6c802a08045d90006c0809008009770022e0800e0a33340034,
  0x8004550075f080060800d0f0dbc5480020849de70001a0803007bac000160349ec000c05db1c0032080fc9b00030880c41549b003981437a003b8080036d01ca10802a0996b4006004fefc0062081c045000d2880040800b990372f08182083f3470002cc801e04985000840802eb703dfb8800ac7d79c000c02e2e400aa035948000a0800c91008f7c8002080060702b0f0804604748400383bd814001e1a4e380022041b74003810a8c400520841ba300006080c00801e89003c60806824703004f60800f5b0026dc81d00ebb34000c0801105022684806008003e503370c805e08005090045f080c8025220004641b0bc001a4f196000047ac4a80038083e6b30003e880f00807f6d0002f880760aaa53b00000c800e020b00002a08013450be5bc801e08000677bf910803a080868700078c80200fda2c00104f55c40012,
  0x8003a913ef84800c0801945233c0480120802519029a1880020800f31001aec801608005990044b8819a092adc00ee0800251123a9880020802b4f021c04802e080631d01b19881580815c1f000a4880588af37800f001d658003c0800067cf34e0802603cd8400a047facc006e0c7858001ec9809c00d00800515017934803c4d74ec000c08000d32179ec8002081ec7f0006c8801e08006adb9d5b4801c089c5cf00003c803210d650001c088e97f0000d880aaaeeecc06c6083680f000058810e12575c000c18d244001e08008230c09f8802806f4f8004a44f4040052080100300c4e0801e080271904707c803c0801567071dcc80300807217001044802c0802849001f64801c08012d101cd04801e0800b6528ed808018364350001e9c566401681e26f4001e02941800062f169c0026179b30002208024b500b994802092096c00b208003a9044028800c,
  0x755b2c002a08023c9000ea080240800d030c4f68800c02d0c000260f3994000a0b1c600080025720000408005151ebe08800c080038b017f40800e12719c000a0800d2d00b550800e080bafd004534803c080107b12f4dc8052080170f003168801e0800fbb01284c80120dab080084022ef000ea0379d40104082893f000c5c80fc1f5cac0400080d3fd000c9c82f61438d0000a0a40ac00060807c67016230801a08a9b8300005c80640a1581900000c804a0804e950008808048456f50002a08082d501022c807835b384007e08005938d6d9080341c9c38001201a6c4000c0806ebd00a35c80a812741c000e08022250cc160801613cb540024080072725aea48036024e4000547bea4800182f77c800b60800eb10025848006090f23d0000508034afd9280096054c84004409b587900001480220803d790015f08056080050b0e0eac84d8,
  0xd786b0001e08008bf00396c808a3135c0004a07ca5c00121b8ed800160800aa90104348006421470000e0fa0ac001c08005ad04f524842c8a3da4024e0878d8025008030e50917588062225134006003a3c400062e9438003408005b300dd10803c0800d01043fc880240803a4b05e6b080383bee40009a080010d5181cc800e082cdd30000708070076dd00014087a5610000e8808a08860c001e738938003c0801f510095e08010023880001e13b63c0038082554d00036480d001d34c002a08e0e000320a65ec000a0801421020e08801808000bf018e8880b01c90d800fa080110b04f11c804208009ad005be08012087b5630000848176080015b01b5f0840e08010c100d8f483f0085c04005e0780a800141cb2b0001c08005650053e8803021f078002c13c480002e08cb74000e0801aff044948800a,
  0x802dd3015d44800208056e70007a880300218d800344496700050080336b00055080160d1634006e0800dfd0177e880d25d59b404360559380068284c98001e28f174002e0b06d000500bec30010c3ea8b8007a596834002210000437bb7c080320c37b4000408002a5111ec4808c08045bb000914802803543c000c39e69400ae07e468000e080089f074944800c87c9040022b77b0000300802077094c20802424985801040802b8d083390817208003ad2e8bac83021a2f1802f4080749b000b80802808009711a09d0800e08034a5039194802a0800d3f018ec0800a08006fd1506e48050024b6c011858e24c004e3551400060507d80001a081bec90002bc80580815a0f00264c807815a47c002c08d50d100001c806608004490054e88054081763b0002e0801603e01c0048a4418c002a0801afb000e708060,
  0x15fa54000a08019b500f3c080545b8a9800367cdba400020804577001a18807208bbec0060080041b1d711c81ce01e9e80106080097700afec801a084aa4f0003e8803c4952f0005876380000180800bb70995108012d7bdc4020008010393c736c818608320470005e0807e08005290302e4805e17b188004e0824ab50001a4805a1c54f8001408000a3080010f1c2af1001e0806ebf00f6a480281868340008080485b01600480160820cdb00106880ea0810a6f00171c809069de24003e0837d8f0002f881e401e6f000c6083dae100009c80f2bf8a0000f608111710003d4802a1b2fc000e43f58180016d10364000c0801cb700186c80300801da70009e4800c080064915f7bc8036081890d0000908084ac9338002c068d70006a151a94006ea5b540005a0f8944005a0801ff307ded8818a086ffa700009c8012080062f00a860803c0378780006,
  0x8031610006b48054080059f4389b4800e080006b08005cf024201004e084b84004608000a723a528805a0801e13003bc480c81a02fc0022d6e6300152c77774040e0374b0000a080119b004704801814763c001e08058150003f0800e0802a01058814800a0a9fe00042080019916026c80cc08006f70e84ac80a4080411100523480120803eff003c28801211f294000c0626ec00de31b520021a3f8b44004a0205b8000a080022d00dfbc800626e4b800ae080244d0009b480360800049121b90803208170bf0002d48022082865700022880485776680014080004f0800335179411001c69d5d8012c0836b2100024081f2080817d00963c800208055ed0007e8804c08066e300c3c0808c0802da1007fd882e00800b3f47ed58801e080dfb5000c24808c08011c546525c807e0ab1a800183c4a180006080006b06e62c80180801709058c24805aa21148021aa5ef9400064fb55800f2,
  0x8005d5a9c32c810e080123100dad080a808100b50003c080541d2ae80026b081fc003c763b4c0094a55d840008080023b4d978c800602de30001e607774002e080c9eb000258802a0801ff300a4ac802a08002cf0061b0802c0ad16800400dffc800120690b40062080cd3100035080c008007ed036010800a22d454007a0808ce3001088805a41222c004e32b798000a08000bf080033b019e9d007808004fd8c9c04803c0800ffd0391d4802011a53c000c03107c003c0804273009c6480600892e070000dc80a208001b11025a8802e141c5400200803ed70109dc80120d24e800400800167080032902fce9005008004ff023b2880ee08162df0001a48162053448042e9bae5400ea08182b70001a8800a080067900411c800208043eb002260808437d57800120803b4506a784805e08c5fd7000018819a0a4b9c002e429ac80002080486d037f7c80421437e0002e,
  0x814f4700239080220801d99012dbc80b4cea33c004e080013d1c8a68806c08004fd00a0b08122080025901156481e40800233080067f0076bd000608e42a7000048801808f4261000018801a08008db0201ec8018080033d007c848150080315d000e44819e080753b000818801c080080f0020d0800e0813aed0007fc805a05338000a80e6810015a389d6c014608b85000286a79a000360804393000414804202a8d00014b7413800ae081dcab0003948070035dcc001203eb68001a08087f700061c801c08008bf1d46fc800c1dfc1c001443fc1c00100806d9900198c80300515c4005c1b7d6c00cabb755005106f60f0000208005e7004ccc8054cc42bc000a118470008c0a6c911000008806a080127900c8dc800e08002ef1909188064100010f12cc00802c07964800dc2b0e9000b029c7d0004607ba740032d6b0e000240345f80016,
  0xdc614001808000651fde2c800c2b841400360805803005718800612843c003c541a640012030210000e0833407000224802e5512f800c208734ff00019480a609089b90000188018330ac8005c08011d70a3220800407dbc8006009631800b00319e8004608002ef080040700945d03c01dfb1400080805d7901c6fc80a608010790a7f1080180801fbb019020801a08ad0fb00007480540809c1100d184801608005f34e0c7880140800139056f9080340800517018e58806e08113db00103c800c5bad14005e08007db1843988068020ed8001e08008f5004c3c802e08062fb01269081400800fe9001e1083720809a0f00017c800a08000a30225d88066c8118c00020835a97000098801810d36800280804d9b0082f8820c24137000a62fe5fc000208000c503d9008046092f7c00866de1780226040494003608008150028b0807a7e44ec001808004a30110d480ae,
  0x6e7b800480ae4e802dc0d97c000160800071023754806228b5b000120a78b4003a081962d0004c8803c080036d9df140813808004cd40515080200fb17002d0080c047000490806405c568020008053f3028808804208051f701480c8036092d2800100800139080035503f049001808000b30800359036919001408000c12ca940804c08005cb16ff088030119988002a05652c0012294db0002a080d1570023dc80500356ec001e0803d1b01afe080340802ab90040f88002080dea70014248010080281b010914804808006d314c8d48006050d1800020872a2500008c80300c120bb00000480461a566800d201dba400322d598005ca0803cc70402f480fa0807b37000258801403b29001a408086b30058e8807c0800d014d51d0809e08041090425bc80480e8d74003c080631d00cde4804c080127125b174804e08017c902650880380800e1d005be880880801f0d0027d8800808009350030c8802e,
  0x82bc9d000b048020080cbff00067480600261ac003601a480005a080b569003a6c800a060a9800380801025007e98801e0802383010e44805e019c5000a8080006108005c9059101000808002bd01cab0816c0845217000318806e3ac0f40070084b7150003b4802406fa2c000208030e5002650801c0800fd9017d1880ae08040f70025a4800e2c70a0007008043bd029b80817408054d1017fb88198081ba870009d88368095f18007608007c903e184800e0819559000830800a080043f3c8f64800817f294000c080114700121c807e08000890298d880401f54f8008a0ac7ac000208001d313fcc080f408c53e300001880d401dab0001204aa2c00480ae4ac00dc080049d004fec80c80800223012214803c08003d10039bc801808185e100059c8022080095f003a38804806f5b801686a46b8001808003f52ba6b88092b76524001e080041b00d778803a0800dff2ba274800202b520006c,
  0x8000e504f0b08012080b3c50006b480060d38c0004485b9f8001c080011b09c180801830249000308c78100002082c3c00180803143004784809c080025f0800425013bf5004e08000a30cad6880d00a6e7800320c542c002a034690000c080871d0152f880220392ac0036080004703bc288044100009705dac08076243864041c0801c4f013f2484240a646400440897c8700001c800a033d080086080207d00304c8016397e00004a08696b900004c8036080194500770080420800be100fed480a2023ca8006c0811f6f0000e0801e0802443069944800a08031ff0381f0800c08012b31c54088012080014b07d91c802a0811269003480802c1022f80100080008906a1588054080364f00c480800e08349c900005c800a080100f002250802c0286580016080d1b100240c80081c26dc006a081c9870011b8807254813c00f6080871f001e1880f0197e08041c181000000a,
  0xbe2861000004801008001bb08002cf01620d00180801aff001f748042080374f002f708096080179f005184800e08010c9070ef8801c080010101ca708026080008b02799480c40801741001b24802405a654002adb1f800096034e0c00f808018a700c9f482da0800b15019d7081b00800dc70ff5708146080028d06f1fc828c640d340062080b4e50008688016081833b0000b480a40805d0b0004b4808a0800ef9011ba08052080095f04677c801804071c000e07f27000160800161056e44801e08001250790c880180814ad90009a8800206002c001204e410001008002c50542d080260801021000e0c803a79635000020800a996ba3ac8066d2e80000f60dfcb407de080074f23f17880c8059c980004327240001e065d8400b4081000f0000e480480802b3100e9ac802c02f7d400220802e19003990804a08064090003bc804613f4d0000606bde4000e08222e900012880100804847007f38800c,
  0xb1e5500006c8ebb4002a08064430060f0806602c0ac00242800003c149a4c012080050b01ee2880060805d1300bb1480d802d3fc001208010a53fbb68801808077b9005ef8800208055b10009f480100807ef1001d4c80440801145000d3c805a08002a1081e78851a080074502666480ae080058f080238800c080009782fe6080e401a088012608001910b0bec8002085ad8002e04ad6c00660800397102ba080500801b47004ac0803008007c9003520803c0811bf10001b880280800517002c88800208041ab003014806014546c00100801ebb01cc74801a0813f3f000280801808004b10049f0808808002a12a6840804a563e540054a3db64005a08e1379000010834208110d7001a5c849808008bf1edd24803c08030850030ec803408006bb04257c805a08188090026e880080207f800460237fc000c4551b40044080403f00843480480e7be40022083e36b000138801408f5141000010805e040a7c0068,
  0x800161080023300c2e900060800e4b05e764804e0f7a70004203311400480800cbb0021fc803008000e50800185029f3500360800241034d70802008002f9011f90800408033cb00fd68801801c8480096083ea4d0005f4801a0810c4b000a488006473aa400040801c27119d0c8006081f90d000558806e08022e10048f4802203a578004a1944bc004608197bf0000d880fc19ea2000780800709002550807217160c000c08021f10047f48120191f64002c2c59e4008203ceb800b0080392505283880cc61eb200084081a98f000bd8802208014a100cb0481dc08046cf00130484320802363014858801008ef6ef000018806208008f90028ac8058080015d0800313030ffd00a466d1e4000a0302b800382d9e48003035b028001009e59b90000188006080006b08003df07335d004a183388002808092a10035288050080ae9d0005a8804c23ae100036080619100a1c4803c126b4c0006142f800018,
  0x1000f8000608017b913d724806c0274ec025e44ad380062c9ea1c000a080099b1b46e080020801183135b2c80544f1c8c00e20383d001220814e43000a8480ba08000e902a32880760206dc00240800d690036e4801a07acb00028080fc3700384081ac0806b39004e58801643713c003608000c111511080080806fb5000ec0808203b34c047c70303c017e0813bdf000a3880020800f6b12310c802408000a708000b3077bb5003c0c326c002a0802f4b01ba10804c357fd8000604134c000e01f210007c0836115000738807e02ee6c004a080491f031f28814808003ad044a488068067dc80010041b68002a0800f53014c4c8002080a987008bf080ea080eaeb000184800c025b3400b80800c4100e67c81a013be74025208066b5001c1080184a2e2000c008010f100c620841a0803995002e04801208001e7032a0880520800257065ff480680654ac005e,
  0x802c23001acc8004080de83004aac80241d561400e4080517100759c809c3569c40068bb29bc002e08002410098408038080018d009fb08034080d811005ce88074081c8bf000e008054083c737000188802806fa3800309ad7d80018027be8003617840400720837e250007388096075a140002083e0ff0001a882ee52a234009a080004f080018d080329002482b4e000740800d8101f4c8801c02ef80007e022d04000832b9f4004c08a7ec100009c80500802417001e4c8010081316f00080480120384d80030d29948006608070c700a23c8038080778100034c83420807f61000308812a22ebc40140b27834003008046030003748046080263b02560880840822c2d0002d08152080298f0119b4813c0802bcd002c1c80f8080a06100022c8010080eb3f00096c801e08038d500c5e8808c0fe750000c08006490078c8809622e30400360800851002d208004080663100a3388060,
  0x80022363a8d0803a0403a4001e0849fa50000608140020b60007808018c100713080d6080aa8d000444809e093dbcd00002880de08014d5051bfc800c0800a49354df4805e08bae800141a8f9000103c8eb0000808020c5000a60803c0808a7900d648802816b4680042082090f0003e4805608042d30006388012136004003a21f1b0002c6c32d8003c027680006a0800cc700821480fe0803419016db080dc051528004208011a501269c803008004cf56ae0481320803f65000450808c0813b1f00128880100828d17000258800e080044515abf4801c08001b71584cc81ce01c668022a08078070063d48022580d100014512128001e08036af006d6480940800713239ed4802a19e7b00060291b10002c0800e2101e598837808003771ec788801e0800fd900422c801c0803941045fe4800e1751080070080063d8e510880180800f312fd31880320281740192080017f08001df00a1e100d2,
  0x80021d00cd28819808075d90003c8804614969400061279e0001a63d4a40118080015108001f702358d00b608175f3001b1081e633832c01d205b1a0003201f024006407746c0006080ed11004308801e1c2a8c007a0a44489000008804c05862000180cb91000600781b0003e0800607002f6c8028081dda10001a4812208000df023320821aa0724402a23a14b8001c42ab300008820160002825557000140808f2d009c38810046dda8003808ac847000028806c0801615000c20803605c55400102c1714002a0800827009600806e08173ff0003d480580a6143f00000c802a080d76b0010e0802a0a182c006c08000df08001a5071ebd009e3a13d800ae081d945001214803a08080f500043880ae432c84002624cc4000580d6650023a080019100fe4c808c05837c01860265e8025c08000530804c0802c030038000c,
  0x9eee9700000c8038ab271c001608149ef001518800835bc5800041000083064020801a08000b3080013703a54d002a080017b0c90b8823e032d6c01be0800be11634608022080007f08001c11386cd0434750904002808002c50ba1bc80024be1200028080771b00d350801408060bf0003888042061b94004008205450000e4805c081eb510007f4802802f58c0032080f4030009f8804c0ed4e0005c02bb08000a1152fc003e09ab380054a92a3000840f7b98006408015650050a0804e09a3d40108d7b29c039e080024101c0a883ca080033b0886a4801e195138006ebbb18400ae08054b300f170803001d470003c080269f00e30880ee080397d006ccc80060d6230001414dab8001008064010055c88008d26d2800040806e3300fbd08008080d62d0001408040020f400062080319900083c800a080045500355880020cc46c007802be7c0006,
  0x801525001ea8801e02fde4004a0332a8001e092ba4100002c8472c10728003283048c009a381f60005608000e50800449022395004e08aec800ac080008b08000ef039e41005008001a3080042500e561008447f5a802680242b8000208064f10006048030081345100019480165d5958002a02615400120918c0004e6514740006070638001a08f18eb00001480047a0784001ad6dcd800c6c336bc000c5094340040080043f00d8b4803c08016e5000b3480542f20a401fa08000950199d081ae08002934ba59c8014368984042c51b884006c3b941c011808025f7006fcc803c10011ab01a70c800e08483800460803bb9000f54805601f7c000480800b1b83c810800c41ccf800400e98f8002a080151701476c803c354bac000e067e50002208ea040086080b983000160802e024474000e0812cdf000968800a,
  0x80485b0040888124080033d6e9df0800208246bf0007fc805814d21c01c20801421015ac88042082c53100009c833608001b115b5f8804a08000f1094b4480120824785000110804e080ab4d000fdc822e0800653077db8800651e78c001008004e102f27480b40818fb90000b48026091b38002e07bdec0026080155f00e770801c08001bb03ef58804a2eb2840022089b5f700006080500813d830009408154080121f38cf88805c0dade002020801f01074424800e0223c0000c0801c8d01c2c880124638d40004080c691009a44802a0800a2110c2d8804a08000ad02dff480b808001af029c4c861e85105800020801ddb006a548054040154000408028d500ae6c808608005650118b88010347838002a080006708000b50ead4500140808e8d00d444801e08053ef002350800c049238000a0800b0327ac74801e082494f000e58802a080076158d97c807e1a38f80008a243b80040080010101951880b00802185000a5880a0,
  0x2255000280802ea3062400805408291010005b8805a21174c00500800463143974801c4f428c006e082dddf0000508022080553d00093c802c080015108005d500ceed019603529800b008003e5018a888058080d181000798800212dd240018080b345001d6c801208022850958c0816e90514400ba08008db0022f085d00800511007e70800a0800fe900831c80120c5e68003c0212a0004860c3300012203d84003c08003fb00fb04801403d1e4001802ba2c001c54e964004e0801367009588802a0a23e40030080555b002454801e0801543029ec8800c080019948bc40805002dca00198080003d08000611b701100582d7140005a08016a9014ebc801e0800b57011370800c080011502fe68803e0800151071a4481f60813a3f0001508036080448300291c800208008c3001ea0807c0800af3995478800e20086c001008002e33ace0c801261f6c800240327c0003e080f6cb0011bc8096,
  0x80065b005d40800a08008e100a0bc8048083787d0006e4800611661000e4ae3d68005402d4e0002608009855f15a4812c04e21401b60800851ce5610804208007ed0d28cc826ac6683800660800db702cb7c805421f4dc0070081e0a9000ce48014080045d97b2ec800a694f380044091243f00002081300822e3100054082760800e95048fcc8020086e71900007c807c08004698b4d24803c0828ed100051c80c016920c009008d7923000084804204d5800020080396b0122c08006085c58100004480060800f25279fb880063161cc0082080064105ce68828e01ff440198080229100cd2c801408191cb001b5c800c080122302e1b48046080006b0cea00800e080060d00b444800c40cb44008e01a1f000080e7860002a64f97c00c009c4840076080018d0bfbe085101088400006080274d03423c801e080110b015498806e06d8340058069b9400500803c01001f6c807e,
  0x8001516e02448134098ac4011432f914003049559c010c0b39ac007a08253c70003d0801235b48401cc08418f10003fc809608005fb034b48800e085b79900016c80b20800db7009f48801e0f848400f04930ec032a0fa248006008016d3007ba8806808216c10000e8802a0800a81249cdc802808012b3006f3c805a0809a1b0001b08008080002508000c7115fa10084a2dbe8001808010af55bd488036081b3ad00047c80300804c2d00044c812c0856af10000648102080044521bc00804c080fd99001128818e05a65c022e080577d02fb708046080033d00f12c80200801c090119bc801608005950832f88036020e5c005008008bd3fe16480dc02430c003c62e64400180494dc0020080042d012e5c8004084a8c001e1460e800148d71e0000a080004715b42480b402567402ea08083ff000f70802e0984cc000e08000d3133348804008000bf01af288018088bab70001088014,
  0x80004318a7408002080222b01a8cc801e080038f047c00803c0802d1f012268806404adc00020092980004e629a7c0042177c2000880266d0004e080153d005394808008002bd0184fc80460801073006d38801209e286300000c805413e744000616ed50004a7eac64004e02fda0000403ca0800721172340068080005302ce24802eb60bc8007ad5ddec03dc08024af01641c834e080015b0171c0800e7772cc0016080015d0213188030080035f004b188048080018d03310880b6386f3c001e0803067058ee080160805d9500177c805402a57c000638fd0000260b948c00160802c2f0031f8808c08466d300011080b4080521500033880600806ccb005f78804602c4fc00182f57640006080006d080016f199381008a444f84004a58e7580006073b4c00ae0803607007390800608005bf01bb2c80220a01a0017408d24070000188006,
  0x8002f508003370091b5002808154b50008ac80de0801e250014d080de0800ffb0283748116080f709000e188154080022d080035f017d01016e494c9401100a10d9100001480ae047bd8002e0831d65000564800c03b43c008c081ada3000784801c0800dbd06e244803208000df377a8080c6083cbb10000c48042080834d000b3080e208b13fd00003c8062080285b07dd08810e080048b004f0482f204f728001a0804ffd007394802208003a910bdb081140801c09002e98801a08017f3000f4480280213b40032080204d02a520801cb422680110080035f013708810006a068004407c280002257996c004208100010005e880e6c48d540046080753b0055e0804a277d5c001c0801faf00990c8012080010f0105308072080039704dfac804408271cf00060480ae0801fff0046188270080138102dc288018096638000acf2724004e0807957001d8884b8080b2c700171880541eab7000160dd48400ae0800e9b4881788084,
  0x803235054ea8805e4b7e2400c608000e90800305010c21002c0831133000268800a05bf74003c3f246c00904cbc0c003808e28c011408001c1080024b0261c500840800251080033b006fd500a22a83080004028650000208013ff01db64800a01d088009e08055e700aea4805408639cb0000ac801208024cd016b70801e68054c001c0a6974001406a13c011a081895500028081ea01b684031e05b41000327fef9400b80800287006e4c82540801327052334801e09d901d00000880041a33700062080f0d9000104803c0802d3b06ff7c8028089aff700003c8018080103f01d19c8050081826f0015148024637bbc006c08a474900001c80066699e8000a080037127057c80720800af31cc6b0808c111a78006a14c82c0056059588007c080006b08003470424e1001e08017b902e5e48036080e995001698800205547400344a01e4009e0d79b00058080062b0158a08002,
  0x80044508004bd004e0d0018031194004e08286430001c88038021538002e080072700e8a48054399aec000c08018351843a4806219aab8001e0ce4d400220801f01066048800c13c41000540800419223668800608011ef00108c802408001b7b552ac80080800cbb00b1ec805a03d730002408010b103537880d04bab48008c080416503f050806c3dbc88003408014e70060308002080116f000ebc8042080076104fa38804623de9401800800409003e4c815e39e38000dc082b373000468803613f14c002c08020ff0c1a8c80960800a97001e98812c089917f0000808064600ee801226c142401a20802a890013b0808c0800409032ca8802a08074b9014c9c800a08018b30019b0802a7efeac002c081bbc001011163c005608036590005c8813e25417c016e080015108002ef05fc210064080061113033880722cc94c000c393b7c00f00801ebb001e3c80b408024f709f2048116,
  0xb2ab380018026118009e08285c500010c80340deaa4004a084c54300008080400801b4f01710081d60801499002c5c80e20802ab9020b5080383349a001f08145c00090d9b4e000720802fb30044f482a0080d89100021c808a08004270800595006a39023007edb8002a03337400161d79d800560800e35014164802a0803209000cf8803c01cb10003634b074004208001b7085ca0800a08004d55cdec4800c0802b2700db6c808a066c6000c0164fa00080080011b02c060802a7b88cc001e09102f9000010801608007cd0b2e54802412000c005c0800125013fcc80ba1503d000d201d44c009c0af0340006030368006408065570087008032237ea40450051adc002808017bf1b395482ae5c1e30000a08000351bcf2480125731f800720815a4b002dcc805c080085d5b9c3c801e08001c900b0c080280a3a100090023b500066,
  0x8067cd01386080b4021798001a08034f10008d4801602d94800480801ba7005da88006095a9c000c080085300720c80740812d9d00013481420801b41002aa8871a46b9fc001e0801337002d488092080d97900262480120800529007c008070081b8830008a08012080017b23349c80b6080007f0221908012080112d017f2c801e085d301000110800ad54cbc001a0ea9f8000608011f50026a4800608a9d1d000050801e080097728b914803610562800280800b2d003d3880b01a8d0800340e3f700020080877f0006b08006082bca900049c800a08006070586b0802a032934002008ebf4003005ec9401fc08008410025448410080099b402fa4820a0c565001ec077ed80024080082102f8f08046080124115c1748008bcebbc000a0800dbd06b4c0800e08020690053e4801008013df001aac80743621a4009608109c900067080642ca9a800060347c40018104cac0042,
  0x84157b0000d0802e0ac23c000608002a134ea688048080107904489880c60dd9dc002c080059f02e244806c08016f701612c83ee2a798000020800fa709a2f4805e076ec0004e0933817000024804e0808a0b002238809e06b644001e08002cf0445d08036080009508000ef24c89d006408000df0b4c24806c0801cb7010b6c807a0800fa12f8b10805845fba0002c111b4800c6082a4970004cc804c2c55e4008c21eb1c01e608013df00c50080c4080218500d818811046ffe8001c0a15e000149a21a8002208002b30064d48024080011b02349c805a08090950039a88084080046313599084340364a8002808003e57e5f88805a4dd51c003817801c0072080d32b0006b080ba080315d01790c8006080035b04fd3082dc0800167011c08800a5cfba40050081f69700037c8060080076d005174803406c5ac003c66fe04002c08e17390000348078081c1ad0002248036c41c300088,
  0x92e5a0000a0816d33000bf4805402bbfc00e40dbb1c003809679c02f2080003d170da8818c16f0b00014362878001e08ec34000608004bd011780808a082d74f0005ec801e136810000c0606c8045a0804a7d000b4c80d808007510b238c8044da635c003a080018d08003c70159790012080017b0ab3b480420805aa3001830804a089c265000034800407b384011a0801db31140c080325f149c00220800eef060be8805cb79620005a0800233089224803008009fd01234c8078436894001007a9dc001a0e24c800de07bbb400e4080062b0afc9480ae0800f590019b8808a0ab8e4001c08019db0a67ac800808044fb0008bc800c0807f390001cc803c08004eb0105f480ac12e8a400620ca8a0000c43e2d800420811e5d00020c800c252bb401c6080064101b7e080f8063eb000a8411c20025008000470eb680801a06c9dc001e,
  0x800517064a1c800ec0b0900004067998000c080142f00927080120802f4b025efc8042080d6bd0058088018063e880182a3ae3c00420801a51013f70805408005ab03d5588004080d84d0004e0801a1c7a5c001007b93c003c080047f00d86c80120800ceb007a108030064410008a080048b0035c4801e4e6f0000860cae94000a08006d3003960807ea7c814004808001a50220ecc01e08005bf07b40880e0101128003008007557ab38880340213f0000e18451c000a0800503004fe0804a080184312652c8016030ea001ac108d8802740800083191d6082f00805b0100058082260800241009a2c8132080108701a010803e0807c070008fc80040800e7500122480123249a8002675b714000405a2c4005a080110502d2a0800e0802eb7000694806a0800065080032b025a71000e08103e1004b94801e08058d5028c28803c080078b00382080780c3430000c0806bef00e218803c,
  0x1800005910660c0ea05bccc008a0800083023a98800c0255e0005e08e34a100006c80840bd20400860800107080013d0f9551027a080028d02438480c80885f4500001c8006080149917d3808036369254005e0801a2d01f8a8809e0dca3c01481c506c01fa087c08500008880360802ce100169c802431b6dc001805b8340046080150b2f98988014927e0000220805999001584803c29c5a40104036cec00f6246610003408072c700034880181a2a280014080035f05e990801c080011b00f678801224d68c000808001150e1ddc804ccac2840044085f1cb0000348094081a453001cd481a6080060700c01085ac2eff28001e0800af1001684803a5ed89800027544840018359c3c0022080892d0059d08024080016f080020b045ac9001409e060004067a0a00030080099b0029408030082e1ef000060808407d2f800187cc5d800120a5bc4000c,
  0x8015251574ac819e0804855000a2080e00a44a00576cc649c0048230b94003405202c0030022fbc002608151bd000d70806408001f30800277011419005008003b900d7788012085970700012480400462cc000c080004f06c4a4800e0805fcf00fa7080720800c25027e14802408056170007f480460800ac100d0f880240800071080043f095df1001804a820002425e3a800f608009eb00b07c80020802aeb0552288084067d20001c02467800a8059268005c08087770009a080ee08007370b322c80fc0800bcf007bb482f4080268f06dfbc8372055500000c024588006e0acbf40010080e6bd001e6c802a275538008c0a7080005aaa3b2400ea08015cd1281e8801e0366c400120800223056bd8800acc7b2400020800a1f4f0e8080240675e800780800d3f001748800410004690183c08014087e18d000068801266c0a4004c0c4fd4000c08152d700012c8032,
  0x81171d0006588076080007108000bf021265014c0404cc000c0804465000bec80580475d4006e08007b5010670812008010c90388108072080155f1aaa9c802e08991930000f081220f3d54008e02cdf0001a322da4000c0800b2d0977d480ee07c69801380800a1f0093a880544870500006080009508005090273e5004e08000a7077ce88002080b79100259480a2159560000a2f5e3c018608019cf0051c0842608099cb0003b48072080055d009870800e08013df004b7480780801faf000854800c08004a9063134800601aae0004e200b94005a080836f008270806a17a4d4015e08a8bf900008080040259c800140719b000160811c5d0001a481408ab68c003a02bb9000020cd3ac005408405a700014c806a11ffd000964bf74400200800281146224805a58e230001008000ad03f9f0801402823800100806df70197e880320e020c002208035c30004808132,
  0x8004c108f168800a0809e81003774805a03a5f0000c6779280080338d38006c080003b097d60801e149b3c002a08045ad022f70803a027ccc003c08000ad08000b50157d5005006caac00940269dc006608000610a3c5082c60d6aec0028080041b02592c8066072168017a0b07fc017008020ef006a2480060801bf703c098805a08000b30e67a4808a0800059080055103a9c1006c2394e802ca0804045000ebc80d8051194003a08013070065d08006086c1910001bc801a1898900022030834003624714000180ad490006c08002b3054a388036021d440018080824900c14480fe85f720002a1110f40040230a6c00960acfe000962f082c010e3ee788035c8a616000480801357169130800408035650262088038080137b020ff8800a7a27f4001e0802dd30038b8801e080332b003bc4801e1cc23000200848407000470803c,
  0x6b73400f4080035f01a75480300801723034a1c8014080038b09d33c800438f094005a0486d8003644cafc002a0800377a1920880aa01eadc000c38dae4005a084c6801180806f4d00346880620802cad0065a4847808002ab02eac4815808003f5199b74818c0807a0f00a87c80305952dc003a0898587000078802a08029d508fb5c802408002e306870c80e608001990bd7c0802a080383500a8ac8028080217301d1b4800ed46000003a0807b3700f69c805c080035f29e4148004080bd190018cc803202972800a208143d7000b54815608002335c71a88010080006108001d3032569401e080013908afb4806e0807b3b00fac08010080a553003720800615eb2c006c097941700000c801e080078d00d80080021f834402e20802c170b03a8820e0807c190138cc82a26ef918006a064b0c0042022380000808001fd00adf08004080151101bee880060801183005bec8042961d28002c0800617007d808054,
  0x80b4dd003378801409ed50001808002a1005a4080160801517008a24802c08024df000d7c800a04f608000208006a35c211483a608003c7035b688158080095f024d4880408e7fe8000c01d13000e619f22c00c4cc03e400900800da313a424826001ac54003008039cd000b2c8034080055106260480e608108c7000218801c080031300ba90803233933400540382f4003a66d8f0003802146000280806871001110801a70abf4001008055670128f4802c32e244002e061b4800a40800a3d005f8080100800647050be080500724c000820800c255a7044805c02599400a00801ae300257480e60803847012cb884440803b71000430803c0800925197d88803a08001c96deeac8042080013d06c900800e0800e1d002f14802a08004930111b0802801d940004225b0fc002603ae100360080c17b005b30802e0d62b4000c03f44400020b15380042,
  0x800ffd0504a880c008008512a56e88026080014b015484800401c7ac0060082202700057c8006092f317000018815e08025cf00a9848004b1585c000c08826e100003c800c099d6ad00000c81b6080163d004b7880140800cfb003610807601f32c0006080032b14cbf8802c0800757bfcb0080160817e8b0001a4813e0803277069d6880f608008ef0050f4813a0802be7008e4880220802f6f003fb480f001f7f400060802b990aadd8800203774400124c0d200040068be0008c0813db300038880ba0803d970042d4804636e83801ec08003a91d99d0815c08004a93eaf48802c0833abb00016080480806221006650802408323bf0002f88036044074004e029b40000c07f168007e0808ce3002314800a5d63a80048080baa30001f8807a11625403060800c0b01e56880ca08541070000b4805c08311f300086c80069417b000160800b7b095664803630769800780801cc90ed9d88062b2e67400a6,
  0x29a630004e0f3e04000c08009f500459c8020081bd930000c480760800443022bf0823c08196550000f88336080a76500a0ac806c047f5c02f469598c00160f9f6000482358f0002a08019ab00c75c8054080ed41006cb480204234840022088c1f50000308012032544004262d438002a08a96c003208039250004108064180000b34636880205e133800340807d3f0040808012081912d0000cc8044080002b05a104801c0800125b87574801a052d08001204c73c015a023bb004a615d33c002808002f907d21480203758fc00469583c8001e086efe300003c806608004fd6888608008038770001c08003cb1b4f08803c08002bd02b560808c080109300bc0880060a9aa4003016279c008a0800ad9006a1881f832573800040801fe700bd9080060801df90d1bd4805008692e7000094804c0802203010914802a0952a730000188056080a6f100c41c800a,
  0x3dc2c000c0800d01004074802a080011908005a702a0c100600800a63202800805408061f10101e880260800c0b004024802208000e3080018d1dbb79006ed7b59400dc287cac049a085d0003000802197031100803a095730d00000c80e60816ba10019c0805e08016af001d3480300b6bd40012080038b31368080060b9b1400c202537000042ec038003e08023f30058f4800a08025cd0783a880060800a7f0026ac8008080008b08000a7069f2d00600834033000074807e0848275000280801c080450500058880140d11e000340800df30605b88050cc2888010c0d86000050335e60003c0804e05000e68823e01de2c0336885600022e09fcfc001a183af0000a08007eb1559f4803e4812a0001e080006b10340c807201cb4000240baab8000a080127d03ad7c809e0f49d8004c2be750002c0fbe58018a08020c300306c806202f620000c0372b8001c,
  0x87d53d0000208046100001195700c80540ca68c00780800d0f07c1048014175c24002a0801a8900730080040801cf910aad8806202f08c00341e7b54008a252318011a0860040008026434006a080280307e12082be03a50c00369b7d0800a80800af10cbbc88008350ea8002a0bca2c000c0d600400120803929000d58800687c1f4003608034f1000950800c11b358000a0688a400240803611000ce4803c039abc002a080006103d23080021cf8ac035a080161902a898867208001e701fabc803418c3fc00321ad6f8000a8783ac0014082bf210004ac80044ddffc002c080329902acdc8052080353300457880321c62d4000a08000a7044fd0800e15ae04005408900c500001c8048080128f0132dc802e08016ed0012c0800c1a2578000695e974002a0e4b88003e147464000c080024b007d748004,
  0x48f8e400340f9f8400140f84ec00180656d400361b3ce0002e0813b4900018c80783ac0a400200997dc000a08000250800047136c81004a0800a670080ec804008008e90c389480025d5cc8008e503664003cb1bf4c015e0800b2d0df508803a089b1fb00003c807808029a101d04c861808001fd00e8bc80f8080a82b001624801e04baa80010027b88001a080018d060e8c803a08000a70415b0800608002b300597c80aa080c2890004d08042036164003008be7400187717fc002e08003d1c91a40800e08002515d214c800a0800d6901a37080081f108000d00800115080016f06f7e1007e08280d9000084800808001611c387c801005073c003808005c95737b480364a1bd8002276c1ac0050080433700055c804c080cfd1000174810a08016c3006418814e0427bc005608087c5004700800a0805b3d0014f4801802ea34002c03c4cc018c085275f00003482d6,
  0x8001371bece8801403359000dc08024670fe4488002080020901678480a0028f74003e9e4398007248faac002e1169b80006080314b044ebc802a08037ab00e77883c27fbc1c000a080010d0ae84080f808008212efd50801e0800f0b076b14800609c33a3000008800c2fc51000b40805449002288801c1f4df0017c0fe918001e0802221001594803408123d900099c808a034560014c84f96800480805a7f025ef8801c0809b450012c0801e080003d07d334800208003353d1d8080100822600072099c0c01921e4ba801d0198ad80024082d4610007908040080003d0562b0800c048a0800e003f388000a0800e7d003eac8252080017b0ea6608182023f6c0012517e2800100291d8007404dc500012621f2c003c0863c7300002c802a088bdc30000408036080358f00244c801008010c1002ed480da0800cb3091c008058080022398dff08002,
  0x8101f9000a8481b4325d3400cc0512940252080021d081360811a08090e9005d84800e08000b36170f080581d7d20001a078e2c0072080480b0029d8801c0d971000080800fa1001c4080600e45800054080051bac4488805a4450cc00780801a2f000af4802208003cb295ad080fc08005d10ea4c883060800e170a50cc80cc02c85c003c8e03740008094f0c007208008a50102c880060800e4b00292c800c0964dcd00002c801e0802419012878806c4c60d0007841bf4000340806d310002b8807a08005cf01528c8108080091d03a2ac81682bbf34028c080671f0005dc800c080163d0a9d0480260801fe7007468801c0800133054a5080060a7fc4009208001f7059060801807f19000067ced540028c3bc3400180c0a8c00360dc518000e0474a4004c022674005402fd2400d20800481003af881a017c6f8020e0800df358950c8042,
  0x808c6f000cf081ec081dc9b0018d8800e0811351001c6480e2080005917d3d880129cf1a4001e0800649b1b4d8808670334c00701b4c140080ba475c006a08020e301d958826c08041cb00206081180800617472ad080183b3b80006c0bb008005a080094d0340bc800e0800bcf0306b8803018b58800341e4b9000560612740046084b3a9000078806c080008b2d8d00801a6fbd7c001e02b99000361ab30c00f601cb6800d80800409531128808208002232892cc803e4a3d0806000418a8000a54d2cc00380800c2f009bcc803a080c1730003f0806006b3d000480c6840001e080075502f814806c080094f0038ac806008040df000b34801e08001bb5643308068100004f5eade08048080399b00b630805457e1280042020fe40036b6504800048f9af000540806c8f0023b8806c0800955c6f39080627871cc00186e6cec00fc,
  0x8008ad017d8083a8024df00036099d84006a868650005408003291a69e880e021051800a65067b4000e0fe020000a23afcc009e080a2b300e650809430aa2801b2080266900084480100204e4002c1c525c0030080003b20092cc070177d14000c08002c500de3c806070658400788ae09400020801d8700df40809c080b13100026880420817a7d000e44801208017f512c9e080de2380cc01e0085a97f0000d481320800071136a0082262c14ec00d44c19e4002808114890028d4801e080002969858080380800e750b911080400805ad300a6b08006080f0ad0001d4801a0800f43022610805408058d3008d08805ea39d7c00063a092000180800595005f108066c464c4009e08019490042388138080030100cf9880b40800095031cd0804030a17000540e9a180044064960000a3a256400300274bc009075e82c007e,
  0xafe3e40002031dd800060804c4b002a348028081ca7d00158480329deb18000a080064d0271d482b80389c403ec080283d054b9c807e0a90f0001208016c300532480645e0fbc006ec13078003a084d14003e0815d1b000418805a0804223003eec80a60801a21001ae8804a0279dc00fc08024dd000c648022a6d4d8000e08046030020a4802e459690000c080052902785880320801e0b006694804e08277b50002d8807c0805f7b0097808080091780001c0802773019f68827c0805d0b013b30815c14ef08002617474c003c09ce1a50000148046a6321800f8086364f000038800c0801b7f0139c080220760440030b19714001e225960004e23e95c0030d0c764004a080009d08001371b187100ee080017501e30c80320ebc3000900288d000120d849c002801fe54003c3678e4003208005090c39e080c608012730ea6dc808a,
  0x80009728bc20801c0808eab00091880320800427ac2f7c8006af76a801021bdb7400280459cc0060b1378c021e02532801ea080009786e4948002aa1b5000120673cc0072080396b02e70882c4080541100a24081b60801df900242c80ee0e5c0800de081682b000834800e14a5e0001008000b30800115049981005c05b058000606fd9400101cfe240038084efd10001f48034080467901803c800c0818df10005f4801207edf80048080018d681108801a18e9e400940800eef0024b4802c0336a4001e080064d00a6e8807e340bbc026e0800a97041550846e03288c02ae78a4d80028754608002c84883000042218f8001e08088f30014c4800e08216b9000530804e080619d01a9b480045e3e240006080927d0021c080980805f3b0027d0801c06a6f8000e27409c00040917eab000024805a080074500630080200373c0000a,
  0x800b237ba7e8807e4bfb3400c6062460001e080044900dd3481700833b23000154831008a967900006c805a080c9af001050807408001bb02e298800a0802fab01c14c800e08019ab0ddcd8804c08018b300d5c0815c0dc6c8025e2fdc3c0104080004f080006732f1c5001e01f6b8003a5c115c001a09a7e9b000020804208013672b69248012322888000c080015d016420804208044bf01726480344faf040006b6a22800241f0560000808032ed0576b0801e03b4ec000a050880000c100002b516258807402cd8000a80800971007bd0811848840000380767b0015a0940d4002c081491700353c8148081a8f900068481400689ec00e4c0169c01d808293c300009c81747f8a74002408001672d918c8050080b5e7000c94800a032e3800021bad0c001008000710b1dd48042581670008c3a3b68004c87f3c0003608011a50134c4801a,
  0x54b08004208125030003ac8076098a445000018802002cd58004e906bd40034080033b005f64803e082f4bb0006f88006081123f000a0c801804012c008ec06e4000260a1aac0048080136d002194802e2a4608001e0852de900021c8008042314004cafa4540018080004f080016f201145004203897000ec07e568014a080010706638c80c008013c3019d5482c84efccc038c23c0a4001c4fe624019a080122b052b708004080187701e94880180888a8001e080016102331c801e0800355a221c0802a08096e5000474800c0acadc00120b8bf0000e08014cb05d844803c12c614002408036ad00975480c0827a5c003a0803b390010e082ba5a581c02220817ec300042880880800443aedb4880500800a8131f1c8800a080062b01683c80320801d7b147f80801ecd2e54004008342850000848026229b08002a909e8c003c080348b00e8048022,
  0x9474800163959f4002c5d335c002e064cf80030080116911c4d8803e080179f01afcc801e1e2ad0003602cdac008a819dd0003408ce43d000018814603e51c0090081c3ed001544804c03438c018e32a17800e8080654b00ebc880a208002c5530acc85247c32dc00060858da50001008082084ff810002dc806e0800cf71b9b60803008092d70073408070999ae0000e10046c000a033570001a080a72900ba448004096ad2500000c800208052ff02387080402f6b500050080260b0196d0800408153e3000498801a08045af0026a480a0207a2c0038081bd4500024480520800823011c408200bd62c0002477d50800300800a7f27f688801008007db005e68803c40bd80007408003b92c44a8808a0800515031fb48034080003b080025909bf65041c0800e4b0e6bac83ee0b68f8003808e17bd00003880100801aad0043f8801840ba38010e98133c0032,
  0x88f4a90000e480200849be50002bc801255c340005e08004430e20448006033a08000e4d96b4005a1f67a8004e080024b7430248022a253880056080022d00bb94803a170d7800d4020a80001c09121800c0080002b2091a8811a03ffb4004e080079d26e5a880020800ffd00162480a209565a500001082bc0da17802040800b6591eab0807a0800a670149fc80340238bc00560807163000208801e08028210a795480700af67400060816fd900030080860998740160080eccf00401481520a8670003408005990540a8801408001f3014e008006050884005818e1fc005c0d0bec001808006fd04d414807e61e0e00094080006708000c50501a9003608013d901e084800c080551b01bf8480cc701f1c00ea08115550001f8849a0256ac00281e936c005a081f6cd0004b0802008089450015b0801c08010910052f880a8030978003e0800d130594348012,
  0x8006bb6ff49880120800427008f1c80300801f9d00909c80780824f5f0000b4800e753e6800a02013d8001a0802bf305279c805808006830281ac803e08000fb08006fd00eb7900f4181fb0011c08fa4390000588006080152b000c2c804c08002d7012a5c80183d788c0164080006502ff6c80fada3b08051e8095e40028080d7ad00030c8030079ca400c00800251040434802c0800b1509b164800a27b130002c080082707bfb88048ca49c8006603e66c00841a4f44000404c4f40068080bf89002614804c0803e5700c1bc80140802b8d017a4480101131e40062667658001208e3b45000064804e081568b0011688024080052f0053f080462a2e2c00d255b9c0000e08453bf0000a4809a038250004e081033900182480c00800f4d0078cc823a08002d703e22082a80800d0f0ba49080f628646c0046081270700256880aa1bab7c014a080089f0049908040164b500006,
  0x8000ef02259c800c0acc2c004827bc34001a07feb800220806d0d000c54800e2947b8006a080501d000dbc801e6ceb6805121346fc00a20805f630045708010080316d00357080a204c1ac000243337800100800089022b78803612dcec0096503a3000f651dca401580800d0303a204813e080002f1f6b8880640800137021210808006a810001e0802b2705ba54804608006d9021228808c893a50003a08070cf01d154800c19c224001e080033b0969d88014080007198a940805a081169500247c801205ce88007c0800e6b3da5b0800c0388c8002c56c780002203a25401280ed17c05e2081dda10008688004080643900f720800608ff16f00002480aa3597400072080028108002a5037d8d019e0800abd138c2080062885a40004080016101722c80120c29e80012044de4002c292d9c0034db7a64007808825d100009c8096,
  0x8011d1036cb8837e080356500925c8072acb3380022082055700129c802a08001fd08004430083d10008080015104fb20801c0802c690243d8800c080a8b5003630805c0803457006f88807217f46400d609ea18004808003051e3e28801a97b9f40004080003595bf2c801e2b3bc00056080a18d00080c80220b1cf0000608000b5025224803208003f121ade0804008071ef001da080800800df300166080fa05721c01a0080083300ac7c814208018490416b8808c3a633003fa0ef46c00380800fe900829c80240e4fd400280803e650150cc800c089e0e700005480740800af303887c800a08001eb2307008006163fbc000e0268480036083dea700004c81060804bd9002ca08030080010d474c0080080800067153bf0803c03d1a8003408003710e379080bcc985d800ea08008c3007a8c81c208005a700ff40814a07fbf4001012bb8c0018be0df4004208191b9002148806289ae1400e8,
  0x238a9400fe08000bf0800257025cc1014208054e9000c8481460819961001f90805a080091d0370dc801c093aec700000c80b0080033700920c80ea43a4d00064083fbcf000048803208010f145665c800602ea48009a0802ecd012c9c806001ee040036080023900646880380f7f780010080027700b838804808000435e0638801408000df19d350803c28d258001208122ad000d348048318484032808013c30e05ec801808045050010ec804e08025ab009438804275513c002c1a891c010c6c48b401e80bbf9bf00000480ea080e003000850804608002d72d725482dc1af12400180802867086acc801a3ed56800060405ec006c0ed334006606d768002868dcd8002c0ac870005a022b7c003c3d4fa40010393ec400024c7600001608077d500ffe480740805dd700355c801608009f5a4f340802a108654004e08501eb0000908212be493c02e2,
  0x808d9b00331480b20800455005f58818808125ad000128804005ce9800561c0424001c0562a40006621258001e2d86ac00140800ae703af4c800c08007cf0060a4804e080186700247080460831c8500023480920802f8302428080540416d8013c0a33200006029c34000c04b984006c08003f5bed73c801e0800419c9808881680462a801560800e71270f848044081de6d00071c803c0926e40016080009d34db808390080f02b003c60801e08002390800283008bd5000e084880b000088800cc02ab000360801d9904535c803cc97d3c00187b293c000637c7f0001e452da400360803b9f00bca8807e082b90f0003dc809c08104b3000b2c8058080cf5f00018c80920800cb90278208064033ca8003605b5fc007401e11c004208000a7253780801cd1c0e8009608a1b61000084803edbcc2000184d7770001e0806409000a848012179b90006a,
  0x5d4f8003c464e200084aac1d800560804531001a0c81aa1b3aa802ac042080026440e3b8004808008e9061d98801e258a4c002e82dc7000380800905003ee080460bc61c002493d7940066080fc0100198080a2080685d008a54804a0405580004520e60004e6239dc001803e6f4007e08000bf013a8880660241d4005008006a16876a48070080e4b50054e480146aa20400180802f4501289c80702615c401b003813c010e080014b00cd68831ec72cfc003e0803c97002b60802a0813a4000a01fcc8002c08845e7000020804008067c101692080de02775c018c04bc6c0014083719900026c801898536c008a2b006000100800fa7152b80801a08026d5011854800608011f5010cc0805808007e1214a70805c08009a92ed1c8813e0800137a09364819c09360c013a0801105015610808a0803dcf001f6c8138,
  0x863d0900016c80104ba7dc00aa080d5590005e0805a08cd93900004c801008001c9017dfc80146a1dbc00060893217000028801808184f9000158801c0800c73009690815008071150007b0800c080010d02c088810808022630090a880ce106d3c005a0802a890a00288018081a7af000428802208019930f9b34805406ffb400443a1024005a3ce9c000761e48b401b201b1d000ba33943c005208ee1800140805815000410805408017c900116880300801bd70047a8826a080152906505482aa5ede8000200800bb9277640801008001cd08003b3009ba100360837b0100009c803008076b700e1548020b4c04c003608005030117f8807e0a9c64002e2eb7b0000c0855e430000a8800c0326a0001408019330009c8800a080006104f5848038080061f00a384801c080005308000657d709d001e0801fa501320081d001b02000c408152e100274880140803509001ed0802201d55c0038028cfc0052,
  0x30d99800120801e0701d6c48020080066504daa480042f424c00c804133c0060080b26d00014c801056bbfc005c0efe7c002a0801f0d01d7d0802808722a10000c080c808278e10000708594bb2f98007e13e15400f008000c11028bc80e8080033d00a01480020801127001b2880460284640012080210d042108805008005fb10a2e88036c5d3bc003005221c000a0816b170004c8801e1308fc00060806839010aa080360772740114080590301dcc4802c08fd235000034808e5a2fb8009c68fe2000125bf584005a60aa2800021e535c001e0b50b800cac1dd0c008a08000f1051ea086663e9cdc00020809d3d00041080126ce83400de05b31000a808003cb1c1ea080423f2f9c003a08b41ed0000188020082f2310001e8800418a6e0000e08c04390000948006d12628004808010c1457748800a08163c900099c8020,
  0x1b64e80004080004f08003730a4af1002408007e11dd8e8808c0811ddd000a30824c0801aab00524880ca08a11401320802fcf043800806e044bc400120830ebd000100801011e6200012080183b03f7748042090e467000018806e07287400dc3f3e04007a084e977000190805e0801f4900504c806e0800a3d001e38800a1ceec4001a08072170005f080be63cb94003c080260509ec6480da06e4e801ba080017f08d234820a0802cad00dc2080241241b8003e0a294c30000148036c9a19000540842d9d000038805a080a153000d94801833a774003c83e2c400c40800503cafd1c82b402074c004e080afd500106080e8080002b36105080c00247b000141df06800940800a930021c080200801ec708420081060a893c00740801633001324805403ab3400040812deb000dbc800c04e4bc00080800e350351ac800a0805671000de0805c01fec8004608003ad0132cc8072,
  0x96265300003080780807e710007e083f608000a708f7cc81ce685f0801080565f8003608033830013a480da080c56b009b7880223d77fc004419a68c008405b02400042087f400200c75ec0004b8683c00aa0e7370003008018c10159b0800608025070f00ac8036326fd8006a05b1c4001e0800779023bc8800213f8bc001c0842a57000054801a08077cf000218803627a3f40100080872b000d74809e0843d1d00011080dc08005fb00853882420800a8100512c80221433d0002c080673f000bf88022d2c0fc000c09ffb7900000c8036080072708008f90028b100aa100a9c00ba2a1fa8003604e4b4000608008150cccb080461315a404ac0230b4003427e61c0002080143b08b040802e84ca7400440804a4501669480100884ac00500ea5b4004201dee8000a080111505696480321000013499b20802808044590004b0802c,
  0x1eeba4003808016d9022934801e080aeb9000230800c0b8988002808000bf0f05b880242d48c0007e09438e700000c803808009fd00c814804eb9e558004008068c50052c8803e459ae4004c08068ff001eb4800208009c732d220808a11cb3c01da080e8010007e880586f9288053c080092f17987080280971a000140802eeb079868805808002390ac87880cc610dd000861d86e40016cf32580044080049da1c3b0800604826c001c050274000608000890c2b20802008368ed0000a08016080052925d34c803c2c6e5c009207e1d8000458be10003817de20005e081cd1b000264805a0824421000090804e0800a9f001a7c801208013270a0dd08014a3f108002a080013905cc24800a080aabf0001e0802602797400704ee4cc00301e4e54003e08044a5002378805803bd780036080156500321c80380800d790c20a480a60805cd70006c08018,
  0x86a8550000c480300802e7f02e14480460800463139ae8800e0b5444006c03d18c006c080020b00fadc807208001191c9f78827a0801dd7036a14861a08003d72be260806609056c001c0589bc009808025bd01bcd4801e0848c3b000130800a0dfeb4003208c6480006059c3c002201d958002a080017b197b1480300800599007d94801217c3700014326f18004002e4e8004a765184006a0800161039480804e019efc000c063ffc00140cd9aad00000480040801c810008dc8072b66c88006e081454900016c80520b1b280012080431f014a54802a0815ce50000c08024080c4cf002c8880203cd50800a008943490000d8801408017f30103308082080028d00dbfc809e0801741008b1080280801eef003fc0835c0803ab70008988306ca98dc00721eb6d8001e081627d0003dc812408003b3006edc804808004eb108cfc80f611c418001a08003011d227c8064,
  0x3955400820818101000108801e080cd3d00797480127eea78003c08007e10b964080c80800527039cb0830c0453f802560542ac003808145f90013f480107005e400120db468004208008151d7a14801422ba340120108d6400580800713a9cd4c800e080b3e30002008012041074000a080045d003948801a3f0bb4001e0806f7900d898800408091bd006b1080420a8e3400320a94e870000088004080017b02c22080fc08000c1029238803008012af0016c8830008013ff0205f883f00813bc10004688038080187d01230880300b16c800100805bc90033a8802005b92800d60800d0387dc5c805a026328005a0eb38c005a080259d0049b0808608006cd045a1c802408020b102aca4801e0846bfd0000e0801c0800269025db8800c0a563000e008016a91b16f0803c02e4f800de0806db1000604801e03aa20004e05a32c00100afa04006003a2b40020,
  0x8000b308001e70161d900484fa85800841f873000a6080043f5db1fc80381f2734004c08000bf08000c57d4e35000c925a4c003808000831b3e84806608000890b376880220800923198bf4802608001a50800281049c590016080063d002e44806e087eccb00011080f00afd90003608009f5249bfc81f6080116f04e048812c8ec74001940731a80028080c6910009a8802cb94250000c080010704ee088064080010f3b7f90806c245688003c080002f08000971f26c1004a080069d9396c4806a0c3c78003660531c00260678e0003608098fb007c6c827008015c1000cdc83c630d67800045fcdc0008c452308003c08009fd00f8308004080260f0006d8800228d614003a222930000c1049e80030c72e8800aa080188f0042bc80b208031a9001e00807a0ac87c00520801b830118f8803808041bf0018388064080067f0dc050800c079398007a082823d0000d482b64f71d8000e,
  0x8002c503256480b408f69c022008000bf08001192d561d0038080006baf517c800a1704300012074d54000e08063f500031080585e7400002a74e56c006c751b2402280218dc002a08006a12fbfb080f608043ed0260ac804477fb1c000422f494003801ae6c003c0804db1000f04801803f17c000a08002ab06796881a6091e7e900001c82a60e3cf0002e08003130050f480180801127002a9c81c4080092b32c89c802208005030279a88038080555100acb8802e09069a300003c80e608003cb01630080840807af9018ea8800c08002c5143d2080400800fb509be20801408291050001a880249f8090002e0803605031524800c4a96f40074ca71c400c417463c007e96a050000e083b89100018480d6118db80156083c41b00012c852218d9f8007201df34004a08000170e97e080106c24c0001aa0afbc004e7130b0001e01e7040006,
  0x80083f1532b8800803222800b8072138018640e0b401109582dc0028080031d006ccc800e08000e31bcac0803423abb8003e0b568404da0ad7e80010080049d01114880e615b864004808000d3080014b251cfd00e4a0033400660860e83000148804c0800e6b2a9c00803c3b2668001a094d97d00001c8012080144d001990801606f114003c08013f901a034801808108110002dc804a085c4800242b4780002e08008a50a935c80b4196fd4001e61938000a401e7b80004080002908002c51f13110026d6856c0040d88d9c00060502080020080015b0800595015c090052082f48f00009c8012081b529000db0803c08064270003a88030080035f00e718803002edb8003e08b41e7000064806602d250001015201000241ddac800240815b690001e0806204985c00160800101014910804e03117c003c09f66c00020d8bf801fe,
  0x809fa3006cf0801208b0bc002411b3440002080d0e70008c0802202222400065fb950000c08030950139c8805c0f77e0001c0800ef91c03c880023f8764004008009e316ce5480ae0924da1000018821e34e1cc001808001df1cee14808e0801475009d808048081b0a10000908024080110b0df42880202cd6e8000c080119b2cb8d080e802748000860de3ac008e08add9d00007880484f762800080800b931b1d68805808142810004c880200800f5b1d12a8800c029b70007e080254f00061c805e11a4f8000c080a5c5002d6080b402c658004e287a0c034a9483c800ee0800a6721bdfc806c5a954c023008017d5072c04805405353c01200800097080050b01c97d00c4046ee40192080004f063ba080300800f0d0bbec0800c08009eb02b81880029a942c0030081f745000514802a08023f9007f708016557ed4009208940850000a0802802dff0003c,
  0xd93c680018097ba5900001881941ef67000240807fcd0004e8812c036d10028680dfb4036c08040f703ac14801e10b3f0009e83fc6c002208000b308001b101599100026928cc003008006c575b62c800a0fe38800380785080036220d1400060629500090081cd9b0017f08048140600003003bea000160800191017c1c80325f1dd000300a51f0001c0807057000708806e0804aef002d1480180808c0b0078d480b22dc5e8004e286fa400020863b5300006880060814dbf0001e4802a080102517ed788022080149f00186c802c10483c000c7a510c00164a0328001a08006d300b17c800c01becc001c080a28300039c802c08b087f00002c8012080acd900048880be080046300747c808c0800175c518548090021c44009c08b883b000014809002058400cc08055fd0032cc80720399200168080894d00353085ce051e7c0042,
  0x80ad81000558801a05038400220e7c6000ba08019b10f03848356080563f004580819e080018510bd548022080001f08000c16f2a0100240803d0d0172f8801e0805fcf0022148150080134900ad4c803808076630040248012080ab190056988004036cc0006c08001396289c880200a842800420510d40034080004f080006504e00d01228f3c4800c61235d400c008115f900143c800cba088c013803167c0004080114700caa4802a08044230056b88030080015d2f91d8805a0803e3305edc4804238f1f00006080010d037c44804e028278001e08044bf0044c4812e456370000408003590654488096080161913332c808c08001d3080031d007ba5044808459970004ec80c009446400120801f0100f2d08014085d9230000288034080006d109c20812e48c02c00ba080035f09e2f0800c082d833000778800601a4d4001e0a18d4f0000108088080722f019f2081048dadf8004c080154300f3c0804e0869b230001d4807e,
  0x802c8707f9c4805808684ef00021c80a40800dbd080f54822e94e6c800a2080294706e5848076080150b10324880243c06000048080002b080010d075b71001e0803bf504e78c805405c2bc004201b3780032080046902060c803406657c000c17fb8c001806df4400189308c400429237c0000c33df380050080cdd3000208801c1aae700090041b50010a0817b870001dc801018942c00080820a4f000a34804e0e2c7000220800115185064817608005ab037ea081260888d9f000074804c043a340380080649301332480820800af30179e8805608008bd01b10c8078b9b61c009a08005c914f1488102083a75100018c801409bad4001c03069c012203b74000544c1ba8001c0304e000500800ffd0ec9c080160801d8900b7b480f608011d7037848802c080010d01331080224e96b4004a074ed800480800e270356f8800608078250009ec8022,
  0xc685e8001c088eb970000c081320220bc002408001678c72ac801a4d3e600070617700016e0811e9100150c80860803023001088802a09a42400121713a000300804261004240800c08043af01f0588064080474b000720803234c60c00e20800aab04ffc8802a0800337320334805a08000e96af3b08026080024157d1b4802a30d9f0001c080230b0087d88002125f5c000403dadc001a08116bf002d2881ea32f3ac01e8080066502d0bc8318bed14c02ec26a8dc002a08000bf0800107087ca900480204a800840f88800006080405d00899480260808d850003c8801e6e4c94000a038c28005c01f5e0001e4fcd24002a0800d01005210803c177e9800160352440032024fc80004d2af800038080351d025db0801216df5400300801ec500a94c80040994e3100000c8042080042722bf00802a4ba3bc006e7b91900582,
  0x8016d902b4ec806c0801ebb04b35c8120080032b00608c804807b6ec00040816d5300258c80c6022428006c080050301ec3080021cd1c400241c7d1c0040080073700dd94800c6d1004001e0822d6b000090804208000e989c484801202506800060899c4001833b514005408007b501b14480da08002e71544b0819884ef2003c6049d3c00582f052c0006080159700b148808c3c6c80002824e1f00158080326b000680801c0808f690057a880a4080037302ed00805486e10800341b6390006244e3cc0046097b600092080a5e900b27c8004080013901ee1c804a0800fd101762080100800e7d1860c08066137acc002c278b7c000a08088670069a880123e50d4000805d73c0036080763f00113880100b731801080800fd30763c880f6080078d0c2e5c84be0806e29008b90807c0805aa3000df8801e080017f2a005480500800acf060f8c8042,
  0x821e830002608078080253d01c810801e080021d1874848004081ba0100126c80061312e0008c0687880016080032b00ae2480141b74840012daa71000180800305033b20802e081638b001b3c80d20803f65003720801e5604fc001803174c002408006d307d964805c1000043076fac829404ef34016202871804b4080002f053460807e052c2c0050080f1070009ac800a1a99d0009c080015d019398803c0ebc8000260800c4126d0d4802a08003970064a08004060348001e0c3bc4001408cbfc0022080009508002511469710054083e8850001c8801e0801319001584805c3b21d400042dd1940014442dcc0022040620001a080288102642c80060f7a600022640d4c00560ece10001027b370001e0545c4000208000bf08001e70318110094081370f000348808c09c8b00066080876b00058480701eacd400da0810e530047f08636,
  0x9018bd000028800c0800649350b3080520800f9502e704801e6a0d7000080801855005840803c0bf908006c01a59001c6024f6c01500815c8f00210c8026080023b0149a8802854e2f800d4082280003c08001cf560f1880520b76b4003805b97c0114922b1402a408000490be3d4802c080dc7b00230c8006080283d0082a0801c0800647875088804a0d650400061137b80078053e78000aae7074005402417400e4081753d00120c802a6988800044267a2800160ff75c001a0a0b2dd0000088046080049d05f16c82de01d4b00336085260300013c8130a30a1c000c1000061048e7c8048079f740060080009536861c802a080152b00241880146b1f2000d0048f000024080004f071a18803cab24c0006016c38000120800eb900717c8006080a855007290805a0801ae3000d2c801e0800d1f6f89a0808a0939d0500000c8056,
  0x90fec008e2e17a800020806ca1002824809608024f502e0a8800a080078d005214807408008bf02f83c82342b697c012c08515e70001e480cc07204400229e0280006008021590dbfc0807803a9b0001e08019fd0027b4800204033000663afc94001c08000d30596dc80a81ef7a4000e08cacc1000020806a096cb4000608d3c000908c4ae0002a3c7c74001e1fbf30000c01dd4801229728b40046071f5800080553e801fe08004631909c4813e0878fc7000020806608017770017fc802a259d000052c1da24000808028750313cc8058080139300a1f4807808002a1016e54803e01a570000a080033b0132b4802408021f100435c80060804f750370f880a80a9518002a0541ec04e0075294007408000fb080026902af65009a0793f800020804025000c34803694a9480006080b54003a39ddb80008,
  0xd0ae3800507b03e8008247fcc401c20800119026880801a0803c530012a480780819eeb00038c809408690d10000e48062080027700f55080de080b2ff00020c80f6080205103aa7880e80800251361938814a0db54c007208000c5080017f0cf18100740825081000398805a080064110bf1c801202d7400010080012508002e3035e21008ababcf40116080010f51f22080b494464801a808001c16c7b4880da08003a900d834806a0876ad700006080380a096950000108028080006502646080420800295039abc8008670c54007c022a64008c06a51400f60800455009110814408059f50012288088082186900013880560822b5900010c80a0081396700081c81440806ca900513c808c081297f003f44805205d5e80030556de80014080033721e1808046b2ccec000208002f500979080a201aa34003a082b5c1000348800c08061cd00a3e08078036bd000a8060ea000542ec51801f408012731a393080f6,
  0x42ea200034a551d8001a0801b7f03aebc801e2a1d68003c0d74b0003c0802e5b02aff8817a080033dc1273c80ca0631500104080003d07910880ae0802e85007aa485046551b4006a10f6b00092ce7214001657cfc0000608028df01035c802c274ec400160802eb70037b080740a96280016c837540030174c2400260201500010093bd00030024e10003c0664c8000808018b9122ed88030078f98009c045c700078080206301f16080d608007cd076554812e08d1bb1000028814a080080f004024808220a6c00104084fc010000c881682924f803529d0314000208078dd000940804608191170002dc801e0800427003978801a6db7c400540800a3d43e4cc80940816c8b000564804e06a278000e0800ddb0106b4802eb78460009c0800115030ac8808604b1340018080078d0709c48070a7976c0072,
  0x803e29035d80808a080059fd88c3c809606c8c000120800c8306269c8040c7848c005008121af00018480400802af1007914800c0660e4006ea08d180004080280708bc80812601ce5400980800841295c34802a7cb2f00610081546f0005d0800634e7d4003c672474000e053d70005477b888000408000e503a2c080c0080023b01b54080a4389008021c08001af041d4080181064300006bd940c001e080305506bb188006082664b000a7c802808010f3065a2480500801bc5003d2480580800fd9001f4480240dd10c003c0801391204ffc801e0f2be00006092704f00002480300806ef90006848042095c51d000030804808000a706b760869e30d65400123ee640003a08105670021fc8020082714900014c80169fbd6000cc0dab98002a08030d7000ce4802a0801727004f2080320cbac4004c0801f970053c48024028a94003c08053b9016e9c8062,
  0x801c2b00c33480300801fe70034e4803c08089230010048046949ff801220e5f9c01f2937c000154080bdd1001ed88168082cce70003d8803c0838a89000150804814e3800144081a47900076883506575f80012222a04001c0804b6502f574807e080004908002810def0100181302f0000c080067f2e330880201076a800120f367400180dd3b4000a188bb000320250240186080d51f0009e0802467d978003009d498008e08009d94bc7ec802c04a75c036411099401b60805ed901491080080801ab10072408052279a5c001811205c001a1fd1c800584ad498000c08009ef001d10800e33751c00240e7a7c01d8080860f002bec82ba0691180070046188002a030d44000e9c3ab800362ff08c00520801543004728802401cd40000e08012fd17e54c8022081cb710007208002080b14d001ff480ae,
  0x9f4ba800440815d310007908010080004f080006d03c2710056081d7470000bc8012020e000042050b940052085e3f90001688078080044500f168802090c0c8001c08000830dda908086193004003c0ce384002211e8480066af17fc00182df72c002408002e7006aa4803c08078610012fc80781ce33c004a0818ccd001f78801c5a123000aa08544af0000948084148834009c080047f003c14814a080276b0491d8846e40e68c0058080085f3627cc80663350d0002c555da8001615a4dc0068199d540004328dc40006088681b000138804e08000a302a2948026080013908002d70371e1002808000e907aa3080540800d1300c2e88036082ab530009b480f6bff07000180803bd102a66080321775d4000a0800dc900b5988032080123701253c803463fd4400485feb840056080019902b5e080461d9ff4002a01d8800062080022d0e1e148018,
  0x12a56000bc0637480142076eb4000e080028308004070061d90004b61b400038080107326b430802e08c31c001208005bf0c315080140803a030008c8806008001b780c338803608058030026a48384b05b4c003c0802ba5001b648028d8114c0494cf4b8c001008001bb69acbc800874aa1c002205b410002a080aa1700a8b4804207b318000c080243d000a20803c080020909c8e880e406b3a0001808018b90808b080122633ac00083c1cac00d61ff89000500831ec70000b080060d4b84003a8cb8f000064bcf8400060890299000078801e08006f1002db480143622ac008a08005d500a66080060d7704008286ba10004e08026f505d894825831e48c00621ae28000300879f910001a080060687c4002e0800025080006b267d99005a081640500021c805c0841e4900016c802e08001af08001eb04ee1101f408000970b24488442080933b00c93c8006,
  0x800359005e74802a0800515a75ec0801e0800d2d0b5ddc80240816fa50005f4805c0800557005884807c0a09cd500000c804408001df00e2ac80e4148ebc00f46dd96400c8082dcef0000ec803a08005110158d080420889a4001a0801df500c8a880e4d286f0002a2cf86400100808f59002f1c808636c7f0010c080144d0133c880747e551000a008039bb0082b08002479474003608000e5236320807e03bd1c003a08018f5145dd0803608042d3005cac802a083f80f000390816208057a90002f483903df374006e0801df900fb90802a08014e3002744800c1600c4003c09fbec0018080acf70003f4807c0809b9300066c8038326e2400420801bd9016d3080280803d21011460801a08006a11a58ec80b20b5a5800ae0826f8d00015c81a626fae0024aa4ba64006c0801127003abc800208408f5000370805808000e508005270108010098ce0810004608004a90066e48054080421f00dc44801e,
  0x8006a300da888020080122300498880180805383000a48801e092d2c004208013bb094808807e08016451c037c80540902b40036545d2800220800e59015084804e0a4808001403e8a0016857e3b001660a2ba7900000c82360800f0d00dfa880040803a51000510804205304c001408044530067f4814808048550024fc820a080041b006e4081ee0a7ec400060800511139bb88010080430700cfa8813808005930242888060080397d06616880020819481000d34800c0804903011f8c80583d3d94008607bf50009c3643b8003c0800a6f6c9d00801c08258170008b8816a080083f00337c801677269802a6023334011a0800c9d005e68803808032cf003c5880420807d09000914801e2fdf98002408010a30dd770800420000073f45d88056094f85d000014802a05f038004e55cf1c00126c36b8005e0801297008b14804e0801e8916701080ae080249b014f1c802c1e39c403f4,
  0x80be6f00058080ee0974640054126714010e08001a50125a08044026d28003019ee480154230af00168080002f08000893b9e8100d408030c70021f880060552ac00f00845f7f00014c802204bb280024080016700a9208042119904001a1a47a80052245c4c00da080a37b002b708264826318006003d35800100800443bf19d880261b7da4004c2d6d4400ae081b91700085880ba080ecc30051b4820a08002a10c53a0803208069d300d9e48040225c9c00b405e80c00243936540008083fc2f000394802408024410af21480369a95c8002208000650800097077a850006080042500ef588086080a80b003c1c837c0800b9b01a45481d4080552b000c84807408000b5080018502b1a5005e08150e9000d088014081dd770004c0801e087f7b10001348052068b20002c72b998000c080fda900019080b408000ef0c9fb880dc080011901fef08108080c88f001440806208026ad009814800a,
  0x8000a3297d688044080041b080052f0040a100843fd798009a020a54009c0468fc03d8080015d2f47bc805a0813ecb0000d8808a28e2340002036430001204b0ac00060808365010000808403f90801a40803259009bf080fa3dd394019808000fb080061f0120cd000608044bf031f80803008002410f56a08032082365700046480c6049390001230332c000a080188f22e498800e082329f00023c801e08546000666c3ee400240801ab106ef3c80580800a3100bbec803808104bf0002a48040b7527403126157980044080299b07b04080100680a0007208013f9007efc803e080a98b000440803c101488001e5ebf740006080009d01b80080a20d667c00be081c4a50008408104080d3b1002b88800608017bf197e2482d6420280005e08c01fd00005480a4032704000a0809941005ef8800808013d50088b8802208002416101dc805a9a85a00092b3fd4400de,
  0x80125f026fd0805c0806ef900d2088058112c38006e11dfd4004608000a301f380823c08010912905a881a8080775900202880d4080745d001a90800c080f043001228800a0b27c4003c1c254c003002b584006608012230957c0803e0380bc005439ca0400280834c550000548018051d44004e0802ccb032a00802cb5665800060800623012bec80520800161019bd880307845d801b20844b5700043c82a4643494002006d5940006080085d06ba20803c080187d00ddc88004253ce0007808000830809108030080132d018ab0858a544ab4007e7ede40001c251358000c0ffcf0003802f30000300b4ca00022087fba100009c801e0800fa720c0a08084082450b0002288062080a85f0014ec80300804417003aac804e08d77800ea01ee0c003008002330ac9cc8004cdbe040006b3493000720801d7500d07480180b67fc002a,
  0x5eab4001c0c051c003e0ac4f000160800e2f07e6248060080006717819480080806d0d00d4b4802e1fae98002c09af40000a08019c70017048056080035900ce8080100800d21003a2080080800eef014650800a08007c9b6ba948020088d7910001048058cc7434002c18069400340800a8b023394805408172b7000144825a58f430005a08007ed046eec80160805aa9012810805c102038052c08006bb025140819a0895ea30000348010368ebc001208008db00f198806c08000c70181508020175270008215935400140800af143300c800a10aeb0002a39fc84000808119cb00361c80300800fb319a08c80a20e98d8000a24990c000c67047c00508fff6c004c0806e45003a5c800e081909f0003c8804227effc01740803e110070b4813e08014e31f360080181da770005e0e0244001e08000e307192880ce082170d0000ac806408000df2219048012,
  0x8007f7006e4c807e1da5e8002408000f15e89c0802c185398007c0821deb000090800808004a3049a2080ea6052c400400881f7d000024800e02213000060f30a40040080026900665480d81bf03c08304c2f4c001208088fd005f3080241a1748005e08002d7267e1c8044120d04003a0800aed5b5ff08006080139f0015248012080305b011e808002083177500020c80182e2a4c004c080028100dbfc801a100006104b28080be0dea44000c08044090203ac8020080058f1ee30c8096081e07f000b8080584d69700014026648000a0809401000324802a0809c2b002ac080263b47f400700da9dc0012080012571edd08026080580d00bc5c8084087943f00007481f20825921000ed881ce0881d7300010c80d89299440022b0b638003008001d3080022d00a939000c0592b00042080092501b7bc80781f9314057e080001f247940804601bcfc00060385680002,
  0x80642700054c802a08000d31a812880181d1138007e219d14001e08069a30002d080440220e802a0127ca803b408283e70002c080040311880042080047f010e84802cafcc84001c27d74c002a080247f00dad0809c080025100b868805608006a30e5cfc807ec3df7000580802f0906f0c0807aad90e4001c0de66c0018080074f0136ec80300806c67004d9480c0080107b03be748030081b3ad0000b4803c46f8fc00120812a3700049880aa08032e9002d0480246b40dc000a080a4d500d3988062086edbf00007c800622c2b80040bbba6800a8080187f003f488234080089f00b9708014059f08003a082110700143485a80dc67c00fc082cc5100061480120b5388001c080059f17a690802c28f798002e0800f29120f6c803c080009548e7548068042d0c001c085fbb100003c809e08058ab01e9a0800c0391e8008a03c4b4004208025970075508076,
  0x20f5c0052084ac470004208012081b68500078c8084080181d06a3bc809208a8bb10000508022080759d0048b4801a08220850000c88040a6630803cec5864c00340349a400200800355065e548160080bea90041948042080065300249080120811fcf00018c803208018b32085688064083400700060081382ad230017005945000ba29cf8c006c04cf8400e4079fcc0046019d7000c04cd9d0002608104cb00231480340803f0b002f0480200802e0705d29c804004e12c000c0805383031d1c803c0800503008a84802c084ab330001248006080050901c868808e02f75400bc08001379603ac821c01e4c4038e3ba9c0002a080800b00408c802408853c00d8080060d0298bc80300801e0100360c80240800c1116a9ac814009442e900002c80240812cf700045480300835e4b00007c801208011c52cd80080040802c1700652880bc01dc80001207a65c00120725180046,
  0x84a80002c042808001c0811593000b708020083ba130001f08006080036d00404c800c0803b5300509c8010090acf30000248002080011502a328800ad04d3c007a08005ab845d20801e0874e670000bc80247fff3c0180080160705b064802e245580003c080e1d10001c8803c08004a90165f08020af13b0046c182f880218267098002a08007f7073bf4803633f5f800580da6b8001403bcb000100806539000570802c072b18001c100001308000531cb601000c0db40800060801a3500117c800c08003d7609f3c80720801b05017820806e04846400640800c2f0ac074808a01ad18002a0805387001ecc80420744f0001e08000a3019f14800e08011270096b880180803b1b002138804009862801d60800653003f1480060800761319630801e4b316c0172427f5002363ea61c003a0850b49000030803e2fd2a4002460f69400040800463007a7c8080,
  0x800e7d0495d880380802ee702b40881ce083e50f0001c4814a7ef84800107c735800b40806e93000540801e0800c4141958c80020800757046280804002010000360800e210085bc800606a0f8004e0806d93006ccc801e3db0f0006008005e702f3d08038c7a080009a082a5230001148056863ea00180080c600006042c7400400800251278de4802a89a6c0001e0801a89040434805c080655f00e284801e0830c07000610800a11e074000c080156b08e80c801e080017b00e1d8803c0808ba901089080246c5688013e08015251af8d4807a0801849000d48805e1cefb4061288d778002a08072d700369c802a08001c11a16908084080195100be3880bc0422f0004e08009f7001f04800c0801ad70012dc806c0321f4001c103ee400020801c45020558808408002a501b6a08016080006d023de480146878d4004608001011a574080321245dc00180801145037c0c8016,
  0xcf5e8000e04574c00100804973016dac80601000067489924803008422d1000354844c077dec01de075be800bc08de7610000108004080013dd0e888801a67fff400460484f8003621aa6400380802443004444802e100008908000bf01d6d1001a08010730a09c48012080283d00605880240501500022080067f2c6784801a0800e5d001408800a9c0da400540801945037854803c081213f0000cc800c0cab84001208032f9001bd88078080048167af28807207fc8c034e0800455aeeaa880b60800b3f01cf84803c08009f5541c6c8046080067900c4688014034120000c080170f000ce88100033438012e08974c02c40800f5b47807c8028082252b00015c80060806079000a688012056eec0002465c20004017586000061ab794000e08004ffd49d588046080062f59cdb4801a0802605083a58800408022bd00c4b0800e7d77f4004e080cde7004b2880fc0800949050900828c,
  0x2fe58000a0800083031ee4803c04730401bc12a3d400da08001371becc0836608c83d100001480960813705003ef8804808075e5001a08812c080a1ab00ec60803c0800655376e988016080092b43026c81c80800c6d15d704802a08b5463000018801a14731c00162794f8005408055f301719080420800565038b44808408029c30009fc8120080001d08000b55b890d002a08000351adc30807e3fe8a4001a1fd680004e07490c0016080023b00a8a8804417e810000c0874a230000988030080025709d1d880580ff8e8052a0800529025ffc800c0804e05015afc803c4a6f6c0012681100000a080006108002ef03ebbd400608026350076e0806001b5a001640a59380004175530004a125b940052737c8800620c4b74005e08158c5000408801403b2f000420800335011ee4804208028bb0063c8832808007cf713e388026081efe50009c480160800115080012511d8a100087e6a30001c,
  0xb219400302d81e4004208009fd0d1eb080180800dff498de083f80816aff000490808408030ef006ec880c033d708003498cac00018080028300bb508002803a2c0018084654d00007480729e4fe8001052fb78003c08003a9009ea080540a0d88003672408c006e088f52d00007080580801e2f0012c0819e0e91540102b92b0000c6080337f0015cc80141d9e940054062f540012080006508000830e31810058b9cdf000140801f97006b0880a8181108001002ee18001e08711402b25a526801be02114c000a96421800a408008e9409cc0816e0803d970005b4802a27c49000780802c090a7360800a0399e400c608001c903660080f8396c70000a0cbdfc00060300f00032080179f00124c80a00938c4001a06c9f8009a9a9d64013e01b88800140811e930005c0800c08006bb01a5888018,
  0x8033cb03087c800e080274d00528880a808029a1011c4880460490140024036f8400066a3b48003c08056e7006660801a080159b000b2c8016080092b0249c080780800e1d07af70806208003f50196548004080340101083c8030089c1150000cc8038081d77100184480b80835f5d00006c801412eb7c00ee27b64004ce09809400020800b471010608006080314b06871c80060801df900af8880240710c00004065ad80018080022d0076f8803e08033d3001edc803a23251802d2080009d476b0c8052080085300b19080240804e67013c9880680801727002078803a03654c0066bd43380032019e44002a031340002e1458fc00540800fa30fc63c803c0a865cb00000c801415a06c004008008ef006474802402b4c4002cba838c00900807121003d4c80300800061049da4807608468910000908488080007f4cba0080061340a40036023eb8000c0834e1f000190805e,
  0xa87f0002a654efc0012080121f02c948806606caf400a008094e10002dc80124044a8003205b25c005208279ad000300803c077328007e080139f00938483cc0381e4011c080030117437c816c0a92e402e4080729b012884804808032f9005f3c801608007092d04e080061e8a6c005601ff78004e0cfbbc000c080ec1b003e0c8096080094d01c4688006309bfc0028080039777694c80ae08228a9000090801203b55c00442b0a8400220803ed7027c60800808051110074b0804e08007db0026fc8046080014b2e600880440567a0003407717800126bf574002008012c10155cc808a0803c850012808016a7bb9c00f2078f70058e08000830f709c8204082ab6f000adc80040802ab900057c808608000fb080014b07d5b9006408001150ac4d080ce08214010000ec801c08028df001f14801e080051b0ac1a080604834e000b60800a7f01cdcc802208033b900aa708006,
  0x80df33000aec806e9428a800400801d3f08d0788020080010f0aa7f8805408334b5000100802808008f500405082e20800a8107b9b480ba080003b08000a309c649016a0805777001c3482a616a76800340803d0d033450802a08006bb0151a480300803f0d00236480260800649336a10801608085ff000384828e080144511f808801a0800043064f64804e2ba9d80006125194002208012fd01a0e8802401b0c0001404b638006c08116b90043c0800608003c76b8e5c803c0800a210023cc802e10000df075d20802408004a908007570037c900c80802c0f001e2880342a46e000ce0ec81c00160800095020d78806e033964001e08b9c0012008000a308002ab114201035808242b3000150802c0894f8008e080b015000654802c0803b9f002714828808024dd004604802e07486800e605bb2c00160800347c107a0806603321c00b608092ab002528804008000c1053aa8801408002bd01d0c0801608005930030fc803008045f70150e48002,
  0x49706c001208000e308489880280800a1f1b1e78801409cb00000a21e6f40012093eb800080800c7700dee88144b9fbf0000c0829467000428800aab68f4000608010731bcfd880b60803f5f00363480e20d3398003e03b254016608000c56ecb80828429ee080076080dded00056482a20288f801cc398f1000ba0800083080021d0c4c5d001e08003b900a50080180224100008080076d702d40803c02423800120fc47c00040807dfb000864802c0804d1b000994805a080eea30010f08046080014b230db4803e0801f7513193880300802ed30139a8800a7cacc4005c09e5ac003a08014cb0020e8820007cee8028832fa680052080c551003d2c82520800257006390813a1dfbcc00241d5ab400180800dd5008f9c800c0800b030880548046022380009e08009e3014ca4807c08001df080024100f325006208a908000a0a0cbc0012136d100006,
  0x3cb3c00400800fd1052a3484f8029b44001409b44c001804f4e40028080a5dd003204804a094030007e094f20100001c801e27651800123c0194000c090274001c2c7174005c0800185095bf4802413054c005e04b64800623c1ae40024080135d11cb7c802e080075502f400800e0ba42400ae0800aed23f608801608009e30019ec80420800427006a688014082d1fd000050801e15700c0030063064004002487c002a08002398670c0810208005b3018b04843e023340038a0803be302e68c80260806f65000560802a081daf7000aac805408072cb009994804c080ae2300474c8008029434002413596400060807255001f28809645b32400040817ec0002080008b08002e70264d100ae0801fa500083c8060082b5ef0000dc80121c5a100018083f38f000040811a087503700004c80108e15d40026080ff710005e08016a8c8ac002c,
  0x8033f1001014806604fbd80014587f9000540800b47002a88800a0801d7b00144c80ea08002cf009d208012080143302a864800c0809167002244804e1d8788003c080035b60a59080120ab264005a08a91800320a00ac0370043efc000e080397d025d18804e0804c15002ecc808e0a146000200801edd01552080364df6440016134d18004e14acb4048c080c4f7000b94814c78d8ac000a04c098003027d0680044080115f004d8080040800d8706bdd8800808063ef0003b8801e080085975b3bc801c0803bb900d944800c0bb2cc003e276e2000060ae22c0058081a02f000eac800c080004308000c70d668d0002abdb08009c0803b89020090800c080002508000c51ce059002a13427c001083f72400020801a93109640804e0804e3d004dfc804c02166c001a1cf408001e080116900332c80460819e23000ff082a0643fb000de080590301887c808c,
  0x3e130003c2e582800f0148848002609693c100001c802e08006530032d080148ebd480006082077d0003f480100a206c006eb4c1c0004608009430100a4803608123dd0001f8800eb9ef3c013294e60800e2080067f22725c823a0483f0053a512754016802ad74001802cb440020080230900484c8018027d3400063028600010c7c680000808002652dfbb0801e08003d1093dac802208001bb080046900b251007a1c3b7c00240f1b94001208d7f11000070801808e2349000020807008009f701578080080800209080020b0a7811000a20bd4c001408092b900061c8052a5c4b000440e4ec8000a084afe300015c8032080534b00f4308016080012509d074801a080016105cad0801e080373f0062fc80d20816b8300299082d0080244305311082fa091f8402c4235d0c003c0812b810000dc80300974bc00160602700026080008b0519048040,
  0x8080db00024c80380802f41013ae48012781778000a08011690051b4809603aab8002408c92b900003080240a510800cc0800da3090db080980809505008020805e100003b2e2abc835608028d900fe688010087e0b5000108801a02199400b408010691100448028b8dae4004e0801051365d90804808004fd02184080440b41c8f0000088334080378d00183080d4080002908000fb6c0bd9001202b67c00b408046d500199c8066080082101013080160848055000054808402b44c002467eabc000c080023b0e4b1c80146dfe2c001c08008a50409d4805408001eb3977c4800824117400d228c60002b20369f403ea0801f5100d9d88010080010dd92ee8801e01e3fc00e60875b450000a080042dd39800b0080177726f048805208a34830000248066096eacd00001880260ca574000a019998000607dc4c0042080365300f4c880421742c40012080008b2ace108056d5f104000a,
  0x80002b13cfd4806008005810c92c48006a97358001a080933d0001cc800c080051519957c802a08003371ba618807c02ec80003e7f9c84001608011150051a8803001c3680054424a70000610c1c400d2034da001d60385040324080c47300106c804006012c01749281dc002c0808fd500437c80309530a400340801c3d00a434801a164f90001e081524002808002e32cc70c800e0800713006008804208007e1098044807008486670000e4802409c024009c0b8b2400140808a0b00aa54806a20000059bf508809608006a3195fb4800c03354c0192065580002c0a23f800f6082d683000bbc837008003a106540c8018cfc0cc021e08047ed0052d0828e1cc8f4008a0801db306ab40800a0800923012504800208036350083d88040093798000e0801df5004384804608018d100c1808030454020001e0568ec005008294d900008c801c,
  0x80867d00046c803a0800f4d034038801408008f902a7d080d014b770005a080076d0022ec802c04195c002201c9e00014089a57d0000b8800408000833567f080080800fb300bc20801c080031d0222a8804a0824995000724804208004191df6b08004080ff7f005cb8801a08021b300aa448270080079d8b558c82bc08004636a743c829608021c708443080180800c8301b5e0803408020fb002f5880300b6838006805669800100809e470023e8809608007b500408c807e0801855008b8080ba080092554a95c800808048590005cc8070027aec00148b2a0400161ade28004412c64000ee097c8c001e080325d050d788014081d89100020080160801945009f24804408010bb0042348036063da000940b2cc801d6080012500e3bc817a0a55b1d00000881c8080a5d300105883420878cc004c9ae4d4007e0822627000a50803604899c00920801a51002c60808457cf28001ca90ce000de,
  0x804021001cac801c0ab986b00000c801e080a0d9000480800c3b3c880068080da51000128801c08008c34f3aa0804208023b101e32482d60801231001290804a0801c2b035a7c806608024dd0025d081483a6bc0003e08018b900242c801c125cf4003c080169f0012e480380fb624004eb5f4d8026eaeb214000e7a87b00024080008908001071b3459000abd34ec003208013570050b08018080032b08004a300e0e1005408008cb001a788006080b2f900018480240931dc0018080011b01edcc800a08ffa000060877fef0000248072080750700111080140800b51633bf8803604f78c004c0807f6d007e3c80202ef5f4000402292c000e08003fd03062080880800047032f1080360800a218f78dc80d20800083029dc080aab95574000a12eef803da08093a7011554807e0800313014f7884540804d2703fd80803607758c001a0db220005a0683b400280800acf5c92ec800c0800e215f1054802c,
  0x8054610030ec8012327b08009467002000140800295011dc8805a08951c0040847674006008118ed002a6c80083c136c000c19b0f4001c0800d2d02d5348018130e5400080fff8c00580813d57000324805006113c01245d2604002a204ee80078092f437000018800c03b190003236088401b401bfe406800800a6300b70480a60804e3d007f08802c5b7a4000783908300028565380002c08031c301ed2880040800e710248a080201eec2000180a9ed00048039620004008058f10040e0800e08013eb0015bc800c081bfa70004248022572e3800183bb7e8014a0801a3f00ca7480540806a7b019e6c8014080281b006c94802a080006108000e3058c41004e1c166c00b208143470003c0808c59517800d6083b9bd00005481b83ecbf400fa080156504ae08801408011c50103f0801c08ae9410000188020080003b080006b35ca890042,
  0x8003010486d4803a770958001a08001a5064d2c806408020ab00df4480500801b370cbbac806a0800b9b0d603880ea080e423000f9c810a080a0df001a9080640811171000258800c0800fef018ff080202353f000060a7d8c007236e5600028080010f0143d0800e0801eef00092c805402297c00162fe6200032080297507b2d480fa0ef1d8001203819c0122da9a20012ac5c4fc01b22539780184080160f023d6080b008000fb081980c28c0806c73000348808a01c02c00320dd0b00174080ff2f0014c8806408000bf7b7140805c08755c3000068801e0801a7d0a53948016080179b2113e08038c959f0002a08005db003a7c801208002a52f39d880226c5b14001e5e78f800ea0803571000ad48060080206901031480120504000048080013302fe508054080015d19aec881c20800a4900a41c81bc02ad5c001a0816b77000ab8808401c570000c4f83980426,
  0x80366b01325480680424fc00060807f13000550800a0b3f4c005a0801a170055c8830c3fac500584080025f080028d011609006008002e701e3b880060404b4001e2022800030a80820002e0976740018cf2124002a9972c000060800833011904805433eed4000608000c103b8808032080157d2c7fa4807008016b50b4e04814aaecc78001a01d674008ea9cf68003e1059d4000a0201d801c4030940005a2c2184006c0519f4005a080023b01550080de51184c005e5f1c7800140800f0b087560800408001c91b8b38800c080004305304080540be068004208018070bd14480a4080085f0276d480d208007c97ffd48803608015410011ec80ee080850d0005a0829c0352b800f00478280054024ee0001c0281b800c00801a5102ede882120809c9d000aac801008018df023cdc807e4db66800240800eed0036608032,
  0xc983ac005408005d500852c80b6949c8803fad429a402340804e4f0013d481921df6b8002c0800cfb4af53080221315ec00b0080187f08c8dc80340801a6b01827c800808006d9c362cc80060808ab3001ee8801e08001990a2fc4804008009a301833c802a0811a4f0018d88014150590004e02441c0006731768001e08292e50001348082524808004e52ec6c00120ceb080008134e780090080099b001e6881980802309001568837e0802e3f035dc4828e087838f00011080d2080e1c1004cdc800a4d2a2800600800de5028998800608025bd0010a480200e024c003a38f388007808036590054d880ae08001850201b4803603a1400020076c00000c040cd8003c15bef0007e080d23b0002748004081059d000144801208002410cf558805008019cf12ca28801c080431f0006308024080566b002b0880c645dfa40024080038b033bdc804208011050012308042,
  0x546f400182125fc001e0800565083800809a080089f0048fc80507e3d240070080035f008c1c803c0800b8d02151c8014080201b000c048040080f42b0004bc800608095cf003ba080140802113001948801c080039700cb40801e022974001a080303b006910802876dd00009004faa001d608089cf012cd480062758780016080316d091cbc800208001a50480288034023c7000140354280028080060d1447988090080036d087828802a5b3e0c0072080446f0009c080120804d1b00c204858e109980009c080f08f000528802a0800427027f3c8062080026501a3b080a80d8a600006080a625002924801e08004699a9aa8807c08009c709fde0802a08013272bfa34801208001390123d88054080bc6f00018080563705f4002a023c8000300a9ca0008808005c90470708026083184100004c802a08500bf0000d0803c883e880042036e5c004e4a12d8003c08007cd0834e080e2,
  0x8018df03639480120801529007498801802d8d8001eba172c0024bd8b54005204ea20001e6b907c004e0294d800020809517002f44803a08d4539000030806807d68000420c981400960800be900487080e218fb34001e0801d3f0c12908450080146f119eb0841c0800611012c288022535eb4004a08073f30003e0802a080097101192c800c0e92ac002a08001df8736208030086b4df000100800a3411b4003201c61800060804705001eec8054080035900640480160233580032073f04005482297400160339f0000c081330f000d08801e08017c9023c7c80b0be55a4002a080468d0012e8800a5c6f3401260802ce105cb088050080010d03060880360477ec07fc080004308247c8014085dd150000748078cc3efc001208001e71cb718803494dbe00002041f440012080735b0022e8802a1f607c002808004630348fc8014,
  0x82ed5900021c802607c83800489bba18009608011ab00c1ac842c03a3fc01e04d2a4402d60800827033968801274c34400120802c93000cd0801c291f480020080667d004718802208a5e5f0000248012643b900030080056500c990800c19fdb800c001a238003c2b74c000540800097189df8801e08005e708c304802a08008a5919b7880180801b2f0e254880062f5b0c007a2782580028080142135b5a88006b69244000c53de64004e080018508002830842b900421313dc00540a30f7700000c803601a6100084080076102e8a880080801fff071128800a08041ab00e9f480bc01d45c00de05495000e203f9fc076e616e300140068150000a352a64002009b2240028080064101df64801e10f7d000425ffdb4002c0b0e84001c0ef394000eb7076000121d7ebc000a032e680026,
  0x8346c300005481dc022aa401a208002a5145f0880121034ac000c08000e90e3d2480bc080013300e02480ca10a670001a1498cc019e080079d00830080700f3060008a08003fb01775480205f98f4006a6dce780170080b50d004b88818004a048004202dac40070080024b022a4c80360800b89001e488008080074b5a6988808e080038f013f44809e080ab9d00086081140950980066055b2c00280803775002cc4800c080061766f00c8012081b2570001e0800c08045f7000ee8811a08019db00539482840801f4900225481f608000ef080047f03fde100c00802ff50403208008080385700145080180342e0006a080079d4c4154805413b5f400140800191080028101bca5009a08000651fb2e8802408001190126c080a8054030001208006f102c31c800c080012516590c802001dee400040800b23009b1c805a040fc8002035a548002a9407fc0052080473901c38081280811f050027108046,
  0x802af100c21880a69f9f54002a080138b024978801808bb991000048803025a0b800300996d80110081ea430000f88288080d631002378826e08034af00984c8066052c800024080ada1003d68802c08003cb0561a08046022494009008001bb00c39c814a021ba0016201c3d40116080ca7f0004108012a849dc0090080002919a1d4800c082e9c10006c4802208000170a06b0800608018d7054b04806001c32c0048085c7850001bc807808008a51dbaac800808003730046b4802ad5dc60002a13d2dc007e080008bbf97d08108086ca5d000100807e0d4ddc00de0636f801f003277801b00808cab00151880bc0224900016057c9c00680853a410002a4812a01c8c0003039576002480810ad70003b0801c5b6ae8002608025f90248ec802a1e44d8002e0800dcd2749d480020800371017638805208d1ec000260fd3000460800139cef8bc8018,
  0x8001f32569c0802a07ba0c0276080004908000ad05e101005a0817fdd00042480040802afb00054c80260291e8002e03921c00020833cd70001b8801608005cb280a1c80240800047080011912c75d00b616622800220803c6b01710c8078080df0100063c805a08000e309b97080085d8240000c1f055800405a50b8012609361b900000c8186080010f01b8708032039dac00240800b5d002084804c080fc010001448014080b33f001f0c8382080015b080026502c16100e401d8080050081653d0001b8803c0800595010180803a633804002409d2b40044080f3af0037f4801002a14402b807023c000e50a7f00064021d080050080083f015e3880ae026984000c080dbad003a0480c4080062f00254480a853375400ec080011902d5d480400ff084000256e780005a08069c5000bcc80480800e75016d0c8066080028301a9908208102720004a080063d0d9064801e01f1b00054,
  0x8595c300007c8006080061107e548800c05947000040802681021888803627cffc004a080d04f0018f883c00805ddd0145b884200800a810093b8802ec82554001208017ff08335880200807dbf001f7880100511f80014094fc00022080614b00060c8006080fccd005910802c0376d800104288f8000c080062f8ba8e0807e0806c550002dc804a087d82d0000b08046080079d00711c8078080548f00114c80aa213b0000c408048310015d880380268d80046080673f0112d480cc0a9a6400200802c2300247c801803f83c0040027d8c0296080048101f2e880180bae1800060fb0540028743a24001e08006554b1e00804474bb88000a6d628400600a61d4b00000c805a0593700014084dc09000178813608001c902a2ac80fe0800059030d6081bc082b501000148801608003cb02badc81260d66b000ec8ca3f8003c1a632000a6080135701557c81ca,
  0x8003551bd5ec821c43897c04c80d3ccc003c08002b3006c2c805e0801d8900be088084202e00003893d3700046080018d02699480321e87a0003a4d5e3c002a080004f08002ab08c2f900680805d0b0044d8804c0800443064b90805408003b9029b38807e0ea63c000802e3e40046054c30005a3fa02c0074081270d000754802808580c000e080078b034f8880040805d4f00342080600800acf0017a080d808000490b47508038080010d0e3bc0800a2f097c010e080013d00cf3080320800757008a5c800a49e37800900cf16805ae0806fcd01105c80a00816f1f00017481dc4bc8bc00540814a290000ec802808012b500ebd4806675cf60004e08448610000fc80660800e0900b388803209475e1000014800c0816763002fb4803408014210011dc80061dfbc8005c0800043080038b059d51001601b5640006c28ff80014118ff00004080164f030fa8809e087381d000094803c,
  0x80d65d001650803601b8c4007e028d8800020800ed5587d3480c03e9c9c00a20801c730011e08252043ec400a00406740098080010d01421c809a79b8b800060801b2f00b9dc81087b71c4002679b3b000100800f6b00f1b080480800853018600804808010bb018f30802602c27c00b4082351b00008c80d008008bf0a33d482ac041cdc005c080094f00a5f480960800eb103f0e08006086953f00010480460c5418008608057e50014e480300802113001c94811408007eb1e19fc80c0115094012644f668007e082c8c300044c80ac081281500314480080bdb140054080064700fc7c800608012c1400d3080d00800283140010801a08001fd012e8c80580800be9001adc803c0800e5700522c805a0290a0000c080048b080079f0037f9001815c70800180d0e78002a081661900072c802608134470001d8801c08006f7029c70803e068d6400162e4fb80146080051528012c80cc,
  0x8011393f4d588030cc61680050080fe4d0002a8800a2fef2c003c080062b0aa33480265e91200010080011b0474c081f2082cf7b000174862002856400580831c2d0008c4800208007cf0040d8804640a04c001e0802ba3009f60800ec8c1bc00180802c690007dc802808011a14a8b6c80e65ce6e8001608007eb00d05c802c080e639000fac8096080b5ff0006288028082d8650007c88030094b7800c64bfc6c012208002e70ea2188054080679100196080121f3da400b208000830800161029389002a080316700174c81146f0ec404620808281000ca88120b8b4080068069b780012032b7c001e088efdb00002880229c9f54000e03a5f8005e2491ec00084baf3c00360807063004850803a080296f0014ac809e0808003015220809602c0ec005e08296b1000108809c080060d00bf4080c2080b6db00accc8012117d28006c080009d0da5c080345b11780024,
  0x7e79ec001208000a708319080120804a4100d3a480300b0814005c2793f400460813f87000348801e5a1f2c007222150800140801bd1000f40813c080425302d7f880021fa87c0024080d86700032c800608593d70001708012080099b130dfc800a08584800b00800833003b48814e762864007808032cb000abc806c0800c9d05067c8032187c700030080d5b90001d0806a43fbcc00d2081604f00013880fe08017e102390c80be08008cb04ee4085ae08032f9000e6c8084733aa400180800b7b00b564800c03497c000a08000a7037c80800e0a10fc001808032590060748040080017b021384800208142b50016f080780800dc91c834080d6253cd4006e080c803002ee8802801c038000c08007558cebf080d20800a8501b3b48008080260f00146c817408027af041a8c80900d724c005e080002b21dc688006080030108003a10092dd00060800515a9ca408036494604003208003730632b0801c,
  0x1839900080080f805000c70801606ce94007808002519829d48044080e609003ac4816008006b99fa61483a208014a124ee38848008007bb0638b8800c1233900008080134f00100080061724b4005424280c000c630e8c001e080179500b138800401b8100018080047f0e994080205f4c8000100802cb3000960807aa9276c004809343c001e0d22e000100800e2100ca808018080183700147080120800c89001524809e08001f3021890826a16ccdc00ba0801475006c3880040800773086ee080740fd088002406d790017a08000bf03626c82fa0800b93142aa8800a02072400ae080043f052f3880081b2b5800160800935018384803666ce10009209a1d400ee08005990f1c508084139d8800540498c0001821681000200802ea305ad10803c206ab800580e4108001e080024b058ac4804208e6ced00001880a201caac0018,
  0x800b930dfe60843a086c263000154801891ceec000a0800373037ae8807208001bb08001f702784d003608d82ef000018803c08001fd055da080080811041004790801602bf740014414fac006a392598000c08001611aadb0806e08002d700977c80760800dbd039d08838a1c710c00f6080091d41278880180809bc50086e8804a168a6c000608008db08ef8880040804997001170800e60a1fc005a080016708004d500d7e101320803ebd000a04803408005ab37f3d482d802b06c01ea0c31b00068080316100fbc080282c7ed00002020c84007c0a39a1700000c802048bc8c00120800c61001eb08022da816400140805c33003dfc804629b3f8006e08066b9004a44800608001cf0800223011bd10028785e2000a204a2a4005c0800fd300181c80ee0801c8118bc58806608001b701d3648008080f9a3005744800a15e7a800a80800fb3109e78802008071cb00c9b8801808003f1043a988046068c64007e,
  0x800611179ca080aa096c74005e080008909b1f080020801a110014b4800a02c718006e08004d50800581003df5001233c418000c0801357002260806608005bf0082fc802408212a100046c80781d648c000620093000120806fa3002c14805808008236ed2dc802c4d8c6400d82eeab4004e08000fb00e668837e08010035c0d7c800a01b5b800140805d5b00d8a08016080af570041f4800608002650e4228802a1b01140044081611d00026c80161b4620003e08101110002b4803001c67c00460801c3d00f28880260a16383000014800a0b2098005409129000420801a69003c3c841001b9a401440800eed004b2c8010080059300300c805a02d4b0002c0508a800a80801591008c38801cce6fd0002a08025f7000ccc80140e6944001608322570000a880544e8100003608006fb008a3c802408004690083c480240801a9302928c801a57ebd0002801c9800030,
  0x1a684002e0a7d0003566bbf24024408001c9015a14803008085a9008544800217a238006a15aa7c0008046ff40018080094900271480120214d0000408010030046f880186774780068024808002a080021d1fca9c804608009f702512880b40febe000da6d8cdc00160806191000300816208001c102e854821c04919400fe08013870018c8802407dfc0004008002bd01014080960800923001fec809e0800a7506bcd88232080118309be8c81220800fe906097080060801fe7001844801e060cc8004c03aa100030019b3000080800d3f005e60801e89c9fc004608013f3011d7880bc289b2000c0081701500136080d6083b62100033c81da0821acd0000c0811a3779040018094bb7d00000c80360800d21008f1080141b1da8007c0800971114690803e022784003c08008f9030b14802e0800047322080802603366400d60230e80354,
  0xe60a401a2342a38033209e9fc000408541b100008480063148b000380c6a400064180af800440350b0010c08004c7126b288096080d4e30041dc819e0737100030080079d12879080f0080017b219e708062c402ac0016080266f0a8e40803209612bb00001c802a08000294cdbe8800608e942f00001480120802ae3000e988018039908000c0ddbf0009a0800c0b01ab148002080253d024428807c3781e00038963e3002940808a350020a883001c0a6800c40800b650ba840805008032ad002ae0801c08a44310000a8800606d47c003e3651a0000c080adf9002e78803cd409f0001215be7c0028080239500558c80b405d69c0284080a5f70072bc80120803d330090088052080069d5b96ec8008085011f00007c802a313b40001c024558006c390d5000123e94fc006808631e50000ec80d0097734006c03df740074,
  0x96f300006080055d00d82480421bf000000e8c7cf400100894175000054803808001bb08005110182a50054083acf3000134807608001df587940800c080049d029ef8800801f618001208323870001f480460800e714efd68804e19661400e60800515010a80814a117ff400720800c0b003508807e4c95bc040234ef0800b8098658001a08000896cacc480640517ec0018080003b080007f06cf550060131d3c0006081bcef0001e0802604c67c002e6e24e8008a080295d0024fc804808000970760bc805a08021af0044a0800608001154e8e8c801e080010f0a2dc8804e7cf8b4001e08009ad001f808020080107b0e6b40804008005cf008c4080360800aed002a24802428f2cc0008080366b000c4c80303c436c005e074fa00056080933b003304800a08002f52ff76080120d0e3c00c00768cc000c06600c00120800097080050b02f941003e080028100955c806cb09ec400c0,
  0xb2d880002080268f0012bc804c08068ef00021c803208d44a700002880180802581000c988004080013701377080180806a930006008056080a7290011b4808402e5a4001e08003b900dbb0808e5b0bb400020800251080025f01a53100cc17ef78013003f5b8005044c85800283d2c1800cec663a40192080346302631880220800c890edffc84dc088e1c3000124801008121750009b480120801c8b00b5f8803c0933d6300003080b449e6780006080486d000954801e08010a503ff608056080060d06d5ac801001e03c001208007278002b0809208055f301e8ec80ae0800eb7004df080100801723047cd0804408013af0011988046081b0250002dc80569c967000046d2a38003208002e75cb144824c06d72c00de080763f000430803c0aa8bc9000008800a261324000c080387103f054801208002b318c528806c08018c7006f90802a9df32c015240d2d802804e99180338050788001c,
  0x918e1900003080320800e75000fbc8022080067906b388804808002a500e988801803dd580056329bac000a080269b0048d880727ff34400560825b010000b880ae080d9790001948004080535d01e93c845207d35000960802c0f06e52481f8080433300db3480660806c5f0075e8803a836dfc001e080170f0373c880060f50f400aa08a337b00005881a842e328000c6116d00006066e7c0008080045d01619c802a08003f5080045500af01002a080655700067480a62d4260001401d968002208019a3050c34802a026b2000241000049080009d0313f90018080a3a9002e9880561b0fbc00f0080076d00510481f2080357100a6288016098bd4003c0aca94009608022e1004e4880080420c80160c93768002c02644000889dd550010204aba4040201e1f8001436e080007c08013d501756880540800c2f01872080020881ec0036080275301fa308004,
  0x3353d40072080a0210074c0800c08058ab0050c88048c4500800300ad36800120804e0500182c81960684d8002608061c900ba4c85e20803e0f0005488046080013d0800305014b45023a08000670377e880562f653c006423f2740008080611b008054801cca8b04002c080125302905c80181c9a84005ebbbac80032048584002e03c2e8004808003730612d880142153e0001c051ac8000c01f1d000123bb464000208013690016a881189e2938008a0800a57003774803c37cac4000e02f6f0007ebd3ca4000a08000a302f40080e60517f402280804465003c1481560807fc9000b088222041ca400ca021660002c09bca9300000880282661d8002402319000363e2c740038083ea61000334806408001fd237864808c08049b500139c81ba0804291000e408038063230000c07f2880090740a080004,
  0x3f430004e0802fcf01dcfc801808024af00131c802e051168000608155dd0000cc801a0a5d48001c08011fb05f25080b40893d450000188054413a60001e0af1c4008a08008e91a595080864f17ac001e08018a7000b7880120cc11c00240800e9b050bdc8010058074003832e27c00480800b400282e614c00602d8f94000608d5a0006e02dfc4003c0dfd8c001c0499d400a208065a5001ad0820c14b62802806c0ee8054034d0b8001e0b00ac002004db24004e1453a0002e080358d01071c803803022c00280684e4000e080fd6d0001d880545c174000160ea8dc00300800e35007af4800c0800269bf73b48006080353b024f9080080801471003100801e3887b4007008002a13655ec802a080064d00ab30807808006a3301fe080120800089092bbc800e0803ee7005a2080180277d00006,
  0x802627000a20801e0472bc00cc1800007acd814801e08005990032d08018080335b013c20834e0801f99005c648132036c6000443393f800580807d1b001c988008049e980060083a8bf000058800ac9e3c4002408002398c99ac802a080b45b004f688030073c080062080175d007414800c08000f1013d448016080007108000d344a18100a80816bd30000f0801e08018df003cb480bc069c14003c080f91d00018480ae0802ff90055d881960800a4909cf84820408000c101770c80300811a91004d0480080aee5c002a07a950004808004eb0138208096020fb4003606de6800040801a21011b808056c56d44000c0825fbb000a64807608024290030f0800e048c3400940820f93000ec4804a080c27d000ec8802808021c7009618800e06204400a608021490039c080440f5a88000c087f20004c1ae668037e02022c054c08003c7006b94800e047d280006080364f000d34801e,
  0x91b9280018051cf80022080092b6f25a4800c080010f016134800e08042cb023bf080f40d93f80060080003d08002e727caf9008008504530000e881cc08004cd07fb9080200787f000180800ed101466080180814099001f7080be080157d001d1c801a037cc0007201b374000601c090003c08034ff059198804c08025b102f340801808000d301e8d0802c08000c1015088807608295190000b48014080055700f26c80a80233e404920804fdb018110804002f91000060863f400501c93ac002a08ac45f0000508096778db400b408225ad00008c800a0800ffb002328803cae8c100062162bcc004c0800509635634801209639000020f79840040100006756067c802a08024410136c8800c36d1a00024119f28001e0839eb100044480a41b8c0c001602179800781dcfe8000e089a8a900007c8004080247f06675c80f6021df80006081201d002f7c801e,
  0x8f178003817ae18004c080040906e4c080a8933c9001a008000472794f080ba11143c00ae0807a4b01276081ba02718c00140807381009d1c800402654400260558d0002a95af94006a080038b0138a8804e0803ae501e44481b8081497b00068c802a13ed1801a20801537013eb482a0080024100a1048026a9a548001e186994002a0846265000118801e08daf400580810f5b0002dc8024092e5c00260800755009fb880340802f110994e0801a08003f50bc78c803a052c0801500876c9f00004883a8080002f0e49a880cc04a4f0000801b46000060800347008984802a01f4000072080063d00a934801e08020c30026e08004080015108b27880980b09c802b60806dc30076ec816e100001f5cbf208014075d780096091b2ef000014803a0800cf7186dc8800c080001d08002ef1e9d8100503db2600048114e900046b684ac00020870f870000408024,
  0x265254001a080010d0800167074f31008401c6880052ab97a4002408002cf0b076c8006020070003608156bb00084c8002080023350adc0801c09b4d7d000018802c02d4700024b7c81800dc08001910ad730804a08040b1005bfc802e0339c00078080065528a310800c091ed8002c04c46000e434d1e802e60808425007c1481a4084e96d00018c80f8084bb470002a4815408007ed00f8f48062080089b00ba6880720800a6f06e3cc806408351eb00045c80d20802cff0328c88026c1e73c001224eed8005208006d358656c8006053fb800180802acd000558800608071ef01c164800229e898001c080006b40c8c08006080316d01d09480620802a6d0070f0801208009a30049fc80e408023b100104c831209b3e0007c08000f1125b6880060800773001efc809e080113900536080340807a80104080138700aa3080760802a1307fb6c81ca4bb3b0001625ee1c001208003b91946a0800c,
  0x4d4cc001e0800c257ee9108032083d0ab0001f480168590e0002a08a3031000024801208078250003a8800608566ab0000cc80205f404c00540800409058b04801221c2f0003a080198105a384803e080009528d260800a094b3c0098080a9d900031c80280806ee9000234800e36433000be080019905bd64800e0800067080006b029be90030424708000408002a506f51080260b83201000004803003fe4401360384780018142428007408001eb021980805e2cae1c050a605df0002608001df01973c83122dd240003c0a32f80036d60814000a3912a8003801c978001608001f300f30c800c0802f7d020eec80020805dc700c230808808010bb018d8080120801e6d00678c8020081c40f0009ec80b23b09b800060800907037fbc80321d1d880036087688f0000f480160803119000ff08008022960000c94e508000a080002906813c80200328cc0028,
  0x8034ff00084c801e080044f02b06880b40801d990132f0809e080ff490019fc83d608002390068e881228fe8ac000608041cb0255f8801208000e50800167019845005e0800397967638808a08033d300d2b48026080059900590880480b6a580036080025f01bd0c80103401340008080876b001dcc80049aae74001e082090f0006d8802408006fd00210081921bde9c000e2074400004080111500a2d8808c02906001e4d946b8003808005bf4d5bc8822c080092f07491082a20803bf50027a480a24c1b48000420b080002c080170f09d5e8801e05a76400ccb070bc00100801b4706b46c800caef54c00680838a9b00077c80220801b731ac808802008eaa80012240674001608000891740a8800c080050b6326a080080802c09022150800a08009c71d379c808408004076a0b3c8008080008b08005fb025c4d00040a9674300000c8014068da4004e0800e3503dca883700801cf3016a88865606f5d40010,
  0x8002dd075198809e0e6c840280080010d08001511f21d5001e7700d0000c08000ef016c38802048b888009408015490d3770804803d08000140803ebd000a58804e083521300008c809a08005290773b8809211ce0c02ce080004703fc18801408015c500572080180801609007ed0803a0801051004344809e080024100784080180801ebb0d39d08228024640008808000490867908020083d9c70002908012975824000a2a0558002a080065b0230348042080189b00fa208024080ddcf00019880149067f00346029c640026080020b00d8688058080021d00fdf88020081317b0007588040349908006e080072702d1b482bc656eec00ba5942a0002008035410180a0806c08016e507dfc8800408012530b844080380818827001270807608001eb080033b03092500a41585b40028080101f00417c80a80254f4001e08003133125408020061e80000a1d23bc01e8040bdc006c0800e5d0014748178,
  0x8001b13ff10880f20802ec100d96c838e08008530047b8803e080587b0002b48048080103901db0484ea080305502ad98800cb403f00024022308003e090c4400060391a0003c0804531004b6880240800fa30960208004080033704ad78801a071d1c004222d2600022080006d08000c56d4cad005008245890000c4805843680c00320800269015808800c59a730000a17c00400300800da300243c805608007513fa79080102cc2b0001e08034c90004bc801808082b100246c80c0c8436c0008536f5c00fa080006705dba081d6a9c2ec004808e61b9000014801e0807211001fb8813608011a502be6c8002055f58015a01a99400dec6c078028408001bb06800080a608097870024cc806208139870001308010100006d31a91080863dfcf400180cc53c00b44edcc4003c080013702df34804810d6d400400d653c004806e514002a0802da1009fc0815c,
  0x8023b1005c1c800808030790015c48006253810001208071c30015bc804c0805077001fec80420598500056080130d01bdb481cc10fb6c021244b3a800d61164fc0030080042d032bd4801a08042d3007408804653dfb4002a0818c5b000ac88048031488001a080cf7900245c802208009a3224ee0803e01ae54001c089b32900002480085051a4007009659d300000c801201dbc8000ed9e1dc006c080565f02e7cc806c0801c73044cb480460805d17004b0081260975c1f00000c8086080c3250006c8818a01b7bc01340a902401b00804819006a34839008006d916370c810c08026b3003e64803008033410005648002080a8c700b870803cc20db8002808003c7016848801a3d58bc001e080009508001850dda29000a081fe7f0000e4800608002f508003470064f9005408099af0009f0806eaf3d240088020394003008003a90064448042060c6000143b7ff80022031c8c0006,
  0x2494c02b64af550001e0847dc10001448020080020b00928c809601a30800540804f19000520800408003df08005c90078a900320800727015b8480702780c4003841026c004e3830a80028080ceed0004f88038074a080006ade814000402e3bc0078357bac0030100003d38409c805c0204940030071dc4001608025d9103b60803c080022300916880560259f4003c099aa95000014801208010f301f1e080720ae134000c07ae3c0010080d3eb00486c8032598ee0003c08006111227588054039dc000c608006b90a923481420be0b002c6079954002e085cfab000078804e89325c00020809da50078c8801c2663100002080006104dc24804601e5a000186bb9b0002440000035aab1880180802f51000c78801a08008dd79174c80d00802ee708a65480480805d4f00ce7c82c0080077300412c825c0bd53400380807dbd0007cc8010,
  0x80001729ca3081e68483ac00666db2e8003808005f32ae738801e081f07f0002cc8066080127903db8080340800eef003a3880500804f4901877880f6023a4402023964980042036f3c00020809095002300800c08005a7098c7880a0071da8000803068800460800f0d5b2cb4805a08000bf064578801e080017bb958fc8068076a9c00060800d850a294080a22acaf4024a08000e311d1c8800208042dd008174802208003fd5e3560804e31a61c00080804cfd0002e480188625ec03700803a1f03629480a4,
]

theorem S0 : RSFrame.seg 52065434000000 52065434997580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114410010104514014514114514414510510514514514514115105105554551555514545554514145115155555555155151544554155554555551555555555511555544544555555555555555154545515554154555555144555555555515155555155555555545544555555515505555115555555545515551555555545554455515145555555555544555555554151555515155455545555155555554555155105555555555555555555554555555555555555555555555555155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065433991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065434000000 52065435000000 52065434997580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114410010104514014514114514414510510514514514514115105105554551555514545554514145115155555555155151544554155554555551555555555511555544544555555555555555154545515554154555555144555555555515155555155555555545544555555515505555115555555545515551555555545554455515145555555555544555555554151555515155455545555155555554555155105555555555555555555554555555555555555555555555555155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065434 * 1000000 ≤ n → n < 52065435 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065434000000 52065433991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065434 <= b) (hhi : b < 52065435) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065434 52065435 RSData.cov b hb hlo hhi
