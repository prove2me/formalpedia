-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999771
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:37.904958+00:00
-- url     : https://prove2.me/submissions/84d5785d-259b-4de3-a431-65aa906f8dd6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999771. Every even n in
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
  0x83d2290001688012082554001a080074f0960d080180800ed100c3208066080020b00efec81f8083fd40132080065b15824081c008007c9c339c080500802fdd00c8e080160c123c00120801c4500105080fc080bea90036d88020080cf9d0006c8802e08e8e4003208011c5034928801608021e9045c54804a0802669000748800a08174a10017c48006080275f001c98804e08001190211d4804a080051701ad58802e080014b09b43c800e08013d5003bf0802a08003a10045ac80a6080089f694fb0804808130690002a083fc08003df0e3bf881ac08000a708000ad06f3b103249e72380058204b280098089638006c08e4275000010801c0800fa30013388018080c0ef003ac880ce08072cb00184c801c0c1d34000222925000300e0ff00016080156517ecec8072081412f001aa0804e4bfd8c001205cee000260801f8501f9348042080023b018530800a063f0c001a02c768000c08071690002b080280800577780ae09634,
  0x801105084aa88018b08ac8023e080067f0255cc801808000e9365ae4808c08009d905defc808e04642802240809e23000580811a029764000608005db029540801208b4bc002e0800d3f02cdc08042b19414001208a078005c082c31b0006e08028028f5000b6080fb4d001a8c80d86b596400cc080329908abbc8070080baaf00441c81580801ad7012af480488b1b5400040800e3b02d4148042a29270003202092c005408016190098248006253d4800520814ec700033c822e0808df7001518822a34b71c000410371c005a026a7800200800623010a1880460800c778c4a74801e080010f025080802a0bf4cc032a072048006c01fe00006863deb0004e0801d7d0824d480240802597035d8c807cdc245c0020080010108002dd08826500b4174c8c001e081eea70005908042081e63d0015f4801e0803f37002530801e34c36c003a456c00000c,
  0x100002b5e4b04806608fbd800de1df38402d08d95cc00780803659028b8c800a08008330b230880bc08002ef37fff0804e08071f500860c80040801eef00732c803802eb5c0034080082956ac84802a08098fb000660803c08002d7d4d67880c6b3ec1400e4080694f00578480240800ceb03705c8080065bc4004608002dd29b5c08012105a2c000c0802363000a4481aa2ac7b0002a082197900038480141413ec005e0800e6b00b59881260c0444008608002c50249e080a004e1e002d807ee50003c07370800120982b40034159f3c005c01e92c007e080170f0250b8803c0824643000700800cad4e6800360510bc00300801b5502390c806a08004b10032b88066080006141f6f480de13b84000de1f1e740242080003d0800049041681005208007e169a3448006080017f012ed0803208010a30013c4810c080ab5b004f14801a080bc03001060801c31ec180008,
  0x80398b00ec9081b62d55540268024a8c0006058bd800360802d1f0005948006345030001208003d70218dc80380800515003b5c8082080010d0183d8800634e39c005a11e60800020802ba3044e64801e01b7b8006c082c1950000a080fa080046908b704803c080815f000834804836357c015c081ac1d0001a4803e080031329fb9083726681c400540800e1d00296c80280803f7d00072c805c084dcb10000dc803c08b2c97000014800a08004a3032190800e080158f0db544801e73b4b80042080065500268480820811d11000690802a0801337053b14806208031c3009178800408009050593708144080bd35001818835c080094300191080220800293006dd4804408161f900026c806c0801d7101946c804006b1b400080f2d8c002808001cf11b944800205d5d8000a6d27ec003c0b8a1c0012080031359bde8800c21648000ba08003fb24663c80f22e14b8024c0801a051f70f0801e,
  0x80de290001c8801209593400180800ed5018294800e6d58d8000408000c503ea608060028c200014d01f98001e056164004608001c1969db0800c03388800020802203029e9c80581b78e4004808094e7001e9c8002032710004c08053ef019c08800c0805563000ba080241bdc68005408587a700003083b6100004357e6cc80dc0805cbf001e2480084f999400406caac4007408021e5012f5c838208053db009d50803808002dd0592a0804208b7703000014804e080028346b64080161adeac00780801d7b000b048048080069d0b3ea48038080033504b64c802e31e798000e01f12c005e0800eb1003db08026080052700f49c80468f2938004e096e940002081937b00075880a0080010129d58880300802ed303a5a8800e0804549006b0c80ee08004456a3560808608ab76900007c8396081cfbd00024880ac08003fb00e250801e080291101076480080800be1001684808805700c00f2,
  0x63db48003602f694002408056ff00576c8026080004f0309e8804c080127d266d6080b409f6847000018801ea8da640054087f781000024852802ae34000c08227a50004ec83247fec240008080f15500587c8030080795d00024480540c11703000004806c5c5fb400646abb04001408c1bc0024395c6c000c1c7e2400360801cf900d23880b408000f1080016f01d0f1003c0e3fc8006a080079d0936fc800e34223800a0d0771800120df3440008080007f08003730f53d50012096a29300001080220800d03026784800808006ad0084448022b76fa80068082b583000c98806a05eaac007e0817cdd00043880120804ded0010bc800c3b06640008356e04003c08063430013048040757be4005c027b0c003c0800b1102f2348270084b7af00003481567519a800c6080863f0058248150083faa500007c848608077050134e0802a080008b080012501c4ed002e08001bb02a5d0800c,
  0x808f83000870800e08024fb0008b480b2080032b0db3f0800605ddbc003e2be00800f4080146f1233c080e4080298306c528803808021f5008df881f8020a9800b24967f400e604ad58032e0808d010067748014799cf40018080013308001e701030d0034080118d188a6c805408048b900054c80800803be100db64801608004b1ace6d8810466cd90002e0800a7501e03c80cc08436db0000e480e04ec4fc00360994071000010801008006f700d05081260839e11000144804208014bd175e60801408005ad04fc288036046024002a04acd8005e0800b29b7459c802a08007550551b880140800fd907fe40808207e57c002c36664c019e0818c2b0011788004a80720067a0da3a4002808004c19dac4c800e8c24c00006092ebb5000014800a7481a000620803d1f00a55c803c03f0a400064a0f18003a183a8c0080083cb410005b4805208002cf0078c080d41901080010,
  0x8003fb452edc809602e360006c08002ab009fb8818aab93b40032023710000c08000b50ca948807c0803aa90006c08042bf5b0c0008080011508001af013f55000a094ca1d000018802694cbf4000435db04004e6e85a8018e082cb3300049c82560800419017e20822a08006d33009a480b408617ad00002c801c0803a1300102c801e0800175018e70800e027284006c2652ac001608017b9000b10803808006410047e0805e03e8d40008239974000608045050083d8802e084fb4004e08006cd058b9080020b42fc002808051790024fc8042081831f0016f880e008016332043c880280d9ed8004e0800185091c148044080111502af1c8048d8022c002844499c03c808030cb0005b48106093f480038081afcf00045880a6080033b4ae9ec822208019db0651a8803c080040700e970803e059b9c001e08002d743c3d8804e0803c1100b20c8054080016f015fd4813e080448f01de788094,
  0x8022850e02e0804e080013900d82480780807dbd0001ec807839e73c002c0801a0508f3848052080051103cc78800808032b300e3c8814808005090139988086ae10fc02b8080222b006d24811a11a9f800700868ea30000d8801e0966db700000c81a00801dd7006af482500807e470069cc805c0800ae549d924805431dc2c007e025d80002210000f11c19c4800608062530005708012085bf21000174807e52365000745f307800060804d950168dc801c0808f1500330c800e0802ba900213880100800c89001848803c021150005a01a91c000208017330025a880b408004ff01063080040800cb3006318801a080d63100076c808e0806251024f48813408009ad088090802204faf4012608006a359e740820a080092b0123cc802c08c1c6f0000748054080451101cfb4802208d73802b808006a1009cd8817c226900005409018800240800335044330801808008153ab860803408061f10010388018087967f000048803e,
  0x805ed901147880240811ccb000510803e08003c70a5c1c8022060990001808004ff00330080d808005a7005c108014040c48027008013d504128880b8046c68004408021dd02215080a2080c8e30012a4819857e2fc0012081fa3300008881c60800d2d03faa480a827e55c0018046ac400180800b7b002b8c818c080096b00581481400801efd007a248006080047f03d108804e0800d1300baac805e0217800038080044f024f10800c0800e71005258803a080bcb70002f480560a032e100000880a608001f7009894802c081cc8b0012f48492091d623000010802203a22400320b7e4800820802d8900174c802a081715f0020d08014080875b0002f880340800e6b02c580804208000ef050db4809808007c30fabf4800422d76c00d21a916000060871f230000b4801215f750007a0800bdd039d64800a08365890000788018081c703000fd8809ec9d9b400600800de7117adc80700800089080014b035d55001208efeaf000048800c,
  0x8005ad0dbfc080740d33e800420802d1f001d7480ac08005033df53c803eb05d00002404ddc8000a08001fdd9c07480120805c0b001f808072080152b00b094803808682f700003480961e0800002408050c9002a28806c081a0e10013a0800a2588dc00480807063004494801222bb58004408018490037f080580800e2f10f56080180805bfd01503080b40800053080010d28393900920805b1900028c802408021d7004b5c807cd93b8400541b83c4003c07656c00260898b630000c880360804faf0031848004080002b08001991ef9cd403e040d08004e7546ac003c0807361000634806a08001f302646080860800167012cf4800a0800089266b8080e008006fb08bcc0801e69d1bc022c083577900024c849801e93c0102352428007abbd864001837d9ec0016261768000e0802479093a3c800a080316d0020e8802c0800b032752a08078080085100425080600803a79027a90801205f06c000a,
  0x80003508003b31a2da1001a081e67f00185c806408003716f9594806808029a70006d480ca08024dd04a1c08038080109300e830805a080204d003c1480400954b40054080146f071c3480320803707007090800a080018d08002c501cd95002a0800821b10198804e06594c00c0300354002a791e08007a66c82401b408011d7006c8480e6080a3db00d9d084fe08009ef00499c80180486c400300800edb008a348040318204004e081f9f90000d881d60807bc70087a4800cd73e34001e080a9070005a880222181cc000c1a3cf400120801d7b035fb8801a080046300ac3480222005b0000208062210021d480544b90f4003a0893d000200d6a30008808000c10b478080c81bc0b000220c705c000e63cbf00024025598002208064c700036c807e0282d8001408173ed000920804008020ab017fa0803c080214900424880f0291c7800860834e2900007c80b21be928042c,
  0x2fa298003404cb3000a8080059f03306080180849a170001b0804808016bd000c6080087c621000709e8890000608000e3080015d014dfd001e080017f080033b00ade900300800ed102b69880b03bb678012c080e611003b5080220862bc001e0810525001e30802a080c7c100819c8002080254f000f38800c01d960000a080003d080026503ef4d00300819a930008c4804208003f100d78880ae099fb3700002481be36a25001ae5e277400860800c25007208808a0802e5b036ac4838e1828380014070fd0003a08ad73b0000848014080064d00370c80100b888400cc081c6930000fc801e9c87c000420b1084001e08002d71af280800e2a5e9c002e239e3800da211414002e080033d38e90880424a0e8c003c431a9c001a0806e7b00e03880280800869010248803c0801a6900e100804e080107301484480c808001cf0480ec80420801d69001fd0804608042b5001bb4800808002bd04eb54800a,
  0x80393d00041c80280a3bcc00140801c2d0059bc8060080d3a50044248088080131900fce4802008003c701bc2c82080800a8b37d58c802004a41c004008005aba8eb4480060800419004ae880900800da301f398803e08034ff000e7480b40286f401da8b085001d202d12c0134080e8a50004ac802a1bac10000408001190a62a880cc10083000680800a9f04f96080120805ffb0006a48016080055118c93080a208029c300456c80300fe9c4001e0801d2300a1d0806608206ff00011480560e3008007c08000612c4e408032080015b04a084805e08003350581a0800208002573f956c82820800c1101db58802808001b70a1d78802a1c11e4001e08004690a4c28801a08000c7023dd4807c080078b004be4803801aa7c02a61c56d000400800185080018d025e3100b06421f000420800101080011b14cd950366a4cf600018087caf30000b080b826a300000cc91c68003608654970000cc80060801159368790802c,
  0x8000470800067075c6100f292fbc4003407934400f81d02dc004608100ab00055880321539ec0076080388f002238809e039a4c007c08003cb009f0c81102e0f94006411e50c003209cfffd00000880c40800c89038b80801808216af000d50833e0840af50000ac80040822aa700018c802a08004a30083b880080839c9d0000988022080243d0007ec808c0b19340012080b5bb000c088106080159b006b048020080052f0037ac805e0802821091560801e08225b900008480020222e00046026dcc00e475357c000e081c50001617dad4005608000a708002c504d0a9000c0800bf5192f4080f60809c4d0053ec8298080150507bc9c80020800425080043f003e210088790ef0002a080025f04a364804208003a11575a884d00808f71001978812a080e8370066cc801860d44c003008006110031ec801e080006508ef08803c0800ac1002d00800e18659c0024080529d00256c809a0324780006080467b0309e48008,
  0x1f3b000866ab484004202c600001c080433302ae8880569102d4013608003d7c68d308294087add1000198813e141ad4009e080107b022330803a08000b592fdcc81bc03596402408f1c0c0020082ba4001208013ff0d8500801e392aa40048080412100071c810c0ce85c000c0800b7b00a26c800ea57228001260532c0024084512100004c8054084bbab000224808208de1a9000030805c0f323800300826b990000688012080512302e5a48078080358f000dac802808001bb0800685012a5d000e0a755130000088012132c7c002e7cef18001443bf50001e4b74d4002a080000b23000080182122700058034aa000260802ae30006f48012080032b532d9080040804d0f00172880d4080041b038f008202097f0a500000c80320a69a80022094534f00000c8038bd366400cc080cc9100967c80060802ac500454080182c2f3000f6bad5340142,
  0x80130d005bb080f608002235f79248282080040fa87e6086564b5344000c08000d3014dec8022063318001808031ed0041588008146e78001e09a27c00120804b65008c68805e10dff4000c2547e400740801f9d00a7e4802a0800c0b1a5688802e08006d35a903c802a289f38000c093420001a04b9940010080025f0b2b0c80260331c0004608d3fc000808158c500015480360800e4b00bb4880243e2b50002a2b0bbc001e08019a9041ae0800c3d1548003c0801b47000d1080041327f8009808316750008488076d0f2fc00e662dce000fa1c74b402ae01f79004c8080f667002f0081301b00600032080023989cef48006084644d0003d08054b82c8800120800de70b1404808208079f70014a08030080102500ea008002080018d08003b3017d7d000a093dc8006c020f70004a080bea900254c802808001d31000d4801e0850b910001508030,
  0x7f23b0000a7a76e4000c08000c162affc804a03b9b000101196d000181dba40006e08007cd8ce1a480220800d8b741420802008005170df2a0803402ef38003e2013ec0004db5fac000c05742c003e080a3550002608012080083f00530c80585ec344000698598000a4080010708004bd0368d900ea86830400a6080545300121880740808ef700539080600802f57003a708372085681300011c83fc05cd4c001c44c49c001e43c920002a08001f7008bbc80021a72f801781000013924528802c0800a61678280800408009c700a248802a04c9140014080c4f7000f14800403f83400c268f0f00022080031d9a3884800c08a50d900006c803c323a24000808017d500fc8c804c080069d246564809265ac5000120cc1c4002e08007550041708006080062b00a02c802408013ff0cbc6480a40d05f4002430c51400820808ab500d548800c,
  0x800dc7004044805401c11c00200975fd5000014803a085e9af000180800e08001f716f8ac803a0816a890000f0800c041a1800420801ef704a424802c08047dd03d4248058087176b00012c803608017410047a080140801c270019b8804c068e200018080071f007c50803015a5f00014085af8500008880a0080044f3a5be8800c7ae5f0010204641c000608010c901050080601f884000560805fc501778c8174084eeab00039480de0808c8900247083dc0806f0d0012d880bc0852afb00014080640802fab000f7880140311f00120080092f0029f0801808008518aa8a0802e070f740006080f731003e8880600800175047bf8804e080010f054e0480680d265c00343061ec000629c688001e1462d4000ea559000022054f84001a169ca80060029f180048550768026e080646700036c80a812eb4401ce09ad1000e6082cf090003c484500801615020aec805a,
  0x8012b901d1548024081246d00362480200803edb001354800a0800a570024c080449f87380052b9e8cc00022f3090000408001a501a7d880c0080009d0800185038389000804e608003c05bf00002e08000bf250a7c811c17ae24001608004693c294080cc01f668004e6e202c0060022e6c0024119154000801c594000a080275f017460807402595800700808861000348801e0915b4003c08002ab40ead48014c64954007608002e74c1f70820c039db80048026be806c0034ef8001c0800a1f0040b0802a5caa5c002608150b9000af0801e970bbc0028080de4d006dec80180808ac700561c804208002590ffe10805c08212950003b8802808004a30148f88048080015d096678803892a298000a08002236a9adc8062085a17f00025080a20801f910ff1cc80a008004d5632f04806c7aca6c016a08006bb03ac0080720c59240058080012508001af0160d50048,
  0x800a9910ec80800c0817b91002ba880461166940024baaac4002c080758b000cc4802a080127d0d6c888090080036d0b7b18802a5780b40040087bbb900011480da08005d511a64082ec080c17300769880e0082e8f5000098824a080008b259f2c82c41a14d400060800829022980803829d5b000ac1228080006020d84000c0283d40054080b91b0078fc803c0910d4000e06743800365af86c002a080ba170007e88004080700f001050800e080760300caf4801201a950000a61029c002c080058f0445f4805e080062f0800869002d49000213e8a4001c0531b400b60809deb001b808016080b629000dec80020800ab5024fd0803008004c10274f0808e0801d4b02e7f485d84a897c001e6b0dc80336081ca3b00058480c40bd534002408012c1003f6c80a408a9e410000a480240327f40030080667300905c802e0f97200014080069d1ca5b88004afe750002a,
  0x8042530003b48104080296500641c804c0800b8d001464800e0802ce900079081fc1282c8017c080094d002f00801c142b480012080ae9d006b7c806e0803c11004148801e049b440028059d24005443062c006c08003010060cc8050024af403ae080c5d70001c0815c08000ad0153888004080042d19710080120814cf5000b4c8042080756b01b2b8805008037df001808809a0800c0b02150480600516cc00389e0a1c001c93627c009e212320004605984400d2080004308001eb1fa8b1008ac6bb44003276ea78000c3648e0000c080009d029038802a05f59400cc29fbb40016080116f038e5080300801697008790812608027370c1b0c83ea080c103000ab081da1ceb1c001a4d5dd80042045e0c00046908dc007e080006b08000ad65b801005a0859e9700029480140800cbb0433dc801e03fa48000a1db9ec002c0803b3900041c805a48d7180024,
  0x802c0901abf0800c080ef71002338805a080c301000cd482b6d3de6800380863517000038814808000bf06ab18802a05f5ec0008058d8c00fc08009550037e480d80817deb0015a480460990c00032085f34005817cae4000c1e7044002a0f09c0000c7f3e4800360e81f40020a02fbc0058b31264001408101f50001948028c8ddbc00420800151011a9080240801537070ff8808001ee68026808012fd251f88820608125db00055480be0809d150001b0802008229a300007080040851d03000048801808053870046388060022848001408002d763e330805e08006410bdec4802a3f1a400014080062f00245882100294f8017e08000350abe348032088d9f100003880101326a8000e0b873c007208000ad0fb1e88018064e980010080146b004c38806e8e2adc0124080010702ab3480e4080092f001c44804a49b0b8004e081556b002d648130,
  0x8730e8005e224664003017f1fc006e150e30002a7332ec004608015431bafb0805a023d240032080013905a178805a1d39ec030c08c07af00007c82ee08000f1080017b024e3101362e668c00500350e400040868801000024800e62bb200088080036d40d4f080020800dd3167bdc8022098d0630000188074080038b025b20805808013491ea4d081e60841f6f000084803c080006706105c80505bbdf400245d099400520223e00008080060d82a2d08064080bb910012488008734e28009a614d540102080243d00f000805a082c43700012c80300830c4900018c800e08190c10000d08078108220003a0807415000e4c80500800935004c548036162c20008a0800233080095f007dcd004e0800eb108183080ca08005992565cc805608009d9001ff08160080444b024db0804a080051b5bf5d483ca0800f6724da2880181000043228c7880540804531000450802483a1c8000252a3b4002a,
  0x46adc000c01f95c0062080327b002dc880de8ecf3c0042080045d00cc5880160446c4007805b284022e16bb70001a07730c001c081caff00009c80080801de10822448036080085d0bb2b880401b4128002008013eb002f08806c080298700a8b0816c2277d8006c0803127005640802614254c022208059e9030950813601ead40222047400003e01ec74000608007d3003e78800c080024b08004bd010ae1002227fbf4006c083988f00006c8008080db85000f8c803a47e440000e0801279084bcc8048080786100b06c80640800529a3aacc80240803ebd00297c8020080215f115aec801208003471afae080480801d710079d080582e8ba0026a0653dc0128080421f01782483ba0599f8009a483aa40198080560f000c6c806e082595500048880340800a63955860804433e70800127b1ba40022081cc1b00123080120800dd56bf54480208f48540012,
  0x34818002c396ad0001008013d510d07080a2080015b02952c801408002a5080047f00cb0d002227e2e000d2caf01400120801a2300a99881b608112270016bc800828b214042a08002230e7078808a0d34ac003e11cdc8003c08001c11863408040620f4002280803aa50011d081f408034f1017cc8800a08000b50c6da48002080038f12ef90801601e534002c08129b50001348006088d19300002080280801835000b1080da02ca7c00120813b11002e18805408016f7002630801816e6a0000c080238f0d8dd880341c08600020080bd410090e0804014f6a0002c03ae38001c0808d0b0109508020d03f70000a0947340032081746b000428804234fa54003c0801073052a74809608002ef1ac710805a0805045000314831208014cb000f6882083af488006c065bb0000c04ab08009c080008b0565e080800805803002f608060080011b017c6080280370b00006,
  0x801df907e35c804208006d900d73080240800e2f0011088034080019153c1c0801a08001152f6ac4802208116590000d880140c806000160801a87007d7c8026080d73f000c6880641af1600060084f44100006080024cb094001c6cfabc00aa09fd1a7000010800608043a5019e8c80ba08013570160d0806c080524b01cc4883300556d804c20817daf000df480520800b1b0124b08006081b27b000384804e080002b08001cd0722590014081260001608000b3070b0c801e08013af01e0788020305708008833c1c80036ce736c007e07fa400056da8c94000a08000e3018300804a08034e108af148040031adc00c80804453001084802a107fd8001c7d24d0005a039384003c08022a300a77c801208027ef009d8080625c4db4002e08073570003608026080fda9000364807e0800df300401880a6080092b004fa4803c0af2b4001e08005ab009918807e10000251be7fc80500804273000fdc803a,
  0x8011810218b4801e08071fb0007e880241c4f5000100800745baddd080140707d80022809f7c004e6434e800440801f0d083c20801c074f88000202d974005e83e9f80054080002f069a80808c081228f002798808807e8b8000608001bb21c744805c03950c00102df69c00e60c4618004208044fb005374804208000b3017de0805a020e040280d4844c017443ab4403f00802f27059c048020029b9c000a08006ad027570800c0250380042080233300290480125715300056080bee5002924802808003f5003e64806c0800133c9c1d4801a2493b8002e089de4001a08000df010bf8800a08be79f00003c804a080046300af708018c432a000420801ad7081ba480ba08000bf36ec7880d639bd0c002c080337f001bd4825e080004905fab8807e08014450245a48220056d3c029a08003c70bfdd88186079cd400a808039a701176c8014,
  0x40319c001e0801139011aa08118080044f17db108044083c18700020880ca7840a401dc32faec00780aef8c00248b6b64000a080058100d710807ea3c35c000e0804e5300105880040814477001ad0808c01a3f8004c0800151080015d088ec10056087abaf00008c805ab5036000eab1dd4400d0080028300c5dc801e08020ff003990807e09a764018c080b6db002de483c63833d000b67a8fcc000c5a1c3c0030080095901729481481eb874000c2b3aac00480806e29004be48038d68a94004005ceec00c60988380014080005908001b703c491002408001fd1c99d8804808005ad672cf88028081d50d0007f8802a080128f0033e48060022944002408000e50780248024080100f2793cc800208009ef07150080060e61ec00de5e6d980040024588003801b0580084830e4002c2080028d009f3c821e197a800372080ea5f0002ec8024,
  0x80010d2cd9f480160338a000383c70f000186ee900006401ae980030080a387006888808c082a749000640802a72546400700801a2106546c80c610000350ea000801208002513fcce4800c0800cb30f405c800c05e2b40008081d389001a44824ab4f3a8005c08102f5000410801c0800593006d688090080059903fca881ce0468240074c098ec003009f134004c44f43c00ec84029c040607d2f80048080089f00f138806608040a900057c80e0512014000c081bfd900008c80281c3f2c000e1691c8003c08000d308001cd135b81001e3373ac002408019a3000b2c801ea240400052d34c7c0024083c1c10003548014081c0fd00070480d8080619d000fc48030085929d00011c8012556b580022080075516a73c800e08012b51a2ee8828c675c0000d40800d3f1eb818800ab2296c016a080051b1a7c7081c60242c4007815aac4002c,
  0x856f4d00012c805408072770003e4802408016af0023648018026d9c001a0800ae7001810800435080800300829a970000d8800608005bf00d014806e52844000b8080060d2c3d308080080017500a0f081200800c9d11915080220806073007944806e0808365003590838e74af0c0114080223100156c8002a21c280028081123f000168806276f15400101625ac000e021cf8005474e570000c080521f0140f8811e08043b5051a2c82943bb80c000e2002780024083d0c90002308018092767b0000208018080094d874af0800a26c6940056082467f0003b08028080e40b00156080b0080175d1ced00804008008dd63528080da0804b3b005a4c8378075314001817f95c009a0831a590000a88090932238000c082414b0000c0803c08005d1267e588018080136d000c1880420801445018a5c8044206294003a08003cb016e18802c080038b18e3c081e0080094f01190082803ae600001a,
  0x8003f10635e0800608002e7058a9c803c09083cd000044801005b344004a0686480004038160000c082a72b0005588006080707901665c80142f2664007008031190381b480204de7a4001208002230310d086400801105519b1080f80800d79680ce0828cd103e8000208007bb037084801804c264004808001b1208924801e080380b00174881ae02d30c000852d39c001008010851a24dc801e03f540000620565c0008041b6c002801b78c000c03d91400080800d8514a484805a08001cf7747b8804c08161b30004e0801e08458830000848014080b633001c9c801808136f9002444822264c078024a50d3cc00265449480004080015d0115e0802408002590800355009dc9001a082089d0000a4800a73119000b408029870027a880a4395d20018c70ac08017a0ddb7c003430fbf4000e028b70013259fa1c00a008252df00015c8024,
  0x519b54000a0800133080062b01df110018080065b0237c08030080179f2230e080440f2e18001e0800dcd0074a4800c463eac00887bfb7c007a0800061026c00819008012b901ffe0803601af4c001ea5e2980038080685701e6b880b4062f20057a0800f070023c48224080682d0013c4805808001070306fc800608dce6b00001880080300c8001608005ab3d401c80180800a7b016d048014080285b04124c803c080958100db8c8052080031d006b5880260802329000e54800a08008150bfe68802c722c00008ebfaccc0026838d68001c08000fb02e0e0802c0b72d070000088010669a680012a36584002a081a3cb0000f080a40ca858003a0801d7b0065ac805008014e300397c80480809bb70002848370055b9c003008079c9005094802608000b508000c1737699047e1d5fec02422f1b9800061fd69c001c080006534d7b4800608016db001818801e0836b2900006c80320800bfb5d63688054,
  0x80050b0069548074032384002a9f95c8006a0802afb00c12c80247c296c00cc08113db0000fc800c3be5fc000c080e8070001bc80142a526400240801f910026b4806408017e103bc648036037cb0007a0807633013e948226b64b7000246a42f800145daa200058080061f1b3ab0801e242f64001e08003f50d3ea880189d5a980056084705100038c80100801d5d109c8c80181219740020080004f080041b0ad0fd016c08ea761000024801408021130042bc802e08001d3121fb080722d7374001e02b1d0002c0813d81000748808201f38c0018080011901a04c8024047b74001408017630254ec809a0812c95002d60803e0800ae70fc06483d20805149003040849c08001fd007d5880021fb41c001c08001d3080032900cf9d0012679ff800a20813531001404801208003ad0d9bc0802608000c708001b1088545001e080017f0265a8802e09c8c7100000c8032042f38007e08001cd00b1bc803c,
  0x802cb3000afc800617ff800046080017501dab4803c3af4c4007a08001f3497f7880ee080102516260c836802b82c00280803215002634801e080003b08001c10bc431000221e9e40012080015b16677880040801669074e2080b0080443f012340803a05f3c400740a0afc02568ff98802a8ae7c88001c080033523a8708030039b100168122d00000e01c204000c01b91c00580abf3d500000c8024080083f0078fc801a085bc19000160806c2d1b38001239bffc0046044ef801680803a5b00133880bc0adbf000ba089d4c006a761ad8003c953850003e4255dc000a0800ae7017880800246776400280803c7100141c8060837ffc00260553a0025e08002f5024b7484d40814065000d3480340809cd7000444801a01dc20001008001e739180080140801b911337688028087d680032060cbc002e1f54c801da,
  0x26f6ec0318080186702d25c83e4031334001008013ff02b0bc80141485bc00be080004908001af04fb1900120804f6700a83c80300801bd90eeee4802c0804261024c94806a24e4d800c09b4dc8001e080005308001cf03ff250006080259f00a4d0805c0800cbb018358804e2bbdfc00ac08274f90000b48062647740003401abf800320828715000244807603f078037e025f8c0008cdf67c00720802d3b014ab880f60d3acc03000802ce10010348052aa674800549e3b200090080ef6b0039c0801e40ef9c000210cc0000e8080189d003ff08006082277d00009c80601a0c4c0008080aced00023c804c0802159004d0480320800841177958804252c5140280419274003608007b514815880200805a770069c8801c16a5b0000653b3ec004e080312d0004f880240800d81002700802cb094e8005207428c003226cae00004080e1e50079088086,
  0x13cb08003620fec4003001d53c00940ba32400200acf8400700800727008acc809c7e1b0c003c080001d0800527156e7d000e02be28007c080a10b00ced0807e08008c30187bc8086a8bae800100804f87009798801a0802b33005a14800c5170cc00700dc7f400fe0800b2301be8081da932fb40268050acc0032763b9800b401d4d0003408077c5008c28803c08014e7096ff0807a08ce7c01ea028c3801320800265080028704ee65007805fcc4000208011a5001090800a04ffec0026080f7bb0004908078080b573000da0801630e10c000e0800c8911fb2880060804cf302fb34803c0309bc01061f11d8003c080107b010ad0804e08000a3db3ef480c00444fc008c81904c001006d47c003208013d91d4b088024080026500c3b080300802e6f02353080965fc1a4001608025930ca54880ec457900009408003fb0189a8807a,
  0x802b9700118880320801e130bf30c80ba42b02000a6081cbdf0003848080c0ee24007c0802029028d7c801a080323500afd88048081c5790000c880700800e3505725880388e9a78005a0802cb7003424804c0820843001074801e081399f0000c0805a0a2e5f500000c800808122d1000e3c806a08009fd0028388020080028708002b300c41900e8069828047a080109100129c819ed22ef80026080040f07cc048030080aa1700958c80040801fe105c75480120808cf30004b0808a084494100045c802a0227b8005c080115f0018d080280b6ca000f206d424003035978c0012080044302e838801e194c2c001c15111c004a08177000160802ab9002de4800e02edc8000666ac64002e29928000680800a3102de5080362a5d34004c16dafc00380808af500d78c80360800da3111f50825208088a500b5348262220f98010a872f3c025680db88005a080e7050001448026,
  0xa4620005e0c32c4000e080244300f7d880301e8ea80016080013701bdec803c3607d4003006a644005a09add000120800d4f4df75480420804fb700feb8801a080013d1285f481a208001cd8d08d080e60801b65121abc8052032be002d81a86d001bc08003f5b2bcf88016c5633400180f2994000e164d40003401f9680030080417700181880c008001bb130b48803c08002e7247c80803215068c00220f84d800240b5f50001a91963c001e08002395b496080b8550fb00036065d3c02fc08003fb041cb4800c08018e508e65480280cfad4004208bce0001408201bf000988803035396800c40800f5b224490804e0371c400ce0e2258000408534b3000030800604ee34003e08001df00f66881a208031c00380801c8d05773c8004080ca5b006ad48084054dbc020c08049e7002b2480361cec400064,
  0x800623004e4880360800ed5024b7c800e081836500128080b8268d70015e01af1400e829117401287cfc7c00be29f838005c08001ebdd930080880fbeb0003608013d500309c8032620260003c02a1a80034080040f536040800608044db00a4c4802a08001c1142aa0807e0bb4dc001e0800cbb0e3ad8801854ac38005a0801709000e7c807a2e02b0000608000b50189d4801e08c441b000028808a08016ed2cf32c805a7ee9c0019608155b90003cc856408007e10089dc804208017e103dba8803e084e6d70002d480820840f73000048801e0323c400140c12351000004808ec14838000e03470c00040a6347700000c80b67e9ce8001cc0ca8000383ef0f0007e093614003c10f64c006c0c9cf4004c0822acf000d14801a08087470092c8801c0800d01002f408152171a2402885b49fc0040080e8af00039c801a08124910001a8827c,
  0x800e7d01a7d4800419df9401da0303a801b003fc78017a274a04003c169a340144080b80700af44806c08000c11a74bc8050ab3e5c00280e23ec006208811130000b8806a060a14001e08003d1037968800808c022300003880ba08008db00ce24804208cba5f000070801e080bc6f00037480242b31e40040080074b00cd7480a420e3cc0060080ee490001248030023be4004207658000ca08000973ce0c48044080346300f27480420800cc76923e0800408321290007c880681b8d6800c008227050000f882b2081dc8900013c803004dd2c0010080028100d3ec80840800481004ac4802602bf90002e0801aff074a8480963eaee8000e0834c31000044804642ab60000c0589f801b001af88001a08007eb04e9ec80180800151080025104daed001608000c108000c5019b4900860801cf301828c81d20800347006fa882c00bb8f800362fef4c0028083db40012,
  0x8046b1008a5c801c1c2d2c000c0808bbb001194801208002f901dd908032079b04004c09b0c4004e08229cd000fd880080800683006068804008012c10058c8802c055d5000041c69f800560f3c44002e08004cd963780800641501400080800b9b0054bc8066107cc80004080266500d7708060080016708859080480723c0000c0800067080016105c3b9001e080269b02436c8032083f46100015881c80b033804e4080059565d030800c0800d8105ffe88096182cf401ee756410004808002a53a0480808408002830546e8801c540240008a01ed8c00180801e4f00152480320b9ba8005a2883dc001008007ed004a7c802a080009d03aa70802a080004f0302c4800c080112d0f6894807814e2e4001a0803bc3003160801c0eee18000c0812ab7000e10806e080028106485c802a08005c902656080600801bc50288a08040083bd5b00006080c8211b10000a7a43e401ac,
  0x800a210b6864802256a3a80012080484700c81c804408000a7080011501b5e500280805cc90292d480b60431f0004e0678a4004e0a0774900000880b4080033b08005b3004b71036608642cd0000f4801008180d70002ac806c08007131c0ac4800806cc14003a2198b80002080002b11c7a4803408034e10036548062080112d01b1488034081a5f70000908030083c9b30000f08014087080d00002881d808330610001f880de08001a500bbec80560801b4f0115d0805e099b4d500000c8006080010708001151600f90002c3d834002429d23c009008165c7000c14821c049f040042021dc00082072a5c0020082623900094c80520800b152d75d880140800ae50c01d080160854f95000084800608000d301d2688026293b04002810000971bf0548084047f7c00802210fc0264080ca4b0083a4846808002a51988e4809a09701190000188006b481cc0060088ac9700005480742b7c6c00960800071080070903f3b900280800a9f19d1d880aa,
  0xd1979c003c080006d08000ef04c83d00503e6b6c00220805b3d0045488002080011b00f424807608167ad000138803e08227dd00035c81600375e4008a02b548004a0a14c4003c6c835c00100802a4f00fce4806e0800e870147808160a269c0001a143e64008e08019fd0211b0802a09b57c700000c8020516974005e080041b00d32084fa2a47740024ba5c8c00167e2fe8006808027b900672880360210bc0036a69090001217d0f4000a699588000c0492c00012693a5c001ec8dde0006e08006a10f7864801c08002e700555c8482052408002aac4c3c000a1abfe0003c0800c9100a188800608115cf002cc480080800f29006de4809a0804787004428811077fa5800fa080052f00c87c811c10090c00360859bf30001a0806c16f9b8003a080013708001fd05718d007403689c006a086e64100016880120808fb3001854805c,
  0x288a8001808004a90464e880240800de50190e0802c0808d5b000308806404e18000f2028ad4003a15865800320d358c034e0803e05004bb8809601bc8c0456080107300b6f080cc08037f1000f8880300204b8007004b858001a1cecdc00060b01237000008800415e07000661ce6fc0008080980b0005e48016080014b183198802a080549d005b448014038d1c00460838a43000120808a35ee5400480800ce501f44c80a208000a704d478801408000950fffd0800408001b11faf8880542bd52000482b9110044c080c829000b38845a08097cd006c3c805008024df000fec805e059f58000804e59800160276fc00502b1ddc0034080dcd500125480060808771000258802a181374003c080a3d5000ef4803c0800c61074664805a08005fb0062a0800c08000c503fbb8805008017cb0041a88012080252700f1dc801c080025908003f500774d0014080064702b2148040,
  0x6c76c8000c08221450002d080083302600112a6b36c0060080aa3b0001d4804a4404b8002a0802c6900151c800608028d901aa68806c0805671000b5082044b41f8003c080085f02dc1080220802eeb0008c48302168a88034005d7c800c2a8f1640030080d3870041e4804c080f755000504802008001b70732bc800a01fab8001208082bd001b548024080beb1002994801e0cac50003008051110049b08044080a5fb000668801e094cdc00dc0801df9130a4c805408feaad00005480300a2a8c00321943c8008a21d14400c65c90f80010080452b000378802c081fd000cc0800e9565af3881660800b3f003a5c830e50ae90018420b90800c8d07cf8006c0795a0001e01fb8c00040603fc000608028c10061b0803214a9bc005a080b27b005638801e16f004000a1264c8005408004634d1b4080f20807dd50001dc8022,
  0x80767301b80480260800527003160809a08483610000e48030089adc300009c80441e81ec007208532b50001a08082081c23100009c8492215bc801d4024690007ad8097c004e073e400012080004f04525480460808fe100be5080021a839c003c03e34400b208002230110d08078080ddcf0003c0800e080034708006df008e35402ebb11d8000e08192b5000a9c808208000493a17a8808a0bbee40020080420500038c80222d47d0000c0812a2d0017e8807a289c3c01a20801915003840814c01b628002a080009508002c5092f3d005e664ed8019208070c30059c482ac196164022e080163330a8c080380818749001d30807e08039e50005ec8024091f4dd00001480c6a3e100003c0807853006f08800a05016c003c896f04002c08007bb001e9480420801e2f00ed20807c080094f02c328808a257664000e026ed8006c083537d0006a080163c3b94000e080074f0d03588028,
  0x81fd410012ac802278a8000060080028101f2c0803c0800e5905980880b408007db0a7ee0806e0bc4bc00b43eb91c007220e768016803773801e4080033b02142084080800293011a30802a0804e9500786c800c080813b0098348092080002509e200800a0826ebd0004ec801479ce1c009030c5e400302a5e3400580808215003f84802a0f2dc0002008958c900010080040805675007818802c08037df010de08124b26f9800120210b400382a666400841862e4012c3cccec01ae080082301dda88188080375d000b08811a080181d1cec5c802208001cd01f380803c07f608000e17df5c00a88a1a7402100850a6b00003480fa08000830d336880ae08001a501706480269df120004622eb4c000c080028d0109ec8008080028100d354801e084b0a7000230805e0d739400083f80d40078080d40f005ccc804cc3ea6c000e080137b001d80800a,
  0x800443140244803281c83800fc0f8c8000708b4fa000321656bc00580a4f69700000c80d20e8a88002a01ce9c0024092a97f00003c81200802beb005a5481221b91180244080801500024082d601b2dc0030152d3c001e08013d9002c58801e080005908002bd046c5d00260808edb006d10804008001251d2c50800808610930001a0807807f4b0000a08086d1008094801a0817dfb0002d8800a037aac003e080759d0010b8801e077fec000c08574610000d4801c02c13c011a8373a8008a08002e37a20ec80c83fbbb40016080922100b5c8804808086d7005478804e0264240002081590100047881081b9c8801c6080b4b5000534815273b33804d20a7bec00240fa80c0020080078d0d880c802408046f90021148060080025f07feec805a091dea7000010801e1702cc007c080010fb923d4801819baec000608e8c00018080a8fd0003f08026,
  0x8000430afde880981d45d800280806b3901ac8881f40803e650021e080ba08369b3000214800619bb600042081700b002404809603a070001208e00400e20f4278021018d12801c204ea74002608002f9b0835880540802303001010803c0801127032408804008030cb0007c8800601bda400185c9e2c01c202ecc800c05990e8003c08000970aaa00800c08043cf018a9880b008016f9003f58805a080038f14b04c802a08043a900b680801e222e8c002a08003d708c770809c15a828004808180550015688018080010f046f888012081649b000c1480640800b5102fe748008080051102e1bc800c08017a5000f1c804c01fe0c005008017cb018f1c81380802fa50009748208d522bc0206080f3050001a08006080089b0b4a4c80120800de503e150806c4b2738001c0845a000840800577014c5880500dd6a800ac103da000020819b7d00023c803c0802ec10009a480c4,
  0x8019ab00567480060809095001b50800a080e3110003b480060998700006934464006808010bb001c04800a08ff4000380800949060e5080a20801ec1003b2c861808001e70f6ae4800a080183b000d388062052c9c000a01db500032080046303882480280800175050334804e08f861b0000608024080045d0b35688062025004000a08029bf001380806002afc001220b90e1b000004800a0800709005fb880900800c2502b2a880500800125035798803008001f702f0f880040801615050ac080a4080bb5b000748801e2d04f400d8083025700076481f8080259f005e0c8006026530004c080014b0800a1300b839004e0800d3d001c2c800285b71800640837e590002d080a208008ad5806bc80fc08001fd02055c8102039390008a022c2c03ec04136c00400803565004dac802c0bb244004c872f64000e082be25000128803c0f796000280800c739e26b0803008003a10478b080180cc900009c,
  0xbc68c007e1138c0009a23e83c04fa2561980018083051500042881aab9383400de080159100a89880ca07cb24003c080451100d83c802a0800c31009b8880bc080011b02d20080282c22900024403398001e080a5d3000444801e080bef9003c30803c55942800200c53c8009a08156400420807255000780800c0809469008f28800217ba840090079c5400660800a3112810880f0030a48004008001df0102a88014081cec7000c5081860800ed5014f74821a575310003201b2fc00fa0805f33001bd880f608016d9000e948306080230b00c42080140b4e4a9000008801e05bed4003008180130021d48004037b84002c080a90700275c809aacd1a8008a232044003c86507400360311700024096f78002608025310410fc80361ebcf0003008001e753a6b080540a6178004e121f34004e08a9c5100005082fa,
  0x800ec32e86f4801832522c00480803b8902d9dc803a0800a21227bb082f60800d8175f0bc807608001077344a880420800bb9001bfc80960812cd90001088026478504001e0f70600006045d64002208005e7008eb0802a24f26400080801e8900172c802e03a59000928728f400820803aa5041dd880440aa4a00094080378d06ac988036083210700057c8014080038f1116648004ca66bc002414f13c001433f8d4015008065a5000b2c80040807cdb00051c803c08026c9013f44805608000a708000e503476100dc087e66b00007880cc2b6cb00284c43f180100080049d0053888236052774004e08dd00007008008db2fca6080909f3900006008007cf0030c080300804f2d0022e080140e23780054080fcc50003b0800a030294003e2c1f80007605f0c4018208173e30000d08016025ecc003208089b3004600801e08003050800425012a350070109e3c00d4,
  0x2095ac004e0805f99001130834608006bb5fea6480c8080cac900200c80ca171420003680c28c00365e82e8006e0801723019aec8010080040f666c0c809608001370827a0801a080002b0e1dac8048083a253000454802e08001af24468080385e0b7000100800313014af080080801d390011e08004080050b007e78801a110024007c0424a4011014502406fc08d20ef00001c80060810f690005f88006b4719c003a2462280044930580014408098050006c8801c683dc0002604cfcc00b208073f30122708018045a20006617d0fc004a0800373007b808040093f0000421bc6cc000c0aeeac000e080050900500880220800c2508dc6c80680813bdf00239c800a080026905df60804e080008902259c80187102ec0078062484007e9c98e801ca08005bf002f24838e080025909feb8807a08086170017fc80180aa174000a05b080000e,
  0x800577009be0803408009f7015f18800c08002a149b36080a2082258b000b1c801408036350088e48006b89408001808008ef02fc18805807b43800260800503129f1c800a080098500223880900802a1300088880ba610ecc00862b899800047eff00002008003fd0418c080900800599ba7820818c0800223009178822e0800d8d04fcb48040080108735754c803ec7f7f00300d140100156080a22f0007ac80780800e7d2f42ec809c9137b400162aa4d00014109598002e03bd84001e0800511006690802a03dbe4003005b944000601f0b00018346c80001a055d740012084fd1b000188802e01a6ac000c08021f1016044804808043e101ff7480303d4eec00b6642c98008225b5c400302b398c005c08020a100bbcc801c08008ad09252c801e080103d083ec88096080064142857480de080038b3de420824ec2332c00060af21510000088126,
  0x80e8e500472c807015f0e400080ea93400660801813003ba8802a12177400e208005cb1397a0803c08014a118ec2880020802e5b00248c80640800223043344801a080020900803880c40801cf3021ae0804e0810e71002b8c813e08015c505b7e880d208081bb0067d4804e0803d2100cf488020080016708001a3089be90030080a421002188801808018a7008428804e0805beb002cec80fc71c35404f624c19800380801c990fb37880340803bad025da08018d4043000cc098da80042080074f009654802c0660c400482ceb4c0058080360500aaac80560801f51007b50801e0764140028080491f00531c80ec0803f67041ce48130087bc1700006c801a082e74b0000c880300800a1f1673d8808e0800da30012fc801e080008b04f920801e0812037000f3c8078080123700102c802c080acd9001ccc821a086f4c900013880c6080013d080087100fbf5006e0806dcd008d4080ca3725ac0026080089b024860808a01f48402320242e80044,
  0x56c05c0016095aa8006c0800b9901cc508048080783d004aa08078080243d000f30802627abdc007c080023b739f2c835c04d854000652ed880076151854002457b6ac001a966e000046082f94b0000b4803208016db1c3bd0807002e710005041243002f808003c747c0a08032080fef500124c80287df46c0038080064d00dc2480e8901884013ab7434800880815b15001428812072b5380018080ec690030a880120800059080026508bf7500440801b7f0023d48006080001d2ec000c0180b2330000408164e7002bc880241d4a8000ae080621d000a5c8008039e540078081f7f300017c80580a27d401b20800a31056470804e01b5bc00160907e4b000048801a02ec64000444aaa4006208024f5005ac88274071d60016e01b75c01e80d7fd40016081095b001d5880380803c170087288078080043f011288802208001d301b4448038,
  0x13509c0186080020b04f0388366080955f004ac48068255614003a08005fb075bb8806e0800a1f02ffd4804208014590046a880220858b8b000264800808028bd00b3ec80640818d5b0000b4800237c34800060d2a04002e08009e3012360804480ae6800240800ac182c3108024080051503f428801e057cbc001872eabc002a082573f0008988028228a0800a4161830002e08007c902b494817c06ca0c01ec080028100c41c80060806c19002cc8800a3f39240042080089f0247e0802408002593b62f88084024930011608000430800151163d5d044e08004495d4c988032022db40006080c1e1000368803408019b1001ef0806c08002e3028f08801a08032c901cf64801c080135d013f1480023779f80004634c200018080031d1bf8d080b41dc4a8007e01f05c00500802fdd00127480840b174c001201f8400028080017588b330801ead1f6c0018021b7c0008,
  0xb03f580012ba04bc009e080e7e90002a8800a0816add000a8c80540861f5b0001ec8018180000b93108c803208038a700ec98801646dbec000808007eb02b4ec8010254ebc00140800805017e4c80040807a9b00903c80cc0801f1b052074812c0d851c00560802e1f0173b0806a40c76400140802a010012648040080e1bf0002ac8032089a25b00007080189e45e0002a0801e0101b4dc8022080015d08001c1097189003208599c00c4080a85500273c80180d98fc00060829023000060801e080037308004cd01317d005a080082905b0b08032080201b003fc480760894979000060819aa2a7a4012c080040f01fa0c81c208078d300a1b0810c0804bd9000708804408001e7080020b01e3b100281bb0a0001808021490007b0803e77369c003a08000650d068083cc463ed800ae9db7a400020237f8002805ea88001408001756b7290800a02169c0032087982500011880181fb2c8001e080217d00109480c4,
  0x400d34000e080038b00a8d080b2080008b05b5cc8036080187d01a280802c37a30800221ca0940006220ff8006e737e64003c080f67f000fa480840800083080017506e97500340804e0b01bc548048080a0570009e4800e08007cd2becb880e8082b909000ca8840e3c0c54004208176b9001ff8801808001bb01843880c80270080024081c06f000bf080180269c000180308300084029be800780804e790081e88012086172d00016c805a08040f7026ec0802402ec58001e0914e6b000034803639efb002c89a1c40006e0801a03001424806c06de4c0028080dae90009b480021360a80040080010d5c2a28800287da0c001c02f0f4007a080110b074518806408000b5080015d0747c100260bda28b00000481360d02d800380800b5d01d7c880940872f07000030804e080029501c32c80b608016bd0031a881b052e578000625c02405f2080314b0227e8802683bd8c0022,
  0xcbcb000ba9644a4001e080fb4d003bc0800408016150882d8806808a608003a08008830288fc8026032ae800a00801c3d04cf9880240800259313020805a0801ecb001d64801208004270489d88402080024b052df4802c0805f0900128c80580af8840014080568900035c808a3f3700001e0988cc007e0812e410009b880c4023640019413ece8032803faf8000c080059f00c150800e08003df00c494800a0800061080048109f78100960802519046194802a393f00002c0bd278000603aa5c001e08000e9120160800a08023590013748044080a229001ef4804ccde2c400ae082ce63000390803e98a8b40028054c54018808000a7ae172c8012cbc050006ca968380042081a1b90022648030080004307684c803007312c030c02fc9c00c06fab5c006c0807a5f00134c80402ad6bc00a80807bd300257481e008a83400120804f070006908012,
  0x801433089238802a08359630006fc808c0809a4f00208c80108631cc00b60803d2d0104f08124098bdaf00001881ec081e3ef000090805641a60400640992dc000e746aa000120806f0d0021ec80246fa27c00421777900040069cf000ae2e3d6400241ddd5c000601f740001870fbf0009608003b32cd00c802c01b11c009608001c100a72080f0690f8000fc3fe078010e0653e401200800cc701aa74802a6e0288002e080042d059574802a0800f7f007458802a0ade5c00a80804f63001344804253190000c20800d210056b4802e0811da7000a20811a0801d4b13dbd4811003d90402ce0800dd307aa30806e080224b017e1c80280802a2f000bf480a40866ec004c0b8e84003e1995e80120d86c38005412004001a80800761008af08018441540001a2786a4007264dd580076084d71900012c8026,
  0x81eb23000b8480be080321d000a6880080809bf900375881c2086d7c03d20800ae501117080040800955009d38801a0802e39047aa480640cffe400440807e2b00072480280803659000ccc802a08000f10800a2100f96100487105b0002a08013d903360c803808017e90017d48034381e94004e276f7800300801f490082688072080021d284b44803019e36c00120800e7d00c0c08074080063d1f1ab880063fd0f40022080438b0028f880680653c8004208037010017bc8012082eead00067081ae1f6a0402ae0800035057ad8800a6eca9c001eba95880212080142100a45483883a5e4c0060c09c9c002a08098a70003c080081fd59000240d92e8003a080051b04386c80060c15d8000e29fc44000c2da094002e080017f3027a8803008e7ccb000048801a0806ef30003bc805e0d4958002c0d5350003a505a640026080159100467080283dc920000c,
  0xe19400028080121d00675080540261480014a3f120009c06e6980082bbfee4000e08029210021b880dc10000df02c19080120289ec00200dca44000a080024101ed6880320803b5300122c80ac08022030b2f8c80ae0bf580019208006bb05454c803c0802027000a14803c032a3c003e07dfb0002807dd600044080a53b00390880a806c6f8002808a693f000018803c080000b080002537200100500800b299415a0800408187f70000a881400834121000338802a081ab2d0001b48012080385703aba084a4080058f2a122880e40805cd1026290806a0ca8cc003815110c00700803d97013ddc801a0831e170004e88090083908001208724400363164980018080020b3b0dc8801008018c101717880260862ae500007c800a08003350955c8806c4c284000780800259008250804e108e4c009c080d9f7000114820608f5cbf000010806a022cd4002a081cabd00034880c2,
  0x15c57c00329feb28010008008e10f51a8804e080815f003114802a08010c1032508806c518df00006022e3c00060498780090c2e69800240806f110005108042265a3401ee0e6fb001c80812dd5000dc0800a18f9840072080da5d0002b8800eddbb1400160800b4704290080023937cc0028080599f0010ec80a847348400809f3d1c028c15ad4c017008dad2b00002c806a1645b000088fb28000de10138400220801849009780800c05e21800501d02b8000408000a301ddc0808008063670002c080280804dfb0003f080140800f25209858802408255a100070080280758100048080002b080004305e56100300800233032c4080240800683172008803009d24801f208001bb00f7bc803c080134904059c809816624c00608a0f8c00480802f2701e49c801ccc5304000e0804fbb001a488028080098501d29880d4038ff003d8,
  0x80fee9004fa080100f78c0002008003710ab4008054a73f3800940800cf7177c9080b64fa67401cc1f8ffc033008004ff01971c82dc080083f165354800c036b7c0044243dc400160aab9800540801f5102e320802c81c2c800060bcfb40006080038f309b308094c58728003e4c1114000a2657b8006e2b3e1c001804ad8c00040e80a4001a25651000540a1c3130000088042080b6a500013c801e0801993038578800a0bf6ac0014080169700364480286c036c0054080008b08000ef02b7f50030096a8c000e02a2a8003626118400a2080876b0015b8801c0803745002010800e0801c451857d481b01e988400068f3d3800ea39a30c026a080052912590080a8082b17d0002308336080157f0011b480482e06f4002408120e90004c480b261acb8003608006df1682dc800c6d78bc002408002f904b30c8030,
  0x8002a11b82bc817c08049d3001a54802a04fb68000c10ca60002e9b123400901c14240158d4b2ac00ba9ac640031e08016e500562480a608acabd0000a8803608001bb65c2bc80320816d750008c88028082f9350001c8803e15a064001c06bf7c002a08913870000308012080013308001c100c87d008c08001390b8a8c80660800d8b03170881782efba8006e080016106cdcc8018080008b0295ac8018076aec000a08ebd8009008016690020b8818c0802f8107fd108054cc1db800420800c2f03cdec803e080006b0f273884fe6e942c000c1d8e04001e9c1aa800b2080085f01a04c80a2215f7000960802f6f000564800805babc001e865eb8012408000ef05e0b08008080704f0022a0801e080019908003cb017f75006016b5bc0028029a9c000e05b448004816e608004808430150004a8812a08000bf2e3e848018112cbc000e06e8a800cc,
  0x74340c0054251fdc002408018ad0157d4804808167d7001a4c802a094128004a01ef7400ca053610001e0aa0dc0032080028101a09080a8081c6bb000080804803da900180081d839000b30810805ca20001608000610800119085aad002038419c001c0681b400488e3ac40024d2b31c0006080014b0eea28800e0802afb0548d480106a344c007e0800f3100ae60806e0805c2f0201d4808e18d488001208017e1002db4806604b048006c09222001980806c050030308362aa3974002e0800139054e70805acefacc002a08102710001988014083cccd000520805208003df06824480fe63ee40000c06c63800460b4b04004e080021d165c00805a080832d013adc80380810217000314800604b730009604b85c00820800d4f0097e0812e55440400ca081e0d3000ab0800e0800bcb00271c8016020f58004e0835a770000e48084,
  0x80033758b09c807a12b788001e0805aef00439c8024044d34006a080240b0009308044063ef8004e080016f08001fd01bb0d0058080f5950036848038080a98b004d2c8054080175d0c4a5c80b82ed79c01700ef254001e17cfc801c608001750eaa2c8012080052f4bdc68800c01ad90001408a058005408100f10032e08108083aa170000b0830a0801f9114a3fc800e080012508001d301b6a1001c026aa8001208001e71913c482fa0800a57a65c30800c080635f000408801a0ea844003a33549000d4771c080030080017f028658800401bf00001e0a04caf00000c801402951c000a32023800201bc2d8009484ca2003a203b1e40002d1f7f80006080481900053c8048b1323c001c082887d000474803008006b9131c64807807079400a4ba5e54003c0801d8701880c806608005175cc43881c2046aa40292082f80006203cc940028,
  0x8125650000e8803039a328004008002bd0b6e988024044f7000181978e000080870e250000d080063d1e9c004847f66c008e083138b000768804208008dd00474c80360e53c8008a116a0c011a0fada0034402265800700800125080013300fbb901220801b7f0046b48228212314009c07e60400d80800d3f00226c80220800cf12848c8809c08001c10342c0803c08092d50014b8803208001cd4e65b48012034dc00070080283109fde080181bc7500098b3380000ea269b940036437540000a0800f43002cf48018080317f03efdc80420803eb90009a8803e0b129c002208003c77cb858810405af1002980ec1000018080027702d5d080ba082757100006c80aa38d2f8000608018430031848076080033b006c308026825e2404724063e000c041c76000206f3ee0003a035fac004a080b5fd0009e8801c08003010296a08012,
  0x7a39400b4080fc37000c2480a4080045d9fb36c802a0800aa9056540800a0800b150059c480180800061027e4c8042129cd8000c358f200026082ef750001f4803c08036310018c480300e4b44000c08005cf00db4c800c08bfcc012a0800dcd021318803c02094000a808027e30d9dd08038081c8050010008012259a44001e0de4600010080222b0049808060903840007208dae9d00005480f215ee88001602e6a4033e07aa1001ba08009f53fa9d480d808000b303f00c800e1b7370003c08b5d57000068803c7b6fe0001801cd300006080285b000614804c01ff2c006208053db001508800c0800137047ef080b808000a708000c7023401004208007c3b4210c80a8082f635000054803c0825877000e04802c080311900446c81240a4639d00000c80720800c9d01c350843408001994962f8831608065b90005f4804a027c58004201f744009a080146b00315080140800abd00d7a88018,
  0x32151c00180804ce10004bc83a405e22c00220879fd9000060801208034450007ec8002080d8670001d880363f2ddc001608000bf02f3a0805008002ef02d500803c0800c6100723880943fdce00072080010f0a7eec808a080017b03cac8818608001fd07ce0c82660800df3061cf0808a0800ceb5ee9f48070080396b000b94805a343ab800546288c000020801bf7035534800408058a900042c80080f796401a201e960035608209c300038c8018269614002408000e50a4c8c8012083708003a080265310557c80445eb4cc009c024ba401de080075101ab3880aa0802bf9006f94802808117d100063c801e23311800440800bfb0215c0806c15ed3800be0825a7500020480600c57b400901e104400060a110000127381d4000802989c003a30442800022add0c002808003052dede4802003f424004882252c019e08001af98f768851a,
  0xd3cf800320803b5900070c817a1b2bf0040e2992240126d99348003408011c3002400802408002ab477048801e080008b080009561fc7500a2089b6830000188032026e3c002e5287c8000c150ea0000e080183502c5ac80100801ca503582c8048080199702f04c8006080007f0258d8806808003b9055be8803a1cbeac00180800cbb8b72a4809c0803be103771c806c05fa0c002a08010690beb90802c0806b11004a08808808000ef08004bd03d6f9002008060230082a8800a635b740030080112706a0a4801e30c9d8004409eca1900001080a20920deb000014801ca387140054085c9b700011480200806227007f84803a0803daf006ac8802a0800971026424801404196c005e86cdc001940805b3d003b6880e23ea53400cc0a51bc00121a68c800b4080393d02b4d0807858df40011001de6000780802363082390804237f42c00660335e0001e08177890004c48004,
  0x800a97657b848034084cd9b0000b48084081676900054c802408024af00333c80180800a1f00392480080903440004080004713eb04802c0802f0500b65c8004080468d026ed480060800257073f0880c008028510025f880300da658004808060f5007f088008077428001008015430194b8803808e78b7000028802860ae78010808000b5094968809c512f70000c03b748002403c1b000ce08851cf00007480180420ec002208004e174fdc08014968078001208005291e332c817e0802a4f001a8883900801741114078803c08004a90cb3a0804a080024b01a17c805a10577800960801981000f44813605070003a40449f8002208058030057cc804e235158007e080009d0b553c80380800b9305d97c80305fcb7c002ac643180006080315d006e1480480800a99001dfc800c5cceb40010ac0c74003e327628003008009250ceb58800a02097c00320a4bf00034,
  0x8047050005e880b49d03200068dc7d1000460800b9300438c816a1090d0002811a060001856fd9000c808001b108003d7009ca100900806079002c00803a3bb1f4000c08125990001ec80065038c8003220440400407b54fc00a21dae4003a2080ac5700213c82a20800511016fb88054d24910000c080a7b90001a88028080d76b0001c880680810fd90033888018d622a8009408009a90124808062080ece700069480e808176d500083480183088d4006240baa8002401ae9000160802a8b001914800c10c5b4004e08005990ab9f0812e0802bfd0290fc802e5822e8004801cae800623d3f6c001e081f859000718804008000670c5a788014080175d001f60800c080296f004318803608011e7007edc806a06f49800241a6940013a0f8c6c00e402848c004611b6080020080ffc70000f8812608002874f556c8606080a1b7000e60804e,
  0x15ac8800fa5d9f8400062deda8000c30c4800060d9d1c0001e6b61fc0002080020b3d9280803408067450060488078098c47b00001880240801181002220801e08065a1001224806605f7a8011c0801499023720816208061390022ac801e080028308003550070a1000a0e62a4001e08041cb000bd0805608021b50012bc801008003c701d13c8018194a3c00140e2e5c000a08079390021d880240593d0010e08015bb0332ac8002080121f01cab0801c48ece8000c0800061284460803c2bc3f8000215abac00580fcd2c001e059c58001408152ff0001708184a168c800c0080016701b258805c08c21002ca07700c027c08004fd00a7ec823408006f700e13480d29ef5d8000a0801b910311f4803e268798001e080735b014c6c8016082da4f000600800c0801d71004de88042080de9700012c802a08000e508001f7071df1000c03f7f800060800cf709ad1c8012,
  0x1e89b0012c0802e93000ba8808408006f7025a3080360800a8b03ec848004618d44006e080197906b560803661fb04004c0b81ac0002080cc8003408352570003f08098091d98900004080d6080a5a90006b4803ca3da24005c0ea5ec020a04d830003a0816abf0015cc80260812c53000fd0801635ba4c00680ad6b400100801c090192e48054080999100123c80420800265080031d0237a9005a08038dd0044ac803e08093f7000518803a08103c30004ec803e70754804420809f370003cc80140848eab0002a4809c080d94500308c810e027388008e08007c918737480308f3724007208015b500799880240800943012780804201cfbc004e0559e00038080b37d00197080540c5498002408006a11c1f0082f43a25d8004e08079b700025c804c080e7c5000264800c08000df08001a3195835000c3268d400200800d8501100c801c080071301167c806003f21c00420911580230,
  0x1f58800120800463217c0c800608167cf0004188018080018d013fa88096080089b2b70d480160800b2920676080620802ce1001f3c804c030b7c000cadd0540030080033503063c800208005170cfe688016023a0c0002080094306f778807608006b9075ce48012082f0ff000528806608008bd0082ec8002080b9a7003038802e08002956197ac818e08017cb003740802208016f70020ac806208016ed0099e880cc113fe001a408001b700b8e8826a080082900b92c825811f93c006a15a2000054aae9c8000c0800c4100f24080060ff1a4009e9bc5e800220801e95001e9c801208040b1000c30801808000590920a0809008155dd0006c0801808160090003308008080041b01ea008018080909b0002f0805e08008830051848018034df4002a55e5d00072080040f3b7b7c801a0807151001d48804623f00400320800b47040b988046236a24000e087941d0001a080be185bd401440351e40326,
  0x2cef64002a0390c80018080029303cf688046a815fc0002080160700dfe880820803e050029f48012099e7000560803bf504d21c80060800a851a7638801608039eb016494808408066d10035dc8072080065515e3408018080093500435080b00d97f0003404b078006e0800c110017fc82980b0c0400080c3b44006a080d9ff0030d8805a22aba400500800aa972706c85c845b00400240836f2b00009c80261b74e000d808056e7008bd0800ca254b8000c080015d035a80800c4911f8006008437170004888004161be0008a01dacc0014b82d640052080015100d2c08018086b18b0001508020976d5000180800de701d7a080040806a7b00028880380fc0e800100414d8000e08018c7001c4c80589a45140012134a4800440800edb00365081080821a3f000b0080420aa25400a00800f5b0014c48390063c54065c1b87040006,
  0x81880001c08000e30800133023869002a08004450035ac801e23101800620e483c014245e6100002a8c89c004c080cfc50001bc80021a4230005a08006d900535c817239b6880098082595b0004a88262097729300000c8272080075106b3e0828e080025f01b1c4801e080032b006cf8801008054e90069a8804808040db0043088012a51fd4000c3a5cb400180802e3f0071dc80140800f53002b6480240801a6b001e14806c0806b9300c66480400883515000024802a020790001a3d453c0028080006b0800199073f8d0048080028101d4b4806e080002908000f10b3de1000a080180700df8c802608071e1002f80802a081f0f30000bc80940800713044304805008001b1126f74805e3991380090080097100484881460ef7bc047e0801a3500090082544f60280106086a0c003803aacc004608000890ad8508038080069d0089e0802e0209f40008080024b502bdc801e0453b8000aab5fc4002c,
  0x81b2db0000f0804408004cf0a5e18802a77f4ac00fc080050905ef1c833608423f70000d0823e23c1cc003e0266d8000c2bfb800012070d8c003a09b35800180806b89000a68802a056b14008a08127630003f0800c0803469009f488012093dae300000c800808ff5cb000014801e0801669036ad88052096e7c00a808002812dd494803224e5f00036083502100057481300a328400569a9a38007c0800a85056100800c0435a80068080493d03fde88060088486f000118802808001cd118a28805c03f41001320801c2d02afac802a080a4270099988040480ee802e408003f10040d082621f0fec02c60800095080016f027d01001008003293a70a0805c083db6b0000888016086762500009c80181d678400141a54ec000a57a890002a08032f30015cc800e0897c8500002080420802d4d00add480b8080025144c0f480060800ae5003de080120561fc000202ffa8003c,
  0x80233500079881ec8a0990003604d52c0048080008b06363c80b4082ff4d00030c80080818ded00065c80240803c710009448036057b0800046440a000566f5e4c000c3c2cec001e08000fb029ea080521bb5bc00e623d230003c1b64d8004202e54c000a0801021005220802c0a26fd3000008804e08023f902380c801c01a28c0158080616f01652c803c01c3fc00ac08019a30483fc8140028bec012c622cfc011235377800c84d69180036058dfc015608135b300025080ee08023e3000bdc8008080090700215c800c05060c00280adde400da080163d00188880b806a8a800541f1e500020080013d5b5e5080be0803605042d74801e0821f3b001158805a0800bcf10566c835a05871001a03e97d00010080069d0c2010801802e380002c0800bcb018478800c080251900fd70804e08058ff00e99c8040080004306b43c8012,
  0x805c29007bf4804c06a4dc00020802f4b050ea08120c20920056e08005f360bae480320810445000fa0807648e8d400020aefb0003a0939505000024800608789c700003080309494d0005c08001c908002cf045c290094478110002a0818edb00036c800e08000b5014fc0806a21003c0006080124702c6a080980b885000e8080ef2f0029a081460803f0b0017d4800a080089b007440802c08008bd1f421880640802b6d003d2080360800a8101bb4c8006080a3a900e028807ece31b400440800af3003334805208007b53a6b0080620807b1d009dcc843008006a3178c5c820a0874f800140ede2000600800bf517eea08016053cdc000805bdcc00160819cff001068802005de68002a1f79b4004206e3200012175d4400220801b3701ae38806c08009eb00ea60801408006650031d880520817053002c048038081bd0d0008e4802a08000c708000e9702a11003c0faac8001e01f25c01ba,
  0x801da700cf10813c080360700061880540803d9100051080422320bc006e0800649053890801c081ae510000a880680800d8d01a378803435b140001822581000680800265005e40809c12a438003c080161b03ded08024085f8a3000178806a08715090000b482060814a1700369880b80802173003d08815e080157d022874803a0800347076cc8800e080016109f0f4805e02e65001c20800c9501973482f4081018900510c810e0800e7d003108801422784000103cfd2000307c674000b00800ffd000fe0807808006fb4a35108024a5b5180018020d880010080588d00043880b6019f04000c0801df910b6648018080003d08000599f92bd00240f1eac003c080051b00961c802208022a3017e20818058b96000de08000f10ea77480140800371128a448006080042d0054b0802208026d5009444806202cc98004e08001cf31372480220a03080026080131900912480300801a05006e8c801287a298007e,
  0x5029f400be0800b03003228806686e29c00ba3b79d8008614a97c005a080475d0035f881fc01d5b000f80cc7c0014a3370dc00640a879b700000c801828997400060810da7003e88800e333e2400280a6081b00000c8024080183700ce34805601b748003c08074e70197b0840e497b1c000c081f5e9000124807c08010510038c4805a08050fb0032d080240806b800180b7498002a2f30dc000808017b900386c805e0800259022158815e0823efd00055c805a30e408007e12ad8400840801237001bbc802846b8c400126893100050081565b0026b0800a0a6e0c0006085838d000030801e07e4ec013425c3fc055801efdc001c080a6df0003b4802a0804801006db0802a03879c00120b5e78001e0639fc001e08004bd91ef6080082f53d000281fe480001e17c1e400060ce2680104,
  0x80077907ece8803a19b3cc001a82e340001064866000120802197001104802008003b30074cc803c92df4c007c080160f033f3c809c08016b5049ee480f208f67eb0000108148050be0005a08012d117d5f4809807c10c000a080029514a0488042080114501b7bc800e5a27c802280800e8f0066c8818a6f554402182e25cc001008000b50ae81c8050080d5c7002b8480540703fc0004080993d00156c804a08003f5013cf0803a06246c003c1812e400123469e000146c8f48012c0800427012ce0801008000c704d0408026465a24000c08007d300866c80420800dab001bf8800a080133701926c800c051ef40026080028301d420802208007c301644c80ae08023dd0006c081860b1e3401e608342910002b8823608003d708007130060f5001608e7c850000308014222218001c080015b07bed0802c080349101343880760806a75003c548032080008b019da8800c0a50100006,
  0x1617d002be0801f9704574c800608bc18007c118c500018080154900120080147d35780022082d6c10001d480260805671002fa880221e03e400600800e7d21a14c8030c1ebdc000208000ad08000dfb7142100180801f010b7b9082520809d9f00dd7482d401a514002a0c8b50000808614ff000100801608000bf0588fc806c088c0ef000054802608001af394bd0803c080a699000578801c080377500e7008108080030500e0d080480800067af25a0815c401d18011a021d1400e60803ca70103b880787034480006c24dcc009008054e900a4e480060800089045880802808000c103417080c808018b900cee0803001cb4000101ee9a00038080732100131080283535e000cc080016701f188809c02319000503cb27000480c4a20024a0824ac02d20d80b8001608009f70c5d0c80623cb01800540805fe300233080a008003d1a4e8308042081a2c900012c8032,
  0x80001f0ba1bc80140800d5504c48c80529807480002080091d3124fc80360824439000628809a03f684000c080022d03abcc804e153d5000260800fbb00bfa4803c0804b1f00c6d480400432fc002408007450641f48036080101f076f0880426f417c001808011d70bdb948038081f9430009c4803c055e74028208002a501c0d882e602748c000605460000a4080074f006ad8804cd4b3e0000c080006d0a4a788174083ca0004ea8855c000c78321c00300817e45000a5c806c0806d390010a4809e143eb8004808050c9000a2880700807af5000a08807e0a626c003808028df042ac4801801e0ec0186080999b004ee0801e1476140048080632f00cecc80dc0800955006504808c0801bc5069f14802208000591d64008026080e83700021480420800bc30024b08010080157f07e7b0825e2da17c00500804f9100049c80301abe5c011e0800b570028f8800e081d449000acc8126,
  0x2b86f000200802173000730800a080069d05139c815e0800071027740802a08067ab007744802abf9f0800460818afd0003b48054036a5c01580800aa9004174803a0800f4f062ac0804e08e49dd00002480a2a29360016234b6b4037a2f3b880058080878500301880080897b4d0000288048085b9d5000128803c4f4f60000c080052700aa68808a080395b0034c480160568f8004208006f115d7f480080800d3f51619c802208154b50032d0802a1ba5b400629f72b8009c0800a210081e081784a2830004e083269900018c8014020eac005808004cd004434801203e2c800180801f0f0c08e8804e08009ef03da048054080048b061cd48050088553500007480d808002a50deea4801208030cb032fb0801608000e30149c481a6025408046208025ab00a7d480060800761005d98803c0677f00034080045d677388810a04b16c00d69d3f08010a0800b570029e4805e02cfb80012,
  0x609ed801b624023c003405b82400680a0d6c002e080043f1bc3a880440800773003ad080400800ed100dbf08002080366b003a4c803c0804bad0026e4803017748401c899e4ac00b80b10cc013404f9fc000a08001a300f9d880181593d8005a0a4214006e08000a7080010f019ee9031208004fd0f1aa480180801a351468848022080006b080023b0beb61002a038ff4000c025764008a2648a0000e0800209018d8480189692e40040079f74003072c7d40014080010d02b7b481368084a0004a0234a40040a49dfc00b6080312d00f460804e09692c009a0800419034770800242cf140006080024b4bcbc0802802cf1000ea65f55c02066d55f002fa9ee99c017808009858e83fc814402ccac00120a2780000204068400820cb3280018080026902daf88014cad720001ea07e34000a,
  0x80fad9002184805408017cb1908e4801e08017800440de5f0001606d10402d8052ebc00ba8f8060002e3793d40018971694000607ffc8001e439b3c00cc0cdefc002001ccb400160800779012f788020080047f49ecb8801e056564000a0800377004de88080040e680198c6c39803360801a89002e84803a5ce9c8002a2721fc000603355800f2080008311ceac805803e5d4000c080510700201c807208002093d1088803008008510617b88014053d5001a2080155f01ae8c80320802965005618805a2400f40174025564006a08024b501c9988048a0b108000cca2f300032080396b00ee4c801c080052900d674808a080045d989100803880e69000240316780054080017522d920801002aa80001e08100a300102c803608104bd0001f8802607658c003a0804f2d00a5788012080096b0603cc812e,
  0x825a63000d34828c7e5d0c00500760cc00820239b8006099f2e80174080048b008d9081680800061080010f0d9da100180800e1d0491d0800e02896c005e47e8d8006608000a7077184800805d93400240bff14000c1db03c004035f49c00f83586cc000c08003b90928dc80ae0800af1014b58800a021c5400b01cb29c017a080049d03c13082400800fd3012a908004286d58004277f18400780638dc00188ed28c00240800af383f424806803887c001c08005650151bc808c08c1f400a208003a9080046900bbe9033008a428000a083565d000054803608003f1009a988024080741b0111308042080002b0ed1ec80c6101100000c08007370091388056c5d794000a080001f087f7880146000002a54a60c016080151f019b24803c080007f01f53c8032068108002e650eec0002080d55f000398801c1f06e00036080649f01788c806c,
  0x18dfa400ba0e37d8000c08108cd0027f0801a080015b08cc3c808808002bd34491c850002a1b40294030614016c080003d08000b510086d0024072dd40006080fc730007f88020106978003a08002a50174e4800c84cd14001e60f3900078159a20001a0802bf9000a8480280800647a34fac805c42985c001602332800261a638c001e080412100677080280800c3106d1a080980814441003310804e0822ab700139c800411c1e4002c05f93c022208199a500065084028dad9c0346081fa350002a080a4b526e8001e10b8cc001603fff000063c03fc000c0917040024077d54003208085db0027a0804615dbcc00060806c19000468806858a7b8007e02c854000a17dc780030081ac29000d0880140878931000020800c0808fad0009088010080002b0a66f8804e04116c00322ea4880028080dd87000e2881e2,
  0x6f160000a8d70740098d0f994001601e33000480800c610017a08006088274500003c803c080051b0133bc803208019ab0255f88070cff888006c0814237001a40804a052e4402680803ec9001fa4806208049370066888018080258d074fd8800ad5f204001e08012290113e8804e08087dd002094809008021c11141a4804e080022d00cb408006038c04003203d5b0007c080004f7fde08802a080232903329480740802add001edc80280802e2d003c3c819401b3f4008808086a700030c802030c97c04b00800a6100366480120997f0003408002f5031e78800608002cf01a97c80560804b5900329080240800c115908a88004026220012008036b90016e081702b354000ac0cfdf80114084d40d0000c0806008019db050b8080560e3c24004e0806b0f017248804808008511e9358802abe7da40030080044301552c800a08001c107f26080680937e250000108006ac079c0004,
  0x117f180042dcedec007a11945000580800463003f00802003c8c0000cd0c3b80058080f2410002588050080009508000ad881c39015414703001760802047001e3480360508a8001008b368000e0802c23000fbc808e0f1e00000e084b7f9000124802401eab4002a081b56900008880700800233387d3881940802db50014c0809c0815b410000b8819803c4e800d00811ba9000bb880084f4c48023a0802a890089fc80be88f63800ba08001f7080023b054ec500180801f6704359c803c08b327500005480545ecfbc001a08018370542c08006025b0401f00248c400d208005c91dd990805008048070027b08022526d9400740800a9701c2dc804857dff4003a03ab6000200936a00016080121d09b07c806c023bec00de080015b0a8ba0801a3880240072080738500a148819820a6380034083bd5f0005d080320a6564012c086350500002c82ca,
  0x8003a1023410801e0804bcb001b9480cc079a6c001e081a34b0000e080d60c6dec001476b16c001e080025907cb1080100801525000e70804212cd5c00c8534a1c0450181afc02c408631ed00004c8042082306500121080403a07d0003c0c8478006c080016f190e608012118d0400187212540006433f80000e080a543000784808e29b3680014151720007e08b9365000014800a2b0110004e0800829003a1480cec978580010080008b0ff8e8806e08021f50528dc80ca04bf1800a80838f0f000168809808001f7b4602882ce0801e4d0ba93c81d008025f90129a4805408015b500211c8046080041900c22880200801163002dc8800a080085d0ef8bc802a0e0c70003097185000aa08007cd002e7c8048268d14020408033d3017eb48172bb4580001808017b30026d081204dc5b00008080335b02cc0080100801159004e6080b408002b301bf4880a8,
  0x80040f07dc8c802e0800e7d00d938841c100001d080002f15752103f008817a300004080462f883c00d4098701b000014800a1d4318001208002bd080051100bf1d0006058fc8004e01dc340056080959f002e0080220814b0f002e7480b0945f0400040803ed700237c802a05040000c606734400200808c1d003134803c082a22d00029c804e080027702bea0800a081997b0017dc8006300000308000534d090140740acc18004c08097d900d98080320800f59003aac803606f250000a04c1ac0012080e1cb00028880d402d8b0007c08000ad0eb608802a080001f109a64832aab49b0057c08010690f3798800e0ead6400280c6bac008608c7af3000040804671a93c0002080177706a73080100cd050000e085ef27000164803c354fac006c08ec94002405798c007e0800d69026e60805801e9900020080336b003e50801008011053a4df0803008000b301e150801e08fbcbd0000548002,
  0x8004cf02691480160801bc51422d8802c082e7000c6085161d0002fc835e0800097136c3882e40800bcb2b4cc0818c4df5a80004037ce0000e2dfd1c004264418000060b5b44000a080031301a2208012080071f01e1bc801a6e5c4800221883ac0066025f08000c03bca000440f1dd80034080d6e10038d080600804c7f018e10803e08007b50028dc80580800d8b0017f481b80806e2900748480de0801ee30891e885024e696c01160805d6700b798810c080021d091cb0802008006659b8610806c0804b6d0034188016081573d0000b4801408029e30bc35480046fa3440062130b0800346f465000240805453001f6880080522e800220e4f24006e080089f045928801e080cd97000acc802e0c1aa000fe6af7240078080341b00487c802e080ba2500532880180821a79000828802a08002cfb858048036066c48002a08510c500012c802c0803cf700c91480e4,
  0x42245c01900802285000a2c813808019db008dcc8008384a34002a08002f9005aa0804019da6000f64f5204019a1106c001a4063178002208011470bac5483d40800119080064d00d6cd002e080534700e5b080020804dd700061480340805f95018bf4800e08005110800829002de9001e29573c004c107244003026a0e4001e08017e9001ed88050082fc93000868801222469c002808023ef0fe6dc802c080d4a50001348012080dd6f005a88801c08872470000f080500d1510003a0f1ddc030c0bf5ec02dc080065501a3c48002290fd8005a080d5df002a6480760836325000078801206cdd4003208016b505a4a080a002eaa00068082c1110001d0803c1ff1c80048081c45f000b08800a08013df00579c802c43c6fc00160800a9703cc30807a083940f0000f48052049cf8005008037ab000b9881aed3b44400380805cc30009c4800a08007c301f8d8803c8156a00026,
  0x7452dc00360800593124ee8804808267830002a8801e03963400d60841f950000608036080008308001f70eb98d00c2080067f19dcb0801e0e7c44000a080047f008fa08012080138140bfb48012022b480020059df80016080480702988c80448d5cfc000a0826dd70002d0803c080006508b03880360b51ac000ec98d7000a005ba7000060ad67c0012169da0004207ef9c0002081ab430001188004038cd0008a0800355060dd480c030095401d408042dd0029948564314bbc00fcaa478c003603ae18008c072230003408002654835288050086cc61000028801e279a0c00a208005770374c8801e0802cdb038f6c8030080089f0089e480360871d5b0000808036dba2d40004033da40026398b4000587213b000140808207016c4880100333a800060805a7f013e8480bc9826ac001001efcc0056080546d0029188012,
  0x1d930000a6e62ec00b60801f91007450819e33d1ec006408e014001e0811ec9000930800c080d6bd000bb8803c08005cf009ba0800e080010703a7a481a233b88001b0383d6000382f0cb000580800ae50e8b00800c0286680072b02b3c0026b4b7f800061bac7c00180803ca703cea4803c080bc1d00169c80dc2a1ddc03360800a850ed5a080785f1330001408006110261e880240800233045380800c080863f000778800c080101f1c8f10806c43530800300844f7d0001b8803a6b406c012c9a0c440020080b9a100ad5c8058080fa0d00084c805c0801ec701e8d4805a0800053080015d5ce81100940800c9d08f4d88020064ac8001c0806fbb001a10801a04ce5c00220800be9021b28802008052ff00a3e880164c509c000808097f70013c4801e08070ab00046080d60800067080020b2f955d0096081d06b00049880143d31e005820801d890184c4808a080279b03deb88282,
  0xf84b0003c08003df01b09880185e53b80058234c18000e080314b001ffc802e08000a3018420800c08008ad0791b8802a080049d00a41c80080803307000fc480100469bc001aa7a5f0004c1c270800de038c1c0026080251302cab080305db7100006a671640078080115904b6c4804e086641b00006882260802f51001d1c830017a78c000e080020908006bb00e771046e0800a85006b14805276af7000361d04cc0018080e70d0007ec80180be4940020080011900d2ac80a808000672a12d4800c08077ef00d234800a2fbc08001a09483e7000014803cae14240052a0288800260800dc70092cc802a03a2b8002e080037700ab9c80566d4fb0000a08001b70095ac802c382f2402fa080005902fd50803408003d70050e8800c080026b0091b080d20801885027b9480180800bb70540cc803e080042708c3208058138f90002408000e5080033d04e4c900120800c3109d17c80aa,
  0x960a400060ed34000040289080006044c9400420800059080006d67c0390012080021d1214c4805007d3ec00603b2ef400ca08064ab00c5d08030080002b08006a30a7cd100481388a00036080008908001df09675d0006080221b000d9880625f6dbc01725c02800086080015d055b44802a65f1e0003a081f1f90005f482ea04046801a80800e5902b5a880062c460c000e3642e000a2abb464003c08035d50086fc803a086b2a900009082a86ecce0001c08002233d33f88002081cf850003dc802a0800337063cb0806008000490480d080f4080112d004ea8800608016db251214802c08001e701f81c80360802875000b088024059d10005e0a63e5100000c801e037ff80038080786d017f18800a08172630002f480180826ec016e08233c30001c883da0800e270074a4805a01b3a0000a0800755afc0448018080085f00f4a4806008010870032dc805a021408007808001c950d6d88044,
  0x85117f0003848080083095500005c800a08007f70043988014080e4eb0002b08096540af40064080004f4c04348036034d10002a08009890033e480120b16180020250fb8001e08003a1007f04804c3899c400500859ccb00008c800408001e708002a500e96500442502a4006a080009503690080ea08002f5015e9480e40801a0501997480c817fbc400dc0800005536d6c851c0801c730031d480660804bb301ba08800e27544400245374c40028080373f02e82480720dd280001a08000c70cefa480400800805001cbc80380a2c7400040802d71004e548092056db0001808008bd070f008004080534b019068802077dc880016080f517000f6c800208c8d80004080247d00e580801408009e36fe5b88010083e0c30001f8804468e85000a208164050001c4834e06bd500084025c48012c080cf65000290833c49626800704639c800240d5a50003608121c1000534808c,
  0x2acec0012034cc000040805aef0007388014080e73d0003b080d802b76000de608bb40034223ac400a851efdc00183810b4007ed794c00036082711f00078c801408002ab00a31c8024080733d001cfc80de8cf69800060974ff100002c802a3f5138002a082ab0300005c808a9b5fa005862d6c3c00a42f66b40006081267f001f00800608007f70ff62c804e2a09e80018117e080106086bbc005a0802e2d06982880a808002a53f4ae8801e0811e2b00249c801e08012790034e0806608006a3028a34802c9a606c008e355f20000e0806bbd00104c803c0803af30057f4815c06325c000a0800841002400800608019311fe15c80240512dc0032080150b0020c8804e03859404e408029a702a00c81f44a7c7c00dc0c4b540080080191504448c804608025070738a8803ed7b6540012080081511f078801c080220f0b6760805a,
  0x63214044807a2a4000e129b80000c05538800720503bc004c20e9bc004e98c730006e0b9714002a08009fd20e460800608003479447ec805208007cd49731080089b82a0001601c734013202367000022c1fdc00540b98640042080004f080047f096aa14108089db000120456f40028112ddc0006080011508004c70181b1003e060cac0046080087108284880140803119002620804e080cae50033c480060de038004c08004cd062ca081021283ac00f6080075702ba10807402ed38003a08016a904b60c86d2084ade500003080e40283680060080ca9f004e18803e0f8584003608004bd08009070031c1000a5de0dc00561d038000180801d3f0012b0801208026c300194c800c0419e40006080944f000d48804e6de244000a974148000604386c003208ba2d700005880180809acf00da6880062a25b40024,
  0x1cce8004c0800515072c908032080413300350c80ee08000df22b6f080fc0800355533fb88014065f900070080139f000c90803e080250700fe5c80e4c02fb401d2356ec800f2080011b010cac802202f7c0000e0813c0f001744802a08011270153b0802808004eb009d80809e0801b5900427480420829fe10001c0804c96598801ee01e4ac01c602a240003c95bf98000c2ab070006809bb9d1000020804e01bf5c015a1d895001920801c5502aabc81441c0c2c0006082a0bf000078801e080531501d22c804404c5140016080042d018df8805a0800b230d71cc802c08129fb0003448004ba7614003250f65000a2084009f00049c807206e3c8007e0800101080028303733500f00816217000a3c815404941c00a803920400a4080240b07fb648028080078b003d5c805004960c004c026f7c001a3aa3f00030084ea1f0001f0807696396c023c,
  0x9e328003808a5cf1000038800c048b20009a02b9d4000608003a9104820806c5cd0d800d408184e70000a0800a08048310003fc808a0800071186fd880660800115080023908a53501c40892c6900005c81aa087172f0000b080be0817d110017c480fe11de08005a080868700a7a4801610e378000e06da2c0004052ee400063e5518002008015410d793880dc091d700044082afa90006c8805234a4cc0044082809900007480e20801c270017b88128143228035a080fd19002b3c801629ae28006608279050000cc801a080a7fb00042880340800611022380801808002e730f8708026400924008e0805897001758801a0800e2100dcb480280800fa703b2a48030080363700cb4c84ce080147100a818802c08013bb00ac9080460ec6ac0014080fcb50005d480243107b40022169dd0001208001910176c4806e04669000464b58d400020800af1002a40800a08007733d54d48002,
  0x802719029630802a01cb2c0016772fb00134080088302d9f880462fd69c0084080089f041634801a098a800036d7ebac0042996650001c081594d000d38800668c94c00c20800b1500795881f6acd2bc02600585ec017208003f503a398800c031920000e071c44003c52a17400a01829ac00680801f9106e93c8028080903b000dec8236d1cb40001c08001fd092c288042081c48d0000848086080079f0180e8803c08017c908168080060886dc00284e87e400540801b2300492c800c04e42c0056080020901b8c8801809e378003a0806e3b00726c801e0805873007578814008661e10000b881cc01f440015e0805b970008b48006080041939b618800a03c0e4002a08001cf03615080c2031354001008005811e7a948030080010d080050902052d00240804ecd023a6c803008000e501671c80921e284000900707e0024a081eadb0002ac8072,
  0x8010c1108710800c08030790019a8803008003fd0066c8802a039c14004208006f70cae408054080033708004d500fae900a6080de9d000474806608005d10045008056080391d00433c8006080062f005e288012080534b0074ec801c283d7c0084cde93c01c40811baf000574844a09e211300000880a80805d0b0002f880f00801327003bd88078036f8800481bd6a8008208028bd005484801e0d61880006081c369000144800c08003f501be04805a080006108000e906cc010018080051ba0e750804e0849ded00009c80920805fcf013eb081449d0c48001c0801597003b10801808005b3d3aee08014080ae49001678803a132b340014080476f0119d4802e080006b080007fb64601001e0817b5d00060c8036158e68004208059d102145c80720e931002ea080eb31000194829a08018d10033f8811406c5c001921377dc0010080158f02894480420800371142d5880306900d800060800653361d9480061b8b8000da0805815026fcc804e,
  0x25c9ac029e080095f02dff080720801b590014ac801ec6e7f0003803cbe0001635bc140038210844000609d4d8003c10eac00006080bf7b0009c4807c08002b305b61482480809d01000b6c8322022e48011c8c97d0001c022bd8001e0800d8d016d7c808a0801231004b78805408001f70800257028b01006c0b20f800020801aad0f791c80b41b861400040801f7b00174c82b414416400181134bc002409527c000401c284006c080061f02069480120800b7b992af0801e035f34000215a370001e05224400060800a6110e6c880100874bff0000a8803808001a3027b78802808021b500d63880a2080416500143487040805623001fb4802e08001eb032340805a31278c003cb85aa4004a46930000480c0850008a08232690004b480100872c850001d4801a0802fed00f1b880700800a1f05d1088060080003508000ef06dea90020085598000c,
  0x82ee2b000294802a0812733000ea080560915117000044805a024ac000540805f27001178808a036bb4009a0800265006d508014313a48003c080425b001d3080120800067041ccc801e23e570001c08005e7009b2880c20800d2d02e6f480a00251dc01f4093dc4008a0801f6709efa8804e080026508003730134d5000a0811bc900034880b62341f4000c0dbf7c001cd921a40044044ee4044e1a60b800ce08008a528b38c8042080016100b968803ab4018c000c0801acf0191ac80060801159016ad08054080366b00b50881320801c4f0a053c826a70f59000320812f130038b48010080ca8d000444801201d1a8004805b1e8002615d384001208000f1020ff880340c6ba0000201b8cc00360495100034080283f02a378803e03c64c005a374828001291cbac00220800293006ff08092d03324001ecbce10007c080012508004a30329590056,
  0x8a2b3b000090806c261e880020080de3d00150880245153b00064080028d0e93b88020183638000a080264b10bfb4805660d95800340802f4b005640804a144044002814bf1400bc080035531e724809408ddd7f00003c80720828adb0000a8801a1ad07401fe0800139025198819e0803cc7018a6485a0502d2c001cd0e8f4000602a528003c040770004203fbdc003611c280000e0802f450284fc801e0811eab00035880160803ee7052c4480a40800d4f01001c802a7426600012b85ee4005e080403f031f8080380801b7301b010800c16bdb80040085d8f3000048802c329360005e0a26b6500000c802a080044900a8308030080051100699080420803b2301047c80840800dab00111c804808029a1000abc808408018d7012bf480b0bebaf401425b6db8012c08000d30800281015c9101a40802011013188818c179b50029a0800af300d71c800602a5d0001e,
  0x800e355a2ff8801808012b300222880100570a8001e080013d08001a50d5cb50030020b2c000e0800329005800809407e888003c0637e0005003ee4000660801d890018dc813e052c88010cbdee20003617205c00ce08009ad00b9d881541f7c1001f48ac368007008016070b49d8811011a36801361d45f4003e0800043080035509f46101f0080122b04ce0080261668ac0040179064005a3466800024026298000ca7ca60003e265bbc005838e3d4006e08183a10001b880300800edb0014d8808e08017f50016bc80860806b5f000a10816c08002ab904cf8812608c35ed0000548026082cc9b0000a08076080df870039b4802003ecec006c052b040004026ab401641be92c00162b782000f2043ebc001057ed84019a0e4cb801623194ec0214069f9c008a02a7f8000638aa5c0006,
  0x13858c0006565ba0006a19b024001e08001e72a7d1080140636e8001eb1ddcc00180800685007acc801003501c001e08170ab002220801e19d79c0018117abc0002059470002a15541c003022b424001c021b340096080074b9b8fc880720801bd900ad648084315d5c02a6080002f05a7e082e4080037732fe58817e035664024e5e450000300801b9d001a20801008004cdb8098080362ed5bc000c08020b100d89c803c3515f4000e01f44800340c5d0000202b2440000608554ad00010c80520814801000e10802608007c90a2a24804608156050001f880060801b550209ac8026088bdff000020800c08012470288288012029ee4007e53e71802f408197bd000ec0819809d7c4f00001080d00808cad00159080140818edb0000c880580bffe80090102d08002602d15400522c7e58002a069dbc0056,
  0x80157f022784802e4324b0002a08003599d2f24801208003010064688036085b9f300006c803c0b57f400020f5ed0001e18a2ec001808003d726cf2c802a08974a700005080120820ce100013c80280801a05003b7c801808001bb00dc2c800601d82000c80806ca1001790802e080008b08003fd04f62d0432080a3310001b0839e046a74003a080144d0586e08056b8c56400f00801d1b005ecc802a01bbc0005202a2ac001e083fe09000060800c080041b0ae408801e43320c00503a9f3c001c080bc3b00078c803c0800b4702433c8008080037741017c80040caf14006202dc20000c744e480030189058007008011e70664388042080111501fa7c800c5bfd3400563205400042c50b3c03820d1a180080080d685001dd8801203967c00040806cf500087c8014036fac000c95af3400a0080d4930009cc80360804451006c6081b81142b00342,
  0x6d523400500807d59017edc800605ed48002805fc8800269fc1c4001003bbd4009c081a91b0001ec801e08038dd0150d880060f8d54005413b0e400b01f61fc019819e4dc000c08001510800653010f55006c02905c002e320bc8001e0811d67000114801a2cb5c802e808011152b533881e40f01b000c8080357d013a80808e086557900012c80960800047068bc8811a08059e900fa4480b408000df01fdf48008602e6c003408010c100b994802003dd5c0012080016700fa40801c080006d046c08807a080037308005c90065850006080b4350006e8802a49d7ac001c0801c09196d648036080004726de10802a0801d3f0021cc801a080025110d6c880120612dc00464f0098008c081045d00074082b801d1d0011e08000670543e483380952b4033c08183410016fc8060080993b0003ec8016080010100f3c08018080e747000330800608316c0008080b4770016848054,
  0x8009c70024748030040a9c001e7c97f000720c53bc005485a68c00d601efa8006c080bbf70001e080080800a6f005090801633273c0014080114705c774803402bcd40006080016f0a65a8801a086366d00004c80ba080125345a420800a5317a4004aa8c3580042080540d0006a480b8080122b00ad1c840e0c5298003eda189c00540c751c007e0801ead027b48805e08001cd0800377039115005c679f9400700b3f64002a0e562000da081732d002174803a08003290b5ab88044080154300d4b0800c080002b085f48806c269480001e080598901834c80840f3a84021c08153c50002bc80303689ec0004080402b00f42c800608024af04d910800c08005b30b2368808084ba8800160833443000744800e080d8a10001d087ae31680c000c96c504000c08004ebc40bcc802c08037f7002f5c802a08020770a27d88012027914000a0802b3f005940801e,
  0x800529004af0809c03cbd80178080051517068880d40804cf1003040800627ce6c0010085f3d50000e480060800eb706385880c6039cfc004836f8940018080391d037d64807e3915c0004408003a901238880103c2fe800120818905000f8480a80800ae50b71ec800c1f083c036e048850001201dcfc008408026270042f4802ac1e7d000522aac5c004497d30c000a080800f002010800608139970011f4807e0805c2f000408801e2e694400384ae3f4008a0540f8001621000c00020802be700f538802a0801c2700a34c8054bc6e6c00ca0b7b88000808010bb000ea8804808017330034a8800a0807a110004748012080044f033f30801e16eef4001808003e50162b48096919848037a0820eb700034c8190080293f00d17c803208028f7031a00806608036ad0201a4805a081df5f000f8082380c4b9000c05d1770001a06d3e40048,
  0x80035901bfa8800c080109101bde080426738fc005a0875289000048808c0800b93014e90806408056ad000be88020762d480012087936700013480480804b31000f8c804009afbc01b608d22802d008000e512d45881b608016c3013e0c80140800b2d022a9c800c080404300418480fc0f325c007e08050ef0088b8800c0801f75068a7080060801e6d000994800c0800a49005ec4802a08be1c9000068801c08071d1000960802003e560006a11f55c003e1f15d000820819f85001a0481d602c56000b86053d000060c2f4c00540e9a6c002c1a8ea400ae080652f005218804e080010d01203480280800c7705d4bc800206f8c8005802aa080050080152502eb0882be0801a2f13fc948024c2a9dc000a0818bd50014d0800608072ef00162c8008080546d00358c807035bdc4002401faf4002608d543900002081ce68b1a4013e2748080022020d24001a,
  0x2cb860004a08001150ecffc807808045f5008c9c804e0807621009c4080544c9a180120343388000608060bf0105948016306060003c0cb1d8004830bb68001a080037107b77c80e23190e0002401b288004808004d5009798800608059ed0077dc8036081e7af001230805c080541100053882401a9cf804f80c29180010027018006e0805e69026a8c80040803571004d64802008001e704c6248004028d1c00060810e71000f908038080207d09d8a080280800d8d0013b08012080011900fa74802a525738002a0820b4b000234801e080240b00a42880420804627000b64800c0800da3009204800208137c90005f880ba02153c000412b55c001208017630751988012082e3c10008c480364bb178001e080031d10035c80960804223000930801e080006104da248078080074b547e9c80566d1d8800ba158c2401ea081fe49000cf0802c2d69580064177030000c,
  0x759690005a08008e157fda4800608000a30bedd0803008002e300ad1080200811ae5000850802e080004308000490751d5001408000e508002dd011fbd001807bddc004c0801343231b94808c0800e59047eb4804608028490050a081b208405ad000164821a1f339802065ab84c004e08003f108006cd0076a1000c0800b99007a0880180800ffb0a8478807c0810e2b00162080e008334b10003a081c84b833000ba05356c00040523bc003c070d34000e081001b000ec0803a0800c9d49389c803c0801db307b96c8044080f9110007c4802e0807a0f006f308018080271906d440801401e3f800160801ef70008348036081177d002700813a0807c69000b14800608019ed000e808022409f4400560800dcd00161086ae0804fbb000be4805408077a700154c80240803dbb0166dc80040800a390eb59c80c008001b1237f6c802a0588d800420800b4700a52480060800443005e98804408043570004d0801c02938800d208029e9046a648072065b500018,
  0x84e553000084805a092da710000308006084e1c008c2fc84c002a055f28057a022eb4000c030054001a52f468006608043a5001354807825339c001c08004cd00bff4802a0803c9701497080120800e7502934c8018087fd95000054801408000e9013354802e08007c901141881260800ad9050bbc802c1ce0040006080649300e4b8801e08003f10800517009d3d0022b298d8002a12951c003008093b300072c808c0bfcb41000004837e0807c9300106080820a0044003e0803d85031360802e547374002a029f100038080003b8870008046083ae4d0002ac80240804e950011048018084127300015c800603669000140806689003a788028080015d08007eb00c7f900180c8268007808029c30b980880c20800c61046d6c80dc080c2cf0012b480480800b2300f09c833c082177f0001448002a3efb00022c5544c004a4e6c58008a07dadc001208003e5b2190080ca08008410740f4813e,
  0x8004fd0040c0817a0800017139304810c68e9d40024461ab4005a0801349161dd88008080d0cd0010e88088414168000c08000ef02940080a86df770001808000c7036780801e08000b508000fb11c63500441b8104013808008053307648034080080f00df7480620804b65001960800c0812f83001d9880cc49517003c408039fb0110888038080015b01e548800a4b7b9c00560843735000098800a08004b12332d4803816824400fa080074f514140800e02d124005808040b100063c8002080521501e4308028080d6030085e080500800b11581780802e0a2bac009808016c300de048082080258d00297083e0080040f2707308022081c0910019a48006080b8a500402080fe0800bcb16a09c818c32da1c018435004c00980538fc00246b00e400841864b400640800bf522b00c804208007cf0bc718803e2a2efc003c0843967000104802208023090de840800e1397fc0016768e28002a,
  0x803eef01b3e0801e081e455001a5c802807e5ac0068ada92c00c4081b3b30019d480bc34a074002408007cd01de54804001c9d400120806673005118800c01b900003e2e59340018083243b0005ec800a080014b038940801a0808df7000614800608001cd258a0080340801a69006bb88084553230046ac80cfc00c4b33ea40036225af80054067620009203b56400360800a8b00c7d08034087e880008b92478006008176890006f880f0d3eec8023e1d9544002a459d68002a08003df003a4480500454dc003a100002f05eec0804e38e434002008008210041b4806c080508300fb848004b13c0c003c1fa4e4006c08013bb0030fc8002194270004e6c6bb4003c077aec002a0802fdb00885880163fcc0c00b03b0b6401020800b5d001e9881d201c7c402ea081b4a500014080960800e1d002d64802a,
  0x2824dc00ac2afe7c00e00dd8b4001808010932b3984800a08002931fe930801808030370013e08102080048100d14c80782e548c00c6582c60003808079910005b0801808050c90005c0801e0813b3d00010c802212c0c000320319cc011a3140f8059e0a7676100000c804e08001df0800679008f710026198eec0066086c48d0001b88016080006d54f69c802a08061090024a8801a0687a4004e99a2e800360adf8c002a08025d9042c0880540800e5d002980801603a85400500988f05000014807808017c9239f24806c0802821000c4c80400800137027e94802a0800083060d08802c089d3270000408052044b74000e76e500006008016092bf840805e0cedb4001a080373f000d70801c04cae8000e084e4af00019c80be1a50800048080130d000cf0806e24407c006a08005ab26fac080b4039648066008000fb08009230127390008201818001c73e9f00038,
  0xd6fc40040080010f080021d05271d0210080165506d5e48056080a691000178804003ac3800120800a1f0fab54811c080314300c55c8010080098f00927c802608001c103503080706e3f70000808009e300a84080460800da301041c80140860bab00004c801608092990001e081340801f39002ac880100800c5f83ba8882c008334fd00015880f609cdb4000408001b161d034802c0ba64c004e3d22f0001c0800c91035e98801e0803ed7003a74807e0d0c80003208111fb004744806008fad4004608003b9043cb081d00809505003eb0815a20c2a4004a6ac1a8009a13d25c003c0803a03031f8c804a01dd88006441466000f00812deb0006008032ce5ed40094044e44009e022b38001e08038a7004f04804806aacc00c60811b150002608040177ba0003c0800a8b20761881ce1b0fb40026175000008208012b900f90c81ca08000bfce9398810c077c100032,
  0x80724300e404802408052c3008174803c2dd1ec003a080020b008c588072d1b65c00b0080285d020aac827a08015b515426080020800eb900a9f480420810e07004088808e08003e51584b4807a08002e31a9d38800608cb987000064804808095bd004bc480e4d773dc034c080a7ab00660c8018248724005c08b3c6f00001480940801a2f09a3a480023a45a8000abab88c004e0801997003d38801e08005fb05b854800608005db0c0c00809e52889c002eb39fb80188080075703f0e8822601c854001208003f5024ca880065638d400440756ec004c080011508001b7010165003c08005032aa26c806ed78d780016088fa40026080201b00f670800408001fd009018802008001cd0a766880be0800527020acc800e0806485017ef08142084518100003c80b6080a4ff00c9a082c4330518017408a262b0000b0800608023d50654bc804c08c09400ae08009772f2530808409af38000c0813ab70001508026,
  0x8011150131b480180826cef0003a4809663df900004081b27b00019880b0318b6801900be3380524080263500f320815408673df0000788026045cac009c08002ef02332c80300801669005e0c802a064ac000221b2a54003612e19000020729a40030586714000c07bf44000a08000b3694680803c12fac800120800083080019102052d00605f9e140056198608004201e80c000429a81c00320801b7f03b1388030060ad800580823fc90000788078080003513e4f880cc080082302055082d8124dc001c204c13c00a80800b51002e7c81ea0813427003e58800e083365f0006ac809a08375890001f8801803c04800420800119080022d01b57d010e080c2a7000af8803c0801c3d04d70080180800a7500c8708020080037106ba70807c0800427021f78800e6a62040010080721700a8548018082367100027c801e080015d00b490803e08a10530000bc80a0082d0a7000a5c8014,
  0x1ff3f800660800257067ca48050037a2c002408005572b2fdc800a0713400440111f4000c4094b48010408006f700409082b808006df002bc08064af1838000c081ea010002a0801e158f7c000208011e74370e0801c07f488002408009a9001e60806e3870dc0064353db4001408090370027148028080001f47fbec801a0942d0002289fe5c0020092e56d00001480120803ad5001f4880724064840300080100f0010f480c0232934006a0800b2d0034b0805a01c1ac00180800b03001df480060800cc7001380800608003d70264848036080da5f000be880980800d3f522358853208013c3340b84802a08000953564608012089e26700003c80260f6110003c0800a9f0042f88010080a59d0084d88018363b58000e8a2b640060081131d001f9c804625098000420a335c006206a9b800d21ee77400061275580004906d8000da,
  0x1f53b80004080083300b910801e0800335007b3c80200806f83011c24803608021d700092880d874a15800c0cc2a5803400eaa98000e2635dc0090089fdd3000044804808031ed004a5481c6605a0000740800b4700b16880120d1d64008a084c9b10000a080163cd83c003c23b5e4005640c0f000b801a3a00024080050b3889f8814620db84007e081c60f0005f08004092afff000018807e0800a7509ca2c800e4f699000400dce90006608000430d677c802c0d18c4007c080375d00cad4801a08092bf005b6081fc0caab8021808001150571d8805a09a504011208036110004e082000801fd30151a0804008032750854a0801e080334100c1ec803e080269b0192f8803c08005d101081080220801d7b04260c801e081a27300147080180800035984000801a08084af000aac800603b240007808f57000a008008ef032190800c0826db500046880484d50380030,
  0x800e5d002ed880540b7010005a081036300013c826e08000111c2000827808021e90e0b3080ac034d88006c08ed5510000608074080ba7f00069881620808f83000bb480a8080002b09e14c80fc08000a3100b5c80f0193f7c00160800377161a6080320ccf4270000048088080120d00ac4480261b24e0006a08549b900006c806cb89adc000c09c3bf500000c805a0800859002ce8804e0821640062081069f001978801c080269f00e4f0802408040f705248880d2ddac6c00060cfaf80032a353040078034e0400ae08050d5000b48802e0800955005334814c1246cc030a08013df023460809e08035dd001a84804c08009a304da54805a6b989801080800259aa6d78802c0cec90005208940eb0000fc808c080028308005090067cd014e3ad6b800060802e850030b4806008000439a1fdc805c047a3400121a8c9000726236d400be0800f4301a9d080084bd10000640e5e780020,
  0x8ef7e002220ceb7c00240800f5900170c803608020470037d8802e080431f00083480545ecbcc006008001b102baac801e0800a7f08932880d20c6354009801a4d4004e08002770156f88016080392302076c80f009f75c007e021a50000278f17c005409f50c0064203fc40024080aac90001a4801219707000480801df5002580806c082cc17000198805c062890003c7b2de8001208005cb0c53e48054080493d00585480ee0801c99062250800c0807e2b0082f8845c08000f108001a509180102b2ba4ac4027604a070002c08121e1000a888046080154901b264800201eb38000a081a569000b4c800e080930100e368802a080021d1b50bc803c162e0c00368fb5a000246756380064080003d0455108066084428b000084802608007eb05c5a8803001ee180006224984001008001b719d55c80300fe34c00180823615000624803c04db1400b6,
  0x80289f0d625480180e3fc4001a199da8000408001a508003ad010e91001a0801e6d17776c801c0801e2b0016a480060828eef0002b8801a151184004e086be8009a0801d1b069f548188a3b26c00600804a1d006eb483f6080055d0f90e8806c080e9e7001de0801619767c00121c68f0008429302800a4049dc0005208000c108001c9186b05001e08029a7001c2080200800d790036e08094b4eda800080326c8004208003a9505034802e0f5f28019808083b10010f88200080478700192881260800277038bb4801008000fb080023b081115001e7ca010002a08003df016824807a2e75a800040803db5000c6080244086a80032085557100019c80304e25fc0142080052716b3f08024019fc8002a08004630385148014080244d02741c800c02f804000608002bd9616a880d0022e78001a08058bd0003ec800408001eb024e7c80fe07957000d0080075701851081ca080ce7d00011c81fe,
  0x804ec102a5f88018022658003c43237000100801c8d07c290804e17cd24001a08002235573c0815c0810805004e08804215d32400160802e030019c880cc080384b000fc080547f4778000c02ee00002c0835a770002d88004053be0001e03de0c0038179ca400be080009508041880902e88b802e80a34b8000608000df080015d24e9dd004a159ff800580801bd900994880da3dcc540160d4970c01ee3bab98005e080415900228c80020802ee7029018804813bbf800340800301974df08018080158f01470080744afc98002808128dd000c78806208008dd00326c8118081878d00024c80ec1a3abc000c136a3c0016d168f8003e08057230158b4804e1121e000e808002ef3bc3708158523e2001cc0800b47507bb88032569f84002882049400320800d690cf31081b00e0fb0028c0802fd10599b8803808c14e70000588016,
  0x1dbe40066080247f0785f080dc08000b31cedc8815e0800c2504039481360801525006db08008088bf9f00004080c00800fa30e18c0803408016130029e8801208000df08001150efcf5006643fd5800020537bc00a80803bad00083c8028080187f00831c801469401c002a088605900008880040805beb0006c080360800d8519c5b4801a0800551afb8e0801608018a700b16c813a614b00013e2fa7b401500803f3700301c812415eeec008669c4f000c4080009d080031d0236b900e6080475d000d848048122d740046080299b08c3a0802408026c9000768806e45bfa4001608006bb3d5bd0809008002dd01e7b0808caca1b8013004d08800245c7e10001a40577c000a8d7db8007a062734001690403800a4080335f0016c081d20801db300b82c83f8080008308000e32139dd012021fd240004080ed37000a7480060804f850085c880480800455009df8804e0800fb501095c8038080a6ff0012648132,
  0x813cb5000218800a2ee144006808035e703148c807008002cf00b06480620802a9700338080fa02a21c0026080026bc556c0801c082fab50001c882c608005fbd6c4ec808e6e87a0008008005a7002f208024080033d04c778802e0801b59120444800e0814ca7002b608018043bb000c4080009d08002e305f479007e08002e7006aa480449ee1440046ca06c8002c08000833cf6808034080048b04231880720803079001044807e0801949003348801a8e105c004e0e301800060dac2c00580800509015ad480b60461c000041e1f08004808057a9009ee8841402178000961515cc004e2c893800262fd62c0148080ec7b0002ac8348465984003c080e6ad00110480020800ceb005a508028267780002c459358003622f4ec0042085d9e3000088808a0561dc00b218eac00014043d78000c03e180000608001cd012a94801676ced80026,
  0x1239fc00440805fbd0005bc802a01adb8001c08023030029d0841a0859d250000cc813208015b5019cc881f40801b2f00b9b0800608006fd0333d480a6080003b080004fa4620900260808df5000344801e08079c90002508022080156b0f2ed480480802821001a34813e080018d00a0808032039c34001e035c6000244c8598003604d704004c0814fad00033c805c0802f810013c4807831066400a0083666700030c820034bcf4002e08be71d00003080b6080062b9ba67c803a04cf50000e28f72c0084285314003c01b7cc002e0800b7b0b8d5880a40800f7f0c45b080584cb18001642798f8007e080155f00103c8058080035b01aed481520804fd90383d8803c080285d0016d08022080a52b002d0c80305ca4bc0024080011b0800191220405000208000c7b52700803408000ef0747a8800819287801ae08000a3b8b7bc840e09540f900003080184f7b20000208009d93c73cc805e5dada0008c,
  0x2d2e4015c080d20d00046c801018119400060800d0f014118802a08003710063b4800608009f501ad488042085174f0000fc80140d7804006007bafc0054b983fc00b22c4ff00006b3e8fc02d208009c7003d4081b60800f5b00307c8034279cb4003e0800e271bcd90803c029be800460800a13001e0c80380809eb3008bb4803c08000b504831c80480800859237724800a0800043080017b1591e10032031d4403b80801733006684801411e6fc00580802e9d021e1c801809d451d00000c80ba056e50000c2efdb8006216c40c018608043a5000488819c080038b0e997080380815265000100807c807ee8000c08000b30800617022351001e820044001ed42f98007e0800cc700e2a4800808023ef0040fc802a08001af2c31e8807c08062d700ac208008103db0004808051f7026f8080a00800ab501e9c0800e0800dc90d1d34806402c1240018080341b000d14804e08012710044708126,
  0x8003290961e082880401700042080202d16b564803c080094310b3fc8080526e2c0066bc93680018839888000430537000a808000c16219c08014080004f1b37588036080fa9700040c807c397d0400ba0801835093840800e557a64001e080027702d4188052080035911ac9c810402ab840018055f5400060db100001cbaece80032cbebf400220840a2d000060802a080118d42c03c81580800c61049b7c8016080010d24aef0805408241310000a880262a4d2c00a8107fd40040056a3c020408f4c1b00003c854e081b79f00023880040801223087480802408001a301de68803e05fb7c0082860358002c0808eeb001160801208060e900208c8046b10270001e080036d05d6cc805a43c8c0003201f3cc0028080727700081c801a08001df08006c500b2b9005a0c1b645000004803408007510b8f74800e083eba3000220801c02eff8004408005bf4796e0805a,
  0x801e490758508004ca003800920810f07000104808a061f70000402fb3800620412e40082080a00d00d7a080e601ad74004e09ddfd7000008806408023e300183080180a380000380f9490000a54471c000209e408007008002b30098e8801e02f85c00120800cb354e2c8805a08009eb00d674802c05a91c000a083c7db00004880c80621f801b60a63b4038208005810159788188d1b288015c080097102edb080b8172fe000120478bc001e8bc08000140800355006218801c081e2090010e0802a029b74007a0800517d10278806410a0d000b008000e35306b080f008005db297430803a08001c91630d4800c0802e190008ac802c0800ffb0156ac803a08014450032b8808c080071392eae08016049efc00f00aa683900000c801409072d900004c806c093340f00001c807e0800aab2820b8807e0800c8905a1ac801c048bdc00ce08876803f4,
  0xb53b3c00201b4a84004c01dd840150080bdeb0091ec80aa1be398002e080100f00dfd4802c03ffbc001e0802a55000e98803c080f763000110836008023dd09a6d0800a08006c5050b8c800e02f360001204e764002808159130022ec81e8081212500137c80880800e2f001854804a08022030080c8802e05ca84005a08eaf2500001880383e5eb8039c080314502708080c408004eb009c18804e08000e9034f74802a0802197003048809008006df004ab8800808013d500777880460800b893c213c802a67a148000e0c1dfdf00000480a20805b2b000a28801c509d60000608002f502f394801808021c1002ba4800608002690b7af88024080037764df7080660802db500216c80020810fb5001600800a14f10c001a11d20800d0196e18005c2656600054031ca804e606bc8401da151c28001208072b300184c8028080008b0949448036080229f0016c88006080091d002184806e,
  0x1d7e7c001a0800233080030502624900460aba5c008008002e71b29148006080ff7f00119080c40804ffd001ea880c25133ac018a14a63000ce0800161032aac80dc627d2c02fc0823d77000704808a02e09000a2082e66f0000ec801c4eb40c001255c89000ba0ab00c00ae08010af4d3d0080140a1cfa7000008801008014e3039d98804a07a41401502d191c001c02c28c00020816f610011d880220bdf8400362dc348000c080025f0b71808018a06e3000a208000fb023dfc801e08000c501e0f0806262b784000c080049d2ff8b4802a082a09500026080e899351003ba0365dc01bc8aa164025e07b558000208030bf001b1c8066432ef80060bb8bd80016080dcdf004ca48044080ddbf000994805a080036d03c49080600800515698b9080122b7cec001c12465c000c0800d0f03d74c80a808001bb00e7cc80322448980082,
  0x1fcb0001e05994c00320290b001020800d871a43ac82d0042eb400700800949008d3c8012080a0e500214880180806dc30032e88032083071b00005c803c080eb8500074c805e049140003e08007db1274ec80168dc43800c0a47c18031a3d189c008208000df080016705fd6101c222a6c4012808003fb00b984806a08000ad01a0b880260213bc00a208005d10049e8806c3aa150002e080009501c224812859b12c003408001c9080028d00f2f5004e0800359007da080082aa430000a07269c0056080166d3026b080120824acf00028c806c02173c000c41213c008203e20800987c1f08027408001f3080023305a661005a08012fd2474c4825808000bf4863b481e8083990d00017c801e02887000160800ceb011a3c80920800d8506f0a0804608013671d5adc803e0c1fe8002206dee400f608009a900aa28818008019511f7b9880080d5e7800120800043080040f0922fd001c,
  0x8044a503cc7c809c0629e4000a43341000180879ded000060800608007270c4b6c800c0801c4b09fa44805c0897bd100003481540804ce10393cc80540c881400422b1550001808000b50423c080180806a670095d0806c081de550000788066c4305c00126afd880116131c5400ae08001cd080037302464100ee080009d0239c4810e0813cdf00106880e608107cb001b9481d89d5ccc00120594480086d9bcac001e029620003a08006533efe8c804808239390008f4806ebe058000067a6d7c00700820d710002c480381560d4003408001c107f5e4803e07784000a61000191069abc81500b4cb40026094e88008a0801a050aa01480641fd48400780828840066058dd001a01b39d002040808d79000bc880300b4642700000880d0080013701cdb8810e08a84e700003c8066080120d18cfc080142f78d80042433abc0006080690100f9e8801c,
  0x8000c103db5880220802abb000624800e0801e2500635881b4d08990001a080b2fd003994804808021dd000fd480a808004b10037b480040800bfb0045b480500803c430003bc80820800ac11200f0802401e6180044080103900bd208036080004908001510f59bd03d203007000700801d63003150832622b40c00546e07c4002a0801d21000a888004082960b000060802a080013702646c8012030d98000c080151f00dc50802c43a4e8001c0800fa100a2c080500800d814c1060802408005775c77d880640800f9500531080ec08107290047d8804603df740132080042d003a988002081fccd000a34802498cb6c001e08001393863c080220801fff0c813c80143bd284003a14f82000962c3ea40030106374003601d7d8002a08002dd018cb480e0082258900052481a408087c50095bc80ae080187f00125081680844ff90003e081140dd0a80220028d58002008006530023a880123c15c400fc,
  0x17f0d8012c01d840005e10983c0002023500001e08001670eee44808e080dccf00784880d802d0a8013208223870001148086080026b355678800c045010002808000df03552080120800737c9ea24824e40ca20002a080021d229d54805e041130021c0dacb801d40805fe7006ed080aa05aa040046036ed0003043aa30012c0801675061e18800802a2f800180800bdd244e58803091eda80054080635f0258d0800401bf7800380874aa7000088804e0350ec001008040f70003e48074080bfcf000af480100801b2306587481b25e6b100006042bbc008e080028d00577880781e3b5800326d8eec0042108410018a037c8c02a8c7f72401fe3a3ab000fa08000a70980f48066084c6c70001508038d143e000340800a61545328803c0800923029580801e212cac000c0800b930015fc800e081cb250011f0800c,
  0x8053830031a4807801bd2c000c09070ad00003c806608189f500271880a8080033504f2188174080009530e550815219b7340166080157f0bad80825241f91c00800832ac001e080072700ece0803660707c0024083de290001f48016080163d0b5bc0802008000bf320f8081a8cc75300042a5453c0032465368004e0880f3f0000448048052f7c007e09ede0003606dcb4001c098056900000c8038080049308005d100343500480800071537d8480660706d00024081929b000b0880165f3bec004a1e4328001c022e9000020e2e2c00125e38f8007032ad08011c01f57001d2083c64003c073af40140082ebd10000948060029b94004e5c34e8005408003e50676d082d00800241042ad0802e0a083c000e080cee70031a88064081531d0016b0806c076818001208001cd02b614807208026d5005790805a03bb740002,
  0x80015b2d69548038080683900041c80220b96a0011c08009eb23b5c8824a11a71403a2080138703a0b08192082925d0001a480440800d2d00bc8c8006080094d070f488024080326b005690803cc47bd800660800c31002edc80300800985235a8c805408f750b000034807208003f503082080a60573cc000e01d018006a6e028c000826bbd4001c080017f16f9a4803c0802c3903260480022b5220003408a56bb00001880863c9ea4001e3b81300220c8da500014080ceb7000e988016771054004e080003b046b0080560726ac02580c7744022830f82c02ca480040002e2030dc011c3d001c005e08000b5323a90802a18e91c0012080280d006f78809604089c001a2682c8003a569a6c001408003f13d6444803023bcfc001c056ab4003c08005950af0bc805076b19c001608000351dbaa08008080e593002290800a,
  0x800c252394e8808413f5e0000c08007bb008f188046111e04000808023dd001954817a080183b019ca883e2215454001208008bd1017f0800605fa24002408003fb3926c48042981318000e096995100002c80240800805008cb480720824faf000d3080820e58fc00240a39bc00020611e000c0097c79700002080240d1a38003a08c9029000024806608016ed0081d88072080010101b894845e0802d1f00c29880340a8a500036080a993004b84804a186ef000524abe54003608001af02f040800608000d3073fd4c02c08008e16c206c8126b041d00208080011b896580805a0999b6500000c802408017e900c0b4809208005fb02e2e080060943ee5000014802805490c0002962000004cd47a68005c080467f013f10800c908c98000c08000ef062a80805e0823a2f00095480020835dad000640803601aa4c00040800e21031dac801808009d93c25748006034890001e,
  0x800ac10a3c6881620ecd0c00480942ff900000c80140392a4004608009c753e38080900801f39040b608018080016f0800175039451002a16d7b4000e0874e97000040804832c3f0000a1be4b4002a0b53680020080a3b700122880a808342550008f8809c0d1e000004080025900e4a8803e025a7401960537f0002a518634001a08001cd0274b8802a29a734003008276bf00022480280801ca301380c803c080055d06b934830e03f7f0016c2d49680392080009708000c53baf45000408020470082a4805052216c0016080001f09daa080600767a0002c082075300050880720809809009104801e0804243016108805e089b09f000054805608007b50050c0800a0315e4001a0807c6901283881b60800dcd035bcc80060800599d9f000800a073a1c005608014bd002cc080101ec4e0001208085090003b48018080785300d80c802a0800061038d4880f6080045501a5a480de089a8410000908134,
  0x58700001a808002a120685080680800c5b3b7b20800608024cb007244801c0589740008dd82a400340800709016dc4802a0804fbb02523080600804e0503aa7080020813ddb000494806402c58c006e02eb98001c03b97000024d95b400b4292e74003a5a3cf0015e1921ac02f2080894d000210833c08007ed1657f880026610cc000408011a500ef7c80560801a0301b680801208001912e15b4808811f93401820801c27002078804c080038b18b550801e041ba400c2081707b0000b0801c08005511d3e98808c455120002e08017ff00143480d20801d4b013e6080204eb0600022080051b05d57c802412168c001405477c00120caa3800240803509087d40800a6118440044b6a5140024080139f03424480520801f4900c46880aa080040900691480a208253670001a080b2496f740020080f4bd0039ac82ce970c2000fe107ecc032e,
  0x8053800360818a910018cc80e6080017500b24080de0859b2500013480820802975000c0081820801d3f0016e4804e08002ab0337a08082080580d0019a4814c5a268401f608028070584b881e20800101036d0480a8086341f00011c804c5ee1a400240b247c00300800407365874804e0802ccb000ac8806608059db0008dc806601e5d0000e15b98c011a021200000a09a2cc003c2ac2f40008386c2c00d2080a2890013408082896f94007a021f980066080445100041c8168053aa4008ea316d0008a9b2bcc023c080008b021efc817208001c1031c2080060658ec0014485954001c080074f002a8480320802f2902c4108022080690100321c8020040bc4004602a9c0001808121a5000210802a08029ed00288c80182edf1c001208000df08004930195d9000c5cf790015e099348700001c82ec04bfcc0050128444001c080096b007a1c8032,
  0x82a8800440800239009970802a0818bad0023cc800a08910f10000a8804408022e5000a008046080124119637480c608000591a06e8802c080fc790046d0801e080a5c10003c48016026c88001e08006b900357c80260801a870020e08030080341900154080b4083064d000118801208003e50bc80c8006080003b129668800608cbf4000408000c502b0ec80240800737068e5c801e04c590000c08069b300049880300802e390017e8804403c3b000c46a954801946b6060001608025f7000dd4801201e99000560892a7100005c8274080546b00c7d4840803f0cc00a40545a4000ccdd7dc0022083b12b0000488024080013d02b980800e575e1c0006080f7bb000d4880660c14240124080dbc700057c80082d62ec00be08267490001f88020136dc80040,
]

theorem S0 : RSFrame.seg 52999771000000 52999771997632 0x410400000110500114104114101105515550055551545114145154155105555555515551545554144545555505451455514555515544105155551505545554554155145115555554555555555555555554545555555555555555515555555545554555555555545555555155154555555555555555155555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999770991808 0x0 D0 7539 = true := by decide +kernel

theorem F : RSFrame.finOK 52999771000000 52999772000000 52999771997632 0x410400000110500114104114101105515550055551545114145154155105555555515551545554144545555505451455514555515544105155551505545554554155145115555554555555555555555554545555555555555555515555555545554555555555545555555155154555555555555555155555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999771 * 1000000 ≤ n → n < 52999772 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999771000000 52999770991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999771 <= b) (hhi : b < 52999772) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999771 52999772 RSData.cov b hb hlo hhi
