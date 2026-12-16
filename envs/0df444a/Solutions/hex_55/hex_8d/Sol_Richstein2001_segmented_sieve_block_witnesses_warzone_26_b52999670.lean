-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999670
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:19.76495+00:00
-- url     : https://prove2.me/submissions/cadb5c41-25e4-4834-998f-03f6b548185f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999670. Every even n in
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
  0x520e40016101ca000440801ecb0052588028080047f00ef88801e37eeac009e0a11fbd00001080040826861000b588078482328000c0803a630249c08062082be1900038c801008014d5115d048318080b3c5000654805408001994e5e7480e028af540054080f8e700223480280803e810167dc826408073bd0027848270080143b067fec8020080064d11d7e4802a080061f005650801c0a2cd800080272a8002e0800e75034584809608004c1016d40802c1180a800360467d4002e08b352100006080500800cb30088008016080065501002c80300800c2f60fbc4803e053638001807e8f8003007ac08008408010a54ce2e080060801a6902cccc8046026ef8001408003b900a0a08058020bb0001a064db400d2080077305f888800623ed6c003008023a700c04c801e0800c11162950802208003f50e1c24801a080013305b078803605a8e4007e080037108005ad0063510018321a601634,
  0x820ee7000408806008379450000d880800809ca3007d9880f60804de1006c4c807c08113330012cc804e03eaa80030300738005009f067f000008802a01e67c004ecc34a800ae03b224005a0815adf000358840c080849100507080d408013df00bf688018478e280168080575f000338802208020b1009fe4801e080003b0c5298800e0801f8501150c801c080028701bfe480e608003a109a17880520263340044080062307673c815c0809f61000fa480100811401000bc48036027d3800de40df9400a803027c00140bc60790000048016080055105a258800c080025f9992408026061e7c005e1284480008082076b0010e880701da7380018b8b2b80020080022d08002a100c2d901c608004ff0159fc845e3053300046081bfef00039c802a33369000bc84f8d80006080abbb00c9bc807e6d7ed0003608032ed0036ac8006a691380040462e5800860800aab0023cc8030,
  0x81abe10003dc800a08023a700148880fe0800bb925451c80840863869000064809a0829e9900009080500246b00010080ac27005910805a08a7afb00003c848208755870001a8802e08032c90079a48026085456b000290803608003ad0253c48058080044914391c803208405950005f0801c82675800200920dcd00002880fa0304bc00a824f384001408002ab08002f5012e8d00420802ba302f678807c6bf55000d808003f101cc2081b60300b400f00ce6c4002ac930c00008450190004e080031d00eefc801208008e9170270806008001b703b4d0809c0804fbb03176880be169824003e080017f08002e3024201002808003712fbfb0805602dfec002408a2d4018026b58c029e0801f4912618081beb93bdc00720800fe905bca08064085a58001e711864000e080854f000d00802a54e75c000403ba6c009208003c7ae36808196080003d044bec80a2258750001208024430528b48012,
  0x80006108000d3115f450008979bbc01c60334e0032c34332802a608516b50000bc810e0807ded0009a080a8081f589000230800a0981fc004e2a912000187cf050007e080139d0014ac805025120c00c40762cc00060b5e000008823a3000660800047080008b13018d005208001f702a480801e4b785400120800053091e60802a0abf84000808014a100e9fc801e1bf580003a1ee28c002004c66c000a080004f049908803605afe4004208000ad15b0588020042f3800120801bd71e4fc4801638f418001e325fa4009e080397902d14080d006426001a00822ccf000160824008000a708001c1118d21016c080010d12e5388122080aa3b000afc812a0801ead039ff0802614b9dc00460fade8007a0e92c400780804445027ff48028080580d02511c800c3cb1840024080007f6709bc800cbd1eb400e410e12c00780fc8dc002c,
  0x80d88f002d088024d2fd90007808005ab026440807c080041903f6488024112200014002e88001e605f564059a08016bd007280802208001cd01824c801e8d3c00001412baf800160dde1400200bd14c0010031b2400020800e4b001928800486f940006c08000d3080017b050d7900120809f7300378c806c961efc00600874ce100015c80ba227bf800080802dc70016d8803cad1e50000a0800577055824802c94d3a400640800175080043f0190a500ec0b36e4007c082f92f00045c841c0804a030019548024080010d08004ff035625004e0800eef095a708034080c12b0006188086199534004c0806f4d000564814c157774007e080045d532330804008000830bc97080f226fc9c00240a0ce4001e030e0800180fec480024c979d000cc08048cd000ec880a004b0a8003605d42c002402004c0006237198000c08000f11406a08012,
  0x8001e7b5149080480801aa7041ee08020080164f00eaa0806a08036ad00099c80022898e800160ad4540006b56530003e105314006a01a88000186861f0002a08001f30085bc8060080003b0be9ec80303a0224002092f66c001608486cb0000908030033630003e051ed4004803cdcc004c080074f00a08c801801c17c000e670f6000c474bc9800420800425007404806620db88005c08000bf08000d30b5c110006080cb290025e4805808015b52d8e748006080352d017a1880120a105ff00000c8006ca9b780098080814300039880ac1e927001f456b628050208082250001ec8024080ecc300030c801408030fb00baa48052113a30001a0802a9700a5ec802e080035b00d080809c08009f7082b188062080729b0025dc800c08011150126ec801c08307ed00009c80021dc270000401b67800920800f1762f584800a6d1eb000aa0800e95060d4c8012,
  0x8017e900097480300800b6f0c12ec802843686c002a38f298002a081177d003b64806008141110004bc802c0800565025dd48042082a7c300008880ac0801a932266e08096027d4400a8b45b8c075c0acee40006080108700132080029c72dc00480800d870017bc801c0800017080028d1b905500620e19d000360803445001a0c800c08078bf0067b480540801edd000ea48066081411f00011880220800d6937af048054bccf4c0066365a60001208045a3000f6c8056578c900100b29e90000809bc00003c080654b0019e88040080042d043fc8800801a4c8000402bbf000380800a7503db8080180689f00054080f65b003a7881c61b5e4402b444e1e4050e04360800020817333002cec801e0f6298000a0846a65000474801819c854001a3e206000640812f170034f8800808011a5013eb88028080028d0800427014089002a0815163000294801e08043390016f8803c,
  0x80064d06df1080166dc9d40020080013301053480760803e2f009408802611065c00226d3218003004d868002a098b24500000c809202f5d0005208008ad020f4c82b408079910029b4808808000e301b24c8192278bb002dc0820bc900046880e01832f8002ecbfba400d808010b1012a5c80b40800e590014dc80082f7f44002431268c00120a72e800601c463800347a7420009e0800fd9017744801008008db1cd8bc803208a57970000208018080107b00ddb0803608000c108004190726f5001604024800240806c9b004bf08062080e22d00172480c008136b10000dc80401269cc00b089fc7400700ae3fc05f0080883d004bf480160809c35000180804a08165290003048006408460001e12aa9c004e06a6d800069082b4000a1d34a800600801ddb048318800ebd1f7c00108298fc002c03d88c006003d0640114,
  0x80175d0a817480623a71700060ae685000587ba320005c080015b08001990579f900d60871d470001148380094564012c047b7c0088085da9100003c803e2e1ab801024c502c00a208008e10053b0807849db60003008000471f5040803a08190850000fc80480811d67000a8c80c2025568000a09b238100000c801808070ff00051c805a0800773c561c08006080080f01e3e4802408012b504fefc8036080a0b700b880809008074dd003720805a028a1c00c808004d5011924802a0803ed7007828808e057c5406020801433026ae881d40386000060080083f22094080d008039af0004e0801a4e2d4c00040813f0700135c803008009d92b18bc80181be6dc00243582840012196d58000c0a1e50000c0801bbf061848803c080055d19e6c080b401eeb80006267444006e03c250002e080028308005a7005a25001412c004002205dac8003808001af08001e70980690024,
  0x7ab00009c01a2d8002a276e24001208056e70002f080245be4e800101b0288002a0806f8500023480bc0800115045fec808408075a7001e3480460803b1b0391c8801e0800841007c4480320800b7b0978e880ee7a67b4001212b1a800540801e71032f408030080023b00ae60802c3aed180054080024b01c820800c0807ead0002f880185b43f8010808005fb255ba880066c047c01de2e32c000ce05af7405e608134bf0003a8802a0809e8100099c80440bb6bd5000004802a1c7e8800161e28ec00420939d80090080188f00841880300800b29091fc8800208289cd00022480a80804639042c5c80364beba800180800be90028b8802e0c49740006082514b0001e0807a0800e27080fa4801c134fac00320800dd51f9cd0807008007f70334b080ba1b318c002a08000a708000f1057af900e60800c4106edd480120ab1c2d000008800c0800e1702c42080340811380012,
  0x10cdb400600b4de4000a08007270067e080483493b0002011f2f0004803280000121168ac0046a274d0009c7339380090082d32300055881680801f4b031338801e08004ff00b574801a08005bf019238809c08006f1152d8080300801da7002360800615a30c000c1aa89c00a2db401800dc08013bb030900826a08004450050dcc0e07796a40130081c62d0000e480ec0801949002c4480722bd530001008009d9013c508054219ac8000608013eb0c5ff480b002c894000c0807e29000db48028025af400200804d1b003704809a080033765c7c0814c080223100bd888064081dfed0001e080020800137035654801208099c7000a28806c0827b830000e0805403731800580800df328de08802a0804b2501146c802a121c20001e080102b001ac48254022e5c002a1218e8007083005800a81f873804f202589c003c064b3c000e,
  0x2d290000a0802627000d4480320800b570392f8800443c05000065b662c0024080090701f55480300800e1d070c2c800e080015d00e4a080280800e71028ef080380539e000f4080017b01f1e88044080014b08001cd1512b1001602e2cc01ce05e3c8001a08001c9ca9f7c821608d358025208039cd00979c800c0a715c000c0802ed30674fc80428f3cb000d203242c01d21611a800540800223017f40801416caa8000c080033b757880803408002ab00af38804459b550000c081543f0028d88064d9ccb0002429ee7800060800cb90c5cdc802408001b1078384803670f8d8002408004fd1e01e0829608002230372ec8028080cac3004734806636d068001a2399d4001e0800be10257d8801c08013692513d0803679a13c024c0800745042fcc830c1f179c004408000e5080028d0101fd0004036c6c003e2c8df8004c08000e3a33b3080321c3d74000c,
  0x800f5302ef1480262e0978001e070f1c009008006076043e480420801e89003818807001fa580008021bd800340800bc3296340807e080045d022404801ebc8b78000e080046901051c8084080010d11d574805e0802f09000af8803211c5040088030e7c00120800095080024101a2b105d01bdf50024e0da14c001602c2c8009208003712215f480040ce3ac000203e248003c0800a99a48d80806a0812247000fb4805c1a828c001608025cf002688805a0802afb00c4bc80b40801f990009fc800e039050011a020b0c00180800f17006c2c804c0800af1133d648086b419b8003c08017b30012508018080142f006f2080101b2ac0001e08002cf92f6348036080265900a338802036bbb80070196a8800a8365268004a01e5ec005a08025d9002660836008004c76ae2e0831816bf70031008000e5080026903cab100120aad10500000c80241bb9dc001a,
  0x8003470121fc8040084cfc005c08000fb745174805408001e70229c480489a6b7c00160258c0002ad3830c001e025ef0001a0800c6d00175c80ae0801d39035da080240800eb90099e880120b528c007e16aba8001208103a300010c80300987aed000014802a023920001c08051f7028fc880d47228000274a03bd8004e01a48400024b6658000c0815233000160804821cb50007606900c000c083b3770000e480e6080010701ed008018547ff0002ed359cc003608001c9adc148800e08016f90018d4802a0802851045d28813010006070273d881380800043080016f078ca9001205fe2c00382a47cc000a080e0e30002a0801a08045530008fc8048095ad4500001c807e01b2e0000c08005d100cb4880580812d730013c880600813ee5000498801e029dfc06320800355b565f88028080003d08007b5068bc9010404baa0003008033a1005d8080364891840028,
  0x810f5b002338803408016970075f0800808001f3080026b022c010028080013301c3b0801e0473ac00420808d79000930800e033f5c002e136ae8005c080446f04844080ac1f915802ae083b35700031c81a414a7b4018640b54800522499240206076ac8008408000b336970080340801fe700199880620806be1003ee480120804d59000790804c0ae8e8000808003fb0c13a8800a8f013c002a08095bd0017a08012080194922bcfc805c08094e70052648040322ee4005a0800a9f1fa9d0800c632bf80050080011b094e58800a2e6d64000c2c54dc008c05383c001c08cfdc0020298b7c00a24018b800d00897945000018804248fa8c00c269b1b0001c0802bf3003d688096080279d043fbc803608003fd838aa082168ef76400c00805cc901cc148086172be8009a01e8dc0408082e5bf0001a480181ec8340008af91440024,
  0x801ab9042a1c800a08000350506e880b414d8d0003c19cf380036083e44d000054800e683810002a2f8c04003008023f30088348052080f605000288801a080023b58460c814e03de48005a080c9401ac0803db5065ffc83720812f910003b8822c32c9400014431a98003408089b30010b0805c08000a7022c28801c02f04000b0080014b09d8e0800a9eccc40032080011b0c2dc880780acd79f0000088064107e50000c0470b80012080ef6b0005ac801808000ef02cdfc803c080166d2765c48002080e73d0004188006069ab4001c0764ac008482f8fc006e08025190731e08012045f9400a602e23007043c2968009a52f98c000604b07800480808405007ab880060801c8b00ac74803c08002cf009f54802c080092b001d0c801257267800360800841004a0c801208030cb03b648800c48ee10005816cc8000264cdf2400de,
  0x8255ef0007ac80280800dfd0020348042080062b253590804a08002510add34802808011470ede948012092b080030029058000603ca74004e087ef0700006080c802f39002a6a427fc00a00816bfb001fa480720814f5300126080260680440016080042500ac38800e065f3c000a024ca80038080c0d7000658801c083eaaf000150802a2f723400440804b59001184805a080065b0a6340800a4de3d4000c085c8fd00018c80120801b7f001830804e22dbd4003c61f1ac015c08001bb1117d4801401c334011a080982f0013d8826208182c90001a480e608047bf00d86880b408000c1080025103511102b0080184d0099f080c0468930005002a0d00022408f0c0030112734004e150090003edcfd8c002e23d1c80006081e241000144801426d14c002407c13c005e08139f10001808062042d0c000c08013190028cc8018226bdc0024,
  0xf742001740e1cf800460801549002e2c80ea080cb030001c880ce080085100503c82f80d44cc004808001cf4e2c7c803e080232704f78080820816cf3002d9c8012083385f000198809c4f54e000140e0438001008000b504bd6880380467a800580802ea50058f8802c08000950548e080ca080440b051f0c8012164538007a04ae24005885ec6c00960829b090003a8801e08428ed00005480503536b4005a0801357001418802e389db4008c045ff4019e08000c10800151028d690198080009568d3c8803408079a3001b0080060800ffb002e14800c49f50c003c08000ef08001e702e285005a080336b001d1080021619a4000a080036d0346f8800802d668004601e654015808039a100083c807c0802ec10035c4807e0801e8f000e2880380d5548001808009c70025288094080007110323083c208004eb00322c81c22bcfa8001c0b5290004404224800940800d792269e0800e,
  0x8002650137e080368b96dc005a0807bc70176008030b120200016081359b001c4480740801c4f02650c801c100020900db84804203ab3000380840f850000a0800a4b8dcc00909154140008080057702d644801c080398b001eb4803602d0a8001808008e1005e6880663aadcc001206c8580146c1de9400049d8444006e08881d100014881ce160cc4032e74979000260803f7900f5ec81ce08aab0f00006880880807ba900d188810e81054c002c1122bc004e889fe80024080031d008ea0803430f4f8001e0801b4f03177c800e14be20006497c3f8000652515c003c08a821d00003c80303604ec00240804b43021ef4803001f5fc001a080015b01e17880280cf5b8000c105bd0005c0801c090386d8800612c97c002208185e1001b7880567d1f8c00ca08008a50f1d88804a0b9b9c006c0e99b4016e,
  0x9abbc100001080960803c0d00082c805a088b1d50000b08028023340004283f7840044080251303ce0c803c08005db00502c80281728cc002a08004690171d88036080514901326c803004eec4005c68c894035a080010703392080ee08008691e864c8036753108002c172040000c080060d05a208804660e3ac01020800097ab35b8830c01c380005a08085cd0011c480541d2254005a0c6e10000208001a30521ec801202acb8001682ee9400240b688c002056072c00120cc1f000b408015c10016a8800c032cb0005a81f91c0024080d1b10002a480060800df31ad8c88040d0e4f80002080048b0044d48016080e6ab000828800803888800760337140054080de3d00432c808c269f0c02f8047c9402cc0803e0f05eb0482620807091006750800e080055d0078c4800c02294c0042083c4910001188066080705700059c80c6,
  0x819b0d0007e0801a080151f0d36e480644c93d4006617c08800624d4c5c00fa04cfe000120f8cac002a0800b9b250968803e08002d707b77c824a0f40c800fe064f8400101e1614000e08874f90000e080340800d87367ae8802608001cf49ab7c80120807b9b004f888012080110503a0b4804208033cb038e6080dc080a29500028880600801cb7005a7880981da15800dc0800313017580803208013f901ffac853e1c3f20001a08062d7003c8c803a228498000c08014bd003660800c955098000612156c003e08001c108002a1051a4100300912e0019e0800071700d6c80d80818e830013548006942368001c1acb500084080092f001c688044138c200058080429d01c6b08050080e97b003f7080180913c63000020803a3b7f9c0030080017500e5748036080034706d620844008020b10008e0802abdff1c0058c447fc001a3f0ab800040800d2b2d91e08098,
  0xd3428001808035b701b9788090d12698000c052080006e07dcbc00169ff978045c0803aa90008408066080417b007d64800c17c10c000202e648004c01dc400002080312d0459c4803a082a0b5000bb8802a367b5400561d1148006a3f0b34019e08001a5080023b01fea9027c084673b000240801e080037101193480626688400034049ab8009208004fd198994801e0802e0101907880482505280024080e129002920803408043e70056b8802c2bb0e0005a08070e50002d4800608003d7006fe08012080e7cd0040dc800c0a7a1c00280abd74007a429020035a081fac90006f480660805fa1007d20803a040f7400320817c59000ed8803401ff20001a04fc6c003401c67400304a70fc003c893364002402cff400080812cf1001484803c0800e87010ae480340be1c4021808009250bfbe482bc0577ec0036,
  0xd88f80006c5bf0c000a08004cd13d5f8804e0806fbf00024c8006080654b002fa080367eed9c0050080c7e10018d48022080103f016410802408021af06f9a8801a0800fad00697c80060800aed07eba8801808052eb000818803c0b08a000c4080047f9736c8807a171f7c01ce0d7eb800720ce224021c080742d00031c804c0324b400fe080813b0001e8811a08000c5028eec80165609b802906d4c3800ca086c2a100021c802a080e3ff001e9080440802eeb01ab58801c080051b32c610800e080040f005cd4801c08167f9002ae4802c0bad8400768835180024038010000c0ca1e8003608ff18d00005480ae0800c5b684b70803632886c003008006a100945c805412fe4c0062519628000608015f7000c74801e49f330000a08001dfade70480360308100006081466b00018c805a2bd670003e080cf790009c4801c08007c90509ac8018027b4c0012,
  0x855a53000044801008033f10073d4801a0800e5d31438080c40805dc10136c880080800d1f0026388016081ba7f000834804428072c001e0803f0b00765880a008005c901ebe880a208022730ef04c83865024d8021a2cd7ec0012080074500489080241050d8003c16f41000620805f27011c44815c3bd1fc01485afd1400d427356c0004088ff95000084804a4800002964b3ac0061180ac00900681f4002a027380004e0804531006e0c8010080f18d0012e480a40debbc002a09628e700002880582633b8001a0802a2f027aac806a0800137020850802a080037117742c800808000f1629c248058080036d01b7d48006080085d2f31f0812008005d507af10801208002936f9b7c8870041c94001808030bf000984800e08003cb0890c0800c2f1ae8001e08003b90ad53480300801949000d4c800c080179f088a54801804e6a400880800209009d44801246b75000200802af104a6f08054,
  0x22f9800ea0863cc50000e4834808020fb061194833608000b5019ff8800e080149901d50c80340823c5f0007448098286c540012080f9710064a0800c080538f000328802e08004bd01bb04806008002c53ac38c800e0806727001d508048080001122e980801c1d33e800c0080008b080021d0d6f3900e00820f050003588012d50be40010080062b004cec800e055f18006c08001b10e245080368538440010080025702081480bc02c8c4015408190bb00014481fe0803cf7002598800e07ba24002a305f08002801e3a8000e080042d88b0ac8006b87fc0001806799000600800d2b0063508012080e7c500096481cc28b6fc026c0ce084006608009893840d0804c0800355052f08801e0800049080024b0d63bd003608012cd000f308018301080006e0f3cbc009c0c572c002e02cf1000b40800b1b198b8880660548c4001a54ce180024606560009c3f9148002a,
  0x83ab7700025880323fdd9c0012080e893001eb0806a08073c101abec80ea999318002aaeafec002a0827a99000180801a0807267006ac4801008060370004a480d838fa5400f252be78006a08003d10157148018080148d3058bc802608005c993b90880545eaea0004008001a300cba080c00800167518e2081fe0802f57000bf4803c0984cc0048115d7c001e080327501eba08084091b369000018803217075c003c0804c570027ac800a0821d8d000af882845dfb2001e008018c7003860806a080059f013fbc8038080095900c88c805a08010873e262881984f428801740800cf771c7d08040080017f20e8f0800e0805209000de4807e084a75500003880041c4f10000c080002f08003130b1fa900b4059d3000500ad4d0006415763800e60800a7b005f8c800a025f0800140800089027b00807c080050300da288068236be80004080015100ed9080020830dd900028c801c06e1e400f6,
  0x12e16c001e080973700d170801a0809581010b2c806a0d0ab800360801fbb04f13480420c6fa80128080013900e03880b4bdc0400198080033500731083d014a930001808001f700f240802ad116540050080f2570021d482800802f29001d4c80200801231039574800c08000b3080023301a0d5001e0800b6f0086c8801808146c50008d88024080064d84a7c080d60804205013f1480423fc3f0008a0801f39000ffc80320800db700252880100800d3d0015a88066043134000815b01400281ba9d400243c1c8c00362f0118002c03a3c002a6083414048c5d580c003608008e1029ad08040080da7b002f708060db10b0005008000652ae990804c0801b91051618801e0809efb0018fc800608013d904f650800208041ab004ce480480321ac001020a42c002a0800b15486a0880024d9e9c000a04d55000180800cbb001320801e3aa16c002a080002908000899fe251003c,
  0x80315d005c5480a808000959ff2a48144205e5c01960800a3905e8a8807a14d334057a080015b012ba08024084e775000078804e08001a52f9e2c800e080095f2e3360802e081d3890001d4800c0802a010010a4800843447400645203d4000c080549d02e11c819a0801073417788800a441204005c023434006a0802bf90247f8800e0812b69001b7c803c0800fa731f34c80460344580056081123900196c805a0801f49030f6880180800ceb0152c88024389290002a0837d4005e08e58d10000608074080395b00057880ee021294003e3ae620000408000530800061036d990042080189d06a824803008008510f27b4803e081d5030001b88364085cbe500027081860a776c01a04cd46401e00ad77c0178068e5c00266740c8000a0d533c000c080051700a44c8014080049d0a53ac8048080032905161480780802867000f448076b64f18003008008ad003c18807e08008050cc7d48030,
  0xbdf70002808000ad047820800e0823f400ca080029314a6f08074050ca8007808004090269f88052080159100a644801228f5f00002080e4e900336480100800f4300150c80a2263bf800d403e5c000be087e523000144802608014a1001108801c08987850000c080200801a3502030080180803623006f5080300803853006bb080101c929001500800a5700b910805608229370000dc826a3458b004c004c11000181b1f800048345f30000e0205ac001208007450107f080a008404650005d0806c45b4d8000c135780001a0c4654000c26fe1c000cc27dac00160245d0001404e56800103a9698003001d328000e0512bc002811c9dc0014080139f00201480760800e09004e4880720806d7b0014f480aaaa32d0004c045768001e080052fa09bb4800e0372e000040284b8006008005ab0077588026,
  0xd069c00900801a2101906c8004080006708004eb02723501b2081b9b900009880344df340001408096a9000218804230765400360837e170002d8800610c21400520801b550314b8800c1cf56000080fac100030a997f0003603bcb4007e08250eb00011884c217489c0028343af4000c08006c50d7d0c803e0811147004460802e081a26f00222c80244c0fec001429abfc006008008ef003a34802808cb05f00003c801e021f48006c03399000ae779fc402360802fe7030a288024151220008a083632300025c802a080150b090518800a379d04005a08004c70141308024b6afa8005008003290cdb68804008000610a4e688018080001f080067f109bd90072080432500d4dc8038082ccb7000184804008009352678c48042080071f013680807e01ccd404ce082b0730007c8803808019491fa018801e8d179c00180ac70c003c8feba40078080e43100055c81da,
  0x8010691b1e78801a0800377127fac804c04914c00680fd18400040807907004dc4805a291240001404ded80036080bbb1000164806a084d0a700004880680801567000d28807e080319906afc48516dadfe0004e07fbec008808006f7961d0480443cd9c4005808001853d361480442126840064080a3e100114c817c095d97900002c804c5ff214003c080282100078c802608007bb301888805808003350dc758800c082e4b100045080082d84800040080a469001500803008630d700012080a212f5f400444d76bc001c08377930004748084085c8c90001bc8048068034009607d86800368139e4003808002f900b49480042478e400c2472370000a080240b0007ec848e31b0400048080013d2b5430806496c28800080800935535ec8806408013bb02d99080600861c390001508012a06f440026381b20000a080044f00e31c800e0a4cb0007e,
  0x800c41001d5880fe0f9dfc00f00c9b913000004842427c3b4001e0874cb70000a8802a080019901e15c800e0532a8008e08023ad0017ac800c1ec7440048071334001e0800241156678800e0401e40070080010d0173f480142a06d4000a081c28f0004b0800806e4e0002e080383300ea3c803274dfe001666e39dc015e081d4e900159881ba0820e8500024c80420802beb00a320804a081c71b00067480065000002d82a16c00a0800f6700c42c80080f7fc4005421577c0012092270005e1c4d840306081e3350000a880920800bc301eb84805808003972688cc813e08000d32d1d888044080201d00f07080420cf964000a19a53800ce031e3400360801a2d013070806008006f109a8d0804e0ad414004cb83a4c015c0800cc7003b648042085ad6300006080022a23bc00b4045bb4019c080aa71002fdc808c080269f0005e4803a08004250c3690806c,
  0xb8dc44005e081cba90002e8803c176640001a0bda14d000004801c1c73dc00123e0df0001e08016db005604800e08013450047488010080286102a468803c08008058fafc0803c080127100e8f8803e083c3c002a08266f90000e8802808003fb0061388018987a68002c0c7160000c080215b03a258803a0805b2b0050ac804e4785d8004814b2180066080015b08d114801a1a31c806b208008ef09d7dc813a047e90005208000ad06318c8048080139d0750fc805c0811c230041fc804208003a90051e080160f9e1c003c08005cb5745b480bac6019800484db188007808000b50800455013e49001e08045f500092480201390c4002a716e88006a08019c7060e64800202dce000120801f5100ca6c800c07b43c001608000e30320b88008080092f049168801c080035513b2d0805c08034a50220e880121c2e7400b20801139060b70811006383002104fd23000dc,
  0x801d75000b8c806031b5e4003c08010510ed344800a2c22a8003803bbb8005e08006fb172e0c804203d1e80074080079d070d50801c29c7180002080020b00c09480e4078f9400d6080021d02574082461ecdd4037e08007130464e881740808f9f00159080120800167022c5c802c38d50c00829025b000c6057954003e0800c83027ab8802a080058f008cec80180800eb10031dc806008215470000f4801808f139300001c800c4b86ec000408007db66285c806c081b7610003b480080801d8902bbec80300239a4001e4a2f7000340803d19000d9880084015e8004008017f50c3408806605c85c005608003df0125c0804e0bf014000c0807a23001054805a08042e3027538800c080014b0644c0800c027d18004e08252130000bc800c69329c00768b8d6802300a9748024c02521005b8094efeb0000208042080143300143c8036080661d007250801e,
  0x3c4f4800285bbca80056080384b0038748034148a34002a08efb00080082aedd00037080ac08012c129890881f208011d1115fbc806e088c480084082e9270003508006080346d01055c80101224b400c608000c101a358806ecbffec003a081378d00034880de0802a250822b4801a065c1800240800c0b00205080061206ec00720826b9900098080720ddf8400105c5e84002608076b50002908012080025f00afb4800c0e083400340804739017a9c80e608064f1000d40801822d270005a08004e1006bd480c408ab5b90000cc81080db5ac004a0800bb90062f0808408004190929d8801e080683b000524803a080a247001f0881380f31680114082ac250001e08026081650100188c811a0803cf70030208328122d90005608ae5f300003480300b81e5700000480160800409003ca8800608006531c157480981c9b140046080003d4140f08042080008308e7ac802a080077301759880f2,
  0x8037ab000eb0801e08005f3053494804002175c00924bb1d000760800529ae708c80a208212a100096080209e5ea00060067be0010628088404080a1ff7100000c80260410c8006637947400d033848400ae02a75000aec0e46c026608020c30057b880122b4b34000c0801945067a148046080033700e7c08020080042d0a5f8080b4085b6ab0001e88006080273708096c8072080013d080015b00dd49000408001c90800355010261004a3394340030080328d0415dc805883c9dc002a080062f005a78802a080586d009bac8024080109103b51480ea1e87a8014c080092b02296081c87246100070080c3170006308012b034fc011053e67c00a608058030037e08024080079d1b454880240800137013fb0803c08005c9003b88804a1031a4031c1712f4000208018371621d8800c0818eb7000f10803c0827c490000e8804608ce08300002480b401bbf40036116c580068,
  0x8073850011a0807a05f26c001e08001250800509017a71008a0ec18c004007c55400ce08000d308001390db081002e0801837153edc80bc3188bc0066080d3210027e080462b1d0c00c80c3993f000004807608004cd096f1880740815a510014308046080227f019854800c875514012208003a108006cd0076e9048a0a6f2a300000c811a080010d011ac0803809853000de04f6e400120a77b00054080151f008a08800a1d7c54002415dd94000c0e802c004e0206e8005c0fa60000c6080250710cf348040080002b06f36c81d408002e30059f480120800a1f076278803c02625000bc080137b002b58800612051400120819d21000fe880102a4ff8000e03fecc003a083f989000618800c08014d533da408080c7ccc000400809283002f4081947c53c8000c0800d8700de80816808009d9174c1080ee0812af900264c809208008ef0040d0801e923864003a0800e1d0e5e008008,
  0xbab04005c54e44400a80987a0f00001c802a557530030c08001cf0c14f880dc04b1e0002672ff94006008034d303304480100804109005f64801208005770f73b08024af63f800726233ac001a08005a72aff1080180801237483f80803c080013d0c4348802e04d25c00720e9a18003204bae4003c080037109b194804c08002ef1d44d4802c78b5b4007e580000298ba60c26808529eb0002d0846207c6bc0098cb7a54007c02ab64001e082f03b000108802a3221340032080025f01dc90800c4c37380024079910005a084428b0000bc800a043a280002034e7c001c4c24a4004a08016190021888096080041931d9448064081b3430000848032080043f006b00803008007093134e0805e06df1400e0651fdc002e0800167173718844a072abc00b00854e1700005c809c080030101dc9c8004080022d25eb4c8020086539300008c803a,
  0x81622300048880180c8558004c08008a51ee10080185c3c10009e443e9c007008017f50026f48044c40ab4002405bcf400642847fc01320f2c2801400e5a4801aa906514007c0e43b4008a08006cd0032b8809815c3f8018010b4e80118036918002009f2680012022cac00220802c9f0027908008080011b00e9c0800a08002e70418d4800e0806817021a10817a0801ec5053e4c820e0cc18000060960dd500000c8054099e4c00685a50cc00069672d000220809da500144c80304d7eac002a09a27802a808061c900645880ee7040f401f2080277300079880f609392df00000c8092080089b0696b880308a1c7800780806b270006f8805e0800e952a48848030586fec00260d54a000640806f65005b0880fe0800c9d0222bc80245971fc0022080283d0083d080b612a8dc011e080014b105888804e,
  0x1a944010602c26801b608000c70b1c6c805c08016750228bc801c0810cd50037a4806e080bcff003500801808012b908455080125162ec00040a5e9c100000c801208002f9027780803e080074f00e5fc805e3b66e8005408028f709b220800214872400360804ab1003b9080720800905002584810608008e9107c4083980807f87000590802204ffa4002a2648280014080bc6f00037080400811213003a508068080a81d00020080460802a97092ab4801a151640002e08044290152ac80cc08003b90069fc8054080274d00140483e408050d500d9a4802614489000280801e2b080640802608002e30527ec8036937028000601bcc400660801d69015cb0803a5a4254020a1e664802f0080151128cc7880100800d4f0a00c88014024e0000220b37b40042043a5800120609fc004a080019108001b1009f81006a08dae3d000054800e253bd00012be5f6400b80a6ea4100000c801a,
  0x800c95001da481f00809feb00054c805c081e60d00008c80120823a5b000238805213581c001e0920b8000e1850d400a61748a0008c0801127002be8805408030e501b0a0800a0802e39008ae4800e080c5db003ef080040256680096082dbe700006c8024a1e374004208c7393000030808c0bc308006a2a588c000806cc340016080013d00f078806601c98c00020411c805be08001390e5fac81d40803bff00befc80d208a3d00012080cdfd000c94800c081ca530004348094080032b01a7fc800804ad8c00100804207000bdc801e08010e7003960807e02100c00080872db5000034802a080007102b0c0801608003fd01040480122fe3b0004e08009ad0334ec800c517a3400720a7a78002403efd0003008049690482d08036209b140044080078b002d64805a22e688001c084a61700003080180362a000600805dad0017a084200800cc7004aa081ee,
  0x80131900b6b880020800061047e6480460bc6880032213f2c006c4a84e4000a08016eb005da883f20b5bf40004080018508005d1019ee5004e0800ed54e58e081749eb18800e4053250001439dbb8000a080ebed003174800805a764005a08020a1044030802a0801ab90daad4834c02f28c004401da940042ad8ee80024080025f0bad30800a42ea6c00ae723d800020084023500014080460803a79000f3c804813110c017c080113900119c80842009e4002e0800a990253c880549c97e00012091aac00ce6064a0014208014e7012b4c80f80803653000bfc807c11604c006c0363e4003e080d70b0039a080160803925026544802c0c05869000004800a0807a7d000678805a0831e5900072c803e0803acd058778803c1fe820005e10e72c00c852d43400880800b51005b2c813a0800755262f3080ee041a6c0080080048b0127b48408,
  0x26706000aa0804285006d8481a208000bf08004a30266b900de0806601000ccc8060084ad6100003c81da08000e90c18a8800e08028f70a316c80540823e570000f4813e4f9688016c05808000864aef640004020d2400060800cf1305ee0804808017b3000e108020082897300095083120afb340018080033503982c802eb99fa000060728ac0008232f7c000608211af00008880040801f670760b0802a08000297aa89480360801b550015f08002080c77f00094c807c08001df360fe480780a4363b00000c8008bb36b4006c080143b000f1482700804db30051ac8328080038f00510c802a158688000602f88c005a0800abd0018d8800e1eddec00403804540036080151102ee90807a81bb640036081dff30001f0802239c23400b608009a90029c08096345f1401c601f7280020bdeb880018080a651004a088004837690017608002231712748028080103f0182ac8006,
  0x897e8003642da4401ba0804a45006888809e2f935401180800bdd684864800c080010d0101948026080021d0ceae8804608000a302a6248006080003b08000d30aa041401808018ad002190801ac9c10c002401e6f400220d2b700012080a8d700101480266f53600040137ee000b00800067080007f1a06810162081500100061481f2082d2bd00005880a80800eed01bd78809008805cd000038801008006b94b34088018080335b000948805a029124006cd475ac0066406d400054100008b1397588374080041bc18d70800a08002d700504c8008068704002246e918001a38c534001c08001af0bfcf4803808033b9025d2c8076080022d0cf0008008023690001c08000430377e88084080045d07b1b080780800b8d02c4c080e608e79350000148138086ecc00f608212b300008880ae25910c012001ee9c003a0c1518001410c3a0008e080010732b6448018080141b022014805a,
  0x8104cb00017080220801eef0019d4803208002dd00bf78802a080069d7a073480121bc95003ca0800ce33fe574804851e1840042dc5078005c01c870018404b6180026246a34000a4039f8003e08000bf080010107c9ad00180caf3c001c0800d8b03e1e480260741f8001e1f4adc007c08004bda97e5c8024080031d10dc048018059304000e1a74f001420800e4b00c684838602c2c0008a04ad44004e09b8f71000010802808017d501e540804201ea740042032898007a08046e500157480d00801ca31bb4e4804e0825d6f000df8816a041ce400d008484c90000548002080003b29f090808a0b3b24002a082d187000118802808040b700a668802cda0680006408000f1095f28804e080183b001584803e08033d30008e080404214a0005408109db00013882f652583c029208000b50e79a8804808066d1000348806262cdbc0004080015d00f09c8002,
  0x81be5d0004a880be0804b250004a4806e79bd10015a08195a100024c80620800269084bd8802808000b354f1f8832604f06c01260801a3f00de1082040d7f18011a0800b1b236c0c800431a70c00240b34fc000e0667e800062deb64003401eeac0006080120d0491b8801a080949f00e9b480ba0222e000340806139003558809c083bfff00030080980800ceb0016d08138082db8900062080280812c01000c90801e02283c005a1f3020008ab2616400685495b4028008226df00006c809277a088004006b8980036080023b1ae2848014081dca50000ac82620812c710000c0800ca23708000e7cf954006c3aa99c00ee22936800203d65880010080116f00ca388056d032140054039d7c004c081328300042c801216ddd8003c0363f0005a08000650c5d54808aa9ef480110080122b00c17880a60aad9c02c6,
  0x8007f706bc40800208002953d648c808805d174001208063eb0002b88014085fa1f00016080700800061056b80811c081e0e9000aa8865805e488000c0801d23003480805a0800c77007a1c802624cc800046dcddb4006e080107b01b7788034a040100110080135d01e830804608003290c492c801202f3a0006e02121400280804fd9000474808c0800c9500d624800c0a1f6c00060fec3800060800cb50011a4807e0800c9d004790801c080058f02fe98802448fc30002608ae22d0000948088080064d002c948174080089f92f43c83ea3463c802f4080531d0011108002039fbc00286e59ec002008000ad025d5c8006080d721001190801808001250d11e0800a074364002a4ab5d8001a03f8a40030080021d05dc1c8054548dc40024135ddc001e053a3800602c8dd80010066468003244d55400160bef08002a080064905ee548086,
  0x8103e500301482527239e80028080b213000318803c0800e950020408038120290001860106000160800d0f00adac80180484740006080015d08004c101e079001e15b8140264080263f007af483c2080c91700013080301ef25000581def20000868c0f0005a080008924f3048018087f80b0000f480280ab648f00000c80480804a390004bc80725bce48003808eb66f000038803a3acb3c0062ab374000d2080a49b0011e480be08006490079e0815202639c01b4080847700174c802611ec8800240800095040a00800a0800869973f14800c706b9c005a037e600086050dc4018a080015d018f00824808195a300017081980805e07018c40804e0800da3098bdc8018090fac006a08008ad0851a08020080159103cfa0804614f334001e0801a110712c88048081208b0002e88042080006d080042d0cc51d00b610d21800468ffbec000c1dc54400324259300028,
  0x8031ed000a0c82260e2dd0039208320e90006d4802e0801da5030c90800204d42c00647e10bc000c080b2b700156c801e080016100ae90804208956b70000248018070254004408040b1000b2c800a8ad68000200800cb3123c40800c2b1b18009a0800b571539cc804a0800f0d181520802ab58fdc000a0800a8b00c7988072089145f000024805008005c9008f2c80480802d1d0188e4807008425e100020480080829f65000334800a08029c300ea6080300802221002e808054193a5801b6080610900b3c4821c0800f4d017b74800e1286780040038b680006080028703312c8026019e4000120800377006b6c803c079a54001e080744100da98801e080364d00184c81fe0225b002761f895c009008182890001dc80a0080033d009264801a080011908001750dfd91019e0801615000df4801c0802fdd027c0c802a173aa8003c08005bf14f070806201ea2400340800d4f33faec80600805df1000b04802c,
  0x8000b509443c80120800b1500318882581c5ae8001c08006d303d17080b015c1f000460be6bc00aa0c4e100004080048101aaa8800c0807f3d0183308020136270000a08017d500303c8006300ab0009808171610028008028080078d029a90806c2e5138007e08008e900528c80ec080e96300067c80220687c00080207ac0009408007b5010ab880d408000830227b0805804e0c001bc080017f010b18808c197e3000220801147520c14812e01cd9000de120eb403be08000f108001a3077089006c08000710bfa0080e0080010f0800223048f4100343deb88000e080efe90004e4800602e9700028b8aee001080800fb303abf08014080399b00045880360800883034474801c0801a4d0b41a480c808082b100420480360a7e5800b408007ed00806080049dd1480032081d6bf0002848010032a0c007208003d70cf630800670f34400e6051988003c0532600252,
  0x80033501da7880600800a9925e5e8806e080a8c1006dcc800408046d301d8d48050082b37300010c80060704780064292560001e52689c01e20836d010000a082822a1fc401900804121000eac801e1abec000660800e871277dc80140800515063134806c858e6c030a387de0003c01abf800121f8f6c002a1a7b1000e6080a7e300035c803c080476f0011bc800a082d7c70007f88008a1ab48009008001b7052088800cbec9100046106be40008521e7c00580c948c008c08000830634ac81fccdd6ac01a070874c001c08011a1089d54805608020c300e3b0807e34b85c0004152544005a0802e0102fd1880204c466800160800e170bde64800608070bb003d2080609284a0002c0808d2900bc08802a080ed11000c1c8018dacd8c03ca08d1131000090808c5b3b0800360810d2d0007fc8022080dfc3000cd88096d60ee40140,
  0x80040901c4bc81ba560a300384246f4803020aa38c013e08014210192f8800a0801159056acc801408077a700097480120805945004918801665976c002c08030fb001db48004080266900372c8056080052fd63f7080301254b00094a1ca480030080033b070db88018080164f003fd8802a295d6400420800665003de080960811081004614800210855000761386840014081275b000c1c8102a5e5b8007208001df3d477482800804067028d0480240ab370500000c804208032f3074598801405bd00001008003d1b7cd20802008002dd0051a0801ec8c4ec00160801e2500bc588044b3b9d000be0800b51008064803c0801f8500aac4826c5514d401d2081780d000cc080d4080008908002a116cfd9005e29abc40042080d0c1000528806214552c010e0801de1003a5880340800ac10082508012023ea4000c080f2770001a4808c02d49c00ac082b85300036c809208001cd8bcc408004,
  0x80026b20655c801e086a7cb0000788002081c26700097c802a0806929005fe081200802a2f017960802875d3b000200864d990000708006080096b00a1cc8052bbe120002408000fb080016f08cad90108070f38001e08009fd028ecc800208001f32000d8802e080003b058fd480080857c8b000044801010a8a4002c1e0544001613fa88003008042cb0107b8802a0801693031ca4819441df8c045c08aae9900006483f008407b1000454801e213f88003c080238f000fd08078082752f0001a080460800a1f0034748018c0fdbc000c0802e1f022d4c801808002094f32848002080119b06f478803408243b300033080060972ac900000c8032ccd9000024080a43b006cf8802e0803383000654800808058ab00ff7c8040a3c6ec001e082dde500093080420800685028fd480a4081c4bd00010c800608384800fa96293400240806c730115d4801a080201b04a6c8801608000b508003f10243b5002408001010af65c804201bcf00056,
  0x800595003afc805a110030003478256800500260a8000ac65d24008a080004f356a6080b60829afd0002a4840c08396a300054c81440bb07401340800125242b9c8028080a603001e3c805408010a3004e24800608004cf31d9b880080ea848003402ed1000140803ba702d48880900800d55001328801216bd3c000a0c2190000807a260006608008bd1b9bb4801e5b91f8000c080026900bec080580800a3100a0b082d808782001985431d0018c0ea54801c632e5fc005c081636d000104804e08008a508cbd88010145128003c084e1af000060815008000b5306d8080c0493500004e080380b058494803edc2c080016451f7400260800fef0092f0800a28f23c003e0802983012ce0803a223be400062866e0003810439000180804e4f0004c080360844c290000c480a60800de500a2d884880a02f7f00000882fa08f44cb0000148028,
  0x800c77342708826c080955d00031082ec037ed801620800b5d04e24c813e0260b8008c080125f019b808034027f18002607f024005a080026b08003f500ec99004e08009f50316dc801c01ef9c003c0810c03003144800c08013f9145f8c80625977900046082d8e900005480ce0600e8001e01d884001e02243000d0080098f001dd0802018f8b00060695e10003001f99000520589bc015c08012cd000cb4818c0800443019fec83a224298800b40fecd000060800abd4147a480e40800fad34e2dc800e03184000ba38312c0018080136d031c4c8034080015b02fdcc80501d64dc001007a1fc002c06b2840036080002b08002a54b2ef10084028c580012c7c69c006a081c529000ed0800808006076bb2e0820a080035b00462480c40804d290252248002723100004c080030502a6d880c8b66708000a0fdbb40168081a8f700192c8098,
  0x80097700f924800e08014bd008d28804c078b4000085eac5000240b3d08b00000880240801471003160801c0ab0a8010a38e96c00a006b4e401e60800bf5007ff88020170cf8000c080020b08003a9022f310042025684003a15130800b408003df009270803c05d2b80024bdac50004a080089b01db04802208008cb007758806e0860eb700029c80960804f6d004f308048081980b0001a08024086a0550001b88478080d289000b58803208143cb00119c809608128d700029880180827bb30000688006cdf3c40004080671f001f448036082aa810000a8801a01e02c000c080bd8b009fec801c06d6bc003208019db00d600800a080786d00174c80a4085896f00004c806a080288109057080480801a05006cc08068080b5af000590810008006ad1bec7080080801e4d0008e08082125f04001e3205e0000209d1449000014803008229c70000a480060800b9b008b3080360e55dc000a0996f00054,
  0x81db57001478800463b520003c0802897000588800807b628009408000bf0267f080680da5a0003608001a50afa74806a08774fd000060804a2e3b94005208001a3008958803603876c009626c07000124a35d400260800a31892f60802824cb1000260801f9100e1a4802a080003d0617b0809a3140dc004a030998004208002d764e49480e4866b34023a08005ad0ede08804c195db00036080132d05cb14800c08003fd264dec81440804ac5000f0c804808285bf00021c821c08013df01c9bc808417ebb4013447cffc00040249e40062047380012c08002cf00ab88801c080089f014af08026080040f3a0a6c8084080139d17e27480300cb68c000404410c003c0902dff000024801a3ec69800401da8e800020801bd70dc28c8004083ddb70001ec80241f91ac000808016e104fcb480be08fe707000018812016ed3805ae08021fb124d5c804c,
  0x8000fb00ef58806008336d300034880200dd3f8031c081ccd5001380851008003731e83a08008134bf00046084319b000204800608043a901f2a8807a080024ba124e480ea08e57dd000010800408021c700b0e8800c0800e8f042630814a04428c001e08000172f2b00800c1a3b380020076448003c130df0002e08009e3002db48014095916f000014801814b06c00580801093001e54800201aea8001e174fc4006a04e228007a085bcd500002c804208003fb010ac0802a67082c008405a45401fe080944b00155881420801471000e948248080009502a8a480ae08004550e772881727a7fcc0008080e017000514800a08049e50040b080622cdab4001684eb8000a812009000561d94d4000608002e7039008804871e2080034080d1e3000d80825e087f7ff00003c80a4080121f0015ac804008030710a785c803c05dbdc027835375c02640803cf10049548012,
  0x26228048009c4e8000a08024a1011064804808001d3080020903d17d006c0800af101ddfc801e1f74f000b01ff610006608017cb10660c8012080012508001a50690e1000c057e680064beed80004449c8b8002e0b6694007e08009f537e4208078a3a610001e0800c7301ece48012718a100066080011903a4948030079efc009c0803e5700342c80e408001010698948008080094d0bd2a4800c9acdcc009c204a1c001003171c00060800d3f1412e881702c093804f608383530000cc8054083c79f0000848030083db2900065480025cfd40006c08219e30000c880ae80d3dc001c15222c00020803e1100ea50800a0803daf00ba0c8018aa7b0400200800e6b00373c800a9b6658002c08c920001c074208006608015650106ec8012ddf5f8001a01a9ec00280830e410001448020080568901ed348018961844001c0803feb00048c802a,
  0xb7fa8002a0807e91003d2c810208095ad005ee0816e080217d00135c800e02f2e800280825fd90007c8800e400b4400060239f000480800089080050903b42100360804717040fcc8030080a3f10041a480d2414070003408003050091f8801a08048f7007c9c80700800aab0095ac802618e318000c0f6890000c080019108001bb11e349003004ea58007e0605fc009015a48402fe080009703f3c0826608009f50cfcac801c08000bf0800107063f9d000c08012470013a48012112b00003208006231394bc80e4083fca100021480fa19b1e001c808002bd02949080740801db7000b68801e2062b4003035b694002823c7840002100001f21fb3880302753c80100032fb8003008002e32fb0c880de03abb400500800d69072afc80100800db72b78d48008080025900b86c80b80a9bcb700000c809201a308016ecb7644001c03006c006e2eacd8002a0745dc00f6,
  0x185aa8003c8201a000067237740318080202d0a53e481ca0801145175570800408000b5027a68801208017f5080604802a0811c3f0039f0806c0e26c8002010ccb8005e08021b5085644806e0801c550c2e608034080016f017fe8801413295000ea08593c002414088400b8342a14004a080e7890013f0802a08002e705bdec803c8db51c01020e91e0026e0808015004434816a080ef4d00187080c047bc30002e04c73400081e539c00101a9094004a0f149001744b8b880030080b1d30007d88024080110b1694c08054036e38000a021864002408092c300039c80800bf0e09000004802e12f420007e0802b13004cec802408000fb388b3c800e08000b5020980809c080010d0800199113c090054c16120000a06bd84001e08005cb15b91080420806c35001b6c808c2362ac0262045ab00252081113500144c8018096a0a700002480d2,
  0x9827800181c6ca8001c0a44c000a808006bb04113080aa08034d3042c0485980408e40020250a24001608004e100dc80801204193400249dbc54006001a04c003008106730016ec8048043e9c001a08016e1003610801808000df01b4008036023bc40064080a0790007d4805a08003470367f8800e0800c5b060074804c96d98c0086083c5bd0000b8806a080650b000eac803c08002391215cc801809c654d00000c8006362850005a0800233080047f01adb5003208001b1ce68b880a0208f98000e172bdc011401dfa4008224783001a607f3b4002a0808da70029b082ce376be40050080916700337c80400802bbd000d8c804e039ca8001a08000c506cbbc803c0814dcb0002cc814208252b9000078803208137f50006f480dc01b51c0014084d80d00017c804607d208003208000fb0123f480180935c0b00003480120800d2b01c880802808006f7187a10800c,
  0x2265e4008c0a0874000408019a300540c80360802d9d03ac98803c0803c35001530806608002a5036e4c80860314a800dc080057700a56080480806b230002d0800c0d6638002608e6ed9000014800a33b8c80012044f64002c0b9e8401540636fc019a058c400474b0bfe8029e08016d9001ecc8026080017b022ab080820a161c002c04606c001e0809c23000428805a084c1c300043c8018083ed7f00004c800c0802f570110e4802209c62cd000018804e080006d02f3ac80420234a8003e080337f00e27c80041363140026080098f0ae8388094080033b8adfe0803c214ff800021150c4002e08052bb02bba880681cb45800120c81a4002a34994000a8080060d0a429080541c1668005808000e50181f8804e083233b000834801e033cc000c60800c110e193c80140800c770a360c807229ce88001c081ad170000f0808a03c054019a,
  0x8023330c03e0806ababcdc002a0805c6f00313880142c58d0000a0800cfb45dcec805c08c24710000448030dd145400821408200020080094955bb2080b22281d40020074a94003c116a0402445385fc001a09cbb9300000880060800ef9025c1c802e10000130800017a77f610102080102b001ca48344b001f4007808214550001fc80642ed73c0092036538000a0800fbb0056f4805a616890003008be0e50000308002080002b0eb0dc8058081f29b00050480ec082c77300009481d27427a0001408001d3262e88808208fdfe100003c801208005db0dfb9080060801bf703a1ac800808034f1089a34802e0830deb00082880200800dc903540880480804d41001d0880165b74cc00386e873c001e080001195eed0804608191cb00030c80da080a4e10077508040039ab002240803f790008988210c490880282080013dc8512c805408121d9002f9c8078084abed00019c800a084e9770000a880d2,
  0x35904005c598ef4001c0827b7b0005c4807208011c341b6e0805608e708300001c8018085b1c90000d480ee080044f859008825a0800511024bfc81540815b230000fc802608005cf015a4080ac0800347059c8880e401c3e0002a072b7c0026080003d100004f259901001c080092502f0b8802a08002330077c482601efcf400a609d2e83000018801408023bf0316c0803c74e688002808028d5000c4880140800ac1019d90803a05f8a40062515a6800660ca0f40012082cc0300011880ae02668c0004082706d000504801808010f10da1548012080068355b4508020024110002e01a4240056957e98014e08057a100159c802a0804bad00205884500806ca10017b8832a08001b108006c500aced001407906c004e0800c4107888080760609b4006eb8602800340805aa100bbb0801e0819ab10002648008051784006c08040a90188148006282460004c08019ab1abf0880261d96fc00ae,
  0x80018d01b44080460800067068ed4800c1db05c00480807883001adc802408004c71f3f74807a08039a70016108256081001b0011948008055fcc0004080010108003df0219cd003c08003f5074ba481d408001856cbc0480c8080086900bb9481ae85db80000872bed000960801a89005374804608003a91221a8808c08026350019608022c19d34002608047710032f08058080015100c5a0806e152234004c0801acf003b9480740800f7f00445c80180801567003814806c080024b006634800a0800b1b00325880807117b800c6229e140016080010f024810800ec70db40036080cbd7000bf880460801d87047a84806e08003771117c081e608015c1000a7c84b4080108701c6148006079b00000808007130033108042d019bc0028c24ec4000e0800305006200801c08003fddb2388800e01b79400d004e72c00320804111003068802804c4b80050080969d00137880120801d0900501480360801183007fb8809a,
  0x39904000a0800b4701a388806e0804b3b02a724801e0802a73002350803604901c001c0787d40026080014babfe00803a46002c005608008db0166a0801e5b4a5c00063015380084080a03f0002b0801e01ccf401720801ef7000b1082b20800a1f0116048362209fa8002a0800989035e6c80040242940024081b77b000564804e0835e1b0002888074086660002e2002ec001e0801b9d091de88020111298000a08017cb267d74801a0801549231500800a08006fd00474c8020089fc6700008c80480823371000d9c801008104f900054c8002080078b00a168805a64553c000c08188c3000cdc80342a62f40026081cc13001b2880160976ec01260b1c0000e65efb2c0060b75a6400d60802903063dc880b6068ccc004601d5b00018080025908b9e08144082207b0007c88096080074503975c81dc08025970006ec80780811cc5002d048040080058f0221048002,
  0x22ecc011608044bf000488805a88dccc0016d31b08025e08626770000e4800c87b43c00200800dcd0a708480a81662dc00303d5bec002e0800b990069a880620809af700055c80060800a991b6c9880600801343001cb8831e0bb77b5000004808a080138b015608801c033000009c1a9cb8000e08003010609ac800a082d74b0000a8800c080002b0e808080c6080013904c79481445e1f1c006266393800de03af94008e9761100044136178004cab33f000547de7580014302420003008001bb0372808016c1d6f400380d8974005a080109100a15080060800c310043fc801edafed8020805530801b2081106b002c14823e0802b7b000c78801e097116f00002480201783fc006c0800035044fe4800c035d8c004c080011501fcd4813e080033b1c438880a208009fd14bdc480480804d3300090c80240802a010193148006a074f0001a,
  0x80ee090007ec803c080017f5aeeec804a0806c35000b208078084a94b00007080460802dc508ba3480061148e800180849be500037883ea0800fe900f564839287d3300010373c500018080f9310001208054080172700b3588014027eb001082bb5c0003a2e980c00020814ee5001af880240800b9303e2008028080163d001170802a080085f006d748002042598000c08a2c000940800a8b050dd880320453a400660da738004e3064dc0064ca7cdc001a41e870000c058598024c0802e2d00e9608106080260f02376c81200803139000ccc80020807b3b00a19080a208003cb0421dc809c03bcfc0016064a28000c1d59b00014042538040e040f2401360801b55005be080025b690c00104ad1ec00a409ba09300001c80460800e4b08df48803c256f50000c080cb59000378803c08003cb015060800808006c503d0f0801208000d3467c9c8034,
  0x414880003a0801d89006e0485a608622490000c0804e080025105459480020802dc7000520804e08060df00629c809409f5c400c00800fb5008c1c80920b76c800180800481062918802a16a69c00600808e15010d9c800a080050316b2a0801231de5c003e080072700e7408012102d240084081268f00206c803402ea1c0014075af400d003546c008a0814ab3003330802c9678880058781248000808018350cfb0880545348b0010c463bd8011a08007bb035f94809249bee001c801b3d0032a080059f016ce482160806949001a30801e0b7914003c0805803004b2c801008acfcf00006c80129da68800020274e4000a08035dd080a00801e0874d7d00009c80080334fc002a08177d30002e0803a0801c8b006f9c80080fe3bc009a140e680054304500009008005db0073e0800658e0cc00742643ac0082a18fc8001e,
  0x697a400560801b9d0064708082080011901e8648072080188503ad8880140802851048e20800a0800029080033b058c75003e271cd0003c08e6e8007023fa1800200801543018058800608e0ca7000064805218e508001408c21df0000208048080055d004f9080ee0806d2b00980480080807eb90011e481f80db76c044a0800971227d20815c0803d730516f880a008021c104d5f8800c0801feb004050801e051bf4000c08008db004a7c807e5ded0001103a3ba00030080025f1902808058080470f009b70802c22829800280800fa7002688801260dd1c0014084a24b0000dc80a0080850d001fa4801ea0b720003e08012230098848012080305b00bcc0805429897800401076b80048081e67d000078809008001c107a088801e080038b080061700479500540ec51400540632c40008a0f6040022081aeb5000e2880625272b4008a0817e5b00019080b8080001db9cf40803608003a9008ba4816a,
  0x80069d107e5c800c33a47c0068440fe4007e0801a2f0018a0804c080063d261d08801e08151e5002c4c800e16dd5000300f6cd00034090228d000018801e1b00fc003608001a308001bb00ea01006e08017f30795bc8052795180030e08038d50068d48094520b84002c0ccf9400760800fd3000fa8801abf01ec0024080081501de6481860800047080022305333100640800bfb8337a880145a478000060709cc001602c5f80014080958f0106a080420a43740052080f66100016880300800b7b00178880a4080071f0581f082ce4c9bcc008005aac400480bdd6c007605fdd800209ba39800820802bcd0022ec80fc128754003e080358d018e80801e0801cc902cdd4804c08163f900099c80140800167052d8c80700801d5d0745bc841a0808d85001350808008065f300023080041f6638000608002f584bbec804a0800407021128800a050ea4002c01f17400a0,
  0x8001c1047984803019d764003a354a20000c080404305d1388012080081500543c80ba080035903d83080b00800089080013722ec5100fc080c767000b98800a09e921b00000c8008082536700067c805e0800265084d9880620800cbb01536480b20800233029e5083740623c8007808004690f3c38800a08001af1eccb4805608000b308001852a771900940802ec10015f080060801085009714800e0817807000838804c0409b0016e7609bc00360803995000588807408096fb00046080c008106c7000220800a0801f9901187480060800199300000801e080fbb100135c807e08003350161b881be08004431b81a481900800be10017ac8008157fdc00881df2d4000e0858d0004c47e608001a081e595000dac8066027428004608120830000e48008abcbec00760800f952a273080181277a000c838f53002f408002650800527008f69017202b34400781c30bc005c1def84000c0801d23051164800a03f0300096,
  0x80062b00f864801e08cc1000420800115080013300fa75003c0e6664001a082571b0000e080ee16c08c006c0801cf9000d5c8026a35d600028bc8a10005475d9680026086362b00008c82e20801273007c2881563f00ac0016080060703e1008014305d28000c321d400004350ce80006afdd240018083f5530002ac808408515f300003c80fe04f2c800180800557020ee8805e37c2fc00200801b2f08b58c801c08054530338f4803002f544005408007c903b25c801a0800017600838802a080114505a4f4805808002390cb30480fc01a31c00240800b2d00711c802a03b4c00048080048101d9d0801e09fd9ab00000c806e9c2938015608004091de72c811ea1b8f000120800f31007614806008052ff02895c8018080015b056d84802408011ab00a61482de0805db9000c38800408004d594887080381408600180080c7ff009da0822c080164f00ce88801a77cfb40030,
  0x803dab0098d4801e2d5b600016080ff07000f5480360800101118e1880241da300003602b7ac000c080015101c674800e080003b04a8a080c602041400e428fa3c00160b5f200060080310301362081380284100126083c7c004406286c00d208001b102b14880c602641c00e402542400820822b9d000f6083200800aab44a26081a81618b0006008008bf113df0800208000c1080063d01f4b5001608befd9000060804e08031430005648044080401b00ce84800408009710c05c480086a31b4000c9c81a4002a0805c510017f8803a080065b01c134800c0800ddb05c22c8044080686300c0dc81985785b4004608018490562988014038a40014e09bdb4001a08001b70225108064066eb8004808000ef022788803008de28000208094e10020a480d047a5f4011008007e1207cdc807807f75c043004a364001a0a55f0003608002691e466c801c,
  0xa6aac4010e0800283044330803c0f75980028080354103ac3880b413de2000240807a270016388018029bc8002ab15e2c007a080ef9b0002e080100ad10000062a672c001210000116c56708042957d2c00480b99c40020020dac0066088438b000110802e20e5cc003c03b934006c093b04008668fff802c4080a3a5000410814440d22800120800bb9888cac80280800a850de4148060473994002a08015cd3352208066a59edc001eb1b7a8002a08013ed01581c8078080003d080004f072b350014080060d0145ac8172080052700c1088060080359b008c28808c01bfd0003408021a10077b8812c0ee53000081d6d20006c1797980082080009502d78c80c8044eb4006a0b0820007e081414100030c8044047654011203b2c8000208011c3001ab480b85f226c034a080097707f2b0800c084be4d000188801e,
  0x967e5d00000c80d40806439001ba48006082663f0001b8805e034b9c00c20801843014048823424c2200088085530004ab341640082080f9e9000af882903ebf1800c00800b8906a928801c08000c14baf20804208001c1080061f008485000604fdd000080828553000080800a01b78c006001f7940014080ed0700301480400b9bbc002a08001a300e3d080140827ef500066880700be27800660803cf10010bc812812190c02e8080033d061dfc81480801a93123e048030a2b55c000c0810dd1000594805008002391aa604803a08009f7112920803ccd01b800480316f800020290e4001c088685b000024808a080038b006a68803e080e56d00074c802a169678035a097d5400420828411000340800a08015d704614c80900b6e14003e594c70006c080091d039398802e082688d000d8c80360828df5000930801e0afaac001a080ada1000380804c0800d2b00379882de,
  0x8092f300297080081f778002ec080017b01fab882de080a2f7008e3c8046080074b072de08026525f2c002a08008ef0055c0802e08018130069b4806c0804531040404801e080050925209080360801d3f0012b4801a03c7f0008e08000a310809c800e08003d701017880123e48bc001e1d61f801320efad400be09fe58025408002a1039190802808000f1095dc0800e080a75900cebc808e0824755000258801403c0a0004808005c9002d10802e0d5f3c005c02c704006408027d105d69c808ca14f14009a0800a13007818803080faa802ae080836f00059c80040800b65017a6c80480809c7f00c8f4801a08007c300776082140801d89000828801202f10c00540258cc00c810c0cc001808146b7003544805e122c1000262cd74c011808001011c81bc80e602af08002a0800d2b079264803a96ae60000e2edb7c0042a8db80003c0800035080016f062c790106,
  0x8007c9031290802a418a64003c01b0cc007a080008908000f1226cf10150061990025c081a95d00013881d471901002c433f3d8002c069770004209099df000014804808099e500dc6c804c08001e708005f3015865003208044ad0266e0807e08398030000bc802408049370269e4804008056d5018d5c801e08144350003608050343400004e08004271da2ec804c3e7e7c0006080003b08001996222c100420d7a3c00b40800059080020b18a95d00c60801625258198804a04044400243ebb040054048d6c00280800f0d01497c8032094592b00001083720910c4012c08003a108004a300401d002408013491b54a4800a02bae800540804d2f007f50804ac07144000abce7b8004a082305300007481980801931000eec80dc7e4adc000c0806e95007efc80122422500002080b141001b648030082436b000bcc8076117d2000f60b1b04000ead89d80040122b3800660800be90089ac801e,
  0x82feb70000ec805811e494006e0803aa50049f08096613bdc026855631402c6081014b001f28819e08000e94d4dfc812408016eb0009e480721e282000d848ddd00038080001708001df1f0b8100280800b110bcf7080140803e09000fc88048d820f80052080079d02d6fc80060800f95088518802c262750003a08027a709d34480262ec7500028dd54a0001408000c50800167063ad9004608003fd02835c800e0800b470097108054080035500aee880661f570c01660800b5d0039f0800208047fb012cdc802208000bf08004c1017929078e08016db001da48010a52fdc00420911b800081014c8000c0800ffb00da208072080009d020fd480040800a6101734c802a08145070005a080c0089b7910000608014082820b000148802e08053e9002ab480020800047586cb88018082402f0010d8801e0800fa7364e14803cd172e4002e08020650370c8804e375e34001a08021f100af5880b80be0f80056213d34002e,
  0x803631004c74800e053af80010031908003c0800d7903e3d0801a080075127ddcc8096066bb0000684cf74000a123630002a08004eb753f848044080062b066b5c800a08062d5011ee0801ecbffac003e080661d00744880300800d4f14589880224f1d24008a0802273049bf0802a04aab4001a05237800e814efc808b80802777000678801408077a700074080223abd740020080017f3790c4803c0802203089abc800abb0e9000260800581041bb4800a092cd37000030800c08001fd08005ad0106f9001e6aae8c006208006fb3e77e88006a1cfbc002e080004708001f706c1b10036080088302109c80260801a6b000908804c3ee200005008054530002e0800611c15c006439138c000e0801fe70d625080040800bdd0044288008080478901a798800c0808c470002c080601ac180002a08700cd00008c809a574f3800148d7db00006080015106bd14802a0a1fd7f000010802a,
  0x804d8d0026188162080079d02585c80660801e3d005458815c08000e365dfe08370080d5c7000540800c0800083080009d01ebe900120809a7500c8ac8008054344000a080cbdd0005a080309f8b80005c0800c41013df880042fc940003c12a8d8005a4f089c003002c0f4001a02ba0000163837cc008cbfa34c01fe080006708001510add41018a0800aa9004f8c815ec9ecb000220805b0f003864800e0c595000340800b9300574880aa11ccec00fa08002511036208068080008b116c9080d6100006b047cf480a8080031d0ac7c482340800ce350a69c800e3e3030000a032bbc0024080490d019ca480080afd44004834ae0c002208000a70800257100651005a28df7c0032082eaa50000f8801808000b316b6c8800a27e67c019808047c30025bc8020080c313000404811abe8b5000ae086ce8700007c80220800f4d04c8f0885251e3c400121b5328000e32a8540004,
  0x800de5062bec801852c4940012030270004808001d30087c080321f837400b20aff08001a1d3b0400cc080149907459c804c080015b01c734801e6d0368001a080051b514544801e06d3b8002e03636c000e080065b0a0d50804008001b7017fd08014080259d0b2cd880640800115168300803c01a9580060080baf10087d880369ec07c003c0804ac30010d4802408015c10fa77c80080f1c2400a0448adc0038081836d00013c82a41c982401500800065033fcc8198080059512642c82dc087c69700003c800c080159702a5f480080ad264005a0b09f0017408002e7006668802406bc000040080426104e180809c0800db70011e88002960bcc0036baf668007808028bb001318800a30a56c004a861a40002e03b73c0056170368017a6d11dc01d2288ea00024779fe8003c0800133012660806e33b2c4004e,
  0xa3abc0010080120d03eb14801809fc22b00000c80a403a57c0042ddee58000add3994001a02f380001809c761100001080fc080041b1c3798805208138c700089480261d5b28001c3cf99002f429c2f8057808075eb00ffb88010080238304be88800e0801655004334802e080002b080033715e641002a03b43c0008080368f000dac80480284bc004e08009ef03c41080be02b3a4005a080735701b3008014083adad0000c88016080123100446480b017a2a400240800139306ba48040082bdcb0005c480500800d3d00955c80526b5bc0009008000ef01eba080081727900052a10ae40026080813b001be0800cb5a4e80024204a4000300974e0001608089630021fc81b2091bb0002e0b5d4c004a1530e0002408002e321338882a01c9e2802a0086b519000038801e080062327ea74822c0802197006edc809e21b0680028091ba8002a,
  0x797750002a080259f0035b480061e8990004209c1840004141dd4016a08018b9005a5080ea080041b02e264801806047c00b8080cf1900653481160800a6100271083de0879c4004e0803209000ab88006080319f001d14800608005f30083e0808208046d30004748096080094d5f8e3080540800d8700ac38807e081723300030c80300218340006083bd890000608012080697100039c803c1b9c540078082b9d30001bc804e0806367000258800806ad18000447bce000560de04c005a080062322b380802e255444006c08012bf0052ec803810ea6c002a3c462800a0080005308005a7078d99002603434c00d6080055d00597086920811b81001d54801c0f7e9c005a02c04000020805ba3006e2480100800101054aec806e080f4ed0008c0801208023f302ac7c800cd3cdcc00ee0b8cc80018080015d08001cf018d39000833399800a00232080012080263f00363c8050,
  0x8038530007748104220c9c047a080151f003af0801c08004cf0082688020918938001c080014b0eeda0803c0802d89003d3880261acee401f20800d1f27ce0880b40801ab90e9b3080fa02220c0018080883700027c80d208000b308002770d6549001a11d874008e020508000e08016af001e748058345ccc003c6d1e440012080429702b4d0800c2683c800201c33280022b74a64001e077658000c31b96000080d17d000a6080074f0d421480300746f40026042b08001c68c0a0001a02017c000608007130542e084c608000530967748242080011b04c13080160800e3b2019b4802a39b9100038121ba000220a983cd00000c804e08007d300b34080fcb3d018004e080442301410c801a08040450003c8807008002954279f8801808003370121688014080a70f000940805408097eb0008c8804c1ed080001e08004c101230c80501cad3400ba,
  0x800e5d09c72080020800d0f00ac7c800c31dec400100807d3f0025bc8306080dcf9000138826a9db86400320800ad9044320831c08061f10008b8800c0827f4d0000f0801e08010f3005424804a79ea40006a0dce24008608000df0e97e0807e02c81c003408036bb0025148014080040906f2bc801242b53000788159c00076081087d00084c80180800c5f001d7c800868ce3c0018030974001228ae40002e08007f7bc1b1c800e0eb91800760800c410061bc80142800005ab365c800adce060003e0d82e40078080753d019ad4807e080089b01a28882e60801a050223bc818808003cb5903b481b6081963900163080286f9d2003020800089080010f0d9365010c08039950163ec801a08079d5000cb08004080517100b778808408013f30210c080140801343036bc8800a12a23c000808067450161e480060808819007e58803a08015bb00357c802008009a3001774807c08020e707b024801e247e00005a,
  0x8001a34cccc8801e6893f4001e088d10002603d034011802237406364204f8010e3f19ec00060801c190124e0804a0806f1700082480c00800e1d016954802808005150800757004615002608184510007708010cf3ab0003602cc4c00061b5658001a082cd8300015480180800b8d04f12480122dae500078081156f0003e0801659bac40060080011500e04c805a02a300000e020adc004e08013c30031e8800c3cfad000120c3b6c0078083e4790001dc808843e174047608003ad00a96084ce0be03c00160804601001758801408024fb0097f0801c08029ed00598880780d59a8000e08014e70b52048006080181303eda08028080041b0ba9f080120800709030774800c08005db0c6f848008a16c440016081640f000168802603680c001808bae8d00002c80940bee24000c3e20bc007808006d3018cfc8074086de3700013480464499e8000c,
  0x4c8d000460800e59012c24807a02e9f000700827e69000150803822e6a0002808066950024f080f00800595b4e4f0801854e58001c808030a30749708596080380b00164c8018082b9b10000bc80100800281096354805667abb80046845c04001addd128014e57b7240060051b940002066fe8000a0803b53005754804e08007450407b8804a080050b06d5bc805411bec400180e9a4c000c080099b0c8e048010080503500dee4801408009230082dc80904f048c00420804a39000668809a033a44019e15adb8050c08000df080026b031601001c06c108019a03f91400360585880060080060d77ec58802e17f06400261ed1c0001210b97c001c080055d054d7480f20804cfd00de8080a00814cd10003c0800232fe9400280805cc301119c8056022fc00036b6dc8c000a0e6340000c48d6c800261842a4003a,
  0x80110b004f9880b40800f5b133c2080020809a1b00111480e4081d01100181c80580806ca101cd0480369b76a8002408bfb0005a0816ba90013ec808c3e9be4004e235e68001808037f7007858807e09385400340800043080017b052a9500620800199080072701097100d260d504047e01ccb0012808016ed005bc080c608ced59000034801e0806ceb0003388028117bb80026080118d00143c802808548e100003c801209aa3af00001880de0807c7300d3a480121355b800569fa4ec0006b65d50000c09d283500000880344c00b000140802e2500a22880820801f0f00347480440800a394e7124803a88d71800960800665048ef4803e0800a9300980080dc080016f01bee882cc02ee1000884cbd200170080010f029b40823a080554f00145480d002457c00120802e3f08d618803e1c2adc0012358678009c56add00040080089f04b030808408000d301ed9880a22ec89c001a,
  0x800bcf002b208020ccd2a0000c08004bd0064d880180811bc3004ca8801e0c7f04007e090e3710000208076bffcf400260802f4500a988801809911800180dc1780024080059972f9408030080061107e320800c080120d00119880b2b04b4c0500080199704a00c805808042dd003b4c81e20a3190004608001a3048d74800208007e1002ce0811401eb18005e0536f40072048d68002a6543fc002c039ebc002e080008308002a111cb5100140807b010098a880220800d5500672c801e0804115010f3880060800599004e84800876651c005e0ef4900002019f6c002408010a301714c803c025c4c002208003b317b9c8806c291db0004408000591e1dd880b802af7800120821b0900075c808cb5cccc01f208000d308006c501b009052010e5e80006094dac003608001eb2f81a0803008003130db600803c03eb9800140800025664ea0802804a3d00084,
  0x852c7b0002cc801e080004f0fd948806c08007eb0032608064a248a8006e0802ecd004bec80d2080042d1ab2c884c2080082300e89483ae0800859045878801c0819fd3000b40801283cdb4007244d318002a08033250028d480240816b1d000ce4800e05ad000004080aa830009a8801808015110aab38801208061c9015edc801408020650a639c80782b756400040800e4b75486c806870dbac001608000710fa668800e08000e90148e48012087a023000088802a675b0c007e08011e702d1b8801808007db002c68800a0800779009ec48032a2a970004ccd9d5800f0080eec1005c58802c08069e3003b80805a024c4c000a022d8800503848a80078b50238001c08005bf078e7080200800e5d00cb508058080035500540080c0080173300588082ca0bf8a401e0083543b00024c81440809a9d000c9c80660c3be801f209768c0006080082105daf880060818f3500015c800e08eb01b0000408070,
  0x80ea71002104803c2f80c400400a3194005a0802795004b608126080152b073194837a0c622000700802ff9015a80800ebc776400acd9e414002c313484006a080098901482083c807d110003c0805d5b00333880a2022d44003a03d1a0005c45c7e800040316200006080030100d41c800e153028000a08020ed036804801808000c70253a48020080bdeb00035c808e4fa2f8000249472c002e081b1670007f8804adbe654001208000b508000bf017f81000c09e2a1900000880245781e001ae21c564009605cf58030608001af080024106158501f207f848003c067d70002408002951b24a8800e0800a1304a05c80601996fc00660803d970350c0800c080135d052e8880060805461011ca48046080565f001bf080f6c5c43c001e29a618002c0896b210000b0800a1caab400c20822433000218802a080240b08290c806a08000491c13d0800e,
  0x27b90028808b2dc900004082100d93a0001201b304000608001190f0a10806a0814fab0000b480180df4ac0044473e640012086e54500014080185eaed0000408001010101888032080d5fb004364801e0800199023f18801009163830000488008080095f2036c880c4080747b000210808c08005d5056c38825e2dba4c000aada438003c08300d1000930804208019cf0c9b9480120804483001848800c08003fd192b70804e01eb640006080b69b0006a8801209b9dc004208012df000e4080b42f7b88002c0806f6100448080580802e7f055230801e08000470800481094585004408007db08755c80be0804fb7001f5080c8025a00020a1726f4019208004cf06bf7880280962f3b000018803e024a0c00463ea1b0002601c0c4002e08002ef026c5880d20806c590203f4801808001af034854801e0802beb0113e8803c081dd770000c08020080017f17fe00801e01bbec000608017f513d5588036,
  0x120870002a080018d02ff94800cabc5dc0026080035b005e88802a16bae40070029ed4005412ac2c00060803161003630803808019b1008fc080c008001850297408012080715d0177148016054cf0004e085fd4002a080007f082b0080d208003e5180294803008005cf007a1c80b6080963d002830803a079824009e08000e5148f60805e080019901284c8042080416b02112081640b9548000408033a100fb108066081273300047483cc0800cf120b70481e642d26000d80bae7000ae080178d164994813808008ad30e79c80200807993000a048028a9113c00562d3ab80018080ca550002d8801c080006708001fd093a81003e0805fcf00679c8058080035911bd04804a08239d70001c0804608a5bb1000054807463ea34004e0304f0007203592c001e0820497000130801235f674002a1ab29801060802d3b0482648042025698009e0800eb9053384802a08033cb0190288054,
  0x331c000965333e40012020170000a086c56900003c814a5f2e180192043dac026c22ac0c00160826db5000360801497c028002245a5b4000208008692b3130803401de68001a081daeb001034806a08045050036c080920814ab3001c84818603b65001420928140008080e91700222480940803b9b0202a480320800a759254308042080810d00230c8010080465d00038480b608006ad003a6080100800283007740802003e08000220a31ac01044b0f7c0006081c32b001b08800a25f47c00140805cd101e9ec80fa5d09a800500822c210002a8802208001a308009e300903d419e690678001e0d93d4001a082684b00044880223f321c00020803c71000be0801c19b858008631ab9c01de01e960000c08006410033d880669dc6a40080ccd69c002e03876001a0071e6001bc2421e803a808120830030588004,
  0x1472800048171010001c2efc68001e1578240060080032b03dca4805005155c00100862a400120802fb3001e18801e08391c000ebc4380001e0806d7b0014fc80f61a3938001e080a8d7000b1480e85f52e4012e080163d0133708142080f40900516c82241b3b6c0028c1af7c0006026208002c0800c0713f1b080460804ce10126b4803c4ae7940212487c5802c20805047000504800661cea8001a1862e4001c6402cc0048080850900030c803252fb98000408a0cf9000030800e19b55c003c0800d870efa5c804813d2c400b456d5ec001e0878e75000028800408000b508003df01ff81001a081aa2900088480840803ba7000bfc821002e93c00ee025518001808099fb001a58802a3d8f0c0078088c2010000e4802408018ad0033cc80140802e57005bf480705300f4004e080526100cbe8805c07e8f00078,
  0x948eb40028080071f74e8fc80485c799c0006080094300b9588024040ef00024a750f8014ca3f4500058082702f00096082a67925dc0038080715f000fc480280800eef46bc9c804e082600f000a08804802d468005408011ef44e740805a080259d0d51d4803208013d90065a8801802586801004c6188000e029d5c018654de1001920660dc0022024be8007a05812400ccaa072c00880800161061ddc801408044530017d4800408058a3000cfc8072102828000c4723e00012080e2cd000aa48020197c74001e08000fb057580805208005150a023c804808445c900011480300561fc0078080025107f88484d0084d905000254802808018a70068f48012080055d14a0d88038061c480028447018003618d28402240981ac0078080135d00161c80120de56000640815a1f0001388020080013d011378800a080150b0196a48062,
  0x85d57b0002b480661d633800180821599000a18804802c218026a0873dd7000184803603650800d2073e64002a08026d5019ed0804ece4ecc003c081a17300025c80520805ddd0105d880540ec2b000180800071433da080ba5859540006082b8af00006080500800d3f331000802e08106af00012c806611fef800504774d80052030204018205929000120cc3ec00964aeb4000e2080009d04ba748090095a8401560807aed000a50801e0cee14002a0801ec1010b60804e08003470800455011185022e072e8801040250a000480a735000121b2474008408074b9000244803c080017508001bb053b4d00663ec4e0001e0803c1f0018ac803479fc14004408a10c00280816f9d00054c8080080103f095894805a083b30022e080534500046c8270081834100097c80163442080006080050901287c8002080a289005ba880700387a8001a,
  0x8028670076f8805a664ac40056208208001c02f4c0012e0800cb30012ac82ec08014d5011b8c809004eccc008c080062f00aa54806a08128dd000c00800e08fa4d7000034801e2a6b1800300800af30c21c881020842a9300019c81260807c73001c7880580802ce306ce588084c189c000920818b4d0000a4805224b5f80020080206504c4d8803452605000780801d710025e080261223bc004c080026508002a5022e5500060214b000e60837f3d0000bc801e080006b07af488108080247f0009f88316087e1d3000144804a843c3804c2083815f0003d48004100001f379a7c806c080031dd173e4802008039790006ec8022080428903c7b0803c532ff8007e03282c00120802203000948800671b8cc0002974078000c01f9d0006a080300d000bac800608013ed1621b0801828d3a0009872b6900028082695f000960805c0800acf003338803a08001d3017cdc8002080173311d010801e,
  0x2e9c8000808000d308001190357b9003c12f53000100801cb51009b08012080e53f00141c80240800b930764f480540805d550252e4806002256c000e01d8600082080235100072c80080800b570023b480161ad4e0007e068bec001a07de7000780801a11001a8080400800eb74fcb00801434bd28001e04b9040016081523b0000f08008080020b3213a0808e080092b0047f4804802db3401a408025f70548f480fc0537840032080017f0673d0801c28f2d80030073398002608024dd0023548126088ca290000e080d00801e9506fcc080440813ddd000b48807e03e35401d4063dac006c080153d09c69480a0083832d00012c803e08006c501cb8081060802fc3001f4480060802ea3025e18816a05d5ec00103d78ec005c98e5040030080b61b00034480520805a1f011f5880306973380002022dbc005a027e200142080063d00315c808408000e5020a84801e,
  0x80079d145c488010044898006e1d864c00240811737000bcc80820801f67083e50803e08008590266e4804e133cd8001e0844df10000dc802a052e38004815d9a8003c08a260001e22f7b4004e658ce8001e081124f0029bc803a080069d3fc348809607740c013808060f5005e14826408005ab018abc82c00804d83007a5c82da05d780011c08004a30078e8802407b400001010a2e000060801b7f0017ac804a080044f2cf3c0801e2cc834004289be8000540808db5001538800664d084000a08ab880018080b1310008b8803004e288000208470dd00034480047e35dc0054084c4cf0000848014077a7c007801feec001608002f5a4c61080c60d17fc0008080364f07d56480d603ccd8017c080f0bf0002b082e208000e554afdc81b601c84003dc139cf8000c08022e10359d0800c0811b150001988024080023b055710800c,
  0x24090001ec2112c02060865780330d64b18006aabc0fc00081f6ccc0024082c7df00007c806a20ccb8001811a94800183b4cd8001808006cd0078a8801e080014b01f97480de080e8a9000240814606778c03160802e33038568802c01b19000720886f4002a48d438000408052db0023d080080803835057560803a08000fb08002ef01ad9d002a08244e70005888062a2a8640058576b6400385d09140042080058100c530807c7c2828005408002c501959081620246b402a60800ac104ce00800e249a24003c07d64400040805cc9001b0c801a0808bd90003b0801c05c62804440803fdd008a90816202526c0114068f64002c0801237001c048010dba5840006080013d19230080020ce624001e080349d0034c08024080071f01d7c8802408614cb0000d0800aa9edd400360800a97195390802008001f3009970806c,
  0x801885006a7c804e2587c00010080003508002a50e4061000e082e72300014c8016272ec8002a08005db00b0dc80302d23dc005c4ad7fc001e08024f7010930802e025674008c0806b41001124804c030bac00380d3c0c004e0d7948000a080312700af4480ba0538b002120801525004e448394c88ee4002c080a31f004c4c80360807441005a808054080016700a3b882ec0814dc7001e00801808002690123f080c608312eb0000fc8084080260b018f0c8030080187f000c3c800c3b6274002c080215b049394809008003b30a350480120801ec101d7b8800408053f3000420804208001d301d7cc80120800c6d5cbc08801401ecb0000a17df0c00320ab0933000008813008a39310000188080080349700593881e40802275001350804a08016b501c9cc80fc060e1401120800c89011400809008018a70012608002080017b08002f900bded008201a478003c70ba20000e0800a313a453c803c08003f529d29c802e,
  0x80156b00173c802a6bc170000408000615f1fd880065da10400ba0800f250325c8805a7aafe4003e080f60b0001488024080bfad000670808203c2c401ce0803eb90004b0809e0788a400fa08002e30aa70081140802e07001ae8801a0819a1b000244800c0805f35002564802a372ae8003a0802e7f00dd34805a080008903ff3082a80804483002ec082ce08005d50062ac80480804f0903df7480320fb8f0003c4dc4280060299188004608025f900bc04801a08004eb135cf8801e0800061064fcc80061a7c50003c3e5a080034054090007a04dfcc004054f60c00661ae410002c0aa266f0000088054d8e950004003b31000c80827c00042080eea300370c8010080106914cacc80c6080014b080017f0c59d1013e18a2cc002008009711b81748006080550700051880400800191040ae880740ff7a0005a28ddac032405a39402800801085002a9c8044,
  0x2b9b000014103988000401f47000243038b8003e080020b01c4bc80300802f090032cc80a60801e3d02262080560801f5101d9d48052084e44f00021081b61a09dc04400413a4002a08019810023f08066081579900021480120800a75036560801e080062f0132a48016080004f571428809c0802b6d0009c08036082ba090000548080215e6c004808166850004f4801c0800833004fec800e023d100072296fd4000a6b2578000208029230072748018030ecc0010030e1c002a3e14b000501452b001cc0800481294e5880bc0800e09030b6080e80801159001050803008016af0b08b080540800ae5001d2880c808059b300134880363f47840028653c64000c0800bcf001f2c811a05a090008008009c7018fb080960803b110190dc81240880857000114825a080ff7f004a78807208020b1080d648054080095f015754802ab398a800f47811400006757adc0008,
  0x80c83f00024080660800b47007314804a1589e00028517a1001dc0435f8010238c73400e2080022d04b0908044081d65d000338806c080038b047ef082ec37bac801c408008a502bed080121cdfd4011208000b50b3478805008aab87000098803c3caf30000a08231b500009c801208000350465788048085aa39000198802003a768004c080008908000bf094a71004a080029300a394802e08004934547a0806c080051b00cd08801a05876c008a080155f03b440803a1a1a4400e6034a800156093b2400fcc08af404ea0800e21005418801208001751248b48012080008b02cdc0805603382c00a01b2c1c009208087b30095b080e80801ddb001920804e14add40020686e840006835c180016080034702bd7c801e8dc1b000720809f2300525c80120c673800f808005fb062188805a04e7640016098208001208000c7080010728d30503c208056ad0343308088,
  0x800a57005c18802a08217270005cc80760800737017c8880ba146ebc002c07216c0028273c6c005608040910008e0811a198afc00120882be90001488064080007f02b740800e08010bb00934c815ad991100108083e4970002a0832008021c10a0b2080e80824415000750804a065704002e08001070800503024061002c1b3818000c0805d470019f080300a5f6af00001080540800373021b7880700deb58007408012b3159e6080122ece4c0078080005308005cf03aea5003c39f04c00348ed3ac000e0d7bf0010e69076400ee0817ff9000468801a0a351400b80804e0b00a1348066b1f528009e08000470800223046bad012ab18208011ab2982403a808007510c15e4800c30cec4004a08001e733c5188058882018008c0e21200024069a4800224b16a4003e1f1b5800ba08008dd05ab548046779a4800120801fa50028ec800e08110e1000158804c,
  0x8077ef000574815408755e1000024806e17e8f80180080079d069a888384046700000a0801cb700293480300801145095394802c441b9c006c08003df015604803a080229d034c38802a0a90b4b00000c8096080067f003a38800808003d12eec588070080634f0010c880d8080033d0bcd48804a0823bc1000094812008020b9035f5c803408000a3029f1c807e08000c1041d30803808000ad080014b079421004c0471a8003c05ea10003608000c5084024806008000df07ce0c801e08024f504b438803c080012500d6b0802637f87400220988e0003c0802c87015a38801208005cf05049c80800811617000a0480c4080d7b100158480cc080022d712d948006785388008a080efdb000444807408009f706d4e481e612439003244baf88000a5b12a4001a420580002e080277700b34c80142ddda400340800ed50022bc80060800eb10018a88006115f74004e08003f500f660808c080611b000298808e0803cb50117e48062,
  0x21fb400c008021af020f1c8084069dbc007e0800a7f0a15808176080025112106c813c083fc790004a48464032b9400060801c330026c8800c080014b023230800c611d88001ec369d400d00800737004614801234cb48001e1b1f14005004a5040004c639e400d239c9f0002a0800c4101af1c801814ffac00140806fd30002b480d6085d667000048801404de30004e01bc7401180d2fb4000e15a348012055a8180564569720004e0800a8b002a9481f2080027708004cf00d12100100ea180000e080e3c900050c8010082dfa300053480cc080076d1aaa74800e08002c5621d7080280805d4f0129c08012c78594003c55619400360973fd700001880b077526800220805e4901ff5c804e08097510002288012080009708006c5030805006e0828cc900089880164087140066162300007808083d5000f90802639d51c007610003df01ace88026,
  0x813e7d000d748026030860022203e294008e26ef800032192f94000a080032b0164b8803237355c00764d608800900830c7f00058882ea04b1dc026e08017e9215598803c3318f0004e02172c00180800af3006e4c8014080706300048480c4081706300081c806641d9a8006e04a9fc000c1e90bc004805a2a4002208004450515a08020bb1de0000c09b7980024033dc0008208001bb01de2c8006080015b080018d03a65100620755fc002a080135d21e84880100801fe1093198809808563b1000058801e0804aef00074c812c6174dc024c8c323c049e1a94a000246f3ff80004080043f0052b080300f3ed00008354160008e45b064002c0b432c013c080103d43adb4800e08092d50004b880460acccb900000c800808345b900004c802422b9ac000405d45c000208007c3014fa8800a0800fa101ad0c8108,
  0x2d04a400800a92ec00120800d4f001e5080643a4508005a0801c33004a4c8012beb03000360800647008f64805a080319f05289080260801b2f093bd4805e08034bb03fa68803667f7ac001e080b569002a60804a080074f00322c802e080041903993080420809505004d348090081d8e5000534843a081a85d0002a8803c2fde60000c0403280048025258004c080db6b0023a0804a7c9fc402ce080018500ce1080562ff95c001e0d5f58003408007bb084120807206fe4c000e14e520003408000250800029125599000c1ca46000300b9a000036080017f0188c4802c080333501fa0c8052080a387007ff880360372b400ec02b17400e4094143300001c8066080130d00e24082bc0800463019b18805c02711000fc080010d02f0c88004080048b0580b0801a0802d6500851c80100800281235f8c801e0800097185100800c01ce7800663c8ab40030087b83f0000cc8048,
  0x486440008e080011502718c811a08d57000f010e7b00470080023300763080600d765000363e2c9400482e40b4006414cae4002608006c50023e0804c100002fa59e288026029f6c002e0800e21053ee08006085a5d500006c80727c35f0027214ce0c004e080092b026990800c08002f5a569588046610c1400aa08a8f83000068805406893000104f3110003805f78000167cce84002a0800161be1100812c0802e1900e3e8806008005cb03ee6880025a8b7c002808063f50066848042080072746af708156b4f1a4005008027af007904813e03e8d802e8080017f085f888052080e54b0001ec80243fc99c0026081e3a90004c080722028a4001e6b8ae0000a25896c002a3d60c800260214340024ad958400221e5d6000c808002095cb090817406a048016e3099a40154020f940018,
  0x80201d0106c4803c56e214000613d6600022080015b124b6c8062461798006408021e900c3f081b0080275f05be30802608f2dc00189bb81403340a08b2300000c80ea0e5908006816583800de08029f3006aac80361d41000034100004316dc58801408007c301bad0801e0800c5f0029cc8036080cbdd002ab88042082064700008c800a01cc500084060a0800200b161a7000008823408000e30ab980807008033070050a0824c08034690012d8802479cec0000848e3900076020a6c000c55af34006c222f54008a0da4c001a601db6400783eecac015c337c840046648b40002a080adff004164804402c1a4009091084c0016080429100256880ae12aac4002a4dadc800140801e2516ae40801e64c7ec008e08016f90010f88074085689f00010080220800cfb001bb4808c0e96bc010c08011a502af6c8026,
  0x8016930128188004080cd51003f60806e0803059013fac8030bb1cec001c3bf4fc0020026abc004c0a551c002a08008338b9200801450e7680004080bf71001d7080380808d2300082080b80800b47021990809c08144e9003228811c0801867046480800408002d700e508803c0800d2d003000801a0800b8d0351d4810c01f08c00787ff88400140810439000a34807e0803e6305f2a080060806fcb0155bc809c080042d02e7fc8040160d4c008c02322402f40801b9100409c80a00800ed11908fc818808152e100250c801208001fd047a6880288c287800120805dd7007e6c802c080b465001c3c813c088074011008001a3a2989c80f4080048b76119c803c080065500e124806c080013945c21c815e0800f5b2692908060080756b00dab080220a68f6f00000c805ca0223c003a080142f05dba08002162964000a488c28000e04bd54004c1b090c025e01d268000c59bec0006e,
  0x80004f0800139a4c37d004408013ed010f0c804c08006fd0c6384802408008590038ac81fa080032b007b988012401fa40010210d4400060800c9d004f3880440221e005a627bd4c0004080253d0007a4808c0805f5d00097c802a350f20013e42d64c01620801ef7002ea0804e688e7c003a08008230a8690801808077e1000c60802a0806c91000a5c800802cfbc004c08072670170dc80060801c8d010908802c080612d000b008042b487a4003a081be8f0003d8800c082b909000150801a08085ff000adc803a080217d00ee38804a2ea7ec0010b26d6400180800b891967dc800ccd5894006002801400023d1cc8001c0800295b6a5d0800c0812c8f00010880127c419c00a808006c557d2fc81287489dc004c7b2c94020a1de5d800c808000fb1c6ec881b4080013906cab0807e080015d0800329012415038a080004908001a3043bc1000802c5d0001e0828ae30003ec801609cc480050,
  0x800b9901857083d2d7bdc4019208068710186d881ec78291001621f9e6c00065601c000380800c2fa305708078080d69d0003208072080032b05a214802e080009d0c2a60802008007732de4a080420802b31000934801e195560000408000bf083ef880020809b4500395c80065fc91800180803fad0370d88006080a88f00c29c802a0819ff7000098801208000d3150874800c0835293000134804c0803e0f003b34805001fa7400427ac0800058041010006c1b9d38001208004690085bc806607e3d800960801723002ae4855215db180410080f12100351880120800f0d001cfc807208001b70301d0801e8a224c001804af14000a4e11d00084080041b027588803219ad34001608c839500001880240802573017eb0809c0b3b08002c0884d81000020800cb6b1d8002211fe5c000e0806b390055b880060802363095bac803a0800035080051b05b96900264602940004,
  0x3012400a008054490044ac80540747b4009c0800b2300765c801208000ad1f4ee0805c0588b8002a080079d036e54802437c7a4005a08028490992f880280811b21001a58802c0800cbb043150801e0801d6301c48c80940802519002f9480d201fc98000c09fed0000805d2000052080606502082c8056080240b046fd080d225e49c00cc08055e7003c4480e2086632b00003080b6092e3c01200800595026b6c80644e76bc0188063d1c030a0800049080008908d589001a0800fef041c74801c36f834001e0a1fd0008ccbf218006c080013d0d3b8080480805db9000bf0800a422c1c001e08050450064e0801218c39c002a08104a1001008803071a40800680e2a0800460801e2b01d9dc802608000e912a8a0807605265c01047981b4001e045f10003608002e70065d4803c08018770009648028080014b0aaae4806c070494003e080011902fd88801c,
  0x8b194003208016b518ef308022061dac0038080031d008e0480cc02c11c00460800de501b768801a4bbe0c009c02777c001c043a04005408000d3080049d03a3ed004e080305500609080129c31d402461942e000180d0b9000aed414740002081002d0029908030080dcd5003490804c0800bc311c7d8800e0845521000044802a08006790188f8800c08f80e1000010801031f890006808020890015a083360801c8b04831c816c10000112925cc808c4eef5c025808071cb00439c803603dfa8000a0801f97002d0c800603c468003e081ba15000104808a0800d810015f88004324090001225e1440062080064d0023488046066ec4002408003f500696c80ce0812d910001188108275798001c0800107068fd0800c089138d000048805a999b64004e0805f7b004ed8809c08cb7490000908098b6cd80003c1d5f88007232395402f20804e95000fc0830e,
  0x80b3a50014c8800c080019100ee908010080003b0432f080020805e2b007bac800408859c000e082a23500014880420802c4100093480460800e8f011bf88008080a397003478800a098bbc0066031fc8002608000bf080013d013cc502a63598f0000405ff880012087872700009c8008158164005e080007f031608806c0847d67000120808a0804087000a14817c24ec6c023e04ca28013a020fa401962addb8009c08001911c6740802c7e9e7800ba050f3c00580255cc001e0801aa7014658800e085fa470000d4804c08047890015b48014ab8e3c000678fc20000408002f9007248800c08006bb00870080180800b8d22f89080ce3b5844029894971c005003a34c001e0812487000d58808201ca94001a0405b0003663c32c001208d937f000020830c080101f00233880de04fc6400a0151f740014051064004c080004708001cd18b85d40cc,
  0x8028d907cbb081f20e00a402b818cc8c03c6080fd7b003f10802e027ccc002003ddb4001e0803bcb016ad8808e080ec69000f6c8036271e90000603b43c003002affc001208001013a16a0801401f748003c0800283080040f00d0c1003435e93800600806251000be880ae0c0744002608008230055f08012083e7e900007c80160817497001fe0802a3d331401ac01b8b402c42380cc007008008ef00bd24803c08002b300c77480021bdd30000c021f58003a99d2240066080187f0075d8801e05f724001e1f56c0006214ee440082080027707138884c428cbb0001208017950009ec801e03ba10004e080094f7297c4800c0f8e1c00480800c5b6cbadc801008003f501c914800c08024df013e8480480803b7b002e44818c080800b00041482360801d230dc70080401d4d800048070ad000f808000e502b4008004080030501a9888008,
  0x999e0d00000c801ec26d18004e0c4e84006008011c50042fc80360800c9d021ba08012944454003e0803fdd000440811a081848d002824801e0a459000d6081784300009c801a0856a110000d0803a0800f53009f5480060800469006e10801e0801e9509bd6c80360e23f8000808003a100c508805e08063ef0259d480362e0b9000066b9dfc001a0803469014b90801c0a20480018080357b004f688048080690b0090188090080cbb9004158847a080033500a0bc833211c720003a1444d400320804d650049e8801c08137e700075080860800ae507d17480060a9c280006080385306724480600801e89001edc802a18ed5800820814a1d0000fc807e2d4608002c080064d0155c080123a348c0070ae1c8c003808001cd00991c8070080024b02943c80320a42180004080003508e980804e01b27c006e2e9dc8004c083250002a080028d02e5cc80de080485900ba608098,
  0x8017c900773880040800061170dc0805008030fd00062080601d97a0006608003fb0bbfac802a080a9bb000a40802e0803277000e4c8054082e5d900084c8050dd326c00ea0801e0700b6788024080064910ee008046080207d00fd14804e0802185002bf8803c08250eb000360804e08000a3057d1481e8080a3d5000494804004dd84004e0843e37000078804812fe2800c8200000b236b48806c08030a90622a0855c034608000c0805beb0221708008c67700003c035df8005808008830b57e8800c2f7fc0000c08002e35ba8088030039888000208026ef00b69c803008006410ab7f4808405d784007e39ce20007817bc90034804f2e000040800e1d6020b88006080100f25d58c802a17e6c8007a0803e65000a1c803c088cfb7000094802215f138001e080002f0bdec4802a08047710237a880180801b23004368804217b68c002a0801b371371f0802408832910000a880180add48002a,
  0x8001f300bb4480205f9cb4004c28e39c00960800139080033d0179290038037c88003c0c32b000d02c46f000420800371005e2c801e08029870081308048080045500c8a0803e02a004008208000fb080018d09426101b80810567000430819c0800463003348819e467c1c003c01da84002a05f730011c0803335009b188108127b38019e08493f70000a4805837cfbc001408012b9001054801e08025cd00aac8803a08ccc4003c0833b63000174802408006cd0030248006080096b08df1880800a26bb500000880225f6484002a0804c99001980807e08005c907dc94802c0800f0d01b824802e40c1d0000e08064ab00374c801c08007552fbf7480a208008f9004b4881bc08001b700984080020802507041b7c807c082004d00024c80380800e4b00c224800408004cf00cf8480922cf94800ac081bfb50001508372b925fc00141fb5fc00220800c07274c808330086a4ed00006080080800a99b39ff080e4,
  0x2350ec001a01c3700046bb857c010a08040df000730853e0bace402421fe7d000300802275000dd0800ad19d8400360802419011af080a208070190002ac800e041db000240804dc900adc8803603fe9c0070180000d13608c803e080189b01a9e0802a08d176b000034801c051a740002080007108000e34c3ed1008a080f8a1001ad4804c08045bb00186c802a0379b000721bb6ac00140809c4900030480a00808ff900018c801e053c58000603f2640032086815b00002880721774fc004608d38a70000488092454b74008a0813cc90002b0866a080006708000a703fad5011617cdd0004c08001a50425e8802c1ad7c0002a081c5c700067c800a3b170800780801faf14188880180800209053e6880069d236c000edd6ef0004e0800e8702c80c802a0804261002f20800a32edf40032387e48004208023530105a4802808630490000b480300a8d46d00000c80fc,
  0x80006dd93920802c080810d01059880a00800f5900da588062045d6c01a4080121f014654843c14a234008604b44800046350d000080582a0001e08237430009c4807c01a03400321465e8010c081ec5f0000908006029034000e120de8001c080a6df00b4f0803c48fa08008c082cac5000280800a08070a501a70c80020800269266a58801e91e2fc003c080059300f9d48058080229103000c8012080161b0b3fa08018080026b019a7080ba1f752c06560e6d70007c2842f8001208014590047dc805008005150186f4802416163c00640edffc004a6803b0000603147400820809e470004208042084c9b1000084808c08004d500c94c802e077ad8000cc30f30001e08019ed1bbf1c804202e410011cbfb5b800660800161238334806a080075514e6c88014080ba0d006950801208001df107ce4801e86bb10006046619000d6,
  0x4c1eec000c0801b7f00231c8096080b8d50092e8811c080d45f0001c0822c897c48027209beca5000014802a0793f0000c0800a81001718804e08001df015cdc8268522ffc0090bebe04003c08030fd000f0c8012020df0002c1e8b4800b4080264b001e10801008005e7016710804a080364f0007dc80d008006cd035f4c802a080018538b8d8802c08258070001f08028080035901722080d4080149900863880121e98a4005a0809a1b00e02080d60f78e4048e0800841011248802a08004c701e35c80280801445084abc8062100006560db7080100814473002d30828464ce3800160802fa503465c80d226a4f8000c08014330c32a0801208006a30df14c80b6082f743000170801c036df8000c0800bb96bba40802608003a10c218c803a08007bb12ae008038096ee6b000010803a01c524001407c004004e080051103888880c00831279000158800a0803071006864807a20ce30002801c3800090,
  0x75a580022053ae40038230e9c015412620401f4af292c00780803f0b02ad3c810208000fb03fdf0802244f334003c083d07300006c80320802beb0102d080100874fd70000308060080771d0015f081b808044590031a080c48fef08001808000a7080051104a419001a0dfafc003a1587c000140836275000058800adde164004209a8000008080a71500359080fc082f87f000328804603bc1c002c045a64002813818c001808005cb170184819a1b02e0000a087b7b1000054817c24238c01ea0c0d8002249879e800160811f2d002d0c80780a10ac003e08015b529d02080120801a7b000f4c802a08004e1462f38801e1229440030080741500802c800a08007c30079f880f60801253004e6c806608000f10297c0802c05d00800180cdbe800880c02280014039700000608044ad0021ac814408934fd000044802e080050b051db0802a,
  0x80062b0f812480080ba614016c0800c77003024801408f1f4005a0c3fe00030043e40001c0803ba70091f88416020b6c002808138ef00225c80428c4fd800de0800923011a248030082a22d0000b4808c0c664c03ac0801dd70007bc802a080082900f01880080321b8006604172c00a60815d31001c80804203f204004a08004fd03975880542246c0000c080cf37002e288036080044f080051b0062bd000c0cfbfc0012034f00001e063adc00a23ba38000cc0816b1700186880ea33fa3c023208607df0000f08054706f380054080eaad00012080726560f40078b601b40048080029505d93c80262a9dd003ea080c10300023c800a0c457800800805ddd00ce788052045b4c00420800aab010c208018080152b026b50803001b0f0005a080074500be748006080127100183080fe28bc44004e080427d004e9880040800cf10017d08074,
  0x8078a10013a4803c01a12400080815d40006169d98001608003130c31a480900802ba90023c480180800815906b4c81440e918400020800e6b10d1e0801008005111059008044085680d00003880102b20a800e408039e50079b0802408003fb0059e8805408009719c9ba0819a029f8c01c0030534003e06e11005b608004074e97bc81280acef40018080675b00223c800a080075100fe70802c080f0e3001b68800c29c200001803af90009008006fb0ab470802203afbc005c0801f7509325c8010081d3ab00021c8002757cd0001c0223f8003608016f90e10cc8024080013d010a0480300800191447bc4805a932a3000540800ad91936f882a805fbd800827af82c001a21c260000608012af0043cc804620ee18001408029690052a0801e08021410035b483600800d6911a06480dc2331cc0006080006503bd6080560819c1b00008c800408090af000c3c8024,
  0x8001f36a6190800a083bfb3000054802c55aa44003c022084006035bd240276080518f002720854608003f506404c80428a53900016080086907f554802a16ccb0001a081bee7001d9c803607e3d0001c10ac280006080015b6df0d4800c14768400367c97e800cc0819e2f00009080061167cc00083954c4002e02d6d8005ca286e00018dc8cb0008a4fee74006050da4c0046080025908004bd00e9110018080d199000360802a09015c00180708cc001e080009d08000ad0a812101940685a8007860e278003c080008b24ca1080a81c55c0003a05211c002a080008308000890b9209000c040260003008003f521228080180818b4d0016b08018bb8ea0005408005f35aeaa88080873ea80072082f0590000ac85fa08013ed007160806c080bafd003928802e03a344009208006ad0392688004682740002008003d70848008022,
  0x78627c0018080033bd3f62c8032080068500a298812c08049d3000e908054080320904a2a8800a0bea340014d2829c006408078d3000ccc80507bb794003a080fbb10000f0802c023038000a06eb5c00304a868c0020080b47700ac0481002f3d84002c05351c00a0049554012647b020002a0800409047ff480140822ae10002e4808404508c000c1c51b400420800241023500807003b16004f20801b83000bdc800e76a92000345a4d880014881650006c0958e8005a01b1b40058080009708000e9026afd010208001b7080038b01551100ce066784003a0807d770005408042021cfc0054080042505a084803208001610448108016080177b0cfcfc800e041a08000605a56c00600807c1b0056cc800a525558001e29d45c001408003a900bd7480deb5d28800060800b15117a1c805a0802d49007c5880360801723148bbc8066,
  0x8107470005f8823228fb3c000608000b3080033d0cfdc9021e0faffc00f603472000426fd1cc0004081a23d00039c807473eeec006c095d2c006c0565cc00a00851da90003848012178ae8000c0800119080035f02d78100300319e000420800eef06012c808c1e20740024050a14019c253ac40012445f20002075dca0002808f307300003080aa02fa0400c07d845c0342b8f928004608362ff00045c803e080017b972d9081389a658003000ae88000300301a00010080035b0c18008012084f6c700006c805a100011900dba88002078e5c001e10004800048c03a000180800d3d00cc90802a08023ad01398c804a0800bdd00635880ca0827ded0000b4808008014e30117a48036080082306b7b8802808014a1156d988012cb5fd4004e081b331001038804808007790165a88054100001dc31c808036052e2401ee08017cb00bfc8853e,
  0x1fcd00010080f01d001d10802a1b6c5400262b45d0001e080d9810027ec801808010f10255ac8012081686d000c40802a0803701000d3c803c080082100225480ae080232710d9788126028eac035e0802383007d1080060801159004bb480a801b45c0066092388006e080010d08001a3096c1d001e37b8b0002859da800062084bcbf000394803c35491c005e08000351bc3188014080637f00026080ee0800089bb6df480da08002330ac430802808001a3166c80801e14b44c009251b0200130080444b006e4081fa0903a1d00004c805e0f4c50002c7e168800a608002590072e48020080094f0017fc80d6a73e8001200803c710357c08030a307a0000c080203301cc68801a02db4400180703fc000608ad9270000588042082405f000134800608001fd00fc588084080ede3001c40803a080028d3a5354801208007130022f880de9117fc002040c934007008019b105bd1c81ca,
  0xed048000208016b500a85c80300800e7500de148010062fdc00380800097073154803c02e1440022080095f00d998800e1164ac002208000b3080013d0b431900740c93500130131b500170080fe09001130812c080017f049e08833c702a00007c70e048002008931fd0000b880ba0ec84c002812f3cc0048080036d0872348012037f50003c080006b182fb882f60b79a3b0000048042029ae80028d92048003c080443f04c9e080300802cb3001d40800c4056a8001a0bc5fc000c0d255c000c025034001c08000f108c0948062080187703cd48804002f838023a080029511ca8480080ec30c004c027f54000e01d1d00082080873500042c8384058a040024080a12f002244801808002c500530480aa08009f7007b08806608008233cde14805404d87c004c060a8c008603eae000cc9ab478004c0411f000b0,
  0x854b5100018880181bc4d8016608035b7006c0c80f808072a30022e480040808e7300036c804e08003b3065dd880321262cc001c0a98a2100000c801a0ade78007208008db026dec80cabb7f1000621e2a4c006a080e61500454880381757c800520fb12400da081370500145080640800eb1289128815c7ecab000c20801a2d0095d4831608003c70187808020bc3e4000180800d2d0112908040055b30004255afc40018a3e2ac00320805aa1001eb8806c026de000a20803ec500040c815c081392d00085c8030d080bc002201ad00000208045bb01071480a62906d00090081f7d70011108114080051b0290b8805a1318d400020801b730105508042080c7750001dc81240a6824026c080230b001004800a0ab4c8005a08012af014dfc817608004090041688088084f54300007880120800595024084803845e9cc007208001d300ee3080461f8234001e,
  0x80202d00078c80ba080007f02ec08801a03ac3401e4080c34f0001d482460808639002580815e816ba401d40830a630000ac80ac080035fb6277c806c08002e72bc41c80248714340014080210d001cf4800a0557b80078c290b8000e08001070800115179805003608055c9000df080a2043ffc001c0ae504001a1d30c0002a32161c001c08217c1000954807a080788b0008c080de08005cb00275c824a08002415fc5b081fe13c0d4006008021f510814480060800529052b488014a57a800012080398b0033948066080327503de5080580886a9d000060801408006ad002638800c0840f69000460800c3fe2180030080004308000a3076b3900160818abb00018c80aa22aa08005a08009430323ec8114c1bc4401440808eab00022c8030080100301f48c80400800b9900cedc80780da06400b405c844006c89a804003c029fc4004e0801bf70014a080e601dca4017e08034970036788038,
  0x8023ad04100c801c0805eb700396c801e080098900e790806e08002f9abc6c4803a3c2a0000240cdab800a80803a79000e588032da4dc4016806f484034e11a7e8000a1ad30c001a0800083219d30800a06d1ac00420406c800362715540096835ce0001a0818f2f0006a4802a080b951001e08803a120a5c0012da190000182ed8500026080ba2500058c803c21f6c40366080134f056a4080b2081f12d00054c8014c82304007808171b9002794802e080113907dad8804e0800337479394803003933c001203a9380066021354007a08024290b24188028080281b001038800c6452a0000808083ed0001f0800a0860e5300006c806c28dc64000e0801349002c4880b808e871700004880240807c310118b0801e0509dc00260800ed502b5c8801c08001a5077d30805408004ff9418c880743000002080007f85a481407008468310002a0809c080025f4eb0288036,
  0x800c070018f481ce3a57c0010202e2c400a004cf5c00021bbeb800d01a755801fac8ef6c01e608003fb017798807c08247f3000360805408029e3000e288024080019175bc1080060800e1d004af4802427368400300800a9900372c800608001251fb69081080801f7b05f9a0800c06b418003e378d24000a080029500f798801a085568d0001dc800408001f3084a748056080163d01c0d0827a01f1ac00bc0e020400b2080003b080004713e001002008003352e66c0801ea267dc004808098b90064ac810e0d92080438080f9cd0001a8802419dce00004085228900004880560857fe500002c80520837c69000258801e08085e1001b6c801e0800061080014b195a51000c0802581002628800807cdf8003401bcc000264b9b3c0012bbefd0001608001b760faa480ae7719a8001a9cc584001c0808cc500174c80ba08004550cc8e88056082a2690000dc848a080477d03c9a88032,
  0x80d12d000354800208030df011aa0805408054550124e880184c57b800840801cf9003400801280d9bc0078080465d00197c8084082c540024081ba0700008c806c08003df007f04804208002834b4ac080305f2a600070080375d017d00801e7579a4001210f9e0003e0ea55c001008044a101854c801405e8940030145124001601b5d0005a89dfb400800800565182104819e08d4fed000020800c08046cf00de88807c20000030800049ab48114024083931f00055881140b14e0058e02accc0002080f86300164080121c6904001c180000bd1d77480c8081f85f0002448118070d640018083c90d00045c806e080597b010d7880400807525000c4880240800cf700b55080120a02b6100000c807a080464300d018805a080011908001a30218d5000406834c001e0804553012540808c067ec8001808037df0099c8803c40000020800083bba9c140060868ad700005c804c09510c0062195c38001e,
  0x8000830280a880a60800f4f10e27c806e081a7f10004d0808208000a73876b480d208053230006a8802c080028d011e10c0543d8de8000c4701500024021bd80022080101f5775fc805008165950000c4801c0817e97001404801201de98000c080319100ba308044083ff590001188066087de4f00002c804208001a502d448803c024ca00052084ba1300038481b0081b67d0000fc80e4080017500b3c4846a83ba80000a08017f501e8ac8002080008306e8d880e82324e800080245a8000c08045c7015890804e0a7054002803d38c007a01caf0000405e878009c5e287000147f75a800300801b410273b88024061e8000160848ccb00003c80b4140424000808b24ab00005c801e38f7a00018091bd99000010801c080125341f6b8803208000c712cc1c807004890c01680801525013d4c800c08058df02325c804e080299b0401d082a6080099b39b3f4814408000e51109c4815c,
  0x3d3b400b4080006d819a9480ba272180000a0800af1008b74802a09e9b8000206aab400120801b590a3f90800a04d61c010a081ff9d000338802eaf9c440012082bf1f0006788002080bef90048a48022080022d0800259066f0100320855ec047408148c300043c824608002cf006ce8801681f30c002a080220f00c49880240803161002760801208004e100f444801a11abc8005ec641c400cc0622a4004207809000f008001a30280b080480567c00168080015d019230802a0810d9b00027c80442c879c0012098830000c0803f3d009a8880340800c8300de90800c0803095000978803808000c504f5888018321b78001c2a9480002021f2c001004464c0002a06d3ec003e08072f5002890804c041e3800085b625800340a06e002dc0801d7100bf28817a08003df1756ec819205d2d0022e08003ad01818c8002089290009c,
  0x80cfd100026c801c080232f082614800c08004bd00740480080850b490000f4802a08003f5003b6080de0dc5040058d032fc0102080062f40d3d080a269a8fc00d40e86cc038206b9400008829cf003845c6be8006428d6a0000273882c0040851b7400388fc30c0018080bed90002fc804e08054190003e08006323404000a0804393002b80800c05a168008a093009300000c805008ca483000094801e08006df017108807e0b016400580a2024d00000c802a095a4800080800397008cf8804c1739700018080008907c86080301feb400014082c4bf000848808a0a19240054080072701022c806a0ac488000e5a194c0094081248700065480a8080265300b91c87d01b9aac00a2080006d08001f7346611001e6acd2c00d0080148d07563c805408050fb000c0c800c086b2b100002480360807d4d0001f8800c0282300036080041916adcc8014,
  0xb01e8002a7cba7c004608026dd010f38802c08028df0065c0804c0800359157a8881fe08001df00b63481da060588039c08003b90270c080020a7f5c00181b1384006608000e5010540802a09631c000a081b031000cd8803e96773c00420801039015ab8802a080026b018af4804228f400006608001df0ed4f4c01e0970cf300002880040814863000750801a032b7c00b808011d131e21c8006080013704b3c080c8080030124ed70802a02fc3c002a0a169800941c59600006087e5f3000084804208001a500e4f0805608021350206fc816c14d84c00260808d0b009280800a08017f3000b4c809e082e7710000508112185bd40176026560045c08b6a3b00005881d408000e9057a4080120803d73007e7c803473dff4000c080098f02d57c803608007cf6933f0802a0800a57003714800c080031d08282480060d21080032100f240078934904000a457470003e,
  0x1406c402de084d92f0003c880160360b400c8197f8c000603f25000160cdcd40002c6a5e0001c1690c80032080732101951c8066080670300245880d608000431c827c8048080269b01979481b2080a6e70003588352db5604001a08004d56fdc40804008001e70a41c0804201cd040018080007104620c802402c8440062037d00000c08014b100b9c88018080058f003ba88414026810000c080028d137108804602c13c00260800b03001b20807c0800175201dc88008142e680028029838002c0800f0706e6b0803608053ff0012c48018080065b005e64801c4cd8bc002a0800c7301144880120800b9301110c83f2081a0c50001408016126ec4000c183e4c000e08038650124a080222956740014080211309cecc803402cbec00140802f0b059734810c1863e400426f0bb8001808002a1006cd88026045a9c00040819f8500009c8026,
  0x6044540088022b3c000c0b337c003808002e70080bc80480801c4500184c8036080c6dd000cb08022075c84006003afa40018080595700414c812c33d56c02580800a8b00441c845c080051100897c802c394e44001809035c000c309c4400420800d0f00a348805e081223500057c802c0801b37003f7c8040080668900423c814a0800d4f102f3080380800265006320804c18df68001208030590008c4801a0802db3001d50802a08002f501456480ae30830000240800989008ae8801e08007db042fa48016080042702f91080020800b99a0a6d4807e0309d0005a080106900d3f48190080028d05aa14803c03512402ee080107b01a5688152080094313462c8060467794000608010510ce51880160806d7f00d5e48002d7b0e800120afffc0024081bfe30005fc81a80802beb00063c803008043a504868480860800a972132e08012576dfc00e20c9b880042a9aafc0090,
  0x82b1a70005f080120816a2300027480ae2bc6f00058474d2000b42a0a08002a08004a30213848026088f8ab000118800a2b6d1c005c080f15500014c80f01b9d54003403837c002c0230bc000a141d9800480350e800360802d4d044ae480680b66ec000446137c002a073a70003c0340c8000602001c00200c064950000048010080824f002dfc8048080121d10f02c80480fe73c0132080007f0238f8803ed0a9bc000c01e344000a08029ed00222080140802c7704a8e8807e0800107016444802e1df820008c042db8006a0c7fec0054080151122f35c8134ced5fc00e80a748cd00000c81040dfd740378080d11700225480f608026cb0007f080c4080170f0545288030a442b800200801df9005b5880540800dc70324a0800a021d74001e0f2bb0003c08b3afd00001880500809841005d68804c5ccb20015e,
  0x800cbb00ef68801c08151c3001c20801e080009d07731c801e05cc88000859fa9800480939c09000028805208004c180a4ec80420801543341fa083ce0746b4000c0f81d40010080041900722480320887035000028802872b20800203f5eb8002827b8c8008408109b70002408026080689900032c802a637060002242ee4400f20802dd3000a78808e080058f9ef25c80025f3fd8000607934c000a07eb58005008af2dd000028829208006c50038dc825a0e3440001e9542b400a00800eb902702480982902040034080024b00f90c800e1f9f10001830a36000a04a652000b608035a1008b84803c08b148d00002c81c06e819400064b7d1000d4080259f0240688004080303b0072008026080071f252bbc801c0800b650ee9bc811a185688032608b70c00042c23a402a637b888006246a15c001608002e301dbc88014,
  0x803cf700cc8080780802e1901aa708012088bbc5000034800c08009fd0146ec80040801693011fdc803608082090029a0806208008bd035ee48016088ecd50000308002080d27900685c8006078aa00028080035f00b3108062084d1830000ac80160808d790005a080da031a14011a0800b9b00228881b0052568000a0801a4d0f035480600800e2f00597c803c024ad4009608031a9000660800608055270144cc80680ef8c4001e4d1238002e080349701dba4800ea28a70000a0806c3100494480489f5d6c0012088128025404a5a000ba080832d00026c81620803bad0418888342080042500484c800410b93c002a0800577002a788044080018d962fc080ac0803b2d0004f880240682e0001e2e3a4c000808566150000a4800a08036ad02034080360806f1f00045c80060801a51138e28802c67861000160936b4000e0801e01105668800a36f93c002a08012cd288840819a082557f0000dc84da,
  0x8586090001b4803001ad2c001c06d434006c08d43f9000054805409daf4000208031ff0053a881da08011270022ac807c080bae3005de4816a08007612a7eb8803008248d1000088803c0800137046240804608283c002001b04c003a0800d1f07050080480800065080010f596611003808018350046008412070b6c013484718c004e08005036f7438802804cde800660800455539cc480023b95d8001c08000e308001b1029b81000c080090500472880960801d750de384801a05f278000a045c3c002008022e5086ccc80480b457400240803b45001b4c8018091aec00780804061000b8c803a080061196f61880120800bc300608480182ebb94005c333d840022098919300001882584a7d0800fc08000ad01e0f08020558a30002a083f1d9000524801881850c008e08023f3015db085fa93d08c0002080296902dfb8801e0803d6f0003ec8016080058f014430806c0819f21000198805c,
  0x80029510e3788084080013d033420800e0800679014ca480220801a21002700801a080a723009ea480dc08003c70131c48270080087102678481a0674adc001e06df480034080079f00483080202173f0001c12f228001408338ff00019080220800f6b0b37fc801a2f442800a8080668b0010d88070035868003c210cf0006e27edf4008207e8100026089794010820d52401a20809151000c308008080b4e5006b00804608029ab00141c80a202b110009008103e5000510816808138cd000fc0802c08b29c3000098803c0948b00006080065b027c448010080065501e744802c080334700178c801eb9b3d0004208004d50bd524800c03a1fc001c08a8df10000b480200801e8910b6f480d005ed94030008004c111ed94806e0800be900f8e081ea0808bd5010f74820c0802285001514802a080112d142de08024040178000a10c3a4003c083066b0006cc802008028610e0594800c,
  0x797ec007016c5240020100006b29a92c800c1101c400040803a790012cc8032160ed0005202a7740014080f605004fc4801e0800577009ad8804e08013af001bac807c02fcf400240ef0ac002a080013977ff8882420800d2b00eb9c822c3e85cc003608019b102c430804202be84000e2b09900028328a4001b80262100282119d74000a02f9b8006616b11400020576b8003010a82800e8080571f001278803008066f50022f88020081c7b7001538803cc218e0004e1afb5400660809c4d002b28803c192040001808025130740b0801ed3266400060ad65e9000008804c08005a70d4fd08044041cd8002e082f76d00009c807e080ef9b0000f0803225cb8c01240800f290223d481ac080a7290019dc8018029e9400a6025cb000a20beb2400120805e21000ca880540850b7f0000c0805a08002ab013b848012,
  0x80da1d0002408042080020b01119c803c082bebf000144805008004450800611003b150010081dee5000444804a1fe610002a080f85900033480a0031254001407eb6c001c080d321007f74802408004eb005ff4820c225f2c0388999d44021e0d33f00006625dcc003008007c33a8c7480281bb4b40036080794b000dc8800c02c91000720800b1b0055a480200900ec005a0800905040cb8803c3de640007626250c000c0806d250002948002080119b0039e8806a04368c009072165c0030023a3c0054080c59b00015c80140800d85001094804e080f9770019a8801c080116f0533408162024a5c018e080015b080033b012261000c0a18ca100000880300800f53024bd8806c080002b07139081f608002e70116c481be08006fd00a0b880520800b5d0c042c808008039ef00650c8036081949f0005088058185178001e08002a500558c8008080dd5700277c805e02c0a0002408022750018a88122,
  0x56595c001a0801a930407688070080035f7fa4a8815c080001f0c3690850a353ff400180800f4700255c804a3a6598008208017ff002a0c806e039638000c08049ab0008c08090080148d1baa208030080238f0014c08024b64448002402e330001c081a797000678803c0828fc1000300801e01ddfc00327bed2000125e0d6c006608095cf0006b080420803c350014a4800c9845cc003008081a70041a4800a0800185036c6080024d2de4009608000650800137416db10018084bd1f000100807604d8ec001a0801b4100b8a0804c080077327f4c8801a0800287080033700a3ad0016147a68007420a4000130049e6000f2bd7e7c01de08000610f9c00817c07f7f800d8080010f080017b187da90016080058f0a2954802605cd2000460804a390028d48056a00cb801200248f8000c0800925004b70807601e36c006608001bb1580e8800e0800617109ebc80281341540036,
  0xce370003808003f13e2600801813c910004002fa90004808003d7071ac0803c18d2d800180804ed703889880260800f9502041c80101c0a640042021bb8005a1618ec001a08057a1003d40805208007c9d7529c80140800a9f01e45480162f9cb800060fd7dc005c02366c0094080c9b50007bc80ae0eca00017a0464f4011605096000f0080018d08001d3045b01007808ac9b7000050849208006bbb3743c80040800b150347dc800808009f50194b4801e080930b0004288048032b8800962134240010080001708005ad0a14b500c0c6c2dc00200704ec003c08212ab000094800a080038fd59ff0800e7cd69c0010080baa1000c9c80600800047368184803c0dccbc00300800281019d04802a0827cad0002588014080772d004060800a306b64003c08000df018024804a02950000cc08001250800287068c490064080156b00d5608222,
]

theorem S0 : RSFrame.seg 52999670000000 52999670997820 0x410400000110504114004115105001555411555411145154504154511555151155555514555514555544555550555554155555555555554515555555515555555555115555555555515515555555555555555555555555555555555554555555555515555555555555555555555515555555555555555555555555555555555555555555555515555545155555555554555555555555554554555555555555554554555545555555515555555155555555555555555555555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555554555555555555555555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999669991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52999670000000 52999671000000 52999670997820 0x410400000110504114004115105001555411555411145154504154511555151155555514555514555544555550555554155555555555554515555555515555555555115555555555515515555555555555555555555555555555555554555555555515555555555555555555555515555555555555555555555555555555555555555555555515555545155555555554555555555555554554555555555555554554555545555555515555555155555555555555555555555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555515555555555555555555555554555555555555555555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515554555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999670 * 1000000 ≤ n → n < 52999671 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999670000000 52999669991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999670 <= b) (hhi : b < 52999671) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999670 52999671 RSData.cov b hb hlo hhi
