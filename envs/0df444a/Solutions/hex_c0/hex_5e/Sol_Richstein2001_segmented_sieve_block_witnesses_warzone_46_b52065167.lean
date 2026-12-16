-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065167
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:23.400718+00:00
-- url     : https://prove2.me/submissions/74134144-d13c-4954-b063-6b6cde945a2e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065167. Every even n in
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
  0x8001a3243608801c0802d6505ac30802a0800d0f1263248030088c19700012c800c06ce0400201e4124003a080490d006e10803e094ebe900003480220c78900200080043f42595080043314880032328e340006029798007c22032000060a15a400260800b5d82c3a8800c0217f0005411d0b80030082b3d50004e8805a5905f4027635c90802b008028750009d8802a18ee5c00d208010af15459080062a5e5c00ea082b303000450812e14689401b641d608002e08000c7652c2c806e5efc700004021be8000808000b3233368803405c190000808001a505c300805a080002b0aa5dc8004080015d011d248030080a0db0064d480920919cb3000040802e080467b000624803c3c99e40006026160001408008dd004df880b82aeaa800540800955cc3420801a0c33333000004801801bd0c006408047c3001c14808630767815f8,
  0x1cc50004e080160f03c804801e0800f6b0166f8803e09216d9000014801c08004070538d4810a080036d09d91080460805579003b3480240801981003ffc804808002dd030e0481dc080075101e9448072025a90049e081924700082c82b207501000540804e4f006698800a080015d00a4f480020800c6101d5108012080503500041c803c9c5674002201fa100048079bc000421dd33c001e080092f002580801e16a454003e0800af10016d8800a0d842c004e0801b9d00aed8806608e4b21000054805a0800e09004b488024085f50000c230d48000208001a50c01c482220811700006083397700089c80a60827101000168802a0800e6b01ffec802a0801393004b90804ec3e34c0008080210d019fdc801c0822b4d0013d4807a0544e800ee863ab401ec50e77c00183a6ee4002c08020e700261480880800b23023afc8030057a8c000664b1e0041602950c01b6,
  0x80011b080016129f7490102080222b04161c80241c245c002408000610800287028e9d00fc080033d080035f0080f5000208002bd009f288054095900d00001080663db1ac003c557a94003a08018850edc78800c08020ef011d00801284c2dc003605559000a20807d330005ac8030832f8c001a08015c119c56880220808551012c248008080b50d00260c80184a659c000a662a00016e1cebac012cb4a26c004e08073bd00b1f08036080028193585c8398080af090067dc81c2091390031608004a902652c81ac9638cc0022ac82280042080036dbdc57c80860a15e15000008800a0800b890023f4808a03e130001e096714001a421a60000c0804d950141b88004037800003808000a310757080040807dbf0002e88006080038b0f4fec800c0debc4004208001cd051960810a080383500d49c807e08004cf1ebef0806c2a3818006608087cb0007e4801208465070000388046104e140066,
  0x9bca8003a0800a8b043bb48036080096b89c8c880020f4f5401500801f9d09581c805230a260006c2da1b80012181d0400b608008ad17a81880c008008e909fa7881fe1b1fc4001225d3480612174d0c001832947c0042080078d0142408006a86f4c001c081d9e9000864800664dc100012cc483c003c5f3544007e080064d00d068800c08007d3002940804a15c86c005e17b4d000180c9e400002080219700112c802209233cd0000188066153d44002a02d228001e2d8cc40024082daf9000264802a08000c702c10080662f681400800e4afc011a78490000420811f6f00398c807e080659301178081b601f4d4052808366a30000f4804e066b9800040800223080024b02ade1003608001fd0097ec801808018c7001104800808015bb00e09c8028a39a94004e0801edd077a78802a1b024c00720aa0100024,
  0x172d2c039602ac1000541c77b80036080224b01d48c804217c368000a803f4c0018036cb4005408003fb00f7ec80021eab28001008000b52e8df8801e080015b3b487c801e08004bd04f0b0803c879b28005408039230065708006080091d011904801e08113db001428803e080135702db44802a02ebb800ae081289b00291482160807d3900185084920800a7b01b04c80a608000e9011460802a08000a708000ef045bdd00120802f1100199880180800ddb0011e8800614d3e4006008078d3006954803c0801e950031d480620800cb9080b30801608007510275dc804e080238f08b6f8800c08002e30a0e90804e0800f25001494801e080008b03ee08806208006ad22eaac80640800295097644800c0804b0d005c34808a0765c00020080d631000680801208017091a5b4480040804d8100243c801e0809e5f006a08806003cac8005008061570094e8800a080961f0074f4801808024670a05e4801201b150001e0dc3440026,
  0x8002a506a42080d608016e11bd3a4821c03545401aa08001670174d88156063a74003c0a17fc003e0807267000fb8800c080222b037e708024171f38000c0805f5d007f10803007ec7000b808001510a0f80801e044f940170830d2c0232080003522c500811c5544b800180415a80058bdbd4800020cc89a3000004800610f3b80016080067f3522e4811008007512c38f480120893a8b00011880221df2ec0006080cc9b0055c8804a0800b510340fc80b80800eb945594c8174080048100b34c824208018ad071eb880700318a80072669ec40056080eeab001798801655395c00500801da70029bc80e49644d403222fbc20008008004a900d160800c08120b3003b9880100f7de8002408000e508000fb5851210026bbaccc002e080041b774fd8800e040f64003c080107941ad24808a0800a3d00d7f0803c0800419009a88809608003a1c233b4802808093b50001a48020,
  0x5984f0000c03e1e800a8080092306c4d88040cca578047a0823f6f00008480ea0801697000f6081640801eef001738802405ad100006080490d0022c4809a0808eff00075080743e5a0800be115404001e01bb700002080006504ba0481000800287011c34800c0925a400023901f000060809737000844800608186d90003f880886122b8004e08012b300267c80a4086c3fd0001b4800c0803f91003c44807e0807415000230801809e5000222080019100bc0c82ce038460002c080263f00a658802e080094301ef84800608000ef0f0420807e06318c00680803f41008fa4829a0c45e001620800233080036d024cdd0012080020b16cb88801c08001bb973740803c0806c2b0013388012c1ea5c00a427bb6c00a002cab4001a0802065055a08801e0b233c002435c56c0010084f25300003c800c0803fbf01083c802a08071ad01075880780200b8001808095ad00c438808c,
  0x80011508001a31b6f5500680805c75012adc8066b3aa2800b80899c89000018811c0bca8000a8080083f01f1308084a1e4a8001206467c00460800cf18e2fd88020090b38000610000137c2b148028080178d01794c800208025b10a34088004080018d0659d0800808b5cc9000040801203235c00b408041ab03893c804009ccde100000c80185dd104000c0801faf00120c801202a76800060804b0b00588c812c0852135000234801e200868000e01d0cc004830b2f401a8080431f000b94843e50dcf000260800b6f007fdc8084080136900fe74802a04f988001208004a30126ec8096081d4ad0000c880b4d9f0d0001e0804d050026fc8028080161502cc04800c0802e3302c67c82000aaf6c002e981750008a7b3fe40092080096b10d1e88024d2a550000c0801d3f004138806c08012af0078a0800c03f7b8001c08000610800191287c1100080803551044e008022084f27300009c8056,
  0x80f4c30011e48046041898005c08075070002c0800604f5040018027d34006a03ef7000240cae78002c080006d1944d0804697599c00200ae68c0076080546100103880060276240006080004708001190a9ec10084080011532a858803c8db4c000380801efd002dd0805a0800d85065e4c81c8096f3400543b249c01aa080187d006070801218ff2c00160805135031140807409cbf8005813273802040247e0004e0801aa7001a1c80d483b09c003a0805c4b000738804843f128000e7475ec003408009713ebee480a803624c00a202724002d815c670007c08031c303be0880140800fe953e970802e080011b0f0b34804a08002d709ed808010080048b1e83a080965973fc00782b1d9c003e0802965001798800c0800679006190800a1708d40012080009d1e07f880a4086974b00017080640807e050148f8810a0662ec0148,
  0x814be1000834805a08001cd1a0658801808468fb000198807e09020400440801bd70008a4805208006410b83808068051850002808002cf0a33208080c22660012c4dfe78022636264c03620810fb5000178804608011a10bb344806008106930001ec801e087381d000030800e0d798400900883f6500004480a608058f900202880423e65bc001401cbac00580800e271ae764806e273470003a08003970113dc802a08009d909cdf880b002dec8009608001b70f938c80dc159c9c02540c3644005808004c1969abc80b43565bc00080800f0b092504801e06d1c8006408002232453108080022f700018180da0002a080229f00248c8028080271908778c801415d7e4008808000971620248014063cf4008e021d80007e1774a4000e217df801183190f800da1e332c009a057b10024e080374900cd34812a3df620036e,
  0x8001c904f184809a080041b00a2f080145aeb48002a0808d410054f480240829599000104800a0800e1d00caf8800c03e2e0000608008bd037be4801801b894008a104730000e0801d1b096af48036080061f00adf8806a08020ef08edc4805a08002c51cc980808a08045050004148020511ba400e2080048105ee4880de08001bb0c693c830e080008b07c9d0812049f2d0001c08663ef000078800c08012df086a0080080805381027bf0809a021ce4001e16068000500802d07005120807808227410000d080b8139c80015608024d700a014803e0801e2f0a5d28802408000c5080018516c271002a044b9c005a08000c7076138838262dd8c008c061e4c0070080bac100254480e00800115190e94804008006830302c480f008380b10000e4801a0801e6d023428803ac02994006c080042d035214804a0802089002ee8800a3ec4b40044080070905ae4480060800527003230801e08023ad065bc48024093daf700002c8010,
  0x802405018790800c08020ed00090880600800af140311880042a069000980801ec11747c0808201d46c003808039fb021c14800a08058df0008e880440842dff0001d080e8080001f08000672ef0e100500802429033f408096080ae2300206c8048080184300a8f481180800607091b0c866001f5240008132f44001008005c90273848060080019901149c802c34dd7c00160800d81038220802c08008bd006118807806a07800360804643000fac80400803e1101a82c806606c120005003658000780a23d0016c1d8cf8000c0800455003de080361182fc002c080a2c5003914802a0803581004448800c0800599004cf0801c816ca8002c01cba000222dfc54002a298c68008008108d90004e880105ddb4800560803b89003034803aa90ab801b8d9b308026816c878018e08001b747e5a48066080491f00c920834c087f513000048800e08002e301f2c480dc0801a69040e3c8038,
  0x80336703efd4806a08004631061a08054081b8db0002b8809c080042d020c40801817c9d0009e08020c305792c806c0800a930221bc80340543e4011608cc18010008a82802942cd3c0001a08000f108006070178cd000c08318410007dc802e06298800ea0b48940014080010d56209c802a08a8fb5000088803a0800e5900269480140817f35000494800c0800443080046300425d001808754750000348060080640901080480c60800bcf0127e88030080a27d002788805208000b314fd9c81700809b1700f9ec80b408000fb0800649011d15003a080002f080035508d229008ca178c000040800de533298880500802b6d01b2a880525d0b7c00540807a0f006594801a080392901c588804008086f50052c88018080007f3a15f880b608001910bc4f481a20b7288001408026c3002a10822808069f70059c0833a13e8f40096373f2001400800f593008e0801c05fe6800060800b8d01aebc80061bb9d0002a03c18c00da08003b3b3b258803c,
  0x6ad2000f4080085f011c58802608012cd0020bc80040811cc50008c4806e080fcc5000268804c080183500609080300817ffb001f50803c869ad80018080074f7a0868801e08bf30f00005480060804bb500d920801a08014b1001154800a08001070bd5e88114024450012c0bb1e8039608927f500002482720800b9b00aa38800408072d700024080680800595790790808a054bb40066032f3000c410eee8007231b41400261436d80018081e8330015c8801c0234f0006e08092c5007b4c804e1c18a80016080017f9ae54c800639b4c000960be20c00180803259028c14804e5b402800182568a8002c0801c99024bc0804808015c1016670800c080044903e4288028085df4f0001f8801406ec60001205169400300800257241f64801e08f914900002080520800f4f04dea4824208009f54f22788022039114007419c0640066074a400004080274d0013988062,
  0x8003350532e08096080509301050c803c081273f00101480b6080d7830064308060606850000cd8a5e800580800e092384588068aa376800600800989006428806c080534b032ea080420830e27000374804c08006ad0054248048082eb050002c480920fbf3000ba0a798c04500804c7901ee8c816008016db0049d4801e2efe00003c0808f59008e088030059bf8001e084129300039c802c21955c006c01b63400940800455003d74801a080010d0772608166080b0cb002574801408000fb021604801e08005f3005d10805a080cbdd0054a48010080b263005f7c8002521818006408002d78029b08030080001708000e5172591014a08c8239000084801808000890476dc80d208077e900574880bc0806e7700389084c808038ff044740801e080052f0092e480180f4edc00ac08015d718a77c8072378fa800380800e6b03234881f258308400107845e400563bfb280028085cc8001e080098f1b13a48026,
  0x800251011364801212aec0000c080010f08001df0a1749002c0800199015f50809c08247850002f8866001dbd8003029eca8002a0800e3500202c802816aed4004252a61000742234c8004208e0617000014800a081a1310017708084079b78003008247ab0000788050080004f0800101057059000c047690001002a690005ac259bc000e08000fb0800107080541007609a7f4003e08003fd4d1b0880100889ddf000048807e08004071481f480380802a5f0019dc800c08003e501fe94803008003d701acfc80dc080109d005c94802018f3f400ca08047cb00397880600444a80044c4ba00015608149e90002448028073b54060c080007104350c80ce08003df91669080461f2d5c00240804c070056f4800c0800283035de4801408008dd236ee4802a0898beb000058806a08008e1036d448020083b4290000d4800c0808293011d5c80040a221c003602d8280012170214006ccf09fc0036,
  0x1d504005208143c300024080c20800043080010f360d250028080092f00234c82001aa34c01f82ec8c4000472684c007208003a1071df0803e0802ff5039304802266c2d0002c0801f51000bd880060800bcb0d4d0480100800eef0022bc804408065f3014704811e62a55800063a509c001e0bebc000060802ac5000a8c801e392628002c080894d004520803c3d90d8004001dd48001e081b6cb001ddc801408d82b300002c8028080035b0113348050089917f00001c807202b7b000520802717000e1c8132b8b70800800801d4100ef1884b61bee34001806722c0024085fad300004c801c081c6df000abc80140801ebb01b58c835a3e50d00046080144d001734801e4e87480068080074f011168800408000c708000ef15a6b100900af950005a16835400622e0f18005a48f29c000c080116f015bb4802e10029000d8080a913001f20807206fe34000c,
  0x80268f00547880da0801ddb00089c800c243fa400046ff8ac002c039d1c00a60808e150007e0826c08026830029d88010194fe8000608715fd00012c801e0f546000140802c93012b38800c080035f00602080105ef500000604434c001413bf1c006a153948006209ee4c0022080085167c170800808000536159e080ca081ab9f00086480240804cfd000a74800e3398680078a6ecb800341aa5d00036d8087c008c08025ab0006ac818644b3000240080017b075e80807c080055100457880e00801f4903795880a80557f80004120f3000180803ab700b4c08140080025f23534080ea583ad400ac0805f990032ac803808070ed00993480d6043398000608012370681b481201ee76c0056080098500ae80803a08275170002648044035df4002808010a301674c802ad82ee000fc1a7bb8001a0800269091334820808006bb019f148020,
  0x8001af088b0c802408b1040026080079f017fe0808e3f614400680803599007dfc808408008e90987c4805a0804eb5001388805248eea4006c0816a330000b4801e08000ef547a4080687d44d000a8080142f0012a080a00803a27017ee082000800e3b0053e0821a0800b03002f64806603fd200026b0aa4c00460f13f800085edb4800dc76d7c00026095294006a0b9ee000a480b688000c8861c0000c080293f000fe8800a080528100ea3c8026080624100f668805208002bd02a44481b808092ad00112481f0080046304e75c80b608c97490000288036080284900b564800414e37400063243480018139038000c88d6a0008c08009771e2af880044aec8000081f02d00012080095f09f7548036080051b00d120801808002ab006670806625a24c007c3d1b4400540aad04300000c85ea040c70006489a0480026080002f08007f704e46d0022,
  0x804273011cb8815808031ed008998822608001cd00876c80560eda9000283398a000968f4b64000e0800e1d0bcee8801e01bd9c000c080332b03a15c80100806ccb002cc4806208374810001a0863c080083f06483880400800c11835188800602b1f40042080026b063c18801e0c80dc001e2bf3e000080840e130001d080c00806f65011f30802808000a3043f808048042a500006081147f002b2c801e049218007408175eb000ac0801808009890bb6308088080009d080011b0337810128080079d0090b0809a0804dd70345fc8204622adc001809eeec00440800509038294804e08061790019a08046085e6c00020801147042e90807608c4ed100003c810e0b2638001e08093e500d4948410d260a4000c0800c0700f944801c080032b00954c806e080800b00ed80804805b5b0008e08002f5029b5c8032c56e70000a08084af015d8c80060800137080017504245100200801aa700511080165ae3f40018,
  0x97689000240803f0d03109880600b4678001a0801c33008da4800c0800d8b1534dc80840800b8901562c800a4be3a0001408016f71cd2888018080470f01929880f6080ae05003a64805e36f72000420802f0b00060c801208008154fa388806008a8e800023229f400120803edb01a930809a08040b70009b4801407951c00104cde140024082098f00018c808a080b33f003ca880c040330800ea16a124000c2cb35c0026080289f04f7c081f01cb1e004b8083df070001d080a6080b69b0001d480060275e8001408003a900521080180800d8100cdc080242d5f380090080bc5d0004e8800a4ad03c0096082f11f000138801ebc7054001a0a8b5ab000008801012b808001e0899f4000e1984f000040800a75b32788803e08005d502d42480126484b8002445ecc000180800463009170805eb83f14001413c564004608006230025e08024,
  0x800a9f00253880840800a8b115e908062080957500424c80100799ec006001d9ac00361ea6200042085f16700003c813a0887d800100b77c8000e080565d004bf481180653dc000601eff0004a08390c500047c80220800b89942fa8800c080187f0043808072ad6184002608006fb049eb08136a499ac0332049e8000169448d401aa08003a900510081aa1cb87c004a0804fff000c288022026844001a080136921f2e0802a08001f301b184801e0f811000660c1df6d00000480ba69e71000060a3b2c0024042eb400660c697000a201b7dc001808056b1001864800c080224b00b284800c080849100025c802e3fbe50000e14390c001c096384009e0801d3f003be08034080010f250e18802008296d10001e880700898c2300001880420800dab02f10c801402c9fc007c076bfc024808032c90028cc85160809f95001b588034,
  0x2275a4006e4e888800300a59f8006a03e99400081a950400700813b1f00053480140d547c007e6de0700046080008908001f304ad6d01e00804643013254801e0800277007e1880d4080169f0030e0803c66fe38018c63ab7002fe080395b00339c8092084f879000190800c036668000cad384000460800c11298f1482043bd2c4008608001a508007610108e1004e4df2cc004e2eb1e800041532a000300800e7d003a8080080801d8708ce10801690fd14001e080040700f0a880080806c7d00de08808409659fd000010804c12f37800680800137013238829e080062f32d99c807e080426100045080380805461000d6080a608015cd00290480e608006fd006ab8848035e62800060456d4005e08000fb01b000801a1b805400342e827c009002e86c003c0d96740050024494001e661ff0001c080a2af0006a88014548470004c,
  0x8000674d75c4804e080051b023ce8801408037450088608022148d34006295a62801c601cc7401320ce298008a08d2175000054801a08086c300aa6081007dece000120801e71010d948104073004003608015c1002df8801e080044501a09c801c0800851881d3c80621c51d00004498ee8003e835e9403dc3142ec00f80ed1ac0052080089b0411c0801a3378640004088136b0000548026bbf7380004089130000e080006b088c7c804615ff480020080002b080026b0765e9407606000c00a40ac2340034076344002c081767d00057480280a1658700000c81dcb64394008808029ab015cfc822a06b22802563e47bc00c60801f4b000ff081d61d87240072080039700fb20801809b97a9000010808e0801069539f1c801418f66400161f3080001e113d9c0006080076d003c488054081a6930007b08012080004f04e96c803c,
  0xc6f17b000004808408000df00ff44800429ed4c002c70ee74004201d080005a45126400720e21d80096080042708362c801007b1a4000e08b1c7f00008080a808cc30031e95d31c00a2080263f00a69081ea0870e6b0000b480081412e40040080016f0c1bcc803e08031090133f0802246a304003c08002b300669c801e156a98005415e8b0004460632801ae0801c2b030cb480a232617801a00802c350046b88028b4df08001808003b9045ac88020159338000a22f4dc001819fa040014cc728c0052080017b21ec8880480804e0b00e32880322afb14010608005cf115c08809e080014b080050300faad006a08000891e2a18800ec0415401022fdc08002a0800a1f001de480b208000df08006830159f101223a29740244272a54002a0affb00006cf3b340066028cf800207a57a80010080024b70ad18802a,
  0xc5283c000e084f9ff00014880640800347080036d01f531041a05601c000202d6980004080128f0ca83080aa4553d4007e1ae12000588d91500012080004f091f14809608002952d2ee080a2180ec403e40814e7300081c8006274ff800502c2d98001e043d0c003605cc000066082e5fd00062c801838b1bc00103299ac0020081d42900010c806c0561bc005408001193157248040080073721782480b609615b5000028804008005bf034ab88042080017f05c634802c0800e710031f480820275280024080002f3c3750812223521c00182b615c0024084f17500008c800a0801a2106a2c0804e6cd26c008605150801de2ab03403d8080118d034be481fe4cef90006c0807415012528801ab8abfc001608006bb081768806e0517fc00120e9258002a080f293000c9480960800011105248807008018eb00187881d41342500002,
  0x83dc2b000174800e0809095004e28802e0614dc00120801ca30ae9a8805a08b7dc00f802137c013615de48037a076214002a080fd5500010080125134fc0028080529d0004ec800c080159102becc80120285f0000208002510e3b4c801001e444011459e2e40062080c2ff0004c080420802867001f4c80040a85c4002008330430002a480b2a439d0000c08002d79fae7880303eb30800500806e3b000338801c080016700ce4081ac08002bd00d748831808001f701ec58800c0832c63000160807008003fd017c4080e40802209000768806c080035f966ea0806c7e3798003e04c964022e080079f74a0708052027e3400800800b891145d48004080033d4b8e8c802608011a5024c98804e08000ad080010701c025001608029a70022b08014080199300651880340800c95043e60802091c3600054085c5a500005880406785280042080762d004a7c800c080a3db00210c808a0802bf9015708805a,
  0x81981f0012e08016080010120f2ec802c0807f87010c1c805e086e5f70000608036a6850400f8080327700134c805e0801b9d0050e88030bf4678002a0499d400086c8d640082c45b400006080050bbde6dc80aa08001b70138208286080024b3a830c81d6080080f017c6882da1899fc00ec08000bf02141c80482f097400343484a40060087f07900003c803e08003050c13e8802a0896a750000f48010057f6c000208028bd01e1708012022894001608008ad0313e080140803c8500731880f008000e301d578812a12186c00260800c6d002c08800408061cd027c3080249084780054080061f0bd780823608630b300022c80828af5d002ea08344110008cc81120b3e08006e080846100e74c8078080099b1be25480480800301034f94802805aa8c00020802c77012608808a0800097080037302777d00340800e3500228c801208013670083b8801e0801d230070bc8098080625f0109f4801c13d1fc0018,
  0x7a64a40048080049d004d54803c0c2c440024035ffc003a08004192e2f008020080334107bd408018a3e2f000ee0800511028ca4809c080b91b002b4483540801147015d7480905a7644041a080b477000180802603b8c400487eca94001c08004ff0f798c800845d544004037515c00ec13accc006c089b19d00003480480800df301c214801808067790009ac801e080020b00d91080103086d0000c0804d65030a0880b07e5488002a08002590105a4800a0800be1014cd0808c087a0a7000028801e08419bd0000dc80280800cfb154014808c08deb400280ce694005a06d290003c09cc4800e008005db0168988030d37ac8014a0800f25001d3c86a05595840024022a7c001404d8e4002208034f1057270802408001c900d57880560800083080025f0bcd7d003002f1f4000626d050002408003df08006c500467900540800493055900805808000d31317f08038,
  0x8015c514e9bc801e593310005408016d90f0d08802a0f75cc003c08631fd000024800e0800b9b005de0804c0800d550031c8801e0abd1a700000c80429c6fa8006208007cf007c94805a5d41900034080059f132b5880e01fe1e800a608009352ff4cc8206080050b01b19081b41f2fa8013e05a774012e079cf000a8907d0000be08f18c100005480f813f18c0066021e4800340214200054080336b00c79880568dd774011e0804ec100da70807808005c908cfa0800e02fdac002869d3d400064e496800080825efb0000f88040100010706c738805008075fb00da1880de08070c3002c5c803c06029c001e03584800240801bc5102980808436cd5800a008007ed061578803c080025f0101408542021914002e311520009e6dfa44002408003c7009af4807808702710000ec8022080f3c1001a58800608005e7280a1c802a080b6290020588002,
  0x8154c00b403483c000c0802965000624804208004270067508074046108004208157e50002e480d208006851f48c0801608014d50047648026d9e7e8001c080103f006ff080320806a75007aec80ea1ae73800164e7c14001e0804f3f0020708038080d279000c808064083e4c500025880306c1fc8009cd93260007208000bf08000c5099ded01b017783400320815ffb000a28828e08004cd018094800486a9b4002a08000c508001390ce401003c5cfb98002c0800db70a5a1080221c30ec007a0349180028080632f0056b8802016c108003a0a107c0032049430007008003735bc4108060080043f02fe5080668a1344003e08164030000f8812008000130800119291f5905520801e4910ed6c81fe55e8d800c0082588f000148800408006a300ffc0805408000b31c7478800602a30c0032080d9a5002978801613b8ac003628f0b000500800c9500277080126d5cdc0010,
  0x94e980048202978003c080d7d10037c0802261e624000e087e85f000160806c14a988009409462000b0080178d00188080b408004cf2c00c88004080232f052a10802a026a0c002a1920180098081f73f00042881c201bfc4009a02a18002a80315500222082c3e3000b148010080010709e8a480543c94440012133b00003c3ba19800080801709028898807608007c301cd4c8020080079f008ffc801c1181c4003c08013670045e4801408a612d00004481060800101013a888098047ed8003008053f50365d880040818abb000090800e5d3ecc00641938b400b4080058f3364448038085fc1d000044801008002770faa64800c08029c30014f480500be15c00dc4a037c013808003731296e4844c37e6f4022e095328700002080c60279d4001e034be8000a080044501b51c800e08003d76514a8801007ce4800541b43e00006,
  0x6f3ae0002a080052f08006bb00657d002608002bd034900801808032c9061250800a534d44000608011d11c0bf0804805a1e000328df46400b2031638004a0802be700c5a481c0029f0400bc0ae81400e80800a97080afc802a28000035a02e8800c0815b0b000b1080a803f6c00020081afc5001f00800408007db010b78800e0215cc00a608012730a7f10801408029a70b5df8800634cdcc0040080049300fe64801808024c500eba4803c080335f00075c80020800599043150807c0da9b8011a841c14002018d654000a0401d00074851668006003cb080006080202700337c805428d234011808c240b0000248182084697300046084189abd5000360802479000d44802644f8b800ac08001f71679a08032694c0c01c0080444b000d5c806208003f50088d88034046f50002a080015d1fc884802a3b60b80030091cc801100802e970005a88030,
  0x8069c10168fc82ee08061b50019b080da030df400de0800209017c6080760867cc00fe1ba97801180800de700f31880ce02515c00460809a9d000d20800c041868009e08055390023b480180800869002df480e44eb41c002a08007e103e380800407f8a80014620870001608017ff0223bc80120ecd00001408012312b835880160801eef0598bc8030080c8cf00018c80de0800b9b1fd0108198093060002008001b10116208324080109352ddf8831e080dc3100016480120805dc100075880b2097843300000c800c080018505c79c8090080d085000e1c8080068b6c0064080277f00e0dc808c41941c00160875100006081776100012c800cb7c1740056068e00000a080025f0097ec80480808d41003174804408063d90267ac802e089531d0000188018080396b002958803eab37cc00fcd88a04033408a9cc01221cd0c8003a080078d0330cc801e0812ed1001d88806c,
  0x82b3370001ec805c080089b0c5a1c803a088128000608009c702a84c8014196994001808008297a75fc800a206d00015e1563ac014208085f90003c0817c2447a800b8c21ee800ea080637100053480ce06389800100351d800300800139cb6fe8807a0807e290055b4805401d2c4007e4f213002aa6791f4006e0379a000061207cc0036080007f080015b033729001c08002c512e490802608125d70014d4804203cf20004656db7c0026120d58000a023b7400320820dbb000830802aa61cb400c40803b9b0006cc802008367401fc470d9c01220800607014488800aa07724005a080018da3c410808a0aa21400783ea4d4000e0805135031870801e080005908000bf034475000a08a16d10000c08002028acc00186388c4002eadbad0008008156830021d0800a084290b00011480320805437003d28800608074150023cc8040,
  0x1d60b800780800463003a6884da2cb524000e080bcb7008948802e0b86d4001427a5a4005a08010030076d0800408986cb000048802408001b108001bb0377a1002c08003a90067a88004080015108001fd063f01001a30485c000c080013708002d701aeb50054540bd4005a14db18007c0800c2f0037e0804808002a10773d0800203dc7c01d40809a4b00017c824c08020e315f29c8006080044f04b380801c08647800440801a050107c0800408006a1002448801a3ce1dc00760804d0f0003a8803cad0e2000567bd18c001007b9e4032a79a400026c080279b01475880460809ea1006edc80302ca9cc0002491d580054038f50003a7a0694002a082068d00166880505748f800365e34e400040c41340026ca69a800b80d7778004452753001e00800a8b024f10810c412f08000208396970004cc80dc080194900c7d48026147df00076,
  0x803bb904896c8128080095910507c812a080005313c9e0820c5244b800ac0df0b00042080247d0026348014083034d00006480180852d39000164804c080050307ad3c822808059d1000ffc802608100fd000aa08036414b44004e52bd48007809798800281359180014081a1d1000170804e08029210100cc80220800f25084630815802b5a0001008002b308002cf00a081000e0800cb500178c80282039940024080a9070007d480080800a3d02a3ec807659e8900170162cd000280e2e60000e080e0b9003e74808e08158050001988266088c20100001c806608011c3009f1081800a60e1f00001080040800a810015a8801e0809f4300023480240260f40030080788b00054c802a08e1ecb0000308044092f73100003880c0345118010e081069f0002148184080047f035ed4804e397f38004e02a354008c080011b07f99c806a0800455059dc0800801ea700042175a9c00420840ab100008881c0,
  0x321b9c000608005abad04f880540800209016840800a056334006c080254b0005f48024080146f035244807408483bf00040480240797d4001c49f6a4000208003f500712080e408000970b606880ac08001079f2400803e08024050016f4804ed955f80058092797b00001880724734e40024080234506d29c801e0800397006d5080ba397f4400cc0820f690002f4816408029650d2c148364083226f00041480440813c390001048016668880000802b1b0004e0802849002eb4802e307f08001a0e9174003a0800a4900369080961d436c01080e895c003805c6e4000618a2e80006080ed79004b14807209c283b00000880f0080050301acf8803c080539900d9f0800606caac00220800d81014880802c0803e05001558807c0801fe10061b0813402a148004808045ef00eb18801c03de0000aa06f11c003032494c00100800fe91a7b648012082b9b5000af880a2,
  0x8008dd003da4804e1493b8000202adb40130ad3a9c0014080a34900052c82b61a085000aa08006f705ecb480040800e17009d14803290ccb0003c187948001eac11ac0070665c34007e08002590486c0802a0d1364000608000b508002d704a821003e08005b300337c80dc0802e0d002364832a08004bd00bfb88020087371b000038803a0803d43039954806208006830399a080280800095240990c02c056a58020e0800e2f19c5cc805c080f5b700229c805a080ada1001db08048d92b2000060887c910000ec80be3965b8002c0801f850369408070084c7d50002a0801208003a13c53c4803884f93400403f173400bc080cf190056548064080441700038480960800053386ee080a80801b59047610801802e9e0025a080085102ef94801e220fd0024a022fec029608dccb100001080280e2920000c753df8001a080006108001eb05e75500120802d9d04b010802a0acb5c0054,
  0x80b95100041080d679409400aa1801d004000809b1d00945080fe080114701330c81ae019728002a080326301d91c80060a87c80084080326f07bd50802608046f90029cc80400645840044081c4630008cc8082cd03c8001e080bef30098ac803e080149900aae0802408041650094e88030051968004608081df001674800ec1dcf00042080277f001804800429e734001208001fd0196e0805a0800cc75e02cc80a29b3208003808b25df000038815407d5b0000e08077b300081484b669a8f8001608000e53911c4809e2064a0029a08ab88700009480122b7678002a08002ab01799c801c048ec4003c40c2e4005a63dc50012e0801a890dd9748088080f517000ce4801803b79c0012081d5db00051080800803e2f003bb0806408013490026e8800e02198c00041dc1b4001803c75c003e08000471b944880046a4610001808011a1070140804e,
  0x8098830001e4803a08028130e16c0801e49bb7c001a35941000881d5a40000609bb2c00480801115060dd4803004aa24008603d7f800ee0801ebb00228c8332091ea3f0000288372081e4250002a4801e080a54300581880fa25fb2400200800d0f0053e4805808006c57f377c808055a3d4003003c694002a1561c0002208000894ea2e4801a083b06b0000c880460803b23016224801297def8009008010af1c3ed8801e080201b00330c80060800455006e1080a2163adc0068481bd400d871bccc00460800551034620800ed486dc0010080016f8aadf4800e0244b8001008003c70e71f88030038d480042080cb99000204801811b35c0006825be800240803cd1003c008014080a2a90006b880220803ea100054c802408175d50013ec8050080064d02d7e4800a5e57680054080007f020730805408038d7000978802a0800097041424806c0630fc00b6,
  0x80316d000ccc80440800c83001aa480460804771002c88803e2476b400240aa0a4011208019db1ae710808c01ecc8006603cde4001808018d70d5c7480162b3ef0003c080ec4d00061880860801357019b4c823e08001b72b91d080148e6c88000a08593150000548056141a78006a080150b02f184802608072110002388006036f94004c080110b06b4548026180008002e081ef890002048006081967b0002d08072080d2a300081c801e0801297035e50800e04882400ba08007cd083840809c080b8d50007588328075b28026c084139f0001a080340803a1f0036d880186f69a80024087f00000e080d96d0006d4801c0801505003ccc8062098d2802f2ada1bc001808665db000054802c08208c90006ec801c081075100074480e40805dc1000414802a080006b08000a70324d900201a0f08001215985c000a08000590bdc90806808006a1026060805408006ad9cf808803c070cc00006,
  0x754ec00300816b4100012c80661d9478006c08014cb1bee50802008001a5017d10806c08015432745e8803a0a93ec020036c7340082080001742cc0080320801d7d009d6c802a084e28d0000b8802808bea80008333da800580a46e800561a13c4001e042f50002208002e7d6f224802a0ca5a80002cc06a401de080001d1fb9188108354c78001a1673e40078023e4c036403ae54007e080017f00a2008072080015b080016108b92d02c6080cd3d006610801681d83c001208000c707efc08068080876b0003d08076368c4c000e10000a309d17880720801e4d003af48046080008905f4788014a2ffb00034049548003c0803991010ef0800e4e5f54001c06db6c000802d8fc001c49a5bc007e080002f08002510f4bd9006e26b7b400ae09e4a0003438ec080176021d6c0090080062b004654822608001852e722080ea,
  0x100002f0c2fdc80020800a97008668805a08049e100039480060a5cf8004e77991400100a66a6b00000c80920800859008bd8800c4a0db0001601cca4004a046850000c0802a55001f18805208001d30187bc82720594b0030c0835ae90004b881cc080071f0364e0814608023bf0057c4804e08000df1c7858806608017e9006d34807808019ab00140c805aa69e2800241fc70000160800e2700885c802608000e904dff8802a0758ec000c064ad4003a0aa80800843800003aad360805408db48d000018804208022670017648090358bcc0006080f8350017288054080046900d620802a29c7b4002006d55c049c09703c5000024825e080022316c00880200546c800fa01ed5c002a0800c4161ccb080620800e090225748022a092a8007e081c7350011948018080358d07c224801a0800de76f6aa88072081342d0000c4800a035fd00006080062f9d59548020060cec0028,
  0x84bc5b000048801a04661c00220882247000060804e11c6dc003e03b378001608008ef00534c801e0804285024c6080120801b5905871c80146073e4001608010e701e5e880a408000e3a2476081bc08021850064188142045e1c003802132c00120858700052080005906cd2c806c080275f011dcc82661fdd8802860800a7f020574817608011d10bb8708042081c54f0000a4804c0a2aec0014089cafd00004480460804f75000300801a080098f0c452c801c1a1c840098080e2f30026d4800a1df3d000080801345221fc080100559e0000620fa6c004408193b5001d2c803c080035f1a1a0c80040964bc001a17a4e80060080038b23e9d8802e08012af02450481f2080a37b00628883ae03d734013eacc500034e0b495400420800089073aa0800c1875d800080aa4380078080e0d700011880549186e0001211080c001002733c0018,
  0x8019b507d438808e0800c3103d2cc8170081f0bb000e74811a02f52801a208002651ffbe480620805455003190815a01d2440014083e0110000f4808a0802ec3000580800a08001cd0c9dbc806c0d3af400541a562c00320ca20800b408004270602e0802408005b3ba82b881ba08869c3000024807e4e1818009226769400722b4060009a18206401104e1c640240080029502b17480340800d3d006684806c080102b0023dc800e08012cd167bd080220805fc50005f4801e0800305006330804a35ae5c001e035060001c08019990173b8801208062fb00066c803c080144d02313c8018029ebc004802da2c00a4836dd4037220512002be63bc54000a08010513263d0804e22cfa40032603970001e0820d6b0006f4803a0802a7306c7e0800c03b8f8003608078ad00078c8030b1758400140800f4f00bd94807058374c00060800ec30f1f688048,
  0x1d39b8000e7f18340540080c3ef002e84802a0831c43000988800a0c63cc001267a370003e080015d08001bb0bfded0078255f44000408014b10019ec801e080003d0a830080cc081f79b000108803c084384d0001508074027568000a08019ed1ff9bc807416696c0112084032d000138809e08005db0f001c809642a480010c08072b30003488018080161b02f928800608008716e15f480cc0802ae3011a0c80060809311000258802a01e81c003811dd3c00780804273000544803c0d92f40018080ef2700023c81d20804c2100184880480370c8035a080009d08001010463bd028406652c003401bb7c002c41abfc0022080013354f558801e080621d0135e4802a08003f500ef58801408001df08001f7048b8100183857f0003c0c8a0800780801bf700a658800408010f3046fe08002080028701ab4c8022080430f0304c8802008003fd011b48800c080835100184080ee1331340066d5517800f8,
  0x9b4c580244035490003808001390304c08006080166f2d2044800c0253540048cb7074004e3607f000d808905a7000040802a0711c40012080017f00b9688046502734001803f0cc002a080050905fec88096082d54d000aa480320e33380022080d279002ff480a21ce4e0004e0800f2500135c80480801cc9098904802a0802777029ee080a8080c4990019508020030310008228000036572f4823a0801aff0ffaf8844c34f000001c0b3da8000208004bd00a13c802a0890cd70000d080040802ac5040fc880a20813ae30004ec80140f763400040233dc005652b90800720805227000fa480107eaf2c000e02d3c8006c0f74b001487191c002600800649031c00801808015d7001210806c0800d1f1b1e58801c673ec0002a2ac54c00023fb258000650dd64006404bb4c003808027a700905c801c2a5c94008a,
  0x8025cf0013208020088b1930000a080700802c0f009fc0801a080082302ffec80c4d61a54003808011f50664cc803408039fb01d7e48024080028709e07c801a09e3473000010813205558c010cc2dcfc000c0800053396a5c804a075088004e0630d4001c0806d39002b5c80020daab0001c082af430009d880d25110440096064fc802b40928bcf000040819808005f3058ed08072080c221000e2c840608197830002a08006080085d00fc6c804e080057756b458800c08010af1031a080020800f53007ad4801c08005cba7b23c804ab999b0001c1416d800560855e3b000044806a03682800060805f7b0194c48066a8a080002401b0d8002c6918e0002e049a94003e0801079004a38803608075b500755c807c080269b023fc4802a0801db31a5d108180abc33001140800359c56d188020636ea8004642f45c00564dcf9002dcb5b5f800b27b1ecc006e,
  0x800a7506982880180803c89000c78804a959464001008076db000504803c088de6b00002480cc08013190272ac8030323fac002a17ea1000660815c7d0008dc832a06fb1000080803f7d0008e0801608000e300fa5c802c02a014006a033078003c080720701a7f0801a6f6bfc00484c3cc4001e01ca30001c144c18001e0cf9cc002a0c2b6800620802ab9006e1480545580dc00ee08018e50a7640806c08004eb00b47884d008017c900375880480800e9b1b3d288040d75c68005c0818efb00028080ea082a52d00013480d80801ee30a030c81ce0800745abaf6080d208006f10d6324802a04c3e800220cf9b4002a0800841a1f4f080309c771000721812fc000863dcc40034080cff100546c80122b8db0004808076b7002fa0804808005290364b0800608598790000b4801208005cf75d9208038080013d35933080823a376404880818c970000d4805e,
  0x801cf910e1f8801a080055100cae4800493857400080800b2305380c801e080040f006430800633ee840040080385f000e1c80f20c6ec0001843ad7000520809319000924801408128e300044c803008082b1010ae4808402e7fc0106106650005c080c8a1000d8880d8023b1800a81ef188004808006d3160aa880c002289803c6080d4630040ac82f4c75f7c00042c30c40014684d1c003c15ccc40022098e08001205805c003c08001af0c330c801e080010d656a30802a0807f130003b48012035d18000808019c70599d8804c0245100024080017500b83880140800161109640806408001c95a8ef8807208153350002ac80120547b000300801b310e529080e40818ffd0003d881820800257080063d00f43d0028166d4c00540741fc0002752c180076080130d0011c4808c080013d3588a4800c0800f2512e8dc801e080907300019080288309a00054,
  0x13b57000420fb09400261719e0000a06e544002005735c0018080298f076b64804208005770156b880420806a2b00044c803c110d14008208030a903c07880501e0de8008e49fa7c0030082351f0000b4802008012c1002fcc813e02f300025008001ebbf78a08074081865300068880c0208258009010526802c408483df000170803a0fb52c00c208005f300450880040c2cd000180c64e0006254511400161253d000321ad07c002808005092fe6ec801a3af0180022080a81d002f4c802402bd640006066930000e162d34006a080010d1431c0801e080002906eb74819a026990006a08063c10024cc801e10000170a7940808a08023dd003d74868a0800067080008ba09ba9004e0907bf700003c8002080040908e6b8805808000c503e328801e0800925042edc80120800293042f4880200803167002878800a02e284005007bf34005e,
  0x5f8ae8000e0880f5f00004c804e1cdb00001c08001cd01d6288030080e9830002b880fc0800ad90098d080f8081e8d500058080ae080120d02deb480ca080526d000510810a080018500e074810608074fb0018f080b406b7a800d4b20d60005e080259f01a58c807e084fd8036617ccc40072080006b489ee8800c031ce00002c5bf04001233a7480046080112d00bd9c80261564a00084205aa800120a898c001e481d080016080100305b02c8284201ddc02d405fafc000e83348000420ec6740046200000d3f6f30806802f060001655d8140074c3d19c00120811677004bf8803617dd34000a08007d3560718805615a21c000c116aac001e01b328003c974c300184cda478028408bffff000020801c1a2ea80012ba09cc00541c1d24002a08005cf0051a88024080006d0ede408288,
  0x800c1199aea880fc0800e57006c008044080346900a89880f0081c2830004d88028082bc79000078801808019db017aa880369cdf2c001a080cce50003f8800608757750001048036c400000118081a0ff0003f0819a08138c700031483d208035bf000998801c08003d70576c0815e080052f0e769480640800dab5c810481860806697015270800e080013d1076e4801c0c7ddc00380804e2b0036f48042081b4d500132880582b3d58001e1f0dac004e08001332248e0802a0806dcf000b4c80328ee3f800ee0d3d4c006e083166300005080160803a6d0027cc801a0a4158900001080045beb28002608002570191cc803001e0bc0154080aed10009e4810808000ad06b5748404023b0402b00800eb70051848014beea64001e0a29de7000008800c080b7d1000140806c080cb09000508804c080215b03c810803c1296a8003201b2cc0022080650b00603080060801faf00123c8050020564002e3b63e80078,
  0x8008050022b081560800fa100216c80c00802065000c9c80420803979005fa0800208041b70003c480160801625000db0800e0247c4001002db640018033f0c06d208000a30304208024083748003608055e70040bc80a808041210050f4803269a778004208822770000a480181c0234000c9558c40012080222b000a48801c0800029080013d221eb10020081c8fd000110804e082a47f0000dc803608045af03f05880f608c56400180803413004a0c8004080fd5100045c800c0303cc001e019b90000e05b064000a080441700126080420819817000a14801e0803bcb0049208080c3ab2000480801ca500ce90802808000bf080028d0834010048100014b0a4af080320d061c05520800b930d5448801c0821dbb000150801a0801763000ae4832e080003b60312080bc080044f0066f880300c01880004080336b008c4080200f2d8000462b2bdc000608003f100dea8802a0aa8ec00120b0310003c,
  0x85e1fb000078804a0a91ec001c04e84c0030080079f003354800c08053db01f854804812e6940080083b4b900016480840ba3ead0000048012231848001001b3a8001808000c70800557025ba9000208003714b24c481020882f21000080802e08004a9015d5c8174061ddc0050080090501a48c81da0800239080028300722905b2080025900938c809c063314007004365c00020327e80064080029500fba080840801c3d03f198803c354660001a546d0c000a08000b503c348800808caaa5000088805a34d3cc0004080071f2f1aec8074081034900028c80165757d8000208000a7023984803408000c702c9dc801808d77400384caefc008a27de0800060c3bfc00160983a0000c0852bb3000198811a4686540086979b280028084df800320812eb100020c80100809f7300cbf48026080c15b000b48801035ebd800960800a8500eb44806008009f5a86cfc8006,
  0x81801300030881440806f8500ca708424080fc01001308805a08fea40006093b92f00001880560800d2b04d6e4800a072c48005004e2680078088e580004080486d004110802c0d30e8002a13eca4002806daf4000680a6d8002c081c303000e90800608015cd299dd480340800551003d5c80f20247580364080061f0fddd0801a0692a40036080096b145db08010080045d1d7cf0801e093b47b000024802a08030d105d0c08030080003556bc20805c14ac5800360801e4d003b14805808007374ea7f480300801c9908486480321e3c28002a0801ba7045b5c814808044a100308480b6080031d00536881c8548f7801c6082387b0004bc805c34bd4c001887505c00280805d5b00aaf4801e0863ffd000048802408001b708002ef0101a1017a0619ec005608000971b178084a80802ff903ec10800c01f398004408013d90061d0805a0804bdf00169480360c2630003a028f5c0012,
  0x80025101182c801e080094fc5ad68805a0800dff006c5480420800e1d00120080020eb24400762cef5000fc0aa5c80014080d20d00875080a282ecd4021a0801f99023b68800c3559e0001208006470167c48036080170f000f9080240a86d800140b64e0003406e868004e080052f008304804a127648003a052974017a080352d001c20808a0803be10495248236ac2c20002e08007c31192d48062080a0610028c080f609312d900001c80ba08623650000a080b202a05400180803d2d00930c8020199d5c007208003fd3f3b9880901845b80046080074f046af4803e505e80004c080207d135498815201b25c002299db0000b00fe7a000541f51e8000a080ad530040bc802a4491f000080804799001580804c08132410002b880020801b6503d0f4809408170ff00072c839008c2bc000212fad80042022b94004c08002d707712480c2,
  0x803b21000ac880121b11ac00c00800061080048106444d003e096928077e091383700003c8012080026b7bb928805005e79800e823854800720802b6902eecc800e0800a3d8653d8808208001610117b4806008001016c147c8014087c9ab00007c8060080127107cc5480164fcf200024080699700c49880500803847000da88024080214900e570801c05e1880074a947b0000608001c92dd16c804e01edb8009c08fc09d000010800a084902d00009c803e081e9170000a08030096f80000408011d103b1a88056080011900d48c800a32f9b800680a92a5f0000088016080013d08001d3073f45002c0817ef9001f648006153158007c0801f85056e20812e37957400f008008290ed094812a080cc59000b1081404492700078059de0004c845f88001e0bdd8c0080069f5c03de081da670002b080604fb1f0000608059ff0002b4803002b9cc006a080006508003b903f9910036089278300006c8078,
  0x8002e309d83880100804eaf0081a880ea081c3ed00045c8056080174102270880541b84a000460e8944009c080004306bd0c800e132980001e377ffc005e178908003e028c3c001203cbc800427218f4003608152f3003488801099f7f800240800ae70018f08030080005308000890aeed1007e08004ff1d6c7c802a0800bdd7a706083ce0800c310022ac8046080465d03421883920807a7d000eb4808408157c700010480b20800607006378800c08230990004b080081001000022267ef400320800abd003d4880ca057b7c001a080a1c5008c50800a080051b00cc24802a04b888002a0801b2f0088bc807e0800bb70026e8802c08353e100038080061ec224002a081a57f000160801c0801273003c7880540883e070000c08018080006191fbf0802a0806689008a0c801e08000890800097466681000c0855a800021591340030080099babce0c801e0369b800163c0dec004e0ddd00006c,
  0x80a5110005f4807e04c2c000cc08004ff002ef8801808011ab010b18802a1f6bfc000c0805ba300a74c81d604a1e00426080de5b00624480240806aa30025e4801c1a664c006e06ba880078080a6c9000298801603ee2c0014081aff50006a4800a080007f05cb20800e02681c0058082c2ab00009c80b60391a800a02ef1280134080279d023c00802408005d50337b8805e052e9c001a287e480048044f98003a12ab5400323e4560008e1600bc003c09c84c00360800a3d009ae0802609c614008e2c0b3800ae0800119547df48054080022d19fddc801a080058f0136c080103f83a0001e0a9ff0f00000c8068040654006a080037301d7c080f87b3e30020e01ce9c007a02e040023a0801db3002b0c81f2179d6800b857d7880008080c78002849cb180068080509300a948801c1d69700074,
  0x31482c00200801d990c986c801008009e315b4e4801e080035f009b1080540801c4f007f68803008013f9031308801e080044503c30c807208018670fb688802c0800a750f9f50800a0800d0300cb1c8018080f6610001448066080136d17370080f001c9e00132080010d00dd7c802c0c226a5000004802831698c000e08005152ffb7880180800bdd4fd6a880100800655002d18801aa157a4001c0800329351cb480f80800fa7071e948070540c8400b60812fd700010082b8080059f0390d080905909b000a60814287002bd480300ae12c00f00801bbf00392481fa07d27000960ac894001c0800f47376adc801408ddb310000748042080c4f70030a08022092d7b900000c804e080446f001e00800201f73c00c40809ebd001d34812c07824c00a4086058d0001c4806a0800061066000806808013670085d0801610958400241ce7ec00320839aaf0004d880fa080074f016fbc800808025270212d480243ebaa40028,
  0x80011953c748803c081396700021080185cb38000060800709081084800e0e2148001008593c90000a88006022524002a08002410c5388800609a7d1f00000c800e0808995002ff08058081495d000f00804e95da8c00a408009f73d33c480760821eab0000f0804ed943640024080006741856c803c0801877000b6480320565f000240800a6300656884f015b0b800d8080035b18bc58802601c5ec0010020ab4002c0c0e1c1000004801808011ab001cdc802893d29c0006080169f0013c8800c0800761039d50806208003df004ff4802a08a90800220aa51df00000c80e63b0ba8012007d27800520311ac0018080235902a984801807e47400240d56e4005005a1e400340801c3d0aa60480260808e7f001828805a0c403c00ca08001c10131a0812208039e500238c80d20801915019e888474080bf39001130807c5b9bd8002c08011e71cc9c0804c5a3ac8007e,
  0x13c044001a0800503311b6080640ec7d800fc2bc6e0004e07c11c001e0549d8000c08003470fe01080840815a690004f880920299740018022ff4003c338014005a08150b500014880100645a800d4080153700f460835a17e2a4044832325c002c0803901003254804609e50800860972c40006068c20002a1d3e7c004603714000503a44e00046081297f0011948002080015102b030801e988f04002e0802b130006a8800c080005308003f509e8e10098515f3000160820b970010d480060ed648007208017f30025ec80085d82e400100800755b67a2c80721000013080001f0f8a0100ba6a7e14007e080062b035c70807408003e5007468803c08004b1754bd0842c4a108801aa27e464000a0adf10007e08026cb002364803c08016f71e8034803ec89a80003a08006ad138fe4800c0807d3300c2dc80320810b89000c708034,
  0x80036d0ebfbc80420801369001710800e033ebc00420801855049510805842da40003e086527b000094800a0800493042e10803c0eba58003c0801b59075b40803608001672a630c800c084b6c500003c80540da25c004e04a65802540802479001cf080c008068b1001810823a05335400461871d0003c1322e8003e0fb5ac004c08123df0005c4803e08615f100002880700ecbc80014126ac00046085a4a30001148006082f98000c080521f00069080d208005c9b0d5c4801e08016ed006db080660800209080043f0180b5003c082156f00006c804e0804d95002c1080360812ccb000114802c08025cf0196dc800c01985c00340afe84001e08000fb120ab081a004d9f00112080ebb100011480500802d1d005bc4802a152f7800d60802e5b009d5c808c08034af010d0c80460b296800600801ecb003ac88134080003d6d030080c608013ed002d8c80340818b1d0008dc80120801639001248802a,
  0x8009a90336e880160806ffd00189c8012a947480056088b369000094803c08069430003ec8012081474f000770802e08050350003b480f60800751323aa8804408e922b000020802e0800f533af6bc801836945c004ea04538005008018850028788028080061f030138801ea3b90c006808000d302b7a4801208005a701df68805a0327dc009c08009430bcf2c804808004c10116d4819e080094d289be081b4334b1800fc08040df047d00854219c8bc0010080028d0391a480120932e800200802eb70006c8807e08009e311290c805a08023e3005ca8803c09a1f00016080038bb99814801444c5f4001608071db008df0802408022e50038b880308c9328002c080059964273080ca0801de1000b64801e08000e508001e7033d8100140a8f297000008800ac6f4a400564ff4980018034528001008000c709382880b4080220f00906080f80adc90006a0800f6b00234c815882dc2c03a8814bac0004,
  0x800607025194800e279170003c1796a8008408004cf1681f0807604587c0008167114016804ac2c00cc080759100ce9c80f0080215b001b7c8118083aeb5000084845e080033d00d900801c08000e31cd38880120b400c00020460a0000408000df09e7a88006080023b00918c800808f8b40064080010d0bfed48014081cf99000f0480640d2f0c012212748000ac080022d00f7f8800c0bc79000080d6100003002b720001001c68000180804ce100471080560836dab00043c802808113dd0003e4808c08003df00d7e48042080090701452880fa080007f022074805004c25c001c080eedf0019a480423d84f8003c08000fb024a5080060c1674000817b25c00780804bbb01950480342ee30c00a40810b61001e5c818404986c00482d8db40030679fd4027c096f3ab00000c82e4080b6570003648036530d50000c04a0480018,
  0x8cf57800fc080be9f009430800c0802e5b0049b88058092c28700001880a20809557001b0c81aa08000a70629d0823a64ddcc03b4080023b192ccc802a02a6c0007a0676b4004e08007550e01508036ab0fec00b4d1cd44000407a00400180800f0d0eba348012080001d08000c10df2010002819c5c00b4080028301e9ac802a08480790001c0805a17844400240803bad000c948036080e01d00468880a008043af0007688008031f480084028d8000180810cff003a30803608014bd0443fc8024088652100011c80460872a7f000030805a0800fa30037ec80b0043de4000a080137b000c1881e0808ff800f6a4ed7c030e0800119149f2080d01fab80017a080031d00c9b4803208083cb0019a88006085db4d0000ac8018080129718440c8022085899f000108801408051d3003f80802a92bf9c0076863f4000383356b000640800c2502ec3880020805b010030ac801223a220000a,
  0x800b99002380800a1425840060080013901356c800c080017f08001c100b0f5004a0d1000009c028bb800163d7cf4000218b36800b208009d90068f48024093f3f900000c809c10710c006203c1f0000ccdd5180054305990004269659c000a08000fb4d8278801e67707c006067a8a40080080033b03260c802a0707d8003603130c002e08000a351d380819a409b7401ba0807e9b0093788006080025108002770081fd0092162548001808006cd0041a880340801ea115f63080320801b3b02056c813e0801ef703365085b0021690004211556c001208037750070c8800e60f014001cc5f634005408002dd17289c8006080177702bb608048080357d014430802a0800c619c899480140bb6640028080056500aecc801a08000bf40f970802805a3c00044120b48003c080065b1e28c08016084b55d000384805c080cb590088fc806a0814b190033788020,
  0x8000831b8aa88008162e1800100a22b80002080e0b70005b4802208036e902c46080069bc9040002080d5b500025080344d1618005408030d70005408020050000002208c48c5000024800808053e900118c802808005ad00b55c801204b078001219485c0086081023b00029880520f64d400087378c401e008216b900036481b0083790900054483fc08005bf386fec816204776800100802135001f38806c08000c70800313020e81002a5259e4003c080fd6f0013a4803c080050b16a34c80180801ae3007fec802c14b36400300b4dfc002201c7d0002625215400460801607003ca88006019b3c00480801d690024cc8030080113900b634803e0801615015a40804020e8c000060844c5300003c801808047c3002664801e08023a7076578800e080299b0405bc8112080033d1843c88006080041b02b7ac807a080246b0087c8813608007f7002c4c807a081089500035886161adf24003e,
  0x3f25bc007e080017b052080802633b38403100800cb900849c80ba0809c230002a080c0080003b080007f04b9610032da3554002208008530034c880146cc0700012080a141002efc80160800049033300803008001a30151e08042080135d0b6cac805c058cb400660800c73001ca880100805c290037f8803833bc48002e08031270222cc80665f77e00012080038b718e3c8044dbc5d400240a0bc4003619d6800024045fb8003c0800dd31a8fc0807808008331d0e3083f6084a2970002b4805408001c90082948408046b8c009ab5f578000e4992040064080023304368c809252447000520801d9f084c24800e9606b0003a04f0a4008401cddc00620473f0003a08000c7d8c624801816a8d4000608066070201c0802008004274c5a00800c0214b80036157a3c00880ba0b40030080011505340c800653940000202515c000f4,
  0x6bbfdc000453dbac00500818e4b000094802a081361300016080186e7b9000489ff1a000b808043930229b081700296f00028039f00004e02c8bc0036085248002c083a3c10006a08040929a6000bc39b7280094024480040a338dec00247e9ecc000c0806703000244803c08000b51a95dc800a05e380005a09ae8400aa080246702c6c88046090dec700003c81bc064d64000e8b2f88001809bc18001c0800827c25dd08012024474006e072430002aaf28b400f0028064003a877758003c08032cf000630804208002570800329006bc502120343d8002e55d0ac008a08d3915000018802008019db0018888004241470000ea3a0b40006041fa8003c08000bf8cbe10812a08004cd5ef89c83bc08000e506095c8018080679100b7f4801608002cf848ad8800e08053ef00310c804c0820fbd00006c803c,
  0x2062000220cae9c001a0805d47007dc8803002b9780004080002b0a8900800201eefc00222c830801fa1012f400220807aed006d8081c441de080094080095922275080206b0210001208009f700734c803404778400aa08049e70124308016087cd2f00018c8080080010f08001391780cd00f40f1fbc015c0800e5d01fa648254215d640016369930002a080025f0d1fdc811601a59000580c2d6000381174d000220806ccb005dcc802c08023290007fc80ee4f9bd8002c0800aed88a7a0801e1160240060080153d005bf480dc080667d0002948186081257d0010e080260800115080015101409d006001eb44043c04290c001e080019167c1a0802408015d70408d880425891ac002c08002c50085b48046080094f028350800801c0a000ca08018490249fc80d202f0280026d1b31c005202ee4800b401e09001345f55380006,
  0x3f6e4007e848190000287d15c00520800cc703eb688054080024b046b6080140829d8900086880de08026d5025a44800a0800f59253c08800e0da7f4004c086b0cf00003c851e0683f800f05c8d48007c08000ad08000d31499a1001a0f440c003602524001bc08016eb0014d8803c08000f12ed6b08010535f500014082835d000158801002b368004e0800d87046d04800c0800565025b0c80d22a1890002c080529d0010d8800a08369c10002c4807808004cd08007d3003b35000608355990000788014080144d0a7f808004d031e8001808002d72ddc38810e0800377007b548024080028319dde48018100a4c002c0836a090001b480100800151027b94800c080075709e19c801e08001cf0730c8805065b9b80022379cd400240495fc024808010690d43cc82e008068d70125ac80f004482c003c02d744007a08007b5076ae08058080015128b9f08098d868c0000a761f040026,
  0x9c56800460801b371a4ec480960d2f00002a08057a9013cec80060806e890007208018080834d00075080c60800aa9092bbc804a28913000be20e0ec001a080032908003b30155e1000a08b86f100003c800c352a04000c08000c737a9ac803c7523c4006808008bf1142cc808e3041e8003e0813b0b000124807e085c2a9000080800a08fe6cb00002480200816c0f001f54803601e040004608002ef84e7b4800608016d90214f8802a08002090800737008bd5001205aa50000c01a7d8001a71716c000421486c000608003a901a1f0800678f114000608b479100007880cc0601e000740800277124238839a0a85940030856704005451474c00c85e3b7c016e080066501c43081206412f001300789900008081473d00082080b80604b0004a06a9c400643a7fac002a08008511cdf408048080022d009f3080300730500044044168002e,
  0x80b755001e70800c0804c33006b688006080222500535c801608000130d6c20801e0803f7d016ee4801e0dbf1800320800c9d00b294809c080152900277c8048126d6c003a0800a3d17bd2880060800a9f00179480861b29f000340800cfb0fe17880505f3d6800b208342e900009c8078080244103ed0c841601d3c803d00800815bc45588096a580ac00120b6868001468b85000f408001f7055638801a0801c33025cb4803408000590345e48002080011908001b70182f90076083ea7f00003c80081ee734006059410c005808017f30e6ea4806c080290300102c800208009f7325700800a29f2a400086bcb6400b40a945c003a081db09000300803610000472d5f1c802a4a1cc0003c08000c5080017f0170b9006e01bcbc00f6082e1390005008084080f8d7000728808422b97000e4128728067e080535d000a2480400801a51019524803202e7d80010d2eb98003608003ad04779c8002,
  0x3d518003e3633f400460800335004aa080d20800ad90ca8cc81b078afa401040803277001904816c080022300a0bc802a0801b91046a28806e0802eb705a514800a080002b3033d88012080050b00612c802c08012fd000f5c804808003c700406c807e0800de731e0708210133b5002ca079a9c007608020ab001950800c7b7ae8003c08008f9002ac0801a04d0cc00045d5fc4005a0860a6f0000308074d2df780040080494500f9488024080007108003d704d16100860805e21002f7482bc080c347000d148006032130002a04653c000c0a033e700000c8020080134300774480540b7d5c3000004800cb82b4400300800167103864800403bd2400480800de500f6b481c808009a900549c8002d19f6800de080401b000554801e15e56000820893f6b000024801808006ad0d11848092bc96a8024a08011a505454c8080080570b00b63c81720801c4f0008d081e608006553ea2f481be1f5518000c,
  0x8a9b3100006c803c080183500270c81fa07f07000c60806ddb00fa1c80a808011271a1274806c42178c0052334668005a6b0634001808006d32ace64806c5529fc01ca08000b308000c70591c902ee08004810103c4800a01e1680080467b1800be0bfcdc00742ff0b400e408005d18a9a04803a05e038001208000e3080017f20cf950018080034700cccc80440800fa318a8948058084aa4d000174801e2923b0009603fe04000c0800233080025106497500bc0f2834001608024d901b468807208000a34b5d9c802c0234d400521d350802700d9ed8036c0800ab500393080180817c95001260800e072f94003608001b10083f8804e41f794012cc247b4005445402402200820dbb0002dc807a5728a8001ca768b0003e24179c001208073c10006708042326d7c001008148550001a4801208000ef08002330ba8290050080067f6e4a488048080071f0029688028,
  0x8014e718f240811c0a6a62300000880ee080489b0003b4801a0803b8101002880040808a5b0127b0805008047bf000d9080600801e4d0888d0801006efd0001e69f804004a099757f0000208090044d8000340825a630006488252080d315003ec4800208262c1000230801808092570098c080820800dff004884801801d6940006080430f00120080e0080028700a1c080180800503004610806619474400965c3af8001208043570007cc800a6af26000a2597c6c01700800c890022cc82bc080092b005d54803008050d5004bb480261001b4f003f88804c080005902e500801855eed00038080c41f004360803c0800b1b00195880600800c0b0096288082031ca4011608011fb03de88801808006b91cc6d880ca080074507ba2c803c0801c7307700480aa080046915bc788144080293f004de08162879f1c0016080151f07ab508038080026900a780808e035c04003805e49c0010123cb4006086cb44006c,
  0xaebdc020a080013d080018504884102a602b41c0044082405b00073c80880a2c54005a0800089023838807ed4dec40032080152b000c08801e41170c0036089e9650000e08036047a440004080122b0ea054801a0800c074cfcb880480805eb7022a38800c4a2f7000ca02e4c4001a08004a305142880b20800e17394e2481fa0800c5b08e4f080e2c8bf2c00140df82c00300801a050015ac8016133a5801529e5dd40048034abc03ac0802a8b0033cc810e0b2e3000780800a672752e08020080202d15e720804609b5d400081b6944000c6b78cc001e289ff000105af7b0004a15841c005267c638006c08002416042c0809e08000adc6262c80040528cc01760801d870e437080420807597000c1480ee08000b505619080320386a400520800641409ba88158028b880138080119b0b4938837026c5c8006e08244030000dc8046,
  0x800a99018098801c085f03300003080022af6bc01320806fb500d1d880a008001af031f3880b45f00a0003e0805b790039ec800608028f70a7c68803608016bd01097c802a144ea800060800115238304801608160690022e0808c08001c92ba0a881542c886000c60800c0700164482be0806887000a98801e0800a39506d6c800601c9b000200b8510003a5e674c006e2a14c00040089040001e0801813008b5c801a065d7000723219d400c40800469306c9c80fc2f10fc008c03fa0c005a08000830de76080d00800119080020b01fc81005009d52000640801ac900607881440800c7300bd908002080166900b3d480361ac5600046032dcc00ce1c12d8003a0848e870000548014019844002a080af99001ef8804008002ab0294d88050080011b01d0c882640226a00016080c95f001d34801401f0340016a913a0005008001eb2e2a00813c0800251442398805a,
  0x40a06c00540802ea5000734801208001eb02e9f08306080c1330004e4804e078b08008208001eb181a3480322f7a00001e082fd350002b4805808102bf000dd480180a9d0f500000c800e082ed2f000058807803fe980040024a0800e6080092f3f98bc815408041bf01551c81aa57bc1001dcb878480010080501d000528805c40e500008e317c9400180800b65af33d4802402ee9c000e081d80f0000b08046080e1cb00011481441f8bc400bc16bdf4029857423c001a081186d003f2080044abab8002608176e30000d4801e08148ff0003d08006529804001e080079f005c38800c0800c6d0156d0801208015c1062ec48004080fed7002e8c800c0803a4b00b9f480800800b1113ea24808e08920cb00003083000f6990005008067ab002290819c08c568007e087b41300003c8018598a04000e0c5090000c0846685000118800a0800bc3102f8480020218c0000c,
  0x8000970800355030a69002608000c508001fd019ebd003008f7835000014802a8c37b800280800259c917b88096080281f023a6c810a0814a470006f8800c0843beb000050808a0800fa1051ca4800c0801b6b00094c805a0309d00046080008b08000970a887d006e08031db00b42880460800bfb1b08dc817608006ad0ac75080300911f85000010847a080828500e3848046409a10001a310e94004008001a3011a3c803c0724a4003c0800e21365c4c806008012fd0111cc8060080042500c33c803e1a459000a6112ee400020804d41001f408096083e917000514805408018770045d480dc4a38a4001a0806553006680809a08004c102ed04804e0801999002190800603390c01742c21940152080046956f18881243d97d0022a3372ec009a0908b802400804c79000dc8809002ff88001408032c9019b80801808005db002b108034080008301cb78801a0800a2109cd9c801c03542400187e542400140cbbc3f0000048024,
  0x58ef60003cb09e9800060b79fc005a0800b23002628807808005030162a883b00804e1d0006288574080006d5f607080181cb84000423106a4001808004634dbe9c802a05bf08001a08000617bff5c8034080a37b0001d48014080ac39000574808e0794e8001e0800ef900665480180b5f14005003af3c002a4c66e8001608043af01001480500800bcf03781c8066d3786000180801cf9005e70802401b86800180800fb3002bb8804c08006a100be20802c080071f0896a8802e06c8dc00560818a43000140819c7f7c5801460802ed300490480dcd3a73c005608003971a8be880f418e3d000182d4f80004250ae64003c7c60a4002a080a141004bf0808a707d3c03a87428e400120800fa70106c8800808001f70de4b880180818b990000988036080178d039e74816e3104e0000608131a1000884801c01fd0400840a9c2c00ae,
  0xfb58c001208001999c6378804e080028d01a10c807408266400360804d810031e8805408001bb0ddda0800a08008a503c1d4802096bb04001008002cf0d1934800208060ad0281c8804c269b50002acc81840032080003d06bdc8805a729c8c001c03765c0054080ae6700834c80020827473000380803608022e509c2bc8006081167d000f08808a0800bc300c79480c608172810000c8803408001254b3900810210d40c00e65be730002a01f68400167d1b7003de080662900306c81b6080002f08001df10e589007a0800c8914b92481c0080085f2660f48032516730001e084b2bf0000ec80160800a670318488032080305b000f34809c08007c91627f4800c0800b6f0cfe6c802a0803325024340801208009e3323bf480520804a5d000c18804208b40fb00003c808602b528000a8aeab40018057324001a0210b000060800139151c24806608004a32f774880060800377016ccc805a08014b7007688807c,
  0x872e170000a8828a8c6d04004008210050000fc82e40801085005c2c806a08006d3002a78801a72f22c003a080078d34a0a0803e080095f005794801e01f1a80058080a76b0005888002080064d00715c803c0801223006e8c802a0b3523d000008808e080112d33d674801a08506410001b880580804fb7000738801808075a700163880080803c85006ec880283fdd88012008092bf000a98802a540f24002c6531bc00b40cada91000004802202f700005609c8e400b8083df9d00009c813808001c1084bac819a080044f0701c082d0d3d9200090080ca8d000680804e0800ad90123148006021a8800040801c81020e508060080051b00a0b0800607d01c008a081d49b0009f0800c0802e0700eb98802c07618000164a8314002a203100000271bc6c002e080042d00d02080200816e0500242081320800c7739703480280236dc0306081b7c1000360857608b245700003c80020829615000130800a,
  0x839e0b000468803e08001eb97d5b4802445aed400300800f4d00160480420723700054080e383000f88801e08eaa4900002c800a043278002c080004308003351619c1004608db28700005480de831438007808001a30800611011a7900060800fa701647c80bc0800dbd01429c804c08013ff0034ec807403974c000408035090368c480184d80bc0066113280000808001391088f0806a080c4cf000a5c81fe080011929e9208072647dfc000208001b116b63880be080017f012ad485b20ee0f80014c9cb30000608010a31bf7e4803a08001b100d050802aaaaaa4003008009430f134480260250d0000404f1580008080440b012e98804e083f1b700053c801608001075bee7080f8084bc550000a0803a080059500b97c80920817527002a688028083401b000468802613defc00a8b396ec00463d5270009808068590003e0816e08006f1082afc80160805d0502b9f880ae08003290135fc804a0800da3008d988178,
  0xaaed7300000c8008077efc0048080d727005c0c801e0398b000840ad5a8000a08010b101d5a4804208049ab000870801208008ad0030cc808c08014a11ca83c80460203b80032081b0890004b480100800d8b002e74847c084c13300005c800a023ad80024080006d08000df8d2f1100249ef568000e0800151029954808e080011902823080c24ddbbc00f00803fbf00383c80d657b7c00084046cf800a21fbc3c011008094e700bfb48054080047f00c014802811e07400ae77ec80004e218e8c0032080028d1673808030c0cf20002e76eb1c001a087b85d00005080281368c000da757cfc00c00c3794006c0802d61005824805e0830037000138801220d3fc001e08000830a8d688020057a88008a0800557185e3480b452ecac02d04de9dc01a2082e3ed00022882a8080371b000808805443b68000162c439c001e0818d9d0003188030,
  0x571fc800a204bf9c001a08003f1009ce080540ea158004208052b1003b2480700a406c700000c80300805cf9004ac480c00800a1f2f4ad4805008171bb00011c803c08080e7000b4480e20813607000f4881c8080c3670010f8824c0df77000d20960540032081a7d10005188048080178d0cb668802e2c9a84001205e0c8002a08019ab0db8948044082e21d0001ac810021179401fa03801800221d5a340030098d2400321a45c000120a95c400280804f0900030c8008973bac002a080db55000a78805408006d90094408036082aa9d0007b4808e02bea801046778700118080017f1f2c0081c40803d9d0017a882fa089aecd0000f480460267a800080837e7d000098804208001011acb3c800a0e991000840818f050001688012080059f1b215480360234780048239328004e07698c002023faac00dc0800161067f44810a3bd08000ca,
  0x2cff0004c08006cd41fe98803e0807b370001f4802801d664001871649c0072020088002008113650007588156080017f275e3c817e129b10000e080118101fa84800410ecb400328d99c800a60801fff001b5480a2080eef1002d788224044030002a0b1184009a0527e8014a080247d02316c8216041b0801ce08028bd028f1480265719400024080076d021b688006080018502060c802810307400a40a8b6c0018519904000a080413f028b30805c057d28000c01e940001e158e64006008019db00244c80520800293314ca0804a0809ac3000824802203190800660800f4d200f1c802c69e884004c082841d00021c806c0802b3f01088481ee0813205000b48803024be18016808013670c02d880fa1311cc004a1d98a000360800a93003de4805a08006ad902a80808e08007617050e480269811a8000a0613440036,
  0x10000530e0de0801608004eb03e724802c14123c00dc08396a3000684809e08006f191cb0883d254874c0064bd6a8c0048080914500741c8002080155f0035c880045782e0001409a1a8000a043d04000e080b3f9004468802a090e89f000044801c08611b70001d48030080008908001af08190d00442ff03c003c080db3b0004848066080028301b8f081a4487538046e08e84c01c80801da700134c801c0ecfdc00380937ac000a08002c501db20805408001911237f8802a085a9550001a4804809966c001e33ab780008080364f001ec88028080057709ee088054080008b4297508080091103500001080160801273004a3480e00830c31000124802e16f458002c027ef0002a080098f1ce224803a065598000e0d9834001cbf967c00c2080014b10a39080d0897090017c02d7e80166080097700fa8c82fc08001a3015f3480b407bae400460800d030d68c08008,
  0x800419003600801208005c99306fc80180802cb3001f4481160803979000580861808099910002508010080006d03d890802402ca780092a4414c002201c080006e08021fb001d5c8046cd43b8000e08040bd0006dc8010080975b00da1c801e83cee00018404010002a828624008a0801a3500217880180800ffb00d2d8801e01bda400740812337001c6c802808013eb078cfc8006080100f0035b8801208079d500f4d4805c031f94002208082330157688048080a105008868800c08028df000570804e08003df07c524800e01c568004203d48c00720803f8b000ad083c4080d8a1004f68802a081016b0001a4801808039a104649480140800b1b07e5b480120804b65017d28802e63569403300806341001e84807408063e900049c808a5e6ea0004008050530062a080200812497001960807208003fd06a03c80040804d0f002154801a08511250000808018c43870004c1f0a2800320800c7300812c805a,
  0xf7e600018080001f0b181080480792600038081bc9b000410803a080022d6969fc800c0800017298ac4c07802736c00300800e9b072d5c820008133f700067c822008005290297548008080021d0200b480060d14c8007c149400001e08001395140748026051f68007608066b5012c84801804143c00960800e210812708038830bc0000412c4980078080526d000378802a1382040008080109d0142cc806c08019450024a480301de41400dc32a15c002c4da37c047e0820e000740802f09000e08800602d23c00643c489c000e01f708004c0800dd3002eb080122925cc001a0802e930015e88024a42d90000645d7ec007c4d7234001217e638008a08007ed0021fc8084082d5c50003e480d21a75b8000c080025101aaf0800e0215b4001608003f10039a8806203fc4c0138080009d08000d38e538d00b409bbad70000148016,
  0x8f95cb00001c8052118c80001e080002b08005f305849500bc0ba58401b0037834018608a37270000a0801629d0fc002a08003f50cd9e080240ccc1800ae08c19c000602fdf0006e08010850e10148052aac550000c08004cf95ede880120805e070016a480020a1587f0000108010080074501d010803606855c00540805383000dbc803607c710002005aef00064080636d00bf88800e0c34340042725e18007c36dfb002be570864000821f974001608167270001688044080577d01f9908010080103f034dd0801808002d702bce080d408ce06b000028807c08000e904980083b005f720006a080055752b8dc80060802ce30909c0804a0852040076444cc0001aac2dcc00fa0804de100efb8803808017e100413880ba08069710019dc801e0862dcd0000c880180801a7d1e350883e4080189b077600801601ff44003e080024b00ef78802e08015b50013ec804e,
  0x80a693006f8c801e573878000601e68c004e08003e5011fe08006082dc29000a6c80240812e47002434801e09d2ec1000010804e0801e25179d5c815a0803925008040800e219c8c00a6080008b0ed01880aa08029d503110c81860807ebb0030688040614f5800200649a800fa20d0fc00c80804751027d3c80d00810283001b24805c23abfc010008141ad00083483600800337467004804a0ebb08000412960000a80800dbd109f50804808001b18a77a08014076658000606619401360800f470745808158034250007e0803335001864800408000c7080017b01403500300266c400860800c9104d7a0804008079910025e0801a45f74c00180d46a4003c0d59740082046e0000500807eeb0033208136219894002c08002231a3a3484b0083ffdf00031480120801675003598803c080118d001ae080960809bf900094c800a08001675f0820806c0800edb01d208800c081962b0000f08026,
  0x9fb9c00280803c5b000984805008035990354ec804613a5500024223158008c663470004c150ac8009206294400d0080130d0037748624080015b07ef5480e0080281f0109fc80960800061080015d0406c1000608001cd0bcb24800ad558e0002c0800295006f88801e94fa6c0058080e8ed000e94801408003f1004724802808018fd03f2f480120800029065f40800e83740c00940800139427e8480080800df302614c80340809e530002c4801e34a928000208004cf01a86c806c7a8abc003c297e5400beac5d98006c08092c500b9a0806608139c9000f6c809c0806ae101344c805c08e5f6d0000148054081f2df00011c800608062dd0063b0808e0ebd94004eb1ab4800f0bd7428043202eb0c010e08004630af818826a08001cf0198cc80b40801619003a14804208001eb0090188020080cf7d000118801c080001708000b3844e61002008022a30bcb60802808000ef0d48508008088d4d9000040801e,
  0x43edc00060913a5300001080043011b80006080170f000edc805c08055ed00049c80180849ac000a01aac0003829cc50001608cd2a100006c804e02b90800029d4d7c00062303380070c3e718003e080bab50002ec8052080015b0657a880240805209000870808cca221800cc313880009c0802911000b6880707ccdb80104080011b0358a08012080556f0161848594080406d001064807008000c508001510afbcd00960565680050080159706a2e88030087ad9d00009880160888ae900003c8072080017f03aba8803608026b301032c802a63cd38001809dd39500001880120805347007e9c80120800043080006b1ea8c10048221670002abe809c001a08018c702ab9880220283bc0006080d2bf0007f8801402cdd000280803469064320800c080251900280880660800dc92a3984804408008db78483480460801cc900ae1880661149fc0044081240900013c803008015650666d48084,
  0x800fa10417dc80280800bc3032ea480180806b39011f64811a08002b3046c08805408002950124b0807202607c067e08001bb02e7708068d163e000461d9c1c000838af74008a0808bfd00aff0801601bfb40008040754002a080183715aee0804c24bd180038080232906c0b880420801073001e1480366e07880024080783d01a720800c052778000608005db02752c802e0224a0001217c82c0008537dac000c08978c0024080c59b002a5c8022023da800080802ff50015b880300803631003388803c0312a00054b8d21800065e0ff400220db9a80038157e88003c08002e75e91c0802a0801d5300d7b4802802987400360800aa9003e70801a0800e3b00c29c80ac33a71c0122080ffd9000760804208009fd9d9814800c08103e10000dc800a0800607720c90806e08825cb000154847e0802c230a444883cc072540000629619c002c,
  0x4aa40006c50aed8001656bf14002408015c10093cc800e17c40800a0230b3800500801d7110ab4880344008f0001a0802f4b02199480660fa330001008018d91b92d0805408002770635b88008080015b015ce8801c0803cdf005400800c08011a13057788014080016708001f30139c1009a08004c700744c801a080139331a12880280800653005208801431d2600018028970004e0802a4f0503e4806a080116f007d40802a08000df0800133054ead0026080132d0b62a081140ad618013e44c8f403d20901db300002880ae0804c99004234807e048d00026408079250007d88046071274001a08000f1121a18800679a8940024080134f0011bc80fa080296f013bf0807801fa40001e08000b3c0033c804e08000435d88c8800c08039b304c590807806efa000127dfb44000ea68fe0002a08098f500091c803c06732400040800e950894b480a26522780008080503500f0088006,
  0x801a69008f7c800c0812f40030080930b01044c80140800c6100836c800c08019b106e5dc800c4586bc00b402cdac008e2767c8009201aaf4014a01e730000c0838aa7000278802e0800e710012b4800e4a5e400030155fe0001c6833b8011c08009850b4790855208077810072f4803008001b1080026503e8f50046080015139ea6080300800047061800805a0800137080019100e7cd001e21219000120e6e8c00ae10a730003c0c6768002a092f47900000c80329eeea00028165ab000060800c770026ac802c080450500dbd4803c18b1d400c43dfeb400200806b0f0005cc803a08005c9012138803c08002a100708080a208088a5002a548080243e0c0004080041901dd54804e01b5b800421a7744002a080017b01a7c08050100ae0004008004271aa12080e40247380050080033705e3d88046063084068c05c99c00c4081a8630003548026,
  0x200fd400045d9bdc0042080125f1314788050564608008208004c7c6420c80201e5e2400180e0054000a0805a5b0021f0804e06405c002613530800280285780020080a83b0001588120080385f020918805ad15cf4003608000c70d0eb8825808003fb04d2e886523a977c000c0806737004b54802408118210017ac80300822a2f000084802408000b33a4f4c8032666f58000408003c7193b90802a080fb8f000294803c08001e7080022d057abd002c0806fcd00dae4805e0f9b1000020802b8d009cf4802208bb2bb00001880740808d37000a00804e1e00d400a21c71e0005405a5a800220803eef057c6c80140800581328d84807e0802b7b0029308288080222502ed00818408016130026e8810e0800be18bbdd4836817c2fc00066efb0000dc08ff863000018805404e360003c0800359a7779880920837d8100009480d281dba00034080b6090002588036080050300537c8018,
  0x4c77c0078080289f063bf4803208024d7000ab880640800c31130d10800c08004c12b4238800c0801271049e0080149a5e6800c0333c08000a080017f01407c801208003ad080051500f42100600802c81002d6080a207d0dc01ac89962403cc941ac4004608000b503fa20800c08005290074588026080039722351c801cab61ec00421b4c80000e080031396b35c801e08008c306dfe8807e0800089080018d2b687d006008db02b000014801608009a9b93640808a0805d5b02a42c81ca07fc78011e0804783000804804e38d840001e080051b03b3f4809eb02a48001c080179f033e7080180800a6f106fe080f808006f1003430800a08014d5039f6c805c0801c2b002dd480820fd62000fc8721180258513bb8026608000ad02f02c80220a7f28000808003b303ddd880360800dff040e74802e080156b026610800e15298c001c080325d05e674804408001f300f014801e56d8f8001e08019ed020d14806c,
  0x803f3d00578481aa0800be1007f68805a08039ef000c84804a0918a000b409b4e8001e08057c500046c8034080032b0348b485b8040d6400300800b6f001e54804403b074001e07be80003c0800a7b001ce8801208000d30526e4802a08882e9000050804e13e184000602b05800583dbc78003810dde8009608049d30054bc802a273238001608082810111b48008203e24009008011270025dc80e408099bf004a2c801c08b822f0000b4800e8053f001ae15852c0042088aab70000f0801e080266f0766ec806208001370c0bf080220800191170f64805008002e702bd84806404a63400380801aa700385c80180855b9d0000c48028dc197c0044080131902dadc80e808045d9013af4813448298401361fc728020c081474100101081da08008ad03ca348084080762d000d84800c05d62c007e080017f07bec0803408029c305b1588026080546b002e4c802e08072b30007508072,
  0x802fc3095718803e080410b0005ec80a2cc9cf800246c0200002201b4ec00263690d0004e08f5a9d00006482523f527000d20808a79000a7c80dccac89c00367f8558003c08275090001508066089bd4004ead35f80020b3aa8801243c6000017c125618006c0802327003d908030824d10002a2119fc0022080036d02317880120815dd9001d34808c23b37c02c233df98000c1bd320004e0800761002a3c801401d6bc002845723c00480808f71003e94814ab4976801ee1cb09400420fea8800cc080195b0008f080cc0800925012a2881960c018c008a02c898003c71d5a00062ab4dd4003c080beb50001f4805a05a730007c08000d349d1488012cad03400140800151029fd4800a0801b91018468806e0801c0901cec4808e080135d0061e0800e0800c4116b8ec800c0802a730068748058,
  0x8016f903f840801407a698007208002c530856c80220839a79000330808408028970d11788068080033b007088825c0801c99001920800e08071c900061480ba2d5f9000162f56d400ea0966300012080c2ff00170481740a3945f00000c833c08774190000e4801a7c8b38000a1782cc0038080017bac433c801208029e3003a90801c080001119ae388180080afbb00193880620f5a4c002a08135b30004a0804c08007c307f96880020e50ac000a080014b202950808003acf0000a080009d01cee48008139d2400e8080003b080020918be75001e0738c0000e08163f100076480280834de7000054803808001cd03c0dc816c083410f0000fc80f8096a24010e080206900310083fa01e4ec00a8d94dcc00562a5a50009404672800420217bc0032725f0000840811ec9003bd88058112938006608005930620ac80903bf364006008069e300030c80e417adec0066,
  0x8000e3069510801a045c14003c08022db006c2c8028080422300276c809c080090700989482e415da24002208247a9000630807809b0400324020ce8000e0800c9d5d883c800c14c86c00120aac20002a0800a3d029f0c8028026b8c01400802e6f00173c801208008330ad008802a023f4400060880d110000288022083ed7f000504800601b28800300800f951feb58802409918000b006982000ca0c0dd40014100001108000b335faed4088477f6c005a0472e0025a08003c70cfbfc817208003551c315880140801093048b20809608003e500aba481204f8254033a080070900330080380f4010006c0800e75078e0880780a436fd000008800401b3c000480808777000ed0800e08017cb0019c4800c0800161037d0c803a080fa07000b588036080226300d1048030048a440102080b1070004f8804a080c9970079b4800c01fa140010085e6c008a08007d3015dc8800c,
  0x80affd000228801210cee4001802df9c003208001016a49008082083343f0001d480360800287080029300f5d1002008020b90c87d08036a6037c0054031b1c007c0800e1707b6b4806e0349880012039a6c00fa0800d2b02ed10800c0800035043cc88002189104000a45afe0003245370400062401d0002208017410c2e7480320857f01000098800608033f1000e9c80520800c6128e2e88020184508004e12c1e4002a08003775cc578807608000e503a3bc803e0e99c005464a20b400b4081ec4700020c814a08001d306a648800a1b49ec008a080008903e730802a08000a30305f480920aeb780070491e0800f001f3f80044080044f08def0804006bc700018081de150017a0805a08001d355d9dc803e0578f00004024a98001a0800cf1639034803c0803e6500067c80783fbefc00300cfd4c000c08ed8c00820800b65001b308030,
  0x800883003d00817a3ca8a40094080017b08003ad00a5b5002a0800eb90018f0807e0804859002afc8074080da0f007b64803a08005b302f268800c83c7600026027c74000a2d00c00030080020b0800251007261000808031450341f08054080c665001dc880120805b0f01bb84809608386410004d880120801f91000bb4802e02f6b800b00805afb001bf881a808141af000588811608008cb0337b481de0800a393b22c0816a90862c008a0277b8017e08000c108001390d7b45022e08005276cb100800e4871bc005a42ad90001807f400001808087b30039b0801e08005f34c44a4800c0806f3d000eb480220815edd000f4880247328d0001e1dc214002c080217300163c80820907e130000188060080b6ef0004c880f601dde400080beb0a500000480281b84b40014c0433c00240c84f4000a058398003608079ff009fe48038c2a89c010e2226b00580051e70017008012b3002530819c,
  0x80038f01517480d825b2dc01560804eb3016368801e0801e890008f48062038108000c0827397000130809c099b18017408000590f343080f41ba398003808016f7062638803a08005170378cc802a08004eb2da5f080f80800083067e4080180388d0006602719400400d8624005608002a50072f8806008106310001b8806c08004451751008004080144d002358804e080085d001b6c8030080013304e18c804a0802fdd02dc2883ee11adec010a7f746800f4028ad0024e513284002808499c0006273f7800803268280064080082311e35080480800e95001d408012605a9c00da080da9f0021e8808402686000fcaeb738000a080302905f3f4802c0801c8d000b5c803408047050060cc8020080289f0047ec800c23cf2c0036080092b02fef08042088d67f0000f4800408214e500063c8072080315d06ee20807e0832b2500089481fa08324f50001d082680871e001d0,
  0x460f8004408015d700b540805e32fd9c00241dadbc001e3d2480004408cda9f00003880602030d80030080489700380880340815aab000bd0800e2ec6b4001e0800b1b03ffb88028080a05b00a21880380863cd300003880bad410ac010ccde9b401c4080202700544c80340800955001f14807e624660006e0813d4005e0627a80206080110b2c5cf48232ba66a80168bcda38001a1c1d04000604af08004060eaa800540d632000e6080ce0b00088c80480801085086534804608d024f000048804e01e7a4007e0c7da00002080261500a15480360a5529b000010802e082cf09000a8c801e08060df004128800e05a4e4009405c51401be03e128004208009eb002c5c803c0800c915f5e14800a091d88000608015410ff4ec803608007eb08007ed002cd10080771bf000b40802f2700387881420822c5500051c81140682a402ac,
  0x80397d0012e8836ab2c4dc001419aa9405220228c8002a204c34004608007b50116e8803620fdfc0032c50cc8000ab17914000e3bc30800040809e810034b080200a9270001208001eb007ccc80588c8854001e08003a1008ca0809e0802a6d011f14802a080585d0133d0805a244924003a04f60800c00801ad51a7e58803c08095050004b0800c03e4780002080737f000344800607e1a8000a0716c4008a0800029068ee0802c08052db012f88802a08a0f7500005c80d8166f0c00f408077710105fc800e020fc0000c080046316451880ac2709f0001a080035b0800371005e05003408005511f19f4820a080141b0016e083c808ee7f300005080a0989c7000540800e87229d28801209f4bc0002080413f02dd00806a1504140072106368000e082bc7900021480b44d864c00d60e0ef8001222f43400da0800841007c40807c,
  0xbc9ec003c0802309004064808e5086f8000e02354c0060080534500772c8018080b9dd0049c4800408003c715f534800804496c001808035e700655c809a088ac43000060805c0818a8000c2c9170005a0c486400460800b930039f0807e570294005c2324cc0094080150500108c82300801ca3002aec804008003f52a2f94801a0621e00028103ad0005608006bb016c348040086c34011408003010308c4802c477d0c0040024f3c04bc08006a322bb1c804e080303b0081f080064d5494001808008bd001a3480080ae3bc003004477c001e1decb800340800277006900800e080481300108480040808d37001ca4807a08001d31368e8801e02858c006c836bcc00d2080015100f3d08060054670004208062d5000244809065135c007e080012511e130802a080e045000d1c80160803463004e3080440801b3705db98801c02d690017c,
  0x8012cd001b64800408394c004201be8800f602eaf4001808016a900b55c807e080002b08002e70c0b71003e303ed4003a080001f0800095563c4100a8080010d08001150cd29100062c3cf400120800047080004905d3c102be562fa402ac3caac4005ab3ec9800202c9db8004003df980038080422f011fa880041504800080074d800006037cf4000c0800b1b018de480540805a9d008edc80042062bc007e38cfd000f8c51bc000d801d71000280377400074080092bacd5a880220809cd70003cc80063b52d8001a080051b04789c80820800e59561f3080182bcb60001208073f300042c802a080098f00e208804231ca040044080042701137480240805f3b001fb480d6080033d4e826882be080191506ad4c81ec08305d1000054816a0862f05000080802836a2f0004a08101c9000134801e03eea0006a03963c0018080080f018d1480f63c9b1002ba,
  0x26e894005408011a70250cc800a04a280000c757c6800320b9884002202a0c0001e4709ac005041d8d400f603cb180228140af8018402382000de0e187c0006057c78001e08003f100b2148006080137b1ed71080440820027000fe8813e08004b101183c838e082b1710004b0800e01a45c001008001370be9ec803008a9c33000024800c08007c3062fac805c0800eb900164c80061f4f180028080132d02e578805008095cf000308803c080c1bd000a90800a0800ed10442a4808408035d50501cc808a8bd820000c047298008c4e7c3000f09b6bd00144bb09a8001c08035c3002010804208ff1c000608000c521c90080cc0bf6b8005436534001f4047f38013c087089700006081d0080017f01ffc080d80802b3103e470803c08001f7080035f00b5d9009a0867b400cecb3c18000c0806fd700c490808e0800167080020905307d0020,
  0x8024c502d64c800608003590052308052080ece70059f480080803c4f0067fc80940dd6340020800ffc005808052c7014574800c0560f4013e1a68b000021cfc64008e080038f009bd0802608119ad000dac803a08d23a100003080241481b800ae0802b13000f9c87321d09e8001e297174000c0801f75000b4c8026216358003007a5780006080086907c94c80243468a4004e0803275001b888004899d300008080015b014780800c1efbf80064080033b6155a0801a058a140048090d19d0000148030083537d0003148004080008354b96480060994fb70000188020080153705a5c8809a080014b01113c80c608001cf758598831408000c502b0c0801206c62c0006085486900035080f40830ad3000138809c05a570006e92dacc00183704fc0054080d9eb0025f480063a123000040815bb90030a8801e08016c3001aac808c08048a100275c83ca0333c00002,
  0x10000ef0109f08058bdc6c0000c486a9800780800ec30089588008085323d00005880040317a000800800fd9016c60803c08000673b61b880582996e800740826053000bb0801c08241510001c88066080025705b5248026087ddb3000040803001ca20011a08004c109a0b481fe080142f0087d0816827e0600276080047f27463c808a080380b03c32080720804be300f83c806c080a2f700356c806410949400060805747000630800e080cb3b0007ac800ab35da0003c028038002a087525f00014480420801c8b02dff0808c0921177000028802882e3a8003008045490018a8804866b68800320680740034a63c1400080ce48c0034080836f00ecc480660800a9302a6a880780eecf8003003df0800300802eeb009678801808016bd08737880ae0802fc3000a44800206cae80022239d24000e08001af045a58804c0fdef0001827b400003c1c5c480056,
  0x80850d000fa08102080bdcd00335c8072080159700762880849cfdd0003a080358f01032c80063de8d00036094b41d00000c813e0800e2f0017e880260b0c4400e80801cc9001e3c844004bcf400780802bbd00548c80ae18a9a000940800115080011930b809016a11938c00308be4e40018257654005e034c68004208000f10bbb9c806c0800c41010fd4800c840bc4003c08013c308b8fc801e8e39500012080146f0084cc801e01a190006e03fa3c00101dff94000c08033fd000654801e082a05f0003c08090088a44b00006080e40fb148005c08007cdc082a080300958c0001c0958f800a4022f4000f00802911026260800a0513b4001a080048b48fc38804e0806e93000fbc814e0688e001fa01a3cc00a6b9f3a0002c083b59d000238804601a3f4003208005992350b8837c030de0019a2132fc000408069830003cc801a,
  0x95f11801822b6654000a162f3000c205395c01fc08f0b7100003c82845f690c002e16a0d00032080089b04004c810e0327d0005e080471701de14801e165ee80018080078b0020b8800608013af000dec80503ee06400424dda7800300801f1b10e658800c08015c100b3608070aeb4c0001406e9c800700815061001638800e080010d346e4c80840800137080022d02586540700817e4f002964804e01fab800b408053ef01ea50801e082094700012c80126ffc3000020800f0b0227a4805a0802d8900e768802201e33c004e080013700da288032080819d01254480e20801aab0dac70814c0800305014bb8805e40f05c058232cc28006024709800022a2e5400820e67f000b008002570472d0808808002c530e7008012a44774001a08069df003ff88006d28e34001c08034f101df94800c08000950407c4801a4b8cc800300800f7f004378800c,
  0x2924b400ca2a0a3801685772d801407e36e8007c0800c8302b92081269bac3c002a047700011c092be801240800b4701d88080e40a7718004803eb98028404e220003608003fb08005f3007f0d002a082f62d0000a08018607cd0001c08006490d9d58801a080035b00523c80de1ee218001e0702ec001e0800f5b00d430802208005ad017e2c834413d684004e2971a8000a050f4c00180800985012c0c80482d762c005605fca80040080183527ee68801e5002d400cc0819583000dbc8110080050b03f23c813608011fb04c068800c1d0fd0001a086d1a10001dc802850d2f40036080e97b0015c08042080107901c2fc8032128f780064a1aa50002008007cf00221080f408005f3084258809012571800a4059680003a080001f0800029078475002c0800883003f04801208008cb012490801c15d038007808002dd019a2880c0,
  0x97b94001c0376ec001803a2fc0002215440036409440f700001880b608022a3036bcc80580a66a4006601b81000540800b2d01eeb881be0800409ae0494805e0800be118b790806e0801e3d06afc480040463a4001a080115901b388803c01ff60000a2d8364000e9e41d00058080302900b04080320801f750141f4812615a0d0002802bec0021c04ec18000e37b8a4000c0647e40016080d6bd00010880d88fcc28014ab6cb2c034408012bf0012dc801c4452240050080136d00130c800a080071301161080740802da1011018800c3eb1b001607bfbd001ac0800ce300c87880900807e550002688030083c00b000178803c046720001c08002e30133088054ad82000050023c60001c080980500226880140802047000d00804845c250007e0a37b400040800a2100848480360800e35003900807820d390004a,
  0x802a6d000700800a1fc2cc0038c960dc0006021eb000827267ec0042085997d00007880183e3448001a080167502c59c802208008cb058bc08090080061703f12080140fb61800d80f81e8013e0ebd54002e0ee170005c100023b0a2c8880f40808ce900d410804442e038022208009f503315480040801cb70897e4858a03e828005e139a640014021344001008002b33ad34c802a039ff000300800a930458d0801808003df0066008060236040002c0321280010d9df28002c080b39b0019708006080114533a52c80040806343000864801a0800a9f3f3c988022588bf40044080ecdd00016480700800e2f55d1cc8006080007f08003f50202b1001e082629f000294809ec5c708004208094e10019cc80f0d5a3c4002e145a28001808000fb047d188050834d88005e0800d1302c69480d802882400c208019b5002a28805e70479c0008,
  0x60a578002408000bf080010d023521009e08343490001dc80d808007cd00325c8024089626b00001c8018080855d0003dc8004086cc40048028944004e092988007e6f54fc003c080a06100ab9c8212047710000c080058f261ad8803415fed0004e080159b0d5cb481e26656f001d808053ab00036081448c2f3800320e4ae4002a0800e5d02dfa08030084d09f000400800c0803b53002828829e4d72f40048182364002aac37e8002c06ac3000400806a070172b0803e0801cc9006f4c801c080b6590009b480140cc494001002dbac005c080074b02adb4800a080001f4f62a880e00816df3000f588058022818016a08046b10007cc802218186000021e6964000c1259a4002402783c0192080006d807c588522085345b00037c810225177000b208033eb000b7c80360800269009c00800602772c001e140a78002a0832d0d00009c8032,
  0x80109d02ac30803803b060009a2f802c008c3683bc00580812f490004a48084519984002c08001a3018bd480520800b93001860806608068d700600c800c08005a7589e3c801a1356c8003008107ef00038880dc1870b002f0082cd001740803373003bc883640aa4600044a8b798001608007eb03bb14801208006cd700578809814016800d20800e2f005f14803a080089b4ea08080060800cf124f804800e302d28000c1d7040004038a3c0000e01d99c00226395a0006008acb83000060801e08023450bb7f4807a722b30004876c5e0004e26e0e4000a0805219000ff08032084dde500008c80360803ee10005e0802e080064195f04c8126090819d000018807208012bf3d7604801404aec4000a0463680038c4dca80310080345504ccc8805c0800449085d9081860880acd000064802208000f10f4800820c0b4f5eb000008805e06dbfc0042,
  0x9041d4002a081d7a1001658801e082c3dd0001f480700fb6340006073da0000c15c8b800a2080163316c5fc800c08c33eb0000248090080033d00a77c806608008a51575c084e215ac0c01840274a4015602dac8003c080045d0186f080a20772bc001408090fd0016ac800a0803a6d00a0b0801e08000f101d64c8044080fa970012ac80360803119000b60801c12a398003c0806439000cf080023236a400547843c400460802bf3000a98801a0800301005a94803a15885000b00a1cb00036080ddcb00020c80160802b6d07c0f8806008002b3704838802a287844008c51d2dc00460801ad5175ce0801a3c01fc000c0d622c000c0b389c00d83d079c004c0809c4900051c80320623b000dc080037141b4588380042838016017b248026c08019990038808100080032b63f1808086081139500271480480802e9d003e1480065589580004,
  0x8673df00004c8042083e8a90000b88004080094f1978b0800c946a580050080055d0b4e48805484f0b000460800167020ab4805a0800bcb733d70804a0802c87033dcc811e084b64100012083120a7194f00000c82b8080107b00468c80aa08035dd000a7880ac100006d277620816a77c77c0042317888001e93be1c002810000110800043103efd003c08000612683748044080075107643c80820366480060502038002c080b96300362080180a5ce49000010800c08018130e5898804208002b300af648012082a21d000070809a08004e1008394802a080f859000b288030722958001436212000a00801541003ea08326080094f02203c854ccd496c004008df5cb00006c807e66c30000080800b9901ed30802409dba6b00000880402c7168000c0e70f0001e08055ed0038c4801a08000e9080035b0231e1000c0e4f88003008f0f9500002880462e2f0c0018080238306c9cc800608002a108004a901266100500ad5c00012,
  0x71268007a0808a19000bec803a3f2400016a06bac402ca0800d01126118803408024f500ad70801201fd94002a0801421007ff880120800f3100165c80025ec8b0002a08004559493e48012080ac370001b8803a2a0d2c00380c1c7cd0000048222080004f03b15082280800e7500266080a2034e6401cc0ae00c00060801ab1039fa8804831771800027dfd8c001c0801b8300108c805a084ea3f0002e8811605521c0076080653f008fa0800c0800e3b0bce088002084a77900023c800a51ae30001408042b5001898801c1fb030002c0807e29000308809406f7b000a8080003b05a3c0802a08017e10130d480bcd1e82c00d005142c0054021aa400b6080606b001e408054127be8009c1e9fa002ca08006cdad78ec80c008023f90454fc803a080015b015c1880065d138c007812af2c002c85a01400040802e3f0027cc801eab17400032,
  0x1d90400320919a670000208016080191b088be480480804229016b6c806202d32000e81f05f003aa0800ae759f344832408007579f475c802e0802dc70192a8803208b9f59000014802a03d760001c8806f800020390d400160800bb7035b08808c0899c0d0000e0803acd9764006c0800d8b0ab93c803006f1ec000c0e88b400fec83c6000be08009a903e94c800818605c002408012b5006254807c08056ff001b9c8024579ce4008408015cd0047048044357d4c000408000b31b09248092080026b009950802e0802875000eac81f2080011b01857080620805d3d001694800a03e8c800660807f330002ac801a02ce58012608003b32e77348346a3e8a0002a080cb35000c24803e903c70005e0818abb000d2c804a04490000120800de700332c804e0800a8b20b9c080064a1854002208018f5008d30801a08148d50009bc802212f01800ba080094352d88c804e,
  0x80399b020064800e4835380030080496d012458806604daac05320800f530010f8816ea70dfc01b86d465400be123120005678efe400060d7578005aac9d9c0046052698000c080008b0dd5508024050b08002008000df08002b308a4a900d26ff1e400706ecacc000c0803b5f00390c80540804723000e04800c0804eb30003848048080038f1fcf74806e0800053050c008006030cf4002a0801d690132e080180800647005ab0801008011630013b080b60623d4002e372e28022a08007ed01914484741929bc01de08001d31065308020219e500012036b8c00040800a9900ffe4806cbc859c000621ccc0007ea1828400380810505000c44800a08044590030c0800c0800161080024b013909001208148f30000b4802c08773450000ec80065c2420003c08000c5058598805eb91864005a0842bc50003d8817608062db0028248048082f35d000064801c,
  0x8096fb001380800c0800107080013d014d4900ea08084ef00d3ec800e0805c090048b8800a079b5400240803ed700081c80301294ec0012d6e318003c08004492734e0809ec6f80c0004082709b0000e4805008002a100886480521c7448006e0f621400240807d590025e4807008001fd09e8d480321647d000ba01ef1c02e0080e22d00195c804e1f85a00516080148d001f8c803802f044001e0801e170011f880900839c4100009880180966280024080076108009a30021b1001c080002b198a3880380933fff000038800a7b5064001408032630008bc80040826a9700033c80440800da304dddc80a0082bf4b00012c809e0800b23005b00802a4c71ec004608002cf6613e0803e02ef94004e08030cb02d0c8802208b01f500009c8018080035504530c801e90a578007a2eb79c000c080110514a01c80160800fef0463e0803c08041ab00040880504db0b8001808f8d800780800335010058800a,
  0xa2748004004213800203b62a800de034414004216bd58070076cc08011a080021d3965c48012080015b09e070800c0a0ba80008845dc800040802ba30a3920801a08008150072ec801c029a3c002c080e749001f9c800664531001187943a0000e08064c7000e4480ac08005fb0058bc806c24308400141ff2ec006608012790100a080360800fa3009c14802e080090700ca988018080002f3a4fb88048023898006214c8cc001008018df007a7c805a08034c900cf0080da51dbbc011a08018fd001168800a0802cff003c8480ba0800481030930804e49fc5c0128c5684c04ec0788a401120800049080017f036e2900061569240008080384b0009a4801208025010dd01880042c6d60001e04062c001a0800c4113f7908040120210001e28b5940036084f8970000d8810808002235dc0d880480803c7100cd38801a09bf79f000014803a,
  0x81324100014480560b09a6d00000880100802c1706616880565375b4008e0800463008760c01e0803b810279cc80300800371020274801408045f5008f0c800a0502f800300800c31010ed8800ec2c1a40034080092b05421c80320284c00012080626500158c802e10000953702c0802a080021d708834800208000fb1996d8800a0929aa5000024804e0800bcb0038b8803c0396c000aa08002ef01534c8004082c921000aa48090b7c804005a080008913527081a002bf3000780422e001a408009a9075038843c08001f7080062f00f36100980800c915b24d0803402b4b8012001e258001e80567400086cc9a400340800257c8b20c801408050ed008c3c80902adf9c006004a7a4001e384230001e058e44000a080000d080002faaa001001e080156500945c80620800de50151008016034b8400025491d0002808016ed023b8080d80800e1708ad50801e08da8c004801db8c000e,
  0x2f400002a080028307d9c480540451740030080c76700017480080800119028fb4801e08035bd002a08803a78b5ec00420800c77593820801a0801de100b6bc804e0c33b000340801d2300ecb8800c0844e0f0003f08026509ac4002a0ebdf0007e9faacc00400b29ec00bc95aa2402102b952c015608005ad0743b080ae081e90d00130482ee0bf04800240a48d00016080125f0369cc80963b96e8001201d6dc000208101f5000350806a080026b006ad4807a080107b0919d8800a080022d01458c80180814b39000114802c3d9454004c01e6fc008a080d535004620801e08017e90053948024080bed90019448018082c8c0042080363b003e8880060800851005d6c805a35b428001e01fac4004a0977a802a004607801023c407c0222080602f0043f0800a086c78100006c803601b870007802cd6000e60800e5717df448310,
  0xaf79ad00000880900800f53005fa880360804fbb02d13c8052096498001ed21794005608000b50db6a0805408001af020a68806001c4a8000c29042000289dc59000062ee624005429a3b400143ad12c02fa0cbec004b6080048b1f1c9c81ae080029312d068800e083899f0000d480280801c2b0016a4803009c714000c1d802c001e66a84800180802335001698802aa4c8ec002001e32c000602114800487ae388001c080002b080043f06fe410014043838002261566c001a08012530701e0805a0804d95031ab4803407353c000808057d1001a6c802802fe74001e090f9c1000048802404b4e000a408004250345388004080120d0704d080bc08003cb0269a881ae08150a70002948258623004000e080009d04d230801808002f50fbf808066081154f002b34800a08022f7006ea0813a113b9c03d808003d100c2848082077f28003c,
  0x5d24c00486fc3cc003e08051490010288094080089f425f408032080023b0126c480f008002cf05008c808e0868e0003e6fdbbc03e4019fb403ba0675f8008208000b50288e4802610e4e8001c8df72000028eb9c4001201d4e800587855980038086e87b0000f8802e3edce400020801505001d78803a08005c9322ecc80305beb64002a08008db16f350804e08009c70062f480426928b0008a048294000c08026690e2ee48012080009d08001df17d1e1005a08000fb788d3c806208085e1000cf8808208402c500021c80aa080e663000eb0810c0ebb78014c36c4a0002a0487e401d808035a100501c80300805e73000b1c8012d44e280342080026508002ab024835001401b6a400100801a9300387c81d43d718400d808037f700071480240811c5d001644803208002772d77d880280800d2100a2a8806e080af1300445c800c0800b031057f4803c03d03c002a,
  0xdb3a8018e4bb1c402d6080161b011a10822c08006ad00fca880022fb6f4004628e318006208034ff00058c809008001bb0081ac80420800c5f03ca0080a808001b7babf908096b258fc019c0818f950005dc802a0311b8007e08028810046448038626a2c004c075fe400020375b000160815ec50024e4806202ff0000160af674003c084992500011480264b2c5000ca080d235002ab4827003075c0168020d6c02940800a3943b1a4804a0804a8f0396b0802a394754003c0800e2100f22c8028080ce51000774801a3e4040001808002f901f8d08030b9f510005a05788400660802fdb0155b0800603b0ec00120770800010080ff0d000720809c0e57b8008c080032b0771508022042c6c00860801949129d40802e0b1474002608027b900344880b4226390001c17df18003208503400a8080365900410c8028,
  0xefc7c004e066888004202c99400560365d800a8096ce8000c080448f000c80816802f99004fe07dcb4000409012c00c00800445019a94803201ffe800e4080025f014200811a7e9cec00640800aa9071b4480367bcb88000e08002e301c67c80460801da703a8f080080800f0b0029e080340800af3091008805a0307d4001201de200066085932d0000cc80060804c7f00cf48803c043a10004208000fb0324cc802c1cb424000409c2dc00de3b24d00056275d1c0070084ff1300018c810408017230c716c801601c9b0002406c138001e080158f04b83480661381e0002a0e715c00240805f5d00120c806208011470293c0802a08075770061e4800a028c08005a0489cc005411f67c00722205a8001e0a85a8500000c802a080025f60f97880200801951000ba880104f2438000e08000a318a454803a,
  0x91cb6c003c08092570001bc801429e98400760800c5f035748802a4dd45c000e0d5f68005a80d19c007e5e0c28006a442974001e08003d71055b88020282bd80046080f50b005de480020b25a0b000008802e0805f57008bec806cb04c540038cc9ddc001e0800d5506d5c8816e0807e9101327c818a0326e800f66ccd5c008632345000763f5c7c004e222978005008001cf00da488370489c4801c208007372680a4800801c8c4000408002d70999fc801a3b84f8002a07ad140012037b20005e01e1ec001a080089b130130805e08003d100537c8008080083f869f84801c080258100564c800e080591b000310802e0809a4f001d64800e08009ef279158813c0800e6b00daa082de04958c000a08001f708bb3080f09bc8b00050231410001c1697e8000e16af540012080072709eba8801c080aa150023a08096,
  0x8022b70c6024802419074c00020800af1240f688028080059f002aa8802c092e731000010808a081108100016c80520e5c38004e7782fc008a080010f016698823c41719000160801eef002dfc82c0080269f030c2c805ec44cb8006c261ab000360a6996b00000c8038080050900c63480180803c43001394805e08030910031c8800608004bd01194c800827eaf40016082bef5000120807808004a9020eb080900eeef000543650e801ac5db6f000160218dc00f60805a2f024dc8803e02939c00c003434c0046080007f10bff080020800761003f94801c2db7b40020338f8c01cc0804679034374800803a18c01de0800239605c70802aa6899c001e5d27c00024080049d00ac68803c0804aed00f180801a3c505400d607f020007e01d16c00180de4d400324c01b000660803347009d6c81ea08001b7080042500b31101d6738a340220,
  0xd8d4c0018036454005408000ef01196c801007971c001a080092b6ebf18800a080a76f00738c8096058db800662ab4b401220801591011d58800c02a9200028205110060808a8a69000040802a0800083080033d023925000c05dde4001611b158002c080215b001ff0805208002cf039e7c801e080017f1133708002080fceb00022c807009924c00860789800066d4d8fc000a3674a0001208001bb14714480380800455003e3c80600800269017ee480160a7220003e13691c016608007db055158801a08ee5f1000034802208000f1040fe080562224c400ae0de2180076088687f00012c80bc0800821013c0c80040800a6300336c8032080445901113880520376bc00560818ead000118816008003730a88e88038bb00b80016086cf400f23dde280042d37774001e08516550000b881ea087f78100009c824e2607e8000604d084001c,
  0x801039002ae4800808000b33be9c48004080474b0010d48026c2c068011a0fef84008a026d4001426dcadc01e8095018d00001484800ecf8c003a08009ad029b08802c0804f81031be080120bf16930000048016039c30001824c7e00048080083f03291080541b634800440800067071960800a42384c002008011a701abc4805427be64004639dc38003e1ee3bc00280811fdd000474804401f0340016080004f5abce8805408001071de3b0800608174fb0006cc800203fd6000280205b0006e08050b700556c8100158ae40050720dc4039a2518e00396936fcc003c080570702082c80060802429001410804e080032b06854480aaa06a8000a025614000600800137080038b021d8100504614e0001e080a4d500866c802a08002836671f0800a024fcc000208065f30004e880a8080614b001018802a0800aa9001dcc801e080345505eec88012,
  0x838b430002e4801649f9b0003801b640004271211400301550fc02ce1557c0019a08027d100350c8034024894001e1ad1f8004883b038002618eb040012080022304a2b880128b91b400e8080013909f27c80660339d80002087d44f0000f480240827d6d0000dc80760808447001a70813a01fe44016004ddcc001208002a1008238804808016cf0af69880440800f29006e80802a080112d03452c80b207648800561c76e400102abd24000e1335a00072085eacf00010c80107073dc00420803367002c58802408063050004b0847c44628801fe0bacbc002e0800b3f065ac080140801241097f58802e03d194008c08dcb97000014803431f79400e4081fe4700021c80c008006a320ad74800c08a75c00420805c770025f8803049cd58000e01ed54001e1f80e000fc060908009c07f2100082,
  0x80109146a63480f6025e00006808141d30029f080520801733000a8c804808005b3006dd48062080002b080032b12fe09005224b58c006202e630005e5e6fbc0044085797100002c8034046d1c001208009430060008024467b38007a080c2210010f4806408003d1026124800c8bed1400062b41d800240801d5300501080ce08133690001f4830608193df0002d8836003ea28001003dc08003208276f100052c800a2f40f000262263e400a69237780038ba7dd800100801931001c98802008013d5003538800a08004810039cc8012080214f0c9450807a097244001c082daa300012c826c090f6070000148040836dfc001e08000b302fb50801249eaec002004413400460ec3400060080001d0800071106f81003e080288100a72c801c08001e703ee2c816214d2b8002621bd8c007e0833ca30003408064be8d98000e02f97400640801d1b04b684829c,
  0x80098f0dc298800a1208c4001a5026c000760bcc9400381d4c1c00ba058570001255999c002876100400c80375940046080310303c4e0809008006df0054c0809e1321e40046344748009640761c005c08000c10152bc807602ed8802ca31458c02d094b2dc00f009bb7400140807a2d00ccac803c027b44002e025878000e0815fcb0020ec80b40800611003644801e0800af303e3f8807e08031db02092c810208003fb004e5880ac080034702c88080480800b57017eb0802a080044908007bb003f3d001a11ee280030cc5108000c080004907fd50803c814228005208653ef0000e4801ab3e420016c081836d0001f88048085ef21000288806241e9b406600294ac0012080067f002ed0808408085ff009398800a817a4c001e0800e751a0e38800602ee3c00b601f240002e0809d01001ddc802a08002f91461308012,
  0x80021d71a7d480260805dd7000da88024c11e100006019a5c00180eff4400400efe1400740303c400160800cbb02526080c208000c13a2ebc801008014a130bd6c80300801e3d0a10ac812c067cd4031204de20000e08119400240ad5e400ae081b5650003e08136080008b08000bf110bbd0312080c23f0009f0801a080156b01ad4c805a080f1af0001b880180800151385148808808002950edbe880300800ce5004db880060830db500045c8008066e1400488f3774007e01b6200096091c741000014801c080ba41005d24800e037a200012031b8c00040802a1300225c802401e99c000e08001fd503650800626bdbc000a08091f90002d0801424d628004e0809e5f0003bc804c0808c7b001b0c82d8083e4dd0003c4842a0837f0001808016e106d860802608011c300bd4c80760800713009408804a12d36c0012a19e1000120723ac003408062db0013ec800e,
  0x8034810461a080240802afb01f21880140803463004cd08054484b68004608061cd01344c8074080434f00e764805a08004d503806080044a40780038171f0800160801c8d00120c806208423e50002d880340b4870006c080048102bc988006085431f000084800e0a0e14d00001080722ebd8400460800283c8e26080620803aa5000a64800a080035900d638805a1eed6c008a080d559007e0080140b34dbd00000880462bead4000cbcd0cc001808000c109c54c8042080758900528080120801e1300fbac8018055c5c001e0802c35006690801e02c07c0198080089f00f3fc80aa08362ff000050822e12c4fc002808096a70023c480b4080040900999c80360b8050033c0836f0d000258802c86ada001a2080129700a6d48066c8c79000365e599c0014080789500505480065a205000120801afb000c4c80161a35e0005608059e300062c80280800c2f0024cc800e0444680082,
  0x2594c007608066c50005a0822408004ff04c3a88028150318000608005ad1862c48036508cb00042043974000852a54c001c140e740050694aec0054033f94003c02e90c000a080003b3d67d08090085876b000030800640a37c001e0a9a28003808001010179f8872402bd10002a08008230bc73c800e09370e9000020800a080aca90001d480500c36cf10000048012d1a248003c080007f1261d0801c02212801e0080016f07ac88802a354a8c0002082f5eb0002c080122befa4000a0800035289bd8800808ee3fd00002880220809b93003d8c8024020454003208005c904f3a8806608017ff00235c802a081d755000fb880cc100009d0ca3108036409c24000a40c710006cccb988000c098be0000c0811395000588800e021b3c006006fb9c005a2766e8062a08024d90dc33c80a2081e14300016081a40406a8001c,
  0xb4e80c001c0d5a5c00082a9bb400ca024f90005008001154c8dd0807218404c02e01437b402160405c0005608003fd07dbf4804801b194001603baa8004e7e2814001a0afeb8003608001cd035a4480060803d6f0006508016080023b06048c803c0800e6b56520c80300802b3303ccb4805c0800cb50f977c8126108fe8001c034d70008404ac880006080050b00f03c80320d3dd800120804db303418c81540d4de4005c14d5fc00d608017d500562880440800be13965e0801e046f0c0058072c5401d608081590007a880ac08043a500e7f0801ab4f214001e0800ae50065c0808451f83801fe3711bc0468082789b00038c80882a27e400060800fa30031b080120a7a0c000c080229d001be4800c0800c9d001854807408050290006648010022e54005004e164009608000ef03cba88004081bddf001260804a,
  0x801e250011048036080add1000240804203509400360800641017d30800206cdf40016033d200014080586f0068f880a01217e802580801085022ea8815008017bf02512880a2080f78700021c803c080015b0800607012f85002c08001d35ab674804e0a7108b000008800a080075501a94c803e08000bf01d788805408253db0001008006080c06d00052c800608004e136abc8803c080006b08000c51ecdf1001c0fb4d80128080128f002228829e08012410a005c813e084d1d100003080200801229048b5080122203c4005a14675800420ca604000c04cb1c007c019e540018080033d01b2ac801e7d0748046e080082700a314802608036590054b0801c1231980048271758003e05185c001e0a33eed00001080b2085f8d300012c8050080a1b700123480be08025ab073050808a1e3b0402ac0808261001c44801a0e9450000c08011fb0094e8802209285f700002480501aa6ec001e08003cb61a3f880c6,
  0x567b4c0012055458001a0807f3d000bbc80400800ce3142cbc804a9c4d60002a0800ac10e28a480e4080092501ba348150236254009a0800e7500f5708288080003d080011b04092104ceaf39bc010e155928000e0805623022d2c800a0803e2f037998803c081151900114080080800125894710802a08014b7246014800a12be38002c07a510006a6d0f8c001a08005f30329d8804e07ea0c000c081a02f001874802a080025900af60805ad75dcc002e08027b30acfb0800e08f43d900002c80060801499000d1880161840d40108083fac001e080115f0015f0801808009f5012300806e03dfb40060210a94018c6de37c008a091f875000038803408001851de6b08032080109d11d794805e020e50026c0806817000d88807211cee400180cc284001c08005bf02b05c806607704000420243fc00780801cb70335ac81b2025ec803300805047001bc8802e,
  0x8009a30063c0802009400002c20807ce50007448422086a32d000058805208002772b8b1c804e0800107080039701bf79001e0804e670002dc804a0198b8002808001330de97880920267c4004208085a50119f0809606d5bc0004027ad4003c188d9c005a0825b77000450805608021e50089ec800a08292b7000090800e05bfe400400800fa3002f7c811a100000b08000c72c604100060801e0b01e564803e080007108002770487b9000c05ae20001208007791567b48030d0d20c00a208135a9003e38810208003b303a96c80b40822ffd0008d486061f336000de0801c8d01760c80060800f17002288803682f4a400761158c0000c080052702c598800608007edc735e4802ac7b3780048080135d00400880240800acf1b34b0805c29b95800de08013df016c848022cd6a28000604e33c00560803c5b002080800408011a1006a388036080433901452c8006028200005ac1f2240054134c7c000c,
  0x12e3c40038080123700877c809c0800dc70019cc805818b22c019a08002a16b8160823a0814e610016cc802e0800b3f047f1080c008006ad007e90805404d5980014081432700074081cc09667800062bffd400544c6ee40008080201d0008a4812a08062d5010770806e0813c21000794802a080d4e30001a0800a0a51d4002486a9e4003c08038c501607481220ec788002e080017500e5bc80fe131e70002a08004450f8c14803a08298030001f880380808eeb003f388154080204d000990806c080463900199884b80800665005ed880723122bc00f401afdc0002080006108000a303b679005a01c3540070970fec001401b344007608042f1000870800e0800a6fc65b5480640e17a4000601cf20004408001bb36741880c405853000e6080193300322c80100800161015504801e12ce88006e0802a1300995c801e080020b00839080900816cc70003d0804e169d6c000a,
  0x80018d06f0b8825208003d1044ec4802208002ef05a540804a0817e15000a248012080098902ba988066080018530c1fc801006942c002c02f6a4000a0811da7000150800c23887800240802c17000e10804e08026150054fc804ad2b560004c08072670002b882d00bd918017608140dd002da48070080103f121af480247e497401b070f6740030080f377001644802c080101f00c0c480120800139080025100c2c9001214812400d220e9f0001808a8c290000208036536fbc001008024d70b736c802c08023b1004ef480c4093362d000024823a0801f6705454081321281e40162080571302bc688038080a9390002a88054080a943009580801225c3f4000a081df89001278804408004c735e6c0806c2cef880042080102b06508c807c082d98b0004a4818808008db4969fc80ae38840001de3734f400660804fcf010968800e0800281028b4c80043ce994002608000b35a01b8808a3f3fc40004,
  0x94fe4f00002c801c180000da38324800808c30cb000044800c068b640016d762f800021675840036081dd3d0000b880220bc66400440673cc008a02be680004c77a0001ec01e978018c0384f00192db76d4039802e7ec001e213280004e080207704d1d480040800a9914244c804a0800bdd034f88802408000c5044b00803c173228006a08005a7008c64808c080808d0012d48148087406b0000cc802406a044000e080061100339881240802629044ca0802c2280c8000402c700004a10a17c007e110fb0000a0808e7300cdec803808000890687d480041cc5cc006e082c6c50003888088080549d031ab8803c082152300048083b418b6e802420806ec0064080177713b564802a08002930c3e5880083645e80052080fa6d000ef48014088d2db00004c801e028ea000340800337032958801a28c634008a02a7d00084,
  0x800e7d007c38804e0800ffd00decc8036043560001a08065210003dc808208070ff0190f8807e719c0400365f0e80000208000591bcc7c81540802543000fb480320805ca7000410889810b6c0002008001b108002ab00e90100300800d8b0037a0801259e57c000a881ec800066f9e34006005049c006208b5c2d000038804c08001a506b640801808033fd002eb080180a69e0002408024af07c7588024080013302bb90802608012df001c64803c627f34001c027e3400185abde4000809d42400480809af700025480240800c2f00457480660804ffd000ad0801e09bb9c000c0800cb90192f48030080059315873481ea08427630000d881e601ade4036c0800a7b01299c83120800851001fe08008133250001855e8e00012128a040030427c8400641e43d4002a0800b5760c0c080020751e4000c45c604009a0a0c50001808000830800713027b41006e,
  0x8034f1002e98801a081b49700046c803661a25800100bc0280024b81dc0003e19801c00125021200058080028d005970802a0802afb06d254805a05a528004e080247f000e94802008010030304e48004080035900c48c80420250800020343840000a05c91c00c60800329b89b6080aa0805e1300178480520e605800600802add001e18802408015970020a0802c08006170431a880b408001a501eda08192a3be8402be04eec002ee0801525000c2c8034065094003c081699700129c80067d755800b404b0f000840b7198007408009eb02096080ae48cea4002808107c300063c80060800665008478801808163d90001388020080062301bec88004798690004a080500303c37c80060800d3d0018d0807c08002f5026f58800c0802d07003240800808048e5028c7080060b5ad40064193554001e8140e000b6080035f02c7048016083283d0000a88030,
  0x440e24003608000e50f8f38809c0800acf0780b0801e07e5fc00700e1384003008006d30a70f4800604b888001808002a5041c88801a2b5d24000a0804c2100885080960803e77000c9c8032080020b080023b057ac100220804dfb002994810808059210008dc80386bc354002e6c37e0080a08003a90048fc80442645bc00180800f590021048028069a440006080230b000d98807a7b679c00242379d40042bc51f8003c4c6ac0004603edcc002608cf8d500005880ac0b28f000502046b0005e0800d0300159c803806b104002408067ab002c9c8028036ccc0030036ce400140805c390019ac80340871e8700012c8020019e2c00a208235b1001028801c080005908001010388810030080097110626080260801a11002e6c801608000ef33097880200800d8d49e33886ea190894003402151c00080800a7b07f44480167da0300018bd3840003c,
  0xe238804a40806a4b0069b08024080a039001da880102de26801221aad9c005808158690030cc8050,
]

theorem S0 : RSFrame.seg 52065167000000 52065167998304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100414410404514551154110515154511514515414414555555411545114414514514115010505104410514554410504514455514554155555015514551514555555554510455555554555455515515155510554555554554514555514514514555554515415554554555514515555555545555555554555455555555555555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065166991808 0x0 D0 7651 = true := by decide +kernel

theorem F : RSFrame.finOK 52065167000000 52065168000000 52065167998304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100414410404514551154110515154511514515414414555555411545114414514514115010505104410514554410504514455514554155555015514551514555555554510455555554555455515515155510554555554554514555514514514555554515415554554555514515555555545555555554555455555555555555555555555555555555555555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065167 * 1000000 ≤ n → n < 52065168 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065167000000 52065166991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065167 <= b) (hhi : b < 52065168) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065167 52065168 RSData.cov b hb hlo hhi
