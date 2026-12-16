-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065248
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:42.957481+00:00
-- url     : https://prove2.me/submissions/fd2a6741-2786-428e-a299-85038e90d2d0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065248. Every even n in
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
  0x80045502a234806632d138002a081cfc00200cc87d900000480580829eed000ccc8002080016f08001c900a181004e02819c000a01ff50009215f0740024080329f004b34801802f434002a01aea000722e210c00180801edd0022e480100800503002e5c801a08015b515ec08803c08008dd7a9e008076a4fb5c004a080025900f88080604fdfc0007c080008302a6a88006080085f0f9f6c80020c9ec8001608029bf00ee74806037b21c041c02533c049e0221d800780803bad0033888010049218000608001eb18cda48014079604003091923400520800bfb00399080380696e000280804393000690802a1042ec000c08415e50002dc809c01d6dc008401d0ac000c080285b06a314802c02903c005e08006d9006a98801a0800815323c6c800c08070c70059ec8012084481b0000888004080044517eb0080142242e800582c79781618,
  0x802807002e4080341cc0f8001208030df005ba4800803a66400d20dc4800066080580d00413c800a08000650aeba080680800a6f0035b0804c080087145625880b4080003d08000f1116f71002c08003fd044738803cc60b00000a025be4004e080007f044b50804408d3795000028801e448c340036095aa0011830fd500270080263b043ef081d008007e1002fb080dc290718003855eb680018082885f00054880300800e0900fe38809a0842dc00c20800a61002f0080880e77b0013208015410022ec80540965d3f000024801e085a49d000108805a5bce2401500800119084bac802c087f39300001c800a080088300ad5880321b4ef40024080051731ab3c803c08d99ff000014800c09a6040012080cf65001478801c03c630001408008590026d880ea0b8bf4002e08eed03000018802c08106eb0003a0803a08000251fc7dc844a029418017408004e108005ab0096f102fa13647c0114,
  0x75d98001a080169300376c802e082bcfd0003488014080042d02a44080461f29e4004e080075104e0d880a40804db30006108076080019105a834801e08019ed0239888048080066500e028800c07fe0000509421a0000a31d8a4004a02e9b8035408003fb01c9d08064080176309eef88072092814001e150cd800420801565196c5c800ca5cbdc0002913c48003c01db7000ee7b17340050ba48ec0052129810001209a5f9900000c806061947c033806777401981000071038c5c80c608001a50800373008ae1000404f608003808041210173f880340803103000f0080540802a6d000fd8803608008c30ad454802a08000fb0216d8807208005ab6bbf7480088f44fc004c208c8c0050086ff6700010c803608001013bb30082b83263900220099ab0014c048338000408074ab000210802a68964c00140800745001ff4803a893c400200,
  0x800b5d01dec08046080095905687480080800653035edc807e064bf8002866d0f8000808003d70056a880940cf8a0001408017331c211880160802e9d009d2c8026081181b001900809408100fd000d38803e08000df260ee4801248ee180028094f0d100001880060c35ac0006081396f000ff08066080002987e6c480062c9e380078419388009c08000b30b56b0810808001c107fa40825a3a6b6400280800e710017348120080019101995c83a4080067f00cf4480480800599073634807ed64f180052080377f001554809e08004190250d8801008002c5006b2880082888d8004608001b7025c148006080026516c500800c08003c7139458805c08005b30557b080300800f53003110802a08042c5003d6c8076022a10002c08003290272c8800608006fd0036c48034022d7c002608a7d8b000028804608001371d568c803e0df4b0019086b110020608006bb165db484680822291000ae4806a08946c30000608054,
  0x568e000b00800841056540801608001cd026f1c805003d8ac000a080061f0d6aa0803c080531d00091880020800b23002f148058123abc0038083012500027480880800d1f00992482340800b3f01308c802c1b589401840acc7400a4083175f0000bc80889b5c4403ead75a4000d808006ad01ef308018084ae0006c08007550069788030035cb800329ddf2c000c08013370141a4801e19c21000160ec034001a842ed0002439d82800280802947000768800e1f41ec001808e6db500002c803c08c16b700004c803c0c631c000602bbd0002408000fb145ad8801e027cd4006c0816e4300087480480337b4005e04cc680002080014b017a3480d20800e7d05c4e080400803d1900a9e0806808025cd000710804c081a975000a6880c20823e2b00029c854006a4a402aa01ae200062080cdd9001e5c8010097d1c0002081f7b7000398803c,
  0xc1a2800140808fad0068e0801208002ab080030500749d010608357430006f0836230361c00fc89ea7401d4081cbc500024480ae0802267007970806a40d3dc00f80814c5f0009448138024284008e081731b00012080060a387cb00000c801403818c004c147ad40032d4a650000455a4a800540dc2c000660cf0fc001e053da800540800551161a9081400801b7f03ac1082040802921003298801cc19230008c081c4470001e8802a08485ab00009480a60800d85004b7880485dd6380024082ee710000c0802c0807f390061888076080697100c24c81e80802159003b14835408012b901d16480540812a5b0000c4802e0800397019c808018081c35b0001508012a24f14000c03a26c0024080b9dd00074480180807a590085ec803c080044300e43c80380813c4300242c8004080115909c3fc80300802e250156fc8024080f0f10000fc8042080df73001380804aa43bdc000a0800409076ff8809c,
  0x84877b0002cc805a5cd6b000a60800107073f8c808c08012df0b3aec801c084ba09000054800c0800b110350ac801e0800029483000800208007ed0ec54c801e106ac000a60803e870005ac801a08002ab10e44080062628ac000a027ba0001808001191b9c30800612a23c000c1bf9b40012078e88003c0818f6b0004b0803c080001f080006d0f57a9015c0de600001e1da87c0020080b8f7000d348036080017b080025f010d6903d80b7e3802e608006cd3f46d4805a0800151017ef8800e08006bb006c04802e080017f132bd08048080161b05c52080380255b0002a081d07b000adc80ae08010a501b2c0801208000970251cc802e32a0c0000e4ec41c007818d9fc003c08006f701780c800a080232704894880f608004630b3dcc8024080614b00024c80440508cc00120220d80072080048b197e0c80b208016e1000a80804208057b50002dc802a3ce8080050080003d08001750488c9001c0806b5f01ab508024,
  0x753ae8007c100003b14fac080c80806b39002bd0801084ed9000080800c5b248800800653aa3c003c080657102294c80900802851004dfc81980b291c0046020ee000540830c610003d8801e08286c003808018b30da804808e03e55002dc0b167803e410a4f0000e032824005a080013701c36080220a7ba400cc0803ec3002424800808011ef04fdbc8070436b3c000608009ef00aab8800ec6f1640048209444002426cbcc0058080e80f0028bc80060802ba902335880085422d8003008030850073788064080006102dd20803e08d8a4002a234370005a0800dff681f4c8006080025904a33080780800551826d60803c080359900a52880546fa88000100839a0002008261f7000fe080d8b188100040080100f002a90808c081a3b9000128802a08029bf0012c480180807a69004dcc80ea711080027c2880c80424081033700054080ce,
  0x8a34c300009c8086273118008808010390055f881bc08003c7041ee0805c080d9b50077d8804e0c0cdc001608010c101f4a080441852a80018080040f043d38850a0842e4d0002a481680802aeb0b0974805203c0600030080279b0192c08008b12ab0009a088f1050000248018081215d0007ec8020cd832c00300c644c0034080474b00722480120803517000de080020801bd7003304803a95a708005431c5000024080011b01c96881926124d400c60800fd95111b8800208023030864ac803c09bf25d000014807c080560b00066c802c57d984001008005bf00282c8014080380b0024c48010c8feec001208001f7072870805a02e83c046408001330c1ff4804c0809d2700255c806057549c005603ddb00004080179b0033488006080327700c42c802c4090e4001c08006c5008b14800808033eb00062c804608005c9002c10806e082bc450000648034043f8c007416a6440006,
  0xd2c0003fe185abc004e0800d851fcca8809408002cf3f174080680807105000a30800ad28784003c0806fd7003834805a027cf0001208ee15900005481aa080191b036f7882d0545d780024084df5f000090800e2bbe54004c288e7c000807645c0016028860002c08105e9001408802a08293bd0000dc80360803cbf0003b88006080321700b4dc802a029a98003017cca8002a080a5d300140c801e0800b5d2e2ec8801c1bc9c0001408003c708009350041c9001208001bb00cebc8010081473d0007ec83c60da958005c0808eb1009fd0804201dbc4002e033f300008052be0002a064c4c008208004270653e8828a269a2c009c01b5e4009a657df800d80fade80068080e869000db88054689320000a0801bd100c5f48038080018508002e701f33d0012020e4800060915ec009c1d0954003a080032b5214c080600824f9b0001808006,
  0x801c4f00d4b0852008001a3663ff080142e1d28000a0802159014d0c8030151764004a1c550000580800097035bb08002027e14003a080da09000ac880a408058f100077080ee0ce0ac0006085e84f000108801a161654000610f298004e0900c6300002c80183fb8f400480801b250fddd4803c0223fc002201c1700048080008905d840800c699eb80030696f18001808016bd00b5c8802c2449400064080029300b778800e0800ce30cfee48064080059f02b95c80da091be000fa55107c017a0800821068d18810402d1f0042444cb3800360ae1740006021d5000203047b000702a5070003208f24c00102dd20c009008007db08fc4c80aa019f1800120800b1b0020bc80545b213400180801c27002ccc8016080096b006810803c145668002c08008a50066208022080a4d5001d0480542c3844005a,
  0x80249b026138803067aff800340801faf001860814009d3a002e6080007f08006f701c71d02f4990a74008408000e3010f2c803608003736d249880440a18d0001c080281f0160f8817c0800b030242c08126a802ec001c0801709030a148092080065313c9a880162a4d4c002603e6600010059d00000e0801cb7005b248036023ab8003001de48004e3ff63400109e05bc00324f6b8800642e041000ec31ef9800ca083e8c700009c80080320b4066a0800fa7003c6080920814d0b002c2c803401ae14003c2a44dc003c080026b02c13c800802b67c004c0ccf6c0006080067918dcb0805403a00800080800a1f00348880460801979014d6c80960c69c0001a0802f4104a08480a204b7a80022067344001813310400387f4d7c002227e3a0000e026dac006c1a3d1c000a1517880314,
  0xb41b6d0000088142080033d00ad34803c08000e96d6b548018080052701ffbc83ce0801db3000cb084b622ea4c004057432c000608017a5045d688008083b63f0001d8801c169950005c372de800786114b8001e0801da5000d3c801e27ff50001c1eecb8001208035e7000e048036080fd850057d8804e08007c3012804804a0807879002ea8802808703030000a880d808012b90084a8809e0466340034207a74001408033c100553c81208ee454004c1e2e7400a803eafc020a302c1003487c9aa0013208010f301c674803e082809700008080602cc7400022080134f00138c803e03400000242d66f8001204c6b40042084d2930001708012034e740084022a2c004e1331c800dc080b70d0001b081a61b7a8c0046abfb88008c0801159156ce08010080003d08000e9444a8100301993e0001a080244100640480245baa04001e,
  0x37ae8001401e01000840810c3d0045f880901fc948057a126dbc021e77d80800121721a4008a08005cfa3a8c0800c12b67800164b66cc00060cb37000200819495000eb080ea136864001c02229c0060080011533f2dc801e08009ad440088803e4653d4002a144bd800528617ec0036080024b0484f880fc0ccab000c2081077d0000ec802408036050038a48022080080f0dfbc0804a08660c010608634ab0001e0813aa3c6b403ac68fc34027208029870cd910801e05fcbc0016080013396c5e8803c0808d01006f30803808000ef013960807208262c90002a4805a080122305a8388010080050b02ed28802a48795c005cbdd5c40046080118300b37080143e1f28002e0803b81066d5c8018aae3740012080064d007788802a3c2cdc00080800e27001964802a027640009ca1a2c8006a08bc44000e,
  0x80001d08002f90d168900420800185bc38a481520348e0000c7ae258000608000c70122b480640818bcb001464803231b9100058082dafd000420800e1022a400281c719c00f80b00a4001c087863500018c802a080006d08001010291a9004a08417eb0000d480400510fc003208024bb01840082e6080029300e8bc8216081395d0005b88258488aa80014080038f0800611006291007204054400242d269c008a0579b000a00800a3d16b21081022218d4002c0b91bc00420c35f0001e309c4c004e7df9c8000a08003cb06ca8c80182b40dc0026080011b080041b00dc79001c080155f002c7080060800e5907233c806e080078dd11ab8801c0800d1f085e90800808001c90b54008048156bf0001e0801b0500346480060214780054080c46f00098080060808c39011a34805408012532cfce4801e100004316bc10811a0801bf701ce5c804e7683400012135a24002208000a70b8ea88030,
  0xdffd40230080154300b41480040bd5f40054080025f08002dd0064d5000208d2b0f000050809a080e2c90002048036107c10002c051cb80030083b4550001b880be0800a637d904c80480812a850013bc8014083c91900005c802a0809167000430800608072fd0056cc8018080ecf500040c80ae0801169019808801804d6a8000c08a2b000420832a2900010480660e284004ea0808bff000744804a080f2090054f88004080044924d7d0802419df8800380816439000578800a080ff9d0043bc80aa0800599011990801605bd1c0078139bfc00060803e6300376880c20c53540028190f7403a4abab5c00300d7aec0016808f20004a08b306900001c801e08045050008f0801e172f34001008003479357fc805403bae4003208008db04802881ea08003293b235c820c40023400d20804f2d01e7e880160803f5f00063c8006080013301a5e0801205a4a40020080006d080024b1c3005403a,
  0x874cfb000028803008059570003f880160855f2b0000b4807208016c300bc58800e043cac009c0a55bc033408041bf0074ac800e043160003c080acab000268801008000e902c8388024749280004e08010690b1504801408001cd0dfce480040800905026934801e08010c1054f78804423023000040898fb9000018800808100a5002578807608192370016448116080fd55002ec0808e0800d8b004e0c80801295cc004c85abbc001a08210c70000c8801c08003fb0404a08068080130700d0d084560800f670035e480c408023a7015d448104b7d27c01ea0800eb905454080980fa8700054069128009a9eb65c0038082811500046c8064080e705001b3c8042090498003c08005030034808014a22d0800040a8ff0006c08005a7002f88806c0800b5775e220800808062a501d4b080480a9600001e087237300008c802208007cd013f80800e08051cb01db9480524d184001ce08cb1a70000248120,
  0x8021b5002f8880780c93a8001491adb0021601c3fc01aa080330700985080580805cc9002640803802eeb00010bce7d0001e020ebc00303c342c00380801999001ab48064099bf4002c13061c001c0801021258dd4813e083c7f70005d0803c08001df032a48801a0809a0f0001dc8058080120d000cb480060fdde80024c6e9a00044a34ee8003401b150000e07be8400de7698c8018408037c900051080f608003fb114e04818608007b501c8d883c014c298003205a3a40012ce3230000603c98c008408280d30000dc808e080f1d5000a2080420852051000054800c0800a130069b4806e03dc480034080247d0a64408008080040908004b1009b51009a080065500786c802c080172300d10c80600370240006080aca90002a88094080022308003b90238510014551be800660800c7708f714801608955001100801369001d9081c82351e0021c,
  0x808b9100ab54801e0800185038658803e0e61dc000a70ba08000802a5f80078081dbbd000a28801e7b4864004e07e070001e01d42c002808002a500a1c480ba0801475019710803813a24000940410580032084d3210003bc800a021ea000360800b57012114804830fc540074080329900080c80e8080046300453c8030080067901bc2480b6c3e36000ee0800e5d00d2b481b03ac9bc0110080683f0121fc81c8081949f001d74804008052730003e48008041af401420800fd308202080f687ec0400de0800bcb0810a88008080276b0016a8800408009ad7977608012080024100728480021d9858008808004c10fbb08801e0b2b9c00020816da100159880667d559400180520fc00b420a3ec0022080033b0a0bc080200802141030b80806c854258021c076f90013605c6f400da080431f0216b0811203ecac0026080013304796080ac,
  0x489e000a038e6e00054623da80206080655700ce5c804c08306b300006c80740800f7f00112c805486111c0054080042d135944803008055ed00051480182c1f04000a02ee48014a04916400b40815f43001e9c82fc07267c005a0800d790010708042089c04900001c8022080130700eaa88060083677b000048803608bc91b00002480327d045800240800557012170800a08005d101b8ac801404f37c004c080160f07f9a4800e986cc00118080267b009750801408102130001a8807c562ef0000c0818b1d0016f8804a0469cc0088036dbc000e080305b0307e8801c02e6e00026095056b000014806604a8d80030080051721db58809408005fb0b0dc0828e08001e701bcb4818c03426c05ba06ac58001208027c50015c48006194158002283922c0002078b2000100800097026700803221b434001e08249650003208004080047f00a2d88042,
  0x5348c00064045180028080a079001638803c08000df0222008048080006b024db0800808002bd014a208016080007108001af040d1d000c7c50e4013e036060006e0811bc3001b9481ea0b7cf00120d1b2f004f2080060d070ca48068080328d0040048018080e2bb000574806426178c002a98025000360801727012d5c800e08012fd002318802408001f31584a080ba08c62ed0000348030080210d00e0a4809c0810b8300052c802201c6500012080020b730104804a08123800547d08f0005a16630c002e0b93a000304e57c0009208000ad2cd8ec800c08016d90398b48016685938000c08004430096c0808a26403c013e0800107096c3083240800133383b38801a0800313d8232c806607242800060214640016146a90004808005ad0038a080140803191008bb8801008020ed005dd8801808002332a45a8c0080803121004ad8804e0802f8305994480ba08133d90000f88114,
  0x80348100f040803c1e6b9801300805917026f8880ea3a5ef4001e0801cf905ec98806e080265900ded480302239f401080c337402e202f2b802040800b11009d408156080011501dac4800c03d09c001c080175d0d3554803c08011ef0893648032033928001608b20c004408001b70414c480a821b2fc0022080586d004e60802a29f30400066fc0c000120800d0304d3f480c008030cb08055c80fc081ceb900009c804e075af8001408000df080015d031ba1001208fecc00e808abc400c608000fb01e2a080b00800be918cb0080e2109c4400a205644800bc080067900398080901a61a0018a0b5d0402c608001c900b0c0800a08020270462b4807a86dd28005409057150000108180175e70002a08005951ad95c80160805e310080d080060b2d64000e145a3800300800d2d00e30880280800251514578801299a19400cc08f660b0000548014,
  0x800251016b2082025ed78400620800655313088808e080f02b0002648072081085f002bf8802a14382c0122080759100500080160828309000a44800801acfc0022041580004e095214001408032cb00185c801e0290800016044c34000e0803d6f0008f88060080763d0002c8800408000a309ab90804808004cd0848a080084074b0001e54036400282ec1f401fa0800e8f00a79085c808011d7079740800819aef0001e0802ff90955dc8006142ef8000406e5e000382e913000640800347026d48802c0906b9100001080300803703004330800c0803fbf001eb88016080360500ad1c801a022588005236ca5c00ec37c4fc0016037f50003008094e70007508014125df800165573dc003c08001330540248018080130d090ec4801a0800b15009c40812a214fa4001e08141ad000c90800c5980f8000c0803577039f008012080075102727c800e,
  0x721e400d8346084015c076f3c0004080f15500437480020803749004258800a06d41c0024080660700567c8014080f2f9001fcc80280800ae506ea3c800c02e07400c608025cf016260808c9aad08002208001f70dcf5c806c0800283035f6480da08008db0782f8804008cb380008080033d01a0a880482cbf48016c6afd40010e1ee01c00960801ac914c2f881a0082be59000068857c08087cb00fa4080040ee4b8003003982800088261980022084319b000114800808003711e99d4804608009050befc8805c08001eb00ba50801e07739c00580801979008cdc800e03b518001c080007108002571a95b1003816b80000220bd2ac0008080107901cf84801c0805053004284801e08003a90053b880900801b5901b108815069bb6800020875967000064801e0800049c157788022129a8c00689241e4002a976b7001720808b5d002a6c813408001330178648192,
  0x8003a9011550803801efa00030080034700554080241030b800363ba2140028080138700f51c804808002571a499c80021d9f38006008046d5002548803608028810163948012019bb8005a0800509054b3c813814c074000a082253b0004e0808468b21800860803379003fdc80ba046a4801c60444b40264092d5ad00003c8020080becf008f5480960b625df000008802e021dec0204be16dc02b8080a351000b7c800201a50000240809ac30028b8800408009c7002b50801231d364000e08072ef000670804e08a787500002c807e036db80060080319f002cf8806caf52c0004608007bb00759c80121079d000621071ac004c081eea700026480080800d2d49fc4c80121f4f0000640802905015e28804408004cd064450802e08088fd00375c8014338af40006054a60003c0815f9b000398836475e0a0028a0aadc40036a560a0002a,
  0x8000bf08008dd017f91006c3074d8004e08007eb6156c4802238b12800660a83b4007e080440b002a308080080076d010330828e089e22b00001c826a08344e300032084504903c0000a08008bd02d7ec80380800be108b98480303c538c009a13be58000c080d44b000150803c080017b1db1e88056043f940016080041b11c7c0803c080164f0053288024d98900000c078528000201eddc002e7427e8001a08006df04f2ac801c080085100767480420807db700442880481b046800120801b6b01cf8c80a408032d1047d148010050934007232c388007e01dd3c0086078e900088083ead3000180809258d12c005445a75c004c1b40bc01bc08077d500063c830608014e32af5e880423440ac00500800e1700658480400808c1d00069c8062024950001e0cc0c4003639ddd8003a4a792401020771f0017ab58ce40006,
  0x81df5f000174812c08000590333b4809e08013c3002c48839a0848ec300006c8206080269b00e4c8800a0b6bec00b6080109304b5f880121e49640060080021d00de64801e3e42a8009c0920c61000010805a0646ac001c04c0bc004e080107b000f78804a026ddc002208000c127bbb0801863b160005a09a420f00000c8026514be0001c0800257010db880026e3b240012026540008209750a300000c803c0361ec0038a8edac002208b6b000320359d4002a0806da5000e3884080faa4804b6080c24b000184804652b9900060bf0d900032080044900790c80060800ddb01fd6080400812b6b0029a08044912938001008007bb0022f8800c10ffe0004acba5bc001c0f485400120807c31002fd08020084c259000070800a1ccb9c00240d73dc00420810cb7002b50803c0807ba9001b18801441e2b00024342a88000c,
  0x280c40000a38517c007a08013f300e3f880340804b0700045080080800049080006106644100b8080021d00aa70804204095c003e0804c0700ffb0802401ebc80016080121f0139d4802008529ed000074802e08000470b76c0803e038b1c0046081f6eb00070881340832731000130800a3785c40096080013d01c290806e089310f00011c804c080019901311c801aa10ab8003408000df013c8080380801741014570805a805184010601c1100138080090501f1a080e4089b1d700007883e617d68c0138080071301203480040cb76c001a7a48600028080002f080023904d851001e0d7dfc0054076cec002c0803dcf002b9480220800b8d04deb0818e080017f32396c8078080ece9006d4c8070130ecc00141030b4000c0800827002dd4800424630c000e080021d273b808070080136700c5a0813204bf3c009809b944009c08001fd63e52480520800427024810808c08001756f9c08805e,
  0x824fb5000ae48004295a4c002a541458005408002e302db10804a08771670000448088c64e8400020800b2358a548823a080634f00141480ca080023b009960801e099a66f000024800609e08dd000018800c0918c00002080b25b001484800c080680300770c804c08080a5000d5c80260800cc71cbdc080100971a000540802c35036978805008018370014a880100800bfb1080a880ec08001eb080024b0280a10064a72a880456081b66d00030c817408001c104efcc80ba2806b000140800509065a0880280841ac7000468802c080dcd30013c0802a081610b00072480d808001b10fc4cc8054082e59b0000a4800625e9c800180801bd7012248801c08178e70002a0811008028f7050600807c4031580048080474d0162d88126116cac00e408003d100c71480240f21e400020801e8f04d4b880300816853000a588010078768000e16d4040048025abc035443043c037808039eb06197c806c021cbc001e,
  0x62d2400080800ae70d012480700437f40032080931f000958806411e0b000e67fe79402d0080da2300022485ee080e580036080345500272c800a08c029b000018801209c534001a084dd000d61247ac00300800cbb0d391480180800c4101b204800e2fa358000c0801ba70bde208022054c0c000e0800a7f038c8080248a2918006a08005170059c4800c080016f00dc448048297e7c00ae0800abd01f6e08036080014b5170a4804201a3d0004a0c402a90000048058080293f044bec802a08045a302aa98800c9723c00068080249b001070808808032d10022e08134083137500014880300802b6d00165880524956e40066049f38006c045db000960805ffb0011ac807a03ccb0010cbe3998017c0291e0043e0452fc003c16f064001008001198603ac803c0806b1100e70c8086080081564c4c8800a08002f56954fc80020801a2f001db0804e,
  0x55eb400a80807af900021c802c394604005a08000950af610806c0800581010958803a0841ef900003c803c0527c40008080079d00c8ec8048080016105bb94804608308b10001e0800c0800d8d08b698801247e44c0062061220004608042610004bc80e608002cf08002dd00d769004c081e149000d508012b0706c002a2bf0f800bc439240001c080055700c7388014080035b0078a0802808000250800035082411005408253d3000cd880c20825513000de48228080790700049c81200780f4008e086028f000168802a080154900b94c801ab214d000821e606c0446086fa250000208042020074000c080a27d0027ec802808000bf04c374806663bc28007e08418e7000264801e0800fef014a90807a0800fa32281ac803c08140590000dc8030286b1400660801d4b1b33e8804607d334000e02e3d0002808010b105ac60800e080149f002dc4802e08017ff0ac1588018022758002c08010c1019360800a,
  0x80064911b94480de0745f800380b3c93d000008800c080ecc9005e1080a808001750117208060089a86b000020802201dafc0018080ba17000ad480261dfce000840803f8b000448801e87712c004821e68c00060807e9b00028080220f95dc000e1ca4a000600800dcd00bd20801808196b70003b0809c080b5ab00830880063f505c00cc0800a97425e34815002722c02200318fc00540801da5003324832c0aed6c00040802965001bb4804e08202d50009f08008160e40005208003352a3d8c80124fd14800680802a9d00123880d0165c18003219020401660800fe9116c2880b6cf886c00280805347002244803c02730c00382c67ac0006453868002808025bd0fd0c88054071eb0006e21985401c88d3e8c052e8f58b8003c8507500004080103f4658288036080094f012ccc802408000e908003e501de8d00860800293013048805e,
  0x17827001848986c8000c0a3a70006c080027700f4f8803832e6e80012081b6af0004b4800c080571f001d3c802865aef400060801f9700b8b0801e35f4e40018ba0084007e080368f00d5488026b253d40010825d74002408001195dca148018080058f0e5e3c800805d2cc0034082f07500069c80240ec8ec002c080cf5f003c04803a03406800326725ec01c251e11000820801e6d00f2648192080006108001e72ec7e9000e4df474000a4b097801f40d6370019660e484004e080552b0283c880c608001372355b483360b96d0001a080033d01e02c804008048b9000d2c805002f41c002ab36b28001e08017f5000ac4803a080062f3619c88044080045500cdf0800a080438d001af4805a080025148604880144e4a80001e81ed2c004601ab080012080119b1c8fe48032114ad000c008016a900e0b081120502a4018c,
  0xc9574c001c9e823c0030080009d01f02c800e0834b13000058804c08052c3005eb0801e6a9bcc006638f08800380800b1b4f0fa8804c7d2ec0000e0806ff5002af480c40643140014236ad400c607a5d8008a080033d08006b900772500660800923386a9881001976b802728429cc004602c118006024af68000801e9f8001e4f0d54010e080139d047410802a080283d005014836413d1e4001803705c002ac09030009637b2f400f808089ff00517480c01ab8d4002e08002570217c880320800ab51a9fb4805e0844387000048801249cb240006080c56f000918802408002519b6dc080e008015c1003b8080040800a63031338801e080042d005214801a10000c10386688016080122b00a8848002080008b08000e5020a29000601f90c003c3e3aec00240c1004001e0800823457a508040080151f010a7081101b3d7005e8019b2000a8,
  0x1afc400a21d427000060800665ae4a34803e7e9b78000c080058f0e47308054039e38001e080618b00077c801608005d1007da0800c31ddd8006e0afd14001608013813d53c0805608dd2400521ad4b0005a7a3a0c006c0802c170b36dc81ee082771900045884cc08040f70191d0803210b9bc0024046054006605b978003a09ae4cf00000c81080803b5900161480800a1c84000437ac04000604a6a0001e5ed01c006c08eef2700005480c0287b5c002c2ab8ac00e409618400103ff9540056082762b000220803c04a1880010ca4388007228c9ec000e08004810335d880180801bf71daf08800608004490096bc803c081066100018480a201a6300022080166d009f0c8086411b00015441608805f002eb68000c0801da51a22a0803a088213500011480600800c0b117c8480c608000e5080021d0ca9210002,
  0x8000b53f967880180802d89000c7880de0831bfb0002dc802c0800049080023906c31500480ca63401b6052e8802ac080005908000e9a57d6104742bfb28008208004b104e12c803e1a7a88000a0809247000bac8060082519f0001a4801208037a9018fc08024223f38000808053fb00d438800c09d0f530000108088470f4000301fd9a0002408004070f25c88056822814001c90c594001a33e6000088080ae8b000e10800e08000d38a9f348010080e27900191480780800305004c2c801812bd0c001e08096fd002fb880240843b350000f0800e0fb74c002e08017c901b648801e5c7a74006e151a8000640aa3e8001e08040df0083f4806816561c00b4d2337400109c5874028a0801c0919451082560805b1900063c818c02ee9c01280800ce32191fc80840800b99012a9480300c916c007850e63c002a53a0d00066019bd4000a08a021d000030804e,
  0x805035002c4c80480804723003d7480267a67280040081842b0020b8800627702c008008008cba6e934828e7a239002fe08003f5006abc80140803ee101bb74809c08d97c00300352e4001c1feb040008ceb2dc00b4080545f02b7ec803c080034700f0ac80886c72240038080bd59000d348058080b44000c08000490f03fc806c3ab504008c080116906e1bc8022709d70000c2d922800120803a1f0477e4804411b03400163009c0016401fa9802f208000c7080013901731d0320080074f15919c80600801543005224804610a50801ce08013f90029048066081e46100036080140803bcb0690e8801208002830102ac800408001bb0774e480720e54b800200800a61ba5a688096080148d0038cc805a08000c1bd5038800c04d390002408003fd01ec38800c078910000c080067f2f2828805215795c00240678cc0036081f8a9000660801e7a87ac0036,
  0x900a8d00002c825c080094d006654820408023e300bfdc80125470c8007e1b4d04003e084f03f0000a08030087b0000400801871000d80803e08200ef00097c8024250fe4007208012bf0092c88004096ed0000e0803c6b00052c80240b0cbc00105421cc000e08216b3000a10809a08093dd0102e480fc0337ec00c808009ad00c3a4827c0627dc01fe081d4ef000c808016acff7400380800101028f048016080079d3f8bf8801408d4c230000508016080146b0018b4804e276f78005c0f2510007e3ad47c003c54ed440324081698d00019480160931080012028fec001e069588004e0439a4004e080093502f610801e9e9484001408006a101cb9480520806c7d009948805c03dc90008808022b70897c08020179a8000f45048e8018e336a0c005208012b3014f58803804148800ee08000b36dd8a480c208083d5000b78803a,
  0x1b7c8002a19e3e4002603c69800046076500008023d200048080094f093650803a0801279018c54822a08029a100834882f808019971aadf8807e0800595040ac483e0040cfc000c089262700004480241d57cc0036098870000645c3c400340bdef40044a384dc0022080139f05ab10800e4d692400d6080055105aee88012080a6c1000384800c09d4ac001a080166f000f888034080c64f001ef0803008011f50832508090028e900138080020b0c5b8083240800c41008ad880320801b59203e0c80647eecf4000c2c09ac0020c1402c003c081d4e9000814801e080844f000200802e08cd67500002480140801931061eec80100813d8d00060c806e899f800012080595700382480d80818edb0000ac802a08002935e7798802205cba4002c0801feb03068c8018acec7400b40801a6b01bc2c812a0804bad02751081c2b714ac015e29801000ea,
  0x828d2d00018080020b159c001e081598f0001c0800608050c901de0c804e073c280064080113920c85083c20800665052f6c85d00cafc21000004801695538000080556d000185c01400058080035f15e190800e710d8c005e0800f670233b8800201ce940034080c0bb00036c8006080becf000240802a0800443007a1c801808000c101a10c801e5a648000780801025015b108026654a9c002808009590135fc800c07ab4400120801a350035b880500810391002a28802410a410000407b948007a0ef93c00d2171070018a0801567007cbc81c2027be80168080143b000c18813808003b3038ce880840803215042750833e0ad3ec002a0805ca7000b80803008a26df000020806a58164c003e091af0002a080074b006a64801c2894ac003632167800bc0800b1b12b66080240801a51018c28801e08051df002bcc8052045ee8002c5c6e600004,
  0x8005151c5ba880100424680026080088303d354805808005bf02bb2481c2080008b080010d45526907440803db5002490804808004454b516080260819def0002bc8028080038b0800515008e450036d89eb8001e03312c001a080020b02e56880040800463007b608014033668002408008272f4770805a080a65100413c80183d8db400120800cbb123d28802a45818c0004a5d22400320802f6f007e0880062d9f44000a0a120800320800dff005614801e08016f70014988036080030503863c8010081a8c004e0801ae30026408066080033b0175bc80800803b9f01727c84b0021f1c03660804bf1012328805201c17c001a08041e70005f0800a0801d89067a3480900800fb3027444807e02634000180803d9d009210803008004ff020f70801209b51400c008004bd006eac80126f5748000202ef3c00422ff1a00034080b2ff00b0b8806809b6a800360804b0d001d6c800a0890fcd0000d88054,
  0x80258d013b788066a68ad4048808200dd0000c483480b6914000c0811cbd000124802408719e3000104804008aeeff0000548006080586f0003c08018080ad050026d080383afca00004c407880024030cf00018038160002408002950092b88098060868008e0264b4001808003471471448018057dbc00ba080150510342880500837d63000548801026ef680056080184d019ce4800458f29c0044184c34006c0588a402e614dac80060080189d05014880e6089ad390000a4863a081f3490001f8801a08002873405a4800c023654001809bf5400240800209322ea48018a8a12c00540816025000dc48016023cd00002a8c6d4000608090850002c08046080139d0d676480060800137017118803002f3b8000609b70c001e2e320000aa080023929035480400874a7d0000fc802a0bcf5800a4080bcd50051b0802405af680018,
  0x5990ac006c0933ecb00000c800e089ceef000020841a0800989002efc84ea0858cd30000788026080008908000e90229c5005e14421000920803f91000c34805414acdc000a080049d0255f0801a0589240024b38004001807636c00ac0800377366ec4803208027350cde88801207e88c001012141c00360883f8000e0ad914001008001cf02fbec801808038e30012b4807e080009d025a70801e09466e100000c800c08084ef002f9480120569e8002408059f300045082060bf7eef000004815c03712c003a0819895000198829611a01c0174c17f5c000a1d9a3000120884dc0084080215904be94800c080e5cf004f1480a8080017500a464801e08000ef02af00804802af90003004a5500014538438004609a5c1900000c807a0808243000368818008027530726088072195b24000604077800040850bdf00033080020d2d24005e080189b023070800c,
  0x8029e3041e348006080467f003e78801008000b502a4688086259474001217ed18007e335674008e060f90000808051070014e080065b67fc00060800f430205a88142881afc003012852c001e080080522c518801ed8e6f400b4081387d000fb4805a1d8710001e0800053041b2c800c080e755001e0c801446309400760816b1f000258803c0890d000ae08006bb44fd2480c80821b4b00011c802808018ad029db4804a0804adb02866080f00800065080009d78df0104aa2767cc00e8046a4c00143dd0d400ba080079d0c56c0800a080058139cf24803205a8980064080002908000350cf301003008287e1000060803c01a1d800bab7a74c0014080f0f100097c806008000470b2c64801c46e14400060806947018648804a7eb2b40052080015b080055701e0f1002a08025f7007074808c02a8cc00b20800277009d80800c0370f8006e0320a4001208006bb0070a8800a,
  0x67aec00b208000e359f7c0825a02291c00ee0800e59066c90806008006c50063308390080f9fd000690800e08134ff000674803a0802f29009cc08026082ae4700017c80360da3c80046081f943001674802408024df002bd480c608078ad0017b8800e08051b900145c8046595080001a0854c9700002c802a080136900255880544f0cf000f001ff3001e6080108500170c8124080493701fcec80840800fa7071ba4809208001a508001f304abf1019e08025d906e6d48082040350009208055510294dc80b808054df0359f48114b686a400305d4e6c00060d05d80036085e0c0020080004908001b1059a7500a808000d30800283018af500720810fd90030b8800c0b0e3000060bcf84000a08001192c0f10800204571c00060983b330000208082666ec401800815d37000354864208cecf900001880560c75ec00540800b570037ac80220800d2d040080800e0809ac7000ebc8012080028101d9c080480800955027df08006,
  0x800b11001950814408021d70016c8815c0800dbd0a26f084020916bc0312049ab8002608034130493b48006305ff000480800ab5038ae080120cada4001e22aa80005408045d90053088012080718300602c807002fe8c006e7654b8003c1fb680004c0802573001d2880020200e4004e08054530004788060080085d003178800a080061101e15c803008001750fc5dc8014040774002a038258002e2754fc0176605a500046080044304d7b4804a08003df00403082700826fb90000d08372083791b0000a4802e08004cdcb4f3080140802fab0818088016082bbdf0002f48030083bb0100012c806e080002b106a8080280800047180150801e28001400de06bce8007a03177400720801f01013a20801008010912a6cc0801e10355400181d1abc000c080029301451480b408002a117505c80260801ad71ecde8800c0800779004970809a080a04f00795c8054080028d1534bc8038,
  0x800f170342d880480803e77000498805608002cf03d19c800a0800097042c78800c09cdb000720252b4014604984002f207f6a4013e04a220002a080055734d724828e080adff008a30813201f404009c4bdd04008a4c77c0001e081ae8d000504806e080fceb000568805e080019109420c8014083ae37000074801c1a3de4002608037df000bc0800c1b6ef8001e08009a902f38c800c08023c90009bc8012080065b0444d08072bf39ec004e08000c5021010800608008db001ccc8052080006b080011b03f481001e08214cf00056483184be9dc01e20802c870126d0823808001d3084660801210000ad017dcc80480e508c01e241862800065c23e4004601f77000360804549027084801a080003d0e91b0802a3bc30c009608017d5011c5080340800a1f3bd888803208002bd019b94801004bd5c0032080147100a960803c422228001211afac007e080044f062248804c,
  0x85ea4b000034836cd4ae8c052e0542f000041e055800024c1774001c080e93b00107480020801241133e6880340c16e0001e7e5b1401be8c02d800360350bc0006080100f0018d08048aa2760000a080756b000b04805c08040b700065c801c0803dab00dee4802a08154ed0015d88066080e92d000ccc801208005cf055188802405d7b00024027eb8006008380ed00007880fc0800df3072f3084620800b3f00ee44803808001f701fe648096057ad000520cbc940050b13fc400340800b1507878c80323427a0001207971400165c6010002c1db1c80018082d7ab0005d8802e077b44003e080b647006c7081380822b6d0007408294cde428000c09248000180800599028e508016383c7c001e37c1e8000c0801b83005fd080381721200036085dec00065e020800b40800283077080800c04fa380028,
  0x8000fb080079f018ec50008084915f0000ec80240803b0300425c800aa9bf90014409e153d000018801e08218ab000edc801e08025bd06501080383c84a0003408000c108001d306fe2900260800c0b00e74480160800ad9024cc080687489f0002808002ab04d1608026080b2c7006df4804602fbf8002a0808cf3000b4c810408003470621dc814e2424f00036080802100075c805a0759f0002008015490029b0811202b5540146080038b54064080f0b8b22002e0080017b01ffe0806283cd34005a0800167015a288018421df8002e081b9730013bc80063fb190008a535b54005a08264070001c8807a198fbc001c03720c00060851a970000908014080266f002d588042399434000a156e70001a0c551c002289cbf8005a08021fb0c44f480140801541003ba4813c0802acd007bfc804a08011050016f0803a0807e6b00b90480c601c2f0000c08014b709af08806208001b10c02248048,
  0x80543700050c8006080052908007e1003bd9001e4c500400720a5c6800400800713127f68802008003d1005668801e338bb4001c080013908002230a8295001a080101f00142080060803eef01f7d480703ec244003008007d30104648302021bb000040851b8041a7429d4004a09f2000024189d8800a09f98580096080019108009c70090e5001a027b78005e085084b00033c80420800071050b68806c3b310000025b5acc0094080410b003c9c801485c18c004037601400b61a014000220836a4f00027c8038a9774c005e08001010566108018084a603000060804e194934005c080064d00f23c8066080a9fd00ca00804e080042d0034cc8136080001f0800293093529026008945ef0000c8800a0814fab0001a480300800a8b089304801a8df530000a081110b0006e4803808002d70261c4845603eda00136080872f00021c800808abb5f00001c80c016d30c00700a0b34b00000c8084,
  0x820af50000908042312b1c004a0803f3b007fb880100802273030a98803605291400080801ae311bf6c80287d7c54001e080181d001290802a08026650019a4804208000131c7e3882ac01d64005d808342d1000370801c47200800201e6c980064080007f08002e3102391002c084115b0000b8805a04a2e40022033a80005c081075d0002088030080049d006538809c091db39000010806c0857a8003c0b0f20001005364000180bda5000020ba768f0000048064077304001a08000a701da10800a080011b747da4805a153df8009e0801d7b015fac802e08003fb1152f080562dd2640016292c98033605c5d40050508a6c001e0800185384cb0816632c03402b40829813000574801e08021f101b8608018ac489000340800053080055d038ec900147412600048198830001605f574003027e7e4007e0801ab103b568807a7f3f3c0090,
  0x8008711421ac8032033a4000120801669000e6c808208075d900e3e880362037b4007a565a38001204d734000cbe2f2c003c081903d0000bc8040cc97a4001842b40c00020802a2f00733080364f582c000a68fa90001a728a4c007e08000651280e080a80aedf000ca080010101f824803036990c002a0829b15000168806211776c000c0801a3f002044801e0803eb9002030803601cec4005a08012b3001bb086a2080d28b0015d480480861b3b0000bc8162080205f02dd288028080429d0011b8802a08000e59b74a4800cbad464007e080009d08007c301758100201e8840006c08007cf5ab9d8802e38eddc00360801ee300222080180803e87011730803c125f58009e0225ec00ae71b1600010ac83c000122705f40002119ba800165471f40012579798005408003a101032080120800cf704c3d480240803bb9000a2c8042,
  0xa848c000c080195b00162c8032042340003008024d7001d2080100802fab00414080980801aa700fcd08076083fd39000534804a07ec1000120800355017ad4801e30bab000123871640036080808d0019608096080f115000ee48012080033d0243b0800a0298ec005017384c008204de6801a40800c1176e030802a08009fd00222c80e604139000de8f4dcc007e4e1d08000a08936d300003c80020437e0004e8cb57c002208000d30800373031c8141d60813dbf000e3c812007a624002a0803fbf001dc0803608030d700a0f48016276bb800c80687b800e86af3c801f40e6660000608372dd0002fc800a0877a110000c080020812c2500035c801608077a7001f5080383e95600016420d74000c080471700b724802a0803551003fd88030036d9804800801e49000b28830008005e70029888044080181315982080820809991000b7c80200801b55153374801c,
  0x1410a80080081b82f0002388012600e14000a04c9500066320964007804c5b4003808002cf03aa2c807227fd00002e0800bb903be8c802c22fc3c034eb2dbf0012c080398b0100d88408084b1ab0001b8808a07b5b4000403557400d2080007120a018c02a01f704008a08db287000060800c16fc6800060801565002bd4802a0800095080077301a6290042113e8c005608001e7a563b8801e7a6d7400100800e21028794802a08000c5080074b016ab9001e0801b41033cb480240802363002664802a06e5500014115198009008009070029a8802e080010f29c73c8014031d6c009a0800377080055700567100069d8924008c9cb22400220809ebf0001c8841a080013d1990448080080178d00478c83fa1e1c2000200800db70a29a080580805efd00a7d0804a080f26500254c803a091aacd000018803c02367000122110ec000e080cfef003b50802232b9a40018,
  0x80280d0011d4826a08050b702ef188028198b8800020801f1b05e4bc8070891b1c00180800371080057700876d0072263760001e0800cb901c19480a8019e9c003c20dc6c001208004bd004ff880540a6110001e50ce5c002a080041903f78080360801a21077cac8084080403f01e7bc800e082f8790000b0801c2f5758002408049d3006030801808000a30800239157ec10024703b48005408002dd02a930803e08039a70011cc81300bb73400180b72f4003212a6a00012085758700010480700819e2300011480800800a490114f4804e4b16c000660800cb5004e5c8126081b0770005a8842ac654e4006205dd700262080152b000c54801435b0940054081fa400520808bd5000d38806c08001b1215d00806e083c1210005fc801e1f026800300800029061c888046505c440014022f4c006c975fac008408060110006f4803c03f6ec007608000fb02cd908024,
  0x8002cf02c07c800e0852a2d00003880600841d850000f8804e3d50c4000a08073ab003468801e84567c002a0809a4b000a3880380801f9d00b1f8804e0808d71003c5c800608e4b00036019f0402ca0583f0002e08004271adfe4807a16d3c000d604f14c0176273fe802be0800a930049fc8028080091d4a0934802c13c81c004e17c1f8002a0800b5d01234c80220a65f0000c080006d08000df061a590002083050300004c80480801a7d001444805e0813f0d001a5880200801db300e3a880540800709016f0080b216a31c006622d070000608013af01011c8078080026507bd2c80180801d2300156c80a4524c8c001001a304001e0800043080011b0b160100360800e9b15ad9480ae02e5a800080800e17004718808a0804ad500bb84802a0872a55000140801608011a50057fc8012d82610002008009f500ef5080280808c8f0046208048081dabb0011108060348c3002001af0b0014a,
  0x81005d002ebc8038677ecc00363a39a8001808000c146dfc8804808031030076b880040801c2b04e360800e0800c4100f64c804213090000dc0f8148000e01c774000c063ea4004e082fa0500024880d20a2754004202c4500004082d18700022880302fc8f80068080545f0081f88262080014b4fa54481c808022310bd72c8120d1502c011c0805617019c8480420225980004b0e440004808008690234f080ce08004b1caa1d48046080003b0b7f48803603c8c4004e6e100000320801807002c14800608013f3166d308006080f4db00050c80760225a8021e1ded9c003a04e528010a0802077000e5c803c08034f1000d5480060800c951ac530807ea979b40028080570702d5dc809027b8ec040208004d5002ee0808608005650d801c807c081ff99000954802024cf34001208057d300032880240801ba700097080be17adec004207edb00036,
  0x801b591fd5d883f008003fb01796881cc99ae6001760803d1b0018d480120812239000eb0800c0d1668001c080016102e68081742f2ea800ba0629f400360865a9d00004880021b657400580804a450009b4805c080194900e20c80040800fa3018dec802474553c0012080191b00c588801ea3782c001a0800b29009d48801e15050c005e270270003808005fb002f00801608002ab0800611008305008a08c0400060080008901fb008012080c5fb00105c80ba087ac4d00004880480800679165468803e08004cd0061b480345e5c3c005a01c2c0014a12962401081e4adc050c080135d000d34805803e6dc007808043370250ec80140f3e14000608177c7000f708012080c6dd0053a48046020a00005c08029bf030ec880040805803000540801808029ab050970807e0806db1000504802a080008309e340804e08010e7018da480420800125113220801a04171c0054456c340040,
  0x80033708003470247d5004408377c300007480de92e19000d0080026b841dd083921da2e401d4d53dc4010c02f5d4000c08000e903528c802a09a7a00128081fe4900059080060802a7301a4f480960800115080015d0158f9001c313560002a08002f5027ce4801e11a090010e0fbb74009e0801079406b38800a0aeffc0020080106901b4b4809a45da100138080040f05a3c0809e0816121000fac82ac0e54ec023852407c006c0800b89001a4c802008006a301c64c80a2074c600042091b1c004808078dd0001f480280800a57001f2c8084080020901ef6c802610ba58003c080739f000910806c0801ec508a1b8800c0800dcd04aec0802a0800d8523104c800a08008833b4768809c0f3ae0000208001df46094c80280800ceb2b7424803e0298d000b4080116f176ed88010080107b00355880069f033c00ea0d9b1800540f7740003203a7ec005a5d965800a8,
  0x8019b50e4bac807e72da40008c15f8080078080125f00491881d40808a410002b081c2bbb06400240802ec300bd648016080024b00a0c8801808025d900bfe8801e06ea6c00ae08019a300acb080420801979118efc802c082f1770002fc80040802e370a371c804208000495f3f888020080a931000a7880280805eaf000708808c0800af10bd4c084d83635d00134075d88003608026c9000c7c809408000611c7d8480140ec914007808004a904531c800a080031d0065b8801221defc001a0aead0004208000bf70588c80a21124f80024019d0000a60800aab0015e48078092864700000c80620834b71000400804e08011c51e1e6480220463e000540d4a78003e0f1a54003c3ff9bc005e080015117bd288060c6f7c8004a08000a703add4800603450800a015d4e80036080283d01053c8008475cdc003008016a90452cc805408332bd00028c8006080047f51ab588082,
  0x837333000478800608012df001114801e080050302eb4080180800281094150807e01f8bc009008009a9180c648084022f1c00240865fed00008c801c10dbd4002a080001d1d6a7880d40800161016310820e096234300002481b20811821003df0804819a66000240994a800160801619033a8c80069b4960005008b021f000040814e9cc54c0050159764040208001990800463013781002808003f50089708066080051b08f4e4803217de0000044f57980056c862fc00120807dd50164788004080062b0061e080120dbf24002c29f134000408038a7001b84804208041ef01e948808a1e8ed4003e01c9b80018080326f00686880ac08000f1080011901d1010078019d70001e0800445080055100acbd00b60800a310027f8802a0330c403c69d4f18001e81f574003408043c70152f4804208002a51a0520801e0804d8d01c2548006499818000601f73400180d8e040090,
  0xce9158004008000ef00f678802c0bd520001c08038d500f438802a080194900f1ec80960802ba3018f18801208113ad00119480660800481007f3880300a1928004ecd6b8400140652b4002e0893d670000188042080366b0023dc800c08028ed003b64802a0814e670035288006c1fdf400680818055001e7c8028080013902303480e4080008923499c801208000e32e0590800c0b86f8001a08020b1000a9c80101dc72400240803aa5005eec803005846400d201d2c80056c816dc005e0bfdf00002080022d008b24801e795a90001e0805ca701b5e4801208052db0019308034080b75500b0b88036025e240018280a4c005007435400c408005d1094d6480f02cc2a407da04a61000140a79c8002882e168000608003df3f5afc8012080100f031458800e9793cc00280806a070002ac80440800f0b00c38c8028080047f2a1fd4802a5818b00014,
  0x80850d0003608014582538068e08011a70ccb6481b61cf8f000720800151080050b01e42d008c08004d5011f14801c67049400a40876bc5000034801ea7afb8007c080020900c84080140890c8002a16d744001808311f3000134801e0803e0500cc98808266201c001408001c900b7f4801c18ee2c002a08069d30062a0807e08000e304d45480440a3f3c00485222a400288c91b40062080004708005f3043589019c080019908d540832c596e580304080370700b0a0809202849c001208053ab00e578800c08010c106a40080400de18000ae08000b30198cc801e08154d30000a8800c0802a7302a990809e08337d500007480fcd46a5c001615cf9000300812c6b001ef0808003bf30001808002396bede0801c68a0d800140800035056180800408006a3057ac880960988a2f00000c80260814ea500010080646a2f78017c0800107080035503de41003c02489800e408032d10023008504,
  0x801c270ebd7480f091e27400640801697000b1c8008021aac003a21cdb0000c08000c10165a8802c073ca00018080b4e3005b10806a080089f024f0c801a021ea80016080264b00dfec80c61367d0013406e198002a08001750a760c8022045030003808001bb00a3c08016081dd23000444800208001eb08003fb0129b10004109d88000620e4c40090441ad402120303f8039a02f364000e3c89780022b90ed4005a079e900014080ae8b00234880160417e40066080085d36d29080200802a4f005fb080b8d3f7a00050080102b24b6008028080051104e030802c080051b00f788817a09b654001608264d70005b88008051a18005a2beb0c000402a6e4003c47efa4001e0801d41000b58803019d478006e08297e5000184812a0800043080031308ef090002040d84000c080b0ed000214805a0cfcb800040801ad50032d08018,
  0x80112d01d72c80669158b0005208007bb00519c822208000c708005a70333d901e24fc6c40046065148000608001df00768c8020080a06100472c8046046e600008c79d50000a01aeec0014af655c002404c8a400e2130d58000808023290081988024243ef00060080149f02a530808a9aea94002e5781c001dc0800017080035943e92903d60b13cc001a08004b1080063d005eb9002e26907c001808020630a641c80145a7654004005fa0c009e03072800ca08055f30007ec802001e434009a165bd0000e0837793000524816e08023450fd3a8805208003d701cd04802608007b5610fe880b8381ac8001e319824004808018070d71e4809c95f31c002c080a5850005a4808a0802077000b08803420bb0000d81bbd90003e0890509000044803a080259f012de08566081763b001ba4803003118c003411595c007e081d789000990804a,
  0xdcdfc003620efc00064080e851004a588006080013d0747fc805c080401b01450c806a0800083080017b0a962100b0278d80003a0800d3d0666b48008434a2c0066b429b000580801f99050280800e227b34004e0806943003538802e08009d900b1b48060083b11f0000fc803c1f716c000602983800200809c8011808002b303b2f8803e17842402980266340128080025140b8e480e408008ef01648c823202dd5001aa080827b000474804808001cf080040f00824500a808000e900f474801408038ff00044c8054081981700014c802426465c000408020b900c6cc803839a814003076b35c003408000b5029ff4805c02256400b2080021d08002230080e90048080f94f0001388008356678002217e2fc00060f250800680bacb801ea17202c028802f6f40038929ad400a608000a30800161060be900f0081417d000f18801a0801a69007e2c802a9a3de00012,
  0x80496902c3dc8032328f780046080038f36a9bc800e01e470000cd32a48007c080f35f0002a0800e0381a4043c0801cf30767f48014dac38c003001fdec004e08003ad6ac108800c12b330001c080c395006c7880380682280010085d01d000078808c081e63700019080540801ead08132881fc202350036c625d2800380b60e4100000880402cd168001e080eed50020048006082581700030080140801c8d0055d8805a4293f4001e08013af01b65880300800955087e08801665abac002408030a9020454804e08b1580060318f78000e55d2fc001e2300e00004196a580002080aac900198480a8080b88500014c80ca080051503ef10801e01f50c006e0b0034d000008813c0823f150001e0816a02364400a806438405580351bc00ae188590004c0800a7b00244880240806b750011708054080aa5d0002b880368abf040008,
  0x1cddc0042d99338008ab54ff4001a07a740002e0abf5400180800977001a6480060843def000078801e41940c001414a6040012224ae0005e0800be9019f2c80260800985007af8800408003f52ed13081d60800f950ece4c80c40862e6300021c826402a0540426121fc800f0080028012808024bb0addb8800c080c0ef001880801e080ecb900554c802805b08c00200804fbb0049548022093330001e08015f7002d54800e031558004c0800313016980801808000b508002331a901100020802f090046ac802e0823a890000f08032cc0e0c003a062b68000e4db72c004e6ef1e0004e147004002408007ed0a435481c00730ec01ac080cd090025e48118082adc035608018fd003038802268331c00320803a4b0668208004069948004208038dd00426c800c08001cf361104808a5884680078080427d02c778800208cf99b000014807c,
  0xe0ebc003608002cf0b7060801a08002e301e7ac801e081adef0000d080d8065e00000a024aa4000801ba340034080065508d1bc800214b010002e77640c001a08002b303cc2080f4047418006e03b20c012c210ecc004c10a574001808000f10d68cc80140801a890010c4800c0dd8c4007008009a900c54c80441cf714000a08004cd00b040804a0801f670149548004093c1f900000c80420832c890002a08038477610003a0a0113100000c80d2040c98009c16c2600186a449cc028411d03401dab336a8003408d4cc50000308024080946700025880303f6a68000e185a34000608023ad001be0802ec22f140030080433303659480060822f09000a6880ce091c59100001c810008006d300b9dc8030081551b000cfc802a0435a8006210513400900801e0710634c805a690c50001c082fd2f0000788012103dc40024,
  0x68b488000c081692d000b1080140800bb700d658802408073610005e0802e0801d4b04ff14803661e6d8020c08077f3004f00804291261c05168d7f700004125f28000808007eb11b28880100818bd50024d880f6080179f112a7c80060bee60001204c5e40036087a261000090823008004270146508024081b4a3000e18801005f1d800a408d7ca5000080801808002d708537080ba080470f00a9e4805eb741a00006080d15d00015c801426e5ac004008008c30d0a4c804e0800089080068502661100120800af127a91480545ece540008039044000a08000f169f960802a08008bf001944800608000590b4a80801a2e34b40006080130d03a3408016081d011000324800633409800540800e710f0de080e4135df8002a087b83f00005480f80825aa70001cc812608203cf000088800a08008dd00c9b4801208003e50798f08078081088b00036080d8cee8f000fc08006070034088440025fb80196,
  0x800161080025903dfe10170080364d041680825008000a3080011909e16100b69ce1dc0030080183500ef74807809dc4c001803d2940060086d1c00ee08023f90870d88002080004708000ef1060e5001c0c857400142e7aa400f60807ba100a44880120376ac017a0198700052bdfc24014008004bd00efa4804c08001a308002e701a2a5001802f33400260800d87012d18807008007bb034a88800608291a1000144802c85b6ac000a08039bf002be0801e0d7cac000c0851c0d000174807808020c500072c8182080063d08f6d8844e2f3874007ab4ee8800040803229000a80807e33eea4001408033fd000ea480040c4d9400180800b1b0023f480380800c5f0ba074802e08121af001bd881700263d8004c9883e000320268fc000c08002d701552c80403cf63c00866319180072082a8390008e481060805bb1001008805a08012d10168fc80140800f4d0b549c80ea080855100080880e8,
  0x80cd3100097c8012094d50003c08001f70a01f8805a4ae234015020276c00400863ffd00006c816a080033d017b7080720835b4005aadacf8000a080010709af14801a08011e7001150800602f15c004808c74bd000094805a0801237031040803a045eac003202a2d800640801093131be080480800773004c50802411ef98000c2805f00018080e2ab000c008078293490024c056d4800ba08002f525dc4c812e03b0d8000408016c30111608044080db730002d88084025a9000fa0830929000894815e080125332192080d008009f5648e4080a20803aeb00393c81442f1f3c000e8bee38000602ae74002893a02c002c03643c00a8080a3090001f48046180000d364458801408a5200018d369f00118080177723184080b008014a1003020800a10ac3400e00801d5d09566c802e01aa90005a080757700128480200a709c00ee,
  0x2c027400361b0a68003608001f30800755008d0d000c080ff5b0017f48152080051500439081d8080047f00600081f8080004908002a508c0d1006e08068570003ec8006080016f026be8804e0e5d8c00340800c2f00de848038d88ca4001c0ef7e4000e05ada0002408447dd000428802a08003a1a77fec8046080015b1c4328811a0804c0100252c80600239f40074080247d0019c481f0059574046e0801c3d000c6080a84c7490001208002ef24930c8020029a64002a11fc1800180805b67006238803c080fbb7000250804234f4b400300849997000194800c0d074400963e42c8001c080121d0ab87080060800059087edc807a215b10006602fc2c00a6048708004808208b700043881225bd77c0004b96f4c0018080010d07e54c80c235de380060080ba7f006728818a7f992c01b604df58002601e38c005a08005fb008c98800608eeac00b4,
  0x47f4500070080a5a3006e708092080088302078c80040806e2900573c800c19b9fc005ad266d8003c8e40a0005a1dff04000608004ff02a8a08032080299b001f0481b06b998400161700d0000603cec4003052d03400060809bcb0014b8801e126c6c0042356f88002a0801b311481ac803c0847767000324806208025f90022d8805a07a7ec003a080129700a200801e0800419080041b00680500ea03f5d00020085733b000310814e080026b06c2ac80aa080075501a5c080700800f312c0a60801808001e700a4d08006792da4017c0800301006914814415fab4039608001150407d8803c080024100f080802a08000e5019fc48088080015d080033b0387fd006e080d94300334080220806fe3010a64800e08001330598a0801808700ff00007080280a88a0004e085794d00003c800c0442d4002a08093dd0002288056080669500a33482d45b6f8c00cc08027a70049ec80c8080416b03a9ac804c,
  0x4f180c0018309c640040cdb8ac00020800ffd3b4b608004bbec18003c9230a0006e7bc5a4003c0801d41036bcc8054085bbc0024b9d97c005a03ad0800600800043061238806602b9dc001c080038b1cc26c81b01e231c004208093b500d0808098b2bd3000ac07dcb802580508f803d209161c700003c802c080018500d2ac811208095bd0003a880200efd580018082150500060880040818d450002108018038e800014080079f00312880060802203000d2480b402a3340034057ef400020917793000038800c0805e130003e08040415b60006e4d61bc014a1fb47000100d62f00026022e7c01ec080980500cab480d00492e40006080024b4bb58080180859ea500021081280800071080029305860102f40801a17161fa8803a9ab72c00420801f4b000f60800c08029c30cab488048097185100001880080800f0d019028803c,
  0x80065b1693048016080bd8b0069908014642b18007808005db017d088004081581d000330804206bf0400120aa8f8007420c4a000de4093cc00ca08027d1001a708048080023b169200830c08013ff0a117886de08002334d253c803e0802b3d0024108010080232f000c30802cbdbd8800180800c3100443880242640400004c7bfa8003c427bc0002408032cb018888800e01fd84005a0803bb9009c0880643f3060005c058ef8001c0b3bb00002708064002808020ed000ec48014080019100e9d48012080ba290067d080240801fbb0da248801e46399c0004080058f6cf7a480f00804789016f148014080bf5d003784801842529c009654a12000100800e6b002ac0807e7b0b94001408001cf032aac801805129c001e081a543000290806608000ef08001e702c1dd013e1db0d8023a0804eb500058481cc080055d00375c819208003df00859880180801b3b010f38801a,
  0x28724005e1ccae800968f475c00380800d0f0036d4801c0803c890077dc810a1eb48007181073100090088e9e70000308038401ec00010080a2230001e080023152840084080094db6612c80240b97bc000a0812a510025088002184364002867dc7c000258b260001c07d05800262000005cf7acc803cc2dea400220800a7f003f6080c822c87000460a3a1c00620f4ac0001c08008ad309738800e09acc2700001c8022080065b09bf5881b8080079d01fb68865e080ced7000234808408003cb187e3c80260be5e8001850fe2800c408028db026c70800e081de67000704801e080114509f4288094033bd00002080006506e02c8012082df8f0002a8801e080636d00e68c802208027af002778806008003b9028c08804a034d5c0010031ac4007208008db002d90801808001df01d340800e12636400300501f40030163a240054,
  0x42858022808008bd113d188294080009701ed808068034a5000404732b0003808003f10182c080363f47fc003007222c005a08001070a1cc08012080093513bde48070080008901e7448054080067901bb4c80061e5118012c024450002c0841ecf000038802e07694400080801ad700154c80060856071000220802408000f10800493030189000401cb300038081fd8f0000a0800abdf024003e0808e010111b0807e05adf40024081b0b30001c4809002e49c00041000a6f00180c802a05f1f000bc0802755004918800654cb24019e11941003960305fc014abec8500288080003508000d31d85410040ba00c000141fa968004608017e1003594801ab0f198000c08000e308001b718a4c100460805a2901712480200587fc0034977244001e0801aff00231080ea52854c003c1979dc004209720000120800c73005274800c080111505a8048050,
  0x3f014c001c0f6744001a58fd48006c0f3460004e0800655daa5fc80280943a4000c08014e7001fd4801aa31ea8008201e174005c01eab400760801145070140802c08050ed005a0880d20ee95400fa08001b1459db0834808008834d0640801a0805215014b84800c21fd7c00ae0819ee500012880100801cb5000e88805c080047f0086c080ac0821f730005588042080056501a5a4800e08054df000ff880040800043071640801e080210d0009cc80208fddc4003c08000c110291c803c0858f0f00017c8406082d64300016881528e474c0018ab233c005a056fc0001604aa840018081d7bf0003b480201cafd400720800095080010d06c1c1005a08b59400ae0800647008fb0811a0b570c01480b0fdc001408aab400480800617008c3c80640800223d45a1c80720252a8011408006a10a7ee08048257e50007e023d3c006e6fa3180040,
  0x26e334004601d730000e04fc4c000a8455e0001408069bb0015e880ac0801bef0500a08122089fab1000064812a0848caf0000488006be59fc010e080056580aea0800e080296900064480d208004930043a082c808100e1000690800e08000e5012dc4c07e08005d50955d8807208012fd0cc44c801244b130002e51e904002c073b940070080dd3900213c803608035d500ad10802008003970266b080de7f54ac010208045d900113081f2080022302a574805208015650a42688018ae1908003844ad1800045f6a00001208003770212948002080aac500cc5880960532940006080018d17336080b2080095f2ecf7480f208364fd000758825c031e6000240802e5b02a0a8808a0800e2f0a5fcc8156925068008008009f70349d880184227380034575100001a0802a7302f06c8070080655300170480486e7144036c18b1cc0044d50c1c00062933500006,
  0x80f0d3000410806434f788004a08039830005a4804001cbe4006e23ad28000a8edbec0074462f14009a08004cf004458807a0801a7d00d37c80700801433001104809e030db80096080011914fdac80b833792c008c252d0c009c1d257c013e07915003240807b710073e8807605b20c005a08050a103a278800c44fe50009608610c00260badd80016293f64000608005d5003d20800e7524f4000a01f05001382fb2c00012049ecc003008001b7479c1c80360800bcb004d70800e080007f055a5c810e01cad8001608003fb025b0c826626b3600030090ee7d000040807008002a50067e08152087c74013608007b52e6470809ebc6e8400ee1185d800480800cb519b4c8802c08004b1942ad0809a01fb9c002c01bd040028080064987975c8042080f1b70006308234080025f184608804408010e7002a808072,
  0x80095500dcf480d00c8a84002a023e68009c3f87c0002c33e73800220801b5902459480321135c002520803cc70006bc80060252500324081a8a30001e881208018f80028080024b007b48803208b93ef000014801208309890000708004072ac8000c0412b0001274040c014a08002bd0800755005b3900a80800fb347ca48805a08002dd02349c8110026204004c03fe4c005008094e7001f9c80a6080095f1a5e9080e401da1800b0054e78002a315fc40016080134f0351a8803001ba08009093646801b2080011908001cd0e4ff5001e07b5d8002e2cf1cc000603a98000720800f07001b3c803001d51400141322740082080063d1e03908008097400001e08718c1000064805801ffec00660804eb50005288036a4f28c0042080276b00bb0883cc0801999078840812008001a33e2380802c08001e7175b9880369feeac0066,
  0x8095b700092c801e0f42500028080694900a7a0800c08001fd0398b880300801349002628806e080077943ee2481d40825213000104827a39489000fe0a528c0010034974002c2bee3c001608003a100a4108018677d6000060851aab00021c803c0800f531d397c801208079670002b880f00555d80002798fec0004080064100cf24800819dbcc003a080d55f0016f8801e080202702e11c802c0c0f56b000004811e39e92800da082457d0006c4804634e73801d60853d07000044827c0800119099fc48096080028308002a5026a6901aa08290ad0009c4805208002dd21d9b080840800c6100b17880ce0800ae7090844804008170530016a48090080008908001a303549d0006080061195dd208012070914001e0800be91fda008002a0a2f4006a080044f03f048801270c824002c2f03d4002808414950003b48074080127d001384800408032290011ac80500855b0700002c809608000e302bd60806a080010d1a583c80b0,
  0x204b08000c08140d100062080640800e5d0696a8804222b9b400de1f3d5802000aeb7ff0000088046294444005c083c82700004c80280802d9d009ce48006080101f06664880080226480082152274000e0804c8d00ce488060085009f0003c880100c664804dc1c19900060242ff0000a0801a3500e5bc80060805dfd00fa50800e053594004608d9d8001a080486d007814803ab81c4000360993fc000802d24401060802cb3028518803c080037701e540808a0995ac030208103210004d88018080d099000148805a082af7900082c801c080a0db00edcc800c34d0c400260814aef000d28809419500000e00800dc9007b408028041e50002c302728005e080044f0c50c48020081ad5f000824801c772794002a08001c9080033b021271007e0b8ca4001208009ad002d90800ea78544004e0800eb700318880ae0800a1303b4c482d02d12c400a8,
  0x800c256ad9c0801869aab00012171b74000a240288001208005a7004e0c808a080003b08316080740e6b880028082e1ff000a988018081a2190005b88032080b5690001848024080011905806c80c4a80ad401d408098bf0006b481e601995002540475180232080c29f00027c8120828bc400082739640052896bb0000808001b10dca8080240815ed1000658800a08e6140008026cbc004e258c580004092f14500003080800805bb1018850804e0802eb1014ec480d006158400681b03bc00520cbc40005008007db012e60805801d9d000c00800c910038d0800601997400440804dc9007a9c81800b518c043e0801ecb00eb6080a6b42d6c018208004c70039d0805e080112d01b3fc800e051538000c08000e508001a5090a61002804e75000080800d79041d408004080a5d90004c8802058f648002e0800a9700477c80440826ac01ce,
  0x801b730024c880580dda780066036dec004a0800251027f088024080238f002e3080fa080d84d00141c81086db48c002a080009d041d48801e08001f30c16ec802c0c66dc024a0800f0d01dd30822402a448004608277690004a4803e0800aed1db5a0800a080098901566c802603db40007c0648780012080107b0100a4825810bfe400022c6770001e080440b00128c80280830bd5000084815c080c95f002cc4800c08044ad00e9f4807a0b47a0001e019d74004608004cf0800623003859000808a7f2d0000b8801208077030150a482980802e19001dac8018083cd8d00051c82be1e49980072080bdbb0028bc803208b6ad9000080802408005f326be98803008000b304cdc8805a6834ec007ea8a9e800960d5d1c0006080d5f500037080360800a39001d3c80125e7d200024080bbcf00018880961348e400b87df31c000c0803db5058ac4806802c6fc000a080033d0172808020,
  0x802be7025f08804a080007102cd748018080b8930025f4801009c47400321f3fd000c6021e74001608395c30000d8810439d030007e08472990003d4823a50db6000a80800f6b000fd08016120e94003201b44000040803cc7000a08805082ef280058080030500b958801a0802e330005cc803c2bff7c000a0801edd0262f8803c0800eb909bbb0800c0e44f8013408052c3000f708306080c6130061c4801608001a301f4b8807208c31c000c6ba24c000c080959b001e5480060456d800320808f4500838c80a2080230b05fa5082640803f4102eac880160644040042080041b0143e8803608029690037a48018048fcc000c0802ce900792c8062081c6c70005c0832e08000b30b396480f26a31800030a1422000120210d4000405951400b4080398b03012c8042080042d75f468800c081f9b500081080083f4120008a08118cf001ec48018252944002a,
  0x999e280008080103f1f2de88006023f7400f6080062b003c4080a008001bb042a80806e081196f002b6c80280804483037efc80bc080667300a4cc808807ffd40042081dda1000288801208000d32cb164803004b12c005008030bf01c80480345e8e34003c47ae7c002407bbf40038080406d00154c8078068d14000a080d34b000c78801e1f761c003c10bd2c009615d4b8038c0820d250005b082080801a2f02358080e4080017508001af05d139005404fad0007e08001a500d5fc80200813ba9001544804e080062f010018809a95d9fc00140800137205504803c02359401080803ffd00155c8078083a8eb000094802e08d500500001880540d2a2000326bd184004208006fb003f38800408000c5015330803809c1000010080024bb7a020804a0803b450532e480180436cc014e27c7800084048ac80230cad5b8002e080089b02d38480180832f3b00008480ba,
  0x80018d01812c80060804a7d006360808c448a68002224fef4004208000a34446c080260c0be7d00000480a202cab001480806e030020a0831a221b3c010008d9cc004a080059f00392880a279272401da08004c70063a0804808010b100811080ac0800c0b0d2af880300800c5b01f8d8801e09539400120b2c68000cd589a000961bbebc00e608002770ba9c8800a08004a301cf5c80b69dfef80058080e5a3000168806c080069d058aa0801e3895bc001a04b8900060080b0cf000370806608d209500001c812a0bcbb0028e0800259249a44800608004b15d07c8806804899800363412fc00181597dc00460861f9d000030807808003c734f8c080062cf3f400500801c9906c08c80882d60b4004428e76c000a093858003c08002bd080033d009f31006c01d9e802300aa848012c08000830281e082a008005d51faf2080660800b031169748046,
  0x80709100bd48801e08071ad00522c809e08000a30339508004080009d02e7888362055d5c01b0080364f004f94804614017800020826621000374801009cc84001408553a5000064801608001e728ba80803008001cd04e2a0802a057e1c00209f67cc00cc080c34f0031b48018080042d013684802a080074b2476f082b0706a10016a194fb4004c25c25400360809ef50018a880320803bb90094cc802406a93c000c08012af09e404806408083d50003b4807a08017b300bb488040080127d0049c8804808002bd0718688054080121d00180081080800aa9001a7080aa5f6384002e01bb4002ae08031730009c480c008003e501c84c801c26ef44006e0a7d5001d4080496d00054880360804c99000b0c80461fb090001a1f089400c408005d100ba6c80860b5598001608000bf080010f19bb1d002a42dcf8001403f4c0008a08045bb0019648016080089b35a900801e4119cc000c,
  0x205f8022a07ec8c001c3b6d6c0050237484000608009a90874d08004080d1570002e880262af1fc000452944c000e08009ad006ad880780800dab028558807008001cf3cf16880080208e8005e0800827018234803e0800c5f0044e0805e27ac140098080b9f9000604801c080749b0002f48038080010108002330304f50022081b2ed000d3880180998bb100001881e8081014b00057880b4025c60010e11031401849e4354000c08019310dc17c806c0978e4000608006c5b70a80802c080025f08e258800a08045e3009d5c8014080022d007d848004080550701c11c800605ab58013201c9a4008008022e5024e0c81f6238e78010a32170c00c608392690001588006082a61f00083c8072065648003408f9d000f0080041903741081520cc224022c0811d770008948036080489b022158800608003970594cc804404175c00064a906800220804efb0005f4801e,
  0x8042d3020788800a14f7e40020080534b017974807e6c64a801ec2da280010e06460401f208025f907c780804c080b1110001988006081531d002ea4803c080028d0068c4800e035e4800049687c0006e0800d210017e48010c504b400320801e25043fa0812c08105190009b882d00a67f830000088028c144780006081124f0023dc802ad08f780012c902ac000c0432cc001e1959c0001408003712db4388094ca88700032080015b0800277018705001c080007f06d884801e100c38011408003e522f59080300802089007470807808003a90047a080140a39e5d0000088046081209b000c0c806e08028c1000a90808208016450334d4800c071934002408442ab0002948048024474006c0d337400661a90b8008c08009ef986e60803a08001a504ff7480b60800b6f002f008016080233500294c812610bb28008c0b6b30013c080007f05cda8806e08021f100458c833a,
  0x801ec7009e7c8012061ff8001808011d1001ed8801208513df0000cc80060808acd0010c880aa05725c02080800337004dc481da0800059080029304cd71048004d550004e2083ec002a0800d790044a08042080099b00a9ec806e08000e55c4e0080220882e2f0000cc800e04dfe0002a0807fb500125c80580293dc001a0803f8b03a23880900803b7b0065f8801e3de3ec001e0830ddf0001108040258b7000260803c43007634808208000290a4100800e080872f0023fc805a5430b0004208062e9006d4c81920353d80052080277700ecc48830080110b1f0b448040019d1c001211cee00048080e6ad00057080360d071c000cb425bc000e0ae070003a080107301ab74802401da6c003c0a19c400385fdbe400360801d5d002ae0801008001d3018a80802624f6a4000c211d3c001209f4a8001c080055100ec4080300800335385ce080389e07100024,
  0x80949f000d84801e0825e73000140802abc32cc001605c4c00030080f7b10007208044080ec5d00462880340806b93000cf0801207614c002a3b15b800320801fe1000bfc821008012d102806480360802e5b003a788178080c1810007f882e20801855001e5480d2084feef00009081083336600014322b58003a02f544008c08005290800971003495019ccda664006027792c001a9aa2c00028292650001e080183b01ff8c809201d29000180805c510024a0801c080306700e9588020049e88001202ce6c00f6020308015008011d700ee7883ba08011c5001d4480ba08001f306a21081440826c81000418800c080037100c8f0809411c95800180802f4d0025688002080125300103c800a080052703b940801e08102bf001ddc802608099470002c88034080374f0006f0801a1d7a0400763c8c10001402067800664aa8e4002a02f15800940800011080001d0ea9c1002a,
  0xeff6000462954dc0068528614005e080748d003f18802c08001a500af70817e080022d6f858c85d24ec25001b65ca64c00100800d694f1a6c8002080a511000500800a08001c12da62c800234841800b2082172100030c8012d4fca000200c4d60002208012fd3bae1c8006080025f7bb970803202f7c4004e19ff700028064f8000024a76440004080031334cc44800e08037f3000e18800408000d36bead0808a081d0bd0000b48104441c7c007808369bf00008c80de0803d0d000748804e08137cf003764805e080019903021081ee0fa7ec00040804f910013bc80420800c95251928800e044564002808025bd00d77c802a4c05d800262839c4021a04c24801f208f1fc0194029ec400821c9548001a08018d9005d14802208341d5000600800c080025100d578801408665db000040804e0819c8100039480460800ae5001548812c04a1c00062,
  0x821605000540807e0b2ee4000c09cb7c003008021dd036aec802608368e7000380804619bf0c007203f870006c2183880098a50248018c083b7af000070800c0801b83002e1880a2085392f0002ec803c038b6400661a6c3000100ef970000c0800a390359b8806e080127106da2c80121182580016080375d001f1480327ee878000a3fb2d4007e080061f1744c880366ba3fc001e3b3b5000264627240064080524b002bd4805a6488b800140800ed5016c60832208013df000e1c816e027e40045c89b2a80006080ddcf000924802c075eb40006089cd80064080018597383080020808c89000554802e1ce45000920a550c004e080011b011dd0805808000950d980080082d66700022098f09500000c80123f9648003c0813d150008708044daf258001e74496400360f4960001e0801231020bb48102,
  0x8049e70006048034080099b07613480320802605009700835219724400620838eb500011880223bbfbc0038064f640004080011511c55c810a037208001c3a5330017c040c28004c140d0000080800d79001f30804608021730065ac80020c34a0028008193450004e081a008001af442460800a09250b300003c800e084b7430001d080040800a130350b88066080016f019b5480200800a312f36b48082090708000208273d300038c804204bb90001e0800fa1022b8c81da080016f08003ad028a61019e9c67fc03104c09d400621dccc0000a08284590006cc80a2080035500f0d88060080112d001278802a080046307766480080874e150000bc80220803d79002e80803e08006a3170c2c8030080f847001514801602a7f800c608104990002048060026bbc003e080048b004ab080cc975ad8004c08000f1b65f8080660800b3f033d2c806e9d0138012a0807c6900029480c80a56a4045a,
  0x807d9f0001e0801408009f70d68f8802808005cf8db23880140803ebf0026c0801818c4d0003c09cb48000408001b1080041902a6f10084086fca10000788020051d28000608005f3814b44800c08021af011ecc8030064b44014a021eb0005e03051c00120476d0001408006a301c2c8807c06b610003c01ae380014069b3000040801dd70a0158801e057dec00d4080163301b454800a10000291574d080e60a0622500001482e60586f8003238afc400de0d7f4801800800dff0063b880960801bd1029254808222b85800240c2460005a080059537458c80440826977000314803a05b3b000361386cc004a07bc7000ac080035b110aa8811c08114f50009a0803003ab40000608030a9083e54800403782400660815d4900072080a4080485901476881447a7fd0021abfbecc006cb2f374005411def4000608085cd0012f08002,
  0x803bd10285008044089ca8006a0800565bf88cc802c43a9e4002448520400220305400020109280000408000b3024f48802c875420003c0a9171b0000088006bb0a5404ce12860003969131cc001c0800095080062302f095000c7c3b6c002a1207b0001206d5fc00120801a210a5708800e07091c0012371a88002e050ebc0048080ada500297c803e08021dd001ac080460830bc500054c8012063c90003c2d2c880036080064708006c50045fd000e08000e502fa1080540b1f28004608006bba0a124803802f234006a1f2e28000e0801f67029494804617feb00024180f7800240800b6f3b02e0801406db28001803da48001c03e7f0008c08043a5001b28809c08ec000088080654b01b270807e9c6e04037e08000c11277e8849a032084001c080048b0356c4804a3618380022022974002a,
  0xb98614006604812000120802e2d022e24800c7f57ec01a4080007108000e94289350138080152500d1dc847a0800ec33d9f9881ec08015970a5d20801202a57c001a08338990004e88024107200001239f4dc0010a53384000608a570005c080006117b778801672ec1c001e08009f50052b08062080a0b5000d04800608020ab08e340807e21a58c00460807105012768809e080006d080013904046d404e08001c900cb20800c5ea708003c08016f9040e108016c14f7c000608000a3161778806206d3f4000c098e04002208002cf018be8809e092927500001c80b4080ce2f0057ec80945665bc00200296a40150080345706c1ac805e080005915891080a2080037100a85484b604e66000de0805a2f000444800cd3400400c21a3f78002408000c508002d703acc10022080274d01866c805a080094903ac98806e0800f4d17f33c804208c8d8003c031310002e04473c014a,
  0x8032c901f0c080ca31e9e405700a3884d00000c80020883b8001058d38800320800101472d54802a03c8300012076d2c00220d4b08000e1f9954001e08987000400800a31007830802608752d100015480040805827013a1c801408004e1005e04800608001bb133418801808026d50056d8807e080006108006c503f32d00ae5f9f20000a0339cc001208003df0c7158800c08011a709eb5080180c2be00084082646d00016880201023e8003408013ed012150802627a00c004e080033521ecd8804808000ad7c15d881001048c801400801a4d04ad38832e0800223018d7482a8050edc00160805c1d00ada0801e4520ac002675e378000a1f6adc00085e40d400046201fc003c08037a3002514801a08ffc001c20801a3512bdbc808e5723a0001a06e56c003c060db40054080d5490003f4800608017230029c080048293680006,
  0x8031c30013b480e808002ab01c6ec810e07a2b00008080587b0002c08174ad2988005808000e97bb98883a408011d702d8208018080be750021d08028038ca0006e08b53bd00004c806408006ad002b2c8006080397d000a508018066480004a08614ff00014c80a2080a4d500c6988016038274015008073e5000714807208000891210988020042d1800ae08006cd254aac800401f26c0146081f0800fc08008f900c6708094080401b000ee881c42f4d6003040800529003d98814a08016d3009b0480380806f0d0025fc802a0801cb500e7408016451efc000808007db01214c800a251f70006c08001250893b88032067c34000c13c75c00120ceee8001008030a904a928802c08001d300aa808034080445900aed8800c080003d080006b03c6010048080860f00513080b40802225000b2882b8cbef08000e082c9c001208001eb09e558809602bab4002e086c7000140800b1101ae8880b4,
  0x80c4eb001b0080320804b6d00056c80104e79a400542033f4003e0800abd00a61880461fb4a4006815910c0064719ba40060224dcc00081237f4005a08000b50a9e50806402fa4802fc7841900142080bc1d0073d4804234c6c800c8bc4878003408002ab1124d0801e0997bc001208313c30002d080080800ce50051808048917210005a080d0ff00044c8348c72b6c01981026a401140802a2f00183480180801b4705baec80280800b933d80e48020080017b0a067c805a081e5150000a0804608001b108002f502529d002a080010f057600802447a19800060800223284994800608013450014a0824c03ae7800140b1d6001e608056230117ac80040805c7d0009e4803e0ad11000046a0b180036091b8b50000248024b0c8ec0030080f499000234802a042de0001208001df0301a4806008001af00efdc80720802b690323b8802a0759fc00a4,
  0x7e6bd0001201d5ec002008007610036948010080179b01afdc800c080071f1d4b4c802a080280700ccc080204f67000006072fec00160800443005178800208900f70000d4805e797d48001e08043a5015804800e1066d0002a587efc0010081713100029480a20870efd0000a88002049454000a08005ab002e2080aa8aadec0180080e447006d64800c159d34007203af9000040724680006080017500faec80120800e71001b1880d808016eb02ea5880f00809a0f001c38810a1085a402f208004e10032d081b2055d44001208006d30483c8800a0806b41000bf480620802665000970802208009d900603c80480800ec30018b4803008032b3028434800802c86c002a0963c800a608003ad4d1024800c080015b02682c805419f7640012075a9800380804a030257a880549a2f70002a1724d4013c022c2c018e1cefb8002a9faf4c012a,
  0xa3990002e0801565002814803608251a1000288802c0baeb000160814c2300030c806811067400c6074d98006c08001af012110813e0c88c4016208009fd007b50860c08006f70084f8801c080013907446080200802267001ea0800c088ffe1000058803a0d2b7c0002080bd670035b0801042e8b0001e0802f4d00e34c80200210ac004e08006110ce55880340805a6700be50805a080038f08003a1007d65003c080001f08000531407e5001e080051103fa98800c2f7f30003c0801357019cc8800608000c7080022d04f71d0006080055d00a620803208001d3720824800403d6740042080094f06e2508012026ed4000608000a708001c12b8301006031d0400006827b5c0032085d1ff000230800a0800239223e5480b6038750004e21181c00640339b4004a08023ef07c8c8800a0800295ca0cd4801a0b1710002856bbc0016a080010105cda485280a22fc00c405976c0060080092b0320c48012,
  0x8004490632bc800a0415800228056130030e77c1d401b4a66014005c03f19c00e404918400c409ce3d100000c801a08025b102c2908004087c2610001088056080b2130011bc80346f128401f20800065080010f08dbd1002c4cacc8000608166bd00161c8030080e8e50060ac802ea2d8f000680e1680005a0af69c00040804b77001764806208189c10019008018056d700054d7f5b80054084f55900008080101bebe0009808006f1002e90800408001df00b7788012082410f0000cc80260816c030001b88058089900d00010882d6083174700008485a008007456fc47480080800be1037204801208000350f7cd88034080017f01bd8080321d5e44007e08001a301aba080180488b000460809a9d0002f480305fa8340012080018d027ea080ae02d5ac00320800d0f085d608030080d29d00014080120801aff00bccc8060085d19f000274800608009770a465080540808d5b00ca28803c,
  0x801a6900201c8018080153703f1d4800e0801a21002398805e770dcc002408008c3007d4c816206579000482c05e000540800305050ef8800e02fc8c004208052bb01e308808e080046357687c80ae080464501f1a080e65fa0d40102343570033aad475c010a9cb978000609ec0bf000014803c080383501b724800a0805cc9020490800808004eb003760802849a790002408276e30000d880ba081c7030001a4800208038d70009d0806c1a501800c602d854013208a20250000b881c86e6b58005808005290d4fb880782d75780006080016f00d17c803008122d1000624804e1f0590018e6757cc0192080044f0987b08246a571b40028081f9fd00129c801e08253b50002b8803e0870d400720804b49009958802e2c49cc001e08001a30c6a808024080042d179f5880720c855c008a2649c0000607458c000e0823809000ef8800c0800409050e008036,
  0x3b7c0003e080044501246c801208008f500656080421ceac4001e1000373075b6080360d8ba40034080013703663c803c0800d81001194805408088d30001bc800e080443f0053f0800c0800595002f088004080550d0196508026080457d0031fc802a08026350be03080040802275015408808608581930000ec80280ea86402c628fca0000608025ab0216ac80360801625008fc880300840f910004d88004c09fc00050041fe001786d551003980801c8d002f80821c0800dd30815d8801c5e6830000e083ff7700041c80103047ac000608078850002e8804e0803145018fb48038083b3d7000074800c0807d59004894803008024850d610c804c735a7400240800cf71b7bb48030193efc00182e8b1c0038080a9d900a90c8036697928002a080075100991c8358154dac003e08005270059a880160816ec10001d4806808006f1d23d6c8018035edc00060212c0015a0801247001e548024,
  0x8004630c942c80080800b03179aa4801e0b91c8000aad6994002a0801b91000cf08012026ae4007808005c912b1cc80260d0b1002ce08017a5013d7c802408119ed0000cc8014661cfc002e080013d0216d880120800d13004d0480a42fcbe4001c080025700bff4857608b6f8000c793ce0004a08008050051ec80826949c800141fc2200022082d2a7000174803829f86c001050c274001808004a3026b2c8030081a7590009cc809e49570000120803983009d9c809a0800d1f11d9788006ae176400a402767c001c080006b1a50a4802c031f0c00764615c8000208002950080ec801c05a93c010a04b958007814049800e80800dab64660881bc0800257028dd0814644c12c001e5786180082633ef4015808008f9ceeb4c8118a4891402ca08002ab080041b005a910056080751f00160c806a0307500002082474b000afc80a6,
  0x578d9400040802c59053d3c805402874c002a0804d5900108080ce0800ceb001d9c805e080004708001cd031ba900080809787000aa8800a0810363000e3480300801115003e1c803e08c07af00009881740807ea70031c0855e081f1450001dc800474cd9c001411ffd4006402edac012c0804043002c64800608004d5006a08803c08013910028b0800e02665c000608004b101e508807e080f56b0005748004052ee4004a081e1ed000770806c08031db0051b8803a0a3ecc0002bdeb60000a0802c93021c3c803c08000e3b41734803c06066c00721d5278006008d3d800980926c8000a0802273007b54801e0824b870000a8806e08110b100010c801008003df003eac800c08b46eb00003c8098080010d027d9c803c7e9d640010081b965000e34800c0800083428de48096a615f8003c0803173000d20803002208000420802a1300c57c800e02542000100e34c0001808004690c57308006,
  0x8000a708002a501bde1000c08086a5009d08802a23fd3c002a18c7e0002c0325b8027c743810005a3840ec000408020e70205ec80360b82a8002629c624002819887c0054087e037000024805602a9680046080006b08001672bf50d003c0a1694005a080011b0146408050470fe00192026edc036c0818c2b0000ac805491ebbc0010080a3210043a480141378b4006a3421e00030ccc78000420800eb71566b4802a0800119029a18800c0859e1900003080240946680024080240b00150080380a505005040802c690153f880300802543010f28808a08030fb00204480280800b51005154800cd29084005a080296f01e88881b608005d5014d8480146a27b400362ae7580018080510b0017c8804c0806917002250809c6afc98005a139ee40012080010708a120803c09eda80048080075506ed488002081a0a70008ec800a06ba00003e,
  0x8001071f26c080600801471000f00801208300310005f48038263b640136080085954de0080f808001bb140ef0809c082eebb00017881da08257a50004b480c60b600800461ac64c0048080363700ba6c8048082a0f70007a4806e080095f0074f0814820ec80004e0800eb901c944802a2e00b0004e08013bb0028148068085dbad00002c8006229ef800300801bd9122cc8807c080319f009840803c0367080128080c2210001a880e8025f080066080035b015624800c07776c00120815e510021608042082997100009c80a28554f800262cb00c0028080023304bcfc842605d7500002020984001e7a5c70007608004eb00a53c804a080032b094eb0804e080694f001ae480060801c27007538818c82bad0000648227c002867839c003e0b11d8002a95af7c003608001c906743881a4080279501d3b0824a080022d0788f480060801349279ed08036083047900009c8072,
  0x24b340008bf363c002208000a708001eb0409b100064d9c34001e0802e3300b478800e080062f00889c80041f04c4002c08001a31802d48024c087c400060802b6d001e888036080f86f0025b480289064a401ce08000c1027f6080ea01acf40062064bc800242b16c00006074434002401a11c00120845c010000b8800602d13c0036080790100103080ae08166db0000ac802e1c8678005c08005db0042e080480649f000780804459001b2080425a8fbc007e9d9c60007695bee40098d143c4008a09523001980800ce3002300822608001fd0080ac802abd3a200024078798001a3b125c003008000f108004c102581d015c08002f953ac8c80dc019cbc0068080003552aee4800a080417702709080060876e9100012c80680c080cd000004814a084a785000040800a0805f33001fd4803c0803c4300edb480c608ddc801700671d80004,
  0xd4af6c002006b2fc003006690400580816999002a54835608018df018cd083820583a4008c080010708002b3090a9d001e11e10800360e35dc0028080016f18465c805008188ab0007348004080316100621c80060283380096080078b9f3fcc801a236158001276b28c00240801fbb016a0c806414c5ec004a080903b001d00800c021cc8002808002f50cc0d8808a41f0c40036cd6a280050080127d00563880060801c2b000994800608001fd04d6e08006080266f033a7c806c08002c500b77480360c01300088495600005a01fe9c00900800a3163d23c802a0c88f8002403d3b0004806f30000080956f0003a09c98400201197d40016080013d0242d0802ad3d0f400303a664400142d941c03580ca254001e2f7318004a08030670068d480dc0800f4f00d4dc85d004b3fc0050080055d2ca61480ac,
  0x803b2d048edc803c15081c0006080003b15240080c608005653ede348110080090501c024818607f5e8010808003e50512d88024080715f0012b0835a0800047031ad480e4080038b007bd48108080396b0007cc8018080177b0e780c8010080a0d90014ac801e08089ef00c618806c048f0000024d808400b80802d49083a6c802401b84c000e08003c7080051500716900166f4e24000c08120df00048c801e096b193000018800808016d3097ce8805a080fa9d0009ec80940815b57001104801e02808000d203e1e40110088db1b00006481fc08001df08001f701f1dd003e0800d0319fd98810e737e7c0226080069d01266081b808000291404b0800a205a9400447686a400180b93e21000004806628db2800100954480068080991f0001d8809a01afac005001ae9c0004083c3530005ac800608006834224008018082533d000510804eb44efc00fe0389f8005416d170000a09e2bc0048,
  0x21c5800300800d01147e1880160800bf53f3bac8026080050b03b330801cc551880018080052702692880260800b654060dc80340e0304004408000c70386e480224bff48006c084d4a1000030803c0933a8003c27dce0006c28b5b80020066c08003a087399f0000b4804e0289c800060800a8b00ebbc802408035dd017a848008100c0400221ca550000609975a500000c802c080017f0b027c81182f1114004408078d901160c801608006470088388038057958000610f5ec02d00b9a44008a038df804de08771401bc065904005a08179e1002310800649e00c000e087598002e08008296241bc8006080100f005760803808ab3d9000050807c0b7708000e080585d0009048010a8759c000e08000530b4f20800c0359a8005a08027370012d48004147294000e080e29d000d90802e080193100806480920e24f00076,
  0x651fc000e0c9f280046080033b2fb1dc80900800329776a84800c080071338f7cc8008082a8d100068c810606ff48003c08054c50248d080180800463003900800e0832c4b00005c806c08000df010004801c027744002008009a951f0f48018085d30100003482f21000011080008b7e5e8101dc59c998035a0804e7900ce3c802802bcd4004439f88c0070080055d00473480300800af304f7f4803608005090030f0802462284800984b7e2800460f3c540026136dc00028080275f000a5080080808f83001d20802e08001a3024e9480081e268c0016080648d000918802408007d380f70080f00800259017ca0803e08002e7080035f00af95004e0811e570001188048c5930800820800ed50839c4810a0800e9500386085f29e1e34006e080003572f6a080640b2cc8004e60c38400140801da70e96e4804201c45000360666dc00dc08018df002034801a035968005e08005d50166a4804a,
  0x80a4b900016880141924400018080062b00afd0806c080184d008158816e080075500211c80c0080328d00517c814429f2cc00040800119014124800c0510540018080051700f08480c8080010108001611cda8d404e08009f700c068802a0802a55001094804c0800e170143ac80307681140042081895f0003a88006080050901a4b4800c360654001e08000b302c5c880a201e3cc00320800685d15f00800a080704f00620480ae0a50300108080010d080061101ed81001e7e9a44004e080011502a37880085ef2080070080abf50036d881b201a3d400be08008693aca58811c0264e000a20800823002a9483d8afb7dc00609aa11400040888cc00182246dc00721a3c10001e0971c400b4080d3b1006f3c801a019dc8017e080d3a50008ac804e950ee0003c08001cdbafb88800e080035b32054c805aabe67800e82f12b800440bd5c000160305dc0078,
  0x8038b701ac40804408001378c95e880240860e530000b080ac08006fb0072d8806c52d94000500a9d20003c0800cf103afb8800614aa34001802110400400800683004ecc806030fccc001402a58c0018080049d00447480160e272800266a59a4015005ee6402520b1674d00000882f408002cf0c7b7080280800607010920800c080026b0091c8800c080096b7f8b70804806c5a000784592d0011401b828000c413850004403108800d61f9d7c00321efa4800dc083f49d00006080308097c00132080003d056ea4805008048070130e480d802cc3c007e0800dff257510801604c494007a08038cf010510806c0806e2900203880240800581133e50800a082579b00006c83ce08005090095e081c20bd2b400be0800c0b1396e0803e0ce72c006462132400420421f8002a08005db00815480086f430c000a328020003c,
  0x15c4f4006408000430ef694800616629000620b4c8c001608036f700e0a0807408133730001b88004080bb4b0091b0803008001cf0685508008080026504da8080300f66e00040080017f0b8e60810a6ffdb4011e080694f0074708008082cec70001c082866401dc00cc0801d39080a3c81d4b1b1240140080035f00736481680800d8719e13c803c080012508003b902829500480800b2900142c803a4a6d480018728b38002c08000a70800347020ce1000c080055d0039f8809029fcf8007e0802af100e254801e746e90007008000c11206f080d21000017080005335741500061efae000aa08025430093c4805a01e908003408000f1125d908008095960002219626c001e3464a0010408000e50146488148029838040810b8b80056148ab4005408013f301eae4813e087ffed000028807c080044557b7308014080c88f004d98801c080039743545080086e5640002a16be2c0016,
  0x8011d7002e8c802a0800bfb5ca91880183648a800560800611145b2c80120d0b280042080fda900158c8004045ad40054080263b013ecc810a5a2c90000c0800713a622c8800c039a40004608003e501245c804208000c11395f08018c8b980003808250f7001010808808037d5012f00810e1d4fb402e2080af7500066081341bb13800b4023690001c08012b90b5548801a06b20c003c080015b08001750b8c6d0094308bec007e0800551005088802a0800257080073700639d002c08015b522544c802e082e2710003c08008054950004288c04c008a14c228003a031d94006c1d1e3400180a667400c8080157f1437d4802a06e4e8001e6cb39c004e0802e3300376080d00800515082140878e0800d790810bc801208885c5000080803a080033b011ae4802c080d76b000164800a54c120001801f530000ebd4d9c003008004e10b8d6c805e080d0ff000498804a,
  0x8000a3017d0880f60802813000d64810003912c010801f7c40056080472f03170080180800c0b0013f0804c01f27800e408edd000320eea9c006021698c002a0804133007be88084028df00048083fb4d0003a080180800269006b50802a080245f0036c4812a08053f30248e880181284480008042fb8004e06311c0018080554f0089ec800c4c4954004ed9a038005a08003b30c0df4801e081ff1900018880880801343094b1880480455880260886e98000a08006790109748054064f5c001a08009590429e88016080085100911480200807a9f014264804c05f7fc006e7197f800ae080161b07195c819008022a308cde4828a08002f502fd3881142290f0001004d4f000149cf2a8002213887c005408019ed0037bc8008728864006c080090747b74480848aa82c0142080fb8015e08007ed002be480304f80bc00d0,
  0x80112d0062ec802a08132ad00013080280800b7b01eae080060801f4901863c807808000890e147480440813531002d1c801e55c7e001ea080010d00e4b48006080003d080038f1d7241009208003c7961234801203a3480010080165500196880563c6cac01262be16000460aa9dc00ec76de3c00180802b7b0091cc804c56c6c4003e080b79500027881ec080535d007460802e080e4490051cc803001c6bc00b60801f1b01b0f880dc5dd68000ae0978bdd00000c810405ef84001c12a35c003c0970b2d00000c805a08a23fb0000188038080013308005650200c90060080453102e1d8803c0e56d0017a08004a9080062b003cad00ee0807dcb0003c0812201ab1c007608009a907ddf080c808016f91b8f80806a066a7400240800fa10adbec81622b2ae000b404ea0802221d4174002a084202b0002a0803e02401c004e4388780042058bac00400859b4300015c80020803d3f008780806c,
  0x6f3f0003608006d300b4cc802001c184001e35ad58001804dd3800ba08038a700267482f403f6c4016c08006fb117c6c8068082bd5d0006dc8402081db61000890808808000294a4480802c0596d8006008063c10005c880305b9c28000a08004071f86e4802a0802f51000d20803e29a3dc0082081d71f000120801e0a3150300000c8008081012f00049c805209567eb000030802a08004b137392c8018080083f019fbc8090081fd21000f24801e0800641004890800c02dcd8001801b708005408002f50239a0818c08004bd0f9af880b001c8980082277a6400240800869004524805c0805f63000e6c80e808351e9000084832a4d19c004220bbb74000c019aa4001208071330011c0800a4e86f4002408053fb000324801408307f7000124800c08000df02515c804606a0680002080243d000a84801208017f301bfd0802a0a4b24001c08004a9005b2c8012080108555374082de,
  0x1005400070ab65a00012080388f004efc8008080402b00077c806a700a28001e0419f4005a6f94f80104080496d0075e08082081c8401dc0805347005794802a04bb50001c08030ef01f42880149f9250003409698e90000188012082214d0005dc80020800a75005620805a5173ac002e7cbe700006a1da8c004a0801b0511f290830408005030067988174082c2ab0008408204080543b000828805c08105230002808004a9123800f808061cd002ca8801208017ff1cf46c8012b465c0000c0a4a38007c2af390001808007eb0d260080140a5a96900000880dc0801b6b00126080f019284000ea4006ec006601d160001e08023e30d5a2c8072080062307338080380800c9d062f9080120b582c001e0806aa300fc10801613dc640008080d23b0020b4803a080013d08001af019501003255c1fc00120800f6b00ffb880280801c4f00100880200802f45025058801c,
  0xac137900000c800c2f9e5c00d20800fa100d170803208001af032594803a080152504f968800c08000c1207000800e3bb864006401a2440002051b08001c1334a0005a0608ac0024080f6ad000f6c8012080006b02c7c0800808004e1114b308004080ea11000558807422bdc004680800de700547082160835a8b000074826406913c007e08000950800241186a01004801d8100006080065303275c8006050968008208008710040bc805404b84c000202bfe8000a0803e330004ec804408004bd008f6c806408004c77c3794803c08009c70696fc803208005d1067088804008001fd08009ad007399004e4a2af400360800259080035b0065a10030072780005036ad60001c748c6801d00e2e5800040800329465900805a0d45a40020091de5f000014803a0800e2105e84885a00800d13027eb880c208007cf02faac8006a002b8002a0801ec503da2c8016080058f11ff88800c080229d0368108038,
  0x67598003c644b0000720800a9300178c80d0027dec00506ce944000647b01000420800b89247c84804c08001bb260dcc801404b88401440460c4033a08000c79fe25082d80800095030d60803c02dbf80006080043f0a7674802408070ff01255c80484c9e34006a0800125554190800e18044c001005d99c000208003f500d9d0801e50443402440d1a240002080014b17b8b8800601add400600804dfb02fa148022080565d033e588002080362300175c80220800469008df0805a08050b701c014801e08006ad144a20800608000ad86b9ec8032084d5e70000508052080567500294c80b054e48c01aa0800d6915a178804608002b3011f4c803c14d114007e0800a134c5a6883cc08049d303ab0081880800923009e50805808013bb24a8c0801208001996a746c804a081125d000148801c08ec5b100003080060800fef0036b48018081f42f0000cc8032040d50005a080094d0030dc8028,
  0x4bd898008a089a47b0000bc80e81f1d9c019a080031d21fcd0806a08000610688bc803208008cb001a18808a080004906198480b80800b5702241c808a080005306144080200802a550baf8080c433fd080284084706b00035080880445e000f20804b1f01511c808a080416500054880105374f8004e04a184001e0808dc5002730801a083a8790000c480103dcecc00265178d000a00818527000270800208006f100304c8036080017f025a60804608004a90430748032080690d005d508004080349d01ffc880a2108f54003208001a30d400080cc080026971403880ae043d5c01ae084045900015080ba080299b00a0ec80c2c773a8046c080050b003c60801412fd7800a62be2c4001e0801567000a50808c077768000c03dd00006c0239d8001c080006b02d5d081380801fff021480807a080247900d21c800a82d898001e0802db30202bc8012968b380008080011b01b4888048,
  0x8012d10074108074132a58002808e5a93000048800e080a943000f94800c0800b93022c04801608001152584088006080c9790017c48038186e1400124b6e98000615e614004207cc580004080013d08cf40800e08010210f1bf4802a08041f9002bd082f208cebc00aa0d7ab801a8098e6e1000018800208018eb009fac802826984400240bb7c4001e028b900030722790000208013eb021aac80660852b130000408114080008908004250390690186089782300002c802e2b341001400806f0d00173080a80a376001720489240138047f340012080315d00f4c8808095b2580054063bc0001c080013d080024b05ce09008a081a07d000b7c806e92cf48002808013c3011418809601971c005a08028df000f7880120800aa90419348146bb461800d01919e8005a097845900000c805c024b2c00e20800853009b2880320800851003854804808a3d350000348066,
  0xc4b69000780800607ae720080c8100008b01fb1080820819b3500216c817605198002769aea9c000a62d480003c281328007a0800d857f10d4803c0824adf00008c8058775104000c0800655041e74800808000b508000d30d2305004c080085d0309b4807402d85c01f80800e6b016c34800408001a301bc84803c45c624002a73de80001e09bba4027e038d08019e08076030002ec8042080033d3ad4b8805205481c003005b2cc00180825d89000ad4801a088db77000020806401e6480084090330000e082b3d500068c8006080048b080076d005619001c6f61b00006080020b08004d501104d003208011a7001480801c08012230011e880780800241007fc880061265dc004892960400ae08dd98f00006082d60d0b9c005c4bd9cc0028082476700096c8032080030101bcf880060804e85001ed480700804bad0017ac80c09e6a6c0570090234000e7131200028,
  0x8008dd0d1820802c0a9700500000880282b8bb802640bd7b001fa080028d0a3a0c80760899fa1000090801e03bb5c001a085e8b5000160806c38aad8000c25363000360800af10077bc803463e304003e0801f0d00e4e080e89308d001bc0801c33013e7882ca08721c700015c809e0801d1b0b5bf8800a080136900a08c80620c54b000246fec9800780801f7b0105f880360801a171b760c8048083fb57000334802211e7b80086080909b0002248040085959f00023480140814d790003c482ec08002c5481494800808039010163f4807e0801ca50d9ba0804c0ea0d800262bdee40036055d90000a08000a724f18c801e01ee4000c60803bc300812481a601a21801721d499c0002ba9100004c0800137080013905269900080801583009b18802e09ddac900000c8068d6994c001e0949f000780afc000016080039776d61c8036297a08000ec53f9c002e,
  0x80a6c1000340814e08001f3080024b00af5d000e16fca8005808024fb056b08803c60ca2000020800277008834801c0824de5000fb4801208001610228008072080afb7002e8c844c055a4401f008f43c00060801127005bf880060804e1d002d3c80625488580018080068300f2c880300803235002dc880462f64e40140042e14003c080064d0916cc8016080954b0005e8821e377c4400060436c000700e35e000740444b8000a1fa82c001a080048b0037908018bddf0000baaf9afc03782f801c0084080115f0e0714802e0810049000708801e01ad2400180676bc003608015d7119be0804803ec10003008006fd094710801808002e7644f40804e40ef8400e66ea848031e556cdc00b4080103f1fb50c805253a390001290fc2400c80c0f225000004800a1f01e8000228ace400400800751132a5c801e439b480054,
  0x8002d70167d0808a080081511fbd480020792080016080024b032d6c829409fce4030208013ed01d08082760800f47001ad480360742b8018a04f17c003208437d70003b0803008019ab0052d0801c0800d3d021fa8801e0800bc30155ac80720800829012af880080b7d18001c08000a3031770801408c432d000058804c04c4d000301544700042080224b00a314802c080009d14c71c80941e3da400a2038c5800060800265014ea4802c05870c00600803e7700be4c808e0804fb7023b68806e08003e50068248322080f91d001998807e0801f010a473c8018ba2e14000856a3c4005404b074013003840c00d8085cec003209c7d00028025a4000560807b8b00f24480fc420094000a29500800300797e80020081520b0003f88016080121f0c3fe4800e0800443008960807e08005e70438bc807608006d302566881e8080107b0273f8800c03b3f00048,
  0x80f02f003e78802a088f13500010c801202a560066a080273502cafc801e08015170c0ed0801a021304001e25d6e0009a42540c006c07a87400080801edd00f1f4804e1397480070080010f1243c88018019f9800a408047230035908022084a29700008480aa08007e10034b8802a08001e75ff7ec804c08020650e6064800c0800fd90056348006080bb6d0004f88072080380b004dac80bc0800841001f7c8018080844f0096d484c82ba344034c08001bb00a8b480320785b0001c9aada800264c901c00360800125080013700dea100583354f0000e2b94d4001e08023a70009e88024383dd0007008387010005d08066083588d00006c80242e42bc00c68a7710003e0805f47000d0c804e318f38003638033c00166b586000080802c2f004bd0801212122c00340800665004d64802408029470335948042080135d037c68805039b3a8000606bf44008e,
  0x80134514c8d480240ae27c003e485180005a084487f0001e4844a1b5c38014a080758900959c8018080499700ac0c80360802a6b003b9880040800443003900804408002a120ca88803404ac700002319d240040080106900a94480541873d40012080455500a140805a080236b00990c801e1ef8700026080033b0052248022080067f00c84080600825fbd00018080cea0c38401c20800d8b005560805e1f2e04000208026810b77a0801c0806b2300049880ce208a7401c6300540011ad8c8f4036008002a501149c80921a1c3800340806079009b40801208450250000b4800c0802c0f002e14802404cd1c004a13cc78000a0804d1b00035480146df4740070095c9400140803d030003a480d2a44c4000060979c9b00001480580811b0d0000cc8020080317f004a2480d20800a8541d3e0805ec3138c0050024f5c00f608000670a51b8800a084ae270000b480b6,
  0x109290003c08032a700db488030512d1800020805cdd001bac8006b55848002203b0f4002a0800649d8831080740257d800b4080009701acc0817a0508c400280331ec007e0801df501920080782a3390000e0809733000b84813c08004c10a1f34804418ba9400c408011270993e4825ac5249800462fc4fc002a026e6800240fd0500014080157f304678807e820b4c034608024f500de6080020801c19000fc4802e0ab180004e15254400023389200084080074b1d03688010089075d00004881b805a358002e0800125797fdc803608006d302d4808002036574001e0800b6f091b40801808048070007708006771884001239686000060811227000d9c800413eb3400540e961c0006162ac8005c080169f0055a08004080716300022880320818ad9000cdc81ae080004308003d705fda902cc080127932c3008028100000bb030108036,
  0x860b0900003c80620800ce306e1a0801834e83000d008016c30a677080080810f3f003440802a0b1094008e08001510e29b08032080206300667c8070080085f09401481f87c36ec001e080017f08001910124e1001e081e407000774803e174f08000408041b701abe0805008000df11e000800408000b305b8188162c9a50c05f00aef94002a08008dd06cb0080040800f0d14ddc880fcb6a3000008080024b00ab7080100800829018e10801a48aa6c0046080018d080059300dc510026019de400180827e0900014c807008039cd06fef480080295240024086111500010c801e0801f670007a080540803e57002c0880c408006b9408c9080200800a99025490801e080020bc1c424804608013eb00115880142aecc000a2392b3400940803c7100099c80a80814f210023948066080671900fd98822a18b22401a43e484400cc18258400ba08007bb002a10813c08018b31a0b088012480c3c0014118d24005e,
  0x913140144080771d0005f4803c79acf4002a08000a319b540804e08db7c00ae0754c8002603c2bc00120800c2f007798801e0f18dc00181b23d4001208003a1080048100bb5901680801093201fe880540800b990bd4d0804208039a7000f8c8054081883b00091c802e07fc38005008002c5229a9880a00800dc769ecb8802095d51801660800853a342ec80261d161000d6080df0900024c828a08006231a141081022aeeb40052284e6800060c897c001a130fa8000a08007b501b38480080803d37003a6480f669ac7800601e1f5800820806f2f00786c81ee580498011e081dcb7000264801842882c002a0802e370524b8804e8133fc000c0800185163e24c0480807357000c24803008000fb0717b4804a084140003a0889d40020673bc40010172f8c038c04dc6c00ba08218a70006a0820e0801357004344807a080033b0323f08076,
  0x17b6f800ce08008839760e4834010afc4007a0425380024260110001825018000462fd18c0018080193100d3d4801a080060d06893080120807bf1016244814208003a908335882480813e7d0009c8809c080071f08eea0811e080151700d5fc80ea60ff3000d202408400120892f5d0001088032081f82500121480600806ebd00029c800a04edb0004a0809e23000254804608020c300cb10810408019b10091a88030592298004816754800943484b00026088772500014c808204ab80003e0805d31005e4c80ee08001674d0448813a08005510094e48006080ae670017c8801e09529c007c0999cc005c05b82c000a0459a801620ef55c0360081be1b0008dc80bc060bbc003c08002d70962448030080166d024bb4806a96120000325cedbc00420597b8002a0829e210006ac80280800aa9016d04812e0b3bb80028080392500cf18805a,
  0x806467003c84801a080059503926880063010c4000c080127100d094800608005c90027b8803c0288b0003c080089b00d46880420888efb00007c8010080395b03870c8062081458d0003b08006cfffec00fa08001cd77a570800e0803e6300592c8016081d51b000258800e48afb4053a080838f00b96881b00805c4b00dce880b41b0c50008a08063770052dc8028080010104260c80061c43400018080337f003210808a08000d308000fb06b1fd004e082abdd000120804808062650002d0803085eff0002a0c4a7c00a208001b101e2e8800c684240002c08036e3000e0880a00800b9b5dcf18800e04b2b4001602f0a00092026084004879d96c01480801b7f0085d482ba0823d710000888054307100000608012472d0e2c805e422838003014abb8008a2fa0b40032080478300f160809a035694005635df800028080dff10001b0807a080035b54da6c80961e9b500004,
  0x86389300004c80342ff4cc0048a1264401820b21ebd00000880100922335000048802408000890856b0806c52f2a80138080029326392880300805cd102bf6880d2081a6b3000d2c8002081ffcf0008c08012080aa71002c4480220800955129a3880080835ea9000488803602738c009a1e9fa8019404b0800154080025700a6c882ae08483bf00007c80f66ddd10002823ebc0006c08062dd000318802408010c909dfe0802c08007512f9618801008005a737cb1880960bac3c020c080002b29f4a480666bcd2800d81f3f880028081d4f10016f880b4080055d008d90802c276508005802a22800060d6d7c000208006230e6cf88016254a6c001a1910c8014e06c1bc018cab501c03f6080021d238c68801a01d1c400f00862c0900004c809c52b40c0004056a3c002c080085d00e3ec804202b948016010b82800480973c80006,
  0x8897a90000fc806e08002a1008fc8802808018b900748880c8080428902993880305250b801020800097036164817e07fa8800ba08278590001d483c6044f88005a08031a9008ea4801a08000d301cca0808208001df02edc480120800943031758807808008e1135be880480a57f801024e399c0038080835d00061c80360803ae1001c1880360800329b831148046039660000213e4dc000a04de38003644385c000656bc50001408001853da2788012036304009c155f24001e7e29b000ea0bb994001055a52c0002080521900101881120842aeb00006c804408023a700302c8084080856300049480360800a390085a88010080092f88819880da093849d000034807059619c008c08036f700b9e482e8081fb010006d4807e08dd4dd00002082b008002337c1d00803c08020650b0ad8809c0800175030e10800e0b34ec00060800971001a48804c16dbb00006aa454c0008,
  0x96a94002a6225cbc01ce08024d90056f880100816fff001ab8800c0804f87000660808002e9a000720882f7b00001c849008009ef022b9c806008012370060b4801e08000d307fc2080843a1ad80030041b98003e0800b1b002abc805a216a88001c0808867000510800ed8cd64006a1279e00020080006519352080640b3bc8029408009717cf470806e899a7c001e0811ba90000c8800c0801d7b0128808042862664002a08036590005c880820426e400180800ab515a9bc800e0b3b3db000008801e081b95300190c800c51dd44003c3af00c002a04cf28011808017b3012dc8809622b18c018c0801db70074ac83b60834cc70004288042a6fe44000a08000536222c0801ac9994c0018080eaad00016c800a089354100001880063700140026030cb000ac0815a0d0007f880180805d19002ef880361a60ac0002080826100093881200800fd30094a8806a,
  0x2d8dd80026281d34006a08006d902812880506fb2a80082ab186c00369b74c8007408078d9000920823e05f19c011a04d6d0008c0819cc300009880960ce42c00184b1ad40064080069d0f720c801e721e480002082d6c100010480720801d2102fd7080a808022bd0011c0805208001b100a52482fc13ff1c0180080f2270027a4801c04ab8c001e08002d7026430800c180001f37f72880020801b7f02d25c801c08015410018fc803e0ad0e000d6179334003608005c9088cf8808a0801bf7000f3c805008019fd01615c80ae080150b06519882920698f4017a080152913c860807208003010ac7dc800608000650440708078080128f001a40805a0800151129684802608009591807c0800a08005d503e1b4803806c29c00240db8bc00189954dc004e080016104cf7880300800b030179f88004080adf5000240806249c5bc001c080353b00102c803208005ad00e7e08090,
  0x165230041808008693467408008451ff0000c0e0b88000a09b97c000c269ba40006080004708000615fb0e1004e42be44002a0800f250adf70808a08143d70000e4802c2080940006049498005e08019150175bc801e0800d2d00480080083de050000a14418c0032080033708f3688004080667300099080080f1ba000c40367c8021208159ad002f8484f6279dc800740809de700812080183469100162b413e400c608007611879a080640800a9901fc98800c0f468000240802c0f08f358803c1641c000920810753001dbc803c080259300cefc800abacff0008a080009d09b394801403c7b400240806a8700086c80340800c61113ab4804820535c00e408028db0137f480120fece80060081c4a100082881580430e800b8cbbf6802ae0802a01000c5c8010067e3c0024a1096400a8a0b654000e084c72d0000588070,
  0x8032e9005ec08052080170f03e2ec80364cdbb004c25e03a4001415542c00060812e05001bb8800401fdd0000808480f10000a0804076d3a0000608b314700003c802686beb80034080143b0d872080a804863000023e69440028080051b040efc804a08120f50000e881f00801edd030c7881800800ae7008568808608479db000094802202a9a80050195388001ead725c006008004070a2acc806608000c50dca508040082db53000330803008013eb0c95708008809620000c08003470164788010080684d001b48802008027d1041ed880160800425005484803e080109319f6c0801e01cc9c002408067bd014e4c801e0801709002300800c01b3b800f608047c3005c5c8082080101f09e7d8803c080009d05358081bc2df0180002080560b0054bc805452c924002e4c1700006e0857fc0060d631fc009a8f7c9002120809f610067dc80f00803e110003bc801e,
  0x7509c002609e228003a0800557004d3480544094ac001e08007575c4e40803e2574f4001202c72000ac0801c27179cb880120813fcd00036c801e080266f000ee8805a68b0bc001e31a988002008023b10016b8802808017b928e648803608003377a42dc80361b24300032939fd4008810320c006008000ef1ccf448018080fb75000684800e682bb000640c4a580030080043fcc68e8805a0259a4005a08065c5003c00809808017bf061970800a044bbc01aa55486803ba081ff010000cc80420804c7f000bd08084031e4800140801999048940803a08005ad002eec801a080035506db68801008114b90009d8805a55c5e400140801f75007274800408016bd07f794801a08001bb258be0800c044708001e07e2bc00d20804f8500fe688042080772101ae7c839015d39400120300a0000aa9f8cc000c81a95c00140804613008b4c80c6,
  0x5c5f0002e25d19c0038080022300b89c801608004ff038e3880260823053001054801c08fc47900002480240c2c1c0026061820001c08024410010688030080035f027f1880068a3a8c00120800d2b0040988056039c94009c081a11f00013c80ba0819c3700064083a6197afc0068142f84033007d81c008803d20c00140800133080041901f50500402968a40006080193302058080720800a130047648036080609d00f750800208017950229848022080015113e198802c08000df012d70809a21bb440056080a1ab00cb90807808005e7011fc08018080038b026d70802802f340004252d664003605a9900002087c0b700016c800a12d5a80024080a4d100a9b0827e0800191d51c34805a08003d10092c08348b9f570021c08038350358a8800608155c3000164801c08002870226bc805a0d39800002080a4ef002014801c09ab18d00000c804e22e4f800080a9fb8009a,
  0x8008ad0cd2e480b40829de30006548044080395b06ea7c809608021fb000940800c0800925016288809408a600001e08003fd08008c3003775027c086a62700002480262c548000242a7478002408000d3164f30804208001b70082b480340a7513b00000c80b008297d70008bc8046080b993000198810a08a74c022e1cccb802e60801583007164802c74c834007008000ad09450c800208003c7037f608046099448b0000248006086c9a10001c88020096f4d5000028803c08d2c5b00005080120a4c3c0006080087103742080be0801acf01332c800643c03800860500fc00c40801d7d1364c480020801ab100160080580bf6d00032080475d001f7c80f40802db30019d4811408000df01a78484fe0800269536b2080540f442800240462900110084160500019080405649f00056080914500051480666d502800420804273007844801e08055fd023ab880fc080001f08000a31b99a100280805b2b0002d08104088b04f0000c8806c,
  0x8003e5007464802a3c4ce003480801337294a50800e02d7fc00300801ab90ea53c800a080795700594080ce0c8fe7b000004816008734ff00003c8008080033b0455cc802a04ad8000340811a550000d8801a11c84c009a08000d316983080620390bc037c0cf69c0006057c18009c08039dd0139508008019ee00010022c80002c08004a9628fa88048080836f000ba88018080028306273881007b9ac80072080184300bbd4801a2d36d0004210000114d812c819c08000df08001333463ed01f401db0c015a085f5fd00019880362bd90400020800617294478803608026650cda6c804c08002f90110f480420dc50000082458d0000c08085a90002a8805a07dfb4021a080159114d8108212080029500ca3c80ac0814f45003264803e56b5c800a265a8fc00dc080016118b9dc801a0808f8d0015688052b9798400a20800355005e208014093ed8002408063d9000410800a,
  0x80026508004070121c9003203bcfc003a080005908001991ce36100482423d00050107bd000240854b170000c8800c080010101ea3080e408a3069000028822e0802e3f0006448036080063d04d98080121e44fc00dc22dae400a402ebdc003022642c000c05fb1c001c2574b400260801f8504c360803c080187101dfd88028080d783003e58802a080215f0019ec803805118400425862b0000a67df34003008030910023ac80600806449000a4480f6080156b00f2108186bacc0c01f8128424045008002bd14c7e480d20828300002064f4c00428952880048aa1e480042994bec0024080509f000fac801813a804001e0800df300f5208018080060d0bbeb0802e19bb640050081e2bd0002ec803c31183c0052080013d091cf880f008000d33b044880aa08009e30106e480de04e898007008018d10358c880380a9d080040080017f00a6388072,
  0x85f084003a062010001e02510400d809d2840006080173303f228802c08000c1080010f560f21004001ff200098026e3000b808009350057c08032ceee7c002e053700002c0801b37005798805a4799840030335984001c080016100ba54800203be780084080e3fb001df0804c080980b0007f8803e0497a400940800d01015dec806608019ed0015a883e4080bf5d000180809632b32c000e02e4f80010080409105767880207179880034080003b175d10801e2bbe4c003c08294403a8057f8400f00804ab10044dc801a080030500ecd880605e09480012b8912c00225df990003808030c70031c0800c0198e80066065cec00ba0ae7f1d000008800c071890000a08005bf00972c800208000e9d620c88012209144003a0800281007920802002f9e00030080bdd100040080040c25c800bc08000610426808004,
  0x8002cf009c4080a001d1000044030e78000c08003ad006220802808017d5006450800e1039e400060465c8001c0dd1900020d2e290002a081564d0033ac8030bbbafc004803f36401b608004270233c0801e080106923a85c804008000f10424d4809c081c54f00065481c20801537001248806e11d1f4001c0242c4011c03647c00fa0402a800aa080067f03f20c82440802ee70046bc824e0803a1f0008508034a61808000e080075502b8bc80040801b7f000f6c804803d044004228c170000e0833d4004e45f9c8004e080219504694c801e0818fb90000a08036080819d00a1fc81360803f3b0007c88128b2d33800ca07304400aa08002c50191f08076080082125f92c802c08012970183c48004080049d4ba164806657af080018080006102abb8801833091800380d4de8000a09d43401be080d55900011882be0fb77c015c,
  0x3d8a14001402ff140016080259f0435a8800e08003fb0dfacc80286a605c000808020650368cc800a08000a70278e8803c08004a30035a08006a3dcdc0018080015100dd1c80de967398006808001150627e8819008035dd000a988024080009703f8d080260801ec510c204805a170dd000b4080013908006880a008014e700259881040800257008000816825ae70015c097da5d000028828c0304200060081631f002e20800cce0478006247c6840010089f6400440884e4006c080064104919c803a080013709171080500b1590000a0a8cfc002a0802659087bb8803c4b8070002a080684b012bac81c41362ac000685fc7800181248e8000a08014d5004eb48024080069d05123481f25acd0801aa0ede1c00e608010790e26888126505c7c03587beacc000e0fcc40002808c490002a818bd4006608518570002108008,
  0x8080e1000730802a0801a1702a334804e080062309808080d0080032900ebe083ce3acaec002e5db388003cd33ef0003e14585c000a0800119063060803c1145b8009608012b5351c54812e0808db50085a0835233ca4400200e813c001e084ed4b000040800608000430b5fcc804e08227f50000688004081390d0006f080501803b000303ac690002801a7c0003c0800e7d006108803c08178070004b0802008000b308000bf126f510034138bb8003c08003df7431308038080016101e140805808004fd0bbd10800208c1a47000014805a0804135007238800c080120d050fc0802e40b4bc03b62eb6b8001608002a5046bcc8026a42580000c0f6068000cd70150002a12a20400be0800481cef28080780760b00014080008b08003370ca949404201ef64004827b1c4002a181900004202e2d4001e08224bd00014080c6080fd85005dc48282807190003a,
  0x807c69009744803e0802e9303c7a0803c0b8168003c0805cd102155080100839d070000f0802a08005090a8bdc801e080008b08000bf05a541000208000fb0106c4803608030a9002830804c08050470029e880242b845000300806d0d0006f0803808085d3000a60801c0304c80030231018001219d694005a08023f301f9b080745a0508001008004098bff388036084063900017480602c67e400185e014c0050021cec004080dd5c005403e48404340802b4f02a874809a0815f79002838803c05403000ce08003fd080040f010cb501368e6b48003802d1a80186081dff5000cd480fa01de08001e0215c4002408008bd023154805a080f0a30003c0804e080018d08a75c800c0d866c0002080089f014f0880120800f590778e4804632c238003001c008008c4ccae00028080065568e9b0800c08021f502c268801445ac90006c3b3db80070080004708002bd0409990014,
  0x80009d08001cd0262f102be089277d0000ec801c17594400500803a03006874806601d990000a,
]

theorem S0 : RSFrame.seg 52065248000000 52065248998604 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004110410001055414404545514554010550514415555544555144514415555510550555554554514551514515555455555155515514555554554515555555555555515555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065247991808 0x0 D0 7650 = true := by decide +kernel

theorem F : RSFrame.finOK 52065248000000 52065249000000 52065248998604 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004110410001055414404545514554010550514415555544555144514415555510550555554554514551514515555455555155515514555554554515555555555555515555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065248 * 1000000 ≤ n → n < 52065249 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065248000000 52065247991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065248 <= b) (hhi : b < 52065249) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065248 52065249 RSData.cov b hb hlo hhi
