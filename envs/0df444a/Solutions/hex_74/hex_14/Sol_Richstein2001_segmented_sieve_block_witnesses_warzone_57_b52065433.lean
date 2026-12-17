-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065433
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:25.170257+00:00
-- url     : https://prove2.me/submissions/a5e93588-e5d5-4806-8b02-b25bf945bcde

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065433. Every even n in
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
  0x2218bc003e08002690c5c60810c14569800540883767000120804e0800eb7018114804a0800edb0213b08042030a0c0004080625f00b12480a80800551054f0c80b00801db7002b64809631d708001e0800d5501fc04806a0800167017ce88032593524014837962c011a0801cf9133ef081ac18185800ca1a3bd400c208aec5300002081ba01be0400b407e324002a04cb90004208140d1000234801e0471f0005008008f9125710802e0abd5c0036028c38003c0bb410000208018a7005744800c080026902005c80120802a83000550802a01ccfc00c40804e1901bd74803c080b26d00375c801e02ebc0005a1e0abc001e1eca50001431a2e8000c105590001e52eb6c003a186f6000c208007738b4ec480060808acb004810803608028ed00c73c8052080161900d74080060800397006c0c8014080115f00c724803c0803367047504960e,
  0x8a04fc00785c21cc0414026a44005e08001df00ed9080920cf194031808001f705e5ec800419488c004e33a128002a026f04000664fb180014080158303269080300801e95016790803408000c70443b88036a7726400080803b2d005b6c80700801f0f075f24805a1b7698002c03470000d608060850170c48026080021d08005db0099e9000427d50000121b97bc00a20823d910001f880bccccce000ba0824c79000074803c080013700ca3c8054080585b00047c8034171fcc004e0384d8003008002ef7528088030081d143000108803605b08c01020800fb53aa778800c024e40030e07b52c001808017f50611a48064080156700338480066fbd600018071af000020476e40064081d8cf0000b48086109238002e257754034808004b100380480140800b9300e4ac80406e262c0026a58b18001e67f93c0010,
  0x5edc7000f00806d0022e8214b40210040ddc02c663db380004080089f4f16a080140801f1b012b68802a0801b6b0009a4802e05fb6800260801f7b03badc800a06fe88001a082e7a100032c80ee08005176b086880120800061054eac8014022a24001c1a1a14005c0c4e64013608ecb0000808332a10000e0802ec3d59c0008019bec003c08003131f819480881776b4001a080134519db5880123ab0f4003c074ffc0118168d140060071a9c00a208001f7056748804a08001910fdcc480d208a3a8d000070803a0802a2501725c80f00e7bc4050a169e480008080160900822880d008d678001e0802c9304613480a4293d64003008048e500035c8028080031370a54480140800035056be480541c1d04005a8e9d20001003e5800018020f100026082e10f0005748042080149f001a8080340362b8004a,
  0x80b11f00b34c804a080043f0458e0804e38a59c006008007c35eb644805408030a303f224800c59e6cc005e02638800500add88500000880de081e27d0009ec807c08004430163a4809c0348b4000813489c001608000a701d4c08008023bd000c4acd65800180692b8000608006d90cfa148062080102b0080a88012502bd400b208030e500192080fe3c17a4013c02d7ec002a032c580072082af2f0000fc80301c69ec00ba0392a0025e0800fa304541481ee1ce9e800283ebab8002a08011f500e664800e04ccd8008a08019db002f5c801c07b8f401ecccbde4001a792eb0006026ff90004e0802b970051d4800692594800060800ae5305dc4807e080002f0eb00080e885983000e60800815058544807e01de5800e80a7b9800320801f010077ec80045773740006100006b865920800c034608003c,
  0x80266f0021dc801e5795c00006ac55ec00fa04284000de08004eb24f234831a08001f306cef0801c0801b9d1702388026080385f0012d480ea750ab80046cef2ec00125128c80024080f341003f008006080451300255c800e495878005a0801b370117148006080275f00f9b881a2664bcc00420804bd90051f0805c047338038e0825e8500021c80260805e3900667080283df1a000e008016f70009a0803a08012af00bd248044c5356c003615b45800107d8938004a1bd5bc0042080115f29ee80808e041d84002a08004b12781f0825e080232900b5ec80240518f4000e0820b9100103080360802db50060d4800c080254f0043fc8046036d200012056c4c00140218e4002e08137c5000a38802a08002ab08004fd010af5002003457c010c037e9c01760801feb000f2084ea08012b900180c8048099c51d00002480080802fcf01e874800617c0200016,
  0x8000d301aa0c805c0809cd700f0dc802a04b5e0006608019c71ff24c80060823f53000fc880dc41f73000a40806f2f009068806a0805045019e9c81ca080006d9804a08568592c500006080061f0800665002b2d002a03183000500800a632c1730803608c093500001c80063456e80016080138100bb5c80129b04d80014080a0b50003208058085f1890001508014086a77b000098802e22e06c008608000fb08001af134ce1016e0ba0567000004800a08044450008d08012080103d00588c80300801db711810480020800283c29eb8800c0800e9563a870804c0e73d80482220804006a1f9e6000b608067cd01ac24803a4f7b80000e06e864000a04b990009e08a922b00004c800a0802b6f001200801e0227c40008080010d08001f301e71d0012529850000a0802077000f2480240804e8500249c81322a8370046a01c8a4001201d8880052080094916ba5c800e080010d0116a8803a0801f970009b48014,
  0x8002514807b08084071058001ac83a1400421e30d0005a08008db00c86c8370080094f00af74804e0827cad000120802408006111a3d1880320a1ef400a2077c90002a05a4fc0076080029306531081040801843113fc883e238c2d4002408090410001a4801208c1ad5000018800e08260f30000ec806006245c0016080003b08000f12809b1003e039154000a0800ce5751620800c1cb6d8004a0ecb540006054598002e0e83140012080384702a498854c05d5d00024080616f005c58804a1621ac007ece21d8008204bfb4023c080092b00bb7c8052795678017a08030fd062f7c808c0809fc70047d480240728b4001860a36c001c4100dc00260fb99000040f2b080002ce87ec001e8b96a80024b46e00005a02105c001e6100d000702786d0000808009c7da3860801e080013d08002390180c5001c,
  0x8005db263670804808010f300c4e0803c3e7fd80002084eb400522de7c0001a19a4c4000a08013eb00124880140800b7b001a90808e98a30c001208099cd00195081760be06c0078081fd870006748060026fd402a697eb3800520800107080050300ff3d00960808b0d005118803e78c304036408004490bd72c802a08000290572408096080637f018e0480060813091003e28801406f76000520805f65007b8480500e987c000c17018c00a00816e8300225c802a2cd810000611358c000e640a68002402738000a8083b4b3000530805a094b14000a0800b29080b9880202f1188001e88686400700a7f640332081c2a30016a8802a67921400580642e4002a082c70d00015080ba08000ef464454805c0415b40036069e98000409147000060826b63000324803c080c7c10004a48128080033700463c801608641050000308030,
  0x26dcb8002e0de0cc00427e70980050bce148000401ce60004e0800a130612fc80563a78180010080316d0575888092118154003408003010063fc806c080629b01efb48462080097703ecd08014083a1210000688058039a080044db1610001608b8e1700003c80200803079003644801e0b20ecf000008802e0d196401080804681002e44815e0803e2303da20819808041f301405080940808a23000fd880669a4a0c005008005db026e9480040cbde40042080025701fef0802a0e4bdc001208006bb002aa880123a7a540014145bec0034083f27500012c802629f828011a080273706ff2c8018080049d06b2ac802e0801d710d261880a40801c8d00395080220800455041964808c0807835000b14816208038d500067081726f12e40362291a1800100ea7380050066ba800280800fa711ffb880e408008e102ead08030080006702da50800e0800e2f015cc48022,
  0x818f6d0002bc809005f87c00460808bd500e2988036080fd9f00042c802c080006d080017b30df3500460804625001578806c08000a30f47408072275c3400122f1348000c179460007e080002f09f5c480542347d4003208017a5057f988004077670008c533fd800dc0d53c0000c08005510dfdb880120801bd1004bcc807208092ab0028e081321f7e5c00c81c458400100806343009054801a0586d800341ac490001e123ec4003868e67c0016080968f002238803e06dbbc005808010e70299dc800c178d64004e020f5800a80804a870014e8811a06d344004a08031b10838a0803008001a566664081aa07e404037e080972b000d90806c0807de90003e8805a08292b50001cc81901770b4004e083bee10001088050086d65d000038804c080017f069570818c01ebb800140659f0006608139eb001c3c80121a9140003408010bb2484788038,
  0x800b150b3c0080340847713000228806c038940000c082f9cf0000a8807e301c2c0122080d76b0005c88184020460000c049278002c08002390117d0803675716c00220800d810018c0800808000e5029630805402d548005aa87c7c004c080469d01089c802c3f03c4009c3195340138080d82900091c825608046f9000870807a08002f500517481960806d0f008910803608005b30066b480840aadb9d00000c82060809e8f000490820e2d5d54005405fc04002608247ab0000a080040800a9903b5988012087234003eb581e8000608045f70017d4800a02668800123a0fec00560935d800640800ad901a580801204da84001402843c004e081849f0013d88040080016118bbf8805008067c1012c58800a157cec005a31f410003808003e50067c0800a080073743416c805c080358d00c73486f6048fb8008808003715edb988014559b50001e,
  0x81f1f9000320800401ae98002c080043f0fec008078091b22900001080280800737d70340809c080006d02e09880241d394001b008002a1027960810203c8ac000c08124750021e4803208004b10064608024451c2800340800829140550816808001fd119d608002080067f01284480280277d4003e0802333009cd08010264210000808058a90123208054124da8001ea10674002a0803d850103a880ee3985ec0264d73424010405c48c01080805c0f000ae4813809f484004008000c108002410a32e5001808004070053f4804a0f1e58002e2d024c00360804997033690808c080092500ab98804801a3a800be0847a400fe1487b0003408006170560b8808c20e09000160814c3900126c801481d52c004608001910145b080200605500030c67d90000622cab400285d4a7c005a080501d0165c080a41cf05803f40800c910233d08008,
  0x80089b0046148008148ae40084080075100283c807808001b10a96b4800c0805e31003374806008258170002848004080760f0046a4802429dbf40036080226300b4c080020800607002794801008086a70001a4800c08005ad04ffd48024748ecc003e080038b0a3ac0801220b75c008208f02802f002eec800e40809103001190848a080064900fa1480360802d650008d0804218000134ed20c802c080c989000d64810e2f0548005e081448500110480720252180006080ef450001bc80388f1104001805827400060bea20001278bda4001c08000890457a4806e080011503b8a880580bda68008c101ce0006a080690b0216548072080038b1f3b1881880801d09065a6880b420ce70004604194c00120800551539640800c1c63f800200802965003ba8801c0800f7f0145508032080675b01afcc81440801cf9008be482ce160278018202ab3c008e0800191015f188014,
  0x72a2a400160800529002ca0802a080800b00039c80600b967c010201a44800fe30520c00880801e6d000894800c080115f07461c804a080ae050015d080181005200004074148006c08028f7001a40803e0802a970017b4800a081b5bd00057080440801c1302d7588058080139d062748830e03567400be080157f0010e081ec0800d3f0089b8801e1fe75c0012080001f08000c528c9690008594f0800520800bc300254480e015829400d2080040761be90802e08111fb0025bc8356080224b002a38804208017ff01e6f4807612ae78005c03dea0009a08003ad07d7fc8008baaa9c000a903fd8001a08c0a40016088dba100007880180489d8017008001a503caa8834608016a903645c80320ef678000408001e717112080180806ff1019bf08024083765b0001c8802413bd20003e0800295044dc480281a62a400ce080621d00be1883940863689000030800601ab4400b4,
  0x621bb8007e080032b01098c8002080597b02a6f88070b77608001a0802597007e7c801c0802cdb001134802c08435fb0003ec809cbd07c400c00801b73006c5c8156080016f141aa081b0041300004c78f258002ad8b39400780810753000a2c81640c12c401c6054990015c080048b003c7880bc0800dfd002560805208000e5037adc804a0406a8000a138edc003c08000d3044a248044a65b5c006c03c2e4004608002b3021750801e0800095039ef480a408014210478e480060801867001ae0800c080763f00f6f8802e2e497c009c08460210001748102814fb0016a03ce14004005e32c02720c2ba800a084d6f800080892339000038801220f404004814d754003c020df401ba97dd1800f82a210800a8263338002a080d6c300418480301c05340016080025f07b2b8806c136f500084021288009e,
  0x801ebb04c79480aa56877800462b04ac00320f8e18000634432c003a080015105a40880262a907c001202448800b8080c7ff0003188012081d3770000b48020080ae4900349c8046234be8006ec3db1c004c081787900014480020800b230e9890800a2e476c00e408006790039fc80f208040eb0009b082ee556c34002a089273d000020803a101ea4008a06b3b8000c080014b048e40801e0276b4006e08cb347000028800c01bdd0002e08020e3006c5480420800059029970803c0808ed3000b58807e12483c040a5b064800d0031428001408044fb0157a080241ddd18003c0801cb7007d60800a3b01e400060800029080011b070201007869333000440801093004378802a080478303ee9c808a08002dd025ea0808203132c028208000df103ae8801a083e3c01424e70e00002083138b0006148028076cec003c3d71540096,
  0x8007cd004b1480783bca2c00283e63f40002684310000a080024b02334c80020ef168001e044644004608045e300c570801417268800062dc74c00480800cb52b2ee4802a080565d001048803008011450011d8802418c8f000a2080007102ff44806c0fcfac006a0800295080035b00f1210038751ed000b273fb0c009c0807bc700fabc81da0800e87009ae0802a0812c130008348390b22b1c01c405ec34002408004d50968fc803605e910001e01b484007c0236dc013a0800b8d008f1880280529c80032a2415c000a0800d1f00b1c080260809d15007ea480160802e9d0047e8801e08001d30d2e94805608005a700fb208010080022d08007cd007141001e571194005009e9d400ae04f7f80100b80578004a9fe5b4002a0800059080010d0901a1002208003b90589a480900803f37000c84810a0803f9100189881b4d9bfc002e402a41802ce,
  0x800c410bf8e0802404f3f800fe082e14005a080364d0005688046b935a40024081344700012c802a1ba6800014022dd800700815ad50001088008080033501467880dc08004690431d080200801625006550800404ad4800020800cb3001b1c80040dee34006c0804ea1018474803e16538800b8034b78003641ff1c0200b7ded401d2649998036801aa3800421a6c2c002e0804e370009488026088bd81000094807e0802e37008b70800a50c58c0014080291100bfec8070080896300864c800c07fe6c003c13887c006608017e9000c488078021af800680800737051e08802a08005818bedcc80307b49340034159e4c001401e8d4004e2d31a8006010f5c800300800b110027b880b408001a30123d0800a27b04c01ecd4867405764df5c800a805ec680002080b1f5003cbc801e08008510038a8808a,
  0x80260504a4a88032041d440028080012509b4cc800e082b1e10000e8803c080092f154e50803c0800e210a4708804208003055f384c80040e00f4001a08000830266a8803a08006cd06f72c80aa416f3002bc0800a9f316f68841002364800120800bb700701c803a08016f701a7008054573c78000c08000c708002d7019ec100685d833000fc1792d800160c28ec008c0800955006fac80d0080dd17001a7c80aa0c79c0001e080178d03a28c808a080e8bd0026f08052040614000c08002cf1035548002909eb00036080059900592c8016a38c48000201c384003408021c706666c80320805a17000878805e026ae4003e1c0bb000b80f3f60000e0826833000364804607750800de080872f000294809e02068000543f08a80186201eb405b00800683477fcc805a023418002421ff3000a40d4f6800a208040f90011e4801c080015101ae448006,
  0x12e42400de0800047112d5880a2080386f006d8c800208d9bf10000708030081306d000350804e08004a901d90c800c080207d00299c800602435000480802a6d0505a080c008003473850a0811808000fb0271b08198080004f02e6808134081358900068882be01e94c006c080113900524c80a6080003508000432d6c1900a4030e9000181ace00000a0804eb50119c4801208013bb0354a8804e080006d0800481027265000e5a4c30008a179774002208038a705dac8801406a07000c4a6786801b8080031d01d1c8803408009d900303080440800773706d68808e5cd96c00ba08184fd0018a8803608023ad0f7ac4800c02ca84010208005ad03c3f08048080002b05d00080e45721a80030080006d9f77e8802a2c8734000c3decb4007e080051705343080020896c250000d4804268b8f8003608004250f60dc80661550f0009003a2b000480800b6571750080580803b21005f108360080393d03c270800c,
  0x397c34044e080112d364020814a08000172a993cc06c115cd4000e09a31800100800a21249048802a1501bc00bc2547ec0016963480001408079af0015b8801e080018501133c8096080008302f030801808006496adcc0809c2925e8003408025d90020a0802a08044fb007794800808003d70450ac80101a009400140880cf3000034807e10856800d2080022d04034c8006297ef8002203faec00da08001c90800241010f71005207238400080804d81000584805a0801345001628802a09fa64004608000c70d1058806e083aac005e085b4d100003080380834da100008085e005fc40002c080e15900062880301776b8003a089e60f000084802408040a90003e48060b8680c001e12039000a8124e000018080062b0080d0801a0809c4d00890c802a2a7268002808001bb063948804a08002f5177544807c026934002a08000a308000e93913690062080044509cc1480a0,
  0x80275501fb6c803008046c700060c807207cc380024048420025a0800a85019a8c81d408000b303f1ac80a208048310062c080462f29d4003c0816a410000b48048527244001e0804b6d000e70802a08001257005cc8030bd618c00060b84100084083a955000078802a199fa4003002664c02609e1ae4002a0e34e000de08000e308003f101961d006608046f9001e588042080152501a02c80765f662800140800161b47540800605c7dc006a0800083037e6080c804975002bc0800065023c5881220808d9b00fadc8058740fac001a0800065024e3080581b6900017479efa800080803d7b0004e8801601b8ac0006036ab0002a0801567000abc803e247d000054080092b002308802a0800e2f00cb84801e1952a800303dfb88004c08a270003662b20c00c8080319f004b5c8054048ba4006c080d8910038a4817e0802b7b00073880ce,
  0xbdaed00046080060701268480a8080069d01782c80a497808c00240803e230006a4808e21ba180062080061701f2ac814e0800137050a18802449a70000180802bcd071c70805a17007c0506080396b010270828008173830020d080020800a63003cd4800a0ebea800146efe90002408006070ed9f8800408001cd009a808020458b4000a6059cf400de0840a870001c8808a0e075400120803dcf0066008002080153700fb2c80180890d3700002c802e08014e313b0f0802a08aabc00660882300024080769f000258800e0ae90401aa0805e13004f8881b606a6dc03d815c7c400fc2aab8c01e63487a8003007ba880016080003d080006b2de7cd0002080029501091880240810e1f00026080160800511b9a4ec802a0862ac7000060803809f718f00001080be073764002408021b3001344800608005510fe6a0800c0800175035508801e08000ad5dc8f480240800f6702d354800c,
  0x800fe9001f7c8066080030100d6308292080136700a1f48228080910300534c807435e62400ba0803373005de0802e080011b1e099c818608011d105be78800208006df01789480700823fc900024c8012084d02d00003080f0a5eaf0002014957000226d7ba40020b5140400224a9088000e080b46b006ba4809001ad2c0058080068517c6f4806e080014b2c420080400800e8f07bd80803c08003fb022a58801a080011928558c80180817cf300037c803c49aeb4003008223f90002d4804c0800c250d26b4805608fc9801bc0809fc10006b085c40800293045c0881000800065d04148803e0801afb000904802e269130002a080019908001fd02835d000802519c00341517c400360ae6a800085bb74800121db94c0004080044f02dd1480500965cc006a08019b100ca08802626cda4002e0328e000140aa48d700000880280881da50000a880600802c35004c688020034f18003c,
  0x3a1a84003e083771500014880640b1b1001461b41440148080136d00113480420800029076ad0807408002f5006bf882e825cce803a613a52c002a2bbee800960863c3d00003c8002134d98001222200400180806ac101fa8c802206d5f0001a073a6c007e0f3ca000a2080033d02d5d480660838575000070801c021828001e0805d3100032480380805197002fb48036080baaf003100803a080222103ca8c801808002a105bbfc802c080bc6f0016dc808808133330004148030098e8ab00000c8078080023300ef9481340e6e4c023e132e4001ee08001a504da64800a9c7650007204341c00240a7fdc00a4081ef8900007c83181712bc00901edb64004608002771eb88080740eebb800640800e572c271080242050080012164c4c0002080eab3002120804e107f14000a08021b500e2508018764880000c08004b10033488056,
  0x954bad00001480ee080025f0145e080604d86200410080004908b580810e080269f000d6c809c29082401b607b1400168254c5000160803fbf009894803c080013908001cf01287d007208040eb013c088026080080f0e483c8012080008b081c6880580802359020688807808105e300019880020801ea10125fc801608012b90033d8805a2d81fc004408004cf172b2c808a080008308001330c7799005e51b2440032081476500029882a67e6364000442e0f400380817c170001048058080d7a10016148050080066500ac24805e250128005608003130ddb24844e08006fd069960805007e40000de14c3e4003004829c012ac744f000dea10bbc00120801cc916dbb08048080050304fce08008369970003c43da8800400801d7d028ea8800601ab2c008c08018fd01783c800a080080f316ce0806e080024b025ff48066045cb80018080af4f0001a8801c081c97500039080080811be70006408016,
  0x80060d11c42480180800985003c848032089d921000020807255249c00a028bbf4001404e10c006a080125f001bc0809c080565f000738801ad3390c01724470f0001808000e301d34080e0080c96b008f80800c044f48002238415c001e070d88006812d13800220800cb509bc04802a107b800114c98da801f4aea6f001b60f9f1403041007ac000c30dbcc00200801c4f0b18a480221a24a000140809cc100194880043404700030080756b001ef0802a08082df00a20c800208003e5011e58803c0800dc951d90080880647d000300802a6502601080e008051470018d080e86af8000030080006702772080260800565002d14808e08004fd00577880143bb9d0001208009e3005b54800a080a2310034f88008045fb8007e1cb6ac005e080009d08001df181771000e0828c790007c48012219e90001608016ed040cbc81320801253000cc08002,
  0x8000b508001a30271a1008a0809841006944821474fc34000c0e7ce400060800c5f0e9280800e08039250004ac8012085a1ab000140813e08115ff0001ac81920802309076a2080a208066d100038c80ca08023ad0358f880127ef7ec004226eaa0001e03783c002a227a90015e080185501ff548106069ee800f608034ff00216c802c06314c00e808d0840006030f480086080dd5f00013480120caa68003016d8e8001c08010f101d8e080244b4f980060080008b08006fb0263b900442c2c100126086073d00016c80c6080de29002b4881f20803275000af480f0d0e68c03ba8fc440000ab7e484004808001a5080041901041d005602c290002268b944000608002bd0800373007da1002a080017500d7048024083ab85000144800c080926b001d4c809608002b398454080200801f4b0a3a808010080094d102060801801fe30002401be58001e08015d7011a54805a08008bf02dc488042,
  0x4c9284001a0a32e80160080092f1c77a8805a0893e9900003c809e0890ad90000b8804016c0f8005a0800e7d00a734804208000c502ca9080d8039f6002e408002a502c408818c081485d002bc0817e094c5c00ecc81d3c0054114814002a04b5b0000a080033d011e14809001cdc40042079758003201df5c009a08000b3020be0801408024af01aff8804008015bb00fc188014080061118dff0806408005fb0087d881220efb4c0034080020b411b4c802437a8d400146ed034001c081465100050480b408011f5001d7c81a4080499700258c806008019a300132c83d80306fc003c039bdc00023a8bf8005a0e171c000a019d70000211992c00162b1be000080c5ed000480802f7d001d008046081b8cb000f24806e0abd07100000881b40802f7500a5f0802608168970000f48034080024153433c809e080529d0022c081140801079001588809c,
  0x80018504c1a080540801ae30ef6b880661498bc003e16cbb0003c057da80006036fbc001e0807b71001570801e080092f00925c8046a77a68003814ad78007e066c4c001c05e284006608000d308008530142f9001487b59000304155100096080021d0a50348034097cd400080800d1f13b574800c178c8400280800557002c4c8002080031d46fae08082100008b142944802a02c5f800360800509003324804899fc3c00260c7900002408003050e9e8880060a002c100001480660954a3f00002083ea0802849027b2484500801ad700ac5480ae59fd100016a2cb04001e117d980006082308d000294801808023c50418ec808a05140800600800833004458801a0819e2f001cdc802208b8b95000060800e0324f4002e1fd4d8000c08010e700dc50804ed38f8400020810e47003f708036042664001c081d3db000aa48008ae91c400e8,
  0x161364003608006d96b81e88132080f8dd00071480120912d0f000030802608003a90c943c80400863715000174800e0804e19023f08802a080060d01e67c80040516fc0102c2b098002412a44000388333500010028f50002c1a3a28001e0802e33008954806059095c023a2f1cc8015c10255004c01656f0006c16c068000c080038b032ac0805a08193310020048038080a279000b54802a0800679926038801c72a650004abecb44001c080715d00024c802a0750f0001a32495c000c08063710027ac801008404ff000114807208019510e7d208050026c80000a03f57c001a08000950519f88088284658006e080ddbf0004648022028e7801760800287007ccc805805cea400020844eaf0001a8801c1243500032bd0524007c08012b9000fe4801a08000a7b914a086220801bf705274c815c2a61a4003e1c23e80004,
  0x803bd70008dc803808001390828f4800a080bf7b007ef0816e03098400380a1d94f000014806604ee3800820800be970181480e4080018d05489480320e3738018008045ef00a6d881628b332400c00323fc006cce350c00600801525003a1c80220800329c14118802a2f09f40096080135700124880625a7894004208000a719bc4080040800337131e6880421128fc006e0898e550000388076080970f001aac800c080296f0216b48044080569b01daac81a408016f700eb6c8064082684900077480440239740012080052f0c38b080ca0800abd02808c8002cd1828001c0800a1f6741c080300215a0000ca672c80084080071f6e9f4083fe08020270c4574804e085602d00009880100800a61241c08803c080846100039080020802e9700553c801e0819955000230800408002bd6c84d880180ab288003c02ece0000c082d3cb000438801e020e2c004e0282f0005c08e6ed9000028809a,
  0xbf0e440018085439b000054800e022a5000280803f0b00b460801e08008230a4004806008018b30caa4c80d4080188f05cddc8340080353b000e04800c0800e59003b048054085e07500006c800208003d145e4588030080046304e418803c02ef60000a0804c990011f4802c069214004608003df3e9f88807a9678bc00589689f401e23a6700000a85344c0036221580003804f0d0006c1197c800240809fa30016f080160805f3500a08c80120800779b53b608038080094f29f830833c080024b00d3a8802408001df00c190804c08004c110d4d88044653d70004e322d140054628c9c004cb79954004e0819309001ea880e008000e50800199264b69426e08008272ca93c80444bcc8c002a31cbe0002e080012501368c800c08007eb03e424807e1e05d000c00806c7d00087081c208000490b52fc80a4025e5c000a037470000e080030101a44c802212d5f0001e,
  0x176d4c005a14c2b80004080157f0074d0803c0ed2e8003809cdc81000008801e08003c7321cc480a8173794013e080184d01cac080ac0802d6500aba882182d6c580082a548b404260804205057828800208000352989c4802e0800b1508db28802c08023ad008e90803c080f79d000e78806c0800c410fa46080220ab99c00060710700032080397900161c814411b81c00885bed5c009e08024cd00e0a8800c082ed9f0006408046080d283000294805a080c013003c00804808041350015308078c07c80003e02012c00245fb14400300214dc000608002bd0096d080040269e8004a083d7f5000164807e0671a8024a082a21d00042c817a0653d0000205df2c0096045500003c555ae8000612997c00e404136c00880845ebd0003cc80d8081027d00021c82d804a32c00060d224800761917cc00200801c2b0c30748028,
  0x8003f500d9bc804a5255b0001c0b9c88001203710400501d3a44002a080a31f000220801608028310e92a4801a080058fb52d4080165bf88400e60d091805fa0318f4000c0801993000c8c801808001671391b480100804faf015534804e0800565002a908006210e64000c080051b043c74802a30a84800560a4d14002402a37c0022074be0003c080036d010b78805a02d264009208019fd00899080e20804223001af4804e031770003808027530f30808012560aac00061b857000a208031430019dc808ebf4db000127672bc007257d728006008000fb0800251026689002c81e650017208003e50e70e4856c152ccc001608003fd03d908806c080082705097080a80805e3900a14080a80800a9f03261080182814c00062080154114d7b480120800f29001f2880105918580038d06b280046094064b00003c80020801e710044788066,
  0xa242c003c089729700003c80180939c270000248078080ade7000e04804e08013192b9e30808a08da0dd00003c802c029e84031006600c01c803a2cc00d20c38d00008080015d06574080160808ab5009d2c80620802cef00bc90804c080045d3ab5b8801a164dbc0024080078d1346ec800c71bab4001e0802e0303a6a8802e7ce7a4018852dd3400040802e6f00eff4801a0800abd90e5c0801e02cc2c003404c9a400ba0802cad031638818c14ee900026084ee050000d4804e1d9408014208000170c25a480f20e3fc005e20800185014c6c80280880deb00003c803008008e1002a9c801a080085300aad880284b1ff8001208016690091bc800209a44b1000020800a4c8f3c002c080050b006c44802e084d0800920253dc000c03259c0064080ce7b0025a4809e0800f5907014881b00b378800d008005cb1224d8805c08022e5001660806a1025640084,
  0x4413800945924d003daa409cc029a080006b05642880820800af327c6e4801e0801a4d001518802a080101f001d7c80420800067142a10800692405400380801ce1000b2c8030cf8a7c001008036f700e55c801a080e92d000be080520fb1cc009608015c100c75080740813a570012b8801608031b1021f84801448f4f4007602392800b60800bcb0019648004041cdc004a08002231b4d2080ac0801993005208803e9ac6fc001c30e6340084110cdc00380802479003b44800c0800ae7010cfc803a080006508002690241b100540800fa30279788230082788300072881740800e71001d2080761d7624007e0839e930002888060080177b000df8807819b618017c0800c9d3a5d7081bc0800fd11bea9880de080050908009770031c500d0ae831c000c080110b00e9ac804e09a2f79000018800e0805a5b00085480d8558514002e0800a610017a08038080004703a1b0801c083dfff0000a880a40800be10922d08076,
  0x800443179904802a0802113147e58809e747fd40022080368f00dcf8804a0807861010d6c802a080a0e5008fc08022081d5b7001aac8008027f64000a787848002a08003fb1f76948032080475100356080460800161275fac806e080033d02de68804c0800e57008ca0800c080826f016098813208014e700135c8092d36d8000362eb70400060a4c1fd000008800408001b117b5008048065a90002c288ba800360809ac7000374803608271210001c0804684b31c004208004cf90a7708078080671f003cc080aa0aa51c036a08000950372d8824c0d2780000213a644000671f810003c146698009c0801a0500094080100815d5700276080200800269d30820804c080373f000558810a08194bd000fbc80cc08013f9000d6c8018080253d00277c802e080069d00321080560815f9100110c803608002bd0ba7a881aa098be4000a0800167a4d8708012080048b272a6c80240800529003114802a0728d0008c,
  0xcbb64002804503c00180800b99007554807410496c001608026c30012c080862cc1f4003a080178d000fc080d80800abd01bab0807a082a485000154804e08000a747b00080160803c8505312480d4080042500b8ac8070082cd8b000aec81220859b9f000088803c143cb000782a09a0007608001910236dc80300a0f1400ae093f331000018801a08057ef0029548234082265d00129484fe09016000d802d29000340800647013c6880081550980024085ca6d000070803a080031d080051501203d0026c1ac500004038328003652ab1400c069387c00143b5a9c001c08126a70000cc80240c80ac00722651d0003c08004ff15faf8806608099bf00f03c8066542be0006c08005db25717880080800b11022388808408265d500019080280212a0006c08000e9514e488006d13d2400440b8cac021c08fca6f00002c826ed1a1e00290080def10001408262,
  0x80003d0800293207a75003208054eb0055288036080068534b784807807c2c401cc0806dc30005c4848808003f5080050b003d9500120806ddb001ba08024052d38007008006170a264880080801b65121ef8800a51f264002c141fec00101b8574001884e04c00444ab29401ae080103f13e408803e03761c0048080232700398c802408212a1000154801608217810002b8800805403800d0080e71f0001988032088608900005c80ca0800335009ba080bc08045d9013a688054080eea300058080fa081561f00042c800c115d1c001a0800eed00f640804e045404000a17a4b000b005edf0027c08003b9397358803c080124702fe40819c0800af3021468817c08d5eab000070800a084f3f100035480ba08095270001f880060802b550057cc805a080001713ca88803c0801d7d00e9d080fe25276c01f60d6a88000c133890000229720c0010080010f2fea7c803e08004ff2108b0809ca4f27800d2,
  0xa62c000c6880fbc0192cb0f70004a32e56400300803c17000a7c805208011270487c8804a1c5e9c005208012b30594c0802c0280b800062bdfcc00300c06a8f000004804c03be44001e18d4e8015c08dbab100003080ce080230300610480520802ccb00c3f0806e15eadc018a080020b0800233039241047c04725800e80802335006558803208073bd000b44801c0b6de4007e038460002c10a168004e541b7c003a404ec8003e08005d1008b24800a08002cf08e878802a080006108001b1198b35007a0d0960003a11b47c01b838768c001e080006d08001a50bc80100300800557009e20801c032e98000e0803ae5002474804c297504005408011ab002d2480f06b5bb400509b4f8c007e0800d0104cb108090966b90005210dbbc005615e96000045ad998002402913000482ae340002a081212500291c8060,
  0x3a1cd00060080a28300081080369a3c5c000208002ab00868080185df9b0007e0803497012c74801e080119b0687888010149e98000208024cd02cfd4805808007098cbaf480fe083923b0000e881c0136ff80008080089f02a4b88054080017f051c5080400843e6b00015081b20800067057e3c80302aedec002208636a7000048804a08040910015bc807808396ad00005c8016161ef80014081f8b9000b90801608007e1041a848050080156501d4748508080bf5d000834800c080ed7900060c8030080531d00218480501c190c00466f9690005008429ef0000508022086afcf000084805408000617e7b5480ce08002a500aaa882980d783800c008034450009d8800c08011f500abc08078080143b006e108030100003b03ca508036062b14004a08009fd00d7b0800608657cb0000a480120800cf10eddc080300b7ca0003c552c88001c08015051a1b10807a2f3ce400b42f031400c6c23a980304,
  0xbc82ac000a0805a5b0007f8800c1f9b00008001b80000c6080b8f7000d3c804208069e5016bb0800a080097118a3148068080836f001334800c080015103cc44803c082105900008c806608080410002f080b29750cc01fe080021d485850823c2273f8001e15dfb4001608013d9008f10805a0805dc700345c80182599a40122061bc802140800f3101f86080c8080307d01f45080a21f4ad4000a08002a10ca758800608086c3003a748024080028717ae64800e08717a10001288042080124105ceb480a608016ed108c1880c208006cd1ba81c804e01da28002e082527d000d148078080006508000a3033aed0098080455500472c809608b206700005083a0080e2ff0001b0800c08000173baa38801e03c1a400020963c8001ea28d6401a2069d980054286e90000e080042d008c5c80480802c09004cf480180d619c001012c30c0026094c455000038808e08095b10015cc801208000df080010d0100c9039c,
  0xd6e4800480802669001998811008011f5002248804e922f6c0010b130cc002402319c0056050f7800540804b3100263081f008001f702229081b241506c000608003010913c0800408006d9664a588026020be400420801223006578848a080030502fd3c80da0ceaa0000a11d36c0054080103d0062f48014080015d2e63948034080792500588c8012732f900026080d32b00033480040812ea5000144806c49c7c401160800eb9005578801624fb7c00080e9a5c001205d00800360838a7100047c8070080092b021dbc83440803565001b1c81600806c7300086480800828f4f000604805e080354102a04880263032bc00700255cc0266080cbd5004990807c080555b00b5f880120c2fc4005c08089d1006c648034081e5cb00018c804202751000661da66c001210338000120801b550c42cc800e0800427004ac0804e080138b004204802a09d89c30000108012,
  0x98c2d7000014801c08094a50003b4806006603c00124d38c80014056320002832b230001221f5ac001e080160f01923080180800fa700f840801208097c30089c48020776444000608005953145708030100eb00042080a397003e74801208004b137e06880344c9620003c09063c900004880140801933027d40801008036e90010e0805a166e6c001e08001cd699e7080661266fc0030080011b080038b046cbd005c080305b00180480240851fcd0001948022080006b08001151cb6c1001e083d05b00011480b60a727f1000008812008047b10035c8801c0800eb10187e0806c985b1800cc080296502955085f0176b90001e0800281174ee48016061548000608050b70003fc80260802969015f1080041114680006080101f05e044805a080149902b038809208000b308001250b8f0d000a01c650007808015970ccea0801808004bd0af17080d2042a44003e082e10000c9d28480006080055d03d17480ca,
  0x803bd702c778802a282e04002c081cde70003a4802e046500000c513a98001408047dd000940801604575c005610d3a800520f1a4c006c080dc9f000474803c10000590e1b0480020fe350002ed3c884007802fed4004808019ab0017348032163af000120a72fc00ca04b25800980823a31000098806a08002230657b4802c02c23c03d60e307000c256c97400840812eb100067c83d20858cab0000408070080076103a02080a2080061101b2f48006021bd000184ea3200002746f840012dc112800420d47a40046080f06b002748801e0d3e9c00180800425005e2c8044080281b00f08c80166711a80026030854001e291f8000400800af106a8008036026c3400020804f490185b0807010f17000301a0a9000721d73e4000604b5a001520803d43011f8c87aa080924700723881c2,
  0x810e8b0000e0803408005f3005178807e025fbc002c0be96c002404310c006c2a5a2c00a60800035083c88808008001eb00d7a880ba0802e19000a4c805a080015b00cd7080040b3658000c2462d00042080279d02b1c4803c896bec0068080163d06ccac812c080650b018eec80f40e16b400b6080c36500791881a208011ef043614821e5a0a28005208521350000e4802a080044500858081d40fb2f8014608000c11255e480a6080077911dc00804408123d9000868800a08008efb9d05480240817dfd00225c803e12f8e0002aadb954002409aa84000a080a651006210800c08063ef000348800e100001391ce14807e08000670350c0820a49b884011e090cf0003c08000fb08001bb0400690038080049d0800551003f390010cc2bf800080c197800be39369c02f05d730c012608001eb05a0b08060080172302d73081d40801e17000c9880160803cdd0068c48002ac7a080088,
  0x800a9f001b8c8012080037713e458801c4b64b0000e054d4c0034080049d002fdc8036237ae0000c084672f000168808a0802b9900140480200e7734001808004eb80665c801c94361400061da48000380802a8b006ad080d60976ec0050b0c84c037e6edf2800dc08063410052b0809e080092500292c80280800dc701809c80e0252d3400be080eb07006bb8815e3ac7d400ae0800c313b97d080040801c55074a788032525fd4001c720aec00300b7ec400b40801a1701833c801e080655700c1c8801808cb0290000188042080019104b39c801a0800287053920804e0c1a540052076620004a0803b1b00128c802a08634370000c8801c08002b3049ec0805008007d300d3a0802a08003cb00853480b239559802160803a5b01c08c835408091330001d482a80801bc5028984802e6790f8003e0ccdb40048080017f59c26c80ea08b9a8004c080013303af508008,
  0x80177b00d73c802a0a4348001207a42c008a08036cd019ea081080832ecf0002b0804808062d701b3808040080015b03d80080c20b6a7c00521f66c8009e080041b3e104c80164e729000c645be8c03f8086ea6b0000ac84022c7d700022082c02700006c802a1053d80036030e7c001808009a3a95b7c806e08352b5000560800c58f8b800589b67d800020802a25000884800a080001f080011bbf4001003020b9200006080093503a47c801801b90c001408017a5000acc8064082904d0008dc80e008010850070c48028080552b000cb4800801d86c009a020820000e2e6d9c000c01cf0c001e0800b57b1887081260802fab00295c804203a520002a081e7630006dc818406ca5c01ce080095f004ea883a20800b8d042ce48024080188f001224803208000c70a5b98802a0804f9100b234802a0cd3f0003005d110002a080031d00c494801208011390198e88066,
  0xb3e84002814a21c004e053fd0024808001e700b840812408020e702353880620802a6d004d2484da08000ef01b20080c6080039700829c808a42aae000040801241029a488024050550008c361ac80016183dec001224d218003c08000a702f2b0800e0808bbb0081d4800608078a1000988803408008e10055e0802608005db0800737003a0d003c01b0bc001606387000120800265020ea480a8080023b006bf48006bb0dd000246d5858000201a5ac001c02bdf4003c080102501002c8354080079d00e79c801e0809023000b108042861b1c0108d51134022e02b3e0028a080083300948480760800b51003d20802c248ab8000608052eb00065c801641f190002c0802ac50243e880065e8b5c00123983180082080576d0019448018038a0c0002038710008a080058f9884e4804e080661d005960803a17f9ac000c0233340014,
  0xac6b8000621be9c0018080bf0b0008ec806a08002ef69a2188348080007f0abd0880024ea7b4000a08037f10529e080121bd2cc00320800a490636b880720714dc002a0801c8103416080125aeabc0016080021d7b65d0800e087ed0300004c802a08177110000a0803c0674a80018080011b0241d8801208051a70018d48046579ca800260804f87001d9c8040080565d00096c80a40f95e400ae08000670432e8808801bb2800380800c2f609c6881c8080244d0011a880dc080025103ae3081b208039bf004f6c80d8080042501537480160800713043ef08074683c18001e5248640010080158300b4cc801208033c1016fc884860801d3f006dec812688c05000260220340010080091d00c39c8002080119b074c2080728c3fbc0010085ca1900003c8018081452b000444803815c64c00300822fe500098c802205ce0800e40a72b000120afcec003e08005b301ddd0805a,
  0x2ea7280010081070b0029b8803208089fb00049c80ac463cbc0044d2f9ec000408019b503324c80143c08cc0076080004704f6088066028efc007e08001b108b290803e080161300da1480521423b0003c10d838006c0a914000500845b770003e0808a02b1ec001c0bc4cc003609cc36900001880240802d1d026fa0800e01a8dc003c08023c50becc4802a1080b8005802170804980800e35003fd8800232026c003c080322900a1cc805e75192000ba19f26c0014dbab14021c08021af025bd48004148adc008cb87e34011408890bf00006480164f37e8004e0800d01001fa48036048ab00030080075537a130802430c3180068080a3e5001bb880580817c6b0016088026080142f252ba480540211e400160800a3900baa8802c0800af30b3bd08006666a3c00fa0801b4100867084fe08006cd02b7ac803c9f51cc0032,
  0x80008908001cd03066100c2080dee30004048024025864007c2262fc004208000d3a3342880020800833009fdc814a82e58002fe04a634000e701fc800340800ec30486008026082ed2f0004fc803a100001d080002b160bc100440b7da80006080028d02ab8c805e080008b025a708068087288700016080527d187c003608015d7000d50806601ad9c001208004b17288e08078080aea70007b0801a330e54001808065930111ec811e0801e0b03a5f081d609a654029a4a06f0006c282f88001e0a004c007e0801bd70494e080b20800c770c15e4800c1a1bf400d203e880001217715c003c02eb9c008a08054d100339081340800aab005d2881d80800281035ef8800c09f120001e0800b650e5e9c8056080474d004f28800c041e60000c045f6800162db31c001808117ad00410480960801ea1018300836858aa7002e8084392d000220808a08a91e300002c802a,
  0x83101b0004808024081ef770001688048032a48002a356004004a3fab40000408022db03f25880309d93380090080014b00be98c0c80800b0303c2d880ba0808d3700305c80302b5dfc0016401e38002608002c50cf7f48066080556f01f27080767a454c000c080010d0800119063c55001e0807dad010950808008005510a08b08016059d6c00025458600160082d41900066080180801543001410802c0800623003f38824a7386cc009c0261fc01d402499c00e40804c61009f9c80185eb9b400241000035a207ec8050080017f0099d48046041898000e142e94002402a3dc001e8dd2b80028080006d080007104d32900440801c1306028080160cd80c00a80800f3102613c802c0df3ac001208137d5002a0881ae080089b0090248002197df8005a26e4ec0030a961a4004e0a6251300000880f608003d7161f8c808a0801a93005e788082080226300b2ec808a,
  0x945c9c00140452bc0078080991f000bd4804608043ed000810807408005fb0be61880660803d85000afc82464924700238b3efe000980722f0009c03d568025208027ef069854818c08008e11d9764804010000970aa25c80129cb538002066e13800181fb0c8002803b688003e08558310001cc804e1427c0002a08013810067ac802808015cd00cabc8014080035b1121b48004080110500d8b48012081320b0000d8809c0802c93069090803c08000df08003a102c599000c080005908000710b7c01001404eb38007608055e700168c80020801d71004088815408008a50558c0802614404400349a545c003c1ff284004a83ee80006c288b7801980819a0b001bf88124085217d000150803001c890003c081165f000618801808b9c4100004880240800011602160806c080060d00aab88032027d24007808002771e93d4825845340c023a038030007c1a6658000c,
  0x8001cd034a5c802a0662080022080d315003fcc801a0804f3f000310800607c66400180803f5f03815c8028197c1c004a08094010004f0824602d4c402dc0800167080040f013425000c119fd40042080247d007df080160800edb00f8f480240821dc006608000e5080013707f7110036080156b0088d4809208000592544a0801806e950001c6dd208005c08005b3002780802e0804c4b03393c800c080031303b64c803e0800cfb00179080540e4d58002401a66000d088050001560849e402c4051294004e080002b06ced0803008003e507ccb080201db190001882f8a0000608008bf01a7ac80543b2654008202371801220da1dc005ecaaef8016a08022ed00376480220812e1b000ab080263c46ac00760570a800de0800ed110047c802029542400c41a340c0020121d8c0024c4d084000c200a1c00160803ed7001d28802a,
  0x8c635f000028800c080d2e3000260805a0805e2d00079c801c0802063007404800e0394780042614a2c0034890574001a0800a990258088204026dd000221359540018080011b047d6c801e023d0000b40824157000b28801408014d500a7b0803c17b978002a080d2fb00155c80ee1dbd8801020de2c40456208578000c080357b00240080a20b391c00ec082590f0000dc807208002830128008004080758b0012788002080081501543c8022080358d0364508014080098f0029f8801c080098505f490801a165c9400660be9100034ca330801ce0818b150000fc809c08002a505231480322eeeb000181e8d8000120807c670019c4802e054000000e4d5064000606635800967a401c004007c55404860803d910014a0803c08001b10ca3c880024c85a40012080067f00668080160a64ac900000c806291b9500018101f200012,
  0x815edd0000b4805009739ef000014807c04e4ec022401ed940028050724002a080040702e2608042080299b00ff3c805419b30c000e11f528002a0f788c0040084e65500005480620804dc900070080fc08071e1002488804c106710005a08020a115e1cc851c07169400aa7d5cf0006a14e80c000e0803bd10659c0800c0800907001e28804828b3b80042ac208c0006083abbb000128801008ab88002605e73c000430bd0c001a08000c706712080160800c830b447480780801e010023dc80140804735003214801e1703e0001608015410c429c80ec09dc6400be0800d3f02a72080563b32ac00300816cf30000f48076081e35500007880b60803c5b009364814840ddb40152870e48029a0800a31a324848046496908001a0806caf001aa480766d7058000603bab400080807589015c6480a0130dac006c0805bb100aa64815e,
  0x6870100060080110b087f10802a0805453010bbc803a3f7968008c080013d1010f08028082d2bd000060806604fbb4008c506554016601ed50009608007cd13fa04801a03aa30002808014cb0354c0819808214cd000ed08348027300008a14f2bc00081a4074004c0815d9d000234800e334838001e08000ef01bd9c802808020ab00384c80022eb1e8002a2ed654001040de5c000601bd3804503dd8980024035df0003208003a100f124800608012b905e4c0800c0813d1d00015880120732440054080ff2b002924803c0800ce30071e480544b9fd402341783e400e408028ed0075bc82465dc40000e801c3b0001208034a500138c800804b9c40028080044901ec6c800e080023b0800515009bb1005e0818e4b000234800c080162501683c8012020868003c6188a0002a0800443030a5c803e02df10006608038c900c0d48010,
  0x800233009774800c08008ad4daf6c802a5116c8000208009f7001b4c80a80801241122b9480465ea148010208013af0116ac81f207ec00037e08002d700cffc82e408008bf173ec480305a2abc002a0561b8002e01e8dc00e008034810008e480240802329003bbc80220841e00012080002f080017f0bf07d00505ea07400180802da900279480060802681065ea0801608029ed000e94801a103180001608020690009248020ce497c000a03ae000012080078d00db24802608f608f000010801e080014b08c4448084042f7c00580a6728100000c80061167300078080010f0ea66083840886f690000a8806c08006cd012e40803204ba4c0030080016f0648ac81364f173003d4080164f01dc68807208127610001dc803608002a50f975880060530bc000608001cd080035500de8100309f33e0006a08014991e3b94800608000c501d4c0801223ac3c001a087b13900015880100804d33000ac8805c,
  0x8009fd2214b483c6080363b0079c88150080038f0621d881ec390840001a04deac0022ba8c2800cec4285c0006452a20001215f3d4000a058758003804f5b800280801115012f7880d20805aa902ad2c800e084611700009880640800061d15c2080a20801edd015b7c80140800b15004dd4804208001a50234b0801808018672252008036080062b0044748006523c880024071840002a0800883004054803a0800209027498806e83c96c00460800ac113317082a00800ed508f37080200edb3001cc0805e270002e882300801e3d000b7880240805e07001db08084036788004c080011b04c230816a0e8c4c010e03a0c000c00800503285ec0806608000a706d94c800a2401e0003209f36400407b972c000e614da0000c080016108002410204f9002e742e6c0018027bc4001208001b707a0b8801414e8b000787fd0800046149db40060,
  0x80285b0012a8806008004eb01f75880140800bcb044ba0800a33108c00080805a3b00514c802e189960000208dacc90000148112d0ada8000608005ab0efcf480440809f89001474801e081143d00038881440260e000160e8194002c1a2d14002a0807e01003c28801e0a201c00122dab38000c9bd4d00034053628002a0811d31000ad480600426e4021c91599c0126370dd001f208007db0319bc80020c9548007e0804ac302bfac801e49a570002a0800d874a0a34802431ea1c007e09f188004e0800d8b041b4c803403c6b400f0cccd14006c080068301149c808c0ce70401de080078b0dca28808a06f8ac001403f74c0018083c5c90000a4808a08003cb004fd880188c1a28004e0bb3f89000004801e09aa000006c7fc3c004808012470048bc807004a034000205d380001c08006c50072488042,
  0x8008e90025e88016087a8c00e608674590000a082aa0800511a54dc480de0403b0001a0815cad000154801c01e8f4002a14b7700048411240002666a2ec00481d044c007e080ac930004b8801e279b2c0066231220001c078678003608036f700c4448056178df000a01bc570013a08193e7000994832a287de800ee080010118e91c8014362a2c00660803d1902ba1880be080150b014394808012a4e403e808008dd2284a4800c0803d1f00672c805c08015c50043848010080bc45000f3c80188f754c001e080079d799fb0801808000e31ced208014152978000a0d6f5c001e0802b7b0410e880148287400142097be400260801a6b00355080060804e7900050c80040803d79000cb4805608036e90100f0813c0800425014208804a0ca3bb50000048090080042d062f24803612d7f804f67d291400923d90d8009a08018850969cc81e6,
  0x8000e901a36080a00831b890005a0802c080ab110053a88018080060d0038a880640b2ef0007208053f5001efc802608121930015e0801c43c1580038074e18001808024fb0024e884020809cc10005cc806058ce4c00361a0ff800ea7b784c0246080011b58f95881ec0826f8f0003e0803408028d9001188800804baa8006a0237fc00200807e55004d6c801696649800065f57ac00541d1a2c0048183654006803854c001657c0d80008023968004208007cf007f24800430ff3c00b40819fd300171c80660800481d353d8800c040500002601e17c005e08019a902f3b880360801763008f94802a2c35f8008c08015cd06536080164cf86c001e10c9c8008a08052bb026d54828228536000262226bc000405688c01349bbd5c0010080f2ef00237c80540800ac10074ac80920f254800ca0847740026,
  0x154770006045dbf0023607996404ea080078b01b51081880800fa701298080300832953000560802867b9900050b0489000224f3eb40012080316706d9988018080206301f48880380800e1d002a58805a08bc54004e0800f67002d088040080099b0492188006080775f000234803808010af001fac804e080006d080028d02d2c100b403d448000608003f101901c804802ec8400407d2a640012080277707ffc8804408001012ae2708040080035b02a2d08026083647300011c80e8080032b01413c803c08042730008f48014080eacb006df480540836e7b00013c80340cb4e40020084e6350001ac8046087eb63000048804808016ed02d3a8813408116db002b0081f208003d1039f94827aa9f1b800ea08008ad0038ac82a01cc884000e080010102c3c8803633b87c000c08056e7005bf4808208321b500087080320860d4b00008c803a084c5c50000d880240801b7f05b29080060803607020c4c8026080018d080051b015549000c,
  0x800515010e6083f608141ad000b4c801408355ff000044848c0900b9700001c802e0a0a5800ea080089b816b1c802a081437b000930807e84c4d4000e0811f8d0002d8801e0802291006034803c61fe640012040480001e0f2824002a222050001e0242440058afb96c004e0804511037cf8804408009490088a08046080112d03c66c803e0813d9b00377880281bb2c8003c0808dad003cf08008083abf7000200801001d0a00080912e200016031764004e040db800c0020ef800ce080504700051486ea0800a81001f18800a08008cb00f924801e08005296ba738800e080514901fe04801009e124002c3d882c00e20800083025f80802008ebe7f00004080240dda88000608000b5085f9480940c1a94017c51e05c0034083374900008480120804e950009c080140b7208001e0802a4f04938480461c0a1000021d9564003a0802c3501b2288024,
  0x8019a3013ad8824c06e53001ba08006fd0f65f480ae08018ad246540802608046a90388dc802808270130000e480300803b2d03aee4803272d120003c080d70b0043a8800a0801df500f03c804e0800c252df6a8804239fb94008a08006d9002ca08030080006d08003710210c100680806703002dd080280e39a0005a4da924004a099ff800180239c8001008ee19f000018802a08006f103096c805c080010100e62480060801525010f30802a0800445046a3c802a08034d3015b38847408007eb0030a0822608b12db00005480620801183057a30805e0806c1900af2c804a080015b059080801e11ffb4007c080321700e364803010c14c0104080c697000604800a0377d000a4c3c3f8004246f30c000c0476a400840485d4000412b874004822bb7c001e08040a9024810803606ca74003006fe4c004e08001cd0af758800e038584007e08021410009b080581114e00060,
  0x80028d5a4c2c80260801afb001f7880720800e1d082034805a1bbd50006c0800683430648800408017091610d08026828fbc009c167e540052103c68007216398c002c083d84300009480042270940030090d7e900003c800c25dd240012080025f00cbe881ce08021e5003bdc80e60800aab0041808006636964001810ed6c001208032770495208046080a62500a97486900cd104015c082d817000054800c095ed4002c08016e126a6648018085bb0700019c80100803413008fdc802c08020e304903c80461c75080002080019900ffdc80b406d7a40022100013d0e8bd88062081a579001bdc804cbdf2dc00b00800c89037de4800608023ad0614e0800c08025e1002a6880300805bf30006b8801808097eb0024c8808a0800335006b2c800a6897900038081171d0002e08082080048b06f20480560803e230127308058080d82300480081340816a1b00188880cc080031300f40082a49d13b800c8,
  0x801279051cf0807a080959f0060dc806008050450008d4816002505c01860833133000210803e01f684003602c7280034080049d00456080cc0800c3106c438807209339b100000c8038140af400a80527fc001608089c3000dc8807e0c0e0402ba08322b50002c8802a01ed8402440800f293ffffc80080800bb701e19c8010033894004281e1d8002c1cb7a000240803925004ad8806c08019cf00dcc080160802f830034bc80fe08039b30598d8827a8ea0f400ea3b68b000062011bc0002150040005e08079cd00462c800e0800df34cb3b8808808003a1a06668801208087bb00042c800201fed000360818f35001174807c080008b080022d07ddb500e4128694008a04935000f20800aa907baac80780800ec30665e48102029788051a019e3c004e0804e5f0016c8801e080055d02e94480380803e8100181480062bb7d000100800469c2f3d08014080a135001478800a,
  0x8001cd0b03188028236898003205860c0046286e48002c0331c00028084cbf50000308032940474008404a25400220cd5c001280800455040150841e080049300309c822408574c30000348048bf765c001c03a65c00080c98ec0076080125303c8288036145a34001e608b800050a7d020001608059990004148006080040903dab880021371f40084080360501f4bc804612d470003208003c70054d4806c0800f4314c464801c03710400122bf6c8012808082c7000338805401e980005e6c8fc40066080031300a5a8808c097760007e08005810051a4814e0800f6703517881085152f804c4942dd000160800815003a5c80020800097058280800c0802027002d988010033e28003e17fcfc004608123710018c0807408027c1000d28803c08001af08003ad02f861000402b9c800140800e7d0aad50804e0800acf03587c8052,
  0x35ab28001e080136d084eac803e08033eb03b830807008314e100027080f0080015b0588f0800208006855dc904802e0ab4500044080c15b000448802816ef7801bc09c6600038b06ef000826469a4005601a6c0005e050f7c02c008005d1080d3481782614ec001e08005cf024fd8803208066eb006fec80220da910001a39ef5c001007e4d40024b208cc001408059f3000334800a0800223447e8880083c9458000c08066b9018470803acb6274006e08001250178a08112897c24004411d5b404000812f350001bc805a081313b001c808024047838009e0239cc004608007090a8db080a40861cd500012881ec2bdab0006008004190055f08078080079f0055a0801c08006d315bb68801808000e3080016f017f2900d240407c004e080036d0362b88068086e1b50000b8807c5ba790005a129414005008f9d3900002c80360c6530000c,
  0x8001df12dd68800a0800137080025101eedd000e0806c5901842881a2084101d00021c804e418fc8019408003fb80690080605fb940009a3dda5400605c340c003c08008ef00ae0c802c1b491c011a610e3801a4080015d070c008028083b76100051080180801ef7000a808036080137b00beec810e0800e0902c32880fc080566b000300819408030fd00440880dc081c871000120802c0801a210091a8803a12e2ec00480aa7cf700000c80080801d5d03607480300890d4023e082e62d000108803c4322a0001a0e9f8c0006080747b0135e08054080df3d0073d8802e080011b6ee65c8080031fe40010080073700500480546f089400260802e07071ae880b208084f7001e54803e0785c80130047868005a0259bc01be080280d0009888144080092f53531081184828e0006209470c004208001cf065288807e01cb44009608aad0003a08024cd00107480660800aab008a308054,
  0x8028d90144b4811002854c00240801f4900c0bc805e53f580013e0801021000f9c80240805cf9003e4c800e9879e000240b018e5000008801608001af0142bc80080a5a0c003c08009c70179fc806a08007bb32ce5083120839cc10001a4800293ef7800460e8e0c001a080937300f6f880187151c800300805a2f0006b8804808036bb002708804e08015050756ac804626d360005c034d18043e0d565c000c519b5401660801591008c5880240802db5000fc080740e44a8000a1800007c961d4803605fa4800140800db7004850801c0800049080013906bad9002a1c5a14003208004cf080060d008441002eb5073400442795b40066022790000a08219f10001a48080086744007e0804fdb00ce00843e080d8fb005d5c80640803e6500e93480a2662c58006c0811cc50001e080500800059035200801608003d700474c801a08001852728a080880800a7500e07080060d04940026,
  0x694c6800b6080069d009c1c81cc554ff40236047588000a02ed04000c0e568c00cc0ba03c000e0b4b98b0000088036080a4ad000a0480780bb054000a080121d0107288236080032b011cfc800608007eb4844308004d8bbc8007825d088003c08002bd08003e500738100980801b6b00e830805a483b2c0078da7b54007c08021f500204c8032053e10006a100004915c4bc80020804fa9010028812c02182001fc080029377c8388008060d28001608213f100021c801e0420900152a124cc00a60815af3000540807e080004709b8d480846af38c01160801c4f008cf081021db51c00c00805beb00049c818408001cd0800337018e1d00b6081348d0000c88018106a780022341ed4007e720828003019a538008c0806d0d0084708084019cb80130085bde3000048803c08023a7018f9080540801a2d000c18807a0def14009421ecdc00b4,
  0x7c621c00300f78c40066080006106d9c0803608020ef015fdc80ea08025010b84808022080076d00216c803c080c9cb0003b4874002e99c002204620000140695f800464c37640048080092f0058448018cbe50c003e0801837002350801e0802c230109dc8166080041908004550076f900baa0c3d400240e2644002a19fae800200aae28005a0838b190000f4800acd87b000120809ca30001d4801479fcc4006608018c10010488004026130004a9beabc000a0b0d780014080032b0074008028082998300063080c608000132f862c806e080010f0a51b881ec08014591f057080fc080019108001e7014f0900f608000ef080024105c38d00580801f9900393c8018080006d08000c7131c6500421fef1800022fdd0c00f008077710100cc804010332c005008273f5000ed4809c5c3e4c001c080148d026e5c80360816f610013c8803c080668b0003f0803e0809fe50004fc801c0414b4017a,
  0x810d350008b4805e08bb171000018800c1f8a50001823cbe00020be0460005a68275c04fe0fed1000640802ff502e2d88038ceaea8006c2bdde0005242945c0030080052f0e12c48002056ca8001c75c720000208005b31f94fc8060048ea400b817754c0114020634002608073e500348881423b2cd4003e080103d0221688016080065303129c807856f8d4001a08bba8d000028803a0802b3d001b24800c08001150dd8ec8078ac568401ce080c205007d7080080813e8f000140869a08ab26900003c8044096bfcd00001c80fc08004bd3ff82c800a136ed8004a3efd7c000608000c10269a880040801e25001230802c08000b50462c8804c08001f31d4ea080264e85b4004203de70000a0801bd1066ec4801a08b8769000088801065db28003e0811aaf00014c80240825c910000a480520300c0001409bd9800401c58e80056,
  0x43c740054080007103a62c811408014e71d408480ae06a5d8028808547b70000d8819a081598f0003dc800a0805fcf00033080142d4558002e08000f102793c800210524800360804be3002d4480c40800ceb01f98c80540802b6f001884804408005570316e4800c3e1394004c080224f0e999480da0e008001da0802d1d00d1fc81d869ac74001a08000ad02a69880940804e6701b0c08048080012502cb5080966138840026080b92f0059a880280823c830010c880560c2e04003c082c56700019c8024a03ad402028f82d8017605184401725aa7b800380359c800360803e0f00e914802808006f100c264807403afdc00040801b9d033f9c800e240110001c02de8800540800265005c10800e08051d300037480040829861000bdc80140808fef001ce4806408008ad056ab480a20800025080004f11446902a80f10a8006c0800e870022708034d3ff98001a08004c7017e1c80a8,
  0x801ca51795e0819a76d1ac00be08008ef00bf1082b4073bf801c00646f801ce06c99c00da08079cd0005a880342bbd500012080333500b904805607f400000608016390d19cc80180ed28c0052236220009e080038f00464c80100801c13008c7c809c083ddef00003c805408057a10244bc8032080007f0aa680800604af9c000450e044002c0805bd5000ed48016080069d6cc9d8809088d028004a031fdc002a0800509004a6080180471b000400914b2f00003081fa0a3774054008063710014fc820a08006df03374880040800101035fa080060839dc005c081aef30000c480fc035fbc002e08000a310cea8800c13b9f0006c086c8ff000078800c0800d2d00e580803ed90fb4000a0803a15026370801a12221c001c0800a6f010764802a08001fd015270804a01badc000403e43c00061291f8005408029030935a0803e186f8c0028,
  0x4a9e7401a608004d50058c0800a0455c4002008002ab03000480589e460c011076d03c00240804337000af481b00801dc5000adc825c05748c010a080026522085880a00534a8003c080139318c630801e6b090400aa080028d102ca0812401a2f8000c01a280002c0ac49cd00000880401818a8001a0807d75002024804603934802000803b7b00728880840802c8702a1a0801e08184c70002d4801c02de4c002c080a0db0001dc80044b9e4c001e7d1f3000360da604002a080247d0037b080a408011470d84d8816e267e14046831e9ac001220c3f80022080004708000b318cf9d00f8080009502f9ec80160844b250003188018d308a8000608016f7022b24805608018fd12b8d0802808005ad008520800808019b50fcf708006ce65f4006461fcd400420800191080020b013309001e092fbf500003c80a2084853900010880081b26c800960800bc300959c808e,
  0x80006d0800373102b4d0014080127300599c8076080047f10c95080cc08132f70032e8813e0811677004e8480180800035080016130c7ed001e0812f97000930803c0801ab9011e9880080505e8000c7d6990013606234c025e0801b3b0069788026029f5c0084080005902d424808401e95c001c07e66c002603df5800360800c0b211a54800a3845580066082a4f100009c800808070e50031e48010080006502d57c80020800419043aa8800c08009350862d080480800a21dac4a0806c2dfbc800d208000fb1c3a3c806413917c007a080405d00e248806c7f93f000160807b35000ccc862c082009500014c8058076a7c004e03a5c000e60800239080035f00e68d004010914c00260801c2b045de880120627140016080d9510001c8802403c630002a4cb42c000e08430150001a0807c08064750005b8800608009e3006bdc804a4452b800040802029001380802408b908001808003290800347004f69007e,
  0x20694000608000f1013d1080500f34100060d3a590026e08000d302994c801e0800b290049c880020c4b7c001203a5d000c0080240500769080289a0d4000240801d7d0ca2d8800c1dbc2000080e0fb0003a0c9dbc000203ebe8001c55fc20005c0800fd100f2088096080007f070a44808a0812cf10007e8806a080010100dbfc804e08002690986b88006080075500789c805c02303c0016214038010a080153d05df948138080051501183c810c206a5400fc07c77c024808000890a7b9481b4080390100074480300800cbb00ab2480380804bdd02177c80ba084a071000118806c086196700022081c8051290005401cad8000c0442f000040e6b3800320801c090dc624800a0841b0002c08010b100848880a003fca8000c04ea2000360800bb90326dc80420800017080010f0a857103f005d4b0003e410e4c000402ab940024,
  0x8008f906a6e0804e029afc003208001155a2ce080169a9efc001408051250005bc80960833b5900062080a60800cb91e6d74800e0808e8d00029880c60814435002c1480120629a801207f17e8001e02956400ba041ae806f00802d8907992880280572880002177634003a0800a490890d0802a080023300ffcc808a1911a8000e0802b33008684800420532c001808008cb0029c4801e08d1c8001404e9b0000a20142c00060d86f0007808009e30890408024082890d0000a8801a0489f4004608005b30a97b8800c0534600006080f2bd0003e480b4ad28b40126080090725ede0808c08af2800480803d0d0086088036215ddc00420816f39002888801008022730520f880320808d79011d1480e80800e5d0278f4806608ca18005008000b3053e7880220800d1f004554812e22a308000402c3a000329f4acc00120800fbb00107885ce,
  0x806dc300115080061253cc00040440dc001a08001670369e8801c08038d7000bd082ac2a139800020802f6f002ac480420867c6f0000508106080032902eac4800c6eb014002408028510007bc80f208061090011e08016080014b0d0cbc817a080247f0027c08288080004308003710847b101e008049e1004470802608062db0005cc80460807db7000f188006080082303402c800e08008718583d0800c04823800180e1068001808006b905918880487e7958002ab04b8c002a7c0540000408355550005b88038080143b0016d88024397600001e6eb52c007c1f5864004a08093f7004c58801e049294002e080122b06ff60817608df4a50000448028085503d000054800201e46000ac08008f57773a88060a45c3805be44151c01440b13cc00067aad08000e02702c004e08000610561808052939bac00020273e80024039490009a0815fa3002664801e,
  0x80015d08004c100a785009a0894e5f000030801208016d301e384801408034810023b480640800089033fcc80500805d9500418c800a082b1a5000ca8806808004552be0b880060812e0b00049c80460805111001c20802a08007cf1a3d24805a03178800bc0867e0000a08098a70093e480b413caf401520809815008f008268090810007208001f308002f502057500983ed62c000c080e74700039480966dd7980028020c2802120802a5f0aec3481ec35167c00cc08116ab002654812c02ed84002402a2a40028021f540038080296f00085c802215321000120802c6908add4806c080c8d500012c8012890e5000ae080010f11463c801e08007b503c0188048061ab8007208ccf4015e080cbb30001a8817208a98400060800e59001e488072080038f03126c80020802ff50043308066081a0b90003a4807e2d1cb803b20800107080058100ec1d00060802419000d98803e01b064003ac50328002c,
  0x134c7c001402b604001805a4840028cbe4c400061bbd6000aa0663ac00520800329005988803e39905c001040893c003ea69eb000ca1e1fd4004e08005d56e4ba080324f40d400820592680374028f9002380804b650011a08084b111b80006726fb400260800b519ae40080245f83a8000608004d502849c824c080dae700458c80660806f53017cc8801e1617dc000411d8f4006c0803b1b0604a4808454b904007e080727f015b588054050580000651c354001405576c00520800745002808805601a6cc000a0823ec30010988038036688002e0cc54c0008080021d080035b00b7ed016e0da8d0040608000f10ea7ec802408008bd008b7480188f9bbc0026853960000a080b26900129c804e280b900054080010708004a303dbd900e40800b47258cc08062040f9c009071476402ac,
  0xe766c000c080096b01a8148062a11418008263575402be70a7180038375238000469beb0005c08014d5033958800a082f2c004a08002390ed190802a1d46ec003c08041f301276480b405dd7c00fa0800049080006128bf19009608003ad00b4b4800e080011900d24080540803379071fa8813008009232e288880ec0800d2b004be08268080194500db90808c080a8fd0005a88010080103d091c088032cff904000a0808ce90001e080300800751027780816e09ab52f00000c80241ad3e400020ef618002802efc800081ef3e8001855c2b8007c0801f1b11a1b080ec0803c0101b89880220ad31c002c080470f000a048006053d70006604b71c034c08047dd000f5484d62146400046063f3c0008080009708d9dc8036080038f00a0b8805e08000a7018c0c8006080d34b000390801209caf5d00000c801e08037df02ca908008080006d0800305055f0100360237f40040,
  0x38dd0000160abc13300000c80b001edfc00120801b9d0028308018080322905a8e0804c080062b04b468802c081603d000110806008003710070f0805439fe38001c0f02d0001434bb3800721a6644006011b444000406d1f4001408009e38ec64c8012096689100001080120462bc005e080006d03b19080e008002091116508010a4ccd0009c080c1db001d88826c0805d4100b0e0805e08568f7000054803c08020290073bc80a402657c0132c7ea4002d00828efd000160804c0800b510064c88026221984005a080663b023e1880540bbe20003008013f303638080160e996400126575700012080050b0ba954806008004ff0925ec806e0850c690001d0800a0802db3002934800e1802c00010080048103ed60809c080d1d7002f588086082e7950000ec83ca141ee8006c048330001e0ab572700000c805a080a3af000180801408003730049d8800a45bb5c0030,
  0x8024cd053d54803005084400601f920c000e08055e70032f880461b9ec40006080283f006a208194056e1800a608058a90009fc801a081d1c1000118801e0808c6f0001f4801c0bc1b4001801f944001e03cbe8006207c1b4000c0800c2f8fddb480c6080033d0d985080b48da83800780800233510dd88316080006508001e70f1dc500200800e6b0192c480ac0243fc02e2080181300f21080320800b2d002734805a675ba8015a07bbf4000c053bec0030080093500663c80360806b5900f42080120863a6d0000b480323d10a8000c4b8140003a08018d1021354805a0801c19003a98806e856934006408038c5002184802608001914ae618807e0814bb10006748010080095500344480500804219002594801208077410008c8801026d73800502b5268004c0800bcb00609081bc66ad58062a583e5401c208003051411208002080017b00b17c800a03fc480044,
  0x95ec8005008539e1000088802401d5f0001c08020770023b8800602c154005a08001190800871012739007808000e314fb08813a0ca6e4006c08001d315eb7c800c0651ec00461eeb3800060846f9300035480020939c0900002880120b856402d40abc47700000c81f4024a3402b02ac81c017408009437b1ecc803808525f50000ac8046080f5b7000f90801a2459d4001c0802719000a7480140884ee700005c802e0c54c00020083f93d0005008016172344006e47e2b8003a1f2444006c080325902c07c803c0800f7f00438c8018080653f0043ec8002081c09f000200804016668000020f9484004e08050b701f76080c00803ee1003f2080fa04392c00c22857b8004e066194010208c5ea30000288070080491900451884ee04640c008a082b549000148801e080007f372914802e84b460000c236fb8007803cd98004e019eb40084,
  0x802dc500b404800c25dd7c008801edd4028e0802b55018d6884c86e4828000c01f2c0000c08004ff009d98800c2d2eb000145d6f68014a064aec00e4080d597000364801e27337001200820f93000190801c412d580038239d68000a08ee4e7000024800e08003c70063588036a43e3c001002baf4002a08003a99238f8804a05a82c00060800a570016a8805ea99d4c00561d9750002a08004e10160f4803a3a3ba8003c3e1ed0002a080033705d384801ab5bea800100801e890944e880080800209080043f01db59007608020ed001194813a0805723012ab8807e06b83c00b402dd8400c038d97c00ca9ce580004e0e1c9c02a8080af2b00016c8118080005903576c821823950c000a02496001be080035b07333c80403bc31c003608001c98a0798800632fa6c000608003fb032ca0804208002f90974dc8012,
  0x92c98c000a08001f703c948806e080089b013f54800608004b10436c0800c0801c810055e88034056640004a94ff0400660800859002da0800a0dc104004e0801d2300f930804275c53400180c405c0098166a5c0030081e9c000a08056ff0277c8805604abfc00281faa2400606d07f4003e01a8a000664e6df4004c0822433000474807a066e0804bc01a93005440802ce301e4c8803c080ab11001650802a01aa3c00368680500002080023300a154802a1374b8002a0804021000efc80102fcb8c001e1d3148000203c0ec00120801b230d76e08064080002b07a9b880149808f0001e2674240016080134f0bc2388030230b68003608449f9000114800866878c0148080364d00623480620915e800245c2fd0005a080538f02fa5c804208001c905886880b81068180090080006d06cfd8800e,
  0x1683b8013e8fa8e400c6bdd2b001300800df30192f081d408005ab0079f880980f4738001008000ef020f588012058cbc007804e2c4000e060db80006080968f00136c802e08029c300612080aa276e6c002e0817f4b0000f080320800bcb03a1248456163960000adc116c00501e90c4000a08010c1326568803c08000950ac26080120cda1c000e0800be104096080a61e207c00c23ee5b00372086fe4d000034803004e5240066071e40001c1337b800420a029c005669b968001c4acbe0000c0800065080010fbaa8a90024080e8bd000b40802a080de6d0035f4807a085b1c3000088807ec4b47c00040800f5900294c80ba0800527041a00813808008e15faab082e208005093e324480141737d4001c0825469000084803212eca8001e0f33d400244edab401540d8804034e08004250038408068283d50005a,
  0x80033502298c806808035b70036bc80221e435000328e2a940052083e1a900037880181309f8000608000495db6c4801a0801afb0021988018a8ba98007e080004708002090847250034044db400240a2cb40014183f74000603c1a800880800bdd010d888008d5c778002408003f1005b0080600260c0008208032f300198c808c083c9f500017c80040840b3d00011480623ef798013c047b2000420803455015e7c80a401f3e400d20806c67003970818c06ae98027c080071335a02081980c2a70012c08012cd0043d8802209b52c0024080c9370025a48002080155f0030e8801e04b6f40034083e5ff00015c800609dade1000018800c0801e0100348080e408008535d48a8803608008bd00f7a480240852e2300026480485dd3740012302970002c0800be900423880a008005110378d8816808002810a7a78806008002410f1ea8803e08779b70000dc80a0081ad050000b4804a,
  0x6e54cc00180c92e050000048130082d61100050481042013ac01c011ee3c001208001c10afb48803c08022bd001f80802a01f7ac003650e4400054106908002a03933c006e081e38b0001b88016080016108001b7024835000861669c00d208005cf004a3880120c4439700000480e2080058f0077a0800e08156470002a480c02d0adc001c0804627001fd480380804b8502642c801c0805213028aac80920803b9b000e8080bea510ec02b20601e0000e08014b114cdac809408001c95d0a5c83000d3c74019e08fb179000060804e0aafdc0066080a1c300643880080820f050002a8805e086bd400320801471003218803009c818000646a024000c1939e400781e6cac00220271b0001455988800cc0807ced0003d08054080230b002d388012d8b7ec00e406ab2c006408048e50005ac8084080016700efc48048081857d0000fc875e06c320002e,
  0x81304b00408c8014280f2400300800eb71fa65c801e0800b11003bc08048080014b20be108010080025f011490800c2ec008014c08118c90011e0805802fd3000440822ca5000a2884fe0806601000a6c809a0802329014748804404a83000660804f25000fec800c0c7724003c0f5d4c00400802bcd0c9684801a08018d70050e081c85e01f0001208ba505000044800433474c006cab9c6c00c00800e3b0013a480064d6dc0000c08023ad003d68801208007cf98979c805408009a900381c8066047190005665c32c008a160970002204e6cc05962fc3600048080be8b006c1080460801df509dd948054080f4210006e4800e0802831019d00803a080018514ff6480080800e2f01d15c8016b70930004e085c74002a0801bd10d5de081e20bcb0c000c01a42c0004080003d122664802083d574008217f4a80194071710015c080283f0198088192,
  0xd64e980002080877f00062c803a080004922bd8080020c24ac002a0801aa7005d28800a06bcdc001e0854f350001f8802a0805c77000444807208038cf000ba08018080017b04aa3080440800a39aab108803008008ef1dc6988016092c34003c080014b010eb480120f05400006080074f52278c8024080045d01aff4806e0800e7d002b7080f0378250003a46aa6c003820ab3c006022c75c0198499a3c0034080a3210015cc80123884100006095a40300000c808a17a63000240803f91005a48808c0294d0007c080ce470001c8801a0800bb700200c802a080021d02fb7080d217d7ac0030057ed401fe08014d500629083a205cd1c000c0b82f400640801327009ccc800e66b6f000940433380006100003b925884800608000fb1020f080120802f2703b0ac80a8765ffc006c080075700d55480cc3e2494003e080335f03b4b0806c229d0800ca,
  0xc5c4800240819edf00011080100800397008610803e75223c00960800cbb004be880640802a970a0440806e6c37b400884fa6f4007a08002ab009560802a08023450028f4800a25db9800080800313010748801e58de3c02c4c7394c03e20264600204080150b002088802408001af028b30802c0836cad0002d8804651d71c0048239de40020081aeb50005a4800a0803f59043578804e36ee44002a08050770010c88014084406f000170804801e9e00046080281f000c9c8080080143b0026ec8042145070000c1c6ee800660802e010009a4800a08021dd026ad8806c0803c6b002940802c080020b1bc5c8801c08025e100399080200801645001210801808006d3700cc083420811507002b04820a259aa8046836da68006c0d430000960a21ac001e170188002816d98800322bea6c000a1d74500018083270b000060803c6390180018,
  0x802501015720800e7f4684001c08023a703bd0c802a08001e70231d8803008fca1f000018803c1777e0006c028ed8004a08293e9000224802e068088000c0803d43011040806e1058a400880813c8700375c80b4080089f28320c803c08013df02d774801e28b678008c17a560000c05840800220909b40062080082700440080d81165f0003c05535800161129d4001408002092312fc80482b883c001c08012fd01b5948054080026b019224800603955800080827f91000c98801e091521d00004c809608001cd347ff0809a0800bb700a68c823c08001cf1582b4804c0d6b3c00200800713116314801602aea000140800bcf068048801c2c5c800012d7abf4023c0883f3500007c80fa0800377cb1f308002d7a4fc002e8f6b50001e7ee8d4001e0846aad00016881d40801c13034c50815608004eb1789148072045ea000540809ba10022088050,
  0x14e7b000d61f08fc00449689bc0004080015b021e7c802424912c00860802dc70009e080221408bc0066080a70f004dd0806e09ffec002254f4b00054080207d026238803c3d46100024080ca3900682880540802c590418e08002083356b0002e4804e034480000a35a204002a021b88004a06955c01541a678400180337ec0072727c68036e0800a1f023924816c4acd3c01d6080089f1d16f8800a07950c00120801d0910d8b0803008004a940353080b630b23400160572b8006c08001df009ea08048080ef1b000cf08092080051b8d68b4807620a840000c0599e8006808007550140a8801208001677ff354809c080010f011e9c8066080003d09db7080a82990200028080cf07007230804a082bff300007c80283a890c0056b35480001008038350365a081b813f85004d2433fbc008c08009490120a480ca,
  0x14f694004a0a850800ae029df400ba079c88005e08029ab0011f4808a0800b4703b718800e1d3da400300815fd300011c81180840c3700036c8048080004304773c804e081cc7b000420808408002932d54a881fa07970c04260e08280052086ec0b00008480683cb04400c408003ad02f5ec800e932500001e080465d00202c8046080405d015ee880420fa2240042d103d000140800b650026988018061958001c080009d074160804e08005d104581c80120804fd90008a080322bef8c000a943278002008000b54f9c2880b808003d103fbe880ae08010f3016e3c80e0080294706334c804e080062b002800808a0c28f95000004800a080041b0d9d58801e34f0740024081745500033c8006080c037007e188018312ee800301fad18004804f3c800c20800de514b5d4819e56f61803cc08937a90000b0815c080169f005d3880b20805a77008c64803e08000fb08e1c88024,
  0xcf6b18003c81b260001c080049d2f87588020383578002e08001af0db744801442e5ac005a371470000c080018502bb8880a2181e3400be08002cf00cb28814a08747eb00008482ea913690038a080025f09488c810808003370057ac8064080c85300051c80960800283054018802a046d3400501415a4005a7f0670001e080883d00885480220801c1902b7108006080120d0058d4801403ada40066a389b00030080002f080003d08f4d1005a1a9dac0028080083301764c802608ca40002e08018b908cbd4801e080026b06dba8802c0801b3700ca9080de25f1d4003a04ba2000480804bf7001770801208003fd00a0d4806877a37c001201b418031008032590054188060081173b00034881bc080142f01aa60809c0800d8700c55881b80800455bf5018806c0801ebb000ee080ac08002d7080037300bbf9002c494e7000223a6374003e08002bd00b770801608000f101329c800c,
  0x80014b020e2880281f31e8001e0801b9d014784800204a078002208067bd0070a4802a2d2ee00078080001708000530b9191001e08003b905dda48012080d03d0002108002080060dc1366c800c67b88c003c08029f3008e4c80120888a210000c883e2082160700014481fa080a97f00032081804c21a0009c08052b1037d9882102e4f180034080016702dd20802acbe44c000c08051710061a4803805c15c003a080958f006e10802a0818fc100021c801208000e308001e70edd09001e02fcac0024086c1810000e480080d3394001c080008908001b10787bd0020081f6a50001c48024bb1e3c00520802e2500fd208054080c27700751880720801ad500084c802c2473fc000c081a42b000314803008002e702509c85820800233030740800a080138b316a4c802a08445690004c8801e08013ed00885c802402583c00200c542f1000004804c080326f03cc0c803c084ba2500006c803c0aa063d00000c80d80c0654001a08002b3014d988048,
  0x8001193af4a080320deb740030278fa4002408044f9002c0c803401feb4003604ae80008c08036b900bac8807e01da7401260a28e0015031178000ae2e707400881ffe3c003c0806343026b74801e02e8600002985474001e0800049066460800c0820411000508807e084c72900008c800a08370b50000788020019da8003a01c944006c09f798100000c803c080006d025344801a0800151024dc080100c0120009e15ed7c037e03401801140f4e4000220801d410033e4804e08019db0320a0800c08011ab130ed88012c6ff84006e08002ef1af01880ee080029500ad94804203160800d8080017b31c60880800800f1700518880420805d13002eb4803a08477e90002408060080363703678080aa080e611000c8c808e0baf90000c0fd3c801c80803401000a38810a0800071031b0480d80af8d4009402ffdc00422b6ba800f8,
  0x96f37c002e0945a2f000030800844bc60001c080259d001c98804e15a0ec0174153984059a08000efa53ff0801808025f9058440803e0800e350010cc8022a27f80002c039d88003c241eb0002808002ab040b608020080062f0068608016080022d00e214807a080016f017600806a084377700003c807208006110186d881f40936a0005e025494000211242000221ea6d4000808a22400c608010b117264080401041c00018080065b007590803e0801e4d0051f4812412fd74018838729c00c6080038f099010807808010910796c080060803d3300232c820404f724014a0561880024036fb0003a08001df012edc801e080049d08be608066080780700021c803e08031730015f8803c04fc6000105b1f4000c0080a4cb001a4080a808011a703c750807e080038f00acec807e0803e77005f28803c08001c1a37a00807208005fb0569348108080058f22526482d6,
  0x1ad7b800181bdda800280803aa500a4e8802c0848b330003808046c18f24001408050e302345c8196080509f0256e080861120f402c80802221002e2c837a082e2dd0004108022080e639005d24801a080732b0020f8809a0800da301b1bc800603c3480018ae061800a8089b215000018801e0801a4d02375480c008007e105ce8c802609a5463000010803c9dc3d8003c080795d005a2080b490ca580010adb96800020800577015d24806608003970088e880885384e80060080079f186c18802c0f5ba0000a0800be910e5f4805a0801aa7001e48807e48320400e089aba4005408009a300181481840800779002c4c802c08055970003ec804001a9ac00325f8310002a080016708002b302056d001e3354a0007029268000320ae98c008a08001016fa2e8822008013570039788024034f80001e7355dc00660815a4300229880382052e800100800a7b004728800e,
  0x13133c008e080be27000fc0802c0697d8000c080332508e0d080121e7c8400c009928c000c197dac00061e99b800a00801091002e38810a3c66dc005ecbf20801920822cfd00021c80962e5d38031808075070073388062080001f0b55f4806c8803640234081cdf30000ec800a08003ad08ac6080420a104c000e10bac0000c06daf8001808005adaa4e78802208338b900018c805a26f4000026080a1ad001cfc80962dcb4800700810b95000978804e06b01c0176080247f001b2080040800ce311cf588014aa969000f414ad3800baca4244002a08011c34a04c0826c08000a709c838803401d700000c080486d001938802c080313905b8d0802e080071340feb4805005d80c030c080c29f0070cc8198db7f0c000a080465d013f98803c0801d711572c080600802b3306150080480800b8d00465080480cc660003208004c701547c8012,
  0x2641c0046549d6801200a843800c0080011500f61880f87c3138060a020f6400449b3374003a080020b014e38801e0471e4003e08004e106c7108010080295d003bd0800e0800a81c507ac80de26f25800426417340018080038b013c4c80360801ead0013e880360bbd0c0006608620007c0843307000048800206ad0c007c0800e5900e28c808607d720004e9a23ec0028056004001e049f980018836bf800260800fd1001f1c80f60492b0002205db9400f808013450634fc803c0800e4b244fb480a81b08bc00100e555400c602ea2801a408008c3266160806c085774b000078824c03c6f000ae1d231401be05cca8000637993c00180804fcf010cb480340301ec00c608024cb01e648809c0802a650046b080dacd55240010087788d00009c8068060b9c004c08130af002f34802c,
  0xbe7eac004e08001f300bf68817e0c6ef40026080017b01aef0800a08035e7071c64844a515268004ac9824c00661ebdb800580800d2d0028088038094e68008e0806cc700bf7c800e161d7000580b2440000c12391800c607f9bc0014080359b001a448046691d28013201c074001e0802ce1000978801e0800b8d0027b480140238f400180c85fc001208606550000508106360b4c016a037270014465477801ce08002591537cc83c435727c000e050e58004c439ad00024080010f080021d00e8f9001e08029bf003e1c8012019d58003808001397c37a8801280873c000a08000430cde008074cefb18002a0810b5f0006f4801205b2a000220aca3400120800335017688804a0801b3b001c1c80060800d010124a880dc0800823535b6080260800cfb002e9c80820800b03001f5080de0800fa700675c804406301c000c,
  0x7d5b40004068d0c00360801307003d20801a0634640012080568f00248880280883fd5000048803c0800455193c80806c0311280048287c28002605d03400e40901b0100001c800c080610f0008fc8022a7e1b8001e02181c0030080022d271c5c801e08002692423d0803c03b0b8008c08000c5080023908e041008a02c98404e6080055100736083423b7934002805de34000e08000ef0c6770801608011830556d48072082920000c0800e1d0014288018019db8003c08070630004208024080134f000d98807808008210ab4c880141fa2c000520d9bcc00b60800623006250803a0800eed011f4c803e08813af000040800403ff180068c8fa68004c083490009008026f50012f0800c036198004435567000100800745cd49d0800e08000b5080015b0203ed000a020640006208003a903de8c80220dc3f8007208002cf08efd480f608008cb3bd07880da,
  0x80022d00950880040815871000cf0800e0804cf300806c802a080a64b0006808100054d80006608002f52dd98c830220b13000ac4e9d38013e092b7401fe08011c50064e080de080035f019734803c198f6c0018047c1c00ec22c0c4005a1387d0008a32de0c003a080026b08ec38805402ed40001e733e3c001808008f5006834802a08003594dd000802021c7400006080da090001c480540491bc000c081dc6f00037c803c03939400060800eed00c490802808006fb3b9520801408064f9007a08801c0741c00066861a14002608bbe8001e1493cc002a0800ed1002dc8800408044c901a5b080cc08027e30020888002080016f07f954803c080f1d5000f14804e0879ca9000020812c07337801a4080cd810007c086f044cea0001c08264f10000a8801e116904007402861c0016080004f080009d09094900d29b157c003e1508c80012,
  0x80044312b940802011c20000640801a4d00f4688014080122b00179080ae1425040078080032b0609f4806aa114b000cc0af038000e8b4dd40030130bdc000c082466b00014c809c08034ff004a54814a088e861000038854008003551a64f8800606bce40006080673700fca08064080ab01000738801a0800427034724802208004c148b2e080066ddcc400ae08015bb1b1f388060019a28001e080031304a4fc801808497090002dc803650f8e000180800be112a8f08044080509301d588807897e02800f40800acf017fd0807e496efc00540815d49002064806c0802f110073d480120703500032085231b000064802808100ab0008ac804aaa30a800760a539c00300803a670182f48012080118000e0bc028d000004800c2711240010080e56700378c803c08039cd003714808a08675770000488048573708002008000d304b23880165d761400300394d40002,
  0x8007559d23fc8012045240004408009fd006538802809e9e8003c08014b101abb0802408084a900088880121b6dbc00320401e0000633c58c000c4a6974001208111b30006e880401333f8006c485580001208054530002f480740c568c0076080dd8003e1699f4000a891738008a6981e400b008002dd0379ac801e0812653001fe88034080003d08000a31caca100020800b8d13fdb480060837c4b0000b0802a0800f6b003afc806408038530086c4808a08022910019e0802a0808f2300030c803e0804bf1007bb0818634366401de01bdc80138758388058e080088300b6c4802c5fde3c000c100002952bf3480522b1b68003271a694002e0800fa7063138801808019790011e8803c080ee7b00120080320800a8500ab1c808a0800463003778806c2402500022080183b25107c80143017b40006080079d0238d8800cc3f82000580800aab0021908018,
  0x8885cd0000d8804a43306c01180802e93052aac835a0804115043e9080022acff4007604812000147fc768002208951cb000024801436da24000a0800b99004c08800e0c2c3bf000004804c080036d08003b901dd9d0008188e340028db99240006081013b0010c88060080457d002178805a0d34c4001a36e890024c2a7d18043e080adf500235c804e08005111c0f0082c46b429800040520b0004e08255f10001748012080064734c0b0804a01e6dc002e08042230003c08018885870001208b6f8d00009c80142df3a400940826f8f0000b4801411c4d4001c034dac004808002a548ed248032098fa800160800115080016f00e58d004e18000050800047979801002001de40000a3c1434002a08003e50176b88006080041b05be3c800808003292e8b6c804218df88024c080891b000a60833c08035a1000b68829420e18000221bb604006008012cd2f5b84800c,
  0x455ac4000c0806c29008d4480e80a410c00c6080016f0103e08012080042700729c803008c3c1100008480b0471124004003b70c025e079f80011408002d73009a88002080188f0372c480060a86fed000008800a80904c000c0808ee70001a4806808000e501a95480060854c97000140805a080892700026c806421d914022e023cb8021e080008b3d2aac807208000ad05ccf8801208005990386848084080dbaf0002ec80360800c910016f0800a080ab7300200480904a2c8c0092336568002436b650000408000f10101e8800c08136270004b0817c05d2c80156081c2a30016cc81960323a0005c1d86e800300320f800220a164c005c14e0e4000a313128007208247c0006080ffa9000408805608019790d36e48340082b6db000114805008002dd080040f01464500340a67c4000e08005d1030b08802e08009eb07bb948096022ad0001e08008ad00366c8036,
  0x8125db0000d48010023acc00360802e010006c08048080028100acb0802408043eb0025f8800c080042719cef080320801b83000a0c80461475a0006e13b704002e08014b700a5a880ae14520c000614ed40001a1527340060080679100071c803001fde400780db46c000a1bdc980002080a6ab000ab4803a080105107f3b0804203996c00a8088dac027608003df00867083e6087fbd300008c807008011fb000f6c806e080c3d1000a588016156b64000805d31c00100814e5d00336c82ea080009d0179d880223c79740002080a3a9000f508076100003d323b14800c080425502da8c8018586e54000e080cedd0009a08006080d757003e2c80b2080189d01bed08038049000000c080194900ca588084031ea0003019d9800036c6d2c4001c080ab0d00086480e453dedc008a61d700004a33d8d40060082af9700016c82be0340d0010e,
  0x80568f005a8480382f06fc005e080187f0143b880120a03bc00060800bc324a4b8800659f8a4005a07d2980008257f48003a080055108006490067d500140801231006cac81bac5ae28018c080428900fed0815e0800af33caf6c80723cebd0010c08005e70d64e880b625aa2c02d0335c44002802217c0002d253a8000a08514bb0000cc814ac8c9d000ba080020921447c804803afa400f02d09e4002691a3c0002204224c000804f5bc0048652b44005e0800b1b0028e0807408003fd01a878801e08003cb0edab48204063e5c0028085e5850001a480260800dab00342880a0097cf8000208080c90001cc801c0800755004e5480540807f6300af448008046dfc0012b14e8000600818569001dc08028120270001e0801b9d04782c80420800517aea0b08032025f6c000a08000df01e8e887dc072280002a081b15b000a6c8030,
  0x1f4a000260800925104eb480600800ec30316048036081192f003bf88024d48e2000181b30b0005e07d7b4002003aeac0024081aad300058c802a7ecaa8001c03c960000e0804ea1000ca480180800a5700524c8040080015108004e1018625005a08253f3000060801a98da8400600800a3d01d7dc801206bf18000c06f1f00078080048b00d7c080a6080135d03ca14809036a05c030c3663b40086080b0e1004eb080060800a1300a9fc800608019ab036cb8800c08007ed60cf80801203f7b4001e08027b908aca0805a080161b000ba48028485724001215d008003c02cb80005611fd940024090c04048008002090853dc806c295234002208000ad02b83080122fde64004e0800251070530800c319698006e099b7ff00001c801003ae3c005c080016100bcfc8034080325d00df4480746f99a4004608000df013008803c06c5d00006,
  0x80023323b224808408002810631748092027c6800d2080050306c19c80120800151011c0080a60807a2d0002c4806204efd0003042d97000042be798001808016d9000a08801e080015b03399c801a02def80094894840001e02ea3400240802b6f0083948060228cb4003c0806d9900045c804e3e62f80026080ec69006d4c8190080014b01953c8354080288100197480e6056318001001ce7800c80800dd50038f880180f021800ba0802e1f00920c806a08e27bd000060816e6cfbc401b6032808001455931000600f841000287646a0005608003a902650c80180802ff50007cc800608015430a82c8803c081019f00028080041eb9e8001e04592400326e75d8003608011ef00452c800a496518000c080006b4e69c0800e0802197004594804e08013f9003d2880a00805d47003dc8829a5f5ac4047a0800eef0e5b60821008001077b9f008030,
  0x801b6b0035cc803008004a90123f481bc0803d9104c21c80dc09880f90000248012080107b198e2880300844cb700007880085a6ef8005a4ba904000c03a1ec0120080cd9f003f2c803c0804219002b9c803c080647500031c802e02f910004a087f3c900001c80102aa2e4000e08000831206a080900831b61000200860008060000109487e0000603cd5c00260800061080009d02d41900040806bff001080800608005cf080060d005005002408038dd03f9fc803008000835ebe34800c08ee37f0000548080117dac001e0801529002348825602e3ec006223a36800480801d35026b88801c0351c0001803357000120e0b8c00020801bbf0022b8800ab0e19400bc0800a9f001fcc82100800a6f00598c826408025cd023fb48030085609300002c8028080041937848c800c1b2de4000e08008bd2184b08154080017b06e1a8808a0800f7f002a0c8024080860f0059dc800e0802a13002e108066082e6b10000c48058,
  0x29d9cc007e6230b8001e080050bd429d4802008000e3063bcc802e080d21f003720806e08008c300e9a4800c0800fa7005ec48016082204500024080240806785019c98800608022910486b480180df4f400960811fa500075081260800de7103aac85160303a8014a0800067025bb48062087c261000040803008033cb00e06080be080122308396480d449fa44008813f4c4007a08006d322d468801e0802965061c9c800c1104c4000c080226709f1ac80060800757c4cac0804608505f90000b4804a1894a0001c08000fb0d3fc88008080010f0800115027b79003c08000c5087be08054be491801780800083102228803208000e5238e94800a703d70000c080857b00082880500800eef009728801c080033b4cc020855206c6b4005c55befc001008007f700c684800e08011d1001618806092b7d800300806e15004108809a294e0400240800dfd00ad6480060800239b936a0801812b2b00050024f500072,
  0x804f81000570801402cbb8002a0822741001034802805ae1c00b40e71a4001e08001b10da1c0801a08b590d00008c809a08013eb008bc8803008004fd0b9748804e0802803088e3c806e38b58000281f2ed000320803ba7033d4c805a26982800644f1af0001e080006108001f7044cdd00122519700014296f380016080035506714c801e08003f100ee20826c052a08048c10715000062d017c0022038fa0005a0809b5900036c8060366dd40030081d2d900009c800c054204005408002870518048018080a85500429c800c080013700eb8c806203a28000040801bef139248805608070870003bc805e08000ad6b4570800608b77a300006c8036055e78005a0305dc001404b3f401ce345320000a0332f4002c1f2c1c0010080a47500075c802c01d804000a0800373d88388801a080224f053a64802e7cb7080066080531d010c44800c,
  0x92f4f900000c801208001679bc850804a080e56d000ae4801008018df000a14804e08009d90024c0803e08013af0017fc80401000a61001d34801a0800053080016f3aceb100a208001eb0082f48084080cad9002254803005a8cc00be0977f8500001880ec059170013608297050002ac871c0468040028056ebc000e0800223037180800602008c00160800607008fe88050080914f0025a8801808035330073a8801008005090796f88062074794009a080157d013b60806207768c00220804243000cd880260810421003f048052080224b00259880aa33f2140040080b82b000a2c802c0801e8902395c802a0801655001f88802e7d1e6400f808010215ca8fc80160802c57000a50809e0800b9300fe14816c08007cf0095f4801425371400306a36640046081cdad0019c8808679b46c05ee08190d300106080100df740005a17d8f40006080013301728080361ac6940020c69db4002a080006d08000b38780810028,
  0x4eea90003825c7c0007e080103f025bd48046180001d086f88802a0924631000024808a080021d02da50800c08004810802f8804210b9e4000612a308005a080314502640c8042080009766d7d0805a08008f50e559c808608b25001c80800071059f6081cc0808cc5008958817c5e8cb0008419ded802f402fb600024080041900ffb8802808001a5067e7880300800a670025c8802608025f7000dac80544c493c00060800b51bb61d88016081213f0000fc801e0802135037bc08008078370003420287800440801da7007e40801c0b2c38001e55247400901a76e40084085d98b00011480800800da30d4254806a0800137504f3080480800f29001a4081e80828ad1000e5081560804fa5001f54801cd11eac00d804961400060b793000720832e810002dc8042082604b000348802c081cbcd000170825e1f1f4401b6080017b6b0ca8806a036834001e0682080012,
  0xa3e398000408112a9002c70802a0800ac1149d6c80020805e310019a880d208075b500bd5c8196046608009208079cf0008ec800608051790012e8801e40359400280802395000924830e08085a300035081c03d9230011a080026906257480300807c8100030c80a805f7540086989d20006ab61b7c003c08003b91ff3a480560804045002c1880423527e4007c095bcb100002480bc0830e270000a4801c08000650b384480020412d8001c08041930003c0804a08030bf0158848024080283100323c807cda583c001e08a9d33000030801a0197e4007c080136936ab8480060800f071a8f38800e8a3e0c00240800d1347da24820a053f0005a00802b690082c080de0884a1500001c803a0802735011d90801208000c102f72480b40800a1300585c80085385dc004608237d1000138800c0800209116250808c0800fd90186c8801e19ed1c00120ff788007cc1dee0005a15ef1c007e,
  0x10000ef31f0a48012296850003c082757d00034880bc223f400004019a58005608306610000a480f00800f2510316c81800811bc30021c480120e5ee800161a534400320800d0f28b088801c08000fb080035b026ac10054080cae50005b880120547ec000212ce30001e378074002418338c00640805d1901a0f4806208005658ccf2080e808150e30004b0800e02608c000a0828d8d0000608006080298700756c81080a854c0030080173305f5d4805c08005db10eb148042080014b1efc0880f40e724000c60800595577644818e08001c900c1e880f408feb00012083e45f00027c804e080103d03cc3080c00800611080080f0036f103da080ba1700013c808208bb20700001880320804e35001954800a14d540001a080c6850025fc801004c11c006e0800425037910805203f56400320800283006538803a080163d02ced4801408064db000adc801838d9c400b86242f4000e0e66b0000c,
  0x24bee8001c0805dc1002f4080383ddc3000180801069010ba08016080949f0007d4813408231cd0007cc803a0806367004a88802a7817c4004e0800ae540477880c60816abd00027c802c6b9a7400601fb14c002408008bf9c007481a808000df01d97c812208008410203d881e44712a001a608006bb0060148030080615500052c8028081b551000bdc812e0822a6b00006880a804da8800700203e8000e080d1690076548010081f2e50000e48030bbfcd4006609395c1000030800e830b7c0034081ed3f00056480aa5fa5c8011a38cdac002e033858000c0804a5701743080480801df901dd60800c7fee58001e0803373003f6c80780831edd000054801a4a8f5800580800aedc2bf3885420812d610002a4806008001cd00b91480280277a4001408001250a0c9480300cd1cdf00000480100a3d640042154de8002a0e9c3400060800259007488807843477800ea,
  0x8038a703301880840807faf011070801e05d75c001e1371d800fc080004f054de08006080119b048ef480480801a6b12012c806c6c942c005c7e4dcc003a0387c0000c1d4b28006edbe3bc000c08019fd00186480fa0800b9b0053408054080b60900559881e2847b140300080010f395fd48040083c1b1000174807408000c708491c80ac084e7c00840800463080069d003aed004e165210000e0800ffd009cec801c08002bd015f9c83e008181b1000c14806008038e1000a64802208005151279c8804e08000c5080016f047395001e080028300ee80805c30eb88000a0523bc0030080008b08000dfb66ba500020800b150247308004080162500ae78803e1270dc005808371b90002f480480800b039d4f7c8032080008b03e288804606bd3c015801ff94000a080012508001f314dbe9005408005271f7c1080b61e7a4400120808cab0001a08034097f680048080074f00d848804e08008bd018024802006d654002a,
  0x8046f9031764804e080002f04bac88080047cf80052207f9c000e08000d37550d8810c08183a90007b0806208052eb000c1c80e49675c40252bba3600006080022d015904803603b228004e69a30c01ce271f3002460dd5940022381ae0005c08003b907fd78807c08019db03bbb08038080cb6300550080042aca08006008016c3039cd8806c08028810e23e0800208337f1000104801c080052f023034804a02119000280aa1c00030080026b5c7f6080486465f000061000017b1d82480d8080050b011a5480e4029b14009e080723b0045b080b208001f79f6f24816a0805261001bf880cc08005930117408012051b74001c08002690201fc8066080005908000df147049000c76788000367797cc003c02799c009c08346c90003b481760e3c78010e08024d904599483c0305e9c007202d0980046ce310c0062080264b02c308800c021790001c,
  0x11ee78003e27c8cc005a16a1c80028087d0cf000048803c0d4ca0007e9fcc540066080062f01a1a8805c16fea000fc0800751008ff880ba0800c115d677c80163555180110aeb308008ad31e3c008208005150062d0801ac2384c0018901d14019624ccc001d00b46a003e40815af3000a5880105a88f80036148d3400560801e2f0015a080640364680014080157d2dae508004cb80f800360880893000054804408004cf003d048004095a3c0012061c680084080000b288000800608031f7045e3480184b63fc0014b258d4007c0805e490011f482480801a03004ff480421110b00072a7e21c00280871cdb0001bc80080450c400a80d73a4000608007cf004bd081660848b99000084808a08385970002d0800c08001991069f880060800a99010f448006310da0003c080069d044328800e2baa440004,
  0x80003bc0e04080200e4e0000060e95cc007004cbe40012081d7ad000150802c080040702fa68801c5425e0009808026ef0196708136080a0db009ad4809c0804025000ef4807e0800a7b0034b080502977100090080079d17a67080b807aa6001140800b2d73f7b8804808000950a2eb880080800ab50449d8801e10e18400720802335003128802404d8300042080692900031c80d2080021d39ebb8800408199130003008032082c31b00007c8024086cb570000d480ae0800ae529094880f601c67c0366080116f0032c080180c889000340808551000618804e021dbc000c041c1c004a1c82e00058512a90007a4548ec00e208020ed005118822a6250b40036026798002e083a9c90002f480148effcc00120812761000ad0801008003c71236908036c71ebc004e0243d800a20807efb013b848078082e84f000414800c3c45540026080157f001570801c,
  0x804e050004888064056e50026c08017272a2858816008006551162f880e60e1b84003c082317100040c801208073e500497080dc080015b9d276880020801e0700c33480244cfe2c0016c7a100004808002e72cbdd0803e0415fc012a0817b4f000420821008001370bec8080080803335066370807e0304240012084e5000100858dab000090802408037f10020e880360800851002dfc80060800aeda579b080243f06d800ea08095f900dcd48044080ce5100013c805a08065a1015718802a080044900837480e20a8c000288080017b080023309aef100f608013ff00bafc805661fd78005a02cf9c00300ddf2400c0080177700166c813808ae93d00004c80fa0812ae70020a0815262686c00541a4d9c000a08018c703720080600800de71110c08044858f3800640250b0003c5a16c800860807aa100ab4c8046081a1650004e0803e080badd000a4c803c453ac403dc080384100ef34817a,
  0x3a6c1c0096080248500f610804c6be9c800305bced8002c089920001608483dd00015c804e01e4f800028d1834001c0807bd300c21c812208036530059c880ca04a1cc009234c2e00016080018501c8e4857008005e708006070028bd003c080134500492c80602c103c002a1b4ed80012086b2c700003c800e092a38001e0829f4b00005c80300a7a7400121ea7a800720841a61000554807c08008f502d23480600805beb00582c8266080229f0008e08006080927d00eb04800401e0e400140801c73001064807c08002b3054f3c802069c0d4005a080071f243e08805421983000a697eaec00d803a32c005c086b5730000f48006080e8750020f0808404f08800340647a0001a0417f400dc03b4540168080220f0e79cc828e080cfb5000a688044082461d0006408096080671300607c80540a5644007c08054130086ac801808046df012a448026,
  0xd51f0800080ac5580028080013320dbb880b408003e5013380801808035ef0019b0804ac3d98400a2080ce0b000398808e081823300048c812e08017b311560080ee083ea83000054807466d6fc02821cd3d801062a4b9c001e08000c5080010f0e98b100140226a8005208234cd000084801a0800527d4f210800c06456800340811fb3000570800e080455303cdb480345a0a140030a2cedc002419ad3c00320800e6b00356080ae3c9b240190523c2c0302080139f1a01e0837c08000490d8a68800208069c500db5c80303ba5ec003a8dfd500006080189d03edfc803c08006f70320ac802608019a90335c0804808001c91a4850803002d3100178020be0004808245c50000f0802a081bfa700054c80067b7770001a07bac40076bae7f001ac08216b30003e8801c080002b08002390c4d410002080772d003c648028080446f001dc48008080e2ff006e84800a06a4580056,
  0x803f3d000a34804e0800a855968e8803c2f3140002a0a9a6c004c0d4de4004808000a308002e302ae7d038c0817a01001894807801a2c4005ece79000020a0cc40004024c9c00024067b78003208000a308000b30492a504365e2768003c38481000300801ac900195080486a6d400062080058f01087480be081d755001680802616207c0046080005908000bf2b9de9002008032170004d880040801115124b608006080dcf900099c8018080067f0adb44808008072c700a4d480663e83a800a00820cc50012188062a95bbc01b41e52140212032cc801540835a8b0002a0800c08005a79fd00880020812ec50000c4800a0213f00008080263f0149608048045610002823490000140a4bd490000088012080024101f34c8030080078b051ca480d20a96700004080a1ab007b78810a121b4c019e4a385800f00645b8003c3d7300006a0958a40072,
  0x4d904010810b69c00900803325006bf4809882030c02f208002bd00ba7883120560f4004a080890b002e10803c05d3080030080648d000e48804e0288ac002808017b300cabc802a160ed800ec080103f4773208016084f0db00038480680803455000a848064c470040014b89a4400424b77b0001848400000964c04e4001c08039eb000aec80aa084115b000268808a080092512956c80040dffec004212c618000e1b23a4009002effc0016080013910a040804eac7604002c0800c11a26af4821008009890250948580019f5c0042745b48005008029a70036588064492e4000140865561000088803008003a90a5d7880880801609001668800c080114502715080480801b25013e00800c08005772eed088054083ea7f0000c08018524b50000601e144000cdb2e1400260800b9b088f60808808021af027db08042080042714bf2c805c,
  0x25ff800120806c5b00054c801a02d790006008010e70183d082b20800aab015a54804645bbe000447ee0a8009a080040f034ee4806008e711500002480060925fab0000188036080fc61000234814c080269f0dc94c8186080108700d95881a479fb80004004a70000241b1cc80110aca228011408213e3000070800608389c50003f4801c0800329017ae4805c081348100055c801c0804d83000444800caaeb9c014a051a50003c08001eb080026b015b89001408004eb04271080580324c0004e8272ec0134019ea4018608073e7001a5080066df6fc009a0635d0002408003350800347026029001e04170c001e043890008a08004551e180c80600902e1b00002481640800b6500c7ac811469166c000411c334004408001f30111a480100800449033c2480b6080b8c700041080220335640072c8aa680078080317302431880840800f670233708020094d79f00001080b2,
  0x412944002c0803469000494801808004250113848006480190001637c65c00845ae15400781f84ec00fc1bcc0c03560e80d8018c080ee4f000fd080b40806e81001e388114433be000840206c8001c496560002c026e88000a08020b9012f6c808a08022db0031e0800608012710352448050080a09900cab48018073fac00460fb5f800a208001c1043dac8012080134f02c2508012590fc40054080b66f0002f480600800dd30303cc811620a2a800a21c5d0402140a3de1500000c83b60804135025c0080340800ae50112c8800608020690020948018080013d080017500fbad0006080003517e5308030b7c090001e08002090093fc80680289f4000a138f90009e751cdc007cd9914c000e17f180001e3c95d4003c0837bf500010c805e08003c74da450804208020c5001d64803608001c900f420800655b51c00ec0800b990ebd74806a,
  0x80038b0138c0800e0808d71008fb481b402df54002a08106bd002aa8809e0800b1b0e9a4480220808c89004ba8802a08356d700009c801e0803f790016388074080016108002ef00b3b10016041bd400e408005fb030b4c8050b75e6c00fc26e4fc001008029d70477e4800208001332f56c0810602cff40030c6dc5c0176080017f08001e709176900bad962dc001c5f6cc400420800871098b08805608004630240f48480333f1400160800161129de0801408004c1b255f88018080607900a3d880340801c2b0126608018021270002408001eb0aba68802a0814f5d002514800c1a98a4006004fca40048080028106c15c803008000490ea024814c08017b907b0dc81aa044720002208011630011dc800608125cb0004508032080176325d7d4800408003d103575480420f55200048080002f08001f70a3a7100480809ebd00024080c60392c40030139704003e084cf2b0002f880280800773007968800208068110007348070,
  0x243708002adae3a4003c08001b10094ec804a08002770722f880ae01be74003a055578001e08bf8a300003c80261c98d0000c33510803640f62d001b2080741b005d4c803c08082250001c4800c08031670026ec821008004cd003ddc828208001af358358801c08391d3000300804e0959340014091c1c003a08033fd000558802a3f3a2c000c14aa74004e0802d1f00dd408030080afa3000a208020080037700bc2080040800ad9422b6880140800aab004c30809a04863c002a08000c10800119098d79002a0847d9100008480f208014b101ac50815408050350012a880328c21a400ba03a43001e408006df3a1fb880260974d4005821c294020c02e3fc038a0801aab149ec0801e0486d4001e0a74b80018080fe9b003358800408006fd132990801a0806f0d00311c801c0800b6f10236c807e081c277000dc8804808000f1131f28800c4161000006081e8b9000c3c805a,
  0x80001f9cfb7880c60801a870963ac81a2080035f4f8e28814c0802ec100e15080720802c69001604807c02cafc00020811a25000370800a1e990c002002152c0012083b093000208806c32c360002e08028f7002f7c80620805b25014800804c0804c2101de08801e080052f00771c80bacf84a80014651b3002a48a8b0800b4402ea000e002b8a0001c245808002408108ad000120803801997000040801aad000fd881b80adce35000008803c0806d730089c0800c020468005a080018503cc948064080050907fc748080b723ec02fe08ba57d00009080aa7726b4003a080048b07fae880484336c80038047338016c03339000440be3780088b92e780002080486b00a99c808e08013af0c3318802a7ede24026698a1b8001e0800c6d676514804808b08f9000014801c0360fc003803455c0072144820005e0800d21623934801e,
  0x8002e76160a482242a4cfc001608000e50169f880b00a1a080018080024b092d9880d208024050006ac80760829503000528806c4f437001fa30e1940042080352d006a188004081294300045080242c64d8001e08011ab2e95b48012193428000208015cd0a975480660aba885000008803c080005908000c1083b010042033394005e080585d003cc0800808000c702e9f08076020a2400c80802f11026f6c80a20b437000ca080013902ef44811001de24013c0800af344675480da08003fd051fb0800ad61a54006e864e2000041b47b80002280c3c006085451c00160d4a7800bc0801f850039d0800a0800779078f3c8002312e980034080002908000e307557100740800dfd006e78808e08038a70024fc8120d5a1c4013825500c02ea089098001008031f7004548800eb7667c004025905c0060080943f007104811006c30400160890feb0000608014,
  0x8005f3007250808e23df54010a6055400016020dfc006c0804681000474804a08002ef010fe8805a7112140040026934001e01ee58004a4b97dc003c040264001c39cf24000e08498bb0001a8800a0e550c000619066801020800821004c44800c08f72ef00003c8356043af001b4080002908000b30f688900020c22b4001208000f16bd0a0803c08021590014c8802206557400a808001d301afc48114357f0c0290082daf70000c4808808009fd009e3480c80ec02c001e0800c8303101080482677a00028062e5000380808563005660801e080010d0f44ec80220236a0012036bfa000480803071000b10807e58f83c001408e4ec00103cde54002c08010f101b58c800c08000830844f480480800617032c3c802e08006b9cf9c908014080f99d00012880de08002f90812cc81180801cc9000a1481b608001cfcd9b30819a080e7cd0014248130,
  0x1bf1ec0006739cc8003802ca88024c0348d000060856fd700004c804e0dead8007001d47800308430a80012089b5c004a0971839000010810c04baf8008c07a380000a0804d810241a4802a08030bf0011288056087c38b0000648034083de6100024c801408010f3001f94804c080a4cb005bd4800c0806caf002cc4803e0801cf3000830801208002bd080065b00bfa5000408001010154a4802405f9c400620803fcd0034d88496203934038c02199400306b3c1400527fd550000201edf40016080045503f000802608000b51feeb4808e08000e315dc08800e08009c700a964802e08261eb000060801a082d4e100060480543e0dbc009043e95c003603d9d8002e080010f08001c10d80fd003c0839f0700023480188dcb9400140801ec105bf3c804c082188900033c80d8080085100795c808008002a50ec0ec8066080051500932882881873e802040800e75022ae081f8,
  0xfec0c003c081304b0002148022032da8002a53baac003608022750009788014084f027000350808e08004cd038874817c1da1b4001c0805bb10010bc800e08011270023388028c6ffa800380815d73001f88803608031c3000d64804c08002773d6674809608009fdbaffa883f80828b53000d88811208000c10a3cbc8036044088002408090c10003908066080040f0187a4802a0327f0008405c598009c0800fd10ca170803213ab3c000c12c5840082080042dd71210805a088ba7700002480060800f310ce7f0800c080007139d3988048080052f0ee8d88038307a48005467639000100800a396f6c90800e1a504c0030080050900616c800c6b0d44004e080041b012f20803a080085f028df480200802e7901edac801608034bb055680804e08020770008ac8098080017502ac8c8394051384016455cb4c007e080224b01a2488028080010f0ea678803e0f740c001c814fd40030,
  0x315e1c00480800047080015b0e4a5d00120801ef7001b48802a0b7b4c006c083a6fd00011480f20800139044638807c080012504884080260800101080020b126275000a08007db17af60803008000290800035188581008605140c0022083e62300057080f60b15ac001a080ada10001908198080ab110006a080cc086c2ed000038829e0804325004ecc80200c4954013e01acf0005808000e5080035f018421000c08018070a26188066083cf4d0005ac80140800eb70014d480460800a1301ec48800e0a9e2c00043706bc00120807f390030c080cc08001a3039f18800e080d71500039480e208004cf09778882de02668c01181f80e400600849b2b000114802c0e626400de080c91900020880ca335c64000204193002a4c9754800200800313140108803008012b302b318803004488800b808001fd142a2880660800107108834806c080f02f002c64805a031f2001c4080075701697880881211280020080510b00fbd8829a,
  0x800347005f408002082e8fd00008c802a069d58003a08014e30ab414804e0801247003618804a080158f000de48006080144d003ba880ca01ba4401204cd28c001a1e63d00018080074b009a00805404133800282f152800b4080729b0059a085940800445003f4881c2082b39300038480020855399000070801224386c0030119ca4001e0800649034430800c4a2748001208000d3080030102fe65000408002f50d3854801a0808351000728807c0802a6b0039c08080150f40001c2a5a48007408007e100e9e08118080846500f750806c034a88003c03f96000140808ab30027f881980800f43008f48802808000bf01f428808c0800427025120801c089568100004880388b5e08031e080321700913483540800883094aa4803a08043e7004b6080060ad874005c1674d40012080032b01b6b8802a132874001208001f7009700802e69644400120e7a800030080089b0049208012,
  0x1d530000a0a8f24007e7607a00078080267b003b10800e080a355000b44805e081067300028880060803bd100276c8018082332d00009c809267d9d8005e09378c0006080020b16bff08014080017500ad1881120804e3700237c81942847dc0010080052908409c823608003b9039970803ca9353801cc0801f9701db2081dc02636800ae8455fc005408006652bdfbc8034350a0c000c080620900f1d480060804d6b004ba880241764f0001208004eb00600c80440425cc001e7094c8012c0801b2f00d75080040b31d8004a561194003408008a54f65b4802664ac00007e080047f15bb7c806408000e908008db0121d5014a0800b11001cc88114a8138001b205920c03700803d3f002eec80180807dfb002ed4803e08000ef030d9080820869a1500003c800e32101001c008002dd146d308008080a8c7000460800c083a505000238802e080098f03174c808c08089090013b4800a,
  0x806efb00315c8104080195105143480540865ee50001b48004081429f000abc801208014331e63d8805405bcb000ae5cc79c014002f67401b002cd1c0342080249b02539081f865eae00016034f44000c08022b70249e4804e0827617000b40800808054e9014c508018080232700ab80806409d1b801dc08001752de000801808015430b53d08012024bbc003a080139f002388804208000a317991c8026b60f98001c08012530ece50801808010c117fa0080b45a7428003008006d91d4b5880320801a9301243c82da0ab7e000240bc62800b40802bf90015f0803e0802861016d8c805e080127d013ba882ea019eec004e0e1cb8002810c0f8007404b2b0002e0806f850029f4805405c3f4022408006fd08a70c8046080067f004278809204861c009c0359d400040f411c000e5ce358002a31e7340010080f5b700030c80300814b49000174801a,
  0x27474008c56caec00240803607051734805e081cdc3001488809c0802fc30007808030082624500042080fc30eb980030080316d039258800e08056f3003eb480120dd01800220800ae501fc2c8008081fbeb0016dc800a082fd17000060818cbac5b801bc08162230025508020019f30002e3cc9cc00020839d45000110800c496598013c080019108002dd0373210054080072700b89880600810d21000168802a0800ab500a52480dabdd990009608001b101ff54803a080059f1597b0801a08001e707cf7c801208495d300008880e803a938005408008bd10d2808066080362303e6ac8170025b8c00cc042dcc03de083f57d000080800608058a3003a1c801608145070001688062080067938989c8082080279b061c80807e08004cd015e1c80727c3aa000482edb50006808000e901cf408088749af000180801b9d000c00801e58365c000e08056d50018f880160800ae7002a6c802c0958efd00001c8028,
  0x22b404002a874550001e0702bc005e2488680006c285cc0038064b2c000a5edf58009e51bda4009a08000b3037968807408009ebcc7190802e080130700a4dc81c208eb501000030818299a2dc04ea080d577000d6880c00800fb5005208800c08105e30022e080020800ce300595c801c83c04c003008204bb0004748020148984006a08041650054f0803807d08000644e2f58006ebf22f4001808742150000c480280801ab900149480a2080314b0022388032080035503a354800a080b4430001e08014085d68000c08004a300746081980800119080033d0254910066049724013208065e3001a00833a080cd57000c9c8272081284d00129880520808fe10001d4800c080024b03cf0c800603e3a0006c055cc8003208091bd000c4c800a0804159000db08048080160f03fc00805c12d648006408000a7087d808002040f540040223ee4006807607c00ac,
  0xba8a00488022810005a080005303b404800606ac10008208006a3041e448026080f8650002c0803a080161500380480320802605000848801c575f10000c08013c300ba18802c08000a308001e706034100f620f0440216627128014a180ee400300800761001eac800a08038210016e08012c1cf8c006e08032b3013f60807608001bb03a8e4805403fc840006080006b08000fb04ae81002a13914c006284a83800040800abd0049e0800c06640800f80800c07012568811408002ab290b10804c0801a0300193880080b35e3f0000088060080771d0126e8806a0306fc01320ee2f0001e14a0b4003008038d7003d1480240801183005e44805a09b08800a40800dd54e22108220080178d03f330802408109c900010880660ffb040120080097100255c80060804e1d00b790802408000350f58988026a5ff5c00ae080021d010fa08100540120009c0802333005598802408011d110d2e0803e,
  0x294b4002c054c140006080014b020cb08102081d23f000194802208000a3080032b023809002a08080ab006e048012080480b0007b0809e655414010e08038c905d0988046bace94003e0a3b64f00001081480800047080025f1ab26100620809d01001ea4800414c87400381c4dbc001009641400080802f7d022ba480a02a237c0128080572300287c8592080a9c1001ec0801e084e227000084800e080019900c30880903a97c800f008013811b0568801613cca4003013d5740008034a4400161d9fa0003008006bb03c3c0800e065b0c00a03d8bac001a0800047304030803c085a4800706cb1a8003c0c7260016a081652900031c808a0800481077f1880fc088f0001020361fc000a08029d505ab58801e08001b73786cc8024080008b06eb74801a080e40b0008f080048402e8000c0800a751392f0803031df10007e0805c0b00668480a801e90c0042,
  0x4d52c003e125a980082080001f0aa49c80080936a6500001c80109f09b400d22d74700056044a34005e0811bd5002958813a081f85f000164808808051c1026e8c800808066b50007dc80640800de7001974801e60813000807a11100004080016f0d5618801a352d0c006408054d10031ec80ea05c3b8051008000a3aa1e28824c06f240002040000028b0916c00c0805fcf0081e8803001b418001e0800d0f0495d4800cc82754001608097c300889880060800bc3002184801e08004a310dc4080440800503003bf8801005bcf800e617c6fc001c08037f706170480c8080750700023c803a072ab0000e08009eb01024c803a08004eb056880801202718c00d40801093001a748006080101f28af688006019f34003c02cd2c005e080cc4300790880ce999a4c02b60800595478020823008008330031008022060c3c000608154f10034508098080af09001b808046,
  0x8073610038fc80040a202400680817ae90002d4803a0805b2500124880781875180062024a6400660800be119dd68802212702c002c2dedf400520e67a8008004ee1805228c39cc000a08002c56c021080120802329020f1c801e01bf300002041b3c00460800ad90235e080840716b800145b4fb0000a08030b90006e48042067818004e080007103dc7480500800335022f04804c09e07c00da080c4570004d080e20800d2b133d4c822a080b8f90045b880100e7468000c080004308002411a2981000e1a44e400100801349000c6c802c037024002e20a5d000ae32cd6c00320769f00028098b8000540874533000108800e0ca06b1000004856a0517a801080801c2d03b4b8803008111df002eb8801c836dc000063919ec0012080064107dfd0800c027d38001a08c896300006480ae68edf8001e02390c0004,
  0x80068300c808806408616b7000030809c08178cd0022088012851cac0020,
]

theorem S0 : RSFrame.seg 52065433000000 52065433997936 0x410400000110500114000114141040414411054411504115410000151445011445155451515055451404555455454555455555455551551454555555555555515554551555455554514555551551555555551451555515555541555455555551555554511455555555555555555555554515455555555555555555551555555555455555555555555555555554555515555555555555555555555551555554555555555555555555555551555555555455555555551555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555515555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065432991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52065433000000 52065434000000 52065433997936 0x410400000110500114000114141040414411054411504115410000151445011445155451515055451404555455454555455555455551551454555555555555515554551555455554514555551551555555551451555515555541555455555551555554511455555555555555555555554515455555555555555555551555555555455555555555555555555554555515555555555555555555555551555554555555555555555555555551555555555455555555551555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555515555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065433 * 1000000 ≤ n → n < 52065434 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065433000000 52065432991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065433 <= b) (hhi : b < 52065434) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065433 52065434 RSData.cov b hb hlo hhi
