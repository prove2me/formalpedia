-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065226
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:44.866025+00:00
-- url     : https://prove2.me/submissions/c1b0c94d-c69a-48b4-8727-26cd0380ec11

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065226. Every even n in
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
  0x80179b01d6e88296084d7eb00017c81ce07a3200256080007142aaf4800c3616bc002015bb94006080785c0072180778000a0808c470001ec800847bad400423732d0002e0801f8511c46c808c41fccc018008016f700284c8006031550000421b86800240807d03012b40809673d2d4003008000d30cb7e480440814473000a64800a080003d0800283046759001e08008db80c49c80a80803d2d03f81c847078c91400d00801db7001974823c0806053008f6c8004080004f080006106cb650074558274002408000a301778c801651e1300014080013900dd48804e08001610332d48052aa45280048aa42880006080f17b000a8c803c087b90100003c80084c6e4c002e1587d8001e090295900002480b001ae3c00a20a2fc49000008800c0595900004080374f008898807a5751d4001e524108003008007c9093668815a074454002634fc581620,
  0x8007cd026ccc827608066e3000dd88070088f680020452c78003a01a9dc00023cf9800070080025900ac20801e0ece740026075818002a903b7400dc6a46ac006808000672bc45c81c20ee1980142080300d03c12c812e083d57d0001888058081f8c7000258805c08001cd017ad0801c993c4800307a179800a2080026b00ce04808608302b3000068816c0808995005a30810ea9d2d40006080085303bbf880121a79fc002422b5f4002a080048128b1f8803608023b100156c802c08166e1001a24801801c18400ba01f8e000840800b89003638805a07e0a4001c081e0a900036c80ae15c15002c408039a700142880de06993c0014084c1400a605f9b800aa08005cf05c764803c1e2a4c002e080099b6e18d0805643a68400040800c7307b54c801a0801945003598800408005090069c080080296f0001e08d820f00001c80a6,
  0xeba08019e9edd0401f6082ea150000c0802c09424ab00003880b87006f8006604ac9400126a0458000204d5ac000429513400740800a3d00f8e4804c0816e730000b4808c08002c59e139481ba1aa1b000500800f47000fd080529c137400aa3db4e800ee2262fc010a0801db70010e88042081d20f0016ac80240800c5b079dec81660514b000e601f3ac01ba08003b900be5080801ef310005e08004812dc354802a08013bb13398080440800f7f499d08804201cbac014a2b44a0000608003470076f4804c080016115eb2c804e08024d905862080900801b55098280804808000df613c50809c209838002c0800ed5014720801e07fc0c023a406ab0013e080166d0af774801c1065e400540800cb38f73e4817c0801fb50075048132086a9ab00002880220ab6ecd00000c801e080759d000318807e08005cf010374800c08002b300903c804e081e5b10001688062,
  0x30b2c0090082d70100023c800a080138b028f0880327beccc002a8ae260029e0353040086119d08003c27d1e00292080025f144624802a07b5880108753ee8001e08038b701d7e48018036abc005a1401a800aa08000ad06d94c80420823cb10001608078080160f000c5081140be80800ba0808065011b84800a08059b3000f008020080512300044080241f51480360a4b918006025952800280846051000048802a084351100003c80780800053080028d02f3dd000c0e4abc00120801619001f68801802d79800720802b6d007e9c807e0802f0b0a38d880240c3870007208016091802c4801a08000df08000e91d18990052080522701041c81ec322a4c0054165c3c003e0340a80046081307f003d2c80188ad23c00300800649002934805a0801349001368800c08005512ca0308062080708d011c8c800a14faa8001a0ba46bd0000048016198e580008,
  0x8007db00555c801e08002ab01891880d84cb438001a08005a727eaac80220301800038080402b0009b0806c082633300024880246ba4d0001c08008a5192e58808007a64800040bc55000140807a9b001f7880060808215004dbc8028062c64002a0800445067b18803c102060003209ac94008a08013eb001018801c0800301080031d006991008c0801aad00b768829a0821631000a1c816205ae20001812055001180800049080062b05724101d40800c2f02b09880300803ed700058880500336b8006602fc9c003003ca1c00460804f6d01d5208018112d70004208000b50610a480367cb540001e07d22c002408024d700618c802085dcd4010c37f22400180800a31081e648020034b4c00ba08011a109b00080dc080013d0539588012670cd4025408001b139c364808a0ac1ebd00000880a60d2dbc008c07c5f4002e0807859001c388030085655b000048803e,
  0x43a1000320868e5b000034819602fa000158080085f06137080780803637037ca081960805a670026f482542b96ac002a0f7d08000a08236c30001d4802a080b27b001d708060080003bd775d080481fe480002408000e902095881dc0800397682280805408039a1017ca88006080015b3e714c802e14e650005a08011ab00731480140944f61000014800a0801591037c80803e0800b032caa8480882682e400cc3dbdbc004802c8ec00ba0801a350336a8808642bd34012a08004691320488002080048100b1ac8010024b1c0008080123100226480242a00040046100001d6e1b1080d810f2c001a42736480324080230900279080446f32380078ba9cc8003ca85cc0001008a9600020080038f0d1f60807808006a105b310804803f320002a5695fc001e08007e1001cd0803004e85000f0080187d00d67080a6080119b0041c48038080408700845c80b8,
  0x9f840001a080138105538480ae08562330000b0803a0f5d2400204008c401bc032dbc017408010690046b4811808a714003e754730004c0800d1f00f1f8800e01d48c000a24160800260800337812a2c80480801c2d005ef480d808003d70525d48268080019903c8c4821612d56000540801003000eb8801405d970002a27764c0094401d54003011dbf4003ca5d05c002c2d9bcc00be08003710592c8801e0823d4f000d74800e08004a904391080100281700008024ee0002e0bf5140068081c58300022c812008063b3003dcc824408003a10040ec81d6718b8001b6d48abc00de080006b0741f880360800f5b4208e4801c1b3f9c004808003f5006ccc80420803cf10014a0809e338554002470398400240801c33000d348030080a55b005ccc800a0289e0000603678c0038052f94005208005150108c080d8,
  0x84745300019080a80220c000481ea370001e080d7a100715c800408061c900eafc80a4712e1400d20800265080071f00b501043e08001fd05f45c837e08020b1022198802208023dd0042248024080048b075d2c8006080b33f0001b080300802c870acfb0803e0800aa949a27c8028080346300078c807208000f10800a6700ebe1000ec14b4c000c0802e570548a48064080023906bb44808008004cf002f14803406f36c007208213830008b8800c08000710800137072d810036080d3690001ec80380c173c007202e0c00018110770004c9c0e580042087c76500003c801408c4c0d000014803a0647b8010a0843c6300045480600832cb900017c825c0801c99000fcc81c8080046303f78c81da0216a80300080a8c100085880d8066a68002c083602300010080101c0aa0000608001e7d016f4803608042e3000df8800e0804133000c34800608020ed00164080183806b0003a18be7400983363c4000608006070055608010,
  0x800293008640807a9f33ac0132a91fc800b81eb2380186080074f00db3c80ea08004076826c8804a080144d000af4806408350db00015c80203b547400040800c0b422acc803c21306c005a08037ab01bd3880c8087d693000038825c080312d011a0080c604b4ec000cd7ced4004208001eb22033880b008016af047bb88028084d4dd000048808c0800e71157a3080222cee5400ea080050b01018880082a4b08005405df40005415c358003c080432503c6a08018188690005a085cc4019c080e32700014481c808e2ed900003c8084025efc001204b618009e08015f700af4c803608188050002e0815008011c300340080be02672401be3e0df800f434dee00038080319f05801080040387d80006d434cc00247a6e44003c071dcc000ea5a340007e04ae8400161dc7d8000c686880001808012b90010508020,
  0x8013f3205d64804408002ab5708fc804801b184017e08015f70033a88042080e01d000a5c80c23ead60020e08013570027fc803e0854f8028057dde8006e0800095020ddc80460803fd3004560804436ea2800184b0f6800d801eb080070081257d000d98808408012fd30fbd080621aa7ac001e0800aed00c0d0819c096df800145c1970000608038e1001ad4808808027b30b1f3c804408002dd00befc804c0800be100bed4802a080042533e46080a2a7766c000608061cd0005d0801838262000560ed52c015401e1bc030e08009eb0136f080cc08334f900009882100802a5500464880a28a2aac003a1ad0c0004e0806d7300099c80782f5d64009608009e30ab3d8801e05ad5c00543aebc4000e1c4df8006a081d50d0000e4800821ee3400880837bb9000594803e0801df90020f8800c08da00007614a834000808074150096748022,
  0x80102b00ab48805a080022d25284c80ba08f46c1000060804a080074b105c148006119a80002819bc900018080120d002a008014080041b03b278803c0807b01001ee08030080013d2d550080180805d790085d08004081942f000558800e0802a8302627c81661c7be000e6081ceb5000154858e0800bdd00572881481623a800321fa57c00040800283080033d01f26d004a206398004008026f500178880380815da90001e8804c2705a00036080100f0296048096501138002408001670a7a0080b00800af314ef6080040801cf9043de8801a080543b0129948018080883d000c4c801e148cb800100800df3002c8880260802f45020b6480400822cd900018c802608003379d904080fa080004920b41c801803da1c02f65120f000de092f44016c60d22401e20447c800040574b0006e0803d2d003b0c8024084635b0000dc801e080067909a5b080522cf97c003e069610001008000490928b0805a,
  0x8003b35518788010080245f001098800e08014e304f3848010025374000c080084100eed4808a0ac20000ec7cf478008a081e4070003748132334b70016e0805f110006dc80220801c55023f70801e080d71100195c80f20eaf10000a08035b700fce480180ad97c006e08073f3000770804c080044900f438801408000ef0162b0804002aff000300800bb731daf0813208016690f066c80ae0802f4d0272d0803c3bc268004e08016071a96f480681d5bbc00248fa46c001802ec2400460f9d68001206924c000c216bac001e0801d8904a670801a0370dc007809f62250000148040054d7400180800ac100573c800e483220022608014d500b57482403a2da4007a08000670800137026a21004008219130001208032189cc40204080076d13f9ac801e0ea8a802d40800419013f50802c083cadf000098805a7080ac00160822ddb0012488012045d8c0036,
  0x800493046a00801c770d48000c021390001e369624006c439b0c00fc080857b0008ac82f6980f3800d68d3edc009c080172700422480ba080040f0737a0826a1238ac0024ac6ca4014ac36c90008401bfa8008608010210031fc8018080010d08001390210bd000a086f25f000048801a0332ec005e08007bb449dd8802008027c1000b68800c01e710000c084f5d7000038803026e808003c17632000120800f950b782c803a08003f500eec8801a0801253006724802808005ad029b2c80080802b550042ac80be29b33800020822cfd00045480720ab430000c317f680018082e3ff00005881ea08005171a0cc480620805c870003b0804e080446f0224fc809a0800f4f00e820818c0803b390142f8802a08066b90024b4830202dd1002e20b51bc001c083b7bb000084801a045dc00010458ee0009e7d273c002a0c64d0008204bfb40002,
  0x80013900c4748104701c8400840ba395b0000048022082d88000e080166f055ed4808259ce6800260800dbd00125c81d408017ff0406e480cc4e544c030408007f70c5d0c801208000c1073980801a08001af04043c80c42000007924fcc801208013073008a081ca0801f1b05e934801e080392f000d7080588a0ea00066080037100ea2480140811c5d0014b48046080012501d2e08018021e70003217588c0046082293300048080c20822aa7000254800c0804a0f0003ac8054031b4c00040c1be4002a080006b08000d347982100e4987108001808022ed000be8801a03955c005e03a5d802f008001af056b48810008000fb021048805408002e34f12b080260808a4100065c80781b008c00a0080815300027c804e08007cf00f07880080b109a900000880d8023f980312259504008a19a060001e08000590505c480240801e49000bec800a050e9800260fa34c00280800b8902d5f48116,
  0x8002e308006830072b1005a081251d00053c807808da149000064817e0800287a8495086a4570cf800160513e4005a085da87000198800e17183c00180844fbf0001ac80480814c650022ac80060519a0001208079d500505c8016082a7b70004b080de080c6650001ec80200212d400d608002e71a8f98802008021fb0c06e8801808001c9027148804c0800bf50f5820801e25aa6c001e08032b70136c8803213a6b400581b4fec00380807ca30003f480064719b8000a0806dcd0014dc8014080011901aa7c804e080151700af40808808011e700baf081f4088c6b10000988010af822800140e330000a831d110000c35ced8005e08009234183748030390414029a05eb480234021ba000c602f09400c2b9a6b0008808025930fb0408002080232f00ab1c803a1a72280050080013788e4d8802217bb54006208003fd011660804e080020b1b493c8048067ccc0064,
  0x5de8800960871b390000fc80f80a17bc03cc0826ac007c080786d002cf480180c26c400927eaa380004080316d0097b080ba1f2b64011002128c0034080009d080011903345d0030080e92d006c0c800e0a2e06d000008800a080152500fbac804402bdbc010e09b7e0008e047cf4001a08018b901e910805408531250001d8800403f4e0007e080010d080038b06641500083d7abc003a04ea200194080380b008848825c0635400162080002507d88c80120b2278002c0f3580002206a2cc005615e290002e0bdbdc02d2a63930007e080277f00dccc806a08049e10017408006080763f00021c801e0805675002d78807a03f68c00a208391990000408012034b6400d001d66400fe3e1c8000040800b11502818800c080045d027060800c8ec7280012080033d05247c8050080585502cf24803c04af74001c0800f6b00a1dc8002,
  0x802e03033a988036080033d0060e4801208018b30c0918801e6e88cc003c7e3c54003003534c00480800047040164801e08505f7000078800208003a90415e4804e90a3a8005208013271214c4800608001150336d880200800c073cf2a88004215c400072080016f0ea2ac8014080044f0433c4804801aeb400b40802cef031f2481bc0802267026384808a0803623001790808a0806efb01877c804857bf6c004608000170f3d80803c081741d000a98802408000f1507840805a93cec400540852cb100006c801208000c505c1c080141bdac8003c08003d10047e0800a08001150800359033055003208010213bdff8805808178490004f8809c4ed140002406f9780030081169f000948801e0818ae1000444800608014d5047790803008009ef0019b080b4080121f10ea3880a206c3e4009c08005fb00cd8c808401e96c00126536a00012102864008692ed30006c0801d89172d4880300801297001e388010,
  0x80003d05bf508038080015109ede0801e0800af1005dac8072033500003a3fddac00980458140024080042501223c80480816c9900151c805875a38c001e08002bd08ae58806c0dd4c0002a0859e690000b480366ace00007e09180c00ea2442f00030080091d009a5081be0802c77000de482e82cd99401ce4ab6a80040080007f025bd8801e0814dcb0001bc8036021b4000060f46a4000c098ae4001429ebf4001c0392f40020443b94005e5bf74000380801aad075df080467c833c00a8080017508002dd05bca5000c080788b003264806e0814999001400800a5f0064003c080644f001dc4808a022f20003c08009d90016688032080ce6500068c80de082ae110000c8800a822b34000c42e07c000c081b497000324803605d8e8000c0800de500e10080680ce3f0005a026e5400041a55fc07ac0377fc006a,
  0x80c3c70001348012080050b005230805e080016716e744801e08008150333488060126498000210ef4400520800095080035902997100d25170bc01bc0847ef90001ec807a080c25300050080180800425003910801808017a500f7608004086ef8f000048802608062db002f44801c08065ad0006fc80aa080002b46e8c0c04808033eb001e50816008043a500bf10814a0801997028944827c964aac02302c0cb4004208006073b09008028047250000608465b500003c8014080024b0141f480301a7c940018368fcc000c081c41d0000bc8024088664700006480160806a75006a2080a20801a211de20c800614f910004a93c62c00460811645000510803803e080008237bedc010e08000b50d9da080c008001f71aef20804467590801662a230400c801beec03caa9fcc800662dab54002c024e9c0030080063d5bdc0c801c0e13840002993598000608740e900004c8286,
  0xd704000560406f4000608af4db0000c8800a03df2c002014392c001208001cf048df080220830d97000114803208090af0031a8800a027ef400120800acf0e7e7080120809e0b00030c806e0807e470030708036080978700d67c816c0801231059454806017cbec002c0814917000364803c0800b1b001624804808006f1214d8c8040080092f0058ec806822b9a40016080594d02be30801e9f70a400200821d4b000afc80a208335650004d08006080179501596483523269a000780800eef010950803e0803481000464806a083691300042080ae080003d0bc81482be08082fd0010f88078080020b00fc48803605fafc000ecf06d000484c59400010080009710a9a0802c054b1800280800e5d031ea88050c18e380024080112d070990800c081a22d0007e8801e08034d301a26c800a0800d1f4cc0c880020329fc006c0f596c01ea0801d7b1b68e88164027850027005ebd0001e,
  0x81106b001c648058b28ec4007e0335a0004208043bd00057c80860800e59001b50807008004c7005eb0801e2033ac00a89f4d9400382db3e400069ed068001e70acec00120801bbf000bf8803401e5a0002c6fb6c8004008491630002e8808c080184d03113080d6cd8294047a25fd1000d851b2e000260a664c000c47257c00b80809f770016a480a4080f04300118c80060e234800160904ea500003c80f208001070bde38806c2048b0003c08015cd00615880460800061080013d0fcc25003c0801b910de86480140800e5d0035fc8016080009708000ef06204100b408042cb014328803209156b500004c80761280b8009e4a8f34003608015bb096c20801e0817e970013f4800c0803dc1061c048072cfafb8035e0800bb708811c811a50248800120801867000e4c802608006fbd02ea8801e080ab01004e9481960809185002fa083620daee400e8080890900678c8006,
  0x8003cb31adb080460803c850010bc804a318dd000187cdae0000c08043c7014ea8802e024e64003c42444c001408190090002e480461728c000440249f8007208045ad00e864801e08b66690000388012aa187400d00826081000d448018082c8ed00011482302d4c8405260800a993fa368809820135800c407f5c0014a314ae4002a2adcf80008209de8002e046e6c00620835a1f0002c8803008002d78adce8805421ea20004008000df0800277088261000603c5c40014080096b003454801e74c05000182d100000062c5ef400040819dc900011480141355b4000c0534bc00220562f800060800239080040701926d00540808cdd0013d480080802f8100aaec804215c0e0003c080060701791880ba33b6e400300809241002554871e080044506b68880241be6d0003009509ef000030803e0806f4d000514804010542c0014,
  0x8057610002c0808208001af04adb4800802de9c0004080015125833c80540805c1d020f4c800202cd580028080050b038ce8808408006bb01d520803002ea4000cc022818001808000e908001a5026929000259e3040064080015d017994800e0806c8f0013f0809408302f90005e8804207869c033008144c1000ccc808c08a6bc032e080033b06267080f2029f5400540803b890104bc8036441298000a04c44c00600805d3d00273c805a135b1000a841004000140a0428f00000880124230ec003c080179f0079cc80160824f850001b0803213048c00060800ad949c2e08010069540001e065d3c00080794bc006c08000fb039d6480be292b60011608006a100692c80b80800fd10027b481506184bc068c23629c001048984c00126f8e6800500800b6f5f0d688046025164000c0822f3700021c8018080023309d374801a086eb970000a08018,
  0x805bd50112fc807802974c002408170d50004b48012020570002a0b496400a80238e40006080fa21000100805a08019510603d4802e085926700003080d802094000780828d650002d080120e96dc0086080044f00bda0828c6f4908006e02e9cc005e080273501cef0800e505774000a0800abd023f40802a0295bc00f60801357000f00818e080353300073c82be080014b18d558805e06371400120801f9d092f28801ec0479400080800a6102f224801c0805b87003384804208001b108002f9033781002608061c90010fc80ee0808ac100d36880121ac4b4007ad7c440004e080166d05b40c800c0950e5300001480047cfe54000e080991f00888880180806dcd0003388028023ec80030179e680044080198101f10082760803eff000a9c84f8080191501c80480a208516b9000220802833afb000420803ae106eb8c80140813139000344805402161c00962f2ed00168,
  0x8de1cd00003c806e01e7a80028080680900052881ce080052f01c11c80621d8af8001e08153fd001b44801c080038f428ff4800c094764007a6d974800121da52400400800f434270bc810201eab000800802bf30238708366081e8590000dc81a425d7940004435f0c0012020910006ec4fe34000c0801bd7001b4c802259c5c800240800e7d272970805020645001540768a80134454f60007008001190273008018067770005015631000180800bb91d4a0080ee08001cd08002ab05c10d006606a758029408004ffc9f7b08026080013706764c80120840d0b000040804211f8340022a04ce8039c080215b003e4081b008001eb01c1a0803243d2cc00362c5bb0000a01ccbc000608005c9006150802c0801b310231f880542319d0000a4d44a400aa3858e800240802543001fc080341589e800082c0de8001e,
  0x8109630002ec80545ed3440004080098f00561c803c1011b4001e2105b800240800fd1002e50805a81ac8c00560808c2700043085ce0801aa70b8b3c80083a952c001e0ab77800280800db707c9088054100005307e3f080380803a13008ea0807208078d30080cc802abd5ae8004208053ab00d124804e068d88000abe4ea4002401ec3c00540802239019644801e041bc8000208056830002bc803a0800fad1c8a50805008244f70001d080100803d21001110805408001f30c6f78801a080a207005c0c80465ce78800a808005b3013c98817c62afe001a2080092b0138e483cc08011691594bc82b40802b2704a15c8004711624002cc875a4004e080139d0118a0803017950000181616900012629d14003a08012c100265880020eae5c0036037be8001c1141b00026080017523ea9c80520fe0a00038083f0c100017080040740e80012,
  0x801279003234804203f72000687e887000a80800fa1027c4080d20db164007008fdb4021208006a10dee4881e036849802e6080afb700192c801a01a8d8001e080ae4f0010048022080147101d3b88050084e85f00006880222677ec003c0a7d76300000c812e08004e103c32080e40800029080004f0cbdc90004060cf00002080b86700665c805a039e3800220800ad902a8ac8078d6d84400020802b8d01c2a080b80a80f0002408657d1000078802c1395b00040088130500003080c008000c7436c50802a203de4004802403c0018080076d5218bc8084a385f4005408012af0ee92c84d6080045d0d81a0804c2ceb48005c0800d010e1f50800c080599f024ad8815608005513a739c80880800397a809e4802a79243800140800761609ac081de2b067401b806034c000408001f3d8dc8c804e082db350001b080201b4ed00010080fa970000f0800207e9c40048,
  0x25095000a208018fd002904801808004a9026acc8054080aae90007ec804a080b80f000ee0806430238800020814f4002808176b300011480964e67080038080045504ba78801c429bd0000e0651ac00ee080003b08001751c4d7902460a8c14b00000c82f00835857000074804608005030d680080241fd088000808008e112b8e88018080233509a0a8807603d734000e08ed1e5000010805a1c8b84007c247f740072082d5db00042080783119700146972a3c0010024834000658cb18004408001d3130a50803408003f5009b2880de5fd2ac01ca01a608017a0ae37401ba080b25b00069081c404815801180800dd50063788006080096b6c04d4802a080642100b2988002052804000608641350000f8800c160850002862d900000208eb45300003480a808002510c6ee4800a0837c1f000258801e080074b003ffc808c080013d713d4c80300804c2d0307f48040,
  0x80521500241080126bdf2c006c9338d4004e01f68800646f3b70037208000e308005e701836d003608003ad00b760801e0809b59000e04801402584400a012593400140256c400180829dd90000ec808e0800067074478801426fde0003001b9800006a87b1400364c69580072b3749c008e090c0370000188030082d4390000d88056080034708004810067cd006030a6cc00227620d801100821e9300093880302f70b8003608fc2ff00001c802e080de7d0003308098080009d01a68080183ebd300036080118101765c8240088d8403e45652ac03783eb3e4003c13bf7400340801c33098f9480661bf0000014218768000a04755c00060803ee10036a880a2080a0f10035ac8014080222b0363bc80b809cdbc00260a10a4b0000108010080120d0253b0807a559574001c08002330a82f4803626a9d8000c08000839852c08018,
  0x80358d011fe0801e52303400160803f5f019d58803c0800013c8d00081e003c84001faa8fd04004603534001740801e49157c08817003e7380174083b3330005308028069cc00002080139d1d2c948028081773b000f0c8006080341300186080080a763000045c725801020800611003f0c81102071840058080008b29b404c0120d6890000607a25c00920f406000301827400022080116f0063cc80200883cbd00009480b208001d34639c88012080004f5e5d44815608c17a70000488564203040000c2170080092080006b08000712bd1950040080062b01b84c803008786910000e48062ab81a00030223f00001e080fcb5000fc480360342b80042069f04000601bea80054030320009a080975100b1fc80c608003a90d25a080447131c800de0836d750001cc806c080003508000894f15ad006a025e30001a080259300800c801e080122303ac008018,
  0x8004c7079f5c8042045960007e080082900288c8018044d9c000e08000d308005ad017789000c080058135cb408072030b5c037e2f4b20040008004a302c5e080e43b9a48001e0801a4d000ce4802c0807a0f000d3c8030aa1f64002808011ab000ef4802a08006b912708080b4080061700b8c88024080018d080028d013dd100a208033fd0038ac802a0310c8007808db1d9000048801a08001a503c62c800a5d2a00005c0800e875542a8800c0733d0001e0801f970fc08c800404715400240801145000ffc8128080069d00f9ec802208006410374d0800808285c1000e0080283d0a10008003da9000040800edb49b318801410e380002e080404300083480c016f2cc0006080157f01129880500805c51009e18804899c988000408005e722eba0801a080011b092cfc807203fba80042080064d31f5c4801c08008ad008e14801a0999c8008a080078b0090dc809c0ca30c020e4b9a500008,
  0x21042c003c580374014402679c024c92b5e4020a7a902804a6080027705c05c80880804bcb023b5c803608018e5002c7080080803979000be08012540b840004537e7c00080ce11c0030080008b19377480340804577002724800e0800ddb05a680801e02acd40006076a980022093a8c0056061aa800940580e000200bc2a0000a080bde30047f480680836d43000194802808025ab000684802c215834000a080668b0024c0804a08008230d058c80e208004ffda9988800c0c4b30006c080298300ab4881380800ab503b9e8808493ca8004a60800125017c6c820a08017ff001b2080040793c8000e5bdbfc001e08002f5080079d004fc1004215e8cc00820b20080006279ec4001a080a699000a78805408012cd020bf0802208000f101308c806008018c1033dd480060800b111386c0800817ebb000062f647c000410b234003c,
  0x20c8d000160562a40002080015b08001d301cf6100128c58c4004e454660003a08007cd2505b4804208005ad005bc880120801a7b002e14800c0801763005f94806c080010d02316c801414d2ec0006080153d2c9c2080060277e4001808010e7002dd4801e0a86e800103894a8003208079b70070cc802e080012508001e70926590044080006102f78081f006db6000601982a0008c0800df324ed9883cc080010108004cd023fb1040805206001f806a69000367cc46c002a080100f0492d0801c285738002431f230002c0801c9905af58801c080002908000537733a1002c080011b5990688004080568d0066008038080f86f0055d080060802e790009ec80040342fc00240b20d400202e616c000a0f95a00020087f1fb0000e0808208000e905a7ec8036075150000c5fd5e8002a88155c003c0800709006684804e081d60b0004b080660800c950103bc801e080152b2af9488042,
  0x802629012224803008003130f067c80340803eef0037d4808408616fd0000cc8090080399b00d4dc800c1052ac00260810a71002cc0803408000490a2828800e0820b1f000944804e08050710006208070080836900a2c0813e08032cf000e7c80323ed560000c08001fd28175880240800cf104a380801609d419100000c83c0080139f00479481ac0c51ac0022080146f094668805412c750001a6f2f9c004c56ee9c00c8080796700481c8246083ec2d000188807e0804165003154802e04e270002c438308002a432b3c0028080080fc07fec800201bd900028084beb9000300803206ead4002e0213c0000c1185780012209c64002a0800989005370800e08016f7003f148042d5d63000040803e1d02452880428bfc2c009608152650005288018139608001404db00009a0805cbd024b4c80b61cf160018a08038cf0267e4828e7c5210046484eac8006c,
  0x8000490843b48008114724003c08fc0c002208002570f372080240800683003fa88006090e7450000248044275fd4001c0803b4500dfd4802608033d3027980801e2ccb2400361e72b800580806265002b9880725a633c0026082cd800520838ef10006e4803c080443f00051c80080806f2f00023c801e0800d3d56d6b080640801d2100457881320bbb5401a6039418000a080263b003d2c8078081c5dd000f3c80da0b75e0011e08003c72aea8480cc08002090800599007525020cd0abfc0076698868000c25203001d64794340024080920300ba14802e542b20001e29c5a4000808180bb00020c802802d7a400080800dcd08960c809608001f308003470228590012080046927c6f480060800b2300260880b202594402d20adb7001680800e1d00a7c0821608000b50d3c3c8022080da59001a70806c08083650009d8803602e3d4007e0800233398eb080360afee40008,
  0x67e398001e0a98d400543ae2d40012080051105ef60800a0809fc700396c804a01fb8800b40855aab0000b080b80361e0006008000290b6e2080380800d8d06c610802a096b6c03640800bfb002b5c803201d33000540421280100080040700dbd881c40802e6f05234080b441b918016e0807e9b00022c805e08005d50b814080420381b400f6ca18b0003008005170077d0800208003cbd8d28c801c05af8400560247d8005a1b8fd4004c080018d08002cf00bbed001225eb280062077b640028468da4000e0807e7300081880428c902400400801edd00093c8036165b5800180801039001b18803e0bb51403a847354c0456080109300d9d0801c034ba8003c080088300312080184c6a100060080010f080029503cd510006b522c4006c09bbec001aaf3b0800a008043cf04f548803c080051511082080b6d6c75c0064,
  0x80c0050040e880403062e80014080016f4c3ed0801608027af001a4c81a41b9864008c2920040058080043f0acb24818822ca84015a0800053080008b04b69101b804006000c00a3420014a02e2c400ca310d28002c154de0005a0c4244012c086e4bb0000ec80040665dc006c0801d3f005c1c802a0bc6a000304aa9c00002bc0c8400520800bcb0471d8800e080010108001cf0c2c250052080001f387f48802c7b1000000a1cddb4001432741c0078101614003a0815c1f003060813208001fd0112a481e6042c30023a101acc053a080154133223880020808aa30089a4803a422a300026080bf4d004f4c8028773ea4006e0554d800408528b800261551ec00121acea8002866c76800320798c40004080235100078c801a05d86800220804f3f002ed480080800b47096434805820ab340026,
  0x8006653adf3080c41230a800e608385d900025c80041851e403b6020168000c0801eef0051b0802e0800a63046cbc800c04a0dc002a081962b0005e880360800cb50013d480fc0802e1f000924819a08bb001000050802a0909dc002804be640026080fb8f0003208018131ef00022085a78b0000cc8074080bce100736c803ab77ad00098095e40d00002082100800b5d4d98c0800c08133630001488012080102527de1c803060e924004005925c001e13c0c80024080025900c8a0801e0800f0d00a2e4800c1dc88c0012080022d0b1cd8802a080ebed00063c809c0f3dec004830456c008008284d700031480a6080016102c340829a0800f95003f0c82fa1e9a980002081580500011c80760805e450051a8801e2e7a2400480822d6900045c8026182a5000160802e0d004014806e0801ab105e318807e06aa2c002a0861c490001d8803008009c702b13880160800a3901e324801a,
  0x4339c011e0805fa1028230806606ed6c002004df5c000a6567900042b249f4004e081eedb0007b0800608064f900c444809c066c24001e08009f5192030803e02ce6400301048fc00b264da30000c081ad3100133880120a96bc002427f444001e08000e5050970802c081912d001d18807c040f2000140296d800e89a9248002c0e2c3000360c841c026a0817d11000af083a20800a7f163ba4827008131c500055c802808298c003008021590eebfc800c16c8cc002c0802e070a708480ca08001252cda08803c0800fb5001a4080021e14740016083096d000270800808000a7181400802829b110008a080062b01226480360a2e10000ebb32140040080993100cad4804e0800a8b01c818800c1c51e00060263b20009273b72400100ebe9c0044080028d066d6c8018080597b0003a480a048c51c00aa,
  0x92ff7c003201fea002f2bd66e401b608004cf088f5081865c14740008080008910b9a4804801fd5c003c080d8a100079c80600801a050b096c800a6514f800f00883e8d0000a880020fadd4006408b866f0000b480a20807e4700c408804402f260002a08024fb003824803a0801fe70de64881d008013f904c1c88030080024b06eee880660c51c4003012f16c008e917190010259508c012e41cf90029a85681c009a01ef1801c80805633000708800e0804c4b0009d48042050438001208016cf164ca480043e34b40006be4be0007a9e9e7c002208008cb069f48801e08024790704648012081d7010001088062080080500229c802a0800de75205b0807eb4dbf4002a080fa5b0006e080be0288fc00323a8f40000c082a1800c4080011904f4a0800e080056500b9cc80345cfa54004408044a100061481c20c9bf00552,
  0x800e17052d40802c080033d313448800a08395fb00069c80840451d400f00800cf70018cc806c083131b00005482ae0807b8b01382880de080241902671480540802b97002dbc80b8080138100f324808c043b9401b40a731c01e63dc81800021a749c003cd8e29c00c409e34c000c029004004a080025f0469e88018414bf80024082430000614062c002a08007550cef30805208014cb02e5e4803608006a104db80803c30c858009c0800f59003ab0822eaff314032c0d4f8400780bf6c1f000004802204d59800568a5734000617dd10020a01b484002a0800043040378802e48ea5400720800449003798804a080f38f005414805a080013900fbc08010080007103c7e0804e080179b00330c8012081060008008048010017e0809604e4040022080031d193170804208002e31d1204808c05e144007c0c88bc0030164784003c,
  0x34bfc00260808b93010cd080420849e1100023c8006080011b123d608016cd11fc00d8080d3c9000bac816808196390000fc825a1e2e4000903348a0023839a0b00080080166901c930801e0e2b1c000a0815dff000960800c31e07800020c06ec008a61ce5000644ab18800980802681002d68806a0761c40108a26b7c007808001b7022eb4805608013d50398c8803a08003c711e44c80500a97440004035dfc001a063ec800460463bc0002080060d0633088022083c91900006c808a0800f290ee500801a28cf4c002445e644012608057a100053881c89464d801e6080275f0dc6cc83b42b978c00065dcf980010134e0800540809f910004208030c8ae400012068e5c004437d374007201f790004c238968000c080030562ca0080140806ebd00665880a014197800540800b0303d0508018,
  0x2d178c00460809127000738806c139a70014c45395800d807a7f8000c08018eb061030816c08c0c1d000048843e0803f0b002e2c806e0803a030021208012080b01500511c80840800b99003c14809a080016f012f00802408016eb003318803008000950332b8801e8910b4003e33d060001608004c115063c800608033fd048bb88092732e5c00cc0801ac911d91480c4bd5244002408004eb00d3a4809806de44004803529c00c608006a1013a30803c0b272a7000008812c305ec00006338e2400161046b800300801eef11bd28803802a278018010000f144e89883de080d7a700030480ea0a5ef19000008808208003a107aba480426aeea000360800083049a4c801e0809749002988804e0800e270f3804802a02c9b80024291cc0000c080545500070880500649880016038cf40246db87f0012608039a700270c804a0802149003590800618b51c0034,
  0x940bd8000808799990000388064080024b98817080380642e000d002ca0000440800377016be8801601aab4005a0893d8500001880480227e80014080092542ede084ea0802d7102f43c813408022ed003fac804e0aa245b000008804008012710103f88024080015b0800239076741005608000e3196c54801015183c001e2faa08005a5da50c001417f96c004e3ccc40008e08002a500af8c802c10feec03960321a0001208aaac0028737c4c0036080017f014f408012080028149aba480060800823002af0801a52769c004e08665bd00004080a00800f5b02ac0080bc19a438042408004c701af40809020f160000605a03c00364d9958009e0cb73400be08008cb01aaf08008081d86d0000a08018162d900010487dd00036082102900009c80968beb28002c08000df0ec4e080064650ac004208006850390d080161018d400c8,
  0x29c7c000609de18001e080264b07be9480360804c150043b08012b847cc02a8080023900f39482640800655006c1c8010080011908003b3013e85000e080027703afb880c609c020700001c81b6080014b06dd808034b2a4180062081396700094c803a05e320002442e958006808069df0055a880161bcf9c0084080545f0037d480380800a1fab3f8c80040801bbf002d0c80240800923017f9480480c0ef4011c09d48c0054080022d10f394802801aebc001e52f54800060bea4c0030080788500071480ec0300dc0028ac2d5c006008019a900152480c2087a3ef00010080dc080b1dd008b6882721c676c0018204db400820db09002e4087109b000038800408010030cbd60805008003552d46408082b689bc004808047890076bc80380806079000514804e0802cdb007d208018037930004e08020ef0a2a1c8070080146b001d1c8042023850007a0801fff009a24800a,
  0x2b8b340014080085950023c804608bb60004a0df39c002e98abd00054080074b02ede8801a080013708002390b194d008a080040f4721c0819808033250009b08096239894019808000fb017a4c803657ab88005808002237883b880c6822bc4005c09626c0154081be650000b481880805dd700127480840800649012e748046071c88007208597400360489a800740801813018f708052029d9c0066080001d463860800c080179b002e988006054dbc00120800a3d001bd88072446a84017008064ab014834814e0800eed000f18808055802800de0802e3900d75c803c06cb6c003a081fb650006f080061e2574001a0a5945d00001080220803acd0101c4806653f34001040800013439ec88054100006b6e3b30804203ee0402fa096088003c49a4a000283e421000c60802f4d0006cc800c080007102b0a4801e0854761000030800808014750294a0805e,
  0x808cf3002fc8802808018f501b588805001dd2800225395ec00560658b8002e0819033001c5c800873e70c000c0742fc0096109f78031e5379bc006a0837049000048852e576f84000c0696e4001239c3300048080486b0094e0800c080079d05bb48810204c26c00500801ec50035bc8012080006bba284080549ab2d800100250f8000e08002e7011944801e08061c90009a0801801f7b0002e08003591b4ac4800e2c6a68000c08001d30800257008b61002803a11000260800061087e5c804c11ff7c000808045d900130480460802f0902f130802a0800107015c3c813e0823a2b0006c0844c398548003402c04000300801591007020803808010a3109a90803608171b9000304803aac5210000808dac71000080800408032f3000b5880503fa718001209e1ea7000014801e038c4800220209c400180802d4d00e94c807e08001fd13c1b8805a,
  0x18e904004a4cf3900024289258000a08031f700732c8006080006708001cd0440e9005074d30800580803c6b020b38801a08e93f3000044801e2e29b800403e9508001e0509ac006e080a6c900a09080540834ab90001888064080161b028f20811aaeb754015cd37e5c009c080038b00683480362ab1f000421afb8c0060080cdfd0029c480085698cc00c08e39f40022497268005a080456100daf4801a080109d0010f0805e08013d9004ecc823402d1440020080599f0005248018080010d302ca4801eb8af800048080179500785080360803cc7000464803025e94c007e0800fd90261f8800c0a73f0004e083761b0000ec807e39e8b800060e257c0288ad239c014e081c9310000c08198cdc8f00084054798000680429400022c10280012080039710ff2480040809283000ad480b60805399001b20801008000970800347026ac1002c,
  0xc030b4009008007ed003b1c8050286894026a080033d52a000801c08012290035e8800c0800107012c90805a0815d31001e24804e080bfdd000d20800c2550d80038269188005208001b10990fc800202e97000d2119954014a1de4c8017808a80b50000d880fe080298f00126480a0279b7c003e0a50cff000010801c934d28007848f1f800240801d2101fe6080420802903009e94801e26e7a00032080741b01c684801c09e664002408001af08005650192b500060803c71000f90803c0800265012c18808a0949ec002a50c3d0005408067c1000738804a103c4c006c080591b02029c803a080438d00b0e8809c1eedf0028e28b1a4001a01db4000540800833003ab8801e17ca1c001e0233e0000c0800047db6de880f004f8f800ac66fab0004408008e996be28845a099e60b00000c802c01db04000a01ca58003c0801c8b05e4108006,
  0x8012730340f880540801f010183c080060fdc140020098b54000c02b3dc005a3d032800100800161080018500e539006c2c34f0019a08b9e400280dfa7c01aa4b706800080f60c8004817b3b8002401dab000180801069003140808802a5d0010208000c508001074c7a25000e0804b3100c8908078080179b1836a08028917a9000fc08e2ded000048803276303c00fa08000c7080017501c5010294c184680140080bee5001d68801859a428000a0801e17010d04803655f4b8000208006f10aa4ac80366e8948000c56e960000c140248024c08345002a608399250006ec803608000c10134a8807019c9380018080059f9914b88066080004737e3e48002085e6310000b880287818a8004850df780018bb4ef80006081354d000e3480240800c250015cc800c08011c3008424805a538a280044080003d0b1760801e0802e5b09013c8028,
  0x804d59006e448060112bdc001820ce64002e0800067080052f087781000208005bf00f124801c0800905a8f354801e08711bb000078805c08040870005b08192083f79900005c818c50fb7c00220800071040710804a24f9ac0054082027f00046481d20521d002a20802329006cec801e080002908000e30889910094080232f065298805a78e2a40036043728001209381c00c0080704f002d84804a0337f00004039fd80008084137b000398800a08001f705a21c80ae081b593000228800608008298f6de4808c097d24007608033c10005888056082522f0002ec80dc088e01f0000848230080148d00b8ac8108080b20100476c80220805fbd0018c0802408001750311888036675c6c0012080017f04f8a880200815db1001ac88118081819700046880a2080fccd000e1c806808003df03598c8006080223100285880c408020ff11247080805b873002a4088f09b00004880ec04b91000288e602000366d14840006,
  0x2fa42801ae0a5c9c006e0806c7301fff081c028245000481e04e0000e01ab64003608239d7000328802a080619100325c8166083bccb00004880020e6a34006c0813bdf000224802e08008cb00540080600800f531b7bc0800808106c9000110805a080413b0006dc80100805aa10062c483e0869534001e08000c10800653012521005e1ffadc00542cbee40014080032b00a79c807e081cf910000f8801808002e71342a880e212ffcc00420800095554a6080720802f8300c624801e080118d09b3408018203b50003e0eb5dc002a0804cf1019c4081a202d38401b0082920f00072c816e0bd540000e05b9f4004c097660300000c8014080004fc62624800c08378e900058c80120ab59800722c2ffc001e3611c8001c03c0f0006e083337d00085c820808003f500c4a4813e080152502e398828e080496901f0bc805c13e8bc01149be894003a080e3fb0063788056,
  0x802c2f07cf1480480802975017544806209b7c8000c0b91d0011e0800139015fcc84280bb9b400280800859004734807e42e4d8000c084c669000300802a08053fb021aec800608003730faaa0804419f1980004082455100009080065b08fc002c02a3d400820812acd0000d880f0080443b0095288066094c10d000024821808000c705b39c801808071fb0002b4805a0800061187a988036080257300d56480c0080218500c364800a08000e5167da880323fa3f4009a080862100111080c8085fbaf00004083f0080854f00a160809c0af58800ae041e3c001008007c90445a480360800067080028d04a641015c0800aa90262c88018080092f0620b8805a02838c009208063c500fa008052b867dc005c0205dc0040082db8900084c805c08008c30023148022080118103a698803831b488002a1c904c006c02fbfc0154080b45b00056480b4080016f12f084817a07ba3800200840f030003e88090,
  0x800745015004807009370e700002480063bd348002008009ad02a50880284fd418019a4a65dc00280877aa70001a480980800551004c24802808004ff05f04c805c08068710059e481360804f19001620801208011d1007464807408018ad00091480f00667e4002e1b9be80054b1c0f001b20581cc00660886bfd0000408018060f7000280801da70015c0800c8c6298002a08021af06027c80980801a2f0025f480d20fce000028abebb00162ada45c000e08000bf3298f0804841d140052603f504000802998c0064080bd8f000e4c803635a4b000360800823007e9c803608017b30209e8801208004097d8d7c80180314c4006801c0dc001e2be36800540800a99019bd080c004ec70010208067df00bccc8138026054005e084414100006080681355300052081e097000894801410002ab0335d48064117f840018080068504fcbc8018,
  0xcedc4000a080e657000c30800207a99c0048059f14000a080013908003ad010ed9001a363db4001808019c70187b480120808eeb0033a0803008005ab1e2f80803408ed0af00001880e408145bd0002d0806807ec80016c080227f060df8822801a56800140800359021bb0803c0f4cb800b201ab5c0020022b1403f0080d55f0001dc80d65709d8000c023fd0002c3085e8002a080109300ef9c801608a3033000018806ed3e95c001e2ff380008a080079d007634802a0ae6a8d0000088012080122b02c77c80460af578005a0877bc00841d3e14003c08016450cbcc481be0800277098e488010080010d532a8880320808c1d0003a4804608148310000d88008a42f780190080059f0027488198080006b02c808800e4217540036080009d08003cb01ccc1002aa98ecc001214d7580066048cc4024c25bf4c00e8019bcc00c20807af9000a308006,
  0x8001250a7970806e0911d15000044816e0800abd107d38800a080013308001a50394bd003e08215630001b8801e02434c00480553e40076d6d49001d60de6d40012080bb27002ea080220802c5902013c806c0803bff008fac80321287200004464388010256141400480318b4001a080134500c850803409f558003c0813c7b000270825e0316d403de08017d5001b788056088918f0000a480240814ac00220b0580000608001eb01494c801e080046900b298800208092470002148006080521f018c58804269edec00b8080953900546c802a06fae0000208022b70752d4802408152210001348018254d0400060800d2d013fe8807e4b7e1c0042080048b586c188208618d9800a41c6280021a0ae7440038080713300232c801008002f93ddcc4819408004691b1864800c080028303cab4805e4ae1400008082c0390000d0800c08427db00005880600805cc900a528805a,
  0x8011830017388022080229f015ce48072581ca001140800ceb00e5988002083e77300015480480942b1f00001c803a0a7df00002163274006c0cc6dc001e0c5008004804dd680006080f071003904803408406e50000b4806205a6500004080e1710001388008080193307e568801e0c71b4004008293a500078c805420732400360259980596026af4000a3694c80002080061f02636c80900f82cc0018627ed4009c10b0f4001004b984001a0800da3001298803c24b170003085943000b8080089b030240804810e9f00198072f000132080006b080059303bb2d001e0804e67000360800e024df4001e080c919000fe880101cf5d800c01f7868009e64f04c00de536290003a110d9c011c0dffc401d8b0beb400685eb874004629fc88003e037e74010208007f701e7e88004,
  0x42e080036b49a640046080001d1389c0804a1f369c028807aecc00c00802e7f01261c808e0a0f80004a65970400ac08087f700029480020806ac9013810809408062db0025088096080094969d14c81ac08e324015608001bb1fbaa880161b2ae400303f28d4009e0800ae70062508024081f00d000ea8802808000a33ad718802438121001745d5d480026104e9c000a08004b127aa88800c08098830007b0800c956508009606c27c000608004ff05406080a2080fb8f00462c808c08099c70021ec808a0dcc30003c835928001c080b1f500054080060d1f9400360816add00013880c0040308018e69bd94000a083f58005408007f70086d0804408027190007a881060803445016f74802a021fd80086722cb40046080854b008a9080fc0808c0b00b38884440801159024ed080140e45a800120800f5b012b248012081bd6f000580809c,
  0x19a900002e3d977c00e401b294006208003f5cfc71880b211dedc015e1b809801a80ed8e8002a570fcc001a08001991f8e20800a08053450004ec804a08002a1008d98806008aba3f000028800a080091d32d62480080802fcf000554801608008bd515a1880de09fcb401864798e001f2080728f00030c80ae0800a1f0a88a080060804b130189848008796ccc0034080c98f0006cc806203809800a20800c890048bc80ae0801da700b3a8805a0800be102ad8480301cecdc005a0934f3500001080120a3354005408010030069c48054082c13d0000c483760805093012990804e0a75740038bde6fc001e023ff80006072d04002208022b7007c688068080051500a64880060800dff00211c800667c0700060081800d00023080763b9cac000e02d458003008000710ce338801e080599900071c8070080009d326c1c810e0800067046c508050a81810000c,
  0x3b3970000e57e06c00060802e5b006028800c0800509080051100307100480800a5700368080341000011080003b230b99016830efb80104070dc004500801b05000a608024366f8800040800427031f5080144148d8009a23d66c012e027ef8003003d078002808d055b000018803008002a101123880260800a9f00dbac8070080602300533480260800aab3f187080188d0b60003a100002b51273c80140805125002e0480121d702000187206d00012080013d08004ff02803d001808012370018048022080e09500085880480800329db6bb88102099d5c03300812e8700036c8224043b64001e0801a35036be08010080016f08001f70fbc41000c0805395001d88807208016eb0072cc80727322a00254080017f012bf8803a080338301731c810a08016ed17e9f0809608005510b546c803c0803cf1045db4802e08098870030f08018708180002cd391380042044aa400540802d490082cc80580801085013d1c8026,
  0x7317800343f4cb0009008067130034b0821c080013902f118847c0800a7f081260801c0dc93800308e11a800061bdd0400320800b510023d880dc0804c3301f1a0807e080042d16623c803c080076125f04480e4147b1c002a080016f0800185014eb10044080008b063d78801e080107b012424802803de54000e019c600012210034002a071ac80034080a42100138080cc064008003e06d04c001e17a0700018080263507790080580fc93003360812e2300045c84143c9e1c01800818ca10000e48050060c7c00240802c2f0218ec80468a9588000e6bf80c0028080078b030f54801a08004450112e880240418a0004e0bb034001c080041b003e94809e080582d0012b0800c10000674210a88028080020916e01880800732880006132e0c00282ba3340050087d65f0000c480301476ec00760800035080008b2fca61002c232258007c,
  0x887b20008a2cef5c005c08060cd00b1a4800c0299cc00762296500042080032908005fb0046a5002a849c48000c08025310008a080120802345108a748012094ec3300001880324dea74002406c6bc02c208000c7140118800e01f82c00f4080153718975c81e208003cb99ec608430051a80003e080abc50004cc800aa45c500036080345700f15c80180800871004e6c809202b6f000160800b9972603c80020800089080009d061a01000a047cf4000c0800ed106672c803c080177b0015fc800e080010d2f5dc0804c08043a90283f88008aede880010081bded001098804a06659c0084a091440054080e89300245c801024df2c003805ff1400220262e0000616f7c40068a3b1cc007e0aebc8014408002f9495b00802808199000420800af101226480021eb128002a46331c003a0801525009660809239ba6400caa7e3380008,
  0x800469589e6c80380800eb7027eec804601d43000920635bc011e03129002f6080035504d354802e01ae680018080585b0002b8800e028fc4008a01bc8800a008001750217c880328ccd6401bc0801093001e2c8226082036b00024080f608011d101bc248002c6e1b0000a0800d690018848008141914001208b3c71000038802a100000dc1b844803002573c0054457f940016080007f0367808026598c5400120273d000041ff8a8002408d540003e16be2c0046080032b1fd058804e0803419030c3c80f2720e6800161c2e9402de08221ef00079082f2080855100a074801a08038e300ff98806602194400b2080594d0117488092137c3c008a01d5d001741177280010080128f08a7c8800808048590205288034927cf0001e0822061001284801e08003130063d88078564ca8001e12cd5c0002339d180064,
  0x80017f03aafc8004080008b01b1a480420800a3924603080800801ef7000b3080280800125709bc080480c6b100026025f3400064769080036080124108c5548010a65fb4006e0b9e30001e8da1fc00100933b4013a080443b001e20806a0807957000e4c822e08004450048f080f61eb42400a8271b24015c080119b10d13c803e080a5d3001d0080280464d0013e01eb0400080cb3ec001e08003cb0082d880eaa36c84010608008510265f880601f141800260809cd90048ac80182a8fe400ba4a700800182ea2a8004208003371706d48024080044529704c80d808005292d260c802a5b7e7800a803b9480022080a39700075c80183de18c01c20322b0024e0999ec004c1d9004004a080463d035d38802a03b07400460801a17048648801408005cb01cac0805206f5dc001a0f7a680018081cce70001788046,
  0x28068006c08000d31326308002080010fa83e54801e023d5000842234a8004c0471300002080022d56c98c8034080033d00c09c80260800b5d18da7880c4086762700003080020800115015a54802a55d28800060280cc00701a3664005a081e60b00007880120807a05018624803e079ec8005e08085a3000b1c8008081fc090000a4801c06a0a400080805c330008bc8060080179501cc54807c03a0ec01e208009a913d82880a805fc4804ec080cdfd002000800608a70c004c0872b0900012c8048499f14000c02acb4003008007ed014afc804e080051104828881f415a090002a2a37ac002a080224f095f7880d6080b5ff005c7c800c08179450000b4806c5b410c000cc8e2cc0012093bd000540801ee30d4e9880020c645e1000004801e3c1c28004608017cb00177c807e6acf20005a08005ad02b32c80a2081056b0008b8801a11cb4c000c,
  0x80a0b500a4b480d2080040700d5d08012080081500634c817a0843add0003c8809a311a6c0014080010701361c804c08352b50001d4800614d618005a0800aab01a1fc80c808034a5002ccc82ca09fb6000180803a6d02a6d082580800493009140800602059c002e186a680024274a7000180f0ae0001e08012c101080c80180800053080017b4b0d7500aa0801505000ee08228080030503511080303d5eb0001664ad0c000c06cfcc002608003a10099208082023334000c69275400480800dab00113480260809fb3000968806c19a2d000405816d0003601a0340038255104003a08010c900eac0804e0801b31167c7c8012446e80003601b41401564c3f9803001daf7804c408004690036a080580802afb086970808007901000480800409022ba0800a020094003e023450001e0223ac001c081fac900047480081301ec0022,
  0x15a248005a0801c2b00d5fc800e0495b8001c08029e30701a08026086b1170001548016536ef80026db1a14009608000bf5f5ff0809a020e5c005a08edcb9000048801a01d9d4004e0800f2546302880420359d4007c08000c102fdcc803e0801a231994c0802a93715c0084080143b00ed2c801c080033500600c80080802975000e9c801c029ea4007a0280f0003008021f5002e10805e08002dd04d8d4801e8b5018015c080016100cc6080b615005c001c0807b5f000294801205a378001a080085900ce6c802808016b5119a9c800e08014e700846880480801b25021d18803a5c0dcc01862de328016e081aa8f001adc857808006f1144d7c80600800287005974800c08014590028ac800a08035ef0642f0800808000590353e0800c0b561800a008006b906c1988038134f380054273a7000940808acd0038b8805a08001070549fc80a206f99000260802f57006cd48048,
  0x1d49400880804e5300030c8012080008b3e90288050062fc800242e4a200030814040001c837b88000806ee48004208030fb001d5c801c04caac00020800907109d68803008315d9000158801e7ae64c001220af58004e0cec6c00de087dcfb0000a080fa0802e0701674c80980611bc0744d2e8840030081fd8700026c808255479000300857f410002708006057c54004e0805e31000318807e0827cd30003cc80202ef324002808043250036248026081b4af0017f08010080035b009750801e0e0c94001e0800137024918802c080062b3c70c080f02cd4a0000c0801c2d04d648801c4cd490002a5d3c84002a08002e300c9a880a20800d3f50e9a4800e63f338004c088754d000090802c08073f300a808801808ad58000a0801b6b005f94801aa1782000b82d4e3000b0080af09003850802e0812d25003c6c8734080074b0cf2a48052,
  0x801f9d0063f08006282c9c00367506780072094c9a700000c8066019ed8004e0803dc9000e1c803808006071ac89c801e12dac0001203757c003c0c6f040076080022d0d4c88800e08016130c1564802e08001cf21ffc0802a0800cb31446fc814a0800233c91cc8824c080024b13ca40820a5e986c01865246a002cc080015d03ab0880160806bbf011094802097937c0012ca8118001c08076f1005f40800e4766b4001208207d1000500811a0800a97456afc801608002b300b6a080360246cc0002af2a300018080130d015a00803c0801843002128802213cbb400060adbf800383fe288003a0801f1b00987c800ea351a80066080824901376c806a08018550282a88002080189b04832c882608b7dc30000488014080637700152080060ed854001c08c31f1000024801a0807c81000c3880100801741006be8806e0802c09007e4c803a080021d1f4628802a08058f101dd248014,
  0x42724005e080020b0800755009109010a38564c002e080101f08e848801451a960006c0801de10007d8800c0809f95005110801c01bb88002a0ccfb40018022ecc002c0802c3900138480520800a312460d8821604986c059c049d0c00b20dcad0001203456c0008020af400a60810d2100021080080815fa10008e0802a3d25b400120d1938003a2a9d74007a23318000120803b1103fb748034367164001e0800287180c48800608313130000cc8038080d4890007f480d2080d469000c688114080035b00979080a87472e000780b2ff0004c0802753055e48808c0db58000100801d4b0709e0805a08010c94f80e48066520aa0002608001f30187cc803ab599e000240619980032080036d0fcdac861204d4d002948be2d8000408060ad00702080440d99b80052080757700162c8042081068b0002108024ced888003c,
  0x800fa3008bd884a40801b91002a70800404b10800420474e4004a01d17000240800f17664a98802202dfe4001a0802d6100053080ac080001310114880680820fcf000bc880068b9d5400de08d2833000020808803a0b0001e081546d00024c8020093dba50000148022142e300032084bc970000d48096126e000012081398700034c80be0800fad00e8e08032082fe490007248024080008b0242ec80ae06d148000a0801c1900516c800276b94001c608076850004bc80140873a8d0001b48004080139d0194ac8014044504001e075860005211865c001e08003e50786c080180800f6b0104708054080007f2566c880f209916ff00001c83ee080353307c308803cb0595000de2932ec01227a35d00042027eb40220080975d002e5c806c0800829004d1c805a08017e11dd4e080144148f8002a08002f5004d2c803c1c1abc0010083cf2f00009c801e878e50006e,
  0x8001fd05f8508032082f7cb000094803608001c1011920809cce6c980036098624075a08044d7001f38802408001eb0168008066027c3c0056080095f00186880b408005ad2cd560801012030000568f3f5400ae0d59b800220aed5c007204bf900008028b4000760809f7d0030cc80840d27bc00200801d4b01a76480060803d79001d80806a0a3e0c00181b3a2c001813a2ec0078080035f00c72c8020080a71500019c80960819d87000cb0805a643024004e0804b77014f2080a808003df3312b0809a29397c035a0811e57000a9880ce221e9400dc080673f0005f4803e08011d70034a88072086b15f00007c80300c35bdb000004803408038a7006d2c80361b618000c20801c4f0057dc80242dd5ec002a0df8e0001e0ac094001c66b90401325e20a800060803e6501ef3c802608003b9005530800ca782f800dc1ecc6001f4,
  0x807121002070807e091e6c018028e2c400c610002f5057288824232bffc03f6080f1370002c88030a7eb08001c0a9c20009c019ae800a80800c770052388006349d64003e0252b0000425f5d8001a080b465001874801805d31c003008010f10011ec805823975400840802353001f5c800808001a302ec848120994c1c001608002dd03dd1080140389c80028080830b008e08804808096a70003a8801a020bdc002a0801723000c8080400801b7f17ee0080d208002810db5948114083907700012c8276080ddcf00679882ca18000111288d481fe902da8003c0804c2100c9c0802408006830b5338800804e418001856c488003adc1acc00200815cb9003254807808c5f0b00001c80a0080377500cc54801a03b0e0001e080071304dc5480160800ed1003e5880502b52c800120868d7300016c800c08090250029548012081d3db000218800c08013df0030208058,
  0x80166900f3c8804608065ff00e4cc8144080227300f20483e608001b1014ac8800c080de83001340801c080021d0172c8800c0808f45001c50800608015b504f9bc801a0800f252b0b70801e02dca40010049c14005008037010784248016479c88000808030bf0010b8807608005ab0029dc801e080a8e500099080024625bc00367e7760002808037d50005d0802c088ac85000068804c656e2000325684b4004c2517b4008a080160f00c4b081140809b9300634880800256b801c0061d2800e608095bd000d84812608003d702c3b0837e080013d037d74814208009ef0555f0800808000c508001cf0337410022082952b00006c800c08017a500d20c8062090c19500002080780806989009050801e4e4ccc0010080979300510c8054080008908000c501d19d001a0800cb50295e880540801d7d0273b08016080049d00adc4800808007736f5ffc800a080095f8fe380800605a8c40096c5ae28006e08010e700df94800ac15a380054,
  0x2ae9800d2032bc4001801a45c001608001fd00a998818c08003f509ee808008a157b0001008000610800907024c910024080467f00034880020a2ca4002a095516d0000108028080002516cb60805002e34000220807b3501350c82844dfeac001005f904005a080013703cf6083980675d001ea08019db0726fc8014081f579000094801629fb080014087806b0000a0805802b950001e08016970106ec80144e6ae4001806aad400ac050cac004224bd00005c08005cf486608805a082a42b0003c4802408005810058b480520800af10426a880849d61a0003207b784001e0801307011f00809c383a2800160bf87400120d1238000c30fa20001e0f9e3400540800fad000f6c801a0911680046081023d00030c8014080044f01df7480f4082b4a700071480967dc88000260804031000d7c810c080abd700029480e00aa5cc0252,
  0x1f8fc0030087de6d00003c801208f97390000188024080413502c2508014c575c8004e080ddc500012480fc01d384004c46134c00840807baf00048c800218af90001e08babc002e0c7c68004a074aec006413f5840038692314003ccbfb9c00de0800f9500e5488084080019902b190809408002ef00a6c8800c080013908ff1080c80801c3d00e9e0841e407d6c006601e25800620800a31298fe4800c0ec414002204e73800781a9a4800541b5a60001a080025901c36c80b20801c33002c58808a08001fd0074f4801e08000b3080015102d9d900121a28fc00aa0eabc0000608021af006e9c805ea0a928001e01aa2400180801f91000f0c8024080358f001ecc82f00822f87000e9c814a080043f08005d10063b100be39dc44003e019bf8001e0803d3f02707c801e080303b001420800a08ccd3900006c8042080105100652880c208042c500700c82d6,
  0x803aeb007664802e08003b902a00080201dfec000401233c0003607d4e4000e08025190005f8802e084dec0006383fd000120802033030abc801e0803bcb0021f08032080070904471c80de095a50000a08000bf02109c80a4080116f00307c8040198dec001e09bc880008081e99b000118800a08a3cc0032019870001c0835e0f000378802a080b74005c080017f00b54c804e0802da10025d081540800259080031302f9b900f00800175080026906a51901e008013493b69888296b925d40094080e3ff00120c802a080018d0518a0807a08001f745229c80460800a210b7ae08146080013306002c80c6452998001636f894000808029210667ac806a04c218002c0801271005da0803c08002b30063e880dc78b190001e080f5990001bc800e0a7e9d100000880c010d8880004081227b004950803608003473fcd1480620d84a0054436f79800a408026650b4010812a080035b08007db004e8500c0,
  0x10b2c4001406a41400160802db500a65080aa03265c007608001af080064d010771004408017090024e8801008000fb080011b0bc449005649b9ac017208054350026e8866c0813c0f00090080062e163400140801837008d04801c0983c4005c02e004001e82cc60004008000a302df6080085eedd000522000dc007279e94800540421e0002a083d4b3000054800e08000c79c767080180c58c000847f80e8006c290d200078096273700001080129664b400125bd5b800227ba4340044080062b02ce348094598374000e080028700cfc88048080355100cb3880124991ec006a08002f90126f0806808002bd24f4c080fc080834d00024880182a1b5803cc04510004320800db74c05448004080479903593480060ec7d8001a080004304093480045b9f5c0056080078d0082a0801c168a0800360c543c003860cb3c0018,
  0x800e1d02f6a080f8023ab003ac156f18003808020690499b88108081870d001fd880120806fcb012e6c800408003b307cf5c804e0800665053a30808c0801fd3000a88802e44beb40098081620700071c800c26e81c005834e93c000e733498006a38a48c0018343704006003c8ac00fc08037f1026f4c801a1c7a880174905fb0003001d4b000045c506800600800199778218802c08016d3000bb0806c08121d5004178801e567afc000a080017b02b45880e62e65bc00f40805c75000bac81dc080df330011bc826e0806bbd01368080260227cc000aabf3600018902d9000d8080144d000b40807808001c108001cd025351008a0801b3104c68c8042272ad8005008155f5000178804e07e434004c3fbc94018c02634c003c0801a1103a254802401a43c002c08003d74c5b2c803a410340001a080274d00127c800608001f3068f00802e,
  0x8071fb008b60800c080cb29000e18804c0fe9d000a24ba26c00cc66c12c03e6bf14e8017a04386400cc0805cd700095c81c8131014004e2d44b000040802a8b0cd5188026081fae90006f4802204b8b8000e0800c773013b480280800a619563c4803c38cacc002408003c7022a34800ed688b0007c113f88005a08001b1064be4801a0c6790008e023d0c015e0808ff90099e8803a08003f100fd2c800608172a900082880f692d2040096080669b01572083fe05decc002412301c0010080011b01599cc01a0808c3b0084f88072081535500022480405547e400320853eeb0001c0805a08274e500034c800408003fd04e3b480f609961f5000018801818c16800b4080157d013f808066080aea7009a2c81c2154170000808029f302d62080300d96c0001e0806511001a5480120801a03006760803c0800eed003ad8800c086b58d000050804e081e0f10004fc806a,
  0x89d18001a0bc05c003408437db0004d480080bfb1c0016080250100231080020805afb01310c8064080045d0117b4808c082e21d0004fc807201fe980018388fb800c434ea50003808012290a3ae0801c080011514632880d417440000b20801ad5001aac801e0d9b600060080061f00c360800e02492c0006080c0b3007108800a080006706fd4480d8080306700b49c802402745c00d408107d10002d4817a0801df9064eb084bc8fec78002e032e14001806c9cc0006080074f013a4080544f4328007e292dc4001802382c00300800665392394803008006a10033e480500bca553000004815402a5dc002a08000530800935034ad100320b0914008408038a70511ac804e080007f8996a8808e90084c0030080649f00774c800802aa34002830cccc0050082f4c003c0802239000a6c803408001511f82f48054348e1c004a0830e950006d08048,
  0x8012cd00895881445513d0002602783c001207bd4000280200d000263ed68c000c08000ef4843c4802808016750014dc803e0810061004cc080600803a6703e90080040d3a5800025f91040030117e3c006408017b300207c803e08021e50009508058080626501c4a080740800b47592828806002043800d002689802640206d0031e0865aa300018c8246a7c5980144073ec0002c1aeb08000a0809fe500621c800c61959c001a02b2c800340802359000720806c0803d7902f148806e080035b51f194803cbbcb64002a08d8e6f000020801e080010d041f54804e080024b06218880840804645000340800608164e90002d48010059cdc00141202a4004e0800827028fd0803c959198007608013d5004164800e080003504537080a8115c0000be191b2c000808005bf003d0480aed01ba8046008000590800469070cc901d60801aa70336a48082,
  0x8001850ce39080d60711fc021e080037103b7e8802843aad800860800137055f2481ba080016108005d500b749031809d1a09000018800c081bec300051080140800f291d4ff8807e4fdbac002a080f5c900195880ca01c7f4002c14491c004008bbdad000084818e08001f7025850801808007610112c080120452b40016080184d00d0508056cf7c54008485498c001610000350a4cd08038080d5770038e08058080062f007ef081740a0a2800329085e4004e08015b5004328801004baf8006e08024cb000b0c80040277bc001a08e603f000010801e081051900028c804e380788001608010af0820ec803c0a1fcd100000c803c080016f080030500bdfd015c23d594002a080d9eb003150863c01a388000c0810573002ac0802a15065400860800503003920800627cb2c00300801f01000b8c803c092614000c0800e5d04dd7c8054080da510004fc801886b36c00a80800fb505d1248082,
  0x850fbf0000bc800a08034f1000f48801808004ff0058f880b00b4ec800c008048ef0429c8821408001f70dc3508026080a6490051a48046082b693000078802008146a5000c988034080003b080035503e011004408011a7001ca8803008009c749d6f8803c08001c11df510801e039db4008a0800dab0b936081720506dc00a4c9df6c00b40805a7f0044bc801c08a900f00003c801e080df85003d68801e2e9f8c002a0800829141af8804206b694004808000170aad0c8066a4a828000c03a290002c863488000a01e4d4014408004b100357c80c895c774006003281c00fa08009eb01f8a88126084174007a08015290017a8818c0801f9700118080640805705000618804e6772d402d2080059f00a25880280641b8001e080006d0bc994800c034d1c016a0803d2d02140080060800883b6407c801c080020900c36c805008004c10160fc801808f32400106cdaac006608018f502b2008008,
  0x1f777000a02c91f00008080060d3c5d20807208227b10001ac804608000b5080014b032671000e08001c16be624801603793802340f948001280800d030e0dd08022022ddc035a08e4cf7000018806e4ce2cc008e080577d018b4081860ab81c0030159c9c00063f88980002080008303f8a4803608175e50006f8801208064390009dc8024036d24002e080203301dc70804a080d9f7000ebc80361196b000c608091f300df0c80ca08001e708001eb0cb491006208025d90074cc825007a93400b60e31e00126080329f019a4480040802659000714802a082ba7d00058880382375a8003418ed60006c0800557012d6880c8086998003008005292ceb588138090c90900002880f408018a7232b00800e035f44001608b505d00007880260802cb30275448028080067f00f9cc802c0a60b4006002d3c40310b88c3c00b402ee84004e080003d092220801242a6d40050,
  0x80109d04bd5c80900815c7900183c80420800745024bd0804808057ef00bac08056080094908d0948042650b9000960801b2310737482ca0a7b90010e02e724000409b9e9500000c800801c0fc00760819903000ed08006080c1c3007fd48090080d82b00077480480800eb900281480b49158ac046408204bb00055480181ae574001e080006708000b3194b890040087426900004880240805281001290803e080018500aab4801e0801f391547f8805a080079f19f1a48016081f0bb0000a880209261f80010278e68000c08048f7021000802408191690002b8803c948b400032866174009a229c98010e0e22e400f2081434700221881780807c670057a8808c08006ad08006d9004421001852db30007808000e3010a8080300802f6f0008e0833008248110010c080040800265085d8880240802ce9041df0802c7140380150081251d004138808808014b70085f880240800f6b5998e0802a0c9d5c003013194c003e,
  0x80001f0f4d44803608409c3000470806a080013792fe1480ccc7f7c4002c089b8d300002c814a0211b80016080007f2cf75481520af394100000880540800c61012b80812c081d18f0007b883be08001a50f396c8068061cdc00063d1b70000a081c05100012c8012051cd8004a021604000a0318f0006626efec0018196c74007e080316d00772880a40800419039d108064080015108001df04ea09006808002690bc4c880300636c801240806e89001bf0801208002f90614f480bc030cbc01e438000038637d481c201b1f8004202e47c00020800133060400800a08e896900003c800e01af3000187a4fa0002808001159223b080600800fd1139230800818c3800100080001d08001eb1a208101a0080134f013b40808276056c02c02deddc0016080bcb7000ff0800208018130009f480120bc4080028080da15000258802608003cb0fbddc801e080e4d30004d0804c3426d80042,
  0x9e8b4004c05c1cc001e62dfd80050080025700ad7880d6084c6930000cc800e0eaca0004697599c00320803455001750812a0e2c5c0246080189d003d50802008002cf08008c300571100300a4990003416abf80080026be800b208019b100fe4c800e08003290e876880460808a4900cdbc800e1786a00034c950b80020080538f000b98806408008dd013b90801ec9c594004e1d83c8002c080073717194080c4133698017608021fb003a3c813e26d5300282081286b0000ec821a08068d700022881ca0800463003944803603189800b20833d4900078c8026479de8004008068c5003a08801e4105a400180800dc912e574802a611958004e08039e50606cc801e0800cf10779d0800c0801a2300115880200811a8001c7c6140006e11317c000c080055700a844806a027bb8016a08304790003ac80040800bfb00159c8042087563b000078806e,
  0x825fe50007e082a20804c07014df483763971d0002008611990000508018084a70b000040800608007450db3bc80220230d0005008107770005b0801008058f1000a50803c08006df00b928801802bc98006c0838813000750805a408f3c002ad48f3800380800a99a56518801e08009ad0c13cc800a4af088000c0c087000424410fc00c808ee9d900001c80640807895000324800208aec85000050803408002936c38e8801a02442401f6081683d001ab881c408011e706c5608084314428004204289c0052080003b0800239465391002611e3c401a808000b303912c83325676500070110370002408009fd2442a8801e090f90d00003c8072080260b054408802c082997b0000d0802a0827ee90001cc802207b67800861d91340016d0aac0000e088935700001c8010070fbc000e0805da9000ec8801c0803229016950805c0de02803fa03c48c004409437c0030,
  0x2525400740800b290044d4821ad867800374080007f0841b880060800b2300154c8018042224001c0c68f4008608575390000388010080010f046758808c0801b7f00262080346edeb800060821f650000e48072360048003083cb3800e6039ae4000c13528400344a9d3c001208017412696588042080022d04121480140800c61126f7c8070080048b2ab0ac804429131c005e08003d117c298803254ed34003c08021e500074c877807f71c00180801273004e6c8036050880002047ccc0001008002bd00e2e0805c0b1fd6b0000088028080011b042d68807408003a1054af08028aa50e0000c0803ffd008e08804808000e50181088008d10ee80096080450500634c807025c14c0044080a98500094c803008018b30d01e480060803bff000e9880a60323ac00c0080006102b794809808005bf02689c81c2081045d003e6880540800e59013c00806a0802cff0197dc8126,
  0x8003c700ab30801808052090061e0806c08002ab1cd298801208ea011000024801a080013709f1d0802e0800a8507e57c800208068b10002b08012080028314e75480ee01adf001624af85c00260809cc1006400807808024cb00131080181f5520006c08025cf0058d8803c080281f0846d080060804f85000394804208003719b0900803a8c514c0014627e84009c045d6400ca0e5998001e08005ad01368c800c0d6f44003008026ef038e1481ac7b930402982942f400bc0805d4100035c82f808002590800841006cfd01c43808cc000a10bb88000808147a100011880280801051004998802a074a6c00e4027f9c00261efbf000060800527295454800a1da6300012039a8c008c08013871b2b2480841e295c0012bfa268006008f73800e2080002508000df0a9d35001803d1f4003c0800f4311a93c802c69deac006c58e88c009a08000c108001511494a902ee,
  0x800e6b0018d48060080050b00d57c80a808007b503d394802a08170e9001c40801c081bc370000d880320801d63027b74807606ae7800aa08054190002bc840e0aafc3b000008809008042e300d5c8822808019cf000b388004390ff0001e08095b900531c80185c436c00aa0800283080031300bb110046043cd400120be6e0009e5ee00400161eb1a8002c08180a3000da08040080166906f660802a100010103ac1480124de21800240e71e0000606336c000c080288100327c80c8081047b0001e480460800c5f007860802a0801529097adc80124ac9b8006c0228300018088e7f5000060801e3a66a400600c7ca4000808a783f00002c80400806f4d00c6e4808008e546500001480523b2bf0002608006df16ea548082abc660004e080005902d8dc80b0080204d000ca48004cefc7c03ea08000e90ba2e88144080535d0027c0801a0b9474007cbf4ad4004e08260870005888114,
  0x805afd003174800c0803be10399248066080002906efd0815c080dd2300013881fe0e13b4009608090430003f08074082635f0009b8805a062dec009008003fb02b1d480661b94d8006a080031d01be7c803e080245f0b7488809608001a3008f9c80e2083e785000198819e0800eb9020c34806c08002811b8ab4800e080d6c7001138801c0f996000080ae970002ac79c54001e02a10000700801a35000ba080800eaf2000e80800233007d108024083ead300061880140800773002c6080a808083ff0057508078080035f05a8e0802a0687a4002208d699f0000188006080a52b000924802602a07000ba0811fcf0024bc80d802cf9c015408000e953e56c80fe082409d00035880f608011d703c58c81c608017cb006d508012025f740032080230300383880340ca38000a8085a443000030802408011d120b0688086039b44004e0800f17017d40800a080775f000b0480080411d4000a2437380032,
  0x801d9f0c6938801e0b603c0010039bac00844be514007a0802069004e8080241000029b47cd88066080041b00556c803008128e3000cbc817208003731af838801408000890d1600808408037750076a880840801ad708fbd08054036988009c080259f083050818462a528000608000ef00ed54806617acf0002a1617540080075a1c003a52369800501896b80162081be3500055c8012083f71b0000a081420805cbf0172ec804e01a04001c40bd838003408045ef000510800e02b52c004c06c4ec0092035d6802642a62900046064e8400080826a7900008c8184371e2c007a01ec0800a201b98c00100800295014f4c802a0804541006ae080260557b40016080018d080047f01b19900c23702f40024090484029410c35401303d4db4002c08161a1000194806a01c3f800a40803dc904642080c46993480042,
  0x80153d0c8c1c80540811603000234803c01aab40032d66220000a10bb0400d814b374008c3d2c1400462c1708002618f5d400f608015172cc98080cc080d37b004dd880c09d99280096263144008208002e7011d7880480d1208002a0389ac004a03ecc000900810ad7002ea080480f2d100006080cc41002a9481c009e27400722827200164081213f003338807893e8b80040593b6800063cf7140042080741b007158809ebd144400c4080098901305c809002400c0084098a6a900002482f602e700001c09e3b800720802627001c4480420800e5d006ea0803655d0f4004208001cf01c2f0801e081b3dd001734800e08ef48001e11e91c01080800137080067f010e5d001608002511c99e0800e0b41fc00060800de500110880460259a4015c0801cb7009ce480fc080017b09441c819e02f1000014,
  0x7d7cc000604e6d8021208049370008fc804008002f50211d4801408207fd0002a4803a4968d800200e3a28001e080194900cfdc8006080062f093d0080a03339c0002c0800985064388805408140dd00224080401cc740010e8b418402940853e3100014481400841387000044801e0398c000a62575bc00f207a5d0006c081bb3b001468819609b70c002c4d3edc0006080062300b3f8803679d734004208582fb000088801e1413a40010022bb40090063e1c00541aabac001a1c22e0002808009f5030690800e0800359080038b01267d021ca4bc9c00461e225000186d7a000020080015102794082560800e090052d48476080028126b838801e025edc003c08149e10001b4800a08013d500ed60804ab31bb4001608003fd1681e0802c63adc8001008002950124f8805a0800095080018d1e486d00aa080115f000e60801ed5e60c00a0,
  0x5e32a8001220e284002acac4d0000c5493780018080007108000ef06f70900ba043c440060488ba40078048c24007a0800b0300883080346f0618027617eeb4009c08000bf08000d316a5450014080c9df00062c804608d27000e4080138b023268805408001336de6c08002080184306383c803a0800acf286b4880300807e7d00679880d208108c100021c800808060f500653c800608087770090f88040056718002c16fe7000420800ac12f819c80f60813649000ca080ba14515400588830140114081672700101480567660d8003408022ed01b600800608004810306e48054073cd4000208022910019e880b2032034014c08010030041d48010080005903152482be080006703b91081a623cf1400240550b400221223b8002c08006df214780803602f5c4001e08008291373088058080142f036678824e08f8a6d00001481de23c7f0005014a4d0002e,
  0x20e4801f2080a09d00261480420801a89000ca0808e0eccac01160803eff028658802e1242b4018e0809b6f0004a081500356c0003605a9dc00580c042c00680460e4002e1b95b80026080d06f0041548028064524003e03d9a0004008c914300006080360df89c00180803b89000414804e0801f750a3cc8805c08002f900ff1080100b0250026c08532790001a880060ee6dc007c03588c02a008005f3008c648054aaf964005a0800f4d0081a8817a2103fc003c4ae1340044080214902c59c80d2080124709d1c0810894bcb000640800eef0024d8800618ce6400bc08023b10023bc802408159ad0008548072083012b000058811e08017f309f3b4803208272990003f8801008008c3002418800e08003ad07ad5c802e080891100e10080308f7ae0005c7e9c58021c082ea8f00005081260bc474012c08006070f18d481080b8896f000004809a,
  0x80de7d000980807008008bf0025e0800e08b5a350000a4800a0800427008cd0800c0b5e7800480804c1b0011e8802a5d723c017c078b8c00f4080758b0049bc8084c1b63c002c1b56ec002806a7c4001e023d78001a080bc990002448018080010d019d9c803a0804b0b001b908002081fbb300092c800a080429d052ed8813a0800dbd00196c80220816669001200812e5a5b84003a08002e71481d08014080045d0348e88066080086901801c801808040b700068c821c01e8a40250103c2c008c01ba1c02da0898243000078814a08030fb000744806e081ddd1000758801e0800d8100e074801c9b8fbc006008006f700bd0c800813d9ec001202d910003a029eec0018414864003c03c3cc003e080051b03e66880b808010fd000fa88060ca2e8801b866cef8009c080424300a0a0801808014cb034db08030080371b037630800a08024fb05a3b4803c0a3f44003e,
  0xf6d380054080036d004890800e080006705c524800c08004bd00350c808a08018df007b3880401c141800320800527080044804c083b8cd0000cc800e08001b101c790801608c017300005480360a9cc800900586080062080030104971480ac689ab400247b9624001408075d1007fcc806008001d3339b44804608003cb06c36080500800d55158a4080040e6b08006806cc08001c6cfed0005c82b32801f008000bf646998801808055630003a88014089660500004080760800b3f0024cc807aa9dea0060402af1800bc0803c11036a608028080006508002930379b1000207bf74003cc828d4001207229000220e9cc4001208033c1039e2880382d9ba800f0080dbad000128802208134810006fc800c06c4140012080016f0b7e288012658ca4006229a2f00018080142f003d608060513160025202ae9c01ba01d59801f8080092305e638802c,
  0x81a99500012880042157c00110089f47b000020801c1576f80008609ed8030c08005bf00d8408066080175d003eb4806a5c54a0001e805164007e0800d211b43088164203320019c98968800d408005294355c0807c0802881065c5880865345540076080096b0022b080e6080358100c97c80302d37e4002e05c2c80018080008b080019904d539000c08068690106808062089aa7b00001c802208f7d1b00004880c8878b48010c07bed002fc141ef800d0080038b534c18807a1a8b94002e1f6b48005c71e910016e0c829c01445f46040012ac5e1800400808b1300d008805a4f083c001a4aa7400034ca9968013e080040f231f54802a08e0291000018803e816914000a08039b30004088006388e0c002a0801c811716a880f8080769f014d98800c7635d001a20800c5b1ab74c834205527800aa080801500028c82fe,
  0x804a390023b4811a0879e4d000128804e080024107f2ec854401adcc001808004a3003d5c808037d8cc0018862a74004c0823b850007448062080068500dcd8806009fab80130049488001a080930b00b0bc8024080a22f00206c80280b2d7c003c0b9ab40020081140100041c801c08027c5004254803027300c00660301b000180800013155dc0803c05ab580014080122b0102a08012082bb2b000b248078081dd5900094480060da0000016080031308006a100828d00120801a69000e70800208004e16dbbcc8054a042340054049364008e24f54006c60810e1f0005ac824c0896be700002480320807f8d003808800a0805917003a2c8006080555b001728800208002cf00b734801c09e4240084713e14003208025e100acd0801801ea40003a0997bc0038083221b0001848006080125f0059f080547646080018080f60d000ab8809c7cb9400034034ff80008,
  0xd763402d6080005308000a3076dd10002a6cad4002a0803c85008bb8800c02d3a000a8089081d000070800608018fd06a9f48006408bf800f00ce9180018a9a068002a9b43940046315df8003c0803c5b05b770804808017090010808138080fa2100057080bc08058270007188006080083f00735480ca0803145006e28803e7fe76400b2082e5bf000168800e033b2c00b80f7824000e08196e100085080300800e09019190802a38bd24001208001af080035504c3d9000a08040db003804804435e16c0124081be290008ac807205ce5003f608016eb0d97348128327f6400e208066f50176108026080259f0107548024019bbc00d008156a70018fc818623ecb000020e9f5400820801c2d003078806c0820a890003908038081228d000740801035262000680800a3d001e108018080f9710017608006019ffc004608086b30032e8801ab1c214000608018f500bc48801e,
  0xbb85dd0000048036084d7530002d88010080074f0080b8804e08024bb0ab15c803c100001dc435b4801208179ed0005a080147285a8009ac050c40018cb6cac014c19e0ec009a080e807001bd8800e38f95400881464e404ce08182c90009c081b608000f10c1bcc801e051468001e080cc0d001f8c813408023e3002594806c08003cb74a424803c080038f0ca3e480480bdf740040080621d00024c800e080030500558880d208f1aad00001c801ebfb0780004080113900147080060800c95164ab48002049480001e08027190d78fc803c0803c35052364806608008efbf5700802a27692c00a008010c135382c802c0801edd00a5ac80cc041c3c00c408019970ae33c800609aa28000e080329900343c80343374940002cf00e0000c080033720e3e880900802c9f018188801e0fc80c00220800dfd0effe880a2080041903d2548032080002b48e6008006097f54007002a54c030c,
  0x817603001938805c059830005e11fcdc00cc08d5b2100002482a003b66400cc080353b000ef480a406420400040809c2b000f9c804401f6e40066080db8f00382080120b525c006c0ca3c40022197d600002073cb4001c21750c00aa08cd50016e15842c017208007d30328b0803e08019931b4f0481cc0800e2f00155480361623900012022e54003cd9ddcc003e08011d700d298807806299800220808159000b4c803208018d102c6e0800a35cafc001a08004a3062dc88018610ee8000601a07400580800265005e5c805a088db1b0000d8803e0800185012fec80060805d5b00ca30806407aaa801b20826bc10000bc835807abd403d491d00c00960801ab900398080040634c80018047fe8003212edbc000a080007108002e70cb5b1000e080085d00740c80100926f1900000c801808018eb00267c8012080025952fbc0800e,
  0x214e24005464a484000c080127919d4e48036081b3a1000bd0806c0801db7000798808415efd000080801d4b0008e0801c08004094b8d18803e102de40046080029508003710077a1006e0804307000d3c80280dd1fc004e08005e7661548800c0800035068a00806008023330bbec0800c080001d080059507f5a900360802b6f00114c8030080008925a73c81e201f3b8006a22d97c028a0840a5300019080040802335013ba880801c14380034504fc0001a0802681038f2c8012645418005401cc4000700800049080006b180661000e08b380f00001c800a422670002a080023903eae48048080138700a5e48014080f66100188c804c0800883192054800e15f55000c00801145087d30803608021e5000904815002206c00220800bf5115f20800e024a3c0016133518002c074c000004908d1800c00814aa900013882ea080023b196c848018080fc6d00093480220f4170015606345c004e,
  0x40fec00020805aa90042b08028082b849000600800889adf0002808008f98ce9208020080406d0021a080d01e4ec000800800593009dc0804c080016706928880780806b050042d881080fdb480416080c95f0037ac8010049df4020a1eaa88004e08002ab0a45ec821e08032cb0017f0806c0800449003d18807608084cd00ac8c801a0822b67000148803a19173c001e080031db614c8801a0bbb14002811c124003e080080f394d38801208007ed06a26480161c3608002a0800f7f003234801a080244d001970802a080008b095fec800c18cae4004208000ef061180805208003ad02dfb4806802ba3c00460816249000180806c9a03c8003e0800287b132fc82700ac33400ae094785300001082a66a331c019e1d6918012003852800e401f2200018050210002e2d0a14004e0fd4b8002a638e2c0018080022d02fa3c80300c3b94000c,
  0x715f801282cef780034080f47500627082240800dff56a128822005617800b608051b9005bfc803a18907800387ab1480028636b5800066bb71c002408212db0001a480180220a4002c080016701d17c800c0800463003a348022080101f00321080420800251006f54805c11318c00a8c3e5c400522d7320008408018d70079c88056081634300049c80fa080e0b70007f88296aa49ec003402184c0030080076d04bf6c80085a715c00c60800313189c08804c081b03100027080540d9de8003e371f5404ae081ee570009f0800c11bcc8004808016550f74e8803206d2ec001e0802a970024f880482217280040b7655800f04fa0e8002a0802ce100128480080232340006080042500f8f880d0080040f080042d00cb5900200801693050918802202b53c004a0800959010670801c83065800141fc61000b8155b200006,
  0x2b650006635d324003002b5cc004206438000120f668400c00ef904001201ba68003e18e7ac0036022c1001685000002aff216c474080a04f004cd88034080032b1dd7b080a8043fe00270080066503a0808008080222110c1b0805208016f900c45c8080080b52d00071c800408d63c008020e954002a08025cf0189b0800408a68eb000018805c08008710124308070025b900080080018555343080580801f01000ea08002080050bc7b35c8016a2e9d0005c08002a101c508805e73f70404ac080010117d9ec803a08b06b3000030801e072c6c00329eb0f0001c63a7b8003e0800a6300221c804e08001c10b0a4080c60715e400600df60c00040801d3503f15c80020871ebb000028801c410d30020c9d851801de08001396d392c802c2e0b14000a0800e2f001a70806203ab04001c0819517000a8c80140769e40052,
  0x80056508c49c80ae0810691000a20801411958800820824d2b00081c801437114c0010056a5400120800425009d68800c0800dc90483f0800e08069b3019aa4802e08005a714e8a88008080042d006628801008077b9002628802c27cd700010219db00008080a7b10016c080600800577009c8080ac81af38003c080017b080023b03e851003c080013366b7788014cb7050000c0802501000ff8802a083070900032c822e0944d80564081f16f0000808186556844007e8133980022488afc005a0800b5d0037808008080013702c33080180802593018040802e0803b5904bf3c801e096438003605bddc00120802629004e18806631857c001e08001610fced080300571b0000c08967870000d88030080106906d548802a0977a4300002480126396c000300efa60000e084211b0000ac8022080dfc700060080569e8a3c008208000c5014850800e088635700011c8054c860d4002e,
  0x8007ed0034b080a2080016122706480386d996c0036080871f000c1080101382100014080094f004358800a100002b84d6a4809e0804165001048806a02c07c00c20800a6302aa008040061980004e0800515422b7482be080349101c06884a45c5620002a14363400ba01a868000c62fac0008c06c098001e379b8c001c02436c003e080035955fb68801c080622100de0080420809b27005de48062080004f0b8838800c1281e0003a080bdd1000ef4803e080080f23b550801e089e9bd0000c480040800dab00192c805008000c5667ef4805a4bed680040080003508000430a67b9002098ca980006080017b028b7c80340e80a400143d6d5c002a080c1150001e8802808006b9087c4880380801a8700f4d880340800db70597c0835c08e49f5000068842a080051b35dec480980809c010003348048047c8c000601d00800a208031ed0458e4805e044ce8003c02331000ba,
  0x80187f09802c8004080134f2d8cc4802401a13c00660f07f80054080564b001c808054b4a87803360241bc000e0800d2d51f05081189ef6a00030080169705cc40807a08011ab1213c4801c02615400920807939001790802409dc2800b40f25c0000408005510048188042080155f02388c8078080067f005b14801a0800071080008905de314036cbc16400788578b4000a080b9930008a0800608000953a0c14800827e02c001608008bf00fca8802008021fb0074d880960807a15000de481960802597090b40800e0814bb1000efc86ea0810213000c70800a028644001a08030550006c880040848a9d00018080d821e550004215af74007407b124000408059db003384806c02bbcc0014131fa4002a27ba98004208063d9011a44806401bc9c00020c3bf80024080d823000670804808020270092e0805208005db28dd3c80028383e8002e080015103fbc48066,
  0x2efb800280800053ab4de880120801871008a3c800c0800eed01d754803c050fdc004e0871ecd0000a88092080112d002714831c361b5404400804fff0298e4800608030cb0429b08028035a0000241d09e80044049fd000160bb4f400621e28c00022171dec0020080003510252c80640800851654714801a080b8930071c0805808007370075f0805c01a248000c080159b000d40800a1e5de40026093760000a81f27c002c08003770046c48028081ec0b00011480543ef0ac051802657c002e0800d8159e470803833f280001c01a028002408000df04f800802a081a23100021c805c02e9cc0012083180100019080302071d000f6080df6900265480b23343e00030080080500d5c0800e08000fb0800481024f4d00ba082e9a90000508096aca954006408000c11ce59480d40802fd1012adc82e60800e35027258807408000fb0420e080364344bc0018,
  0x803d91026ebc809866af84000c0823b0f0000bc801c08026c900cf2480320b1f500028d7b14000480806d6100711080080820e0d0006208136081cfc0026080b6db0004d88022036c0c001a3eec70006c08046b100d9b881c608063410170c480ec08050ef00218c85aa33ba60003c0800509020c58803e08c7bc10000148034080974300048c806018ddf400a4041074002e08000970800161053d61000c0802905005d48804808006f7008928801218bab400187ca52c001208118a300468080060803c35000dec8056b378f8005a03f7f40054080026908002e3049a750006243fa0001078ec4000201d0500001677b1ac011c080005303df0c80c00801d410017fc80640800e750e61cc803e0884fd70000e881ba08014b100264c801e06fee8001e3cef1c0012aa2458005c0800d8d02bff08010127230002013be90000a08001a50d422c8056117070000c,
  0x8df7c004608077ad012f488030080036d08005c900c9a900560805e0d0002a480220804e1701a058803e143444006c45562c000a092f70900003080480a60e000a82fa39000681a96c0017416bde8024a080161507edec80260cabf800400197b8002a48f71400e60815d450022a8802e6737ac000e019b20003a080017f3d479c801a02699800340cd410006683cf7c001a08001cd00e230801e080919d000d1c800c080026b012e6c80dc156abc00c6038148002a08008f501997480143e1e44074810d2d40038033f04005807fd7c003e08004d5006d1080a20bb6365000004803025c2a400189851e400060800eef002710801c08007090082f8801808002bd4ac628807a2ad5f400242213fc0076080253d06c4e0800e096fd400c0c4ecd40058080078b919c1480080197e4001eca0238000a,
  0x8000e906478c801e080089f8b39e8802408024f700268080b4414ab800b40938aa5000010805e0a3f2c000c8fd9840006080015101563080080539c0013c03bb080128375758035a080220902f054800a0800abd0018f0801849da0000200716c000e20800119072d44801208000e3018a98805a2bf3d401467c88480118080366b000be8802c80429000100801e89079bf080c8080ad450006a08058080160f00c0f08030087ca930000f08054c81d08003627a65c001801d4e40050080004f08000ef0abfbd002e063ff000500804d8d001a508022081b9c5000144806208001bb1d2568812008000b30533488358080099b00553880740809739000730803489f5c8001a1a2f24002e1221a800360af95c00380457dc005402725c002201c830046a87c46c000a0800d010cce288012080008b2230bc80c008015b50146ac80022f44c00006,
  0x7c2f54007a04b0e80088b7bb380014163c4000a60827b3300006c804401be5c00ac0e433c0248080744100851c81d80c5184009608011054c2e58801205168400b6081d5eb0003e8807818c9c8001c020550002a0800295080030500af15008c0800f7f0b2d2c801808003cb005d4c81980b9353f00000480580800b9938fcac801808c3577000024803608004eb254688809c080edd700042080440801f5104e6f8808801d058005026b658002e09e75400180b0fdc005027371c003c08537c700010c804208067ab012c4080100c2e2000e608012b9226d8483284440b401e2100540017e1826ac001a08001cf01f2508004a2502800140801a2302302080060854437000314805e0802ab900bd18802a08022b7000c3c80360801edd0067c8805ab0114400566e7928001808008e9c71498800a303e3400d808026cb030a8c802c2567ec0054,
  0x99a76d00000c839e08000ad04494880f4076e000192809a6c00440b6464002827830400723608a00012080e94b0069b4808c1fe6f4003a080033d09a8f0803e08408c700015480480800eef048ebc801e080008308004430335d9005808449bf0000788032c8da34007809f344001609fd68002a0800871019fbc802c0803103000ff48048021c6400341323e4007e0800c830133c880920801f0f003f44801808056150053ec8078080028700638c8070080006b0b39ac800e082835d000148803a0800239647afc80de080232f000cd8802c0801c4b0a657080400800bb9008a308386080475101c8ac827c06331c0072081bd0d000b0881ea08000e3080014b01ac65000825a52400300222a4000c40b32c002831bf9c00440802e370905748064080040700ad34807208016cf015408807e02c844000e0802983001330801c080033723329880240711300002080042d00445c807c05fc7c0024,
  0x98edfb00000c8042040998002a6c26dc01344aac04004608005f300555082941546680480084b043000048802008044f9004378802408003c706626080400803f59000de08012080ae610082bc806e5a6520000c080dc75000418801e08015410080bc802e1383f00054041cb8000843755800100805a5b000738801e26c0f40020080755f002c2480ea1ec7b800a8170938002e09a457700000c83081e95cc001c08003b9662acc800806a8ec0012091de00054c09208009c080006d95a080809a23102400320b5a1eb00000880c408002e73daa6080c208011a509b2dc80420863af700003881f60801a23047bbc815208022e10cde28800a76df1c007815d02c003e19ce68000a08000970c1fd4801808005950039cc801a0801c8d0e9ed0810e098bd6d000014800c68b87c00640800d5508c4fc805001f934001e08007bb19d7888012763cac0058,
  0x4d7800016080025f01064480781747ec00cc08dba6700002481340800bcb002264800c0802ea3003a6480060811c03000dc080161c1c94001410e04c001208002f51b302880940800233011e20802a0bfa54000206b7e8001e082a1db00005c8016070920001a911dec00580838dd700039c8018080205100186c80240800e210012e480600808b930011dc80600800bc36a32cc81b8080003556827c8292080246b0023d0806e0803ea1002924806a080025704eb40803608000a70800445033e9500680b3794003a19d250005c0800e5d0025488444080046923bc30808a08048e5005ecc80760802f45029c70806c024fa8000e080075513c79c801c080335b00047480021013200006080326b0085cc8018080038b0534048010095bdd300000c804808007eb028f14803090bc0400060802e8500aba8806808003731cd398804c0828c610004e0809c080023902122880ae1071fc005603a660001e0800097080030501cbed0004,
  0x800e27005a14808419bb84000c0800071ad711c81a806675c0660728814000282ccf000666bd13c001e08087c70026c8806a0801f8510b864800208035bd001070804608017ff00759c8032067f0000240801537001438807c01f740004202dbac001e08000c7080014b0ce101002a1edb9c002c0806b9500575c8018083f1750003dc809a08005b30168308002080065508ecf4806c29701c00120800067be40b080485f1fa00048080023306d1b080060800fa7011fe48004078084008a0800fd302dc48803808011d11a4628801601c8540078080016f34083c803e0974600042082ff4d00019c807c08c812f00005480ce051578004c0801c3d002a90806c09fad3b000018800840f858001804caa8009c0816da10000a082380800d21034b9080744e25a80028080085303ee08801203f60c006e080017b0261f8801608005d50026c4804a08019a9001e6881aa059a1c0432,
  0x6d4394000c26202c0026595190002e0456fc000c8954f400020801a35003ce8803a1ea80c0018108534007e10fba8000e080007f08000e902a1dd00b408004eb00cf748334080038f037fec80ba080026501ee88803233c7dc00fc8e4f84001e01c820001608079570010bc803008002f515bd2480300819f030021fc84740800bfb00218480360802861000f60808a0818dcd00270c802a270618004409cc229000010800c8def38006c080044900bf00804608010f3002b2c803208003f512fb5080425ebebc00420808ec70009c8802247a624001408024d704a7bc800c1376440012a82da00060089db730000208030084ec350002c08034b887680024080345500483080145e1528001608028c1003a14808c0dbafc009608024170095088030086806b000028800401b1b0001430935800ba19b4b400280800ce313806c800e5382380042,
  0xc641400f20800a134924e8803a060da4003010000174351d4804e5b4928000608118ed001df4802c0ccbdbb00000484962b5fa8004e080220f05dffc803002e674002c082ab3b00061c80529dbc90003c106f3800128bb4bc00500805c8701e46c801e4231a800c01051d80054080094d0085d080700801795009c908020060f1000a808001b708001f301018101ae08002ef7ebe2c81704e66bc003608001d30518688028082a4a30005b8801a0801efd0037cc80060805093027c98803a080028d00e154806c08132af002f94807a0816d7b0000b8814a32afac01cc0c00cc003c08000d308004bd031fd500240802ba9001d34807e080010d0310e0801202312402360aa1d00016080044f6bc484800e0800dbd00243880780815ba50001a880060815edd00062c800c971854001c08193f1000384800c0801b0500231c83fe0801093027a2880180800137080044300d37900822a7e5400560853335000158803a,
  0x3885002a208268eb0004cc800a34b79800140800a7b18421080b808003350cd08080300803367019e60804a8f908c003622c1e0008408000e3587258803401af700012080123100ee5c803614dea0001a0cad140028080cdc10001a480500800edb0019dc803c05ca940004080abfb00513c80068ab9700020080b17300881080c68b476401083b8de400960802b6f001a98802231974c000c36af74002618d34000ac01cea800201210e800466fbfac039608001c904d0d0841c08008f947b0788028080078b0041e8804808002ef01a4a8802c080016f098600806008006fb03e3c080360801a17031e4c802acd5280000406793800120f4e6c002408000890836f4803e35c9b000283906c00018030a500018084d5db00012080662f98ec01b803eddc003c7cec8c0048020b7c003c395e2400dc,
  0x5a8220007e0801ec5003d4482c6080022308004c101da09009a0800d8b016c8c801444abd4005a0b774800060804eaf000b5c809ad2a2d8002a0804ac5011724800e0803c6b003478804029fe6801b0080624b005d4880ae08b4c4000e08000ef080035f082fc1004692aaec019208040df047310803c0c190800260218bc00240801115015cc4804ea514f800c6080003b080013d0d549500783120a401841c11cc02ea08001f308004e100de11004202c6b4000a01a298000eb52bcc004208023dd04da08801eaaee34000a08032d10054d88008080025f0104d8811208003d70bfae482420bdb50001603edfc002a8ca570000601a694000201a14000240805d1300d828802e08000ef06263480440800de504678c803a0803feb05bfe080b62faaf400c6080337f04512880960803d1f0083cc80340804be9019ac480140830efb00050c802e0df3b00018080025700b2e084f8,
  0x80a8c700493c8132080a625000950807208082cf00022c806a0804369000378800e0801253002c0c807c08000c7080010f024ad5000808128d700026c808a088047700002080480809d1500019082ee0824b8d00006480460c86b8004e1806cc001a04a288000a103134012208002410d5a40807602e6d4008a025bc0000c46fea804d4080b0b1006a808078b038b0002c080285d007a18803a01a25c003c05fe740044c9a6dc003608002870078f8802a0800a9f5a9d3c80286c9e64005608023c510cfe881021ce49401721a5b6000ba1326b400440800dbd00958480300800a750021ac801203f32000240d47b80054080b2810060d080c0080061f0624d0803a080014b1af66481c42ac75400ac03b25c00120800517005f288080068c38003618c92c0048d61cd400120b0cc8004e080049d008944804822dbb401660252600120,
  0x8595910002a08092576c1c01720802a9d003a388006080016132c45480da02f708027c04fb2000dc08000830277f8811c06e950000c01c2c80018130028003a0678b4003c080c6b300552c80080c6cdc0022080ee2100019880620800fd3067814801c0f297c002c743644006a080092f22254080a808008c3043590804208000b30800493063a8d00420818bcb00214880442fe7e0000a31ea2c01880802029000a6482148de7b4006ca26f0c00ea08236710001c884f208025270024cc802a79917000080800067029ea080187293d00024053a98002ab2b28c001608013451c29a8800e08000b301752480060b37800012080015d0108948076080003b86a33080a20801e01009c84802ad04a480036080553d002244803e06f13000a20878b2f000034801c047d24019808003ad01b21c800208001c9009ec0802a0808c27000e3c80520401b8004a,
  0xcc7cf40114b07c7c001008a174000808006fb0242248052079ab800720f948c00ae8d6b28039c08003df0045308020080106900863080640cb718009208000bf6f45dc805808005990029ac80500424340024080377f00389c80640800679171a2c80300800eb9424644800c080795d0055d4800e22e77000840802c87012278814e080137b03239480380206fc002a0871e80012a82e9c001c63654c0014086768700004c80542b1d74002a06c578003a53f4cc0132080f52100027080c80801c99172900808e08096d1001af483661a29f800500800e87363d288004080058f082b3080440801609001468805208001a30674c4800e11b1a8007e028144005eba1470002057d0f00004080004f0b5368805a0801f1b05277c803207a4b00072080014b14b9cc832a08021e9006c88806a081d66f0001d480120208e0002a080452b00066c8036,
  0xc57f4007008016690023c4801ec8b0c8000808055b70009f8807e6f0524003c068a34002a02648000ac0808893001278800608001010205ec80780851a0d0001ec803608001bb0324c080561025440040101eec0012080074f005cd0802005cbd0002a0464fc00c411e7ac02b498689c0010121824000e08002652dbe9080340814c750003a881b6080299b0179ac845c08018b300ec348032080039760dac0801e4fb5cc002a080052700a370802205d27c00541473240002279d400048082e8fd000170800a160b9c00e60810a11000b50800a0805f95000c248038080f79f000524802209ca82b000018816a0b53840114082d6290003d480760800f29008d60802a08034bb004e0c82000fb8ac00d8d8e734000c347e84000a0801e170b8290801288b1ec00480800829151ecc804a030e3800460832ec0114403d640008,
  0x802e25038268803c080531d008c40804408021e50006e880a8080017b08001b102253900dec08efc003a06c4f8006c10f020003e2bf19c000a080534701d1f0812c080004f08001af033c4901085da9c800140802cdb0088c080ae08011a7008024807208000ad6cb000811812d830016a4436fc02e208029a707dd58803c05134000640800de53dedf880381126a8000a08021b5001a94808c0a2be400220a64b80006da9994000e08021b3028c908016081ec9b000804802456d81c0048023acc000833db1400761242f0006002403000a84cab20003808001bb08008ef00ab1100665075e402e807cbf40046529c68006008000470ec8388026080a8c003404c6bc002a08000a70d428080969e967c000c3076d4004e080149f383fa0805a3c5cac0042085f5130000a880721ce654008a080014b83a27083e60376c40018,
  0xe28940030081ca470001e480345b464c00180800d790012e4801406053c001608000ef38ac48804a08007bb2375548018bd3f14000c080150b19402480b2081a3f3001ea880a2b15274034827b0640026b24ae800ea09c3bc012c0801bd70078d4801c3c7cec00120803373007500810808000b5080025f065cd1000204511c004002214c00060344a000240800047245b0880122e4e2c001a08007b50e1ac0815c080ed2f0002c882b80807079001e088252080028d016f0c80106566f4007215fc3000a213cefc003801f70c003a0f87d8009c080b5ed000e7080060802e85019dac8050032c6c00b808145150012e48024080132d020e2c802a0800649004a58802a0800bdd9585fc801a066cb0008209cfcc009e470390008807e000001a03d70c001202ea78008e08429f700003c801801b75c00500bf27c0082,
  0x90ca45000038803608013ff383dac800c0804c5702060c8048da7be4020a08002f9102fb082b2289274015a08025e10f6018800c080064d174c00803c08009a9321af88038110a28002403e2f000a80803e5703e380802a0803173000a4c80120800f4d377fc880dc0802921000ab080300801d63005af0800808048f70011208016084c2ad00003c800c080038f6659648032080227f013fe88016080ca73000c8480ce080102b01ba30800a8f927400da01bfb8002a08001c137c0948148baa3140188080017f74c264805401e93400220b5cf80018238c3800bc4d04e000fa080003b068ed480a812e12402cc0f09d4002429c2dc001208017d5011458804808023ad00525880e808007cd00631880ba40952400062288e80074082ab1d000230800a080077909270c804a08205b1000428810208306610008ec80d008e86f900003c81880800c6102d7dc803411e05c004208007510138a8804a,
  0x184ed4002a7b97d8008a97a95c011e8d9768006e08008f5d5255480d608013d50144c080063838a4000e081945700044880780b67cb500000883ea0bf73401440374bc005e08007730038d080d80800071080044503d3e100380800313160fd0800426ce68006c08105cd000570800c080005308000bf1ec109004a0800fd100577c809c1be2b40004080074505c7cc805408046a90003b480260800d131141d0801604c3a4006c0803d850099fc8072082f6090001388014080e8e10003e0803a3ec0f4006008004ff0b07e480248703cc00060801a0306d7b8801401c430001e089d9690000dc804652645802ac08017b300a3b082e802ec80000c08001c156911880f20849253000214802e090f18d00004880420801cb5006bf4805a176af0009e4af5540058080155f0aa514816208336d30002408030082caad000ae080140806859008938809c08001a303bf80802417d4d8004c02ce2000a4,
  0x18000171edd88800210bd3c00520455a00008080004f0a3f7080280800053032a00803c0805dc700106881021d6364002008052430026fc812608053630012c88288080a76b0013788030070fa800220f85bc003008b2fc300002480560802629002608802a08003b9a3c33480041d5fbc003008009e301c53c8024052e840018587c7c0078080015d0868d4809c1c998c005c51101c003a080115f006b7080f00ae270028208001a549686c80b63a8620006a0801ecb0f0b94801408006b9011aac80b4080094d002494808e08002c50221a083fc0504d8005408065fb009cc0800608053830013ec802c0803b2d01835c8024080119b00c3dc80e8080dc6f000144800808000c10950ec800c1bfc14000621f8f000c00802441003f70805208012af00c00c80140900ac014a0e2930001c08005f30092b88014d464d000d205df3400b20805585000498803608032b3000bc48038,
  0x8003fb00477c80a808eaa85000024800c080022301f7348108081129900051c80243506c40072098860f000018806e3f2a5c004e08154fd00058080060816637001774801e08011c30062188004a3e2d00060080cbe9003db0803c118e1800185f1cd800427ec6fc00020800af105d340858c08002a1080035f01eac900e00808a4f009fc8807c0801d1b15c9f080780801b4103fd80803e080a6b5000334800a038c70006609f39c00ba0801cf901ee70805a12c98400540801c8103bd9c80020705b000b40244d8001c091413d000030800c080010d987168802c08019b119aa4080ac0802b4b04d148800c080291105bf508074022e3800ae08e024002a041038042c1bd520000a080006708001a33334a5009e080aee500023080e4d4bd78028e3036dc00b484851c00120618a0000a080007f08007cf01f20d002a0801645129078803c080011b19d940806608009a902f43c801804b39c001e,
  0x289ac00f40800aa91a466c8066080127d0255a8804e08006232a972c807e084be1100033080305e27b0004e080d745002cc481ca051880001608003590ea18c83720802b3d010fb0800c021378000808036590166288070046458000618270c000801c484000c08001254886cc800a0803be1000d20801e2a77040098053c2c007e369a58007c080019100a74080743f6d7800a62acb1c00185a3c8400560805107004850807e0800b3f806fec804e2a89c8000c080043f0a5a0080940800223010128802a01c49400020ac280000c30c29800ba75691c000a08002ab010fe0802a6c96cc003e0800d3d060b50809a0961fff00000c808c08166a300023c801608000c50d1268801e080038b0215348096080095fcec7f080d220f97c0002039b7800662b06cc060008002cf00c54481445cd55400120800e751eac1080240801aab0ba4188016,
  0x8006c5848cf0800602524c0022da7de0001e08218ab0005948018d4052c008460273c003c32391c005c5791640082080246b011ce880b60cddbc006a0800a39018858800e681c74000408005ad01a01c801a08013ff00a720803002a980002a080269b0090148030375afc000c0801247001c04809a373c800032134fe4009a625a280104080002b080006b09a12103be08b6f8d00003c844c084364000413632c000e080db9100024880281bbe98001808016f90eede8803e0800125032054801c0964ea300002480200d2254004e01c9d8000a083cb93000174802a08001cd02f1308008372860001041b800004a6b063c003c15119c0048081dff5000b74802408b9bcf000014800a35fd18000c0800a670162f080380800f3100ae80801e079db4003408007570021fc803208007c304805880661fc61c01b0080bf8d0024bc8078,
  0xa962c003802c7ac0034130ca400ae080089f003cd880320801aad002dec80229fca20003e08233a100053c8094080152b002d0c84da8d844801c40220c0000a0802fab002ba4821e085dfc10001108042080535d01e26c801608007db0098408026081ac4700107c80300802a2f00b7748036050368002a080018d0bccd4800a1581c000421119e4005cd01a7c001217d5e00070081a30900090080260803df300ba7c803408003a1065ae480080800607003d5480180801f3902a9148006080035f16300080160c82d4010a080029500de40800c128e78001e0803c1700580c8004080161b1a6934804e60cee80006080114500714c803e0812d61000140800412f108005667e9f4000408694cf00002480180e00040132027750001230c9fc00500960ddd00001c8028123bc407620802cdb0970c8804e08003470645b4806c2cf73c000e08006470163a8800c,
  0x1e2d4c007e0414680004091440003c080358f008d48803c08020ab0129f08036082533900054c8038148b5c03b808000a708000ef1baa1d00800836dcd00032c81a4080051b036e2c803405454c000e524cd800400800493016ab8802a0223440018081309f0006e480722b3530002a0cf51c00a40800c6d01eae4802208006850154b080420c36b40038080bf5f0002bc801c0816235002a54809208392d5000520804205eaec0034080009d01d72480300800a6f002ea4806c08003b305999480540800c830055a48030228bac008a0403e000380801951066af0801c0586f8001a080bc1d00098c80644798a40068080a141003394807808008211eeef482ec0a9d94004a081ffcf000310803c70158801480800449040d2880300208c8012005bde802de08046090047248028c8a6fc005008031c7000a54800a096242d000018800808154ab000118808a0802a970015d48004,
  0x807e47001600802808000530349b080300800097133710812207051c0012081ad050003c88034080028d080045d007081404409d8e800221c3b84009210d810007c083c8030000a880ded75ac400920a854800303587a8001608002f50800943004ca5004e65ccd00024089d589000018801208717a30000cc809c080124701ab5c80c20425c801502aec38003457c060018e08526c70000d4801e4d77a8005a080260b003f7480660bbbe8005ad31ef400a211465003ea0ba5f0d0000048010526e6c008c08017f302f51c801650d828001e40887c002a08005cb6a1748806c080384100045080d8082963b000840802c08002c500635880065941cc0016080017f01a130802a02226c00c032dbdc0042a291f8001238f6ac00020af730009a0811a25001f8c818e08092d700476080a208009f5a30d148076073530004e080010f04a75481e8,
  0x8007b50ee074809608b83510000a880484beef8006e3c28c40004081154f001224800e79133800c0081e559000a48801c0d8120002a0802d1d0054fc8030080adf9000c3c80b4080a10f00018c803e0800f47001f58801e01bc5c002808090e90028bc801e26f4000054080032b004bd8800c1002c000140197a8003a28d69402a008001751de2b4850a080011920805081380343e00026c75f74001819a05400362b1a680010080728f000cd8802c0bcf8000cc0a79923000008802817faa8002608003df005ce4801c0880bc00240803a7900df7480560801df50334a08016080086907f3d48008149dbc001e03c7a800161f7bbc0006080a0c9001230804ab7040c0012080003d08003ad058869008a080150500c3a4802a0805213001bd0816c083f481000048811c0802e19000ac080de080022d08002410373350352080074b28776081d0084fd23000040803c0800f4303479880e4,
  0x80360700200880460e1a14003008088670001d48086086094d00013080100800101027990805408041ef0003a880240815e0b00024080a2080004f0800097082bcd000289ec18002e01b7440032191f78007206891400d20631d002884ecfa0032402ec78002857f07802541fac2000160801d1b01cfbc80f208078a100c7d0801208001b705b09c8024141adc00065e7648012a0807faf00c1148006c369d80002080514900233c803a08005cf09e880800c08056f30070f8802a26238c004807ad54000608002a5024a6880a20d5c24016a4b1460003601ad1c003c080040708004a3003815004608020650021f081d60e641404da08202810007d08126c7316c002e0808af500ef888002080125f002714801c08000e51c875c80083c034c002e6c77400072b27d5400c0080260f04ba1480021550480034280dd0001227903c003c,
  0x53d7ec0002837340002a0800dc723d1b480282b536c000209ff805000008802201e77401460807b35008d98800a08005f316d79c813208005770084308102336f0c011c17b78c000a0800925cc7f80800808006fb1d105080820800053080005902e3ed017a080490d00088881b8067648014a080008b110b4c812432bdc400200805f99025f54804e83b5d000b804386000c619aff400600497c4006608030b90226c8807a080bac1000ca480240dede40004036e9400060804dcf002cb88048039eb800080b25580070037ed80012081261900162c801a0871bed0000e08004080008b29fb38807a0800445005e9c805a080019902ac10837eb20c1c046601d8f800180801df90154688006128f04003e088f1000a008058f9001d7080080809b77003520805248255c005608011f50010708028080071300978080024f126c0030086b37500007c802a,
  0x80572300e878800a847e6c001e0805c75003888804808001d300bcb880a801d478007e73f8cc01a0039e4401b408279e500030c80080fd1cc0010080059f072fcc80120800949cd9d10806e08018eb2553bc80344871c403aa4bf6f8011e0807b1d0029c4821208061f1000d188018080ed8b0002c880100800c61002bf8806e01ea7c006002c91400124b34d8008208017c91fbfcc80262c9318000c080759700bd40801004662000ae14b1ac0006083c733000048805408000bf11bb90809e1eea4c017a01cd600010084a9ff0000c080065d4a1c00480952bc0032d90cc0002a0764fc002249d028008c019fd005880f9d00002e080049d03ddc48002b8eb20000a08012bf16f4ac8044082a0a70003d480640bb044004e0819b0b0019e08084080037306ee388026083ba1d0001b482320801c8b01fc98800c03bfd00006,
  0x82c9830005f4808608099af000e808028081b3ef000090801e080c70700020481161707280034080031305d72081341400c801ba081b82f00009c81565172a8004407e35000d808e78f500002083c6038164005e0219d8000c5292c0005c1831a8000626b954007e84ad80000408307f7000498806089f0e8003804f678001c0afa700048100006b03e580800e08001b10095bc80f408083ff001d1c822a0802db3038578805a080049d0e986c803001c7b400043bec74002403d73400301702bc00c0081ffc3000654808408001d308002c5013be500080800239c1d37480820800409080050300610900c244ee74005a080602f0004f08100080061f0f5370808408b7473000018807408028510177e082f80800c25537e7081d60808ad100e56c80360aad08000c08000f1017d8080d8a5e6f0006664aeb40034080291101e264801a0808e7f000488801808d6880030,
  0x80269f01b0a883421fc6bc004e064f08001a03ed1c0036080539f003158803008009ad006fb880040809f8f001bf080500201b0009c080026b04bb18801ec49d8400300219c400286343d4000217d248003c382d90006c08009eb750998808e8f3d9c00c6080772d009a5080c225168401aa087813900009882825c8bf4001e0e4f98001608008ad00318c80120fcfa800a80aff9800240c5af0004ec37f8c005c080016f01c59482c2b99448015e08000e308654c80160800be9065f708020055bd0002808000c708001071115a1007211e26c00840800b576cf714815208085fd000a70802208033a3001ca4800c029bec006202bb70000a0d962c005a6f6f18005c0807fc300043080760834ce100045c80f64b460800aa0808131000d04800cd9b124008408b528f000094803448dcec0012824f580006,
  0x80013909633c811a080067f8acff0808408002e716b6a8808c47e7b0006005561000163feb5c001208356b9000300800c0800ffd0016f8806c1efb1000381263e0025c089643100004880d408005ad05fb4080280800923049a70805c0800fb30037e8800c0800241006a608036058b1c002a0815dd9000820819201d6bc00160800503a80f308030080159b0c171080020c89d4001c08044c90016a480920800a85002d7082b2057a0401440802bfd04a864803a01f950001804a6400014080025103f2f880400801ec5006498802a4f9944000808046c7001d3c800a08001010dc020803c59a1f800a20800fd300cabc805a080044333c93080480821aff000de0801a2b28b401ba02497802521e1404012c09246c00184a19b4001408001510104bc80060802467005b8880d20807e5501123c800603d10800300aa1127000008805202bfd40066416a480120,
  0x99670000a080002508000f1244c5d003608684ad000090800608005bf02fbecc0263d16d8002495927000420961dc00780819fbb000584804c080080f007c7480fc5f7dd40012080031d4005d8829634510400600802be7004c6c800a080014b0e0e68800208077a70017848096080017508002410232a9001633e90400c0080089f13233c804a0803841049f58814e54d284040e08029d5020940806e2e618400522cba40001a1b8b6c00240800259016b7c802408001f30078dc805a0e8558002a0b8ec400348ffb8c007802aaa4003803c014009a080085f007c988006b983a4034a08256e7000db88046082925d00033c800608003b902bec0803808f0575000010803008008590f2a10806608000c508001af076c4d0042083410f0000a08034080422f0008588008081b14f0006b8804e08014750195ac8048080254f0017fc800403756c00a40ab85c007e08003b35cb690823a07cedc016c,
  0x800ed1018540806008006836d920080300800493018ae080f60803d9d006dbc80ae6aa7d8000251a05400a808513b90001e4801e0801e2f0008f880361401bc001608010f300255080541d1a38022a8e9fe4024008179830003f48268a338b4007808047c30009b4800e080dc7b002bb8803c0803c0d0019608034080187f0063d8803e080076d005b9c801c0800dd503a674802c08269c0114080c22f00094c801c493cbc007a20c9480012088179d00001c802a08bba00018080210d002270804c047ce80036080061f00f71480127aef080062080136d000d8480b24225e000de04932c01ce08103490034688120019fc800620800241057994803408001cd03681c800e08ca12d000040806a03d2fc00aa08004d50f6ec8830402fd3001d482de08001208184df000114801401d5640018080028301934c803c080315d00097c8042080061f298630800c1462e80054,
  0x1cad28007e4128c4003c21708400280800d79023e8c80180b97540002085d391000050802ac003c4001e4fbf80006c0800443208078801c05d3f0002c8d6a88001008052730015a88060080aae90006a880380925e51000028800408000fb296ac0804a03b84c0016080000708000b34bf001000c080277f008d48847609224c02044383ac008408023dd07cf64806a1eb4a800cc0ba480001408001eb080043f01383900480806661015238800408004cd0e64c080e0103300002e08000898b46648006080377f000af8804e080017515e0c4804498a134001cc9492c000e028d6000640802a1d000dc8801a080d7fb002d4480d633bb08000c080044f0191a0803c08001a500b2f8803258575400720800d2d04b16080100800c9d0013808036ad20d4006e083f247000098800c0ff4600046080002b0af7948012678f30000e27aff4001c0800b11003cb480ae,
  0x204b8004005e1e800380c1fe8004034b6a8009208017c90037b4810e08016331c5bd880ea0800e4b0025b480360dbd88012c3e0c8000360805ba30045ac86186e572c004608068690002e88024080022328a970800608611690001bc80120814e130004e0801e080f25f0019d4804810eb940056080007f08000834527e9004608001c90c5e2c800e150ec00028080001f08002f91764f10018520a40005008010a5058420800a0801843001d7c8032083a8eb0004488004056ca0004808002e303cd50813208008e929681480ae08001672894d08042080621d001c5c800e38d0700054cfc6b8002a0fb3ec001e08000b3062cc8802208015c1003aec800808e2463000044807001da6c00182800003d3a80c804a02a2000070277920006c08000fb0262f8827202896404f665d25800060808d9100788480067feea000020eba6c00b204a26800120246b400e6,
  0x800071080017f135001000208220db00055480ba0801e171829788022080247d04ba2c801a5379b0008a16495c0036030e90001ebca914006608028bb0026388018440e48001e080033b005bfc80360200b00060080efad001070805a67bf1c002e08006d30071a080060806265016f44820a080184d000cc080020db2d4008a0803139028b58801c516990006e08386c5000604804659f71800120800e9502c3f4800e4a2d9800280727f8001a09092c006619638800780801df900255880300b870800ae0801471002fec8046080033d00bdc080020830b05000434805a0800c6101037881ae8810c4002c0be3e75000004831248af90006c2e7308003c06bde000100800a39c18b40802a201a5c000c07da84001a05a5e00034080022d52f8788030267138002a08006ad192d1480b40606e4004801ba2c001e02e5f00044,
  0x81755d001244804215501800d20848815000104806408052150014dc80623c95f801c202dfc40066080020b1fb7d8800cb553e0002408202a50007e8801008007ed003d988030080138b2b372880021376d400b4080bd950005bc80280803d3f05466c8054080642700c414801e019c3800564ac87c001c17cf4c0006080226303efb880f208006235cef04800408009e3001c7480922aaf580012080024b00aed480640269f4003e02d7d00120080047f018590819008009f5d1f37085ca080014b19a85c80080a13fc028608008ad5e9e00801a08006fd0071d48046080000d08000433170410026081a16d0001dc800c0b2714000c080e681001fb4801608003a1081f78802c0800335008440800a044bbc007e8f64f000120ac64f500000c801a08007cf01a7c88042093a6400180894c7f0000948004a2387c00260800083080024b0b0b31006c0808dad001f58800a90aecc00240856e8100006c804e,
  0x800c890636ac804e0802a9d052e68807008001c1b5b078803e03d804005ab6cde80078b022980076028f2c001e0801c130a55d0800808018b306a1808064080026b0061f88054080496d000b70801e14376c00789b945403aa1d9450028c08001f300db1880cc0809d01001260803e180000d83539c8066143e28004808002f502261880ba01bd64001608008ef00514880a808005c90038b88020108f2800a6085bd6b00008480320800251008de88052080025779296c809608009853206b8806e0ad05c00780cb87c0040036c6c002c080406d00050c83880800151080015d03c87d0012080001f080009d158881004a043a5c00722a3928002422bbc0001008020ed0014a0800806aaf0000aaaa7ec000c42b094001499299c009669ac300022080066500735c80724171680126080006d0326348462025848003808370070004888018080009708000e5071f79001e,
  0x80037710099082460800509016cdc8024059f74003018154c0192315358000a0800593006a2c80325212a0002207c53c00060800427b376308018b896200090086449f00018080c80801997000d30802208002390800257007a0500200851cad0000f480100800337113c1c801408001bb08002a1010505009a08011630017d080560800e7d000f8c806408005110f666c801808005a743a70c801e08609170001b080a808051f5001ec0801260c444002c750104022e76bea801789d28b804b20800ffb1b568480400d47e4003c94ff2c000e098c80002e03b49c002c04bc4c001814da4c006a0800685005aa8804a5ac674003a080c3670030c080129c6e1c00a4,
]

theorem S0 : RSFrame.seg 52065226000000 52065226997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414514504504414514504114514404510514504514514514510510404514100514104504114514514110514510514510114404510514514414515555404114551514554515555554555455554555554555514515555555555455555555515515455515555555515515555555555555555515555555555555555555514555555555555555555455555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065225991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065226000000 52065227000000 52065226997372 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414514504504414514504114514404510514504514514514510510404514100514104504114514514110514510514510114404510514514414515555404114551514554515555554555455554555554555514515555555555455555555515515455515555555515515555555555555555515555555555555555555514555555555555555555455555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065226 * 1000000 ≤ n → n < 52065227 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065226000000 52065225991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065226 <= b) (hhi : b < 52065227) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065226 52065227 RSData.cov b hb hlo hhi
