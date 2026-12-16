-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999787
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:52.136871+00:00
-- url     : https://prove2.me/submissions/83a3d9c8-639c-4f5b-8be4-e7129e8d0445

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999787. Every even n in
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
  0x805d6500130c800a0484c80050020908002a0805a85002c7480520800eb7096b10806248187c007608006d9007c80802408007c9004398807e08004d50ff38480a47b0e54004ca4ffc4008008360d1000044807e08025010161e0801e080550d0016848040079c14066c053b5c000801cf34002a08017e11eaf18801e080024b022c3c802a0804e1d02b7188024080018d206ed080a2b0c93c004640f5c00044442528001e08008bf9224bc8054080e1cb0073cc8010080a22900065480120810f0007808884750000608096926a0c002c08001250bf4c4801c0800c2f12a2b4802a2f8dd0007e0800dc900206480020ea830003002b63000060375f4006a50109000325b8524002808070510041dc80860800b99002b90800406c288004a08036610009a4801c72a4ac006208031390009088042c91654000a03d2600096277b9c161e,
  0x711c4800605791c800240828df500066080721fd8740024080010f08001c1069c25004208095b10039308002091499500002c80240809bcb003b54802208003d100b820814a07e0b400060800313015e40800e09d5d4000c9062cc00240e707c00180801bbf008cfc802804a244001a082835d000eb080222a7eb40026080009d01a480800c08123fb0003388006081807d001874804e08000df0244408018066a900042080bee5000644802a080125f01907880040801505080cd08054068dd8007e0801421003dec802664b4c0003408048a1040ba883240825aa70000908006281cf405a82ffac4006c04ce640036080059903b8f080540aaac2b0000088018080a83b000bf880240801a0507df90800a0d317c000e0803bad01d360804e0801471000e9c80702d83dc0024bcfd6c000c0801b73005424805aaa2e900036080b69b000e1c805652cda8000c0291200042,
  0x521b280010080658d009b28809008002bd0cb6288072080201d01b534805c100002b0800067341a5d002a080024103aeb8800c25f540001208010a52e579480340dd5ec00fe0800ab5052f78806608029ed0006f480fa080032b05db88802a08058d3001c8c801a04f3f0001e044294001008004091478f48036080018501216881c20b84c4001a08000471df870877a5d81a4004808001a33c7364801608022e100c3c080140800985a85288801c080b21f0001e080200878c4f000020805208072710014ac8012227b98003208013f90018dc802e08001390e9e38802a08014cb004a4c807801ab44002004b79c00300801acf01e1f480a2080092356fe10805808086c3013740800e3c1fe4003046a444002a080254f08b37080582b0bc00006081a02f00129c80840eb3d4000c080351d000bc4804210a91000140809275000f38804808000bf080031301470900a82b5c08003405262005a8080064700daf082d4,
  0x80169f23351480249f2ebc001803edcc0024031fd4001402cef4001208eb333000010812442a2d8001a62b1b400040805d41000e6480420801d63002328801e12564c00de08006f1230250812e07dabc00cc0577f402700874fb10001c4806a0800bf505d1f880c208075b5000cec807024db6c00720802bf900c840805c0800011080004758f959003601d62c012a080079d16dcb8801204ca04000c60d71c003002a3b400081562b4002a01c7c800cc08001251657d0814a8a72ec00a8080b75500169c8028c0b244001a9b5bf800460800ffd0c7d04802a1bfbe800361a607c001a0818809000208809a1ca2bc024008006fb0887ac818603b62803a40800cb9007240802e2bc2b4003c0800e171cf1648014082d5930006bc80b467b8cc003415d254002608031c7007a3880dc03f330003c0807b4f0031088038,
  0x8001af08001f300bf0500360823e8b001020801a034a44003c08024c5002bac801202dc50005ea9e2c4001a080205100e66080480809c5f009dd08162081642f00285480220bea8800200801981000938804e02dd9400ca08002f503ed788036a71e34000e356f9000de07b8cc0064080142f005e7480b608010af0011e08124c8d828008c146c00001c6a4a48001208005c9029acc805009994d1000014801611dcd8003cafe2a0009608004550336fc8030080023308008a50075e504b0080544101334480aa08001a3012520800c0804643004cd8801610ae44003808011c52753bc80366b39000078520a90003a08007730846b48012082a9eb000618806e080aed1004ed4801808004810115cc812a080018502425880a24e87cc000e05e32800240805aa90003d080ee2671d401b833477400107a2b8400aa547d9000c00868c69000050801c329418001e,
  0x222500016080067f06a5548170080e5a3000664800ccc1064028201e1e803b41b9680003c080025f0221c88022080013700f8048012045a2000120763a400200d9f4c002808000bf01305c801e083a8a7000090807809e64000d2082090b00009c80120334c800440805ddd0130f08046022644005a0804423026fd0802008000e508000f10455b1025010ec90001a7565e4004c08011470631ec80a40ae104002e0800eed6c3ba080628ad86400244feba40048080052f03fbec800a8c1630001808001eb19d4008006080139f001914805c443074005864e02402e82d44c4003009636ff00000c812c080121f002de481b60de82800720800053042e4c801a08007f7d81580803608035bd0005fc803a083bb430002a080020812d91000e3c8082149f58005a080a5e90005c4814008001b70789a481b60804c55009fe880106fe7d8002c0801f9905f480803a,
  0x801b3b11acd880a82660b80050080417b000e088046ce1c5400560e7890000608016c30288d481a2080004708000711314010086560d04005a0801c4f005ec08058080540d019b9080d2381d14000e080169302be508018810b200054062be800781197b8007814e34800163862d4012c099ea4900000c80082ef684018c08060650013fc80280804ffd00207c8048080032b01064480440801a11001714800a66edf0003808029f30947808040020100001a15bdac0210054fbc05b208077a7000578800a08021b3003804801808006ad015f3c8012ba56a0000608728f500002480180807c370011c480240800f7f056304807a2a8fc801421d33c4005c5ed674007e305110002a13a57c006c105f2c0016080002f13d2c88012081f523000564805402cfac00309916a400020801b7f05ace8802e09eb74006208040450116a8803c,
  0xa9a34001e080011b0cb040803808001df03b930800c086e7b5000028807008001bb1046e88026080017b08002a50165950016080051b0343e0801a0800de500fa4c801806c8fc003a08008e90522d88066080b8190018b480260800071080016f0228d101240b7b5800f8a8a408007008001a3080047f012c1900200830781000a4880220800515026b44802a0800427120480805c7729580300080d6bd0001b88174080044507be2080700800167742500806008002930aadc0800832ce30025801b280001608230b10007bc80020802fcf0a2dd0803c082580b000148803a080175d04d274803c08000fb0847ec800c0a2cfc00ba08130d90001208038080f781000530805e0800755002eec8036829b18018815ea8800940804b07039e1080240800d55048e28806808018d90021f8801c080fc590003c0800c085a28003ea2c274004008018fd013fbc828a0806343017fd88004d5249000c8082bced000b80810208002833189f480160800b93009030806c,
  0x2079c0018080298f01d36480323ebe6800580800bcb0015a8806605ee240024080125f35109c802008036d10319cc800a089370000c08000970b0358805a0801cb70423cc809e669c58007622ae5c04d002c9bc00701431e4007402254c000a78276000860801475001124807652f9980012c03474002a080010f012ab0804208005951aa71480480800b5d00396c8002080562f000598800c0801dd7008a4080101edb6002124351ac017e080c293000d808008080077902279080120ca8a400b808008ad0025a480067270b00014026f7800426ea41c00a8b3b97c004808001df835f648042097f400058080276b0018f080020801ee3000bcc800a08001370800175021409030e243fd400ca0800f5b05a28880504144a8006a08136c02c004b82c00a00802441002b1480c809917c015a081321f0000f08018080042558cce08012,
  0x806871000e1c801a3bc330004608244d500026480aa0807f3d0051d08096081fa6b000b3c802e080021d0098e88006080044f05f2bc80a4d3101400280800371043bcc80ce6bc12802fa08151130002fc83a840b5d4002e080bb5b0063a8800e0801f0d02b40c801e052790004002fd300044bb1ea8000408008bd83de4080c602e59c00f608cf43f000048800c08000e90d02f08018080022d09c600800608011830074f4801408036e300341c8022080050b003d38802c0d6a900028082b1ad000360807837fa10002a080052f117e34803625d130001e080019900f624801e11be48004e0835d1f000444802608002ef00d57080e8a1e800006208013bb03eb0c80ee081546d00102080e04bf62001cc2098980218080175d00132880ccc12d40040e2c5394003c080558500053c804008b98c0050bd03c4000a080a1110036488014088c10004c08056f300bbf8801e,
  0x8040b1020d2880220811bc00141cbd04000608173ed000370800a0800f670236f4804a0804bd90042c880280808ad7001c38816e020094000264d4c8001c050460003208021fb0008fc803044ea54007ebf5d2000240aee9800460a152c00780806e330005dc822802499c023636c560001008007b5005b80800608041350006548008080110b0027ac800c0800e7d008f0c800a31f9980054080010f08003a102bb910014790aa8006003bee8002a03ce8c001ebe5bc8005a04886c007816bf94000c080178d012b2c801801b644000a08205ff0012d8807208001252a003c8038080120d014be48024085f1bf0000348592053fe80008080448304cb38804c042f3000080283a000e277c6f40266a68530001208026f504647480460229200066080042d004af480060f7938000c08090df0002d0802a080022d04eb64803c,
  0x804831008b6c8042080077927a8b8819e0374b401d808110e10029f4804a8bdd58005a06c394007252fe10004c080045500dde8804e02c67c008c080d39300011c800c0403dc00647c07c4001408015410329848096080d5910001d0800604f75400220800d01001e60801a088c6f3000064804008000c1d8494483bc080023306d22c80a07a1da40012080545f003690803c08283a30000a880c00803cc7000708805a080e8ed00021c80202a248c001608022250f4bd880180841fa100010880240802881092940807811133000a808412930001808048021630003003e9d0006e0c1ec400f012bd04002a0803800028066e70001a105a04004004de5c00320ec2880006072a9c002a08001cf08001f300beb900be8191a4002608000c508004a3017a710030021350005e0803ed703e40c8062080045d348eb0804e2dc73c01c668a1680440,
  0x850f5d00018c81aa45ebc800080827d2d00038880303f0ef800040801271051ab0801e4dc8d400681af404000408129c700078c80144f556c000c08020c5000734804e08006b9062a4080480800a97a24190800a080747b001ca48014080395b00514c800a080045d006d2080600814fef0001e0802a020064003c080019908003d703320501508b191c052201e7500038db710000600801f7b0043c0801c080006b219708816e081441300126c802c0ed9c4002e2f62080006022c44001204f09800501d5b88002a7943e4002405bff40018089364700001c801e0e07a0002808000f104fd10802c5534c800822c5a7c00980800dd30a2b84804008a77bb000024802c08052ff0067cc8018080aa4d0005ec806608091c9000a108036081844500099480900f650c002e080022306db48800e080122b00201480160807dd5002f408056080011b01a0cc808a0a4800005a,
  0x800c6d46297c81480801529000c54804a627310001c080122b007ff8803602d06c00240802d0700af1480120819b3d00024080900afb60001a083d9400520360d8004e0463a4005a01a808003c08002e795ca0080060fc72c0008081b5f90014e480345baa9c00080cd8740034080e4af00098481140802987003e94803c0cc27c001821a62c003203e450009408005090113b8801e0c5244001213ff38004e0800869115794802c0870ea30001dc804c9dd1e4007e08026f50008408032080041b05c164808208efa85000018806e08059db0260cc805e080017501ca40801a0800469067cf480a807ad3400345de85c00260a1313d000008801ca587f00018086172f0000608036080148d00809480540835d8900018c80c00801fff001e54806e12cf10028e06caf400520812725001d1080fc7bca9801f208004550139d481161a51680136,
  0x80c181000dc880b412ff60006e21b7bc00483ff85c00c4052ecc003c5edc4c006c5032ec00b60271f0022008008ad16119080e008029d7004db08004080efc5000b28803e1091b4003c08001f3049fcc8004084b2a10000548096080032901a64080d20811fb30022a4804208019db04615880264d4c7c00e242424800141c012003a20be84c00c0a8c4240040080f4af004764806c093e340012080011b01b8a0805401aa7800265aac64000c080026900ae048196080248503793881980835b37000378811c051a00005808000ef01ae5080480800a93005340800c04174800420800a8b0024cc803017b53c003224a1e0000642c5cc011808002f50d689c803c080128f008e2c80560d4800005e080052908ecbc802c2b867c0042080036d00b52880e49dd620023a05dbd4036c0398cc00162a3bb8019a,
  0x831477000120803e313bc400ee082eeef0001c88078c96e8800f61000061777594801446c78c01860803f6502880880060801b910030c480180801a6b0009d48022299178005a0b29740038058a54001e0800cfb001b288042354d5403c40800b6518aa1c80721b8ec8006c08002b30800409010ef100080800133114d00800c0e75180018060a58008a0c2006100000480c6534878003a080403104bf6c80480800bc31a915480300803ae501fc74810a08146e90005e0819808002ef060070814a0babbbd000004808a3bc158005437bf200028da2fb00042080507102097c801408043f903b9fc800acf5c10007204ed1400420800a310253c8804e0801e1700147c800c080310308bac48030811f74007402b12c002e0c34b000840800313009378802a0345cc001208007db04d5b0810e080039702b7948024080793f015534800606042000080800a8bb48e908064,
  0x80038f08ad388008062548001e080580f0226b4800c080b569000a94801c08041e701cf5c803e09f3a000240811ccb000dd8802e2294c4032009cb8c007e127b40009a7c0a640032b1c0e800400803e570004f8807883d64800363cc6e4002a04c2d8037e08028bd00222c819234f3c80008053158005208003d7009dbc800e30e03800760360e4000805713400300338fc001e0801a7d1cd87080282dde60003e095f85300001480e4148874004854202c003408010a5213aec80200b37d4009c081cd2d0006f4807884ca2402446ed96c00f0080115f0047f482a60810d1b0000d8805c087444d00005080160ca05c006008022ed002fc4804a0936057000010804803bf80004208014b1003b9c804808025310028c480526dd3b800bad0bf24006e08069c5002be880661136b4003c08132cb001574800a,
  0x8004e100721880181000029080003d17182900060804a5d00167480420b8cc8009c0802abb017f70800c9e00580002080f4250004fc80280801ca30c6c0c80420800c111fffe0802a2efdac001e08005650067b08026080266900139c80640800449004f74804a11cc78005e08003df00638480b402dc240006591d6800540800c25016c50809604fdf4002a08003714bc5d080ae038ea4001a0800a7b00de80805802caf00042af290c00260800233080043f0211010012080143b000eec821602fe30003019fab0008808001910552c0807808009e331e3f0800c084209d000168802a260c3400440e8abc01180825d650002948048080038b005034803e300920018a08004430c07d480fc0800175026e44804a0809bdd000680800a0803aa500c41480b4080045500f9cc80260800209026608800c08015cd0018e080a0080059f01f320831aa7224c011e0d25d000da080eb6f003af480461c0f50003c,
  0x805f630121f88008080011b28656880040803b5300f3f0802c0ab8c1700000880f40801639004710804e082a76d0000b482d0080013708001df026305006808018d70059a4801e0a0f880012087dc4d00003480820801c2d022200820608037d5025274805407039c023a42af48009c08000bf18d12080480800a493ac450800a0800233152bd4801208024cb046c088002216f7c003a08016ed21fa2080721ef2c4000e074060002a080025702f47c80220800335029118804e0cfec400241ac43c007eb9c71800443a36a00024084a323000158800c080037301220080a208001010183c480240801c0902af8c8042090e38500001080ba065284017e0800c8903708080c808003f5740ff08006077ecc004008002930068ac806c13f7f400300d6314000e57a97000580800833108ba080620aab3c0222080a7d7008c98851c0800c4100266080160800ce3003b1c800803e05c002a0817d110008508004,
  0x8001cd064488800208000fb157c7c800c60bb7c003608006df063460800653abbc004e3645580060125fd8001e0bb0cc00100858195000054804a030ba8003408003130b20208066080029504a97c80063488280032113954003402b5fc001408014e31f778c800c131c0c0024020c44000c024e3c0018210914010e08041cb02fd7080dc021e8800ea0800aab09aa048024080109d010884800e08015b50c9fa0801e0804205004a148048080183707f51c80220faad001a026d3100166080092302c0dc811018db34000ca07f0c001e0af6d0006022a8f00046080017f080033501bded01da0801aa70075f083000802807010590803e08009f7020b9c803a0800083119d6080024cf72c003008100c1002f44801c084877f0001d4800208003a1b018008028499ad000202d853000de080214f0fd90c803602e238003c6d8ef00004,
  0x800989045f348006d7b138004808080ab0019788022b4402c006c081517f001f44800c0800125403d7c8072c28a400032080013903b23480060801cb701391080040a9c980006093c7bf00000c806e083ef470000e0806c078e080006b29dbc001eace5c0002a6d757c003403875400c8059ee4004808002b31c8704805e08085d500028882d208005bf0052e485080800d0f27c7448014323c5c005e0800ddb692430803c08094b5000378800833c1d8001201b59c0004053d2401504c2d440018080074b37a4e4807a0e5688004e082da250008448016a3a13000240801933003a9880080848bb3000038800a0860bb90001bc809c0801069001104801208000ad038e68801e0819f3f00087c8026c55a800036928304002408012290232e480160800d3f066de0801a041d74007e080ab19006290809a08025bd0009b481e008001eb05f97c80420809a9100d4b88588,
  0x804efb000b008046c8f2a400020dd830000a0809bbd00fd8c809209a3580040083a549000228800ea16d4c004c08723b90000e4801e0804ee90005b880180801565073368800c0c5580000e0800623076b6480600804417018f74803c0803fcd00701c805e08003376d8db0803208027ef0a5e5c800a0801381004a2880e008036ad01e568807c0800301587940803c08187ed000558804e080feb3000564820a080010f052f98875e4c3b2c001e126820002a0618dc002a4ab628003015b4b800488acb48004e080077337e6148046080107b3c5820800e2012e400107943ac0018b622b40032336e3000400804e85005fd0802c08007c9047188801c026e8000260bcd83d00000480220800bf54ec2708024080566b011718802c0857f9100007080ca08071c9000ffc808a080215f0557b8806ec02d7c02c80804645024e4c81860362700204080357105d138822819f6980032,
  0x12e8c40004042ccc001a080163303ccb8800c0804d95023500802a0804b77000644801c0802011021ffc8008080067f01673c806608000ad030e0880e401b61000849aafd8046e0ac1ec019801a54c0016080064d01d190800642138c0002723380002e73548c00060800fa3001e4880420805cf9027eac80307c4b5c003208305510001708060082655500079081442c3408020401b680001c6840d800240806fcd000300800208519610002bc801c11ee2400361618c8000c0be2c0007409bed8001c042c6000180806317001cb0808402128800500802e570238a8803a080114700c5dc805a18d560002a236d6c002604a680001c080f54700016880b608183110005848010080099b01574480680245bc00420801a17003aa88016a51194002a0cc61804e208021a100338c8192081611d00310080a60807361003354825a,
  0x80d42f001ce4803a54c88800682536d803a803ae58017e080004908a9b48066080010d080023b0382e1001e03786c00860e8598003401db50008c0800ab5015a1880400c43f800321070b40184080183b003f54803c08003592e7eec8038080a2230043248016080150b00e178803c2ec3e0003c0800dcd09607880140804db1005f00800c08190850003388076085ffe300003c8012080398305587880320805789005f44801008000bf7e7cbc8042d2519000020810b8300055c8064bbee4c00209763fc00125909e0017e4681d4045064e9240456c39138000c08000b3866dc0800e08009e3c6665c801849afbc002a0768e0001808036e30121d080220397a4005c08000bf05b874802802808c006208002e7005360800c08006df51d088800a099354000c082b0ff00042c8020031ad4002e08017a522218080a40820741000508801e08148990015448054,
  0x80102b06fa508038080001f4980e0806c14a5f800900801fbb000b9882920800ad9bfc7b4816831e714033e1b2b280046080006b080016f1148c500120801ca3002718801e07d70c00540801a03010a6480260a7cd8001c0801ec5002be0802408073ab0024d8802c080b633009d4080220803eb903eb448050574e040076bf0c70011c080157d0034188006080152b00286480180800c11017fa4804608d8d000086c752000701cd100006865393001e4be3248000c0800a9300969080440f206800166b74bc0006878f70002c0813aed0001e8804e0816c87000d4c81a2080266f0047b880e40802b3d046770841a0802eeb08d7148128080ba650098d4813015abfc000208041650007a880341a2bc0002608034c900d1ec8004080b31d00a2cc804208008830027d88036aaa5f4000608001e7049110800812056000100b3dc00038082cf7b00037080a20800067026d5c8168,
  0x49d10001e3b367c0024492564000c0818c5b0009fc800608a2b8000ebea4ac003a01c9f8002a38b974006c08003d72640e4806c0800dc70b17bc803c0800e21022e24805408012bf00135c801e0800c61057d9880420800ed50240fc802a08007b50139208054575208001a08068b100661c801e025238005a6ecabc001802a2bc018099edec02e0080039705b524800e08025d90d218884f80800757003958807259dcf40012b52c10006408b00330000488078027e880006080120d01389c804a0508d8001c3eb200005a0800df33cc9cc802a080269f0253f88020080006d05e258804008006df01e4f8802c75c3a0001011a240000c9850f8000c055e3000381125e0002a08003550082b4800c029474002e08057130013988024333d50007815b5e000c24e8294002e080038b06ccc0803c0801693001008803c,
  0xc11918012620cfb400c04662c4009c080016102074c8112d753e0009006954000920de75406120802c0f0681b8806a080234503426c8012080008b8d6000800c696528000e0800617139eac80640800c11014cc4800c1d469c00aa080081500bc98802a0800a6f1ceb74803408001cf00b0dc804408589bd0000ec802a08000ad02ec00801002346002120801ca504c0f4803a080e675000f18801413efa0002a080008922b24480340805c4702b104804208012cd001620801e01a64c004a0920ae5000010801c411b580030081239d003c18800211c52400229b97f000d2022b54009608000250fdce080365c20bc00240809497009f6c80180808ba3000ffc800e08000c7014560800a13c344008a2260c80020090ef1f000038800a08005e70289448012080098f004ec080e40805fd50002b880a408001bb077cb082dc669e9800a8080186700ae98844a082b1230000648022,
  0x8052190156ac80540811641000214807e3f6a18003c05fce00042080c6230017bc801e5ea4e0002408013190017988004436a1000380801d6301856080660803d190003f4800608459800340800907005460806202b984002e113c40000e33421400d2da7100001008000970fdaa0803c08007130534188036080d5c100024c8020080296900152c81a2c11658021e100008309aaec805408000e90800377037f9d00120800097379ed0804208004c100bc8c802a080f5030016a880e808012c10033a8809805777804600802c9f001c6880606405780044027bb00048b4af00000a02a42c003001dfdc009c14352c0044030fbc00060383c00004083d3f7000498801204db5c002a08273a9000840808c73f0b800340ff9c00026083df7f00004c801203fd9000722e0804005458739c000c08077e90033f4800c08c3540006,
  0x5faa200420080037700462080146aa3f800121c373c00060805215011098803c40e950002e0800ae70c6894800684b1d8002a448e54000838d254001e051068001804a2e8004c080007f0a4c40804e0807dbf00035480fe08062d70002d8802e09c3cc0032081c2dd0004e88048039e680028080004328ba68c16a080134f0013ac817e080370300d7e8813e19872c00380869bc045a082a23b00040880440720b000120864f6f0000ac8016080078b515040804809aad0000c080006708000f104d269008018c508001c0801df913ae208032b2a264003c08003130b7c8c80481de9b4002ad0ce20007c0800f59129678802c08015430442d08060164890001008025190b2050807e08004c174976c822e08001bb460ab8804a0444740148549bc40032080e81b0007d085860832f9f0002dc804208000ef131280801e08001df00b6948018d9afdc002c,
  0x94c21400060f80680054080033703415080acd00cf8002caa25400060020380006c087b35b0000e880420800989002084807c0800d5560114c803826362c0004081f03700096c8002080b26d00029080be08008f90800907001d35002608055850049588058080136d1d0178855408013c3007630807c080049d90c19880360370ec004e0800d8504d49080020806c670009a48082769db800ba087ba3700009c820c053384001e021940001e0803f3d00122c801001c884003208009550e110080100800fe951b1608014027c28004c0841db50001e08032080673f0113b4802a0844ced000058803008a9f80022936b340006080327b083ce8806216cb9400840dabc40094044334000e1000151055918804e0842f250001548028080013990d74c809e059480004c091e16f00004880e690a87c006a08005110070f88002080ac93004ff4807e06aca801f008157e50012a88324,
  0x8002a500a91c80404ede2400260800043080006103a61100480fd5a0012408008bd009cd8855e3b5944007a08001cf00e4e880120800833bd308c802a02e450001e09f68c00462cf808000e0802f41001bdc804e06caf000300800af31aa770801c47dd6800a208000b308000b50b816500440c0d1c00100810d2d0001bc807208002f5056fe8804a0eca94005a60280000100800f5b000ea08020080b27b000320804604dc4c000e9254a8005802c9b80014080006547bde0c058080004908003b31684b1007853ef80001e5f61e400080822ccf00007480180800ed514a6bc80b266846004380800047080004f11de11035408000c50138d8803c080023b08169080803d54f0002208105e3001d1c803c08001330800257089d55007408132af00085c802a080e7dd001f58801cd4d5a0001408021dd000f288094080170f0582308024512a78003808000c1cd2aa880300805cf90166b8804c1f8360009e,
  0x852dbd0000f08062170954000408001eb0a6614804408008238f72e482e808000df0cf76c8180061ce40022168be8003c08002770106b0801ec7d3f40006080e55700028880500805f5d000688801605d9e40066080085d8367f0807a080095501f7e480d60800a57003450804208064030038c480300801ca300282c803c080035b05fed480120ff8700018080b947000360800605b0a4008008027c50235f480be0b64d80006080819d00305480b4080ab8900042c800803769c00300800b23935134803a080568d000cc0802a031ca400c01c008c009c49482c004ac31de0004ec1ab24010808045c700034c80f408014450c927c80d4081773500053c8172817e0001ce028b8401b00c506400e00924340004080011508850c8030080038b09270c80980804973028b4c806c0800f4d1377ac800c01d8cc001e0800ad910e980801c08030850699d8801208005b30402848014,
  0x80e705000d8082640806b2700a878803c6e2a400030080001708000291273e100c80d0a50000c02f528001e3d35bc00420801e070016a8807c125580017c042e1800f60803b1b02e9b480721bc778030a0896df300009c804e062a4800120800e6b000fcc809608000a308001fd0334f9002c0801bd101fb20804808001610800595012651004c0800125042c488008c86d280048080546d001a18800c0801a3f05e78080a8050b900084613c18009403a200006c080074b0069a8802c0321b000b40edb68003408002c500cf0080620830107000964801c0481d4004802904c003c16091402e408007c300f43c807e035e880034080116f0609f08086080ca5b001274811208002e3232fe080240a6c380008080042d08009ef003609003014c0f8004e080047f024d6c802a08f36800ee2999f401dc08266a500047c806c05e034007608005bf003de0801e08008590883ec805a,
  0x80006da267a080460810ec50004ec80f2080008908000b51887d104da08b0cc023408669df0000f480967ae078002a38f89c00040857bef00009c80061d2e0000140800761177a78805808001df038a788024223ce000120838d77000264804e1b79200048080b7f5000150806082c590006608001332b122c800e0818a87000178801ccd0fb000120704f40030081ce05001ca480240802615013044805452ed2c00c2217828002a08002c5054b54800a08035bf0028b08038082993b00046080a8228890000a080391d061e9c8042054f78005408007f79b9190803e0979dfd0000148304081384700270c800c11c16c010e0806a7b000318808c0800a31147280806c06d648012a080060721bed4800c07d13c00060f5790006e4788dc000a08004cf6905408056089e2ab00002c804220521000ae03f11c005e080062305a46880ec02a6a0009c08000ef036e488034,
  0x1f50403f4169df40012080003b041640808c040858000408001610800199117a21003c08015cd001ed8801e0802b3d0387cc8026099c1ef00002080120805a2f021c8c8066209390007e743c0c0016080565d001d88802a08004c705a954803c080cb050006b4808418e07c003c63353400ce08016a90042e08012d5713c0048141e14004e6b28b0005e080010d08004a9034f2d013401d45c01900801e3d09117c80620802ccf009bf880104afef80054080026504ef0080fe0803ae501453484da210bf000a00805077015a5080120cfa1400021a2088005408001fd00f040806608008410b0a04800418102c003c0800d87001884809e0813163003c98800c28e8200064080050b035b08800e211424002e080006b81486080300800a210b19008008080491900fcd080160800d792c2fd48008095068b00001480220808fe10020708072080010f010cbc800208aa2ed000028800a08000c506758480aa,
  0x1a0d0004a02cfd4002a43a5180004ad9ca0003c0381780020106918001e0800313010f7c80d208003c724c4a880c0d82ca80058081711300052881083552a8000e01b44c0018d1d4ac001639afb00050104ab0003a64b09c00260804e3d004e70804808001a501fe20807e08001f389926c800a080431f006ff0800273f65400400af6ec00360801327026b20802c08019fd007048806001e0e800720225ac00a815c8540040082054500116480ea080004f0800065079201013a0801f7b0b964484de082a10007801ede0001408021e50227f88060080010108001c90260c900040800355080071f0084f100240a60c8002c1db4300084085df910000c88028080013305abb8804808050fb0269288006088df3500002480200d02dc0004080011b0f54fc801a0804e910059608030080238f026f80802410c718002403377000b80802a83000a80801a,
  0x8003e5011a00801208000c7acf134805a080184d069258800c08000952d9d50801e0800c5f476b1480ba06156000507021c00052080228502af6c804408f43bd000034803c08b4d6d000094804208044a5001b9880100630d8002c08020470ed920801290474400d008004cf3b7a2c80a2081103b00469881e8080161b019d48810c0800823004e30800e0809ac300c4dc80600800a6302197c84d8671a540032080937300c640806008006650023808010080463d0005a0803604865400ce0800f310365d88016cd0c74005a02521800080801db70039f8801c08004cd11211080c208080d700a724800c6c24f40012083b84b0003108070080014bc2511080620cbec4009608143950004a0804c08000c508001eb04d4d900c23e756c01487eb01c005a08014332556c080621211fc007808006fb003f7c803c08002a100568c830405c1fc029438985c0014081117300053c80120bbb28002a08018eb26d5cc803a,
  0xa96880114080186700c5f08078081d7bb0001a082e8080134528b71082dc03d86801980800f2500a648804c0c08100036c335f40026064078002202eca40006080001f408468805a3a571400960e3508002a02013c002a0806439002880800625335c001e080058f0282a8803c030fc0001202765400420802b69005658806c08018b3001d40801408204a10000b8800606830c00460801cb5008580800208005c9d35d24800aba8da8000208018f50d862c801c080032b01dcf480c60800359212520808c039e38002e0801a030b11bc80060803775004ce080500806571002a8081b00807bc70011e0802e08001b722076480022e6940003a082b001000624809813f5ec009408001610155c4814608002934eb93884fe080120d10d62c802401c9b400460800dcd0012188024080f847000330800608f034001208004a304cce0800c596028006e09b9740016,
  0x5cbe4c009c080014b0111a4801604c158003c0800071027060800e080015101801c800a11f070002c080247f010f58800a06f5c40032080227f00e8a08018174dd0000a08ed04100006c809c03c504000eb8c8e80058080099b00c73880980800ae705910880e81631580050080436903a3e882921e8a2405ca080158301df40801e082d05900086480260801d990019a8800a030324000808001a308001d30301c500160802405003528800208031db0282148040097caa900000c8020a45e3400220452a00078052ef00074080dfb7002828802a081b619000434800608005d53fc08880822baa3c008c081bff7000674805208083b1011f58801429a040005a080f5c9003f34801c10e93c000e2c9848001608018c7001b548008044bac001e080012508004690124410006086b77100002c801808008715bb644804e4ebd080054082f87900034080220812f1300110480500280340072,
  0x819c390011ac801a08033ad0024f880c6ac9094001608005cf515f70803c0804801008e68804408069bb0018d080940a9128005408012d1012d20801409bded900000880f40801ead07b5d080c20589dc001c080003d08001c957c6b50032080f1d500019080220ef8740042080081501bfa8802c05dfb00060080222106de7080fa08032d100aa648020080dd3900016c821406ca140206084b1b100003882641560a001540800b6f00c438808c16c9a000d808040b70048d0807814d980005208052ff000c5480060801ba7001bf080180503a000120815fcb000bf4800cb29b6c002008026d5001bd4800401d9f4001e080349d000ae0802404b6a8000e0ba514007e374180002e040ca40134083d6630002d484da080038f031e9881e47a49c00030080062b0b2920803e29a37c00a61e5f28001e08060ad0022ec80aa08004cf0377088028082248100007880360800d69002c7c8008,
  0xe05cc00286343140014080d76b00534480104a3064001408099950007248090080dd5700523c800c08011ab000d04803606a070000c0801c8b00df48801e080610f001dec800404aa3c00420802443006810820c0250d801c808000b384744882ee081af170000dc80940d5f540084086b8c000c082580700068480244e9ffc006059a33c008008007451eead480287283f4006c0800aed00486c805a7fbfc0003622ea4400140e471c004e3aaa50004e08025cf001d9c80be432c18003e056e1c001608008a59b67f080140809929005fd880100296580014080067f003ca0814408000a70f96388018082bf37000068802e47a9cc0038c486dc000a080051b02a558802c0800049080015b1a5a3101f0081b9a70000f0840808dc0001e2080187700133c802408010c90045748058081c17b000b34803e08091ed010ec880300ffff8000c0800035354710803a,
  0x80269b0058e88004486030003608001851e6d5c800c08013bb0058d4808a0801ab9025ae8801e080069d01289480540b001c00020c36d000100807cdb0004b0804e080188f004c1480020806fbf000d70809a080a2a9000954800608000bf08000ef1dd9910030095dced00003080480805b3d0003c0800c0477a80014081370b000980804208002d70078c4800608266d1000df08024080260f093e68803a0801c2b08c01c801a0866cad000100803a3c0bac007a080914f0058d880181b72f80016080010f0c8ab4804866b784006208008e14391f88018080015d00ad18829e08002ef1b86c4801402eabc004e4f60b8009408083ff0031b0803e032f24003a778da00012a7badc00600835a7700039c824c0800ef90047dc80020fd12000785333f00118080ce0b00210082100800025061320805a080091d028464807e080049d06d530804a5bc2740012025468000a11f10c004a026470004e,
  0x8036370216608012080a3db0014ac802c850e4c000c080254b00393480040809b6f00048c801a020ff0001276007c00161000049152a008006110184005c0800bcb72802c800c594394002802bc440030b72364005002a4e40052100000b08000e37e183100140800e7d5729f8806c1b9fd000a22c5bbc0004049ddc000608029ab0005888044149bd000a8080049d08110081ea0801307002c4c83fe08001cd1852f080c41df98800061f44cc00a4080463d00235c806608007090450388054116c2000180810b8b0008308016080005308002a103170500a206e1c0000c08016c303f108801827a458002c0772a0004c0898a2f000018800c08000fb0649b0800cb92638004808000890c7098803801c598012608000831b634c8132080032905e2688018080051b0154a8802e0800ed1215124803c327c9c00320445c0042601ca74008a4e16a00294,
  0x8125f50001c0832807047000661f9e84001208002f575d800801a32822c007201af0800884e0648002c0800eb9005d8080420801bf71db33c8016044f7001ce082d7ab000084806c021624008c0801279004394800c080011987be84800608393e300022080a60a2294001a08020c3002c60801208018850010b4806608040430005f0806408b7b8004a08004fd37df7480d607bcd800360802f8300096c82a60800e6b00f870833c080dcc70040c8802a0819d590006548086118e58001c080078b02cee08120073aa0000e080015d551d94809c0804b0b000eec80726554a8003a08000b30bde7c806095efec0014080307d001afc80423ef098001c080038f0b9c70809e07394c004e08008dd0153f88054081b6a10017b0807008527c3000270801e081afe3000504802602a84804ea08000290b14a480c2b6b09000fa080899b0124ec802c0815bef001a14804c152dfc0006,
  0x806f1700047c802e6658e00014080049d011798802426e3d000300ebdb00010081568b001a70801e080122b32e4dc80d404e23c001edb6230001e84c9ac003c080d34300391c804e29b480000c0800241621cb8803408014b10b0100801e42152400b60800509002e28801203932c004e08005c90086d8804608009ad1aee248156066ba0061809397210000308050c9b050000c497408003002c45800420ac0cc001804274c002e0800191014b988194082b1e1000860801c849c48006e04144c00280800bc3014d0c8080068c84001008204070004bc8072080062f00493880f25136dc000a280c80000e01a2640006087d24f00002880900800c5f0038c8801233916400160801cb7022548800e08095e3000e54800a080051701e1f88020081018700011880280830c61000078802c17de9000040883f80050080c94100168882f4,
  0x8054d102133c800c30c5f400e006db0400ca9192900018035280007e080285d00362480501041040198143b6c00063621e8051c0801ad5003310806ad12764005c0801d9900baa4808208047bf014460803601ff8c001a039bc0004e19b22c000409f0cc0014032d8c001c04455c004e01e360004a080035f33037c81e6080095f006940805e01c0a400080801ebb0ad5348058080373f0322d480060805ebb010d58803c0805cf90039c08014080074f0022488096080017f022e748040354f2400240800e271152b4804e08b8d8001e0b5c2c007495a35c000c0800b650d1344801c063edc00f20c8a5000b20800a630ee26c833608004a902dd2083a208009490026ac815c08007d3097c8c807208000710800527068281006e08005a721556c80427bae200036084622f000034800a080690b0013208008080ffd9000230801809bb2f70000208012,
  0x2d690c01dc1a2c94003442705c0050080119b00f5b480c004498401420800c070034388180573d680056080106905d3c48030075bec006a080982f0001f8801a0929bdd00002c8028080004708001610915e500249d16c4007224352802040807c81012ed08282363b64000c08424070000fc8072080cf190060f0801801e8a0005a0ab829900000c805008024fb02b51c8034080151f04dc1c8014081e33b000ff4801808004a34a23cc809c0800a61002c14800a08001cf278b8080081e0970000c316288001010fc980008541f88025208077cf0145ac80c00801241002f5c805801a0c4000808003472a3f64805a37951000cc8bffe8003008039bb035618844a0bd4ac00460798d8002a08006d90b89bc8006081136b0004f880660802aeb000a1480203babd40066080001719aec0808a0460e401000802a55013944803608018670915c08084080043f003888804e,
  0x2a48400c4093b30b00000c808c0335b4014208002f50066a88026080222100202c80f608015bb00ef50818c2b5548046c0b6dc0001a080123100262c802a072e9800048229300036084b3b900009c801a0800089090ad080100803c35012cf0807808002a5008e8080c00279000044080262701af6880ae63305c00060800dab011cb080543d7468003a0801471000c8480c0080475d001ddc801802e41c00740802eb1014804805a0a218e5000008806a15a7ac00ea080847700de0080120800445742074804202821802ea08000b302bd6c804208cf0001660802b3100e70c803804c18400cc334c9c001010853400b49382d4005408001330a1c7c830e7a08a0004e0801d690026cc80161b46080036080170f010f44800e0c90d0002a080ad650003ac80180806f790025fc801c1a394c006608014590140888008466958000a080bcb700024c803c,
  0x8000530800089271c0900cc727e60001e080103905f40c80300e34b4001408005c9030f648058080002555baa4801208029d7011bc880ea024bac003cbf90ac00d8080037108c7cc804a080046308ed48803a08167ad000b04801808d3fc000e080115f01c7988004081012d000750801e8ffe5c006c0812ae7000834802603c6b0002a570fbc000a0879d2d0000788012080470500228c806608016970c0fa88096080074b079e3c804e0f02700104080358f01b7588054080017f00a58080060800d8b142324803401cd04009603dfe0026a086b6a5000024802c080091d006fac805814c904015e842b7800ae023d8c002ed0a430008408012df004368804408009d9002800801c08081df000f48804811b54800320820f0900060480345adbb40042115c980092080007f3e2b1c8010080881b00c9cc80680cc374004e08045bb001a78806608066cd008a14801805fa440018,
  0x800f4306875c800a2e0440007408002e70062a880882f51e8001208002e30219cc805a080f0170006f08024022fc800680805707000338800608034c90004548180081032b001fdc8316041520010468132800f408045af00693082780806e17015ec0804e0805deb000824804c080d2350063cc804806d68c003e15c580000a08708400a20800e57025548803808001af00a4d8803a0801e3d08c0948006080222b00490880420b66ac001402cd9400760689a000b03c5bc000820804eb3010944806826ac2c000403bb5c00260801391045448804608b344004808001af08005f300ea3d01821d291800a20fd534007808515c500008c805808055b1000354800e0a54587000008801c19e24000480800eed006390801408016af0020188030081f16f00089885163d030400f6080013d1b2ef080283a7040002001ea00001c080026b7cd9588042080247d07059c8006,
  0x9b0e001600800347dca5e08042080041b0384b4801408018b919bbbc807c080682d0005c4801a0811c0f0003988016080815f00020480080800b110052e48052080048100451880264daddc003601bd70003c17e4080022091bff9000024800e080194900b7b880246c6fd000181826e000a203fbfc007819b23c00240801c2b010bbc80700853f0900006c809808444d70001fc82c208028c103cc30800e08006b900bc8c800a3cfba000ce1bccf4008208004cd983280802a051e7c008408009a90038dc800808030a900d23480520414300008d845e0001266740c001e08000c105a500808408005cb00353880b20b868c01f409ce14014e08002570ec7f081d008681a700013080be08034ff0009cc805408055e700089481b808009550050e480ac09a80c001a08e210002a0428bc001e0a534000840802405005e78801c080025100c480800c08028bb000a68804a,
  0x80074f003d74800602dae000421ce7d40014034ce40040106efc00420803b710016b080ce038c0c00fa0800a7b099de080260802ba50032ec834e0800f290329a881480810439001c68800c080f4750008d0801892316000240800851148c38801a0802ac502a184800a080050b1e6090802647278400a00804bb502f2bc81b0263d9c010803900c001437ced40040115fa4001402a58c00540800805001f0c805a083e30b000058801602cb2c001a080cb3b000758803a490404003e0c9bf8007809c0b80028080154900d09880a245293400260800bcb002af880520afb3c00260bb1980036a6b44c003c05f75c025c33782402d6080026503ff9080080800427012b8081388fafb0003c0e40080006ab429400547e149c006408026c301e42c80240812ccb000654800c0800a991046ac8014080ac3900092c805a,
  0x80472900280c806008001bb1551ec812c08000470622c482ac0d3f340396080a8b5000190801c02bff8001e35cfac001e08002577486208050ae02c0003c424808000a0805dd300f81c805c506af40046080001708004252c8351003c080e0b7000168805a080555b001fa48036080015b06aae880b408008bd2c07f080300800641823470801a3b479400420801b830008c88022080a4e10078fc8014080285d01c1b4802e04dd90001e0809bcb00084c80cc08001017a91548032343378004208000c7080028709308d003a08037df0029a080800802e2d005e6085580800b890596308046084e1490000fc80502885cc00040426cc001203cca80030b38278015e080db2500110c80ae4d162000c603f5d4003414d1140012081eae50018d8801403ce60004608001a5080030500cbad003e06ea0800160800313080052900ad65001e2b7c1000440800821016018803401f440003c154b48004e,
  0x6b2fc800420379bc0006080215f000d98806e0800cc73c9704800408009352e26b480303b2764004838010c0072080004fdca4c0800c7a09b800200800f17022b5880120cd92401560a8e780006026ccc00060800b65001580816828b0b00126080ac27000a3480661423780040098568000608043c70004748018080064700b4fc80120802e39025ab880420a32fb100000c80780800293085a6486da08000490423708076080232f002634800208161e70012a080164edc2c0060082211b0000b480480800bfb01c65c8026066008002ab3519c0024031154002e3f6660002c72be180040024c1800847bf000004e0ad36400260800ac10750588030080014b039758802404a63000361bdb1400400825e5f000f54800c0801cc902e0ec8090261ad40036080069d203d608008080006d08001cf11f991008a08051f50021dc80540801d9f00117480b4,
  0x2b06c8001e084667f00024c8006738f60003608080c9000c0c801408086b300034480880800577c055ec80380801bd90097f4808a08007db27b2488220080017f0202c8804808009430140b8801e081c03700072c8054035544000c08056d50024cc801408e090f00006480180818f2500255480220805ced024c9080d402feb800460800f590025bc81f8080396b0333548216080ea35002ac082460e68d4001e063ee8003009d02d3000018807a0802cad001acc8018af6294003c02d3bc00129c7df800c65e757c00360800815b42aa0804201f694001c08087b300044480502d502c00042e91c400e608023ad00083080762f1d2c00fc01f80c0066080007f080024b049681004402270800300f980800186a64f80024080642b0008208096537dac001c08004a30050f480500802ecd080fa4801e2bc4e0043e0ccfded00000481a20830745000060815e49c724002e,
  0x58acc00d849d4d4005408e781700002c80180800757004ab4802a080103d0045c88018be1998001e0800cb903a99c80103621b400680828f3100007480783af9cc03ee080094d05cb50842c0f71b80042080b70d00107480cc0241740014089903500004c802408001b108002d704046d00960800c0b10a920800a0807a0f002b148006080045d3d8540804211457c00140801367112fc4805a0800925004ba0805408003553ae838803aacd9f40014080029500af848096106d90003a080d31500065480e00800905617744801808005290192d4802ec68190000e139504001e080fe93001f888036038cbc00960eb7c000fc08012d10038a8836605cd94030608023dd027e90807001d3d00014080307d001ce8800c080010d08001253dff71003a080509f00099c80480801003006804801e01e3f00078080d427004020803808001b7080024b0288b10022080e8e500018c801e08002570207908006080020908005d5011c35001e,
  0x501d8001e0806e7500041480bc8e24ac0004085af01000054801208a81090000188042080094f063474807a08001a5037730801e1391240022136e90008607b78400160802419002f58805c083e4f10000e0801208140090005b48030080aa3500020c802e08001a3063180806238ee1c008208017ff01cb188320082f705000068809408021f50013b0807a080092f00a8ec8010080380501301486188a1c8c00140802da100f61c80243dfae4004208003cb00773880046aec9000140801b31023af8800a080819b0001d48054063c9c002a08011c30903a88032083b4b900008c8012080074f0049d0800c080124702c588801c641700003802cff00010080fb4d0040b0800c0808b91001788801a080083f03920c804208008dd00412080300d5040001e0806241000e5c8006084336d0000688040080109d000e5880440d0d90009608396bf00017c801c08010c1001b548002080006502b8b880480769880042,
  0x802cb70c135c810a0800c73006880808808becdb00003081be0801c2d007ea4803408029e90082a48044b6c18c0018230e1c004284c97000840801343007958803c080f8810001108016979854001818087c0048080002948cc54800e0bdf0800226bb3d4065001b2bc005a0807b37001010802e020bd4003e2ec298001c08004c110ad608008606d90002808000c108000e346dc41001a0899cd90000bc8018080025788a83c8048c03cbc003008020e3000f04815408afd9b0000248092080115f238220802e08110870047f4800c035ae4004408015c505bf54805e08004eb003cd8817a029cdc003275cfd0002a082c4970002b4802401cf340004221664006808070e50152a48298d8df8c01f23b9b38003242bb8400184c9bec006408025bd00108c839e08016250014f0804e171784003c080019908002c500c525007e082cfd70003a0800408016db032a488018,
  0x80b3cb0003b480660801169007728801e08002571393bc803017250c000808005817a6b4c80540cb028d00000480220801999001b6080a20802e1f005fdc80c00800f070548dc805003089c011e0800a99004bc0805c082c8e70008488210081316f0001588108080586f0002c88156080b48b0002a48094d20c0c002a080148d117810802409bb68002a0fd4c40012b35650008008001f7080065b01007101ba02529c00a22e6f6800320808eb1000214802a0800851028400805808000a7798a5080025164dc00400800a6100ef34801e539250005001d530022008002f50140d08024084d9e3000108805c0879b0005a08008dd9dbdf4805401df14031208000e500ff50812c5d699800cc0356c0004620331c003c0800c9d72cec48038080144500788c80840800a85083ccc800a046e90005a425bec0006dd36100014032698000a0830b9f00072c801e080041b0057488072,
  0xd281800284c7b68000208343bb0003d480360c2f48004c024cc0005c0808d23006a48805808013810326b8804e08001c9019ddc805c0856f2f0000dc828026de6400de524c2800b4a0386000a208015250059dc837e0802af1005ca080200801f9d001720808218f4d4000e322540001208f404300001c808a3eeb58003c080019901ba30803a080043f0bb62c800e0803feb01be00802a3545fc0006128fe0001208f621d00001c804c29103c002608001f70bf63880240802ea503a2d08010080017b00a2f0800e0803eef00160c804c063d74009c08000c12193b481e247af8000c60807e4100517c805a02314002f225266c0014080f3050003048012080085d549b5080100207f0000c1250e80062080c8b700827c8054080a7d70037e48006054220005e0800cfb02898c82ba022970015caf5ff800060800d13062dec80280803c6506375c806c,
  0xd9e9480006309c0c00f61361a0003837e5b005b64c644c0024028b3c0014081e3590002a4806a08000ef49a94081bc13af5801c202b53c000c1d9d54002694f6a0004c08792a3000198802c7862f00048031ba0004e21ddd4000408186d100015c803023dda400800887b2f00004480403f0a8c002a8247d8005499bbe0001a080bb91003844801837f804001e08fbc6f000040801e10342c00420800a8507af0080b40801d5d008c48801c8ec9e000200800c310090a080240801723001dd8804008005b3020e98828a08b76a9000094873078a47c006e026288003605260400040802f57000bdc8024080067f002a3c80180ac7a6900000c802408002950a3cbc80020800ec3008750802a080c0110005a4800a080909d00f558803e03fb3c0010080010d75579c8026628e80001808002a1021650806408000e9045c488038,
  0x80ab19006db480a0086be430001d48092a1a6c8003a0806673008e14801a097518700001080720800f7f00190c803408010513f77f4801e09a57e100001880144776a0004608028d50b4e1c804208018b3002df08062088689d0000c4804c0800b9902610c802447942400ae0800a671b6510804e10d0ac007e080002b0eb248808c08002cf4e1720802e2ae1cc00140801e2f06397480a00a07ebd00000c816827f6fc025e0800151011c1080aa0800595286c0c80280a1ff4003603abc00080080648d004fc080240811a25000308803c0803bff005b0081320a8e74014a126868004c3f5250000c080376100b3e8808c0800f4300a4c0801208019a9000dac806c080cf9b000fbc804cd05c6c001a080193306b878802a0800977007c94801e13af980034080064700588080360802345002574802a08004690459c0803e0800c61001f8480243b9924000494d6dc008c080158300d024807008028810193448012,
  0x8008ad1dd200804208009f700bce4801e0b8ac000100800185085f20800e080032b2c203c804013c0d400020811bc7001180802a0930c4001c986afc0054084e30b0000fc80900804b49007764805008001c9135c1c809c08064c900fac4806a201480002a080e7cd006534817a086c571000078811c020600015011f62003000800a930048e08190725040000cd88f88001408030a9000a00802204faac00249453cc000e345a4800645d879000240804fa90045d8803e024094000c0222bc001008008e90e507480200800083180d84802e08002091ab4e8805c080b1070008c080540804ad5000428801214d34c011e072c7800424af55c008a138420035c03fdd8004201eae4029a081f787000770807202926400340210fc0054080599f01695c809208004d56abaa880940802f45003630802a39d5b400480278f40038,
  0x81b7bd0003e48032080097108009c7001821003026cc0000240709a80138080260b012bd8810c080afab000b10804208001190141e480801aa82c000c080017f0f25ac801c0cde0c0026080013302d55080120800679a68b5c801e08001cf00a1b0800c0800fb3098828800c09cc8000121f0c34001e08003c7041d20800c08000b50234c8806a082d2db00027c8092080e71f00355080b4088dc5500003880280849cc70000d880560812adb0010f4805a081e74300066880a2080001d2c92fc8070080080f39309c801208018e50b78d0806207cc7c02320bb188003c76ac1000203b1850000408006235925788038081c92d00032880942e953000d26f91ec00142e6bdc005a0960a5900001086040803c4f002a1880066b8b24002a0800a63002d78800e01a74c001801f82c007808247a30000ac80360827737000920801605f10c001e0802593012558805608001190240a4809a080420704ffc8802c,
  0x804d29002dd0804c09c8475000018806002ce0801a408007f77ec6f080621afadc01c20829f170008788046080049d045a8c8006081b817000090802ad3368c00e008281e10003048054dd6174005e7338780056080b7d100016480040801d390044648026175778005802fec8000c08001bb080085300ba91006808ff58f00002080cc0801169000da880a6370bb403740e1b1401ae0800bc3196818802a356de400300a1675b00000c803c0fedfc000e1e8d5000421cc23400064ffd2000400562e0003209ce1a300001c80700800de700120c8054080c49d007efc801a080001f10540081c6080038b39a734801a01edc000de080026b04250c805208003df04f860806008000a723da208020037120000608086870002b48040080051b0051b48096080df73006f7880d22bae5c02ee04336802d60801d35006294800c0831b3b00083480501737d400160800829002868802a,
  0x6e230000408a528000e0801e13059f6c805e080006508000c583c0110032ac740400460239a0001408363af0004588166084515d0001a481b2080074b005ba880a00376f8008a2c8554015608001670c2ef8819a0eb61c022c080183500c42c8162080265901a4a8800608007510112ec806c0824643000774800208004430230f0809a032e8c0008c523f40016080091d0271e08014124fb8000602e52c006c62acec009a080013d02e1a0803e0803805042f4c8042080065567cbe08028080303b002df0820608005bf009cbc801e2fc7f80024080570501b50080a8077ed0039008006fb008b308010080017b02625080480811d350003608060281a6000066f8dcc00600800c61006e6480e630d5680046080010d037d34808006e59c004c080092501899c80b02bc0b40012088fc4d00002080248d02f800040800b1b002b50801eb6007c007a081e64d0008208318,
  0x800b893670b0808a08034c9049584803c08001753f519c80080800a9700388c80ac0801849001dc480c621fab00038080062b07b080804c0d8b580206afce44002209edf81000018800c08011f5016380802609ad5c0082034050006008007bb003090804a0800ed512a21c814803062401d65a29e0010cbb0e780042087e43f00015c80720804e4f000a20816e37da3c00120802d65049920807e081070b00032480020802683010360800c04610800120801ad70c0544810c080082301f674806e0282b00084081981f0002a881f20bff5c009acec910001a082a7b700031c80a208018eb000c588094105c300066080185500adac801e08032c9037ed880200a6bd45000008811421e24002460f1d2400b20e37f00048080000d080006b84ef4100201b34000066178dcc002808007730b38ec801e0805b2b00d6f880260800fd34f7ccc80460800a1f002e5080f211f84c007e,
  0x801069196f5c82780809f890008148024080a2a900035c800a08003d71cb330800ebdd12400180805a0d000bd480b40c8914000a89f478000e080b28b00a5d48034a85f1c00b408004490041f48062080080f0086f8800c02f420009a09a7c7f00000c82cc0827be30007fc8090080013708001b101ec3500e20800059132ab08006030264000201e760007608007450cf1d480180a3153500000c80720805eb7000420800e084610b00005c80424000002b23ad2c07c16dda80044080f233000280801c098df4300001880aa20224c01ec080273504b3ac828e0842bab00020080042b66f80042ba2f7c00540de714004819f53c0002080052f00d70880460804a0300207c80841b461400e42c807401460800b93012130801808012b30011608016080da770016d4806e08401fb0003588010b6578801b250ffec01980a8254002a0800959013130801c090174300001880620a62340052,
  0x246164003005ee5c000a080005978fff080021f9a0c001e0800481080052900397100160800751083a3c8044a59f94001c03717c0020080d8e900052c807e080521b017738801808021fb000db8816608001df17d14480181b9f9c01340801bc5002bb4828c08016ed006a44803008005570066cc801e854f4000c60503ac006ece8ad8014a1706ec017e08000490d13e8801e080332b0114e48002080c893002708805a01ec64002213827000600803491004230809e08002a503cbd480b42ec43c00a00800d3f04404c8002081ef25000f6880760800fa1002fc48096131e500002c855ec005e0803b03001e90801e044d8400020803f67000cd0804e0a666400342bce9c0018080ac37000504842c0475bc00d8347cdc000e0239f80048109c48000487eb2000020cebe4004e8b9c40001044196000383c8e3001ba,
  0x249284001c08044d70004a4808c0338840226080157d008580804e85be340014080036d00959c80585e24a400ba08001991d89f880120800b6f41438480260801a690040888154080002fddbf8084ce0836ccd0005dc80ccb2bc3c00060810e53000b4080080940b21000010803c080b0cb00065880462e4994000e08017cb02aa10800c0802a83000b08801208021b50097c480520802b550add308038080068502d640803a0804771004944801808079910025a480441045dc006c0800fe906192480880801b6500d404801208026b3000d6880500800dd30054b880425c6c2c000c08054eb02abfc813e03ac9002140800d2d0027d8807a08140db00012480c656376802320800c7708868c82540801949036aac800a08000891d54b8804a091353d00001c8042080010d013030800a0974d6100000c8020aa9aec005e0801a030865208006085e0670000b48036080314b035238804e0803f7900117c806202eec8018608038cf001cac800c,
  0x17a40c000402e52400060a0f680090032d18007e48b97c002001b10c005201cc3800246e856000b0080009d08000c17eca4100240808095000208801e080042500f6a4801c2b1154002008d4ff900006480460800a1f01d9e8820608093ef0051c4829e0800f17039c308186085f687000054804a0800ab5005e30801e1373e400160803901002028800e080003508000493b8f350006080ac9d001840800a105cb400420800fef021a988014081d82d00028080161d30c4000803a9940004080708700192c801208001250248b88134bd65f000460800053496ca48066081a99300046880e60800e27079804839409dcb3700000c81a6080312d009e4880cc080089f006380800630104c0030080c11500052c801614fc5800180c457800e008005ab00b6388010080392500e148800e0801e9500358c801071d894001a70442800640800329080039702526100180800013080035b0d0711401231f17c0098,
  0x5466c8004c08004fd00b400803c080db8500796880b623e364001e08013d50018a080661d2b1400d008036e3001ca4803e08000a701c988812019574800c4080013308003c70126f1018808c0cd10000a0813608012d1000f3c803001bfb400741677ac0364059bec003803a3240016080012507f788803c080690d00555080540800305007d588006081ccb10006cc809602c790000250ba3c0042039308007c10f3500048080020b2098e080060957540008097227900001c801807345c00340e71d4009e0f4390025e090adcd00001c8006080f409001aa88210064778000c0e5e10001c08005b328ebb8805a593ab400061d8098002a08078d9001284802a3800003c85e90804e085166b00003c805408012310156fc817a49d32802ee05e46400620a8a48003c0805f950026c0801c5464c8001a084859b00003481f208018070029f080ba,
  0x5ff900004080118d001008809c2b54b000cc0836c2b00004880c8081a9a7000158802808003cb15391880ce0a2484006c1b842c005811e3ec002a08012c1001d4083f8080107300d9f083fc478c4800101cbdc800060800101080016704f86d00b6080026b007040801008031450047a0803608322c000802821c001c08013190c3bc4807208002810e20c8807a5edc3c00181078dc0090080296f0060648028080018500b42480421fdc1000a27ac5ec00480805d13003b048008041974001c01f07400062a07c8006234d47c003401d3ac0162083e0a70004c8823603d82c0022306738002c080353300f3d0803c08060370003f8805808002ab5b52e88012080021d080024b07b48d000c08016eb08109c81ca24e6a802f808024290377b8801808264e3000228800c081fe4900162080500d1e00003042a120003c0802d4d000e18803482e8400014,
  0x8004cf08e434800e080804b0040c0809c18926800901410c80016080d7d10002f4801e08017e101f200802c080153d001cb8809a080071301bfcc800202fed004d8080144d0492c081da0846d8700006c804a07fa480064668c10002a6e0904000604ecf0000219ce8c0012080261501745880360f2dc4001820ad9400460800259010800809c1d8668004408007733bd7c080580803a5102139082942216b8000c08003a902ed7080480800a2120844080080800443214a50801c082255f001338804a0800f472e1974807e241288001e18806c00046050dc004e08003ad02eb788020c8ba4800ae08473404fc1c7e1401320cdd7000260801f850009ac804c137394006008015971facac80260802285029ce080060801ac903ef2480300820db50014448006080188503a61880040800061577f20804208ae0d1000024802ccdac740010081ba8700039c801a,
  0x80576d00b408804c0800133010560803608295c000608001190418c8850003614800cc081ed970002b0812c080d0c100071880244abe5000060a0c1c001208001eb0caf008028023fd0001e080319100162c80060800841137508801a0fd96c0094080aef50046d4801802e68c004208576a3000198809c169e6000060800bcb04c19480d2080027700cd50806e0eb8ac01e048646c00820801525013290807808002f90574e0800e0803d2d002b7c81125b06e000b601b63400d002f82c007218ee5001aa0dddb402fa0849b490000788008879c88000608002ef358ea48006081ddd700064080360803c11005144801c08141af00039c808a087438000e08014990017448180026e5400220800427005538817008111670007a880180803d9d0017c880c60805da3008aec803a08048070093a8806660aa640014080161b079f1c80ca08091270001b0818c0800295080042d0063d9004e,
  0x4a7a50003c080440b02d918803c08000a308001eb0196210048081032700129080442c6ea800240800edb04c30080f408d13f90000188014563f90003a4ff434002c0804de102670482163afb080442080011b1b4cbc80423ce370000ec0fe840022388a70002a6e874c006208013270dae48800a01bb1c005c08001b720962c80401c1634003c080223105ea6480189df5cc0012080050b021de08084034728035c0843e0d000160800a0800139013104803238e388000c25c490007804d660001c08001cd0f5a18800208002cf24a9cc80040807a2d0019bc800e0802d07004040801e0e86e400a808008150035fc81740801085005b1c81d813bf840080c6f3d4001c537bf4000808015cd06071c800a08000c508000e594c441002a08d084300003c809008030d1000954800e0801bc500f0d080220807a7d00978c800c1785b400900800137512d24805608003e50cf3888108,
  0x80246b0023c0837e0808b0700311c818c8475f400062a85a00004080107b4e6a08809e0565fc0010054774002a047ec80036080484700105c8060080394100f99c806c080492b00045c8024082f7400ea08002a504024880a40800043546700804c08173b10004f880ea08000a308000ef02d235019a0808851008fe08052080658d00159c80120828a030003d88024081bd79000150809830a520000c02cca8004608089b30030b4805a1f1c58001a04f3c400a006c84c006008003a137b27c801a0807d3b00d520803a157e840054540264003008093dd00828c802011e8ac00700b616c006c09396af00000c80f8d8bddc015601a870025812652000245d83f805a40802a83069210804e080006d080055705b5cd000e9252f8005a0800dc90219a4800a080d2fb0008d080321a40a4001e0c2210002e0921c7900003c8018080008b085a4c807208012d1005e808018,
  0x23bb000240801acf14c328804eba350400a41eecb40016080059907957880b408001150f29d0801e0ad694001e01e588005a02d2040006081f74500007880020800aab1ecbe4802a0305600006080036d005884803a27e0a0002008007cf002da0821c534b98003a08038cf00d254814006e9b400540730cc010c080019911e64484286cfefc000a1cf5f0008c0801697020138801c080152b00c180802408003d164e0a88038026708005e9460bc000608000a7080028707fe01000e0266a40004080006567434c804e08008bd00924080140da72800160641c4003e0808945000f7080b8080008308001335295010036022fd403367ac6b80026036a5400483f1dfc0018028f0c00182641dc004208143e10001e880223716dc00320800655071b4080300803f3b02a3a0800c459418000608568f7000194803608018d1002a708048,
  0x80056500369c806208008210023b080469804b400140b84ab1000004801008083290027848008b0f56c00300800133074b6c801e08000d301ccf08012c1b07c0016080003d783c00805c0817321002638805202166c0050082a14500031480420802531007580816205dc5c071a080075152583880280985999000018801a08e95eb00001c8010080040f0d3fbc801a031150001c08044590048d8804a044c2c00340286bc0018290b2c00562b6720006408000430dfa8880300801edd00127880420289440114080358f015894802c08003f5014b4c800a079aa0001808a80b50000308038080128f01aec0802209766fb00000c80020801615026758803c0812f01001000804632a60c002408001cd009ccc803208004690aaa2882280802231000d8880a8080006d08001990347d900c60817d730029e4854008082bd00086c80a8082552f00008c800a0800043080007125df2900661f06ec0098288064001c1c3df4002a,
  0x3f3b4c000875eabc005211386800560571fc008e5dcb70008a061ecc00bc2148040432080010d8c0440828814c03000309a15d0000c08048f70389c8810e08008db0620fc806420351400320800337006310805a601634005271ac18009c080004308004cf038fa1001881ed300012024144008c08001af0800359009d6d000c08079a300ffd480280ce28c000c081027d0002dc800608481bd000078801e09d40400300803db50004a48018069c0c00420947b8000c041a00000c111cd800f00802be7001848808c080279d0219b080ac0804bbf013bd880c608006f10cde6c848601d10000320861f310002448046081fc490002d0804e081a5cd0000cc801a080274d0007408012080e74700022c80520823cf90001c8808c6fdd20005e08051cb000a2c80ae7f471800ec0804b1303929080460ab21c011a080007108000c7034cb1010210758c000c,
  0x8008693b2abc80dc08003ad08de94807409919400940c09b400aa08a56000580800ffb00a230800808a411d0000208064080004903aab8801808001f7035aa8805c0803df30088d081ea6a7fdc04380349d400240f7a94000e1ce84800060800e7d002bfc80160801a4d023490803002661000440306e800240815d4500056081080800d7900611082f2262554000608006d301a8208014080017b00f218800408015170219f08024080a2a9002fb8800e080a187003d1c802a0627f8002204d07c00560421d80064bbfc8000740e517800fc0802345008d2083dc0827851000168800201fe5c002e430b78015e140e0400e8081727f00038480c60846f630001b080681a80a0000617425400362e1d8800100218e8000608270eb0001bc800e5391a00006080151f00699480b20f0570000c081b551000ee8806c08004257e0480802a,
  0x1056c803420bf0265000004825c0802e6f000774800caf8f24001e08001b100eb08801e713304000e080a897008d5080100a7d90004e080183b02b0ec80080800d87009614801cddd66c0006347e800104081e2bd001ac8802808004c741b39882c4080a1c3001f2080080803209013510805e08012b9003c0c8060087dd3500003c80844f99a4000808000b3383fec800c0911a2b00002c8012080016106f040801208d76400f60892d000f60803c17002f4480dc08002bd03a2b480d40799fc00c6080ad050002a8800a087b71300003c800c035814001a5068e800460800371036e1c8086084a6a70003a0804608002e75a5c6482d6096e6e30000188356090e8c0016082f2730001b08024d68eb800080801df9035018802e0800e6b0014f4805008062db0009f4802e081013b0010e0800208271210002ec80ee033cc000440800dcd0599d88022749bbc009e08001df5d4148808a045d4c00b4,
  0x815ed100039c8176080010108002090199c1011a08078d30066bc801e08015c501fdb0800c7d7ce8005808a87a9000078800c0800a21001b90802a08086f5008634800e08395ed0003808064076d58000208015250046b4801cc4470c00503420f40022036a080044080028320e270801e0801181001d2480220800449009e10808ac63024002a07e708001e0800bcf002004805412003c002408003e5019ee480120800d790019688032080128f012404802809279c0204080047f046524830c08017b300216c801e080007123cda880060ce664002608a36c100007080340c83580014087b7b500002080120800377084bec80b404d73400340f0c840056072c400012080247f00317c80e808006cd00a26c8054080099b0186248132084fb8b0003c080f0080004f34c1a08176162b6c000608110bd001ce8804608001cf01755c807a080305507fee8805a08007730241848024080029500bee480360800a930162808084,
  0x80006b02622880120801297001ebc80221423e000240800ae7156708803e08000ad0f4f2480040800b29005724801208004275f94f0806c0801db7001338800e020e9c000a071ad80018866ef8002c080325d0176e08006060a9c00460288d8002408008f9031800806c0803d79002568800c080038f03d89080da080277305966c809408184150004ec802a080006d0a43a0804408005fb052b9880489420f800d00825d8100007882c062772804d2bc229c00021bee00001629dc3c00960c52c8001208022ed0870b4800c211d34002a0375a8001a080277f000dfc803c3019fc003a08262a90000d8801a272c44001c040c8c0006021a80000c247548003e08009770056fc80660802581000b608060d247e0006608032e9002d94804209e230006408020b9013ba8802a072894036e08008ada59f5882f403233000120807dd50004b48070,
  0x132d68009e08133910024ac813683d1e0005c0491a80046100044f09b43c80623f3058000c0570400028111450006809cf20000c01c3b8001808001fd080022d008679001208273af00047c803a73e24000480800295006ff0802a42aefc010849d03404800800e1703a50c809808042cb04afcc800c231334005414e2640036074ad0001c08018130999a880140ce9f001560c4440d00000480940802cdb003da480200803341002714801c080010f05832c8066722cb800cead27240066080000b732490801c83db88000c01a04000d21c677c0036080aa39001410805a080260b000f848060283d7c003c0800a8548dcbc80e6080032b0ebf28802208000c707b12c802601afa8009c0800a81008ab080040800373005fe880500b1db8005a4b02b400780803b11003464802a080052f003950853808205330001e082487f93900024,
  0x801a230068588006080033705a3fc80200232540006095d057000020801008010000500c42a0010e62872c019e288d5800400c256800500800cb38cfab881c20f0b7400164b4398001e080024101043480a80802b9900381c80129179b8005a0802225013e8480620800cb5002d70800a30bb44004206a2d800960802f2701397480ba0806439003318801208043c700104480420803235007470802c1f841800fc1f2160002808002a50546f0801239014400360804021000c00805008030850121a0805a08002c50fa8a480a22d20d8011e0832d4000c036b94008a0800abd7ba20080262719f4004602f4780048c2f088012c08005650b1e40802a0802acd0145a484d601c0c00048080073773a290802808ab3e5000060802a9633e4009e08c750001c2bf908005c08003710597a08088042a50000606747c001e,
  0x8048550062ac80020bebe8001630551400a808dee8300006c80320ff4a8004c6134700006099c04b00000c802c858ba400d6080035f0800949004f2104bc0809a55000b8884ac08005a70032f080040800c6d1aca78807208d9efb00006c8002080049d0b7ca0800a08071e1016ddc803cc31d4c004403b5f400543ae8a4001e060db800280800f473955c880121a6bd400440800e4b001ce48018a491d4003c01c5a4001c08009894efc3c802a08022e1000f488038086ee570000688048c6fea8003608049df003b6c8022080199700aae8800e616834001e0808ed30006708078ab77c000461d32bc018e05def80030082a9c5000098805208046d50157d48320081d5b70012d484ea0816add000180801a02bc540022212808005c0800b65029f90802808000430924008048080006b0c0b108012080002908000c108a355006808139b5000c4c804003c9b4003e494f800004,
  0x9610cb00000c80ae080201d001cc8806e080427d0003648006035b30000c080abd7001e28803a0827f9100036c805c4c12c40130080026500b9ac81fa08006bb02a3c883d208aab4010e171cf800700e64d8002c0803167059720803a0802f81007e248002356848001208339e300073c8016024588004208005ad01ac348030080006b0271d4805417fcc400205eb8cc0018080017500b1ac8106027330000c08001c18cd468800c08023c50006608062080d8fb00010c80a8037f6400822bea08007201e6e4039808004cd1a1e6c847e0800de5002da8802c0e3f200010310d400018024930003c029718006e0fe4740034080250101b95480149aa63c005217aeb8007808018d9000ee8803e02cf2c00105022240026046a900016133f44009e612508001808538b5000058800660cb5c00460800d01001200802a,
  0x59cd0004e0296940026864ce803600328280060080156b0c84e8802a080119b03ad2c800a951b4000c00800a7f00b3408024080071308007c3002bf9000c033ea0000c11650800120e97b4000e080159b00dcb880220804d65000cfc802a02409000180800095ccfb408018082f21b000450800c0894811000078805c8b4b40008a24645400ea0802e070007b8801e081a131000284802e080001717a84080080801c4f085730808e0802135000834823008010910019b481ea080021d555d20804408009f7027ae880480803dcf0007a88072080decd00217c835822fe0c00fc08012710011c48030021ffc004a72bd8800768b512c000608002b3017130805c343988000418837000da08106c900211c807058debc0014036f94003a08003470e2f20800808004490076708030145bd0000c081a64b0001b880580800083045078804208008050925748056082ca801a2,
  0x8002e300e20480a01d39f40134080065301187c80be1e41400222080dc39001344815e0800283007dc0800a08055b10003cc804408006cda4840c800a0d8ed00008080010f00dc0080280817b87000e10805c08002570f21b88012081f9a900008c80340800ed50072e480560803307000ac0800c4c24a800540800067080021d0a1501006a0212dc02280ff054046aadb4f800060826875000344800608007f761cc70801808477130001c080a6081fd6b0002c480062e2318000208006d9002f548066080164f01fca88082cfc4bc000e027328000a0800c6d01fecc803e0803bff000fc8806408023e30709e0802a0800133295dac80da0338d801600800335013a5881640801307001f30803c08033ad0005d880240800d1f00179084e60851f410000948066097c28b00002880780802ce1001ce8801e0813f2500017c802208022390008b88042083c4d90001a4801208006fb019260800608002ab7f5dbc809c0800a7b00909c804e30d7400018,
  0x8001b7042d80804214940c009e0800ed51731408010073ce0000609414c0012795210004a080df2b0007048052080041900619880560731cc004e080017b170f30802803b9a0002406d848000e0762340006080035b008e70812c2bc768001001b28800300800fd95e3a2880568da534015c080385f001f1c807608040b7040b78800870ce58001608000a3080017501890d031e0815d85000210857e03bc9c0006182108002a0808d5b00025c800c0801d1b0264ac80040a3a040020080211300ca6c8082080001d0800061332431003008012c1005310800c08006cdb1bc28800c0805ebb003cc0800c08001d388d898802c080188f004990802a5693fc0012050be80124080abdd00717082de0801ad5001c94809484fb94002a252f780044080d021006d7080820804c4b00239480780804bd9000c24803e394c6000240800e1701e488801e108d1c0004080586d011f4c8038,
  0x8024cb0126ec81900800e7d013b3c806c08000b50437348036020f4000982643b00076053f7c001a080009d7f08b0804608000c1080021d01b8ad004208004eb007c20806c08021410036a8800808021e9006158806458e210018808005a76ca3608088080235303c3f08308080019108258081d40808cc500027880c6837df4003c2a5ecc015c156f74002808006bb2ae6c4801e083fd0000c01d448000c080236b0092a080300801625098d00800e080560b01b7f4804e615ab8005801add8001e47e01400320c7538003009d297f000008803408000a71eb13080c60804ed1001014800e080457d016fb8801c080007123a870c02a080b33f0043ec800c0daf940006080018d4138688026080028104fa548022080095f027d98842e0800a13002ec4834e5b0d3000280821553000c00800c0e36e8002c08006d9005d50800a0800a990034ec808008181b100190c803a47f5680054081710d0026a080f0,
  0xdc97800034050508009012c0a8003c03c48000d408000c708002ab02c9490082b017ec0140080955d0119a483ba0803bb70060208078080241700593080103cde300080ce14d00064062538000cb5b990001e269b5c000808171df0001c4806a080018537689080f6d9065c000c07a33400300802c390006548086097760004c08030c701bbe880181eaf080012adee8400f208018b303b350813e0800c250014548024085bd230001b480040450cc001a533890004602670c005408018e5001794800c0c7bfc00300801bf7000bdc801e0802f290006d88050032ae80028059ce800fc08007c30069c080120acbb4001a08003d7009aa8802258197c00e402079c010e5dd2c000fe081b0050001e4806c0805b3d001abc839003eadc00100800445adaa5c800808047e100608c807e080004714146080100800295008700806e,
  0x800eb900ac2c802c0222740028080077384171c803808004bd0efe24800669419800180bfff80060108928003a0ded2c00060bdfa8003e082bf4002a102b98005808079670037c8804aa58aec01d47bbb04002aa8071800ae0307f4002808058d5001ddc8048080406d0131648098182fd4005808038c9019b5480720d7da8051297423c01b60c870800161471ec000c0800c41096e7c801e08013bb000f18806c08000670800223106ec10024080065b003df88018041808001a0802f11001744806008020ed000b84801c080b821000f0c803008d30fd00003c801e080260b053700803017d4e0006803da3000460803ad500942c804202874000ae33b76c00c6080025f1621c88044055330001007ec3000d80d8180003205ede400220835a2900013880560812037004aec8036091e40004e0800b8d0b6df480d2,
  0x8045f7000794803a080116300c0d88006080085f004674801208029a7000dc8801e08077b9009b04801a0dfaf8000a1ae344016e0800cbb00163881ac062260012a08a8bf900003c80da08081050055b8807c080a1ab001020802a0803c5b006c548044081c44500016c80e40821f7d001004814e319fe00290350c0002520de52400040804cfd001b9c801e0653b8001408008cb210e50800cbb38e80016424d040024080721700072c801a080434f00c890801008003a10d9ad0802a092a240060080158f2aaa348050080004314c71c80100800d1f1472948080080125f0085dc80ba080486b001408807e04b044012a0805b1f002da880bc08002dd061d00802ad6a6e400a6080ec5d003c60805008025e10070c0803c080246b008848800a0e4ccc000e08009250021b8800a080234500570c80fc080daf500072c80e4a2ea9c02cc0cb04bd000004807048885c0048a03554020408003d7004c8c80b4,
  0x254568006c01e840000e0808f4500d21c805808008ad003804800c0800b5d00152480664f203000120802c590014f48042061de800ce080ce15003a6c81a87b657c01b208007c905d4d88034080280701c1d0810e0802ae3046af4800606e4d8005a036894015208011ef009050820e08630490000fc800608007730440e8814a0804e35000b7c805044d73400660eb47800288454d8002a80934c00240807efb0002948050080076100454c8036084e1e5000070801c24a7b80044080009501abd0804e08005c900280c80166b4b5800140579e0001808006494452b0801008020c311fc1080720f4ee4014002de54029412394403de081aff50001788090061b08000408002ef034ce0806214a8fc000a0810d2d001ab8801210c71c001808001d3017c04802a01d46000b04e82c0019808c8f0000a081de1500015c800217bbc8001e,
  0x800277a233a080780802969013eb08034144a380012080a141009e1c81920801343009d80806804229002742b05a803129868bc00840805a1f000fb48030254e7400485c448c004a080023900a1f880240238700022081cabd000f248026361fc00084540b18002208156230000cc8176482708001c0801223003b10805008019cf0054108054098d38000408000df055f80801427b3a8003608001d300b69c800c080f67900577c807801e61c00300656ec012a080061f00ef10804ea0ee640042a81c50000e2c633c01743843d40492223058003001de880006634d74006cbd0644007008008290afa048086080017508001a50baa29000a0a75dc700000c803c05bdac002008002ab035354804605d6600096080006534d064801e080013d14af7880120800a99070c44800e0801d4b034748800c080033b0292a080b829cdf0000c,
  0x80321d00b558807c08005090053d08048031b60009e0804091003cc481c210ac60025e0a15dc000608092bf001088802808001b1094068801a0800cb9018524801608035410006d880088e5aa8001c080013d08003b301db2100365c8a7c00740801915007b94802e02af90002408003cb08008e1005209001e1013dc000e0800fef101090802e29796c0098081c613000a1c811e080011b080031300e2f900fc0801115525210841c05c678007608031d5029f7c828e044d3000ea0a6a94000608004d5002f70801e08010f1001c14800808017cb0aac9c80240808293004064805a02a4e8001605aa8c002609c18eb000010800c080010f08001af0e87d900300245d800781997c8006608006410b3204803a0802c81000828807408006fd09ed208114080c6eb003908819e08990e500001c80820800a21001e18815801fe880028098467b00001880020380a4000c1a339c004c0977cd100000c800e0800119080024b0233390024,
  0x30279c000e85d3e0002423fff800060802807004ed4807c08010910193748050066a3c0028080075500302480a40c24b4d000004800402607c00ce2c23a8000a09c27c000e50c15800340803bff000720801a0b61ac000a0808945003b88802a2fcc34003c11b7c400120800b110065b880d4b33c00048a536c64004a0800a63002018808262bd7c03c2198070005a2178340012080008b1f22088010bd92b8000830c9c80030045178005a080146b0181dc8040032a6c0014249b6c001c086938b0000e4800826f26400162a3c4800780800e75357c188096302694001e08000c504aac0800c08051cb010968802608006a30043648016080235908ea1080424e26f4008625fea000ba08010f324769c843603abc00018059d90000201d644001e08002e700bad080040385c80050,
  0x82ff4d000380800c0804bb3001e88801c38fc10008a061b0c00f20800ceb00ba2882ec081056b0005a080180800a130f129080180486000036a5924c0026080102b5af11880046d65c0000e08007bb3f1154801608016bd12ec888032a1acac001e080047f004fd8806c08014212480808136084a47d00011482a0080c69100092480a2080ba5f0006308074021578002408040bd0006a08064568c080014080366d011e3080a89b74a0003a08003550ec25c81344b734c00a60803ebd0004c8817a09281400b60805a2f002d8880b840d3e8006e22ee240006080157f001ac080361d682400a23b55b00018080013d01cc6080404db1a0003c080012506e448803808018c1129d8881022efd8c0016189d380014080229d001a2080180bb45000040802221000be880781bfe88039608045af00038483ce0805fbd002510803008003b3053770807008001a51289d0805a,
  0x8009a3014988801e080166903951c8102755ce8021e08001df56a1e48126070db0014a0313ac01200874e4004c0f2cf4003c08009a946047c802c2d1e34000c0a8e54000a02e7b800300873a8d000198804e5e68fc00fc87c7bc00203ac4a401e608000b308000e307587900c0313fd800e408000f10800191061b2100160803109000e3480c0055404008a0fa4a0002408045f70021d8803c080034718e6a0803e49eddc00520800e8f011100808c1b42c80010055ff8006008001330800509018289001e0638f4004e0b6790003c1ce88800425460e400660800c95284f8881a608081c70004e4800a0956979000018821c080b3110002708008971bc00034080d015001398802405e230002418a96800143dbce0008808001071db5f080bc3f7d380036025e5c003a229f98003008000e90216488020081f9b50002f8800c,
  0x211ec013808011a500b6dc801a02627000348bc338002c08000970800257017c3100100800047033090806c08045f5007bd8800e0801093015eec800c0808c27001e5c8022083989f0000c0800e083663500023c802a05b2100046076bcc0008209d7c00c608005db005c0880c609f224010608131950004b0801808001bb8c68e0800e0f3b6c01260800071080013977664900e43a0f70009063ff700036081e4f9000a34819e335768009408ebc000683554f0021c2e053801020800ed508b7ec80164f64b800ae0577a400b47cfdf4001e0516d8001808196210000d8800c1689c0007442f7e801f201cf5400220802c69001f5080021788bc00c4080d21f002634806e2defd800160268140006470cd00006b16834007808001df0c9eac81520c5fb0009408014b706a06880b60808f9f000214819808009ef01c714800a,
  0x450e4000c0827a6d0005dc80260800125080041b01f529002a0802c5903247480b406917c0072080098526eb6880060809f2f003f5c801208018f50018c8805e0803413001104801a08090c500f7488006083eb850001c4800608e6700052080085f00a7ac818608071c9017d0081b6b8a1b4011c082132900023c828e17f54001440800e090e73e8801e0821d550000a48016061dd0003830e4e0001c08048f700280880540b520000120802197046e2480182d7adc00120801b25005b98804e080011500dd04800e0316300012d2ff5c00120cfa580018172828004603c39c0080080c8a100113c80dc09eea401220800265056570800a086f9610001bc80505b9d7401a4474d9c000a0802c2f00b640805c08000e3013c7882380814665000498811402b47000d80836ae100024080380d5d90000a08d928900003c80023600580066080017f04ed64808a022eb801a2,
  0xb66f2c0082080016f01da7880961591bc019a080235900693880ac23cee001f40835c110007a8806401d5b000323d705c00cc0802513005ddc809c08002c500616c80161e0210000208016250011548028083d0af00005480aa0b46c80012019f0c00d001ae140002080179f0140e081d401fc4800400802969021738806e14b6840076d148d0003212eccc002403e1dc00100800883d0ae5c8036021768004a0802ddf01495c8048073b3400720919cad000010804008001bb94bcf0809608001fd0976ec80420c57c0004a0d27dc001c080013d124fbc805a080042d75fe4080ea08d213f000024857c07b2040002289970002808000590d656080500800bfb0ff50080e808053b90055b0800c0802c390336d8802408353030000f0806e160db4003c082ff1b00008c8036080064dc41dd0804e08218b70002fc804c01a63400060800f4d019cb08072,
  0x814e43000ec4801408019990e5d4480580800b031253ac805608004d514b88080c408014bd002f5880e402ee90002a9cd4ac034208008dd1822388032080201100085482940210f40018194d8c001801a03c00281b3b940002082c35f0000b8805808174d3000a08804e0800ae500182480ae02b17000d20800cb501fa64808aad83980074446ef0000c423358004008000c501870880aa1bb2c400901b9434001eba70a80036040c24006008000a702e03480060c2270009002e390002e0800bdd015ccc803808002dd00f244802a08000c5015af082bc33db4802d0080044f080046300433901ce08258a30004bc804e46efc0002008000ad121b80801e080051725cb948018100010f011f9c801808008dd001a0c804e01ee38001c08014450027f08014080005936a228807808125cb0003088016885edc008c0820fef0003d4804601d538001e1160340008,
  0xcc11d4056843e78c0098144d6c005208005d5029c1080c80b9f800010080a8b5001620803286a6bc002a080024b014fc8802848ded8010e080085d005f6480f09e550c00360813b250027f0803201f24c003c081c019001ebc800608007b5567bd88066080635f01ffdc803c080cf0700013480460802d1d0b2b488066087cf6300002480a847ce7401b00ce04c00b4128e44001e0803347000a68800ec38d4c00160800a93021930800826cd40001e0803a6700065c80ea0826c4700095080780840bcb0005c08552bf4394001008180af00012c8140185114001e0800089050140801e08004fd2688c4808e08068870011e880140d99c000660801b7f00a52c801203f3d000060800b9b02aca48010a45fbc004208001b156aea0802c0805e45006898802406f6800004080011b08005810263e900180212b8003603a3ec004808009f50159cc800e0800cc701dc308016,
  0x8005b3097b38801613b87c00a404defc0060137f84016e080005309a498801c080986f00165080200cc0b00046787b0c00a80805c890005ac80920817a13002bf08126080017b0316cc80040b7bac000208074e101578880280828d050000a88060209ce8000c10000658248b0801e0a9aac00600806811000b34801802cbec003008011a100f4ec8002465160001c63d5a8002a08003e527ae6c805a06ff60002008000c7080048b0144e1042c8f0d9803ee02b3ec00c80b7de4002e08087a1000c00804e080030522a4e480840f870c0012d63668000828b838000a080086908046c80bc0424fc00180807fb50039148060082f6650005248052081f499000bb8801403d36000520604ec001e080024b03ba0080240635e8003208ab17500005c80040808285015864807a0800c6d001c28801c0bd960000c05dd98008c080a2a90008f0801e,
  0x1b37bc000c7649c400c608006f70189c0801e08017a5006edc80020824a2d000080820e2250b4002c08000c1042d94801c080105108c94c801e0bd858003608da5c001403c724000608f60d3000028803a080891100024c805408007f7281c0480262a00d0000a08022b70051cc801819847400a40800c61053524834209e08003b273e4140050080118d0031ac800a24d9f8003c0e355000380c548000ae08003df0477648016080079f0b4078800808000b508000e90504990016966d740014026b24005a08025bd02ed60800408012cd0118388054080033b059550801eb97c0c010a08013070042a08046024f3c005007e23c006adbb8200032080009518919cc0649f2f04002a069360009e08473750000dc80160801f51000738804202f784005008018fd000b748036ba0a48027608004c73e2e14834e0812cbf0007a0801608008dd011a6c803e,
  0x80036d09687082dc03913800060801949134a6c803c080085107b504801e020ce80002080116f0097f4801e08007d31f5ec8803003aa68000401c710005c0813ed30005d8805e09249c00b4081d51b000aa4804208000254b90f080065717dc0032080060d00604080301a2e20000cc6efa8000c08002e3025e508016080ce4700050480140800dc90c656c8024080283d06e56480a21e0df0002a0817371000db4804208351800460800359bace9480720806b4100a5d881fa497e9c01300800f0700b76c8128091ad3d000014844e0801d7d000eb880f20ccc24d0000048036ac5bd8002e08004490cd86c800801b3bc002e08001371cf950800c080002b0b0928803c081c53b00096080445bbc98000a0805cc300054c8086d91d08004608002b3005dcc80140803b390022cc801c085ef4900003c804e0800a310fc630809216e8fc0132080c8db001748803a17376c001e08002c50387a8802a,
  0x80b06900270080b0080121d15b920804208004255004c4800c04578400347c5ef40054080085d012edc801808d4bc00620805a85009b0080180eec10000408010b100cb28803c05acf00014080157f2ba73880a61d1024013208002f904e138800c5bc320008a0800f17005334802a0806661019308812c080cce5000f60829c08038d5004fd883460a2e24500000c800201a518001e283ffc005292d0180066080380503c6b480080cd75400240fbddc002208002953d9b308092117224000608003d1052fa0801c080443b00046880ce02cf4400180433ac00520801147058b788044080089b213470800608008330317d4800a0802d65001e30808c08007bb00fc38801e51481400728585d8003a01f19400080284540124080686900030c80c8080c42d002b84807208116b90004b880100dbee8012c0484e0005a08004ff0568ec813a0800a6f0022a882a4,
  0x819db900058c8082023028009e0d4fa4000608026ef0377208010080033b00e4c0800c0800251506e98804e080458f01c7648014080079f00224c8066029a58000a08034690480848002080004306358080280800b894648b080120800f7f1bdee4802404965c001e2b4658000c080002f46299080620821d490000c4801e0800083176d1080243176780022089a45d0000e4800e01f7f800123bc0cc00beb64018026c080175d0124d08048081857d000ac08654057578006a12d2cc00060805e570013c880420801241019b5480080800abd00239c800a0466b000540808329002748802608001f7056c0c802219b138002421cc3000080800301030e00800a0800685024e048020080048b01e67c8052080222500b688801421536000580801e4f0062708026080012508002e7014585000a080771b002550802a2ff27400266f3e9000ba0874561000074802e1199a0001408004e100d1d8801c,
  0x37e7c000608000c71773e8808e02b65c0024080017b02aec4800265a7c0000a08020270164f4802a030168001a0800139080080f00fe5d00060802c81005738800a01b18c0038026aac018a080003d09990082720802e6f01fe8c8012c2e98800b408009070237b082981e3c6000b008000c708006fb01ee0100540801ebb021338802e1d4e0400380800445024ca48046080b657000c00806c080afbb00a968800808008db006428800c0885d03000100808a01acd4000a065dd8000808007cf004378800a02fe8c004a08074b90122e0801208006a3109604804008023450145a4802c0828fe700020c80240823fd1000134805e0801ca500ebe0803c679278001808042cb000678845c1b8940040a081199b002ee48028089c04d0000e4800808116a500044c80160334e0006008008ef0158a0800c063df8000203fbbc0066080d1770013a8803011fc6800e8108ca8000e2208dc00c0,
  0x9f118003c081abeb0017f080780806b0f007ae0804c080069d00eb688056082308d000784801e0803fdd003b20801c0f85c80084055c2000620b6f5c03d6080071303c9f08026212954003425398c00126e4108002a14162400420f21c00044080703300218880b88c617800a2080045d2bb8ac804a1078d00016080161300288c80020805d7901c540812438620802247ddd70012a081edbd0000b480140806ffd0015f4805a080003d0be780801c025428003c6c1710002008f4b17000050800408007ed02bed880620800647226ea480d2083a1b10000e080120ef02400160803ff102acf0801e0cd0ec00020c76900054206978005e088bf5d000024807e5b3a700156080006b057ef4851203f46001242c9fe8006699021c00086874dc0022407f88001e094d541000024806208033cb003068803408000a3074910806e,
  0x7e3f78001e08496af00018c80445cd49c00960803095004358802208018b9006a74800e0a376800060335d4004c1020fc004eca2198003e0804b1f0063748012080004f080005302d449002e0802d71000e64803007fca40014a52dd401e008a3f5d00002c806608033f1005108812a08000b501862481285672e4028203fb60001c08005031dfc288114080057700408080900829e9f0002a0800c084608b000168800e186d7c00220800bdd01ec48801a0bec84009a0803d7901a580803c0be09800fc01a8b0003e084d0c90000348048080017f08005e700b45d003a9f837000020804a5d001e1c809a06ade800c2080044f36e5f480dc0813537000114809c080eb09000ad4801408198670018dc805a08002e300d2b8800608070c700043c8030cba634004e080003b07f30080a002a6c000300800049057ae080540b83980098080036d45d71882b8080028303d5b880460800ed16a944c8002,
  0x85b2f100028880182e9c380026080132d11ef54800c08009f70b47ac800a08cd9af000060804e080001314efec802c1de61c019e02d89001ec080032b0377a88054ad3c90003a0855db30000548006080016f08004fd029cd1005a08089270004a48020166afc00900808bd90003f480ee0804aed00090080247231f800540803aeb00b3d080140a55f800ac310e90038a0802eeb01638c80ea1e9a9800860e2d6c0022080121f01ae98804e080016f114aa4804854a914007808034810026f4802a30a128001a080098f08c03c803abc9ac000d8080048b005970800e24bd34001e080038b080057700aec9027a7328f4003e03326800120801b3b09b5fc801e11b2b800240803d0d000560802208043a5005814806e333e000010080050b1c0560802c0cf21800060ef644001805e4540016080028d07a8e082f608694a300019c82e0080266506cb1c80f608037610127688030,
  0x12baa8002008285bf000848800c16a1d000c608006792b00ac801608004072fba888020038968005808050e303c10880327af57c002e01bb58000c021390003e080111500749c80241d60840090080122301c694800c08054b301258c807c0ef63400360816c0f0015f080c851a2a0017408000d315bed88046045a14008c31c81c02f808010e74e26c4806c0d60bc003c080038f0108cc80021aa4100018080198100d060800408002cf019968806e03aba4010008296ed00057c827208045c7003d78806423c250000e0492bc0088216ad4001208073f300030080246c1e78002a080091d008d5480320b18000064cdeb2800086e2208003446e9c0003c08000e31e91c8826c9625d0024408000ad0340088072234a2c0038b5e49c001208002a10257508052080017f08005d1013ca500840804c7f017bd480780800683c3bc4c8006,
  0x36a600084266608000607c34c001e081c4890003b080600810895002750803a080467f00048c802408014991a8f44803814a91c009680ed6800280588d8007e08004254066a48014080166d00222481f6bc96280264084852d00015080366361ec0002042fe0001208002e3080055d00a505001e205f00007e1aa24400be080aef50007388450080177b01ce18802c089799d000070803cd11818000a08370430000548042080139301878080180801ec7020370801a0228d40018080185500f04c8030080150b01138c800c30d7b4004803f544002e08005271379288002080030508bd54804e1277f800120801ab9006c7c809603eb780046143ab4005008066c500052c803c080152b00c07480ca0816c43001fe081f2080116342d5e4809202e708003a08093010025148038080ea5f004d8c8046d99878003e08012b3307f3c819008000e902880c81da0800853c4fd2881f8,
  0xa136d8013c080035b80772080063e9f7c000808016e5000af4800c39b9bc003a022518000e0800fa1081b248058080003513f3bc80300802b4f099f548122dc509801381a5e2800cc080074b0022c083e2055d7c00fe08921a700008080120806265000424802808006bb10a7fc800c80f664001a1691c000ac080058f3441a880b401ef0000540717a80060080e3750028c8803c08000838718608110080187f071b00804e446f240072671a80004602ed64001815963c000c0365c40030080d2890005ac8002098468001808bf593000038808804a53802703e080804c808011c5003f188068692498006608081af000afc80a6306510000c07f9380024081110b0043508014080e017000458800c03c050002a105a1c0012080496d000938803a08010bb054d2c80500850c93000094805408cde8500007480781c66fc00c6,
  0x805b79025efc80140800b15002b948016083b87f0000608096080302900330c804a08102bf0018e080a05b476000c2c8777c0276080f66700025083660354a4002e0803457005298801808008230489d880060e0e44000e0801381002770804c07f428004208002ef026d6c800e032a680016080004908000f10921e5001e08064c9022bf0804e0804d2f007eb480cc206d0c0084248afc013e0801e2501f27880060bc5440014080059910fb7c800c10974400720404180018080035b00a91880d80802e2d0080a8818408027770013808002b2a7c405f802e3a4003208016b50106b8801c58d31000506437f0000a0800b5d02b32c809001c02c0008080667d00bc8c804834fb0400240800d69411a04800a0827be30005a08008221f30000a080009508000ada14d8d000e080025700682080300806037001b8080a2080016f25879c803c0ca1d0100000480300800cf700d26480a2080856d007be08024,
  0x81d755000088803a09e37c000e08052c7000658809a080520900bea4803e083480b0002088036080e22b000f1c80360514600018027fd000c411a1f8001408001c907c180826811cc1003980a448001aa3acab401d808055b70228b480660802c930072f0804e0803e3300453c800608001bb08001c1011c59000620244c00127aedb800ec0801bef054700801808030cb008770801c0800c77024c48800208039a7000fac801e2ba828010e119174000a08000b5066d388014080023b0e8000804c085d01d00004880d80812125001b48800608b69c900003c8026383de00016080077906bc4c808002509c010e08001cf0800833008f6902201714c802c408001011281308002087815b0000c48046988ec0001208073c900191480a4025dd40042524ef00226080092f0025bc80aa35f57000f00409700040047d3000061991dc0014804ecc001808007b500b44c801c,
  0x81aeb5000f2880220a7f6400da08538a30001a083c60809b1700441480060ccbd803a0080370101a35880c021a5a8000808092470019588006081393f00023c800a081a4e300100880320529940004087d14000802128c0040095fa0d00002480b0b42684000c49eb74000c077a5c007e057710003c08002c50dc988800a08074b900119480302c2c44003269d1c00024081ecdd0001e880760b268c0012080115f170868803c08031270303908048028560004e0801ead007e54800e1ea6580022082b43b00066c80064f7898011c080060d1fd9e0808e0803373004bb483720803be304bc60801e0800329033ef4804e08006ad0072d8824208007db008ce483400404340032165da0000c080eabb000ad8800a08457d900027c8006080357b003648802c689870001c07c0380090082a7b70003a8805684c394000c090328500005c80060805fe70004788018,
  0x804bdd00144c8096044be00320080236300ec60800c08025cf01e1e88006080033708003f50045ed002202e75800720800e9b00878480c80803b2300eb6c8006080275f0f0cb88010a33e78003c080013900d020804a0806fbf0052ac80400800c950015fc808c0804e5f0012ec834808048cd0138ec80340803ad5001fa4800e0b25a0001207819c00ac118a7c00321664c0002e02a1d4000c080074f040be480140806d3f000a34801c2a2b14006c0812dd3000414807e080fd6d000af88018080016108002c5041d19005408339ad0006c083000802a13016bc08002032e1c0024080384100113c80cc0801087001b04801c04d01c01e2081b6790015a0800a0800cb3002a0c8002321358002208001df080038b00bf1d00020801069001b80802a25c95400161a910001200800b4702eec0815c080a5970082c880cc080096b001c5080140800eb9099e48804c080009d0293108008078ca0002808079730097b0803e080048b004ccc801e,
  0x99492900000c802a154b90000c08c84bb0000188008080017513f3a88046044214001e01f2c0003001c32000660804e19000564833c0826fd100011480e642bf9000a00800d2100d230802c026eb800280800a9f001b4880242deb200048d0e21000140801b470016a88016048aec000608d37e7000030800e080017b0118ac817a0800727016ee080660314e40034037d6400120800fad04dec880560bf003d00000481680800be900220480b40bdd4c00280840c7b00006c802a0816b7d0012c0804e08020b900f98480180807f3300bc0480d4021314000a08033ad0352f880680e717800180800fd33101f8801e080c22100626c801e081b145001840800c0cea8800c6081b2db00023c80944228a402fa080016157108082be1021bc00180800cf7002fdc80020806475000410800c037aa80012019eec0004100007fb21e44804a0810fa300050880961204240040,
  0x80903700f76c8004080387d029eec801e090a53d000030800803de200096966d1c01540800de50011c48038080202d027904802a08595690002a8801601c7c4000c080101f434214801a5ab9f0005a080066500742c809ac034c801a0080007f276ed8864008c3e8004a453dcc004608002cf043158803208003370971848006080060d0383d8807808000a708002f50a04d90012080a49300991c800a2c20b0002a081d84b0001a4802a0394c800124cd2a4000e686188000608000c5ad8bbc800a1895e80020dc8dd8006452c4a00002158944008208001511a6b388042080009d03465c806608012294347d8805c01b1d0009a08001af0aa72480b00801381018acc80300eb63400780800923003514800a09ce880042256374001a0806557005fe080d2080156700129482101ab75c01b6c4bfd000b202f0c400b001eafc006c2325040088,
  0x80103906b530812458780800300865011000168811a2045ac00380800e6b0850cc80400803f7d000984805a4938f00078080049d150a80800c091ffc5000018812c080022d6576f0807208070ed01e05480380800ae701269480067d6d10001e023dac002a08006fb0165e0800608105250000ec8036b6691801ae12123c018608003050219c08198080ea890020d0802608147dd0013f4805a0458b0004605d48c0176080064d00855882460800d69003ea48018080035515599c802402f2ac0010080015d34220480082763dc0016369d68012208001f70f931c80d208095ad008750804e08006492811ec801e08004eb13fd18802816ba0800540800cf1050880802a080a1b700389480a4032be4000a0801a69032d908050080112d00a6f080a030e61004700300b000460802065002eec801808a6b25000024807208004450156f0819808001013bfc408062086ef4000a08000df0800373045229007a,
  0x98434016c093df7d00000c80140800577c7eb2c800c7b9b8c01a80a5d8c002c0801f01002764804208000a767fec8807c7a54d00012080006d080007f12a7dd004a38064800100807393000258803203a46c002a0800d0f0033a0802e080068508982c814c08002d70131b4826a08072430018e8800a95556c001a0892195000110806472b838002c080074f485290808e15320400a4750f14020e08007bb018510800e0e1d1c0018b81644005e3cc4f8000608000e9080064101140d00960800d6906fcf0800e927f44002e0801e130668b88042431904019a18508000784dac50009a0965c4001408599c0018080086900d564800c080276b0c0b148064c58a4c003c051cb4005a128ef800180801e71022ba8808c080100f016310800c0bee38001e9deff4005808001b12b8534827c08004b16c51b4829c1add4c004c7e540c007a,
  0x7c88ac0006080011b08002b305b14100480803991008610803e02471c017e086b43d000048807234d93402780e2f54004602e608000e08051e30003dc800601c9d0001c16786800560986e7b00001c810e100cd000a008008f9004110809c080f4a90019c8811a08000c75c20a4800208004c10592008036089f2110000c4802e12265801b80803b11000808806c2d17300094080006b0800269070ff9000c0801b73005df08146082a763000094824a08001b10c183080440800bf50856e8800c0e5f30004208005990029cc8022cba258009c062d90007a1aca6400420813e9b00012880280804c610004c880180824fcb000498801e3bdd2c001a0f1e5802281d01c8011208068bd01317c80260800a310040b880340800ce3068ee080300805461006c0080020800b7b010894801808059d100290c800a8e97b800b40800b5d0037b0802a08002ab0139d481200800fd1222c9c81740801a9311a42c8134,
  0x14967c02420805035010360800a02bc14003e0a9a9000165dae84007408027b909ba8c803c08001c90b67c4802a08000b30c7a3083f00800371273670801c0826e750001f88060080d4b10006d8801a08500930001cc8130792e6400180800b99007ac48054c4aa0c006e08002390dc250806c4cd8a8001209a779300001c807208020e3000d308042022cac00160800049052f8080182dcdb0001a8f4cec010601ffb00030051630001208010fd013c448014067dfc003608639a900008880102ff83800c21305d4010608004c7007b18806c042a5000260802a2f01a2fc805842285c023c1f8524011808016db000b7c802601a9800072033254012c08001d3024d048168080721900127c81ce068fc800427d63240018080044301853c801c05327400088d60bc00d604bdb000420801c4f002c4c8096080163d0a9380811a,
  0x80020906ff908026ce425c00c0080317f001f5480180255a40012094a8a500001080280800095030240800203e0ec0024080b3e3005294800c28fe1400280800acf00fe34802408018430018cc82223b5f80003603a614000c8a582c006e08027d1000fa0804e37514c0024080e8e50009f4801803d6dc00160800c5f0fd020808c028618001e080f99d000154806c51e00c005208001c10096f0802a08070e500039c819a1e5308011a0b8a29f00000481267d8f2802fe08001b101bb1c80080801849007cf4803401a6c4000808b749d00001c80420800949056b008034080a9c1000bb8805a0800161022074803208308b70002808096085978300017c8072084b70700013082582d98c0002e080546b0016448012087ce470000c080900800035113ca0800c7956d8009c0800c6d0013b080148e9e280070404f28002409cd80000e0806e81005d14802e0800d3f00e6b88072,
  0x80eb010002e0826808012d1227a30802c080008b080011902b37900520800283024b1c82b402b294006008015c50c492480103789240024772cd400683d0b4c009a080103f3ddb80804203132c0054087ddfb000054801a1b06e0003a08045410092ac808c0804be5005b1c800616d21800360c5826d000004804201b7e801c253b8f400a6081ef8b00199880c65a570c004808009c738b7f4806008017bf006b1c808a08006d301de68802a026a8400c8080fa9d000a3c8048081b155000a24804c081794500015c8020598d3c003c080049325556c808a080b62900020082c203f11402b208018a7003d08801208006f100570c801a02da40002408000e501f8f88018080cad90018f8807c08005810406b08026080285b048f94801e03252800121d500c000601b89800100802f6f003e58809ea8599c001809103fb00001c808a0747980048092f49f000038800c08031030039108010,
  0x80006b0453a4806602d398000a08004c73c495c807a08001c108002590097f100063976cc00240802fed001bdc81680cbea0700000480220801e2f0508c8801a080493d003a9c803a08001eb260c40803808045770006d08048080033d054c4080300811baf00332080eaceca140066088bf4f000040805e5603f4005c0800265080043f018b8d01f208001150172e8806a67086c03020801d9f06067080280800b990017408012080203300098480560805341000890801018bc10007e5a80ac02f60800d130a17b880040840f270004e08020a179a0004c0800f470048a8816812bbc801d03341d80006080dde9001cac80125d6608002208003ad00cf84806e04ffb8000a0c91ec006e08010510bf76881540800049070e3080080800ec3011da08034080018d0a03c8800c0ddb2000240822553000168806ea2cc04023e08002d704f080813408005570ea7a880120800b1104789c800a0802dc7023fa0800808000c7080017f0a9db10078,
  0x9bffbc003a08008e92a0000808a080005908001f703ad050008028e8c019c080009d08217c8044233894002e0800059080036d0a65c1001a081120d0001048016082e02b000ae08008080325d000f50800c21ee4800a2329084005a01ab40001e06319c000a4851900090080107b10df70804808000c1023dc0819e4252a40126057ee8045c0803dc900180082d8177250000a080793f000edc8002205f7800180800a8b001538802a0800313c4fcfc808408008ef0db73c8030059efc005408039a10004fc802e24a15800128a3f9c0020081152d004844803a080064d0756f0802cbb3a18002819c3980038681638011a082ed5300008c81fe081cb80034020c40001e08004692635d4801411ef4c003a7d3778003604fe24017a02629804bc0808bdb000f90802408008f9516eb880200800b2905765880dc0916df70000308048354240000e,
  0xb784c90000088010080059f00d9f880321f4ce4009a0806641010440801a0800233074e64806c047084018a029ee000da01ea3c013008685f900009c80060800a3d0016808054080cbe90017b8805403fff0025e086064046a038120003a08084a90008dc803c08045af00dfa48026080022d28f7f880040811041000420801a0815799000b54800c08120950008a4800601a308004007f308008c67bd90002a080cd49000efc801c25dbd4007e0800a31c3a06880140805441026e4080be93819c000e08001cd03ce18800a1426ec0008b3923c00783255dc0072072d1000d01ac8b000140a9d9800060800f5901b34c802a08633590000288022c5b704008a0822c150001508038d6edc000820215f4000e06382006dc0802ec300d668804809e688002c08118fd001880801c01f758001e08d0e400fc080020b07dc348050,
  0x80078d00f228807e26d53400f8080c289003eec8376080038b54d7408038080a7150004d08006061bac00543f13dc00402cbc8c00660801c810c3690803208001517118bc801c0c492c00020908300004c247f80024653a6000142bc7f8001eca2ed4000c71b2d400520800e9501df40801a0800aab010d9c807601ede0003203f13400220831193000108843e9e5b8400061f62f0009212aa5c00300a312c00160800cb900f3c08008128b90002a4131740036161ff0001808109630001c0803c3a31c8001008026830012a88014080002f08001c947c90100060800025077164808408b744500005c806c08006f116579c80580801669009b4c830808008f5003284801816eefc0046093fa23000018807e4d352c003208009c70bec8880d20e53cc00580800167082944801418c35c00280809d9700453c80380ab88c0042,
  0x808fb900020080282fcc70005602cd940046089ced1000078800c07f7a0006e08d999700004480be080110b0021a8802408010030039c0810820a330003e1b1c6c004c080013900bd24800e08003fba8e980804e1daf2c00420833200010080038f014340801a0820f6900008c80fc0800de56012d480280b11a400020800e2f001dc080c608024fb0135bc81e608001d321f5a883240800293101aa08084407558000a03da34005a08038c9000cf081b208007270667648022080128f0550f88002658a84002208127630022e0800e08066950241f481180806b410012cc802a0803071002dc080723242c4001a0807ea70002988090080035b00753880340801871005820800e8f0294003a080045d0e2530800608066610129cc8006117e58007204f23c000c1a4b04005c03a4740226075c78027c4000800002080d4930006a4806c080046900388c803408001cf080028d00f5650012,
  0x37c29801d8080018d00bdd8800e080f8470003dc804e080111500ed40805a078c640012080050907acd880041eebe000264a31c40082721ad0004e0800f53012ad4810208076030008d0813808003372e5900802c0803b230004488024428420001c080457d0104e8800e0517040016080048b2e24e0804e080294704041c801407a2ac028008079b10029ac8122b40e680066065704009c083b2150001f481300faac400c20804393000ef0821c02bd48001e0a2cdc00540808ff90005e48052382050009c211a88002a5d9a2c0006080004908de888038095ae8001c08002cf2a1ef080fc0321a8004e08004c128d8bc80260433f0004608000710aec54805408003fd00540c802617a5500016050e2c024203ab20049c080109d01e108801210abbc000e080074b052c48803a0800d2d001e0c806016e2dc0014b4e78c0006,
  0x43566c00180800aab3e163c805c062c5c00d09b3f1c00440800d2d0012ac809a08005cf0c09d8800e0800b7b01f8348138080016f080035500c455000c08086e90005a4804608e3f8001208001010371f4801e080007f06475880ae0800de512dd9480560807e79000370819c0838b430002e8833c0dc320020c5a684800040825b010000c0801e023304000e370f1800a6080015d08002b308ee3d0036084cb05000150803e0818895000184800a020e20002c7e27380064080e71f000c00801808108cd0005d080d40818527001eb8801c0800d4f2280f0803208094a500045480c610000111ea000805e080e1830001d48074080b7f5001e1480ea080226700071880c60800d55022e0480ca0800fd90a8c1883e40800053080011903c1e101d6081b30d0002bc801e05bfb8000a02196c001e08007132d1ab880200a20b8004608ae7c000c080c3650026c480c808125c90015bc8018695a1c0046084d92f000198805408127390002108074,
  0x55f6c004609a2c0003c08002ab022b188078475f3800420801069001e8480120801f75051990802a325224005408005d500474c804808001a50092f480a80800119080038b00d7f500060648a8006e6a9f7c006c1196d4026e08000df03dc3881aa080c83f005eec81860801039000e88803c08000bf0529e0806808002f9167ff0801e022d0c001e08002e301d9f8803a080120d00c26480060819201000378802019d5e8003a08009eb04461c80ba08000ad08000b3c698710030080a6d500021080060864cdb00002480a420d40c00a6026310003e5742ac00300806e030207d480100a6a4c01b6067ed801740800ed10173a0803808008c30151d0800a081fa390000b4801802091c030225d198003c080003b04d09080b404c61800300800805003e38816811dea800960425840204215404000c08030d10074a4803a41a73800202ea88800280813ecb000438804e,
  0x7bd1800041b7260004e1b423c0006080efb3006498802008ae52d0000288004080001f0cf4b0804a09ed64003408009717680cc806c08067df000b4c80721ea30801040800b4700b0f080ee6ecc4c067a080020b03d2e0806a08010911f199480600919e0100003c802a045d680078081063100454880300800595080067f0027d9000c08268750001b080204d0ab0001208006cd04ad6480340804031003a448014067bac0006080637d0063108022028a1c007e0800647181d70800e080124700f454802406eb7c005a01cef80084080085d006910800a3a2cfc0098052a14003c43cf3c009a08080e7001f80809c080401b000b588062080065b025dccc0100802fed001fec800683f9e8001408000c501765080d20805449001a6c83fc080351d00119c81260803a51014318804c5caf90003806e8c000de32b64c004c034d04000e08156250004f0801e03b9140024,
  0x803199006098800403bdf00002379c1c00460801afb009900804e08943f3000084809e5267c8001c080090700399080ea01bc0c00606154140078080187100686480b009b4d4001e0801343004750804c080122301cdb8819a1912fc010e0467a8005e0955f4d00000c811c08ff54500001c831008051e300b8bc80260aa528005e059ebc013e08001cd0356d0800206de1c0046080006508000c52499c1006c080ca39000b28808a323dcc008002fd4c000607e4580004080060d0daf40802c0813af3000128804606bd840044080003b080006d0c998d009008016e500200c80640802897056c9480a408123d300019c803c4cdd6401f8a8e68c03e4082a02f0000a480521ffb3000500331d0004e08034570012f480be08000a73dc068803e08040df03640c8022020b38001a080160900cc4c80dc12d374009e08038dd01ce10801e0a145c004071e05c0026,
  0x8032a704124480180318540036090db3f000030806e08026f5009b448016933618002c8a63100022081782100015c80a23302e80008074ed8000c030e800040080069d56e80083ce080bb1f009e9c8034c6cce4006e0802b6d05852080640800481d97448800c08436d5000540803e1740dc008a1f3bb0007630b8bc0030080362303090c818801a89c002a080059307b80080520803e8100078c80060802d6100da70805c0842b1d00003880280802429001368801e08c6829000054804208080db00c10880b01dac98014e09ee2c00a210bbe8001208024df09edfc806e04469800360b2274003c36612400b40804a410032e481b00801c7305363c844a0c8f0801060804a8f00309c804a08c345d0000688010080017b6510488056044714003cab3a24000ab46f90000c0800de502a588801e0800dd526e5b480624f526800160800f2515f12c801a,
  0x80015d00e71881ac08001330348e080885c16f0001e080a4ad004d6480560e04980004134d60010a36a5c4001e0ab130000a01ed5c00626392f8002e691704002604c690000c080556301f2f880540a0cf000040388080042513edc002008029050064b4803a0800e7106c2d0834e0801d5d0036b4810a0800061080071303b92103dc215d7800180806b23000288806008085e100049880b6080062b0fc9f480540822d40006364ef8000a0824ef900021c8026080b9a10001a8800c0803d970024e08030080028d00994080160807a570040ec80120f38d0000202fd8c001208016151cfc5880a23454cc007604555800660c993c00081c849c002a08006ad003ef880780428d80036080220900f7c4802e0800347c0a530819a9ef85402a00800161432bcc80d8082fd2b0000a48022080028707a92880020801fff001d3c800a819ff00042,
  0x24b368001203c37c000c205d5c001e0847400022080073705bb3c803c08012971af334801e3a4ef80048228af800261a4fc400160210c0005c080121f013228801e0801b4101ca2c800c0b8f2f9000004803a08003350059408014071fd8002e0801fb5002484802468105400920804c1500d9308156080025101c8d481ba080230b07bdb080da0805fe70118f481603435e400ec3b64ec022e16b7a8014206c71400020a7e000024122128000c08002d70118a0805a08002bd1baf9480160f6240001e080059f026244802408012bf04c5fc80142a3584001608001bb08002c50091c900de164ea4007a1e2bd800100801fd300ff78800808006f70033e8800a41e04400ae01ffc8003c0802ff901dd6081141b6618012e080052f003bec80ae121cc00378080042d08e330801c0848923000078803208db11b000014807c08048970116dc8042,
  0x80074b006018803c08001c900e1f080961e003c001e080019900c82881920800313080035b0132b501ce0ff3a800180804025000af8801a080025f63334c807846118c036a08007b5003d20800256200c004029916c00c6080b26d0006f08080080076d025f30801c03e358006e081db570002248004028eb40092625210002a080004703bdbc80780fd62400700802b970056648032082a271000818801e164c6c002408a340f0000d480640ef424003e08047e10049c08048080095f06e27080340800e3500c7f8800e2073640054dae6b4001208062d50006e0805ad23df4001c0d1ff4000208000e90115d08226080012504bec4806e11c85800361057b4004c080013901ded4806608007cf091788804208000df04184481261c222801340206c00496570a2c03c61720c8001e06b79c00080800b65025eec80060948700012162854002a,
  0x88546b000080801e081012300010c82d4080615500212480120801f4b0dc66880140804d810005508004080010741bae8806002a648008a08016e10e1c3c8002049bb000900802029168830806c0812d550007488028083b3ab000108809e080679100132480a0080006b080033d02c13d000c08030d10556ec809802648c00ba08e08cf00005081081ea060047a0fb84c000a0801231001ba88036080ded70001148008080357100899c802a0801069020ca8800a05fa0c0006074748003c08150650000f080120821103001404800c0844eaf0000b4801ed465980066099be6300000c801a0801d9f00e9a880100711a8002c090e80030c0834fe1000148802e3c6c9c00b404d04c004408143210037f481b06f8cd4002e0a73a000023d71d40060031b4c000a1f0698001e080b3cb0024fc803223b14800c0dcc8280030080083f0cda6880400804e1703a6f8802a080008301e0848006,
  0x806ff70023a0800c07a4a80042080bbdb006e94801eb3c1180020137978001c0800a9333129080180814e61000c608020080038f1d08a080900800af30102808016080170f02a0e4814a08007cddc44c0837804d250000c0802395000e8884a408001df026790804a19d2cc001e0800bcf004a208028a8bcd000380841425000160800608055e70007cc80ba080007102c06080220761dc003008001af01e6e4800c08212b3000ffc80263df28800426ddac4003c080258d0056fc801608005fb00cb70801e0824db100012c8032082855b0001908054080878f001b6880042aaaa0002a0803497086394800208032cb0019a8804e10976c003c080279d001cfc80e4031b5c005e01dc7001160d997c0186080010702d848804801cf280052177c5400da2186f001ae08076c3011dcc81103a20d4002808000b316b39c80140805b1f000464808208002c50647288006080102b1f31dc8026,
  0x117d1000461f4e5c00b6080015b080034700dbb9007213d78c004608002ef16d748808c081e5bf000d10813204c97c009a08218ab000d08803218547400ba3720e0009a080689f001b3c804208188ab001ea880380800685d47998811238a8f401fa08784070000a0802808008f5003cf0801e01bd8c00780810a7b00189c80181752fc002c0e1fc4008e0805761001a4081089c507000e42ec2d800ba08276f700017480320818d090026f0801008716db0001b080080c566000060800cb9015b8c800c608d1c00900807163000ac4804c08008691c8aa4801408009710d1524801e26bba001720c7e84005c0818fad00082484ec79a87c0204078ff4000c0800119012494801c08043a502d77480200875c130001548076054d3800061a1054004a082d8c9000098800c6e4dd0000a08000b308000e9326e15000e6805c00010080133704e2a0808a0aa46c0156,
  0x803a0301a3d080260804b31021c14803a080163d007e30800e080ae9d001ffc811e06b9e8030c0801bd701a8808084080026b1c9ff8817c080771b00118081420806ee90014ac803e265a80002208013810286ec801a080019112dbc880180801835001c58802e0800133103ee48062080998006a08001cd01049481400818e45000cdc807c080029301043480260951a0001208022a3009a1c80e20901fcf000018808a0800d690065648014bcd88c007e1afc0000840801693051bf8805a0535ac021c0801e2f017aac8012080016f00e8e8800a0801faf001bb4801e082f0450000a880601e091800bc08012310b6a20805211409c003608019970242d0805a08a20050000248006080042d034650802c2706f800c40dd910022ebb8b64006608008dd003f7881fa080243d00710c80dc084042d0001a4800e0800c830067408018223f90002e06ee2c00120800943136dd0800c0800185025cf88132080340f0284c48002,
  0x1d407400222f4cf000088f45800016218f4c00380818431000364803c0800a49002564801808015f7037a6c80103e87dc01884ca02c001e0cf7100280080fa51002df0813e08015c12769b4819e024288001a1a93bc007209a3000016080050b05e08c80cc0a7beff00000c800e0a42600012080040f08aa84806608001c9014f908010080227500da10805c0800593200648803012fa58000c04d6200076ada7bc0020b2b9d4002a098060b0000208064082407f00076881ec74a0c000ba08000fb348e4c80260800ddb01d50080480800acf04a650800c080269f005908804203847400f608001d3060c2882d00800e9b023f4880c4080187f0038408002778fc4001e08042e3000380804208058bd0122e4805a0a1b780082c96aa4000e06476800160803661004e6c80740a30821000014800a08000d306f900812602eb2400e00800b890a5dc48022,
  0x80b755003ce480320b9ab0002e080132706315c802427ef1c003c080226700dcd4800e08000df08001c10228c9002a08002810434cc801208002510ed400c04c08002cf00cb5880260805afb00115c80841047740030525b24004c08949e1000114802c36acb400160650e801f227d9bc02cc08003730555ec8054022f54001202c330003c083a7450000c8806c080782b00b500807c08000c7080079d0141a900da0519140048080f91d00021480121000035a041a0801894dd500072080090580d64c803428e36c008a480a5000200808c7b0036b0815c8c87f8004608009a345849c8048080150b10b86480020800647514e5880e8572d480146081352300132480a030e6ac000c08016931f54bc808a0800107080017b07adf100480eeda000924c678401a83035c4007a08098b9010c88804604e4a4006208019ed2377b881de08026ad09d6d480780740f400da05ed78005a,
  0x4cb84003c08028d909b124802608005bf0145f0805a1be644005408007c308bf6c8040080230b003b64807a08003e5005b408130082d51500006080a8080065b01005082fa367b5403a20961bc7000018801a0800ffb010c0c80540800c6d001dfc806a0800d03010608801408006a3361000800c42f818000a01a76c001e024fd80230080159b007ad8800c025fa000ba080483100166c803608021d70162408006080010d02abfc803601d9c8001808275d500099880100bd888003603969c000c0346d40054080009502bbb4808c0ee544000606e2a80016080e4b5002b7480060801d7d0012f0801e080041b004d7c823a0800a2122adc080b608000a708627c800a0800e3500564080d20803ee7010d4c83503fe9fc008e080327b0097e081020202bc005a08028db001788805c08008290178908102085658d00004c80700800e4b010374802c080051130becc80243d9924000c080013d01208c80a0,
  0x28855800480453d800240801a7d03165080480807967000a20800c6b9c880026080f8210015dc802a95b558004e080020b009b6c806002babc00b811b314005a06d368000c0803e090005d080420800097264e0480020801b4f0206c880e40409c000a20c11bc01fe0802467001780802a08a88dd00007480c40800f07020e2c80900804ac5001c748012080ce21002220808a0279fc008c08013bb1aa914805808120d700138c80f0080107b07d124801e08036e9002dd8807e0c7ecc003c026f7c005a08007eb009e4080800807fed003740801e3d87ac001c23a99c005a08002b3027b28802a0804d8300ba9c80320806a2b00bba08078021a900010372ff000c83d2bc00028080252701b810800208005cf3f07b480360800b5d0067008076136e6c002472e454003808003b361b11c80240802ce302074c801c43a8a400f6ddffd0004203906c000c,
  0x8000ef080020b056f41009e2ba4a400fa08011ef00a110802c02bc58008e08025f7010e84807408004ff02f6fc801c0806ccb0010ec802050c5e400520bc088004e061044004a0800595071f68801c0805381000630802008001cf05b5b08046080189d008d6c80960491b800561198c4030401b17400660800251080033700bfe9002608082b500124480281f85ac0008081c5a3000974803c080045d00f2bc80b808a99c0012081008d0003008056191314002a4000002b1823ac02208298d500009c80300806db700507c822201f668002a0802e39002f1c80b60aabe8006c0800cb311698081184a23b001160802cff002554802e0f0e28007210cddc000e26afb80060a3ac08002a0804a5700cbfc800a08001d318b820808602ac8c00a0071f4c009c77a7a4017c944fe4000c150adc00a0080035b2db364847c085436d00006480c60316d80040,
  0x38e200038098e351000010800c297a48008a048b6c0124080611b01a2d4800c0ac056300000c80202e08d400180b9cf8b00000480d613bc7800920821b57000094840208000b508000df0401210268833d30000e080015d0437e48010191694004e020e08003e08814400160805fb30008d080260801733001c0c8016083b30f0006a882b40800be900439080588c9dc0000c080332b02c0e8802c06d73000420f564400820802cb7002ef8800e08901f1000034800c08f64d90000148034080056500e4b480601077e4003c082574d00006c804808529d5000384804e33514800b02702d8004c080083f7b3db0805c8ffcd800d808a3f800722da7ec004c030e4c01b00835bf70000b4816a0800b516ab0b8801e0800859021db4803408011c3218dfc807415110c0120080bd8b002bc4803c07cbd4029ad962400046029f9400420805da90073508078,
  0x80c3710034a08042080611300263c813c080075501d6dc80623c9aa0000c08009f7015ec88016081fba10000cc804202cc88005c08001370800445031ba1013e080015d0218d481fe028ce802d0080017f72845880160800ad9013b3c80140b0b6c003436e2a4002a0806745001998807408e76a1000050809408000a7080022d0179e9007e40a4cc00da535e6801004163b8006608000bf016404802a0801f9d009f78802a0874c2d000054801a080013301e050801608114df00138c805a0801e01002130803e0ab40c0006053458002a0d006c033c6db1cc0028020cc4003e0806e1700d8d080a20800c5b143e348096080680301912081bc045758021494c50000b608020c501bcdc800a34278000020805a1f018bd480580863f7f00018c802401a0ac0060080a86d001524806c08f1b400ba082543f0004088066080006d2f4d74801208020ef002928800e1ba664001c0c68f4002a,
  0xb2728009e0800fd3087cd482b80c138402f4080121f05152c800a060450001213b1140054080327700eb5c800c04da24008c0854649000034802227f9f00014277b38005e3124740048080759d0147cc80a454d1ec000408002e3072d2c8002080132d01afd8801e08036e900b54c8022080e97b0059b88024080013701a280805a0bac6c006c2c601c0020080684b001bf481d4080433300a3b481e6084ebff0000408078ce029000220ff9b4000c0801e2b02c604800608000591404d8801202ff040018082939f0001148038093cbc030408000e5190974815608002dd08003d702199101920c3ef40044080002f08000f11e3bd50010080037100f4bc800c0ea204006c2faaa4005a08008f510e3008020080217d04cf40801e080374f00161c80160800a21001a288008080006d080017b2daf790036080156b252a948004550d7c02dc080079d29fff48032080c0ef002648803a26277c0032,
  0x802e2500d050816e8c41140020081548b0001fc804e080044300683880309d9e08005a2d4e1c0016262938008a0c884400240800d3f4b327c802443bf84003631f8d8001808cf58000250ed44002a08002e782e0a0805a0801fff005644803c0af8bc002a028ae000ae0809221001024806a82e450007e08005d10560f4801403af3402a0587f6c00fc0825b7d000f2c801c08016c301308c8012,
]

theorem S0 : RSFrame.seg 52999787000000 52999787997820 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114514104544154555504155550411515505155115155455544545555145515555551155545155440115155144555555555455155554454515555545555555555555554555545554554555555555555555555555555555555555555555155545555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555554155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999786991808 0x0 D0 7669 = true := by decide +kernel

theorem F : RSFrame.finOK 52999787000000 52999788000000 52999787997820 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114514104544154555504155550411515505155115155455544545555145515555551155545155440115155144555555555455155554454515555545555555555555554555545554554555555555555555555555555555555555555555155545555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555554155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999787 * 1000000 ≤ n → n < 52999788 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999787000000 52999786991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999787 <= b) (hhi : b < 52999788) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999787 52999788 RSData.cov b hb hlo hhi
