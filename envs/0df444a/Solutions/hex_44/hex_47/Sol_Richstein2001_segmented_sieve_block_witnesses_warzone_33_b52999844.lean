-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999844
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:06.931749+00:00
-- url     : https://prove2.me/submissions/41d816e6-557d-4794-8aa0-18bec66ce433

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999844. Every even n in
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
  0x8306c10003b881360803c71005964825a0a2341100000885b203dba4007001bf0c000e0804b130398088028080006b049878803609a9bc0002080086900819880180809841002168806408001010152a08006080048b5c63ac804e1e39d8001408ebf790000108076078654000208002510247a0802e080f02f00033c800208008230974008004080cbdd00019880260575a4000604e9a0001605c6ac0026324fe80834080d7570019c080ac0852ba9000258800e01dc5c001c080150b1f45bc802408006791bc0e48084080047f0800503004f750050098a5f7000014800a40dfd0004810000350af380801408337a900005880588690e80032080044300616c801608000df08001cf060a99001e0800119286044807e080024b01bba0801e9d8cfc001808009eb0d0eb4801401ea0c0102059308003c14fa50003a22242c0002040e9800b4080007f0b72f0801808010030532408030b147e01634,
  0x2949b400080c5d940024080bcab00395c8010028fec00c808000ad0afe7c800a01ecd800380807a9b017b88808e0804ec1002004802023f77c00040f3f3c006608000ad08005a7045859003ec40cc40016080052f00387080b40808285000228803c08003d189d51080ec080124120474880b20811d830004a48174080040701368c83c8d966cc0082320328002008004bd0d74388058166248002a2d5fdc0002158cf000580801a03012c0080a864a9d00296047cfc003a0801025003d50800c023e3800124796dc002c086846d00002c80121bb31800cc06d1c000640800cb3021df88036080035f2985b4800c080510d017a84800ec98ba800364fd4640064c0111c000e08072950028d8802a0aba9c000a08003df005520802c427af80064080341b00be80808608008e1022d14801c06c5ac003c4331f4007a0ba370003c,
  0x8007ed0ddf1c8012030240003805e3f00034080094301c728804e0c297c005008002690ad68c81060800dd3114ea08090042c00000e03c93400d806d74400220504900360de1ad0039e080384b0609d48018080cedd0007f4805808003c70065f480180800581006ce4809c49cf14000e0885de3000070801008320ad0000f0805045b410003608057b5000df4803c2693cc000a0376c800540261f000681b98e0006a0812f8f001524800e0802755026d70803a0801c8d05d44480080805cd700cff4801808028d904c6fc803c08536ef0000a48052080004f0930608006036984003038534400a2080024b034350803008000619824d0802a0800223189b4c84ee25fae0011a4b4dfc025e32e150005a083bbbd0000648046080f5350000f08044080040701fad8805e34a8440048046a1c00060804c7f00af50801e04d18400181014b40078,
  0x80549d0090a08046baae24003c08008330166ec80ce080022d01130082bc081d8a500025882b408433070004a0800c025168000a2d4c8c00122fd39000380803577001e20803c01fee800242ee26000a00800ad90052e0807e1ac21400445c20f4001e01fa600024062498002e080018d0853a480ae0835e63000060801855845000140802803002d9880700805f27005e388030080c1bd00037880ea08060d9003d5c814c08040a9008bcc8234080123100be6c8498239044003008007e10077b4802e080608501030880680801a51000ad8800a0801bc50accbc801208001eb067d40805c07a7e800420d15fc00601563c40060027efc005208057010002a0801e1580340048080a40f0032c4801e08006491e5058800ed0111c00d60800d79132a508008080003b08000a32b0c01005e08017b3079a1c80120800acf04e8a080bc0cfd28000408001df0a53608012080015101b7a4800c,
  0x800745027c9883700dd32800e60804b1f0006ec8058027bdc008602368000ea082380900104c802e0805ebb00027080e00a5c9130000108034080017500ef88803c197fd000a2080349100069c809c164db40066081ee8000e0803a310076f4807c080485900b5d480320802fcf00869080101127d0006008087c5002a308090100004388d7f0c0140801db30019d881ae06597c0062080321701559881b66a20d4026e080041b0146a08084080555100310880147efa10012c080017509f1e880e4080010d0143f08100082266d000270800208025730beba480525b2dc800387ffb8800340800e9501b990805a08000ad080010d17f3f500aa080006d070b98804605742c0036080033d854730807e08001d3008f34803e08007bb036ff880d209efa40274080199901f6448008308d8c002208005cb004818801e0a0e84001a0824c530001d8808e084530b00003c8008c4a0840010080024b00c7d4806e,
  0x5df4800620611b4000a080890b000990802c08046010169d88052080035908003fd013e3d0072080015b1cea50803e08007eb4b0064808e08d179100001880d8080ec29005cb8813a25dca4004205c050001608082df01188c80a81cbf8400480802bcd00f74480f0080035b0051cc81a40800745005c1c844a6050e8001403ff400040080013700bdc0805602bb64002a9a27c000164eb0640014638734001e0227b0000c1c1cf8001208168f1000844803a0800f9509b280800e0803a5b000e2c809cc5966c00300812f4f0003f48078410dbc004608012c121303082a0648cf0004e0206c4002c08003f5006cf4803c10900c003c08049e1000d4c8006161ae000c0080009d4e80e08022091035900002480f8083f239000134801e848630002a08005db3b8d0c8028080010f080055101d97d00500826f8d0001fc802408004a94c6fe48076023e08001e08203150000cc804a,
  0x80336b00477480243f061c004e0806251002720804c282a68001a08054eb0086cc817a0a92a0004c0c358802f4020220004408d12ed000038805acad3cc002a04cd90013ebaed0400e40800dfd04c0048028080844f000a1480300801ec704eec4825a0496d80048080cfb30011c880100800dcd018a68802a0c17dc00c00804723005d5480ceb41988000c0800bf50046f0802a080057700386c803a1166880054080b50f002ac080180800841090f90807a2158040016080078b41c07080b0089b57b000070802a08029c300445c80580a1b87900000c8014081918900050c802477873c000a054c7805363b2f9400245211ac02c465a5440034080bb91000d8c80cc10e7d4001e0809a13008cd0800c244b18000e08012bf0264ac803008004c703665c801c080035f7821fc80082105cc0042089ef0002202055c0084030534001e,
  0x245fc400de6ea9000006080002b08001af074d250138081de7900126c8012080002908000c50f3a210002080de83001b64804e08009350026c0807817ed5000220802383002d6c802608005271d8540807820bb7001360800eed00122481f4080c0b30038848016080e615002eb0806e14ad54000a080179b00bfa0804208092bf0006cc805c23a16c001602d2b8001a08101f500010480960800bcf0cde38802208021f5013c748080783b54001202e45000220801afb013b0c810208000e5080019907ecd9011608479ed00008c812c089e0401e40709140012a05108003e08004a900a6dc803008001d300b92480281dba34001208008ad00232882be08044510025d480260fbea000cca7d62800b20330fc00ba6aa0d000540800f4f006c18802a04d78400aa0807f130089e08024080042775bdb88016080025108002dd03a6d5000604f9e0000ea18c6c004e34e7e800040808f9f000a20800e,
  0x8002c5009a8c80060809b590079e08084080448f006168803e0800257080071f0090ad00c408000e3b1105c80320205d00004081258003848df7800660800eef00868c8016080000d14cb80801e4694f4012608001bb02e998802a01e7bc04da3478500318080062f03c24080120871740032080119b0053a88024224330003c08070bb0035a8800c080074588cde0801e0a7fbc0066080107b04a1e8801c080325d0010e080201c8be001500801f0d02534080640860475000048802008002e70185388016080b65f0005348066027b40008009323e300004080282b8b10001a08000df3f50e480905a5c3c00661fae7000400800cfb0750f080140800c5f022618824408007090125a0803226e2ac0040d533fc005008e8f400167b7bf000260800557010bdc815010634c0028080254b0b39f4808408002ef004c2c808605da60014808004c100b2508326054eec0004,
  0x805afd000644800632d638001e080103f0279348046080079d7f4310804403b79800640800a1f026d0080241ad8e800122ed46c00da061b200022356f940030086d5050001ec8042c72738007842b2f800f08e540802660835a730005248156080011908001c9019f910028020be00026089dc730000c4849008003df060edc80081ee29c002a0677f000120805c89000d6c800c080bd1700251c8034080457f0500f48008080060d0056a48022080009701c66880080488a8008208001990310448012080004f08000b55870a100664415dc00240800a755fa54c801a086755300006880040800f674a5350809807d6e000160266f400080c9d4c01180800083080048b05f0dd00bc1dc51c01a808001510269c4831408009715d799c8058080127903f5f48002059fb00058c001e0000645b88c00260800425146188807008012fd002f288008080013d08001c106f119000c08004270da680800a,
  0x8043ed004740800208001a508002e3009b6d0064080067f06ae0c80f23663d001f20800509010c4c81380c46fe900000481a20384d8002aaab1340018093266500000c80061dce980036080258d02271c801e0518400018080786100a95080ba0883f8d0000e4808482592400620806c31001df080d87a2520007c0800071080031d0d012902b4361dc000040818067000fd8807e080051b1d10b4803c21654c00020627400010080b37700c2a0803208001671871d480220852480030080010d0a246880bc080721900b9608028898d10001abcdf34002210ef18002408001159c819080120800c910017dc814a08001a508006cd00ca690002080017b00d054802e08037f30343c880a411d350005a022ffc009428461c001a08000e90538a0834851d210030c08b981900009880240803ae1000d908022277b240020081b8930001cc805859b13400960802897011af0804a080274d015604800c,
  0x80004908003b9035455002408035c302a24c803ecf5b5801fe081810d00093482c4080783d0080d481da08000a7030f50806c060cf800460802419000f6c80e6187be0007625c86c000208008e10c0bf0801c0806c35001068800e01bf7400042b386c0054191dcc000c038b14002c09ef8c004808f8f400280800623003174800c3c1c2c001a2683f000460a5264001e08072f50003a8800c08002ef01b7b08026081865300241c806a08146a500027081020800e2f4e22a4820a021978017001c29800880801093092cb88306080087103fd1481ac08001cf14350c815c080ae6b007b4c8022064998001e081e107000084805c0800b9b00829c8024680e84002a0802bf9047048806c75f940000c1f9538002a08003ad004edc802e044ef800300805a95000378803e0800ac1158d948082034d280014a6b49000724c105c003a11e878006c,
  0x934724019007bbdc00080803a79002efc80947a8dac0116030c58046c0800043c03780801ed6c6bc000208001eba50340800a050c640056209d80002203f0b4001e183c00003e080d7b100836c804c198f84005008054f7008714809604d9e0005e08049d3000bdc8116152f38003008000590c06988138067eb8003008013190bfb588016a3b324002a080013900f2288054020a60003e8c710c000c07f3e40120ba7264041e1a7ff0007e08007c9459e948036402fd8013e08002bd0075b4812e08258850010d080d803a6600012070d74000a0800d01011e38804a0228ac001c1d3e2c006c087b64005a0802975000ab080c8093f4001f008001b1080031d02eaa1002cb4a0e8001808137e10010a88012061a6c001c08c55c000c08000c7137a54802c08058f90032a4807c05e1ac0024,
  0x3506fc0058080a1fb00a8e4800c0800b2d029334800e0804e530109908034032f28001403502000640241f8000e27703c001e080541300440081a808005e700291080b00319d0000acdfca4005a0807af5004938801a09ec0b9000014802aae22000030410960004e0800e2f01294c80480971c290000148094080bd5f000984800208023a705b1a8877808091610002b880060808c0b005094800ca5812400020800e95001670801c080003d08000e50aa7a9000e0801a2d00658c8018bc6cbc00780817fc000c0ddf2c0040080065b03d1f4803208e34c50000408054080082903a888807011abe8003603a35c001a081aa29000b68804008000ad46e8b880240bf6d000140efa38002a0800a390026cc80305061bc0048d67ca400105ebd74001408c4c8700003480a2d9fcd8012c0a9d8000f09584e0009a06645c00c20631180006,
  0x4d7ba400180a77bc00101800017bda3148084057bac003c03413400480d1ae40044152e9400042b6a94004a4d7668000c085519b00005080120806cc000c119734002a0800b2d1d6d8080640802635000a3884b206608c001e080157f00393881d20801eef00a08c8032ab9370005408031210018e8800a0802bfd00786c801e0802b4f0023e8801a50602c012608044ab000ab8800457e3d000320800e8711d1ac80160d98000030963c60002c096058000a113b4400481cf1f4000e080368f01500880223ff594006c0b9154013496741400c0080015d893f8c800a0809751004bf0806808e56fd0000208010080019902aa8080ae05e5fc00b40802231042ef480680b8f773000004818a080135d051288825a080a93700244481360801c3d000c78807e08008291f6224800c0827cad0001ec800c0802d9d017fc4809c080a141000ce480e0,
  0x40cf400460800c73089d78802c080d1d50001d08030080bf3300205080c4094e9cd00001880aa02d6c401ba080042d401640800e3e6f140006283ef800040804ee90119d080240801bbf032b688026080a74d006f7480361a75300100080003d05529086fe61b27400220839907000330802a0803b21000f54803c0800f0b00171c80f03a824c001e080db85002808800601dc7c006ed4da00001e08024cb01750c8036080b477000a5880300875b1700006880581f07e8002c0969ee5000010800a0801ac905abac800e080b7f50003408004083d06f000048800c080aa8d0002a08030444b40000824b7b00070080024b075e10800201ad5c00c6032440000c3c76580096080061139935c802e08002e30274208234080050900a3f8830c1d03a000aa0a8dc402b00802a2f008844800c122a6c00420a6ef0002c7225d8001c8bd64000da08224f500035c8030,
  0x80005308000e504be61001808021c7003fd080180802231001a808040080926b000600800c0815f7f001f38802c464cf0000a871d1c010808089ef000a2c802a0287b800ae02958c010408001d308e5f4800a080006703042080ae080037100aca4802408054c50006fc8306080013900bbb08006081b163000cb4802008016cf00436c803a9a6830000c080244d01d2688026091624007e025cf000180808353002b60802a08006790272a481200800301080047f00c88500fc03361c000a4dc10000500800a13036920801208016eb000a348022080085d4c68a8802408051a3000630818c0800329010d28802608011ef0045dc80c4080849100354c8092080011b03c22080c40807a7d00124880869ed64c00180c7b7c00165b76100050080020b151f30808206336c01b8084de0300006482ee08000c10fd84080340803e29032b08818c0801b2300b940800660546c002408045bb019f8c806802b00400120a07c430000088012,
  0x800067124d888038080887b00873880460807f4b0015b4801a0802ff50009388018029d680012053f9c0016080006b02c83880240820af10000f08062080d4b10003048028309aec003840597400120800edb003ab8802a08000c7080011b0ad99d00580802417004be4806c07c344006207fee80336080077301230480900800acf0639dc803c1431f40040c87294009c080024104a784804408031f7008cbc83120806719000340807e0804e5f010a0c80045d16d400385f66d400bab7e8780004339bd000540800fa300b4d8801e2592cc011005300c001c1965b4000c08015cd21f084801808199ff000114805a0802ce30004f88006080157d002b5c80480df2cc0014080217d0014ec80580816b0d000564802c284adc001e0876be9000130804c081a69b001ab8802a0801549011f3480300db3e4005408005f309c02480322890a800040801cf30252f080b008008cb01399082b8,
  0x82fc000a0025b00007a0833ebf00085c805801df94021e0227e0003c08021af0ad7c8803609b2b4001c0800755002514803017532c00267e7628000ab017bc007e0801e0100100880c20c57caf0000048064084597900015c80e00cddf79000004847e0488400038080b249001ff080040804f9101db08807e080f4df00069c80540800455011a54805a17ca90004808003d705fca080120ff3cc0008030fd400305e723c001019953c000824bdc4002a648038001202ce04004e082eefb0001b880040dc8000014b1ebd8001c080582d0008a0819208004c1d8c594829c08000c1080049d02215d0052074b20003ca9b858002c080036d025bb0802a08002774004fc800c0804c070032a4801e053f380028100004908c8f880920800d2b6d1f0c807808001af08004930189dd0106080006150fa78830603dfec013208009490075a8800c080137b0024308024,
  0x8029f3041488804608001af00d05c800e080135700cc5080281b31200072182ebc001e08016f90c3d80801809f0300062102ee4008208017270026e8804a08023330008bc80a808090e900972480a20800d690891a0808208005cf00a8b4814008001f38c52dc80e4214d5402441b04ec01521cff48007c0804087054e108072171b1c009208754550000888076080fcfb0004d4805a080b9e70006d880060f8ea4003c0800b1b3270b4801408008f9a3de9c8036080ac37000d308024175838003c0806863007090801e18a504000a0800455d184a0803c16ddd800d8081f34900010882f4081b7cd00159080cc2d2a4800260800a970760cc80a80f40240070510b04050a4e70f8003c080059328dc708014ce5dc800060800bc0088080afbb00b8bc801401a36c003c49e4e4000408215990008dc800299ae80001e08001bb13f27c80ca08010730064b08038,
  0x8010390218b480124e7ca80078b413d8000c5fc1a0006a0696240056081034f0003e0804e12f044001c0800c254aa11480202269ac0166080001f08002830f0781000c080127d086958803e7c78640036c01a8000b808042cb0021f081862c19cc009208000951e96e0833a08001d30800335008fdd00060800dd500186080620802e5b064e64800429b89c0074080038b008cec8096080310300058080b87b5b50002608048cd002b3480480c6f0a300000480120801af32138b0818408034e1001a8880de2c5ac4013a0803e41000a8880a009e9efb0000188036198b94000230ca28001e08005d5855df4801214717800404d833800480cd72800140849cc100025081a207212c03b66a81600114184cd800e2080044503095480500801b6b14ba6c801008010b10012fc80300801d8700170480562da628005e08015112d09e480aa0801f4900d97880a0080020b0261788020,
  0x806673006b2c801e084dc0008a95d64c016002082c00240800ffd03f96c80c603976800480976f800324825c4031802fad40378097aea500001480122826a00042072794000a02653800120547ec004e156eb8008c0f5c300180a79dd000300800e3b0303d08094074388003c080134925e9f080304321b0000c085ec87000078800c080349d069ae080420296f400020823417000118812648ceec0028081dc9b00054c803808024dd0009748028080024b1ab83c807808812e100003c80360803833023220801e080020b0800251009ad5002459af2400020802303053a8880280213a8005a176bec00c03fae3c045c602d5400e603ee900034080545501bc7880480851e9f0000a8806e0d7cfc001008003d715381c80c60802e25004c50801809b9a0001419b0f800060801e8906e06c801002430c0080,
  0x807dad000b6c801016065c000811a70400222b65c0007a0392b4001e08000a303b93082ee045d4c030608146150003b880040800493003f60801e03240c000c0e38a40044083b101000694800c0b2774000408018c10ab174809609f198009c080015b078fc0803c080047f9975d880e440530000480800e5d0030308038290e0000ac048bb8003850c4f8013804bc0800b20820195000c548020042b44000a080010f08002b3055411000208072110005fc807608024d7017160807208001bb00992482ba10c73800fc080035f548890812010909000d0080065300ba90802a75936c009c3636e400380258ac00f408003ad004aac802008013d5005b5480820810123000ca8806c36963000ce08255a90001e4802e192fa8001e323124000c08051d3001944801208018e5106080805a0802975086664802a862a5800080815e9f0000c88036,
  0x8472af000040804e080753d00a604802a2187b0024a28acf40018081925900011480020219e8002e08015c10b6e2c806808083a700259c80100806a7500378c8020080e17f001ed4801c1f0d4c00e032962400100c35dc00480cb5740038a904b40016080003b047fb8800208003fd0422ec801c02547c004409ad62900001c8034080122b008a0c801e277ef000320806f110038a4800a082bb2b000078804a08236ad00106c80301227a4001c0e32ec0032080d169000398805409a59c1000020833401b85802b82d1c98000808050770003c8807214d84400820502b00014430dd8001204b2bc000ad3ce3000f20800eb700218c8084083260f0000ec806a3554d0005404c398003605fd9c005a1af028023008019450cb788800a456c540032181070005408004c739a4a8807e0800c5f003e74807e030b30001e,
  0x8049e700051080145e5ce80016100000d6562ec800208014e70024588016080444500113480380802e3f00085c808a08bd8c5000058804cd152f0004e03d0140042041df00036046bfc001e0b5a88005603ff44004008034f1000864809c03ffcc012c0800e57014b748006080005308000ad0392410008080036d25c190808e0a90b0f00000c8078100002f08000711eb58d059608008e10fd7988082080061701b894810a66dbe0007603ec94001a01a140004c080c6b300016880020805b4b005464809408a20b900003c80140800a97103d44800a384b4000028b3e44002808018fd06717c80302dd9440050083afe700062c803a2f2008002c08002a5029e6080061f2e7400360801c451232c880ac100000b922a10828e0800419080050b00ebbd03240862df700002480080800c0b0cbd7c800a1ebec8001208008511b7404803208761ad00004080060802e79028bac80120859765000070811408046270386d88054,
  0x8002590255f8803a08002ab255744806e08043af025388801608006fb0093e48018082194100009c802c080067919b65c80700801e89002184801e080095505c5f8806808019b10c7dd8807e08008a532cd1480ee0d95f00036086a05b00006c82960da99804ea04f1040012080010101d100800e02a6ec014e080004741e638804a127684009c08024d700ae7c8066085c527000050806c08057af01a308800a0801fbb04d244802408002d7052adc800608009770928b080200fc370003408007c901468880360801727006d44803c44e71c00360855a3f0002b8800c1d50e00044080035902f318820a05000c0024081b4d30002448034045084008a08001071d4c0080d408051f701535883ea05600c01fe0800b9b03a65880c404bf00000c0802d9d010008805a1648a4002a08052ab000ea080c60801541042c5480300901c5300003c801e08184150029b8805c080025921fd00802a13c8d4001809ae440046,
  0x8002510900a08070080191b040740802c0bf048004004417800ae8bc14c0032937028000c0808bfd000fb081e6be19b4036a01f5f0008a080aa8100084c82602dde9400c06f7e7c00060806ef3002870802808206e10006c0802a13985400aa081fe59000d48800a080045501ea8c803c23850c00d43a72b400d008001cd028bcc800c01dd3c002402c16c0056080dde7001948801c080019900a200805c08003fd507de8802e080c76300585c8066528de000141150d8003c0ecd8000100b7f60006008001a308003b3031261000e081fb010004cc80ca080023b0d593080f208016c303321480a608136330000c0818808359004a40806839005a08807e08000e922736c8028bc1dec005a081481300058880540800e3b002dc0802008000a7080016f3cf281005416241800463119f4009e0c99b000f008003ad009670802808000d3080010d0cb4610012080061f003d2c8032,
  0x8049e5003148802408000ef0bd290801208127fd00056c80661a59a000221e7c8c00aa044eb8005e0800fa1004e3c808408003df08db9480325b45a000040804333007c088074d5e030000c080017f06e0d8824a035dfc0072173520000857e1d0005a0801df5007b5c80e81256f4010e0800829038af08026080485902b3f48040080c94001e4355e80036144ffc000248681800220805071000954801a08000e315dc40809a1e1e2403749241fc006a3829b001160800abd002b4c801005ca9c00380801a7b178124818004fce4006008012230038bc805a15ef60004e97ff0c00640b3d3c0060545184004a0701f800120971440028050c94006e5ce10800120802d43005ddc803408394bb0001a480c608003d1048f008072572f1c008408328d5000894806882103c00c40960fc000e,
  0xc5cc04001409536a7000014806c08001fd00997c80060804b8009c0800049080004f07ada1008408078d9013b98827c6cb96003ea0979f9b00001482460801d7502c540802808d5100008064960009008001d33416c0801003e3a0005a936c3c0018044d24000614b3b0003008011d10023d0804208011d72bcb0c8012080016f042fd8807e1010dc0068080102b59b084801009ded2900000c80240800e9507398c800808244f7000c5c802e08003550535c88038080041b00cde8801c11fe20005a0800b2300d884802494f1f4000e0800283010118801003172800180802e3f001938802a08009eb02868c815c08103c001a32d1a8004ca001a00036a2990c00200801f7b01609480040800259012ef4804e08004fd02103083d40801ddb0007e8807608012b53f72e4807855800c00540801e6d00f6e4807808fd559000024800801ce14003c0802a830041ec83c6080430f008e608024,
  0x66df00154113b680054080118100b460802408034630035e8800e0802a8b008c0c801c080010d02105480d882bd2c000c080035b00c68480308b12d4001a080029505f1f8800a39cd74003007aafc0006080020b08002a500b7d9002c69d9700034605c58003808d2791000028803a3aedd4002c08003d703989c8048165c14001008005d5005c948194242eac024c05bc1c01d20801d2113f878822a08006f100bbcc807002895c004208000a3031920801808002230623d08090080108702f4f080140804db10021c8800401b2a0002a08000ef3eadbc8042131d4800780803dc10008e880500886701000028801c0800dd300dbc0803202737c00460800035142a10804289fe5c00800212fc002801a91c000816024c001e942af0003c937588001808035770266f88004143b80009601dbec008c0803a67000cdc804c09ec1bd00000c8060,
  0x1a267c003608010f3264280800a08000b3033f2480064b5a60006808061b5027410803c08023d5030718802a08006d90065a480124ed8e00052080022d012534801802076c005408000a301bdec8036149bf800080800cb9029a68809a5b1574000e08009c7004a68804608177a700081c808c082c1110000d480d2080213500de7082f429d11800583319c8002008783b30000388096080be93001534800608003a105c800801e08000df08001250bb9f5004603d6f8001808090070112f880060d221c0008080238300315481180844bbb00005481320800089026f588032081034500019c800a080485b0020a08050290bc00058080ed5500021080f81e69a002d06fef00007c08003ad0835c880122be7bc004e0800869b4e448801e0802b6f0416f48012080027702bf68800608008ad006d1480ae0800089080009501f381000e01e6ec01921fb640000ab1255c00620800a7b002618803012ddd8030c,
  0x802ccf002eb8808408005950218b0802a0805b3d007484806c06ee0c001c01c3a4000808a9f4001839199c001c6cc384001e8a27a8002a08045410012e480ce08005db010808800a0801d890a18bc8600081342d00018c80e40801fe10067bc80120801e2b054b288096080025100d0d482dc08023c500101480020800a63194200802e08ccd9f00003c800e08260950001d8806008042b500791880167a63c40008080016f022f9c80120801bd1005c48803c080085d0082d08048636aa0000c080f2ff0008f8800cbd3e50003c08b42bd000068801e1ef164004e080008b08001eb0576e1000c0802b4b0a2c08801008007bb01c4588002080118103d5dc804869e974002e7f6638000c02a1e0001a080629b0011ec800c0ffb2c002a4800002c8ca5ec244080080f3508f880080801645219a5885ca0abadc00523f8c10003008003fb08943080380372a0000c09a8f8007c8581b00032,
  0x6d621c003a080170f0927d8800609176fd0000248008cdd11400e2080ddcf0042a88014078ef00090081abcf0005908028041220001e01e42c005013518400100807e2900044480140800dd505abecc042058258003c13cf0000120806f85009784812c029bfc010c0a58ac000c03e784005609fd1f70000088006406dcc0054082ff6b00079c82220842fb90000b084a208013ff004c2c800c07cc8c0006080335f0005b8800e021a6c001080f01c008c04e1cc0004080377f00e58c810444b37c004e0257d8000acfc9fc004a0802b3f006aa0800a08002a116fa4c807e080003d233f70801408046a90299c8803604dee40022a4e5d8024008013f904b28882241ac03000fa0746ac02b203f0d800dacaa7ec00b20809c49000480808c0b480800ca08015f700ee5c8008171514000a0800053080015b031531005c,
  0x326f80006a23ea40018082b3cd000814802808028c101583480140843fa500007480e80800b23a41b7c8036097fc8000607f2240072136c980024080bea9000690802c080103d002f688024080001d314930800a0801675000fb480540269c4006808212150006c4878611121800046768f0002408008a5003a38806e08008bd1eba1480421a41b800040803167000c60803c08058a300040880080801af3034138801c08000c7012de080021590ac00120caa08005a080127300cddc8022080016f01e480802608008410065d4801c080018508001f300dd7d00120803b5f000828803608003b9006cb4806608000970ab2a081b673a9dc004208e4d0008c0804dd70058b88088cc6138000e85e11c0034093e1fd00003c826631d3d8050e086e83f000084802c0802011014b3480603e4e54001008118c9000cb480320806fa3001d80803a20b95c005a08002d70d7b08800c0800ae5085bc0801a,
  0x86080900006480660d0100003c0800bfb050ab8803c0873b0019608004550087fc804a866e3000100a9e90001e01aa0c002a0802395003de0801e080ac4f00030c81b608041ab0027a884b60337a4026c083501d000544804e08001af0a176880429733fc000410000710595d4800208210dd000608801e08825cb00016c803008017c9002bcc804c08289af000204801a08007db007ea0800460bce8002084dbb8005a0ec2ac005e2335c800240800e7d00276080262be05c00223f8d3000121140540032080058179b1488052087a73b000084809208009fd0041c0800c0821e930000c8803a0801b59004d4c8092080139d004690803a080139103f99c838408008ad0028bc85780801cb50fa9dc800a0800b8d003f90800cb86008007e33cffc00189b54f400320af8f800040bd120002c08011ab001fd880300587c8014e04ad3c0038a7d80c0012,
  0x800a310378c0801408148310018888036080016786fbf480040822a7500039c80727f52400012080008b91b1bc805a0800b9912be98802c08003fb0100d0808808021dd00078080080800c31036d708028056820000c0800dd3021d68813408001b124cee083a20808bd500098c802e0804d6b00060080269f4744004eccd7d8003408009eb10bbd08078168cc0000c08002d70800761007ed9002603562c04e419a7cc0006ceb0f8003c080097100cb70801208025d905514c800c08017f51445c480c01555d4001e0233b8000208057a1014bdc802408085a9009c0480160beb6000800800f470042e0808a08015f700156481f60800335093c60817c08002874139a8800a080002b080058f06bf95002004631c00460800d79070c68807e0802ec301d2d4800216181800040810645001d4080b04afba000180828ead000310803c081254b001318804004a7a8000c37dca0001408036d1025be880361f7dec0060,
  0x81a915001cb8804008023b10009a8801408f61a90000208016054dbc004aa86d600010025f8000c208033070057d482d001a53c03a60801eef000d5080240800a8b09f9188008080c3800240801541012e90804008013ed00bcd0800803b560001c28bdc8002008001e70784d8803a546e64003643f75800c608873fd00003c806e080b53f000aa08102082657b0002a48162080004f114598803a03be5c0032093080019c08001cd080058f0119e90134080121d0424a08058c6ad10002008001854e98508048080181d0070a082c20800185080035900a3ed0036199b30007e42f2c4000c04f4340062020fd8003c091be65000020802217b6ec0020080026b00a934800408027b9000c3c800c10235400a20800595077748803e038b54006a049bd8017408000fba18e0080020800b7b0017cc805e02b7400348a14b10008607b7c4003c0800095080045d04e04d0076,
  0xa19504003c083dea10000948408080141b3b534c8010080014b015e648030082f9930000e480540800419019524804e2fb200001408001b700935880041ded10001208005bf02c3ac803803339400160804955005190800c08001df0087188074088d2a100007080fc171128000a0800ab52211548002080051b224600804c080063d0a6458807a2b4954003a08009f50024008048024090001409873800760800e870868a4800e69db40002e05310c007e08010a32d76f88102095706f00000c81be348478047e0801df50697148048080035516f9a4803007593c0006070e300008081c3850009e0800a08002f925f9d4807a0381c8002821d75800740800cfb190960802a080a4ef00127c80340802e070778d480320800565077200804247bc9c002a3d5538001c0802beb0ad7f0817c0803055000c5881361d5704001416952c00640800e8f149b8c8036080163d0b84108014,
  0x800cb904fe78802c1b0f50000c2091e8003c080230b01e9e08012080ab050030c480340801c4f000fcc80320801d9f060470800608000e902ca4c80120835b69000340800603c28c001e967f48005abe24dc004208002bd0efec08016023d3c006008004c10af7dc803e09207150000288016080041b0a2174802a08250f70009488068080f787002398802ac1834c00160802221016668807408001c9012e608018080011b080017f00de11022208030ef0009ac83f60692c0006c080031d4bb888803a08001eb080069d00906d004a050ae0004c08001b7023c8880662979e4007808003fd00c1d4801e080326b0011d0804811d240001408a3f790000688120080002f08001d31652d9001806813801a843a1d800661dc25c002a08011813f505880380803ae10113088022080051702139c802a02397000061ff7ac010408002d77780e480a00ec7fc001e353220007808006bb86295080b40800b2d016788803e,
  0x7f074002608023510051e080a808083570077f0802a1a1364004801b254000a080e8930036188006080166f05bb3c80200800301024c5c805e08006cd0047d0806c0346c800127fd514003603b598012805a118004e22b50c000a0248280114080124104a94080cc0e33e8003e1cfdcc0016080bb27000300801e173f1c003c080031301fb54809e0804601010f9080400807393000930803c044b68005008098b900ba288004043fb00038080001d097f00801c01b2b80044029cc000580801c130d5c9080200800f0d01a81080789764e001300800923002a00818608041bf029ea4800620e7e8000c100061f002d9080800804fd9002e9080ee22d73c0606021a98002a09003c007808a7d4000217092000184f5910003c1bf268006008007570631b8801205d5b4005a3c61a0001e0807d1b00a9e4802e,
  0x803fad0317e08018bd145000180802e07003580817406218804382e05b800640800269072ba080980805c75001b10806c08079cd00c1e88048080866300ac288028081bf3d0010c8803e080031d007b4c800a03cfd80014080906d0004408022080134f001d7c819a080085100216881d208002a5080044500af5d00620800ed5273fe0801c08002a109ed18800c08b2e110000308006080006714a5ac80a208036110021c0807a0806c9b00763c82c8080006b080013d0b7895032a1addc8001209cbdc002005caa4001c087d440008080641501408c8012081122500119880180ac328700000880100800cc7346e48802c0a6930000a279b1c000208002d71e9b68800608149d500049c8036081cb71000d60804008002570494a0802a0800d6900c4a480480800053031dac813806ef1c03240804b65023e448074080064117531c805a18e608001c08077a70012f080ce0801915006c4c80520455100116323d8c03300bcb1c001c,
  0x8029690136b082d8259c40037201cd9c006008000b3080027701ce1d00525b71480038080033b2d6aa880040800175012780802008fdedd000040801c09e178006c0811cdb003ed0800c033258002a082211b000444803c0804d3300d70480240801a110031ec801e0800ae739622880960841a170000b4806c71abf4008408626db00003c802a081b9c10001c88008080025101529880521193f400320808c27003910800608013490021f4801808003df02a91481066636d8006c0800b57001890813e042cfc0008054f04048a080cb29004fb0824808000fb00fb008018081036d00083080100800e8702eb9080328eae3c00281008b40062086f680034b9dab00092080315d000c4480841f4e6c00a601a598000e26c18c002e50be60003e03b77c001e0804be300b248803a0a5f9c005053475400220806ca900693080020c2c78d000004801c2100b400da,
  0x1bbe44000c080017f03d04480621370e0005408002ab017678801e080076d048b6c802e2ebc60001432a118005e6c9ce400363f36f0002a08009eb016ecc806e5a2260001208000e30174ac80220800419c89508803c41d000006c0800d13319ea8803241f2e400ca9920100098080004f070c00806a0e5ac4044a21d0c801a4bb2bd0013801b120001403fbd80022ca014c003058da6c005c03a0f4004006b30400320800e5908eb8880b81878a80002235c4c004e080aced009e78801e0826fc00847dd5a4000a03489000080801fff003d0080060800c95007ff4809008007b500703c803408002f50bb644804408c8a9700001c80660cc7580024080a46900203080722aa57c008808031c300cef4803e02a16000f63675ac002e231768009e0819db30009a481c80ae154002e,
  0x800043080010d062e5900301bbac80048032398002201fd640056288fe800784c448800583d1448000c081a1e30003c0801e02565c00020c928000060801727002764804808002a508cec480de039c6800a2ade4ec029a371f90050465d0c8012c0611f0000447f23800180957915000018800c08000953c0c00800e0800d21639d1c8004060d8c0030cc1dac001834d574006c1490dc002a278d6000240969d800021ab46c004e0802419000b68800a1209e4003c08086a5000744803608016970bbec0801a13298c0016055860003859a8f000ac0800a570044e8801e08001f74f34f480b60800841002ff0806a14c6f400c8083c7390004b480b4091869100004485b85cdd2402ee0800cb9592c18807e0802f810283e4800602b190000a080820700105c801a2f04b8000a241c74003c,
  0x802881005df4827c080049d004a5480167830480020080c06d00951880521742f400180821ee1000bac8006084e18b0001c8808a08016c3169bfc808c0800fd903770c8048080599f012b54803a1ac028003e0bfa9d3000004804e082fe5b0001f08016080079d0df44c8054084eb9b0000548042061ba80012080386f000984803c08000ef02ab1c802612abb0003c08205570002a8803a0819f3900009c829a0504f000aa0802185007934841e170e2000a203bc7c002608000f1127db080421db37c004e0801777006890805810000116b2b00808644352400ba0db380000c0802c0f0017d88012080058f08af5c800a080034704be108044080028d17d6b8800408017c90251a0800208001510a02d4801c088c19b00006c806207d3200018084f201000070803a08010b11fb30c801a08003cb008b58800c08009fd1f5b30800c080010f023b48802408016eb009070809c7a1b48000ad3374c002610bdd80030,
  0x36c8c019c9d8474028e08011d11e1c8080620824f2f00089c800608069e3001670801608001b1104064804a0803d33008e10803a0809b8d00d3bc801a08009f505b0e8800a0802b4f000edc8032130cd0012c080404500f9e8812408010a519a73080fc081dca500028881680810d21003918803e0f2a4c003608002331df680800a1e8ed400380e0dac00220800185080029303aa8900380dece8010816af180108110a6800426d5ab4001035135400620801acf1054c0801c0802a2f0009d8800c080033b0a73708242d2ca9400e40802a550a07ec803408002b30085d48012bb0f68005c0801bc5079ae0805808004e100327080783a8b40001e087e4f70000548054080501b000d748042262ff800140b6bf0001008398cb000090803257334c002e0800833016e90807a01a47401a45cecc4015008052b10055c4802e08997e500001882540865e6700005081720803dbb00fa148098,
  0x808ce30002ec80160800907088a4081ac34ec8801e4202260002a080074b00480c801208011a1005aa8800208562b70001648018080078b23af1c800c62df7c002204eeb80060080013708002ef0152e9001808004c1017628807804cb180038080834d00831881740804645036da0826e78a89c008606296800640263d00020bd7810014208002590f5bbc800c49220400540802f4d002754800276bf380066cf0cf4002a073fd800420eb94c0250080028d021a2c809e0801709163f28808a08211a5000f5c8010a8675c004214c0d0001208001750800281029c65000c17073c003016efb40078080bd6100158481e21720a0019e05a85400e408036bb07658c802e0800be10033c0801408001a50bcd38805a05d3940046082fb550000d880180791e80020081990d002048805e080260f02f5a4802a0a02a8003c0848a00068423730019e,
  0x28f3000340801ab1070d2880681e275802d408029d5006510836008002870e94f080840bbea8001a0800c83125b4c800408070c7002cac80448e6fb4007e22929800c4d91a60001e01ceb4007208000c51eb100803808010c90016108030080022d08003fd006d71001008001f7080041b009451005008019db168fb0802a060acc003c080a5c100bb94803c1348cc000c0807075000ebc807806ffbc0118049fec003058f94402fc02278c001e08003c7006a608006081b38500049c800a0800371080048b0083410066081231f00023480c6080004704e138800808000e9b89628808208005fb5c2134802c0800f070a45dc80be080240b003f0080c808065fb023b308102084f44028e0803e8700d6f08088080021d234240801847c49000b003a250003408008c343aa18801257885c000e1e1378000411070000060d371c004208a7500032080009d08b9848028053a8401e8,
  0x7d7c8c0024083e0650000ec801808c3ec300001c815c123eb4003a080351701d3e88048041118000c0800a7fde09c080b60803209009c14801c080006102f25cc01e9c3120002008019a30084e0809a030a2c000c080028d48ba84806e17bb28016c23baa0001a080033b006cd4801e2666f0002808000131339e0800e08945fd0000c4800408006a100b93481741c2b04012e0800067080078b03d1d902f8080187f01bd08802a08d87150000248068083384016c0822c6100006c800c0eb4940050080521b00074c8024080010f77f344808408003fb00fe5480b2080e75300096081940800277015148805e0f85ec002a081e18500034880960800a3183429480262495300042080142122b7ac800408027770bbe3c803e0807b2b00a1188004c1c62000240834d1b00025880080800d8d030e9880783daca80006158b940018080089b05d62c803612e630021408010b1009f4881081b2ec80014,
  0xd35f400341301c400bc080538f00157c80166053400044080dd23000488803a080002b08000e9c2bc5d00363dbf48003008000890f55c88086059d5c00603d82cc002a081f0801140800cfb170b90807008007bb01e0f0806c08007cd420be880c22f5474005a02a64000e8080055100fd50853c08dc58001c0825e9b0000c080202001800018148790000624f74c0018408824001eaa9af8000a03c69c005004ee540016080005308004cd0b8c69000e09ac31500001c801808004452db77c801e10000439a70b08064082c4970000a880381c9bf80036080214f0fef8c802a080013d0387e8809a452ab401267cc038006658014c0002637a480076032d0c0050b7226c001c31863c02040801253056fc483d4080079f02d7c480b40808b57000394804e0802c41000610800608006410cb72c80280800d1f03caec804a080363b047b40805a,
  0x801c2b010b90803007a3d0001a088151b00001c810808001d3b5a07480d2959618014202511c002c091e6c700001c803408001c11eb9dc8390080141b00252c81040814c5f0003dc800a08099bf0003d88002080229f0b1884805a032f30001e08003b9024d94801208001c9016870801c0800b8d0a5d98800e0802a650185fc8024080013308229480640802f27002cc4801258ace8000ec3351400be035a300056048b8c0082aae020003842c19002f20803a79018774830c08082b50002ac80200a6c3400a008015110a8e9480680ba544001e9c3ab8001204ea4c005a08014591e09d0804e0802cb70011e48016a07e38007e19065c001e08002dd08006d30057f1001a08296bd0001fc80120800dfd07cf7880dc080004f080009512ccc1003c2ce008001e080f89f00089480061cde80004a0976bd300001c800606a12000fa1ef2dc04280389a4007654f8d00032,
  0x43eedc00aa0801a110030e88154081aec90000f08018081635b003180801aa8a3040016586aa0002a080d217000d14816e1295d00126080084102fb8c80500800e950320cc80760d60680048080096bcadbc8802c01def000900800f5b00ec3080ba07d8e4011a0a46c802aa2903340092220f30009c18e0380102a78ebc001c0d9ddc0044080c5ef00070c800a080024100bbe0805c0806c05000e388034100002f401940804808018070010508036081b2db001dac803258d2600016080458f0007bc80783927cc006e083c4690002f88046207dbc000c0d48440114290c04003208055b700144880ba2c364400ee08013f900565882d8419c180066080b8b7000134801002ce740072080064703b508800c083cbcb000090800e0832d5f00005c80480800eb90020e4801c1650cc0018080acf100135c801401a0e401ba08010030639608168,
  0x801c73050b8080a80801d7b07e930803e08051b90139dc807675c6a800480801a2f002bf8812808004c1019258801e0800115030994801c08026651035fc802a08001bb3e5da080364282d40008059fa4001c08003fb0075e4801408f51fb0000148028059b8c002a559c20000601c6d4003c08006fb04593c801e01a760007802cc1000ce3ec7bc005408032b301481c807e080035986b8b0800a62e80c00300801231012ef4805a0836451000198804e08001df0175d4812e6b719001900802309009a50802a0229ec006c15fec402544cbbec016e3229c001fe9fa5440024341f0c00041da51c001e08b910d00001880560809283008354800c2bfc5401187cb6fc00480965b8d00000c80600861d510000b4801e02131800300482e8002008007610e0f38801e08007e1044e94809a3643f8005608017b305e204801209db0d90000088016,
  0x7f06c803780805bb1028e78803c0803c6b0059408014d0b298007e024d1c0022080a72d0001c88132080015d51276c8002083944b000730801265c2ac00ba056b480018087a3db000178800c183530001e14945c012a0fae00000e30e49400de080152b0128f88088080052f0651a880a843c69800ce52405c00c4a8a7dc02308941e4002208014b724de0080440805b3d01454880060812cf7000fc4804c0802b550aa8bc80da0805d47013fa0812a080006b065964802001a80c0118080227f0f8934816e9bcb8000ec91f018007201ad2c00040800907015924802a79f54800121b58bc010e08022250019988044080348b007c60804008007610086a08086160c8401b008043b50136dc8028080056534f0bc800e0801ab91500c8803c08347000fa08bd32f00006c806ed5850002b808220090005f083000e5270001608276fb0002948072,
  0x6bf10c000c0946d4001290b6b80104080597b021bb080703b40f00032080723b0069a4803a0800617008b38801808000ef059e38804242930c011c4f5e8c000a051378001e0478d400aeac2a8002ae029bb4025ed50ea8021c0b74300052080089f0957e480482adbfc0042085188001408396e90001908012586a14001e0800653050150801636bd84006603f10800780b40d8008a0802d4901aa54809e0812505000ae880783593d8001003ded8004e084a89100009c8026080869900f640806c08016131b9a78805202e734000233e740003a0e41740014100694001803b294004c071124003c1e567c00260800f3100252880160804fb70089948018080065511a114804208079c9016a58801e0800c3102b94480960806c5f0004b08278502d60001051f840007e0802e2505f034810e,
  0xb394f000500849e830000d0803c080011b029a8880c4b3b9b001e8080470f0195e080ae03e1f400b20804ed1000d2080140800059080025f03ea0900040813a6b0005108018081897d0027008086080b213001714810621ca9800e002912800a208bc6770000148030090108300002c8024080016101e7ac82ac08023dd0085b480be4542d8000605565c002c0221d40010c1095c00062ccec800a8080258d07c36880140813a17000260801608016a91fe03c807808080f5010a04804e1b5448003c038b5001da1b6864010e88a8e00032101b1c001c08002770e7d74800e34ff180018080797300bd6880060f6cf400fa0800dbd4b87188116947c8c01741eca7c01da5dce5002c8080058f014be0800208011ab0012c4800ca3c82c002408002bd007f94801e08001990ec680801c091368002008028db002468808e03554400320805053007088803a,
  0x80159b000d14800e0840b77000040800a08006070043d4808c08030370006d4807e02be98025c20f5e001a008625810000e0800408000890664988042422acc003002c9c40042ac60b0006e0802c2f0084ac80480808fd500161c810e0801e2501812882aa080046306975c80248bdf340014080b0e9000224808803510c009e0800a1f21bcd8804e45a9ac0022080010d08004a30117a9002c08fde4d00002080069856f4000a228cc0003007f3e0009c065988001e0800277008b14802426a4d400bc0842df9000184815a08006a1009378818c08005033de42080720e868c003808023d50077d48006569500002a080e6c50025548006218c60002801a2b0002a6f8e5c00260975925000010801001f8f00128080abbb0094c08082080621701c764800e350c2000220800ae5001df481e20806d0f001ec8810cdd760001801c5f000012081ead30004ec8126,
  0x80ab890072f080480a1220008608112f900037c801008011ab01d394801e080009709c1f880540804c79002730801a080018d080038b00977d0030080223100883c802857eafc00386b35c4005e080000d42528080020812dcf00017c804e0803ed70015a080d2cf778c002e08001a308005ad011e21002608000c102257c80760350e800360825349000444812601c770003c03f558002c0ba6a000c0159b2001e60273bc01a808047170005ac81c2080df85002700800608060230079a480205e4eac003008002ab008df480160874a650000a8803c084ae3d000090804402f78802e60315e4006e08007c300a48080100aaa60001a52535c00600c0bfc0090080007f0a2fc4801e60c410001008012b303e2b08020147cd0008408015cd00171880120800d8712a8c4805802a06c004a15a9c00004080055128096880860940291000034806402649c002008004430a271c8064,
  0x80156b198adc800a024690000c0aa0880024080016135c73080200b0710001e0809b450018a48024080428501060c8046080013d04ce60805c08085db0006b880b240abbc000c080336700189c800e25b1f00006242ad4004e080143b00168880480808ac70076e880120801675001684802e35da08005412f870001814e200008a0885f4500003c8050080c655003a84800a750648011a1c1bd4005cb3f67407660879fff0001808032080a05b0004f4801e080766300026080280cc09000600802c09039db08050048790006a082a4190000b480448aa004006a0803ba701da00803c1fc8480008080763f001048802e0800c77052df4801e0368a0002a0801bd9016a1c805434458c00260804fcf000b788012a6e44c000c01cccc000a0800ce300175880620e0c2c000a08001a506b67082b4717128056e080215900438c801e08001510899708060,
  0x82bac9000664802808000a70800517029fad00ea0803b2d0485b8818c026b800014080043f018788801608010b107af1c8014103024002208222a70000c080600800025080008b08700104809f3900027c38e0f8000ea7bb8c004e08009230273d08004080359b0021188008085f8db0000b88006080244302098c806008003770047e4805403b6e40046098c21d000018803208010c90010dc801008009f7001d1c809e3bc0d8007853f428003c08038e30361d0804218abec004caa8044002c08072e3003374800a0800d550059e88018082207b00112880500801021055c88803c08510a10000408006589cfc001e0804997000568802a08074b700193c8046080ba290001688008083d8ef000328802e0801327005f34804a037c2800420801c8b002054800a08000b5484980802c08f3d8007c0830b4b000330801a1b5c14000608019450fa030800a0800821006cb483f2080085d00ae58850e039d2c00fc204d740020,
  0x805c89005688842e08034c90098fc8034080013908001c10139bd419a0299b00072cd98f40022083febf0000d8800808005813d48e8801c08017e10fa740800211d6f4002a01bb68003c0800281005bd0803a083935b0000b4800e0800fb5004720801c09e7ecd00001880240800409158b208002568b1400ac0800a1f7a6cf48042081381d000300800c08002ef0072d8800c0805afd001290809e08019790123f484bc080028d00733480fc13c1fc033c59593c00240227e400160800a31ab9618803608015110f231c80680800fd301b1b48022020898007e0aece4001401e7cc005e0804f3f0002e8804e4732a4006615a8300008059ba0004008021490ac9208054cc0fa800a292bc74008c08006a3008d2c8012511a78000608013d50072448018084d29300004c806a08002bd080074f005869008a08003b95d9b7c8002098110004667aae40030535e9c003c0800bcb4a565c8038,
  0x8003d10183d8802076c318003002c458000601c8d400960a04133000010804608011c306ca44802c7dc8fc0034085426b0001ec8038046f3c001e10af680016080de29002994801411beec001e08006c55eea888042080049301663c8042528b60007c080121f2b9ed88096080297502298c80de08013d514be0080620802d4908be0480a208000f1134318800a0800c07001e3c8198080008b08000a72b5bdd0236151a98023a93508402b8080189b009fec80640457a4002c3f8aac004e080055d00cf28800ab463840006575928000e08002ab080038b00928d001e080307d0128f080167592c400309fbb5c001499292c002e08015170b1060806008009ad023ca08032bd02e400ba08151ed000cf8808e0802a9701005c800208008dd019ef880180800233009e78802ed7cc1c0006080510700429080960800a497b9fe480b608042dd0175588082080155f01a9f480c803296c00be,
  0x100000b5a8bb0804a081c4db0001b480784f0a440004089e7bb0000848054080502902b644803243fad800120a5cbc0012081b1f300017080340802185004e488090080019108002e70705d9021008005950cef28811635c56400b2620e98013a08b653d0000bc83a008005570048e48044246434000a080f445002e9880200804cfd000a288064180000551bd00803e753c5c002e080959f00ba78800c282b70005408002690094f881940826a230002c080ba0800d13010c64807e08368690000508124aed248004202229c00140807c69001c6c800a0831a590001c8804a081023b001e44802e033dc800240836373000150801e02a8c400780e88fc0056080036d005078822808026c900636882141a7cc0009603cd8c005a080654b00f660801408103f9000298807c1b0b40003202437c02980800d3f89937c81b69bf640001e0800b1b013b3c808a177f30001408345a10003588040,
  0x801b4715507c800e127c1000ba0801231007364817a0297080046080011b08008bd00ce6500360800ed55feb30802a0800e1705177480060801cc9000ff0800e08028810130dc801008008cb01c584800c206f040026080013d09c8b080180820083000a40812c03677801542370c00030080332b0109e080140834ac90006f8808e096526300000c80365215b0016808083b9008b2084105ad1c0000c0683080058080cb35000eb881bc080681700060080c0080e7dd000480800604e3540008080be09008b0c80063d1d88003a0804f6700c2dc80060800161011fe880321314bc002a0832a530000a0811208003a96d704c80140e5edc001808cfe33000044800c0db664019201a4e801d2645bdc02965bfa18000c0807fcf000b808016080f72d002d24807208033cb000b1080925b58d402da041e6800380800cf700165880780c95180004085246500009080060800be900b3c4805a,
  0x4943680204080071f0041f081900803f65009e708008080351d0033a0802e08011ef000f24806c0823ea3000c24802a08090c1007188800e9c9b84002a0800b9300471880640801aad009f60804408009350563a8801e02746c000c082aa2d00008c80220807bf1008f40807808000130c98d0803008004c700cff080200801da7003a90806c01f73801aea061c400ce08666ef000220800408009430558d8806c05b680001208005032230ec8024032b8c00a4469d0c002a085effd0002088202080007102a3fc80ec080006d0303a481360845c350000f08002080ddfb0037948016244b00000808008050119f080780801d71001c0080462859b400e6064d0801ba33ffb400300826e8100009c80200477dc001c0712d4003802a53c009a4d2de80074080078d004750808e08004a3014f6480b6967948010e0cdd2890000048330842f2c001608016d30d7fa0803e15167c001c,
  0x9e86090000188030083956300007880326d3ef400d008868c002c01f08401ba0e98c800780801bef0c2b38800e9ea68c003403348c004e30c0a80098080223104eb3880400606780014080157f0011e080b20800e4b2d7b6c8048080685d00453c80500ee9dc0180c9b344043e0804b31006610804c080204d00160880200230180016084392b0000548042082cd9d0002588050080026b172618807c080a3e50027308072080021d2bd3348066080031d043bc080800a4140006425ea9800900e6b0800262ee9ec001c990d140018080058100d56c805a0851d000480217e0016408024dd01a6a8811a0c78e95000004802ed30188006e08526db0002148010080010d010a94800e080163d004a50800a08004d577dbdc80b00b61bc006a0817eb500034880bc0908af3000010814203b574003008029ab00260480560800c7711c6e080880802e930011d0811c,
  0x179fe000060c7084001c097ce9900000c8008080124134bd04802214a4680006d4e374004e16b7e00024370e78002603b6cc001c037e2400186d7e74003208017d501ffc080b40804ac302c61880040742b000360807133000e648002084be00058080011900e25080140800f6b002518802837c368005a13f67400b60800e570404088132080097700222481744d0894024c08000b30c450480040807925008dfc8036dc3bc0001ea02c0c001a080091d78d8108082519f0c0014082939300023c81fe73a428002e090024002a3d79b8000c0801843002e20801808187000a40817a010012b8802403afa0000a0801f850008dc803c0320ac001a0805a2f00112081da6ade4c005e01cfb0004e31dcc403d208001f70800641007d71000213103c0156056980000a33dd7c0014147af40046,
  0xd36b3400de0807e4700100081aa088b91f0000bc849208010c101248881bc047d50001c08001b100d54880360807663000aa48036023d0000060800ffd0dc47c8008089116900002c804276bfe000282239500060329cd00054080014b0e0bf8800e080a4d5002e4c800a2ec6f8001e020d5400808175a4000a08029d5000708803c74adb00008080116f04bce0800a8b2ef40078080157f05631c80c80808c390006dc8112081304b00046880120813643001a7c80121a0ee0002a02b23c01080800cc7061c14805408bbd11000024802c47a38c005a080062b004738800693433c000a080328d02dd088038080aefd0010d8804c080006ddc42e0803c0800aa90b0658814a08006df00aa64802a404100002a1f958400560800edb001400802215d35c002c08003b30270dc808472c02c000c080024108004a901731500a205090000244f15280528080085d03789882c4,
  0x2ea9c00245a88c4001c0809355001224802442e13c00de08004ff051e2880680802629001cd8819601d484003e080655700ee10811e080019901ebc4802a08002830a08c0817a080042700383480200801f97000794802a08f52ff000068800a080009507569c804e027c18000808000f101b068800c506ae0000c0801003174308800a096c8400023261b0003a0b766c001219354804444f6b3002e210d93400660c4c800038146cb0004035c2b0001e14ba1c009818a16c00286ec4fc00120806fa3009ed0801208000e9019d3480321051a80012bc80b4003c083c60500009480ac080013703c83480320461900034080033b029238801a130594002427305c00ae080018508002dd02d6710022080684d00501c80028f17480004080035502dfc080c808004432a54708006092165100002c80f60800337010bf8807c080568f0069c08182,
  0x81466b000a78800c0801de1000df08058080b819001860803008006a3102540801ada021c003a178a8800ba080037300bed485ac080050b02027482ac09ebe9d00000c8006a5e8f8000208001c10a3cfc8048081836500223480180803ff1045854800c08068090002bc8066080041b2e5dc0800a01e7ec00141d0dac006a08009255a0b70801a05f74c001e0556c000040e0d48001a035134002e0800b3f4ad6488030080344503f6a8800c0801619061e9080260818a7b000d5480cc081276100171480c4b20adc004808001cd007cec839608001b100b3e881264f674c009e0801bd9001180800a0851bc90000b480140eb3340072080076d0151a0800638172400340802fcf01974c8098080fc4f00122c820208053db0004988122aff7cc00723b20d00024081809b000c9880e808001251d0808800e08003fb0102048010080038b089724804a081728006a2a92ac002c0801051044af48018,
  0x4530000787f5cf000540800ed50490f8805c080008b0800305072bf100ae0805f7b008adc8466080037300fac8802c01e97001e40800853002a78804a645c040046080c857000948803c0805f35000930805608024cd0008e4800c02420c00480bbc84002873d45400020dbec8005e19bec40074055e5c002e2fd61800da080299b0009f480066a01380004080006708000710e4721002a0802c350282e48002057628002824dab80006086c26b000024803608000bf0800359016a41007e081c9c90002f480202ba6ec0034080771d00044480ce080025f3f010083ca01c5cc020a080003d08000a309b4d9004425a3b0011852c02000aa08023330019c48028080139d002ff480662ec2f000c008465f700045080080c81e000820a2bac0002092768003452179000a8080287500dc208002080028d080033b00ed750072504d4800248e0150000608002ab0d127c801e,
  0xe596c020e080047f014ee082f4080f7910002e880780231a8007449b1a0000c080f0d90006c8801002e09800240815343000120801e04bbdc0014535d3c0018080040900437c80363f24e0001e08000e30a7c2c80580800c0b0679bc80aa082021b0000a0800c080058f13b1488094080002b070260806602def40008080489b034e7c801619d5680092b5295c01aa136d6000580803dcf001290810203960c0002080089f14c7c8802e41f8a4000608029e9000e4080380800071080040f024d11026a0bcf24d000004825c080c4f1001ddc819a0808da7003f10806a17ced4001a5572e800100821889000ac8800c080043f1481d080620570bc00ac080052701770c802a080193100126080800803979003fa08048044e7000420814c4500094c8036080d7a70002e080040801fa504135880960258fc000207d938006602c264010c7f7de40062080468b001f008100,
  0x54a524006807c32400943c13d4001e08005096474a880381c9df8002a0800f59001b448012080854f00e630802a106b340012080285100aaf88022080034700471c800c02a8040026081b803001b10802405cb580022086ff0500009c805a08008210029d0802a04f4c4008c066554000608004091d3738801e0be2bc008a0801b25007618805a220a6c007e406fe8005e0a7e94100000c81b8080074500211c841a0805da90035a881180807c3700046880fe5265f4000a08003970400c880240800bb9001e90805c08000fb019348801c080dbb9000120800c081e455000078807208eb0b100006c800608061f1001338803208205330000dc80b40265840004080303702a984806808010850241fc80ac0804133000f3c800808163c70001fc8018020114003a0810d27000528802c0a403000c41865280002085c04006c08009596fa9dc802815d8e401b0080033b00a0d48140,
  0x2382d400c0557a4400040803dbb0011dc806824b38400047ed28400962562900026080069d020e7c8022080a7b90003008030600f60004803e31000240800bb700886880840800bcb02e5c0805c0846f630000b88406cd241401e809094c010c02fe2c026a0800af10431408066056bbc000c0819db90000cc806e08079c900448080340d04e800b4080029334395080300800d2b016f50801aab7bbc0004082e6a90000848014080015d7e6124807e0805945000950807808537bf0001008040080006108000fb292f81007405ba38004208005e700313c803a08003cb213ba0801e1c7dcc0038059654000c080002f080010f0aee5d005a20780800160801693148794803e114580004e5c64ac00a004b18c04084a607c01e032a444001417ffe40078080058f00be24807e080017505f3c0800c046198008413c2e000d6080fa5100024c8264,
  0x63a38002a087268b000024801a08000a776c03080280801b4f118b6080aa08007b5006574806608004cf980e4083d26d9d8c045c3eb2ac001808008690ba51480100800f5b00162c80b423dc540026074da000e8023d90003606960c004808001df00fe4c80121cac70002c080a3af00753880340e6f700032080a001000224801208008c34c37d8800a08004a900339c802a08001f3009e408006085f72900003c805c1232e400300803c35001e8c80d6996cf000140cb8280010080025f008688806686154c005005bde401060807e7d00129082426def2c05ee019eb000400805261035e50800e08005c93f293c803408042890005dc803edc2470003a07ddfc003602e6b0004a04075c000a08080e10027a8807214c22c00140800fa7002b7c802e0800151080018d04f3e100020806bff00079480280800b290132cc8084685a04003c037bfc0038,
  0x87c72300009c801a08e50800300800e950ef9a880a008032cf002358803822b0080036187094002806cec4000c085ec2500003c80aa25099001e408068e100325882d6226a640080080735b0006dc802e080005916f74080120800a7b074f4c80260800f43006310803002b370000cb051f8001801fe3800060adf84001e429be000b8080060702dcf080680807115003ce0802409b1980030091538001e080191504f124804c08011812a549c800e0806155008b28800601a494002e08000610800071a1fa61001a33e53c013608007cd04290084880280f000341487b800da084a0e900006480a808004690052548070508494000808038d7000464802848456c0002049340001c083f799000048804808018670444a880480693d8001a080017b01d74c800608040f900687880546da500005e084fba300009c803208016551a97a080840800755170f388010,
  0x537fb4017c0807589000e2480660807edf000dd880422626240136081ed67000198800608009e3034374806808005cf3820dc8036080005303e200824a0802b3f0080dc8048655dc4002008001d3007f5480100804ec1000f0c801454934c00220800e095dc390801408001f3027bf880e40800869001ea080540807f63000428800a02fbbc000e304d08006a0804799001cec807208001cd0dfe90806e08016d3000f4c80ea0516e004da08001a30182448004127f2c003c0809665000ffc801808003050055a48026080011b035e3080300318b000ac0863973000258806e080041b01b7c4806430564c002a47e380007e080064900d2e4804a080b7d300017082a40800ceb0054a8801408008f5003c80800a08001d300903c802a1b4608004a05119c00f4673d940002af8ae8006408346ff0000f0802c08088a5002128806c0800067060be08034151f3800f607efcc02be36b4f0002a,
  0x368050003c0af65670000088076080388f00164480180801f010317dc8036080005308000ad0fccf1000e08024d706cb4480340800c5f073314801801b96c008c0803eff0636ac8018057e4402c8136bfc029a08001c179d5b0802c0816a09000818802808018fd0040c8800e08000ad0800125065ecd00369577a00010080045d076b00800e080834d00097c80242365b400fa0800419016818803802afe8013c04e84001da13ee7c004e165a50008c0801bbf00104880340810187000930801408146f5000608800602d76c0036080026508a17080404578f00068080275f001000802e034f8c00f2080130707954080a808000fb0245b0820e082fb1f00033c80f0080782b017664804408001b7235354806a18c9d8003e35c2e4003a08006b9017d48800e9d875400a8084ef9100008c802a080074b00dc4880120806251000514801c080a09d0056ac8036081a4b300066080964156ec01ac080013d00e5c48190,
  0x8014590046d880ba08003cb00739480040802db5032c0480b6036f1004da1cf8c40034080103d032a0c801a0800301006d60803a0819bdd000204805408088eb014814816a0e7070006008000e908003f10275b1002a083460300004c808e080177b0015008030080006d0d2a20802606ac84001c0f0d44008c0acdcc009064f6dc00c0081560100027480d002e14c00a808011c30691a480020800cc7001af0802e0802fd100957c80060804db1006f48803003160800060800dd3048c0c8020080f77900517c869a080052f005e38801e080c7fd0006cc8020c9a664007801f7440024081267f002804802a086a0430000a08016035ed4000608004fd0af608802408000970800347057421009e01a83c00a2716320004e0805ffb001f848078080033500877c80520800eb711f3d0803c1ade28001a0c0404000408000ef0800167074f35001a08003050139e8803001a458000a080127d00663c8096080015d080050b01aad9002c,
  0x800fb30eca308218cb9f000240080017f055b808064080045d0364688032080ae9b0002148054080179f0020b4808e18ebb0004e080006b193f44803e8b5da8005208004252c23a4801401d594004c08b6a4002a0657c0002c71c88800101098480090378df8000e4f4224019e0802e250007708030d40cb0000a0800fd9267e4c800c09681c00b662168800a608fbec00b40801ab1002ae4803c214b0c0050029324006608001a5856e4080d00f18600120080011557cea0820a08001750131dc803208002cf056f68804802eb38019008001cd1a8a2880420800c83099b7c803208515d70001d0805a0813c0f003cac80160aacd0001808005290eb4408042080141b001824803204b6b80040029fe8004a0d16d400ea080327b019310801e080175d00151c803008008bd035174805e08002331723c8802c08522d7000040804209c29e300001c8072,
  0xcc343c020a0807e67009ce882108bf3e80012080125300436c80fa08027a7094e3080180800e59060b40806c9a9008008c01f7b0006c080134300d7c880a2259d8401c008030e50007bc800e0810fa3000248805408050fb0074b08010d574d0004408031a90157d8801053f448003c04cfb0003213a06c000601e2c0002e08000a7051414800c0265bc005a08000c13bc6b8810e0ac7dc000c080beb100036c801208032b30048c080d21c1d0c004808001cd007e2480c20c5528020e153fcc018c080108746f6a480c0078c2400120800b47a84ad0808408123d30000d88024035a60003e039134000c0824fd30005bc800c0598cc007e08001a501182880dc0800971b7b10080084d15f000400817a1d002370809809ff40007c08d2d030000188330687048004a08632bf000044801e4882b80066081774f00062c801808061f10120748076,
  0xc4b7400840800133242c8c804e09ba10000408007b50141488056086078b000044807e080008b047800800608016e104a704800a080132d06b76080260c4dcfd000004807832621c00601cf38400120361400084bbb0c8001c080da51000180806e02525c001601bd6800680800067052868801001b8880024080006b1dc7c0806608d57a3000024801e02fec800200e4a58004e1b20d4012a080009d0bb3c886020800ceb2d551c801e0631480036032c9c002e0c450000963c375c00240835aaf0000e480260800107101fc0808aa4a664005205ff880008080051700d8b8804e8b51fc001e0800e0900f0e08004ca9b1800d202979c003e080205f00785880fa080e36300168c802482887c00a8120114000e1d88b00010080016708001c100ca51002408015910a9c388060080454100e7188020023e5800600802d430724888036,
  0x80017f19d1488006080650b002cac806e080008308000c1269b9100761011e400780801e2f0008dc807401f6b4013c080033b009ad48036081ce650002888042b9019c00780dd8140044087eb470000ac804806187400042894040056744548007c080123109e190801808000fb1420e0801a72853c0714080f2ed0001f4802a0801c2d05d9b0804c028d58007a080c3bf00187480180801f4b000964803c080c487005c1480040801b83000d8c801e0803901002778801edab83c000637b570008629b7b40054090884002a0802e7f00eea8809c33b350001808017270010c0803a080004706260480120800905002b98805c1763f000d00800dc9032910812c08010f10061f8817402889000f00819ba30007b0812c037c68010208072c7003ad4800e0204c802ec0814b850010208050088340008a0375dc003aa688b8002a083d62d00003c800208000290c9be08006,
  0x389d5000342657880090080164f05c1a8809808003a90132b8828208004cd1753c4802a08026b30009a0801808005cf518b30802a0800d2d38f5048040bbb72c0018080013d7ecb1c80e00803c97000e5482e6080049d113760803c09b0131000018804e0804ffd001d1c8116079720003a09545d300000c80560808249000e008012a0394c000c28ce8c00420800dbd1246c0802a7b1f7c01540663e400080800107010324802208166c1000210801214ee5400060800515068940801a232b2c00b80331d4004846f9ec0084080027700a2cc8044048c7400d001c19400ce267ec001a4081614700012880ae0d9d9c007c40cac400d40310dc006c28a83c001c1b9a2c00360800de500f600803602d9e40176022ec802b80597c800640800a4908f8508024080125f0596588062d264cc000c5683fc002e0801ee30020d0806c,
  0x807439008e948174080d033008aec80160801a1102332880540814033000ed0803808d380003a0800175063a5c807e080010703c75080600800c779645f08006080d597001dc4800e548e580054760180001608112a5003e9480840a7a9c00f808025b100166c813e191560029a080b82d005f748198080028d018d54800a0801e95010a58802408002571c5ba08014028bf800162d819c0018109464005a0800713074a78803008070f900feb8803208015830911fc83302b9054002e5d53e800ec0800ab5003c5080640802b5500b0b880da08038b700c6bc800c2f128c00161da2d00006080177b0020c480060801669003198809c080074f0b298080b60802f4b008564801c080061f31025480cc0800d030c4134808a060f30033008019970037b080368a003c00060e4c18001a2f8ffc0042080002f9aeb60801e062354001e039a58002209639c008008006fd10d14c805a,
  0x8004451820d0803c14d5b8008c0c4a6000fa4d61b40006411360001e08d8c400b613a37800100800139080039705ca790360080049d01819880c6080038b01836c804a08055c900173880f00801a93078608811808006d3004f9880060800047094b9c8008086221300004c800c3940f4000c080035f01e1948064a68b7c024008004e10168cc800659ca4800809b29a80030080319f0064288072808514001208004eb005f20801c12e5f8002c080471703daf080360aec4401ba1c269003200802513050e1080340b2158005c69823000042024b8002085b6280072082473d0002ec802408022a300ab2c803a0814395002a18807208004bd31ae8c801a45ccb0000a08028610048fc8434c768c4004608003a901ed68803c6c2c7000180811bf100042080242d07680008069568003a08003d7aaa1a480203527fc009c0800223008b7c8138,
  0x80c39d000c3c80860804eaf001240820a0817b7f00014c802e080f223005cd08032080028d0688e4803c0802ec3007c9c803408088a500d7948110814b1c008820c844006e080085d0046008058080eb31000330800608032e9026c0480ba08000a30582f080aa08018d9137eb4801808011f5138014801c08002c52dbcf4807411f7340048afc51c01ec0800fb5003cc4801c08020470338c480b42e307400720802c870bfdc08266080014b00fdc4801606c4f801f208046d5000f248092713ec0001c02ba5800b60802d9d05dfbc8012186d5800421dc5b4009a08028490081c0801ec3a20c007a080092b6159d0803c7963d800d808e4ebf00002880163c03cc0030174e04015e080156506a720805e02e5b4000e081b90d000c2880360826dd700016c8082080130d0014b8801e080030100816c8026061490004603134400f80ac62400840809c4d0001cc80d20802ba9026f98807c,
  0x46551c00060808bff000ae08086020464024c235564020a687e98000c0804fdb01975080d808015170c7f6080528e8ffc00f0080085900ae0c801a11fde80028082aa150003a8801e023f1c000276c168005a08016db00d8a4804808021d7016784802e6c877800840b4ff0001e08000bf4d49b480080801ac900248c800a0803a2b0024f0802c080821f00cea8800c08000fb08001bb06142100100800397009600804e1f90d4005a9b6d3000d801bf0001d4080cb87000468800c08010b10b574085d20b0744002412479c00e47db12c0006023980006c02c278001c080289704eb108020080683b000a3080240b4a88000608007cd0febac80babde1880046316e2400180808a0b000dbc809031ef6c000208003cb0eb898803c10cb1000164e257400125373c0001808011ab009ed0801e0800f0b01eaa4809008034af0046bc80b4,
  0x801e0b014a3c804805127c00620804eb5002dc8809608037d50018c480580802ff903dddc800608000c109a5c0807261971c002a08020630009d880980801387002518807603878400f808090e900028481f80801835002b6c8178080402504047c802a1b8f280014080060d1774608016080069d036cfc80020801fe7000a10804c080006d080017f0612d901ee081485b00014c810208003c7026968802808017cb0f2ef8815208082150021d4809408004270ae654802039fcec00d6189090001a0807dcb00026c8028083f7c004401f86400100803841000a2c80540808687003f54818612489000200f0910000a5f841c001e180000789d000806e08046f900161c8028080789500030c80320802c2f0bdfb080d2127fdc0022080a6730002b8800e0fa0ac013c08000ad02b884807824f4ec00604af0c400808db4d40064081348100039c806834fb74003017389c00480800a6300c4fc8028,
  0x80163d00262880180800b57022ea8805c04c720000c08024b504c448802a0487f4001e08cd38000608016150037648084cd8d3c0006078a48005415a010000608007451a774c80246948d4005e0801c19000ba08200083034d00046080b41d189801da20fd74002e080002b8177e8800c080120d20775080ba6fe5bc004a69f778005208121210000e48044161e24006004409c00520ce92800e408004c10076b0810e080142100234c806608d2e800080801db3098d58802405b4b00030ae1ab0002801f3800098230bd000c40801d75012408809009d9d0d000018810a080881f0081ec821008003d11d3fec8268934bcc02c053c494000629fe18001e79bc040040081da7d00075c805c047554000c0802ce10170548010086bffb0000fc80724039c8007a082dfad00098c803c06f3440004080033b21a53c800c,
  0x8036f70562e080120de1ec00660806155002eb0804e08007c3005c7c80020800a6f579f10809c08000fb4a06c8801c0805c0b0037e080cc08008bd002c28801e0800c896579b4802a0803f59000828808c080045513daa0804e0c055c01f2080040f02576081fe09b198b00001483b408001bb00e5fc80360800ceb459a1080282cc340000227675401d405591c000a080003d0800065082b01001a30d5ac006608007cf10ea0080280803119031bf0806208006110116e4800a0839485000048802a0808c8900030c802c2a5764002814f0c400063f903000187102200006ad29ec000c01de74002a10000472177b8803608a709f000024802402befc00e41e9b4c03a20933f33000018808c06a070001208c259f00006480cc0875d670000ec801e080351d0384b8805e04310400a20806b75006b5880a2028b0c03722a63f00030080b939001290801208001f7007b0c80025b30780070,
  0x359190006c0801147009f48808a080033b1b1f5c82b4351874003418a6bc01f208099d7001dd0832a0413dc000803299c00360804d8103d7e08010080015dabc480802c080744100026880040800ef90c9ba08092374ecc003056bfcc001c080006715c69c802c080699701058c802802efec004e082d6f700006080f8064730002808001610c1f2080260808dcb0038fc80547c003c001208a05fb00002880300803f3d0004488018033638002a043f3c009408011e71d07b4801a082f6dd00014880540321a002861dcc9400c209dd8cf0000108012084b9a30000dc85d607d680002808029750201f08072080560b003aa4801a080166f0014a880040811e6f000150801e158b440036081610b000498800c3e99100068080080f5a308080520804505000744802c080038f00dec480425c6c000082080028d08c58c805a08004eb014988801e0800617002a6c800e080017508003b30291710028,
  0x7c92780030080729b00bd48803208004b11a2d14809a5ee90000060642cc002a08014b70664e08030320c400020080065500aa00803609673c002e781068008c08543b30000a080165974ec001e0800b5d001ed8807a080807700030480040e2e0c003e080009d080018d05bcc1000a08010030600cc800c080156b001fd48014080038f004474819c080314b02025c8038663dac00fa0800af3004290851e0800049039314801609059cb000018810e08005bf00f9cc800c5ab66400120834f4f000630804208032cb00d4f4806803056c000a62e9c8003808006cd002c98802408014d5000fb080185753c0005208788e10000b48054080238306d79480f60a39f800201138880048b4e458000a08168df000444802c053a2c007c645f24003c080032b0512c480380803f67004cc48036080020b00c98080f008e7271000020803a1c70dc00da08009592baeb881a408001b100f4908010,
  0x432c5800645a10b0004808000e3014b8081f2053ae4024e08003b9d13f00802ac03bec0030080575f002054802a0b49bcd000008800a080a75900063c8018080028704416c800e08006c501eb08800a064ca4000802b4e400049b3f4c00680897d4500004480a2078a28030a6d3c8c02520800b6f03bd60806e0800aa9003bcc800c0800529003c7c803c08148d5000574807c01e6fc001a027b0800282cd2e800083a24280034080a3210018c08024080002f0f2238808c080026505ef6080040800f591482a8806e085b58f00007c80f611f030006c39adf8001e080c55100211480483cebdc001823921c001e3e8300000a08000c106477cc0a402d2140004adbfa4009223ee2800960802717000cf4804008038b700054c81b803a754005804707c057853393c014202068800240a3fb0006e0809ea100122c808e,
  0x7d60ac000e0800737055508801e18b55400160801d8901e4208038d625900004599058005408003a10058808020069640005a08032b7009fc4803c0827ebd000adc800c08004630051ec8058080183b002d3c803608213a3000720802c0801087453db88028080100f0059b8800e01bdcc000c114b2c00360794380156ab262401c60329a0000e181b74001e0803707000568806665552c008a0800a85005278803c6eb0f0004220d47c003c1af74c001007f1ac004408001eb191a9480180800b15026774806408009eb05b25480380807b9b00ee7c85a40800f0b008d3c8030042dec004808018b9001a64809c0e6a6c002a0801421000d20801e0800d2d02754c813e48b358026610fda4004803c4e400368b71a0004c0800b118b8e58805001b86800040c6420000214da340018097a43700001c8042080395b0085488048,
  0x801ae31f5604808205070000620b440c0058080015b08003f10125ad00123368e800c0115788000e08001d3029f3c802208001852667d880ec08000711a5850801c4cf998006c08001b10196e080e45ca22801103c70580004080393d006510801204a214003e08001fd01ded0807808005db14bde0805e13c4040140080157d005414817e0434b80044077620000a080cdf7002c9483860800e9b6e0b4080903723e0001c080f755000468800604cca4000201a518008e6242dc004e080009508002c5025621000e0d56d4003c4f960c00545d33d4016c268bb400305f2a94002a0800139a304888008376018002a05987c00126853d0004813d0c002381918b002b2080427d00065482ac0868dc50000248032080080501961080400804dd7039db0807e080011b295494808a080006d0250e0801a0801b311300e4802a3e6408003a,
  0x800c9d003e4880483dbd78002a08004270079ac80a808086c300de1c80542ee1c400be080002b41d9c081f4080e3390011d8801e08019790223fc800601eaf0001e2869b400160800dff09dde880063012e40036080049d06e43080080800ed500122080640800257010338801404993001425ca93c009e2c53d001180288c001c4abba68035202870400620b2d9000484468c0003c08041bf002428801c0800f293bae70801205d2f40054080146b070164800608002e38b2a98803e080009d08000ad04bc1d001c08003a90800511004c8d001a08016550128f0800416558800140237a00078b55a700100716a9000920807f4300ef74805e080103f0248d08036092dcc016e080011b080015d0efb99017001f498001232927c0016080085d00892880120800cb50027248050077bb4007608ee87d000018807a082308100080c801e202ee8024c0803ba7042ca0816e,
  0x8075f5008d5c802a08016e1171188806408112b1000150800e0801da5012d1c808e0d2528007a080c101009ddc809c0801eef015c9480040a9d46d00000c80fc09198c0134080d2a7005f2c80a808006fb0bf11c82740fb5bc006608002e326700080140806b5f0124a880ee080060d015864825a0994a800a2080653f00052c8078ad3d4400ba2a4660004202c00c00360800bf5009670807808060730028c080420405a40046af7910004e0fbcf400420808023000b7080140802fd1002b7880400801319038208806c080089f052170809e083231500092c8342080007f0375108064087df8004208005a7013944803c086577700008480483772ec00020802d9d0035688028080050b0af6988026080babf00143c801202ef28002408002ef1f2550807c0800199022ff881d6081f1830000748196080486b000ae08018081000f002370802a0835b6d000834800c0810a710009b481c8082b2d10003b48066de0a080008,
  0x277ec006e090c28b000020801c0800eb70021a88002083dcaf00018480640801bef167694800e080089b01c88080b403f4180028030eb8005c08000ef0126b085ac03fa2801200574b800a801c118000c08e76b5000050802808003d721714080300801fe7005ca0800c6b9388001e09cc0c002655b34000c4b24a1800140800151043310804005763000c2080534b000484809408000890fa08c803602ef98001e0c4854000e20222000340800c5f1a6aa8800c08013f900246080240803acd001818810a080005308001f3298035000607c4480052142e84001208001070800313054151005a455de406de08004454cc8008014080d0e70001788018080629f0023d8802a0801997005dc4809408008f500a2b4803e080a5c5000c7080dc08033f107c458804401fc30000a0800f4f048da4803808047cb000c648046490aa0005c0800a75021f9880180e7b4800187d366800ae,
  0x55f1dc01269e433001dc0800287010708829e0816ab100015c80080801279004994803c0804337005644801c08016e10120fc80180802cb30168cc81200868ae90001148008647c74003608001072dc770800408072cb0002888020082cad7000a78806c080519700049081ec0806f8301d5d88034080002508001f75b317100aa38dd3400c4080f35f0004d480d20800fbb059670806e08001514b1814800a02916000240800397025068801a07583c001608b813f000018804e0800d3f00981c801e0801ab9004560801808f57a9000030803808008150097408046080250700a014809808001e70f88c480b20804c730010e082c60657d40054080017f06235c802402c894005e08030590016988018080011b1a78888066297e9400a20802ea50021d880f604500c002a08009fd021e588048080632f000498800608003e50228b4805406c90c006055d52c0050081522d0020b480d6a7deb80006080cdf10003b480fe080e3630009d080ca,
  0x80009d02697080f80418c00018075190014a01a954012c08037c90007248036b761b8002e9d03ec00060800c9519e8d0802c082d55d0000e8802e52b9e400660800a670569d0802acdb9cc0024d1397c00fe10000e53dcf2880941b3330006c484e7800a22a6c9c007e0de588002c08005030063e0807008000a303b1c080120803d030211a480120804c0d00331880500808021001798806c0802e0d0ac90080040800e170fb1d8848e7e8d8c0246451c30000c0350d8000c2317a0000608060370226dc805e0810963002748803c080022383f3a0805001a440004e08005abb14d54811a08000495b931080b40848f8009a35c0c40018b2766400240807be90002f480180806f7d0005ac8066080008908000bfc6c06100720801669002334806601fd10012c0800251080055d00b65900da08007d30073ac80184cfed4001c02448c004a0aaed9d0000088046,
  0x2e248008c08037ab0059b082aa080103d064554814a0800bcb0019088008ccb668000408006d300c9308044081ef8b0004288030080007127198880223c681c0014423094001e08045130031c0802e08a902d00003c8018032844003602137800a422d600001c94351801b808003d706ccc882b6085fe3f0000548080080c97d00034480120804e8b02f2d88046211f74002a03c9a800080800fa3008f48800403b490000e17ce540070080856d000c6c806e2c9a9800187a34680064080001708000e5165001004a3a573400d21f51b80114080074b0175a081da0801d7d00097c815608006795b07c0800a06327c003611cac000aa0bc83c009a08000df036978801e36ff3c0042205428001e080719500e8a480064e4530004a3eaa7c000a0571680036080de97003fcc8014080e56700070480400800065030c0c8152080061f0039d08250,
  0xc3a0f8003834cac800062e97fc003a080004708edb880ec717170002808010bb1cc800802a6148ec002a3a7d780038080c0bb000308801e0802be702a22c80105b0dac00120800de500e688806c06e550006e08f9e59000064803c0800ffb04a54c803463cfb4001a023720005e0801eef0147548114ab114c0108395a9c037208014b70895c881269179dc00b608048f70025308030097390000ccb32e8003a0806a2b000324809608001150678d88002080003d157174801c06c984003e0841495000140804014c3400132080043f009c5480080801a030a040c802a09240ff000028801607c674009c4d822400320804723002ed080186cf4000066081267d0032a480a008a3b1d0000248006080059f00ddb8801408012fd01edc080360df31c006c05c9d4033a10ea08002c0a9810004c3e920800e608051e30011fc8232,
  0x80012506ba1c80344d7b94009e024928000c0434f0001608041f3036324803815e79400040807a7d016c5c80385ac1340094adf36400b60801145003548807c08001910800529020551010e0801f9701c56c80180800305008ab4801a085cce100007080120bfee400060800647003500801603b9ac0068541cac002407f724004e1a33e0004c080004309e0b8802c085d0950000d08060082204f000790807c08010e700196880424e4fd400440826ab90000f480880858b07000204802a0804e3502a198800c0f80100008096be000480807415003e908070081bef3000150800e083696500021480481bbb4c00124cb8e0009002ab800006040c9c005e080116f0033488170311bb8050a08021b305a1cc828e080092f0c1da8802e08003592b587c802a08000e9a7a1688026031984000a06b8c80018086e1df00004880686f5e48001e08222a700032c8022,
  0x8488c900004880562475dc000ac66d38002608000d3080058f014505006a0800347142a2880e008003ad1619c880340f80a0002c01d908000c0778d0003630ea7400100802921013434802c081b98f001b4c802410f414001c080d4950008c4800603504000143241e80004571f50001ec5d444001808afea300009c80120803a2700ff00800e12ead4026208000c502f2e0821602a45c00142c70d400700808c8f000a8c802c07df9c00042c502c000e08029d70841f0806c0800ffd00278882ce6317f4017c71330c006a8afdb0000e71f4ec00220800a6f459c9080ec0229d8006a0f2d9c00080804b0b00037c8006080480b001af88018080b8af000188801254ccac002a06f3e000161b38c4001203ab3000200807db70003b08028080011b12a0808270990ba002a037776000a2084755500027c8008,
  0x80080f00bf04805c1a270c0006139460005a0beb6c1000004800601a5a000f6022f240046a391e8002608005d14314dc8084080041b124b5c8078750314002aba6a100082080055700351c80c6080019901c5c08138081ae31000090802a069c0c002c0810399000c6480040801fff05358c801a0813627000f888006080cd09005be480d208070ab000998811830b6e80086080142102a2bc80340d07dc01d43c4b9c029a08045d9000d6880c682ad3c024608454970004e080140800cfb0c92d8800608108cd00010480362cbe800024080387d0013d880227ff3ec010a0f33e000367549f4003002f4140012080a3ff000730803a0209c40014080fbf3001b2c800c0800b9b03e29c8028080006b080065304af4d008c0806f3d00238c8058040794002c05c5ac002e074a300038080015101ba0080ea080085f88753c819c08002bd005ba480b60801b6b0019a881f0,
  0x8099f10031b0803e080079f072df480581eb784000c1ea38c000608038b7000660801e0800481052284803c050e44003c0580a4013208005a7002910809e03017c001c1c857c002a5572f800200800e6b0664a88060080044301fb0881cc083ac5d0000f080fe421c540424515b1400420800425090ee8802008010af1510d880ac021ab000080817a7d000100802a0801b7f1efaf48058080044300788480386d0ec4000a087bbdb00019880020800cb9059614812c20e57c00ae081cd29000440810c2dc4080060080a6f7000df8801408456e3000040809a09d23c008c0834d650005848028080085d00215480320870f93000040807008029bf0341a0802c01b668002213155c0048a6a99403d80800d3f02b29c801e080015b13f42880026861f40082080003d08000490b34c100620800c11003a9480362fa3b000e208006cd2bd7248110082d5c001e0520300046,
  0x37834007c080a39f00018c80060800641035e80808604558402b2080530023408009ef0196e88022b50044006c1dee6c00a8199be4005c080014b00e1dc803430725400060851d0d0001b08024170ce8005a0800101080076d010b9d001208019c7005bb080143fe258025e0804627013aa481c2c44ae8002202b6bc00a2081b5e7000300801e0800b11007f5c8006be1bf8004ab2011400120810bb3000400800a0803ee1000c9c801e080011508004a302f371000ccbd5e800f6080a5d300029480120800ce30e590880062a773400300266dc002a0805d0b0003d88006080357b003e94801e08000470679808014519668008212933c004a0803d7300d940802e1ad3e400cc08001850109ec8062168c68029aa370240234081c7630019c4800c080352d002bdc807e08003f1082168805a08021f1001e6480945bce9c000c080110501aff48012080120d01c1408048,
  0x273ee0005e0801675004c8c80060800fad022b78801e0e388c005a089186500007880080800fd9031dc8807c083728b0003608030080001f08000651644010048083a1870003308024225fa8003e0955cd7000014807658bfc0001a0bcef4000606ba80000a08001330e937c803c0800acf0044ac81e802c23c009a280000308000b5ae48b10012083926900038480080c8194000613de1000c45abec8002a08001b10266ac80021bb050005a1bf5fc008a01edd8000a0802e1900f93c8494c29abc0012080ba6500062882a408084a900252080020dcd84001c155034000c021c3c003008d2ac700002480900c513c0050036c4400ba0800335012dd8800a0800c73003bdc802a05613000c0081f745000330800208011270f310c804c039e7c00ae0803a6700046880120800e6b091b3c801a08004cd0032c080520806b89000294802c08001af00bce4805408ab64100001c800c,
  0x80e07b003084802a09e8081000018806c2dce4000500800259a47860806419d958025208183bb0001ec81f208000c790c0f083000869b3f0000f080440800bcb070a488018080045505ef28808208005ab11b8fc802a080038f787140800608009a301110c8032028550008a067bd4007008003fb026bec80322f6bd80012080281300226c813c085557f00009c8026080016f018f70803c083e7d9000598800c08016eb018980800a20a084009032da44000c080044fd8e3ac80b608019fd133b6882580806fd30003088226081f3b10018e48056080017508002dd0448a1028e0626e4008403c1fc000608bd300046080092b01011c802c043a0c003a080127d0ff468800c0742800018047010002a0a92cc00e40c47c4003e0813391000cf8812c0803bc3001720804e0bda1c00460653e8000cbb6020002a095c92500000c80240801fa500093c84a0026c2c00060802f75002408800c,
  0x8014cb000d0c80360801b37000958801c0d7c70001e08015cd019d04804808023090129fc80c20804b8500502081321898fc014e3ef2e00050041ec000180800eb9003df08012b3333c00160912c0001e0416ac000c3f60b40038354d6400160800445465cf080f0080047f004d7080120c33840008067cc40046242af0002a08002810516e4800255cf1801065f199c002617be80007e082fe400a24e5fc001180c2d30000c0800fe906a938803c080038b02358081a6080074b0025b4819e01b39804ec09ba97300002080b801a5500006030f9c002408000b3363bf4803c6d5144001e066588003008000ef08002c507d7d900202d78380036465df400060b4e900028176dc000080813c970000d08052080010109af44806c26687400320802ce3019670806c0800c8905313880220801b9d090a8c8024,
  0x6cc42802f40806ef9009d908004c089e8000209267ab0000148070081116700162c80020806887000380801008000bf0f32a0804a0800b930f90d480420c5648005216f70400120800b7b0142808048080043f003ff0808cc4dc980070080062f022d888054055c50005a0800e35004f8c80cc3610d400ba09d770002a080bd8f005f64800e0819bdd0003a0801001c200003603f654002c08009a9258c1480ca088f6800d4080062b0b2a00808a08054b3001a2c810608039b3050e2082ae080034703ffdc831602521800200800409014ac88064055f500080259a50007023b590003e0814b870028ac80340803029072b1c8008080294700340c80c60bfef0001e69d80400040234e40006080013900f5a08012080184902706c802c08001b10bffec80a81fd3440012066fb0003c080247d04fa78804608001d30800373035f650006082e48f0004e08632021d5400b4,
  0x2213b8003808cbd29000028806c08032b30058608018065830000a022dc400746143cc0004080004f0800277032635002a10000bf417d38808cb60000001008058d301572080020cd682b000004801e0815247003320808a080044f0120ac80341318bc0170045934003008257b30009d480160800ed103e148803e080aa7100034c8094080ba53001af480026c2a7000060802e2507de54803c23f5cc0658080042d3971c4818809c41c006438844c007e048eb8003008005e70dcea8802a1ca6c4000203a970000c6d9198004e1ff5bc000c0803d9d007994800a0934500044080bfa1001cb8802a0b8f54001c087164b0000e48006693990001e080060d1626e4802408003cb025b9c80b4286c8c0078086f91f0001bc8018529fec0042057b4000782615d00056177f64003413028400ec0800c9d00d52c81860538e803c0,
  0x83e4110001e48018080fb470007fc803a08001c902a03080660a5aa7700000c80f2205b40000a1597740440080139d20d57484600800dff0b39c480240fc474000208021c70cd820804e080227f12a24c8006080019912bf48801c0800a31271740810a29f33c00643a92fc000201d7e0001e0f68740030080316d00928c80100824d6d00008480060800281015d3880020803b5f00b50c80e4024a04001608002bd01dca0801e080015b0206948038086cdc30000d480428d9e30002e024d74006c07122c00eaa1ee78001e080065b00bab4800c080029308004eb00b85d006803b15c004ca96b24007482823c019c49f29c0336662b200456301dac0038c66c2c00360e4ff8000a2000007c2a3b480063d0518000c08011e723d36080320800b1b0127f4800c0813f550002b4803a08009c7b67d5080200214900024080dac3000898802a0565c40016,
  0x2d64c0040080f3d1000174800808001c14e88c480360800a850046b8802204938c004808038350138e480120800071028530804a080341906772c80600c0e2e90000048028080036d2bb5dc80140211cc002e0801480008080d0810002d8801221c4c4004e08001d30800359029be9004808000a70800283036129003005c138007c081e83f00045080ecacf8f8013275bb0c035a95c3c0022e6122cc004608a318007808045ad00acf880081f6c28000c19d84000282652f0023c2a37780066080092f001d14801c08001a5032c4c803c0828c7f0003e4802a0800e7100b0588024080025f0b3a608026ae504400e2034050001203c96c004e080008b08002a503057100309f0990000208049df002774800a0800053daef08800c0800e9b02400080a80801093006630800c08000e5204a38801404f55000340801fe707b1988006045c54003002b17c008408040db0093e48080,
  0x23f8400240804f0701720480043ae5640056080009508000a70b66d9013c80c370000e113e0c002201dfd00020063b50004808a052b000080801208000ad0baf7c80040821bff0001d48180080118d01c3bc82520893e5d00003080500d691000702763f003842b690801b2080043f003cac80240801acf043394805408f36c00465db208000c1392f000322d71fc000c02144c009415f2ac006801c15c00120804a45012b4880968a7c3c001e580f900006121b1c0034080064104e44480140802ce9000e9c802884680400e60800d211da71880180b49f800a009cbb3b000018803204447c006408002510503f4808c1fa9e4012c08020ed0145f4804008048e50167f4811403ce6403f00b5a4c0332080094d0c8c80804018540000420800e6b2b6ac480140806ee30005148016020fe80014cb4100007e,
  0x57700006c0808143003ae88078080102b001298800408000612bbd508276080016f028ddc845008016db2107ec8018080107300681c8020081eba70000748012cf9f1000120801af3000b2c80480414940016080114700a110806c091e28f00001880f20c2aa4001c2f35a4022206ed1800680800dfd009008801208c1b5f00001480360800de713a318806c9beac0002a025484001820f17c006a080007108000e503a339006c030c3000e408001910137b882de0b8242f00000480240800cb508690c80120c7d60004205b594000408581cb000324801e0803e8700271880b406f57000d808016e1001d40801208043cf001a94802608003f10046f0803c0800dbd0088b88030080582d017a0880520385a402fa3563a000fca117f800da0801ead00449c80fac43bc0007e0d52040032083515f0003e080664e811c0004080134300a16480f809fcdc01361a3f700146,
  0x48a7000541b57c80048095e471000028800c0d1e40004c50ca1801f408024dd069040801e0801c27002dc480b8080109301dbbc800608016090017b880e007dff80240a0425800100801efd000eb8802605497c02a6124a300036081987100031c8040080003d062e74807e0b5a2800ba0401640012036450007e288c24001a19b5e00004080233300f3d880380861c0700002880dc08077b300dc508080059ed0014e080065569b5bc82764342f800200805713002b58806c080116f0195d080120800de502065c802208000f1039f1880a8080015102ce08800204d1a4015a0b2b6000c0aeab6000200800fd1199ae081aa080493d00044c803c086dc1f0001cc8004081bec90009fc800609c900002008004a9049b40801202dc940004080158f01a6f4809c08000f111d834802008001df080021d01289d008808007091215548050088b46300002c80241d4d640012,
  0x480be8001e08006cd0024cc80264dafa0000435c3b8001a9139fc0004063abc005a0807705017ce8809c0806db70014d0802408001e701927880060811c0f00074480481b40ec002032450c004c08000e3080041b0233ad004817ccc40038478b7c00520813a3f0002d0803c300d68003c080079d07aee0802a0802d070309cc80023d1c1800d0080101f089ce880080811f2d000de8809015c60800d20800ac128a0a480ea0803091004040807c25e7c8003c037dd00002020f8c00941243d40008271c9400701b8574005c19fd24002409da8630000148694080217d019224806c0800293021474803e08001f71d35d880a002e2d800600804e19036858802a094ac40032081e425000580802e9c6d5c001e075c48002a080011b01eb7c8012080108502caf08036080143b0195248024080076d0b3a3c801e08000b3080026b018481001e752f94001a,
  0x84411d000474802002044c005a21b980001e2e1584002a08eb58500007080040800359122aa8800e93a8740006080070908984080241454c8004e0800fd90121cc802a0801669000bc8800605f17c005e4242c0001808001cf00e490807808008a50022e080b0080013308f3c0818008000bf080017f14ccc100240800a7b0022b8814a082124d00023c8036abae08011e0804e53001aac851e0808215003c80807c08017410eb12880243f2ac00024080004308003f106367900848cccd00012349be40026081415b0014808004369198003e085339900011c803611af5000481af9000028080016f00ed30802c376988004011dc1800600826a0100013880a80923a6900004881043a33400246085bc210001dc80b40f53e4004008008f9004d04803e08007570337708082080002f348a14801242dff800e00800b8909b2e8844a081237f0001cc809a080006104c26080560801c1901a02c8046,
  0x44de7c007a0627a0001e0829e990009ec806408009350032dc8054080009708004090237550074080220900436c802a0808b09001088806c0800fad00532080040c93a800c60803bb9032ff4807e081a81b00057080b014b990009c0809f37001388800c0bd9a0000608038c501d92480a007404c02280801fff0008ac846e0800dbd51c97880ae0800d011c16048038310ef4004008000e58fc9ac803e08000df5ecd6080040806f1100cc18801408325610008b0804244a0ac008e18ea30000801e50000a008006a307a1c080320801115004fc4809a5c4bb8002c04ca50000c0800b6500be288054661330006008000530800119035a7100700695d000480810d350001208092049304006c099cce500001c80f0081208b000644862e03eb9800120e1edc0054dd4e94007e27eee00084080091d02b9f88126dd714400d2394de8006008000e501f6f8800808001070183988052,
  0x8001cd2538a880120289ec000e08002cf012518805808c1123000048803c751740000811d910001c049f68001e672c5400f212e78800220799ec0042080011b0807f080681087c00024069cf800043d3e90006e0800e21104ddc804204fe7001a4080041900377884c80801f0f001418801002f32800b629ceb401920c0de8005a099c5c000a080037301adc0801a0801c13016bac80340801a93015924802a0fdad0000e11c87c00220d05300048080422f0004e0803605e14c0024c9a58400060802ea50014a080200809a4b00026080060806065020eac82621c8c3000b66a08c40046085c9e9000078819e0dc0740378080130701abec81c44b236c000408006650193448050b7d8ac000a244ae8010411e120000c12b678000c059e30000a08057ef00618c801a02a368000a,
  0x8001d32c6138802208019ab001d048030080448f027024804e08022b70026288006080359b004b84806883d0bc008e0803d33007ad080a866bb2000b0080009d03cd00801008178d5001860801e7edd1c00260ced0800ba33985401440835a0100011c802e08072b301380081dc0bee8800340801b310011a0801a08076f1006ae480c408033b900138c80e60803607000b0882a408000ef013470817c01b0f800dc0869e410001e08008041db00028080191b120600800c0801ebb0034088048bdd0680032388e94004659c088000c0e6d90000e0872240006080040900dca8809a092a7fb000024811402247c00c2bdd4f8000a02a144005c5480bc004808006f700be8481240803afd008acc8242080062f10a56084f602fd8400140806a4b000afc805a080904f001b98806a08001bb484b54801408b2eef00005c801656c7f0004e2fd00c002a08009c7cfd8c0800c,
  0x807fc9005a348028098f17f0000248032060e20004c08183250000d8804208003a9948a14801e0801459000b58807808420ad0002888042086d09100003c8026080026504e0c880d20800185a7572c8286081f55b0001388350437ac8012a080048107ef5481c208003c70d782080a42a2098005e058af400248be2ac00180800a8500d644800e0801c81010cd880640800aed0075008026049da400520859bf3000030800808000d3080011b012201003408186790001f88026c80924001208002f904ba58802a0dac8c016c30c624019a080040f04074880061a88440018a486c4003c06ef9c0024330824050a09deb8024608574850001dc8030a5526c0016080000d168720c03c09dddc9000018801e08010b100573c803806940400460800b4701875080143540680004080006d025a40801e3879b400140a123c006a08016ed0052c8801876b108000c0456c0002c,
  0x9bcd2d000018801e59a864000c080103d00549c8018887874006802cc9c001608000fb0800233037fc9006618114c0026080032b9d9ea0809a080076d0cd23c845c0800371080082100515500320800ef900389080227518e400140808ed3000e3c802e08007139a39688054082d34100006080ce0800709141734801208314f5000160800408031c3002f8880140806a870003d08024d48dc800420806b89005c8480fa0850b49000390831a0803379033ba48004080051b00683480500800223196214800a080003b069c00c04e1e71ac001e874218003c08308f30000f0812208032cb01ad7482e60acfe0005c080a7290090288004b503e000501379c0001808010930b8870805a081b34f0001b480425c385801800ce588004e08086cf01025c803c260b24002a1e7db0001e03b554001006e72400541f0e84002a378dc8000e7432340016080008b17a930801208057c5017184802c,
  0x26324000c080416b01f6c48006080337f000a00800472142800e4084c92700003081b8080034708005ad00854101a2080c3470001a480f2383ae80006080815f00428c800a0aea98001a0800257068d348036080443f0022a8800408014a1028dd080240802a83034758805a080e383000114816408147d100013c800608002e74ae700801c08000610800083027c79001e05e71c008c16de6c01321f9d3001981aeb20019c09232e700004880240800067337b6080660800cf71240a480660a74d8002609dcac002a080080f0f3ec8804c941010001e65cafc0200491d5c00eebc96e8003008056890169f8800279cffc001c08009fd00255c80140800a619a62ac80ba0800b93004540806008000a7080017f021e810058052590000cbb5af8008a08025d902562c8018080edfb0004a4802608003a1009358800a0b44740140080002f08000f108f85541a208006b95b9bf0800208001990182a480c61d0fc00064,
  0x90ae8002408001070272308040080103f0017d080120800665073dac8020080143300b3b4801c1679ac002608036af00044882b80801a23002848864e0f8e6400220800833cce268803c07c1400030082d7bb0001e0803e08024bb00491c80c008000b5d5083c801208003e500e0c080101cb2a0003612c84c005c03eb540060081c5830013c4805e0a51800012b72f7c0012080ae4d001d88800c06b520001201c494001e3c21c0000212133400946c04bc00721f0050004e0803f3d00075c80e6027d48001e0800427009c9480fc0801fe70a9cdc803a08005bf3fe6a080320812ea700075482f802325c005608005a70a0ea080dcd9a62800cc08002bd0192908210080032900d6b0802aac8e1c01380889440144080090700633c800209f6a000180935cc1000010801808a9b47000080800c08075f5000d48801e09748c00760800c0b0c2340800e,
  0x8059e3000a1480960804613000c30806606bff40006080016f014e9880020808b930026d4807c10e864004e080013308005d50115e1001a03bb4c007e03667001daa83e8401b4ab53640072080a39700033080360803ebf00054c80f808153c5001cfc80dc080ef7100576c8066080b5000262653040004080113902c124805408004a912ffcc800e05171800480802b33002e48802e35ada400300806b950160d4801e080081502c370805603c6bc00a63c9d08009e03591402620800e3b0e8758824e244804028008082d50004d480180801e4f0a4b7480140549ec001008000350a728c80660800d4f0029b8803e080007f0540dc808e08027170a14c0822e0815d1b00045c8038443c44002405fa74001008006f10082148036681ea0003217a44c0028080723b0002648026081460000c297d8800100800e1d010ba8805a0803173003e1c800e0708680030,
  0x1389440018081f499000c648024080103900a4d480840806b39015004802a08001b1027b8080a0215c40003e04c8f400465453e80026081b6a300040c803407dacc0078089cf400329ce5d0002e967e54012208074fb001310803a083dbf100024c801408095e30077e4804c2e545c00bc0873f450000a481c0081c091000384807a086d92700007080420802987016b14801e0800095077ff0802a1cc76c008208b775d00007880260800239b107cc80522054b8003230cd0c002208070ff0153c0804e08622210001148014081c47d001064801e3d27c000101931a0003c0800133080025f029d7900140835e7500010080a00800397242dc0806e222d3c01180823dcb0000fc814c0804b85036e84802202a79802b214b3a4018e0271a8022201bc7c01800808f4500045480060800061080007f0354290004080002b0bd0008056081e4eb0000ac804824386c00409516b40024,
  0xc07a0004608009fd0022bc8026065b780076cdb93c00da0848f5f0000b880fa080015bd13cac8036cddb980050080e0530069f8816e0c61cc016c02523c01340801b2f008fd48292080007f08003d70488e90036085d9230000e480120800bf5002d78806c32a600006002c7c0007e080044f0500dc80683d793c00040800f4d009684800c080121d00c51c804471350c00180804a57000784804e08004b100820080b2080bb690037bc80fe10e160012c0b58b800420805803000f2c80345868e4003c08005a7b165ac808408035710005ac8006765450019e2c019c00320812dcf00349080780c3740014808000f1037f50808c08031190471f8804e0a78ac0004082ce4500006c805a08016b50234c0837285413c002c617744006a0f42f0000e08017d5001724805e080020931996880504501b80082132a8c0062080241903d13080485ff9e00006,
  0x80179b03bc58800c080142f002760800c046e18000208013430037ac8018310174000607a40800244c310000a808027a7009ef0818a35cf1c00b01e4c8404780421ec00080814a47000244816c6d565400aa080085f00ab7080820800b9b02966480560808ad1001720802a082988b000b3c801608024c5003ea0803203d0e40078559ab4000a6d2c780042027f9c00a202d5d0006e08039a1000a1c810c080006d738e1c8054080008b080013704652500140800c6101d91480220800be15e2fd880020801e95000fdc80220800d030380a0804e0800e1d001fd4801e0802135011bc880aa0800bb7001a7485f80890d4f00003c804e08002a5080064d00925900140802bf306e480800a0803263017394802a0808153007b48803608000a32bc5cc80120d58880002080df67002c3c8024080260f0d19fc801e080138b20080080180803a6d035d508024138b98000a0245f4014001fd24008a0708e00060,
  0x2d5f40096080569b0068d0809608021c7000c3c81020800f4708c82085f0080b807000280800c01ab18000a59c55c0008081d3db00094c80ae30101800120610b400581000013724c8c803e080109d010438802e080035b01f35c8006084b70f00039080a40809b8d0045b8804c0801d7d0008d0803609a9eed00000c800208025e10019a080be08001370486fc800c0800871009924803002df3c0032061198001201e3c4001008010e7001b548008142c0c0016080803f002b08808608008db00370c804608002dd06831080a20800af30030fc8104080d27f000dac80360802e330006e8802229a6fc00500367640054065a4c002e080149907a5b085d84d282000a8052cd000e4a03778000c080eb9d0025f080880ef0a000181901d00006080012501d364800c08014bd0a5ce4808a097c125000018812ea2afe4004602d0f00030933030003608003fd00caec8006,
  0x35a240006082ca49000090800608007e102ad148018031cd4001802859c005c095704006c08012df00577c8264d8a9640034080092f00d8b480120804ec100b9a0804401eaa800287d1be8000c16a8500020049330003431d47800260804409053b6c80341be814003805576c00b80803cc700d46480422000007307410800e0804a4500032c800403809400840e0fc4005a08010f30011d0800c08942770000a8843a557a7403fa050f70000208051a10100dc801808575150000d4803cc2425c00180831d770000f480640803e090213e480060801efd000c60803e9d82e400ccb15f14001808ca3400160897efd0000f0806c080b107003c1880420426fc00087979cc00420805a29007b808078080098f0cd9908028082f9ed0006c0800e08021970008ec802808003ad013cd480120800089043ad081687a03a000260c7604016c,
  0x5e26fc001a082c03f000cb0802e0805fc5013adc8008a30744002a08550930000d0802e0a1e14008a0303c000720800167080023b00b67d00ba080049d003e8881761d96bc018c56da54014e7b62e8006c0801079203910848c01c6980024083f8f30000f0804a042b9c007e080092f42c980801ed7d32c000a0800be90e50b0800c036f48008c0802867001f00803c097fd800340802239001020804a080215b004dfc801e4308b0003408000ad08000df09481900020800a3100c17c806411ed94002ad587d80018024cd8003608001a510cb8480141549e4000a080033d0e26b080a808121570009608068080187d039a908118080188f000a2081046c972800c6174a240678080123100d8bc801001d1cc00900243b4000e04bd40001c080dc510002588002245ac4002e080042d029bc8801e0812a0100060c80060800167c94da0804a08160090011d48028,
  0x801145005d24804a08007f70984a080d2080ebab0001e4807c01f23c00aa0c90500078023e0000480800a491d9bd0801008023bf002a30805a04c284003007eb34006e29b5a0006408123eb000138863c08010bb0d5ae0804408354130002d8803a08002d7017c64800c3ce2440006081dc9b0009008038080eb070003b08024088a34900011880dc08000e54159b080300523b0001e04fee400140801997003dc4802a01b3c80046080006115d0ec8012083f44f0001f88114082a983000060802c080266900645880240829611000200801208016c30014d4802e0807bef000a80802a0800137016ddc800e7b757000d80801df508c5a0841a08ff167000014835a4884c800c00803263006f6880300c0cf800360806b27003e5c801c024fcc002a08000ef080016f020be100120808df50001a48018100cec00620822dc30004188076080134302a68480900800083041ae480120800107174a388014080119b0549b08046,
  0x8775bd00006c80c83d78fc002208001f709a3688018079938002a0a398c001a080004f080013906dc9100d606c4a400446a3d74004e35d5e000be2f810400180800f295205b4805076a1940102080f763004090801008001150800305010711018002aa5002fa080026b0a8aec806c090c6c0020080055123183c802e0821bc500007880bc222bf0000c4e9058004007d568004404d0f000121b65fc005e08033d304adf0810a0803275045fc480520802e070057488140193ad8006408018430042f0801a12ad0c0084999a6c007c080a91300042c82c601e8f0003008002930d14b0800612e2fc008208004eb4972e0817613daa40184080062b07c434802602bae0001e0d28ec00963e9dc8002808395390000d8800205ad0c000c0802195088d8c806008032f3003adc801022f92c000608003d70364208018080d6af000150801e,
  0xc788800063444a4003a081dbfd000768805c08006a31ca24080902736a0005e0a5b1c00f63f4f68016811dd3800200801459071f4880360801a17005b3480a6087a8130000f080ea0202bc00ec080aee30085348136080009d5d9a0881b8081b3d90000c8823e2154b4000608032ed001fe0806ca67ad80038080026b006e08801c1d316000381bd9f0000c080094d002558803c07ec20001208002f5006ea4805a0e1058001008007d3003528828a1ce7b40078080008b112f64802208002a100ace0805a145f2c003c080089b002ff4803207ab90004608080d7000b9481c4080202902eff480700806857021a74801408009fdaae9b4802408018df0704ec80040800fb5246114801a3130f0004003987000080806283000be080360c1e877000004803608077b3000818808e078384006ec2b69004a4058d48005219bd74001e1bffa80036,
  0x8001eb02f0a0802608004eb0b242c801284fa30000a4d3e740002080141b0065988024080856f00035080540810c5b000d28800a080098500528c8012784470003c1c3608001408001cf290db080120d3ccc005a1743f80282164644005a08043bd006e00800a056c34006608047cb00a3e080f259110c006a06e118005408095bd002340800e029f9c000608077cf0029d880b808004250180a8801407280001720801079021744803c0802a6505ca2483a2080a5fb002a60807408010690cd748800a080181d0cbdfc802608013d90041488042093c79b000034801608042050332e8800e08078ad000734803008020630498d48030517a8400641f0a040168080061100daac8248375b14007213978000044f8e28006e0801b6b0ced1c806030692c001e08bfe1f000020807c106f38007a083e0a700010c811e08002e700d098800c080076102592080561b4b64001e,
  0x83dccd00005c80e21e13c800141e3860005e08020270054b4818c27fef401c4251b9c001c08008e9cc681c80fc0cd5b400720232b0004404379800d2080327b00401c808208022750579c083780800067034ad0800804d540001e599f6c00161f51f800301d7198003208025bd02e5648054265f64001e46dbf0003a08007c3003cb4801208005659848288098080b9630012e880365dbf2c00d8080122b001b1c807808005db0048bc84240f0654000208001bb080025700adf100280800c07002ac080200839c61000380804655af7c007e080089b292818802608359cf00004c80040804e1700c7d480960800125080026508bc09003c080006703db008240080378d07a280800e18e5c40058205b0c0078081affb0004ec8014080946700efec800c0809fc7000734801c08363250003fc8008080146b0095b480820a279801be06e8b4050801c914001e08995810000908048,
  0x80003b5a16808086080a7b9009b6c801008007cd02cc048012a044f0011408110830004f8823a6ba264003809b63e9000014802a08003b3af3130802a0b5ae4001e28cdc00010080006d0d38608002080c5a10024bc812414ab4c002408022a30977ac80180ae2ac001801b6cc017401a4b4017007f394005408032d100450480a02d1404004408001c90387ac81749e773401500804d6b01eed483344c4b4400a2080acbd004ec0801812ed300042080125f13905c8014081012700222480040800c2f001cec800e118e40000a08002a51d0964805c08008bf004a9c816608008dd013ba880d4080006738d38080ea0802203000d2480460871f3f000060805408071db000d38803808020ab009c58800403a500000c08001cf07f5a8810e022efc003e0807dbd000d10805a02a35c001c080263f078744800c08084a90005948038080033d0535648054080399100e7c4805a032080005a,
  0x6cc6800ac08006a14c3b0080c2c298fc00240817e8b00049c801204a4d000de08001af109bf4800a7fb84000480810c1f000270801a080074b37da2c816e081e5b3000da0829e09ca0c300000c80180800e8707c554802408037df00078c809c0800dcd01854c80324a83f001b60800d4f12c25481a80b76fc003e04d7b8003a080169f00360c80a2507960001a3a00ac005208000fb080061f0129790044080038f0fdc00802a26e13c0010084592900015c804233982800060800b1b00e7cc80020803b230003f8805a08007db75e1148078083a340012080006d2e21108076095c1c007203f72001a6080102500979480d608013492ab26880e00aad08001008000c501a7d880020771dc002208004275fc640806208000a70a5bd481cc10000651d52fc81c21abfe000980a37f5900001080eaca5fc4002a080205100c3c88154737ee00044138ae800a60800611002eec8006,
  0x4fe8c002e080dcc700054080064d1a74000608005c93d92a8800208010e700104c809c080d39300442c80180804847012374806a0893b8000e12ed1c004e0800ffd29fb30802a08004c75b8784809607ddb000a208028db00524c80b203142801342c9f20012434dbc800b0b2047800660697e4001c0800be900165c81640bf821500000483fc06880401023a9a90002a08002230092fc8006080215f069550802808000a7080018d2bcc81003c19b978000c027b70000c1528c8000605cf9400123f7458003221cc8c001028d9f4001a08002ef007850800413fe7800960ababc003c01dd9c00140815f0b001f848262092938900001880ec08001c101c48080041c4958006e08385a30000ac801e08002f5d43da08036080314300e5dc81da080a597003c40810c080003d36ba78804809cd9800420800c07001ac4807211ea1000ec,
  0x300f800960808bff000674801e44a790001008003fd057e7080f004a37000c208b6540010cfbfdc00080c383c0030ce3a4c0018666b5c007c024f9c001e083efe7000108804825cb7800500800d1f14273881cc689bb0035608017cb07b9ec816c080107b0019d481e008006a10067a48078b6ca0c0038080275f003f14801c26d99c0012080011b0800655020671002602297c004203fa000018080332f0047b08010621e1000ea080137b01fa4c800e059cc0003c0771980076080565d0007bc801e01a9a000d408007b50765b8803c0802eb7007c00800c06a628007c023d9000aa02243c003608007f7025b5080a00801d6900e67080bc08003d1003db880300807cdb0102f88160857988003c4a89e003c0897ba000b4080010108ed2880260803cc7002b9480be0990300018080427d012000801a027b5c0018,
  0x80dc75004c20808054bf200010645480003808006790713f08018036be00066807f64003a75c120005c085c780082080013950ed9480320808ad7000c80803c06b5a800ea08003e5017ec4803001ef4c019008017d50210e482be58b978000e0808861001e4c802841cf4c000c080cd93000564800808001a3080022d015cc5007068496c000264a6c0000c083e875000098801808014e7009958805208000b302835c822a32fd8000b209e844016e0800101109ec080840800ce3668118803205134c001e080dd0f001ec8801604c59c000c082112d0007a4805408086e9000e94801409679b900002c8006080047f005a088058080092f23c3588062080008b0f5b7c800c080c1e10003a4804c08024cb0295ec802c082457d000254804208063e9002948800c080a6c1006d60801e080c6590028b48304081f18d000714834a089be750000588058081497d002208802a15a6a4001208012412a41a08074,
  0x800f310090d88054064da0004e0800cf184eae4802006e71400b20800e5d01b660801a080393d0004fc812408025cf0229d4836808039bf067c34802e0800a6713ca888068080b1b900014883b436a8800120080a6d50001c0807001b120001808006d907e0f080240800ae700b928806c0801b23025d10802cd8bbb800160800d1321d6a48078081bce30019d4804e080a65d000900803c08b247d00001880261ce7240030080606b002cb4800a080831b000b28806e04d714000c0843b310001f4804e4432d8000a0bd24c0014080af09002dc48154083916d00009c819eb16348045c08000df08001a301faa101d008007cd0b1ac080a608000ad080010756ea7d003808003d703aa54803a0800139080042701af11002641044c001e080cb59000118801294973c00420801a3f03d4e080420800409305aac8082140898002a46326c003c371d3c004e080047f030570800e0b728400587446e4001e3105480264,
  0x801f9d140a248096024a0800a460fd3001d80800167029d0080180824a7300009080361822ec001a08009850020f0801605c5bc003206c02000185bb3b0009c0800b9b01b1e8818a08000fb03aeb4801a0800a21b996f08016031a1c00200811a1d00202c804c3305f40066031320003eb2913c00106625ec00261f500800181249280046080076d0198e4808c080183503d03c80966ec5b8002e03279c00ae696480005a3dfe5400620803c3503b94880480803cf10039688078d76f7801ea06addc00665ad488028408b25cd00002082bc020e98001e080232f000c8480140802fa5000b9c801e08020c3000ab8800c3510b0001608006070300e48078038754001208010390eb23080360a56cb700000c80c85f3224006003d52c000c08ca6e7000074806406e664000801c304007813a8940046,
  0x828aab00007c801817c6e4002e0800dd300789080240801edd001ba8807a08008c3007984808a037a0000768d76a4009201ff30001808007e1001c40866a080001d2e7f34802008002e737b46c800a771c7800200802ce90081b8801e080179f004324803c41746c001c021e340032081dab300026880340800cf7006960804e081427f0028748098bae464001e122788000608019150718f4803c05c0bc000a08000bf01c2008032080016f017764801c0800083071814801a0375d00024080048100eee880b25f2cbc00607ce89401821d45c0008a08002951ac5cc8004073e3c003c0811327001e2480320e142802b02b76b8001408285530001408034080062f10810882d202dfd4023e83d34800424d77bc004208000b3080038f044bb1000222b6740030021fd4003a08b188000e18ec5c00100354cc0006080a5d30025b08036,
  0x1aa600020067160002a0bfbdc00a001d8ec01100657bc01da080121d15cc9883cc68eca00040112da0003c0800d3d0055f8801e0800f5905de04809e0a58b000a0a823d000140809e17001258800a7c643400060800a631679288014080017f233680804008001990800377019b010006a0221c00322627b00046d8d02c006008007e100249c801a055550000469b268002608090250004e480583d296c003208004ff087b1883ac0800a7ba57ad083200800233cba610822008008ef008550801208000610800067025cd5005a080006508001190b75b9000643f26c0068080279b0027bc8034042354000e6c1388000608001c90d24ac80220a2438001a02a164001c08009c7005094807a2473d8002806181800260803a2b0009048012080065300a208801608165b50014c480080805a5b002bac801c08019ab1de20c803602a2e800b0067e380006,
  0xd203c002a0e478000020800d2107d4648030080b5fd00603481a208004630035e88260081833d002138800c08002876a1800813608009ef00378c8036088758006808001c108001d30252f900040800b570014d0805a0a7004004e080020b037500829c28b3f800a20800727003a848034080079f0a6a9480080800649171c04800a51fe28000e82bed4000a22c188001808000a7018a98807a02966c00581094dc00420804a4101e75080321aa38c00b2080035508005990068e900080806d93002878809a080150503e52c82067c82480084082183f00121082f208002dd04d6c4800608000c705aae080540e0e0800500438f8000a02325c000c0806ceb004d1c80440801ecb06cc0480be08010af006b288174020d00000e0802383061aa48058dbd614007e3189a8003e0808bbb00049c801c080a74d0057b4800608039e5019968804208002a536ff2480440800ffb01e13c80426950180004,
  0x42e800040080013908001b1038d0100ec73fee800405e1fb80024080d06900042080ea080150b06c4d4803008daadd00003c8008232ba400040800a7b0028ec816e01d748001a08003a10047fc80e2080007f35f34083d288a424000c1678bc002612fbc800700801163228198801208039010008f4800e35fe1800420800e8f00d7d4809c09cf940060d1ba3c00125ab13801622a337c00340a5144002c02e3e400f60c7e2800d0097189500001881fa0c12ac0016258708005408000fb01b2a080260806b41006704802808008ef0134c480060800871005a4880200808f53000d48802a0800c95001274817a080b663009830837cd6a05800500a8948d00000880d00806fe900106880a4173830006c0800cb50f2b2880520802f57003e64800e080020bacf448800a0804b1303ba8480060b2f680036080f3670001d480960851f830002a08042c5bdc40024,
  0x367dac009e100001f08000df13e9f9001e0805f6500076c801c4a06f4003c08190330002c480741d4d3c0400080013900d35c80cc083eb3f00009c812eaa51b0000a0ff84c001e08150e30000c0803c049f080044074440000a080a6f1003c9c80140801ce1000a3480100806b2701326c800c03717c00020815bfb0009f8802a0802a65000854804c637464021e080092f001a208288080045d00c85080040abd080062b8f25c00340809d9700033c80088da2c400420f6998000a09afd4003c080188f000ad4800608076850008d0808c081db79000778852e040fc40004080019908003d70345fd000802267c003a08024f500eb50803c0fef880008080010d012398804608001510800233012ce5000cab6abc00680815fd7002b1c801c025164009608000590c4f5080422a927c005c080082100251c831806deec002a0802eeb0044f0801c0802285016a28809c0800611063ea08050,
  0xbdd890001e080191b1b0744801e0800e5d016c68800c08001cf28c800803c1ea938000c042210002a0996a2300000c801e080045d0f7b60805a0800337004aac80149743b4006a0800bcb0294f08048987c60002acf6d7400c6080074b046ec08008080513500f370800408018e51c62a88080080224b0093b8800a21c8c4001a08021e906d46080ac047298028e0a35cc01c21bbdd800fe080045d0d4b6c84660824731000420801a03113c002a08055f3028d0880240802d71001010802a081568b0003ac8028044afc004e0567f0000205d994006c0803bff00070c8024080434f00397c803acc8cb80030080166d0731b880140800b4701315080160784a4000618cb88003c08000951bd440800c13b43800200a642d10000088070080071317ff588128082b2d1000b688054a0619001440800f2952b4b881cc0806647000270805684adbc00240803dc100a49c8034,
  0x800a7f09c64880140699e000064decf4003004c624003a080013766e7c0804e353034001e10d7a800200a54d8005e0fa164009c08001bb0800335008a8502280803b8900fdbc843ac8669000602d66d0006402659800143ccbc0003608008cb010684801c0800095039b9480060e71b00048080014b1f0e008080080023b08b900804878131000185fa4c000120804fcf006bec8028052ca400f254fcf80112080443f00462c8014081494b00019c8052082f89d000258803208051f5006c34801c0803b03002b2c8002080ac57003818803a080373f000c24818806681400ae08004ff0443a88042033dc4035a08002650800355021ec100ac080017f080074500a669006c08016bd00417080540805c51008268806e1ab43c00280a53bd900000c80080815bb90006a48064083942b00012c803e16980801180800bf5002e388030046488003e080085d00434c801c0851b1b00003c808a,
  0x1aa18000c08050ed001ec0800c0810979000498806c080157f00b1f0809c49da78028409b99000160232a400240800047423bdc801408011d10210ac805a02ecc00016085c06300015c804213521000a2080109d1be874805a08340690007088044040d5003100801d21000e708102080208903a764803008010c1001c7480020718b8000a080139d046b548014080006b080028109ebc500120892ee70000b8803c03f490011a0800425004cf48016029b500042a1c7e40018028464001a0800059080013d9067e9001e174424002a080009508002dd0377a9003602246c00060800757297020803c128018004608001a51e2e2c80360956a0f000030802c05a71800ac08019a905ba40850008085eb000640809601e7e401f20801b59004a5080420da5dc000a0399480060080008308003710ac5a9000e302f2c002208009a902fa48800e080023308006650081bd000a082f9e30000d8806203666401de,
  0x80065b00451084c88acc20003608030ef00066480160803d6f0236b88018205fc80090a92ac8005a0801b470217bc804804ff74000208056330007708070038070003c0800eb10040688036080214f0c9594804203dc680036090324002c19478c005a08007eb0af010838a71f5b40006043eb00024028ac8000c0800a7b069d108016080066501a8bc803008000b50380ac80e408004c7009f9c808a04bd68001a0800eed0e48e480042edd0c00200800c8902074c802808042830005dc8002080094d06ac288006080020915757480be6f06f0000c,
]

theorem S0 : RSFrame.seg 52999844000000 52999844998364 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404414410000110514514541554555055554515554411514515451555555555151555514411555415515515555504551455555551455554551555555555555555514555555555455554555554551555555555555415555555555455555555555455555555451555555555455555555555555551455515555554455555551555555551555555555555455555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555551555555515555555555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999843991808 0x0 D0 7578 = true := by decide +kernel

theorem F : RSFrame.finOK 52999844000000 52999845000000 52999844998364 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404414410000110514514541554555055554515554411514515451555555555151555514411555415515515555504551455555551455554551555555555555555514555555555455554555554551555555555555415555555555455555555555455555555451555555555455555555555555551455515555554455555551555555551555555555555455555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555551555555515555555555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999844 * 1000000 ≤ n → n < 52999845 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999844000000 52999843991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999844 <= b) (hhi : b < 52999845) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999844 52999845 RSData.cov b hb hlo hhi
