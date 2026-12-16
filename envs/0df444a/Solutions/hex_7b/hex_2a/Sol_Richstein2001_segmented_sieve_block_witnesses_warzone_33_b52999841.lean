-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999841
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:50.072506+00:00
-- url     : https://prove2.me/submissions/636ea142-ff9b-4545-a150-f93f8363d258

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999841. Every even n in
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
  0x60452402360a2e4eb000008803c05bdc0000a0457bc004e08015490f94b08020cddb30005a0800139b98a74805e0802b7b0020a0800c08015d703e32880b6170b540030022844001e0800823001cc080721000047c0efe480360800f5900583080040836f37000138806208007b561f45480188994bc003a080010d08e68080300800269084c60802a1937c4005a08016bd00e5f88048080039700eb988116080b07b0022cc81ea093d9ab00001880c81b5728016842084802b0110238024c08000df058050800c2ad488002c2611c0001c04e6180030da2578001808209750004c8802608015910037948012080385f000668800413de80000e080376100544480840e9ad400121666e800700800eed06de4880620800aed050bc480240808dd30033dc803c07290400065ff848007c0800cc7003030804208016c300747c805008186790002e480760800151253a409624,
  0x2b89800163d436400bc085571d0000948006031ac800220806fe9000f54808c0e60bc014a29301801fc15036000200800e8f003da0808202e71c006605cc70002c029ed800ea01ea9c013602cfe801b05a5b0800920800c0b1963c4801e080a5df00aca88066597c4c004e04a150000a081564d000ec480140811bc30004248052085373d00003080f02b48b0000c0803599002e38801a19387c0012121820002234d69400800f7f94012c08003df10cc64814a0800eb70273d081ea080268100c33c8002080098f1dfe88803c765e6000286bb0b0004208002691df1fc800c0817d7300012c800e08008e9001d9880e270abd4015c081e5cf00018c82701709040024080058123b68c803e21b308001602076c007a3446c8000608e1fc000c43b8440048020b64002807871401f8,
  0x3246840056080300100bd508054080044502c5788016bfd9540006080023b134bb0802a080283f02b2e4805c1a575400a6036b2800680802f51001f78819e03306401d803b57401e8d9e53c01bc01f0e4001c08411190001a480020802cef000c38806608004cd5972bc80a80801229108e8c8034080249b008274800e0800c2f00171880420808b91000d24801c085dc40030142ecc006ca1bb24005adbd3b0009808004250c5a80803a080108703312c80360809d5b005b20801a52e5740016080083302ea4080a208009070ea8f481ca06cc28000408017d50016e0809c2b9c380018285be800ba080003d32a47480c02bfdc4008a08081310013b08050107110013696e40c02de080132d009668806a08002570133bc80020801763027d7080120801b6b02713c80460800373360420800e3e1d3c00640e316c003892acac00182e63940012,
  0x80ef71001160801008006d93c65408048081201700081080200801091008f50800a210a44007e08000c504362080121fce24001abbd408001c0f333000b010435002209b5530024e0c556400580af104003c06057c00840800aed00153c800672ca08001a84a3c400041df6f40066043170004a0807a2d006d7c803067932400b4080909b001d3c804c08012cd155c1c80420800a13003ca881943b2cf000e8080035b0088e0812e3d97cc0150082946b0000f4800608004fd57abc8801e0ca024005a07e4a8002208038dd01686c8056080018d0c8d3880041679d0008c04fe8802b808137e70002d880220800cc70188f4820c08001df080028d0276ad00100800ceb06351c800608165ef001da080a8194c1000de2340b4001a08003b301eaa0801c0805da300058880240800ae700312080540800fbb0020e88014080024b00d9f08060106f70003a,
  0x192ac40076080065b01b300806c08018b32843b880540801f75007380806208010a3095ac4803c080033d18a024801608000e9011bf880660802065053a54805408010f300144c80320800b230028c080048a39a800140800209007430800a08029d500156c802408017091a9874803c02895c009c080011901305c804403a204013e0800cb3030700819c0a61e80042080cd49006b7c8066a61058001248f564014a0802f4d00054081dc0807a9f001538806c052db0012c0805597030068827608002e701abdc8024080075517e19c8040080011508cdcc8080080024100cb0c80041c3e9c005408005cb015d2c801810cdc4001202e4a0002a0804ac500da0480923bcc08002a08005990216ec80400800da300123c809c165a4400aa0801ae300494883f008007610228c8809a08026cb0023c48002a2601000040800283051eb880180801d5301eeb8806c080049d4a33a0803208009eb04757c8040080009d2f5944806e,
  0x2481c00300b41d401ce05346002f408005cb006888804a0801433004f548058100001154260480d40852c40076079da000380800679003290801808000e9080040904b081000a08006d9280194800809f8bc003a082247b000858805401b0c000300fc120004e080100f009174800ea1b6d80364126ba00032085214001e08001193e3140802a0800edb005a94800a08051b90003d8800635e4dc005a087941d0000d8802c080484700dc40804e08001af00f42480401074cc001a08c583f000050805407e8480024080022301630080400800269050b8080125381f400300f198c0032288098003008003a9158938804c25836000c80801c1300869080d008007610169b0851e060c040046081f00d0001088008080031300dd6880340c15300008201f20001208010c900127c800c48dfdc00220403200030080e833003540808408003fb080040900ebf90026,
  0x40b75002605dd450019808026ad01a9c08004025de800aa0809995009a7c80240800c9d0d6bec807202874800280800d3f0047e88006430344003e08079f7000be080040f75d8001ec9414c004a08001cf1969188046082d07900008480060802ce9000f90801283d5ac004e0806be10078f080203e9a10002e083104b0001ec80c0b2aafc005a0e42a000140c5698054040f6480082081458d000144802c035ac4002208000b5228bb88042780ffc000651bb68002c0354b0002a552184000408099cd0004d4801e080285d010818803608003d100b274804267ed0800a40800061080030104a3e100161b1f5c0048233ea4005a08012c1011430805641a01c033008247550000bc804e04d1b8003a2c928c002c114fec00600801a89095434801c08035410008dc801451cd34004c16692c0054080356500045c8060,
  0x80e0530006bc806008605f300008c801c3d137c0140509a64002e0803263003d98809c081c6210000f0803e08021c700f34c801208575bf000230800408e284d000018801a01d3bc000a080015114b0e080daa9753c0336083442f0001408054080062f37cb288028080064d003918805408016d322e4e08018de06f000200800359095a7080100800313126ab0807808007e1003a208018084cb7300003085603afcf0000a08129e300012c80f8080010f08003fb027105000c044534000c04c594000609020f500001080f008050a10013f080240590480010084c19f000078801208018e5001254801a0801e1300083080e20844ab900003c8008081c049000134800414d0240048c4f1dc00062e9488001e72566400181f4bec00120800067080009d086e69001e08004ff004b848048080155f0f61ec8006080f6890000f080780800f7f00b40080ae08026c9017db4831ab6b6d0007e083813d0000bc817a0801a930c4e808028,
  0x32700002c023c780004080062b0044a080c0082e1390002a08060437a600110080035545814080c4080151100514882485f2c28015a0810ae900162c80186507e4006c1978140096080175d0030c0804a8ea5f4001c080121d0027cc803c0800a313c6dd480386defa400346a93d4000e0849ff100008880460801d6300462c828408ecf4d00004480160414d800303c33480020051d88000a0bbc740050713d74000c463f9c00964419d00088080496d041e20804228c8cc040e08002f500930080aa05df8c0048087c04016c08015bb164d3c8002021d400028100009d0d6bf0805c08039eb0013588120029d38004008009a384f5b88044100003b0b7370806408019ab016308802a0806e0301914c80562b3a1800782bb5380004080042d0a5c90801e03fa44004a0e03e0000c08003f519ed58800a0803cdf0542f4802c,
  0x44e9f8000cb153a0004a080050b5a664c80cc0805399007acc800a06fd2000240806fcd00ff488036080098f0707f4802a0206e8003216b46c005a0836fcb00028080400800aa9006000801201d67c00aa328e980690081cd15000278803c0804253001c30803408050ef0119e8801207b03c00441adcf4007c0833f4001e0803fbf01e1088014229580004223f3d4000a08001b1290fb880cc08005ad79d490803008001af08001fd009e11003208660c0196501420002004f2e000dc3a9ff8000e56fd5c003c080139d03f49c8010080094f05b554803e01e818004c08004cd04686080d4080006d08004e102eec9062442eb10000c081bf37000a488054214d90003c188a98000a08000e31cf4ac80182adefc00080808bff001d9c80521c9c8000080803659040c90806408017410016088012097aa9100000c800e4c2e18000c08000170bb8d08028,
  0x8022090060888028103e1800601e4c08004202010c00f2080023b010ee081c20802e3703e72c80ca20ba88001804fb480092080134900353c801208001bb08001c100c3d1010c08061c901a568804e087d5e700002480b43758f4005a080005308000b3129b41005605e0f40478d59084003c4d98bc0002793718000a0310ec002a0852d8d0000c080080800907007fd08012080adff0044cc8022080033b103ae880260800a977501ac8078085da400dc08014d5002ae4804408001df010d848022080038b4608a8801208004c1019bcc803e74d238006c081500b000190804e080e08f00295c8090080166d002e0c83f0080138703549480ae027418000a08052970003e480a454070c014a08003a10753b882aa3e60ac002a189f00003c080012502dfd8806c0906f0002c6c3968000a08014e3025cbc80180ae864003c08d727900005480560804ea103aeb080040805beb0036a88078,
  0x587b50006c08000972f50088072369ce4026a08ac0c900006081f208088fd002904805abe5168000e0f03dc0006080018d080041900ad21004e080b2150042bc803640ee780006080427d00057480900800b03013d14801004fb9c0024080a553005d3c802c080611300029c803c08e0c83000034800c05003c000a08009ef0052f880024759240006659818000608003a908003cb0131a500cc143dbc000608000c108001a5134529004208029bf000b2c802a057c50000a0829ed50001d4807a0bcf38003c08078590012b080d265c71c0018056f9c003c0800d5500199c80040d7a9c003e08000fb088ba08010b5cd40016805cfd001041a70e8019e0515bc007601f5c000920804511000704837213c1080046080105104520480025d669800247a5460008208cf0400180be4dc00a2080059f00d7e88012080591b00603c80021978400054,
  0x4b1638007e08006830027b480740801edd005b7c808408079cd0009d4804208000fb014d688142085afe30000b4810e01afb8002c08300bf00008080360205fc001e3c6a58001e0800cf709125c80280730a400360800125031fe0809c0800f070cc43880fc0811d110000f080cc08009e301ae9881e80282880024080006b056b008066083187d0009c4811809192c700003c805005ee34004e0807a11008e18800a03c27c007e02b6080044080028d16e370802808010b10134a080082ab93000c008001eb08002e300d7310012080010105191480580801127008b2c828a036158006606334400840800b9b004f3c81d29c3d5000480839b290001e0800e0c0cdcb000004804208044290008c0805a0801733048b84804603f480003e080040f67912480460e0388001405c890006008048f7000350800c0418e80046081bd93001554801418509c00580802627002574804208005ab02181083f0,
  0x804549001128802a08025d90049bc80e00819a4d001a84811206564000b408017d50063488066080135d0041348050193744010c080348b07eccc807a07e82000ae0811d8300377c836008000a30b75bc8016080009d0fb6e8807e083efbd00003c803c3705b4001e06c22800483886f800608798b800d408005fbc00c1080660d73a400340e016c001208022910019f8800214a86c001225ea70040c0eb998002008019a30591288076084647100023480200800f7f0f1c84800a08020ed0a1838804a180584004609d6e3100001882100882201000048823a161634000208002690081a08030613f4000120800223080071f008fd500b4080056534e20c807c0871aeb0000848006039f30009e080051b06450480280b300400960477d8000e10603c001027849c0038080114700703c80e270456801b24267fc001008263ad00012c804a415db00004,
  0x7887000080fcfe000340800a9f03d51880620805e1b0058b480220801d9f0455d080140800e4b048c9881fc04425000023f65b4048608008ef0e3800801e080107b0ae40c801608005ab0031f8803217c5c400760800a9701015880a8614ad80002080742d016684803008197c90000ec80360815f290000f8802e08003d700fffc800608006f727ffc0802c6c64a800a004b738001a38fffc00880800a391893cc805a089547d0000f0806e3464e400fa080062f52dfa0807a0583840070054a44002c0ac50400b40801a1100259c806a08006558f37a8803008035b70069188056080036d00509c80d6080045503fb40806008007eb3d2d80803208004bd2f890481ea093825700001882e80dabf8003008002cf09643880320800a130a706c801e0800c5f00e6c880c048d8c80006080010702035480ac08005db829524806e13ecc800480800c89264028804e080138b002e7c802210bd9800a8,
  0x8001f769e3d4801e08dda8005e1511c40006192270003208008bd211abc81da080d7b1000238818c0800ed101084082dc0802bf900f6b8800a04464c00480b2bcc00120804d81008ac080140800a750df9588040353d1800420ee5fc006609bceff000018804e0800bb9070134802c080186700bddc80960231e801da0928940010912c0c00780981a6300000c804e124278000c14af30001e08002a108006d9006b4d00300800161b7725480380800a9701568c8018a17e2400100361d4003e0463e803600801d090010e8800664d584037208002b300a4788012040e34001608002f58b62788030081dd6100007880121d9844005c422fd401020836ec9000688821408000c5d13a30802a08039bf00222c8006080051b7de770803c0f4b18000c0800115010680803002a1e00006c04c8c00140567c400a00801fb500f2c48072523ba8000c,
  0x80118d001110800608017b304f4f4801214eaa0003808077ef000470801e08008ef2829ac80100585e4000e44ea680022083630500014480240804261002e44803c0845f05000084802a08000b502f3a080480806e7b0072f0801208011fb22d094801465020c000a0835c770000f0801408032b7030cc880a8038ca800840800c11019c30813608002c50b690480447c3fdc00f408162b30003e4826c0802c35011564804c08018c1001e0c8036bdd5d8004208023830ced5481c40e55ec005a94d1f8001c0804a8900408080180801127006c90803e08000b308000b5076e15009a0800515010ce0802a0801e2f0f0e4c800839152c005a01a2a800e208004635c154c80620805a2f01250082fe13b35400421ae080001e0800ae7aae5e4800e135a7800060800371011944807c06069c0002080013d080015105ef6102aa082f04b00008480020abafe7000008801e08006650045dc800a10e0d8009c1cd7c00026,
  0x1f3fc003a347b980066021024002c0802ec307b0bc801e080526d000ab8805a01c394031608ba37700001883240e53b001f20f0f3c001463608c000c10ff9c00466ab060001a08059b300091480660803a2b0051e080782459f0008a08001cf05cee4806a210b280006080214f05a6cc8048080f1e7002fc4802a080122b00a7b8801e0805315000594801a08052c3000398800c79d9900006adb2940016300f48008c0802b130037008018020e1000181020a00016080413b020c4c80aa0c5da0001e080048110bddc80842d7b8c004e12d540027a721af4000e05fa1001bc0ca38800060bf38e3000004801608009232794808068083e7130004908006080064d513d6c835a3cde1002a0087d70001608001f301dbbc801e207918000c08176030020708006080029502bd7cc02c0805c4b0027f4804c08af840012,
  0x16812c0002051a7800060bb90c00060272c0000a08003774ba28480500945c8700002c8082417858001861a8980042080023900d9148060080050b011b5c804a049b8000062e29440058080010d080049300fe3502360800aed0dbf9881c8080625f00b5b8803c080363700325080280800025080016115ea01001408005a7005708800c4b1840003a0801ec1000a1480ae0f867001ca628dcc03707a92bc001e0805f57000cc0804208c5a4007208193030023e8803e278dc400220833175000138801a080006b080077303457d004c080009536fc5482584b53ac007a080005308000ad0605f9004601de1400060809c4d000390806808016b50372408028080018d1dc2b0807a1e743c003614a3d000062ead940078061c8400a60232f8002a082705f0005c48002070cd0001e095a8cd0000348040085a58d0000548018087abc00125c562000300800c91004680801a,
  0x8003f1006240803e080027701fe64800423b14c000e09a9a000c0080109d0590608004080f0f7004cc8806269dbbc001e4044980024036910003c0a4b480070076548003601beac01623ca60801320bbca4047a2692b0001401da88003608015f700124c80040805293026634803c0305f40002027d58002a0800185009244801e074cc8000a08012b9001ca48002080336b0181d08064080446500d2a8806208045f70197a480b42aa714001e08001f73ab50080100800359009c608002581f9c014a08085870008488012081bfd3000664803c08076b700031c805e0801855000f308120080033d00681080ea0800a610140c480421260d806d8493bd800260803b03003b9c804615c390000e12314c008a39fca000600ff4a00006084b52f000224802e08002770061f880b40801bbf10b3f080020800c9d001aec80121170880046,
  0x5105c00060808153000308801008bb78005a0e1ce405fa6155d002d80803469000e00802e08003b30191ac80a45b8fd4000c0805b8700f85c804008fd253000024803693f708004208a92c500005480540b019c005405e11c006e0800c4100aef88012083edc00485f7a64002a08003d70ba9208006082966f00024480344643ac0006080022304b72080540f238800240807bb30128d080960802f8300177c801a6cf31000a608105a100012c802c0800cb9002744803608086c5008540805402d7e8001008033070004988056598bbc00e4081340500083c8030688b5c010e0813c7b0025a8812a2bb78c018c0843bad00054c81d00821ca10000bc81f60800295006db0812e02bc7c000a0800cf739b820800c08039dd008ce8801a0800d8701d0ec8004080005908002ab0cbfdd00440801837000c0480c408349a30008648002264b480052080001d08001c107c6d501020ed03000a8,
  0x802c87000648802c085f2bb000080807e0885aef0000bc80a008136070009fc812808013d904d83c80580865d401a40804bbf0005f4801408003b32c33e4805e08207ef0014888044035ed00040080ef9f0015308032ce323400240802f7d00481c8016080044f00367880c608009f50ce61c81080808d0b00636c801a08017bf16979880cc08010934ce6b0805a08033a10015ac80580800a81001764800218bb7800280dfed800562a25c400b208001f718df9880840800293021c0080980806751003670839001bef0000404f188000208002e3183e2c80400800151061e6c800e3378e800b4090968d00002080460801a690b1654827c080460900234c821c023b5c0092080067f6679c0803427f558006c07788000260811a3b003c94800608054fd00a46880be1c2e3400080816471000cc4800a08053f300e148801a37a2b400340801085002364800208047390005a880c6080ce470003d4801e04e8e0004e,
  0x163c5c017c03710c00480286f4000c0801f99001a8c80460807ba10038e88060080071f02bc98801894a988005ca139500018080040f24e4408004085bd6b0001f880141e3c70007805446000660f5b9c00be08005990670f8833c50b020003008006bb02c880800c08017b303d0f8800c01ee7000441d08e800300800d2b39b0988016048f2401281a6f0c03d0105c6c00322c2228006a0a358400020802b4b064e50802e084626d000114800e4357180016083f871000054805408000df0a86e480380800923106fc48060348ba40066080bdbb00356880347f55a0001208026c3000f8480207f67fc00061c48f00004c0a4280008082a4cf0008d8802a080059f094b1480781c3f6c049637d35800380d4f9800580800751079e188030030f480032080219700b144802a08000c50800371047a71006008132eb000350804c,
  0x1cd6640012c7a790002c0818451000568802808005c90047e8805418dfe00002080f4bd000154802208000e51436e8804408005ad24ef308016080728f001f7480ae080630d004e78802aa268f400200802c090149e48190814074023a0802d61004fe082f647afa400760812409000be8810a229424001e08031c7003d5880180800d011bca58800a08000952384648024080035f0541ec8008080086903f5cc8006417a90002a0a6dec007c0800251067bcc800631a268007220cacc006e030248004e096b38500002c80880802831000c24818835f9e400d008010a52fef14802416436400380800dab0038cc80161dbbd8001a081d387000094801e026d08003c03f710014a2d8aec04c608005a7ca88708072c4f0d40036080043faaa8a0809c04c9f800aa08037f1000a4c800a08000c105340080321139b400d61ba110008c1ece98000a,
  0x8501ad000054803c0ec19c007a080071f01ee98806c0bda70001c08011a10027d88066397584000605556000ae080041b336c54800208074ab00268080302406e00028080002b224c10809237c204001608045f700e88080323fd7d4001e08000950800175067161007208011a700d144814a2b311802b608098e30048b480a2031218038608000d302cd74800c0bec0c006a08000df1c764080c8048530012a08198fd000e648018230d3c00380801c3d05532480ae081320000c0800f7f247dd880780800b8d009d88802e080100300218480120808bf70002e8805404bf90005008010e700f97080160800fa1027534800e2bc2c8001004eaf801400af7d800ae2640dc019e0804483000490801c080f01700061880d213ed2c003c0865da30001a483aa0810d0f0004288022243444025a080068506ee70807e080b8190042a4801808055f300ee6c801e0a89e3d000008803a,
  0x800a13026ae880300801e4d02324880280803ea1000a08800201b47c0012080028319abd0809c444278005489329000a04086f0008429a97803387ec0b80028463fc80012304cd4000810000116ba56c805e080676f000d3880861800007717e4480f4ce94b403a20282c000d40f02c800100800c072a64f8802a1d7f9c0002080316d00376080181ccb700096080028701969c80be080006d027ac8c00e02bf4c001e081577b0003b0807e0802db3013bbc800a0b826000363dc01400fc1405a400ae08081df008760803e080808f0011e4800469192c004aa74e18012408003470369c080860800ffd0054bc81320801acf14861080d608003c70afe5480380836ca700071c803a0800f5900b34084b00260a0002c08017cb204cf8801e08145c7001f34802a0800c95019c488090080008309b3a8800603b23c0006081946900014080fa080008308001fd17cdfd000c,
  0x80004f08000e505a709004a080474b009034803a0a0cb000ba5779a4010e20718004f2082facd00060c825e0815a430001e08008081bded000dd0800c01f1f8003c029cc0001208019cf09b2ac800408a2575000054810a0800a9f400300805a0255dc00240800edb07ff9c80220809467001d40804a376b04004886bb8c00121769a800120796e4003c8b450c005808006c501b8ac80203128ec001608ad0d70000c080060831c2100009c802a080031d08003b3005fa1003e02fbf4003018086c002a0800e8701e1f080a80839c9b0003208016091bde900002480260f057800182c8028007e08001390916cc80b209d90801624df16c021208005b30d9d9080c4bc61d80068023548002e4e509400ea0803b7b0009a8806001a6280122081e2e30009f480665f624803a60805b67000e1c8006080157f038f40803c08001a50092b8802601ac8c002a,
  0x824bdc001608000b50231f080d8200ca000360803b03003aa480501785c400600800dd3004724800c20150c01a208082c700892881f44f5710025e08050c9019e348204080143b01aa7c80a208082b50037a880520a48f8700000c803008017c90d1e4480660801de101a898801e0b6c1c005429aa8c0090080fbc3006294804e0803ec5001068802a01ec84001e2d8ad80038080d8ad00051880100b836800320803b390269cc801c045d5c00840b325c000e18cd48009a9ef6f40002080004708000c106424100240800f470021e8805a198aac003c090360700001483a617f2800324080028d155ef881622b059c002408004a90055ec8002080061f2ff198800409a4a00026234b44002a080d4b1000b80804e0c98737000004802a080065b2968d0801809c0a0001e89738c00060859c53000058806a37dbec00440321ec0036026090001c,
  0x81ce19000e30803c03d0d80034089d6c1000030801a021df4003c080028104a52480a0161034008c56926c00040829a010000fc80120800c83298620804251d13403480801a21000f6c800c08000ef08424c8374080758b001b7480280802fa5069f9c801a082926f0004888004108cc0006c189198002a2210ac00120802e0101f6b080aa08038cf00cadc802808132f70000fc808c08008c3019f84800c0e0fe4005a049508005408008e103c74080160800d3f33d9d480a80801bd70020ac80140800185080061f00c12500100800869c12bdc80d80870c6d00003c80320801f9100075880a8223108009a022f1403b608005e72e986880ee084ca6900003c815804ef14010008009070062348096080079f031ec08012c69c3c000e0800a8b734f80806608447b300025c80240808ac700b73480227934880068040c8800900800827002308801608030df00d6d48078bd46bc004e080b1f10001808062,
  0x1ec04004244085800542f057000180813d470036e0802a08005d507b49c814a0801085054328802e031efc0014180bb40012070370000a549bf4002002ca7401360384f004220ce3af1000004802e08002dd040d7080140838f1700036880120800829006afc804c08184e7000264802001f25c005e458cd0008a080010f080017505b8850012c1045800180800ad91a20f8804223a7bc000c41415c00aa0b45bb90000088024080302900ff108004080040f0040688038081a91b000278801e07ca0c006008012fd41138c80be08003b900ed00802402bbd800200802527062018808201aae4003008005a700344480fc0800d8130cd74816a0805ed9019ad880a002b33802060e0ee4019008001f7042264813e09ff60002c0a63180004048f0000b0630e6000a80c1f30003c020a880042080042500b45c803c08003710099dc8036,
  0x80269f001284803c080017b00972c8018708edc0006087b0cb0000f08014554e48001e08241930000dc8072080047f00f14880ea080100f4566dc80ae0803cf101799881a208003b305e07480189b1d44001e8d63a8005408017e90372c080662a527400aa615b20003408000e9014388804408000fb0faaf08532080131900a3d4802c08029a70c24c48028b93844001e0800c73517998803008016af005808805004d138002408314c30006a0801064c98000920813f2b0008d4801880f4c4000a338238002408001b715d6508032080006508000b306fe8d000408005c9003954802c08003f1036784804208287e1000d5880d8080080f050a28805819204801580800301015ae881ae0805ddd025e0c808a803fb800480800bcf0174188386be0cc4005e1339b0006e08013450a6534802203d050002436919800420b2be401e608002812d7ff880360803a8705f00480620822f870003588006,
  0x84488d0000a0804e080463d02ad54802e080189b010098801408a72d5000080806a080023b00ea9c80120314b801040ebb8006880800cb500e790803e0361cc000a080300d0721208060080006508000a7031021001a0801d71004bec804601a5200074080090706876880400801bbf008e68812c0800517028020800808010bb14ee108006936e3c0034099bc40048300d5c00061b4380000e43063c0012026d40008408000bf08001a50640a9007e0800251088cdc81ce08000d3043ee0805e0801b05022494806235216000100801369017d00801eb15d6c00320aa92003ca0800a7f01104c82120800b2300189880040804bcb0052e0800c0808a23000678802c04c150002e0800a758aed54804e08230530003d880242a98d000d403f3b8002a080041b00556c8030080022d0800265009fed00a008020c3001194804a08031730095c080400815265000cc0817608039af000fac80fc076504002805ff040024,
  0x5808801f8080015b026f3881b01558d80252080026918712c800608006856338c8800401b5100012121c8c00483d40f4008a0802d890004f8803e034a240010080018d0281f4802008022e1000dcc801603e280006c0804ed100055881f408675ad000040802e08028f700075c806808054f7000584801202549000900801229007e5080a608072a301110c80181bda7c004208765230000f0809e0303dc005e18d5780014080139f0010708184080006d080013d0d8a69006208199f900009480540785e40316080048101be10821202981c0012080bbc90012e88004080155f0255c0801401c5c800b2080224b019074800c02204400420800f59030c7880180388980044081b09d0000e0808a0800b0301c2dc80a873bbec00060801583019430804011dc900024122f8800ec08008dd186f50816c0801f9d01c1e880360811ef300171c802c09c7cc006c02975c001e,
  0x8003ad02bc8883de08563c0004081561f0020348054080281b0108e4801a01f228008807f6080006135f240030338544004234bee8008c1c69600006168dfc00040804d8100ee44803c080bd59004b8480427c56f0001808610e700012080540888f97000138808602ab2c002e08029a70223b0805427097800500803f79000f688024191d80000a0800b3f00e6f480ea08000e5080013d20e93900b01435a801d2a5ad7c013244f61001340805a3b00429880825223240162080399100510081980800293016cb0806e2e88e4009012d604004216a170004e0802d070aca848006080659300c478806a080009d03aaac80c099b5140002177c10000a02f28c009cbfdb64003c0abedc00020aa678002803cdc8003208045c70004f48084080068300370c807e031f1000641f38a8007a01beb400de,
  0x1dcb180024153730004008024bb0205b0800e0e0bac003a08000670800083043441012608763cd0000548006080062b00fe888032263eb400120b61a0008408001f301f0b8815420af3001380803a1f02d54081f208011d708997c80c608033cb00237080020887c2300010480ee080146f10bb10843201a33400140802e070035a4803045b44c0018080193300b7048018151c04003c0881b0300002c80180800089080026507508d003c0801b7f005be480461fb4f800749f0670002e34ec9c004208464b10002d0808076abd0002a0800dd30014b480280804cf1018f2480141b51ac000408000a3080012502031d00ea08d5ded000048801e6dddcc001414ab0c001e142628000409c4200020080d2c700026081a8c0f090003208421f90002b4800c0800493301f2480be080480100f8e880b653993c013e0805567001090801c0800eef0edd388038081d0f3000f38802408002bd0129808234,
  0x1233dc00600809c6700047c802845d2b400320800f0715bf4880364c5dfc017208158c3002f288312b1e66400d402f8b400f04e09bc01360258f0002a08185f50014c4805c080b63900302c801e089ad2d0000388058b9ac48005058b208001c0802e8500aaa082283c6b100024080023b00d2a8800c081cb730000f0802c1741b8001079f1580044050b10001808012c1039640805a99bec4001209198e1000028804e6edac4002e08017231052d080260802a6b00553480101ee88c00a40de5ec0060702644031008007cf179064804208028bd045b8880242f41500012031be402ae08006b900385082202a3f3002961587340060064bf40028080de5b00012c800e08062d701ea4880100800b4700d18880180800841001ed880260812bd100191c80420804f0701d55881003ac5a8006808014bd015ad8805208004076c465c8026,
  0x80040f6031c88018049788005a0a962c03f8080eec9000bcc840608008cb460a2880363f44ac006c02e62c001a08157a900197080041a5ae8000205e99c00420828bbb0000a0800cdd4458004e080b4c006c08c8a5b00001c800a080901700450080480800089050910800235170c002e08000f1016770800e04588400340808acb00044480621b42c8001e080183b0a712c805202d7c80006dd1594005c084f7400580808293001374802c0372dc007c080011b049a9482a2081b059001660822e0623a401bc0800fa124857c80ea081069f002e48809a19b54c001e0dda78002a0803ec900312c80740813a03000ba48052080221b002fe880120819b0d0010a48002022fc000762e85c40012227970004a14d1dc000a081b27d0012d8801208018551059b4801208000895e0d40800e838aa40046080782500571880c03b00b80026,
  0x80368b0182a480308d289400180854fc000c0801b4100a3f48054209ffc001008b4fd9000024807e08011fb37c440800c080b9930092588026d14b2400306c1e4c00180a819400a00800043080027703e19d00620c80c8004e080064d002654806a08002590d339880080815bef00018880300808f4b0034a880660855e3500002c801217e9b8001c08002dd01014080060802a5f0005c48018080159101967480b015577c00300801d7507be74813c080035b011f348056024be00270118040007e01d24c0432306220000441d198000608007d30041ac8014080010102f12c8024173cb4001e1ca1e00046080010d0800427020dfd00444e35bc004c03774c006e08006a108e268805e08fd9c008008007eb00f6a480b801c9a400240800b2d0c46bc801208243f5000a80802a08006ad03da048014086116900017c80780e6bf4001c080ed3d0000fc801e08d0463000060800c,
  0x8151330001c48130082be400201decdc001e080bdeb0006688018289dd80018080c97d000478800405f3d000140a80b3500000880283ccdf8007808004d5004de880320a1f4400940800e5738016c801405323c002803b9ac001e0598f8005408eded700006080240815fc5000348804410d5f00070513ab000480806a4b001260803c0acd88008002483801e40802f750017a08222031bb4012201be6801560803c5b002564833c534e54004e01b12800065bcb2c0028080040900410480321d3e880012080078d7b6e8c800a0801567000f60809c0800a994083a88020080038f133148800a02b674002a093180002a080f12100489c80141288f40076093ac800420803e1100105c803c0800f4f03ce1c80862337d000280800233009cc080660803eef00081c804a080055d014b6082e05f2860058808001af080055700de310032,
  0x17a12c00a808004d50da55c80300fca5c0056216938002209cce4000204c9f00078080201d012d408028419f10001876794000060802abb0230dc803208002a1022510805e5c4dbc00380805a4d025bac802a0804d8100b3f080a808001b1080025709e2010034342e28002008004430e81a880300801cc901508880fa08000a7080017503daad006008007c91f65fc80ae0801c4b036e2882d8034c880070080bafd0004f8800c0f36c000f02330a0011603527c01a208092ad0013b0804a0800e6b01376c809c0803541019c6c80be061008013a080894500ac24804e0806fcb000ff8801208008532e106c801e080382106dad88004080085d0188108032080051b00a3c4802864c02c0036022b300002050bf40034082098f000804805676b9c800b40e5430014e080037113d99481640812605000ca48042097b88050802ad3800300ebcf8004e01b99c0074,
  0x4231c0048407b4c0018b685c4005e0860d3900024080c80803eb9013390822210ea7c0456038d4000de0804a8100c044801c080e1c1001a4c809c6e5a1c00320a6d607000010807c08916f700010880cc080010f021360804e1800005387354803e080014b32001880420e0834000c0814aef000884807008bc9dd000024800c0800883007164800608004eb03f8b88012080078d54417c80841e00b4008a080009d6b3f58800e0804ffd001e448016080a5dd00036080320475e4010c1c0fa4001e08025d9000fa8807a0800dc937a4648112080064700e490801a043b8c000a080038f00a8a8801e25415400e003cd0400ba080009d04e8f8816824d59800040817905000480804208003730081e480440801115089f148472080020b0800427011491000e6bd3c4004216dff0000a0811dad002364803c0800fd301d394800c080024107a6dc8012037b1800020800ffd001bdc83b4080352d0006048034,
  0x1a381403080803feb04417480cc080011907471c80540fcf5c00ac0800481003624803e2c288000280506d00080083839f00005080160559440084081048d004c8c803008016e1055ca4809e077560006c0800b5d4d4c688048080019108001c900cc89001808020470098d8804208021a100080c80280820f090000b4800208c35000586cc3c0006608406bd000054801208008296ee0b0810408002390316288046080043f044c648152080120d01d4c8805e02fb7401e6080cb17000750848e0812e4700083c800a1adde0004208186430000b480320807d9f00ff28803c3719000034180000b21bfb8808008008710c14f8802202cd54002608001e7cc5818801008002f9080042d0070c9001a08024a1000d3c80425a68b0001e10e794003ab404800096080468d00204c80f63a6818004208000e908001074c109500180800d79105774801e0800be106e92880620802d6100208c800c0381f4001e0682a00012,
  0x9bf260002e100001f42e9c48026266ab802b63b631c000c0617340044b2108c000642aee0002e0bfdcc008608007c9001dc8801e081fe79000d6c8018021d1c00160801b83000ea08018418b90003c08949a5000018802409f990000e08000c70eb07c80102a516c0024185f4c001e081d4050002d080980800a9700268080fc080016101df4880360802cad009ebc802e080010f102540801e08031c700507c802408000bf080013d0ccccd00626a9d18042001b208034e0800c2500aeec801208d7fab000038800a69e5bc002c4d8eac0064080686b00f084805a08f6235000030801208018e500201c80120800f53001ed8807e2d912c00ae08008696793b08006080035b02b80c803208004cd0bf380804208024cb0aea24801e080006b91eec080700800bb70506a0802408069b502263880de080179f04374c803e04b2e001548cda08012c0a8420003006bd0000ae,
  0x800779067afc82880802e5b009b54801603a6b0001e080fe750005dc802a08085a900a740800c0969a8000608086b7000294801e025da000b6731eac000c080358102e4848040346c5c007209d06800248a8b5000860801069059b548028080006b09c87c806e8c9ea8013e0ce5f402a608029c30b159080520801693000fb481d40800d0f011514800c080007108001c107fddd004a44f12800a0884778003826fe58016042bda80066080501d00534c8080080227500196c80fa099eacf00001880266fbb84002210c2d8004e0842d3f00006c803002718c001808000a306d92c802603298000100800185131ee0807e3ee014001a08039790070d080c007d09000460e6004005008000890522dc80a2039ec0001e1848bc002e325ed8000c08008dd006510801e0800301194604800c9ddae4009c080044901e21c85663c6548000c,
  0x80010d04f8a88012080092327e52c80360803653030ac880d80821e2f00028880140803c8900b0f081080808f83008f80801208011fb001e8c801c0843ed300009c801a080275300a1b0800a08000c127df14801a0801f9901182880540813997002600800a08002ab21ffb4801408001b707cd3c803a08001850210f0801e5f8be4000c1900bc00626b4458001c01a400000e080181309c23c80c60800191013d1880100802d6100265881bc08000f116554080d80800827002d9081c408039af002698806c092ed0005208001b73a5c3c802c08044ad0273dc81d208019ed0121b0804e08009250447cc806e0805c0b00e6d88016277a7c001e0805b790004b080680c7ae000425d8a0400040800e1d00da1c80d80805e1b00783c800e01faa8002246e15c001a2447b00064080793f00d248805608314650001f4805e080035908003d70128a101a006eaa002101b370000c40800dd5223e4881a008000df08001f7056609004e0805b490005bc8048,
  0x8001bb0ebd4080300800d8d0cb520800c213cd8000211d0a4003a080006708000ad031111003808086210005e0803c0374780048020cd800300845c910001288010080775d0192d8807e080041b04ba8c8032080c2b3000578800a088b2b90000b4802c29ce4c00100da82c001e2000005bfb5908050081500d000410802a0818a7500041c810c0800ceb02745c8608ca4bc400d8080011905d0ac8012080026b015c40801e080021d08004ff00fa7d001e124a38004608200290001bc80d439f634000489b8e4002403fcb4008a08003c708b230803c080031d133458805a20007c002a5a6db0005a080564d006fcc802a0805afb018ca8810408006110081e0801203823400582cb734000c4e11640044083052d00066480520803cdd0272b8806208d7d1700001c80847e31b4002208004eb02fc58801e080060741187c80d80806803000a8c829c25666c00f018d44400b806a65c0486,
  0x8002950f59c4805c080006703e824801208006d9002080804e0800b7b08090c8010040e9c002608005570340d8801c08002cf5be3c08050080008b05faa0807808002bd2802d0800a047ff400480801a110c357c80841647e40056089627700002880b805de28046e6da96403604ef5040012080489b017fe8801408037f707a30080307638a0009cd69918003c090e5bd000010803ad3556400120255a800180802e0d001d588026226e44001e0a592000480800061185b90800620bdcc002210001c90686408060749a00009e0800907611c84807e084b467000158800a0232ec00c80339c400780803d4302180c80100736a400c6048ac8007a1cc92400fc02c194039003a27c02560a3bf0004804e6c001160a765400480220cc001e087db97000178801275e83c006638d4a8005811e93800b4,
  0x3e9ac0024300dbc001e084189700013880720802ba5005fc48032080064d3a94f0801608b7bf30000248032080105103632080280350d0007428700800c609563d300002c81fe0212e003d6029acc000e2a26d80082080266900db0c800e0557c80004b5da9000b0080089f17bd50805e0a75b7b00000c80060809ef9006ca8802428d640000801e25000480800e9510c360803c21d0d8023e16fe9c003ea6b170001c4374a8002c3b07a0001e095404006a0837f00002097a75d000014802a08003a131002880341cee10004e0801367009c3c81b00804a0300077485ae0eab980060088c280010080004908001070628690012d22d8400a20800071354b708012080021d7bdd1c800208004b1071e58802a08018c700286c800a086406f0001208012caaf1c01080842ce9000174806e16255000240801ef7001b08800410000250f32408132,
  0x80d5b90007bc80266836b00138b22280002a0806a75000cac801c0d401c00080800287032b9c802408093c70001b4808a08114bb0005f88066080671f009194809a08007db1ab42880ae8f373c00f203d32807020b519c00220803a5b002100804802c1900038274c00003408035bd007098805c2a50200054080bd59005218801008000f1098598801a08f00c005e227e080006080099b3474fc800808010932b1404802e081d03b000090801808005d5009a8080142386580022094ecc0008082088d0000dc80a208001d303ddc0811e0a0e70b00000c803208040db000fe080547f32c8022c080097700efa08036080001d080065b139f45003e231058001c0800641101a0080a8124e90001401b4b80004115680001208078e5002e7480300800b475e554c819a080062f105fb881845d924002e808006ad31c9b0800208010f1001a84803608004fd5a698080063bfa44001c,
  0x81ad17001d788078831718005a080524b007ff4800a08041bf004ef08024080227f027a08801e021c9c003208000e90531f88030957c88002a0370ac006408ccb530000548036080903100198080480800dab046f50801408bc7dd000028800408027950060c080247ead880080080100f007f4880220667d4002a0800821001da08054080049d00526880360800d0f877cbc801e05a9f000064c90bc007208004e1008fa0803808003d1084370805234aa6c00620800ae504ab88809c0ce7d0005808003a90061e080c609575402fa0802897001aa082f60800a7f07321c804e080281300a4488010591af8003208059bd01cab4804609ba79b0000188012080014b0171cc80f845635c000a08000890800133042361006e17cd34006408072d70016bc80180bb3ec0024047874002a0802f4d003c3080b009923000220800b150035c48012080199701105880500750f8000a0807b9b000fb4803c,
  0x800097080032b042ba1001e17a32400660a5ca800e4c1bc30007e0800e6b001adc800e080266902d9688016bf967c006608016a905ca00802a071fc4001a080d12f0006b88046080293f002a6c802c0800eed01dffc803a080146b02142080a80804aef009c90806879a600007c080328d00661883260269ec001e0800eef035f8080784ef41000120800d81013f04803008003c70c448c81720806fbb000618804e080534100a524803e979550003408014a11d16a8803e08030790012a4803a0827299000138803c080025f2a99c0803c6f6e8800260802327012df48018cfa054005e0d3890004a03baac002e0800ce30308a0807a023d3400700264cc002a0802af100094880240800b2d00627080fe08058c1001eac845c03f50c03cc030244001095d504002423613c00123c997800385d50f8004c0800ac105bc50801225b27c00560800bf5089d80803c,
  0x2301c04ce02a76800d2192fcc004a080d279008000800c0800115080029500f68900600c1598001e08badc700008c800408003010dc28480243ef184005c080091d7a4b24804e09a26800c66931e4018a080036d009fa8805602061400900804ded0136e4801602f1f000140a889d9000008807e08005a7004c7c800a080009501ace88008083fdc90002d880e202f8a40186ae66a802103ff8580084087f5c7000030800e08791c0054080028102a164800a080031d0800527005479004427fd300018031360002808000df050b5080085e048000480800b8d00a250802e1e3c3c00140401b4001c080145911ed34800208041ab0023f0809052925001f202878403780800fa1006be4801e080008308001af05b4010016079b9c0066653fb800542512e000380b5fd0000408014210027a8802a02f094014008212e700049c81984463240082,
  0x8000b508000df058e9d00fc04a6dc0068904864000408000e302dabc80601aee0c002c02f80c037208010930050f080041af4180024080993b0001e08066080018d02ab4c80200673dc003c9de53c00e2029748001e0805fb3015a2c8084080296f0761348014db5554002e1b4110000cc0c2b800540801c8d006cf080502b58300010080155f34e090802c02e5c800422678fc001e080574d000a788004080575f012090808c0a03d801a4044bd0004e0fbd2c003a076980003c08001eb2a66d8802a08003f521bff480120800a6f3bf010805408021c1000a688024080038f00c4e08054080ef2f004398807e0832bfd0001a482061146b00004080373f0015d8818808034ff018ba8802473cfd000280800251013ec0802a3ba96c000608027ef008460808640075c005a48db20001c7bb7180026080425b00c35c800408048f700183c8060,
  0xcdfa0000c0805117000a488042081aff5000f5c805e5fcdd800d8080008b08002a5068ec9000608029ab00249c801405437c001c8fee6c002680a020008a4b92d4002a08181f90005c880a2312134001087e0dc002c30353c000c218654003a08313190008d080d40800a9300b528805a29582c004e0b0c6800a6af149c034408011fb012de482d6561878001c01dd0000901ecae0006c79add80192058f74000c0cdf44000e0800853081ef08084206458001c1541d000240809221001578800ed13ca400960800ed5436ee08046080066508008510029ad0042547c500006022e84000208005b30961c0800a0c264c0020080af2b0038bc808a080007f12bbd88042080aa5900216480482e9154000a08001a5027330806c343308006604284c002603064003d8081db7f0000d08010084d923000030805a,
  0x8001b7357780807872939001083d4e80010a0800a39cd43448028746d3c004808055ed004bfc806008040b70041f4800252eab8001803ae38001e04ecc4000a08065710002b8800611448c0080080094f001b5c81e6080136d003e90838415bd880040194778003e0a1aded00001481245b7acc0146080062f0066b8800a7580ac000c085552b0001a4800e366d10009008044ab011c30805e32a68400060800185012f78804a308a74003408e642300006c80380800049080008b1548d500520812ce50006a8802605ba2c000c2284c40010080178d1b144c80504a195c0018154fcc004c081b5f900020480a20800493071c28812c08006bb0a78508144c3f9a8000608010bb00ec7c80368bfad0026a04b954023a0325f8000c0802f830052b0801e16ef6c000e080017f04c808807804e9b8005408046df008680802e02dcb40002,
  0x74414009a01e228000e7e463400160800bcb00c990806c080005309a578802c080683b001f6080a802017000d072c1b00218080010102efc08028020190004a437ce400160802fc3026f70800e08019a3219df48004080883d011afc803e08003f1a54f108034080055702170882ea080a8e5000ff4825008177010004ec803c080082301764c801808003470197dc80c608090df00210080080805a17012f70808208000652df4ec8020207f8c001c021084000ea69678000a08003b308006fb0055a5005a0826aeb00009080320800089080015d0d5d95406c0804c9902d4dc808e0803e330030d88242c697040016522e58003208af0450000ac80243a4b0c02148a075c01b8a30f7c011808059ff0026dc824e0800377082cd8808a080079d22a3e4804008d72c00080bb76c000c0c32e9900000480360800b110565108024051f3800580ad0b8000c0800337475bc0804e080016f052eb48012,
  0x80013d01ba3080c053a5300114616528013c080055d2f0f1081b206b0cc007c038e44000202c870000408004e1164328804808002b30621d88044a4f2f000065c528c006008000f103e2c4803a026eb00018118f20030e1d8f0c002e0800bdda16f58802a080019104296c804408002d705c38c8030023c8c00a0029124001e080017b11a4b0803e085908f00017c801c5de94c0108080023300ba8481d6184c4001ae080086949926c805c0812c1d0001348018394934002208007510089b88044858c7000d020f4f000e008001c90fd13080060870f2500007c804c0801df90ecb2c807406244400345e169400da0802881003cc8809a01d07c004208001df3a02f0800e15687400a8100003ba5c44c807008001b12b707c807405b48c01020800977056bb8828008008dd16b438826608007c90379cc801c3ebd7c0002172d300012,
  0x81a0ad001d0880784b8398000a340554006843af8c00c4021bf400f6080006739300080da08c48c00700834577000564800e609dd000600e92f0004e7ab724006a0800f2500156080720762cc000e081ab01001be08088080013d03cbd080f0503a9000b0896210001c062ad8009c08008f50a1ee080140fdf78003408008cb002a30802c0683380024083d3d500037080481ed3a001fc0802ddf01d808800c06b7f004c408002cf0739a88184080000b3f2a00803605c0dc000608009a90260e8802608005db01dcfc8006080a6cd000a3080a80444a0002e09b5bc003808092e7000814801e101ae8002231ca640002080e6f30003708030d5517000100800d7901515080300803d030342f082a808011690284e0806008019cf23fc20801e5b94a4004608000b5498b28801e0800a970d85dc80e0080397900169c80880801e07000a74812e,
  0x8009550177ec801e160ff0003608008ef00daa480280800fbb4cc82480140802a4f03ce848034229674005005b8c400040800ab52db7e4801a08002f50059d88022080b34500060c800e41b6b800dc32c5b000f26edfac0016080556f0136e08048080025100abf0801a6fa6940040080052908005ab00348d01500803d9d03339c805ad82b38005c10309000240db1e8003695f1a40006531cd00010080083f00e9d080d2080933b0025a4803c3faca4058208547eb000090800608008f90259a4800e080265305a928801c0813edd0002108098037b80002eb586b400260810ab7002f68803c08138cd0000e0802a08107a500517c80d215cf9800820c4464011008001010783bc804c144bc400fe024010006406a9680026b01c4c000401e684001a0812eb1000fa08022023b1400060a857000e00800259006e3080b20800137030eac82d2,
  0xce81800b8081827100022882b4027740002852977000082362a000160884db10000b4803c08011ab06b544804a0eaf28001c080003508001670f0db1000c08002f500ac388042080002f080008b066a45001e38c868001e080093502196c805a0d3518000e0ce475f000004801006147c0012080463d000b58801e0802c3900072c846208000bf01e618813a2cdb44003c9e6f14008a0800ec30136d88006081a60500164c8004083522b00009c80240c884400b403b214002a0393f00018176e8001d0080002507dba0800484f7f800020819c400a80801d63006aac8028243fcc0026081888d00011880549ea440000a080021d087da4807408003ad00ae7480043e0c1c0026080431f00413080581638c000443e4148000a0c098400b47a7d8c00740892ee700001c801e0805fe7003878870e08000f104a5c480be08000e3080013d40c681001208006f710c2e48038,
  0x29640005008011a1005120800408009c7073e4880680380f800160803be30007748062080134900119880340803229005c708018030540002a12bc04000e0800c4181f8b080fa4892dc000e0800a63015640803408093a700f1688018079938009070612800920908ec015408004d501c3bc8224091fdf700004480e23e3f7003620806ceb016ce48088080474d00468c801408000b50eb3ac80120806511001a50804c080010f02e8a8803c08011634cf08080080d57900030080024103241080760bcf1c001e080031d0059e8801e162a14004a102de8001208006490c8adc80d60dc60800440bc2c000100826db90002a08072080120d1fff4480800800dc90109b482580801aa70041b480e4083114700041c801608006c501105880021273f40048576ab400640a221c001a2a8d98007c047910006c080254300edd8801a2456d40096087ab80060,
  0x8008a502e6f88012080019961ce54805a081e2bd0000c0800c080035923da98801408010c102a800801c08dc49b0000188002191a7c00520f5ca00038904c900052081956b0004ec801208001e70d03f8803e080161327b12c8022239c580314024b00002e09cbc3d00000c801e0803469005868803e0801ad5007e0480ea080014b02207880a60803821074d9c81520810bbf00026881fe1724cc005a2637880078083a69300029880240800a2150b9c0801008010e7007da080320406b4001679d6700048716d0000f608001e7080026500af8d001e0821dbb000168801843f6080044448c60002e08042d304de8c803612d098001e080040900aee481ec0daf94015008002bd080044f0140dd0090080378d014214800e08002a11772788090080649f0120c88138245ea801480cc88802ee1cd67c00560808ac70012408072080099b518444800608044ad0460d080420805f9900e8248030081668500037c8016,
  0x804cfd002688807e08019a900096c801e08c1e6d00006080328cf68c008a1a21c800106847680038c60cb8000a0a1b8ed00000c804a34579000464cd8a400360804b0b00d128807e098eec00963800003691110c0ae08186d10001bc801208934d50000f0807208000fb04359c8014439e1c00300805aa1000a24803a080004308002230fa7d100120800fb35e7e2c803c080064d00282c80ba062e20009008000a752b5408072080d8f500528c806e08000b508001fd10840100d004f5600368080184d009730801e993314000a0800e170024c0804215fccc00680a2694002e088eb9b000030805a0802405010adc80743dffb4035a11d4400024161f380034080080f3d4190800808030a3001d80802a0343dc00460802c2f0bcca0802a04b51c0056082acad0004a080400807faf003c60801e08020c306011480b448681c00a808026c9000b7c80a4080ac4f00041c826a3a55b001fc,
  0x2c24400660800dcd10e6188014080003d05c300805208008cb02db64802608007d3a9add0808e11e88400120800a3102fa3080320cc704002212a308001ad6f664003c08006410541b480dc02c31c006eb2b718027a080032904f83c8234c85b3c0402080813100f5b88080105188000cae0d70005808001070732c0802a0814a6d000594800e0f4cf0003c1cae18002803f258008c034810003408007e1b75fe8800208033cb00119c800a06fd5000920800b15089b64800a0f9f48006e0271ac0016393ff0006e32ce7c00122adf30007e0823ffb0006d48024132f7c0072658be800a60bb22402f60801b4f007ab0820a08000530a38f480168b16d0000208002a1218294807e08001eb008ed0806c0f7d6802ac0d8b20001608019c7200b2c803808824db00006480220800dab0cb40080420800761403a948012,
  0x8051f500069081880baa6002924986e4010808007eb1676c480563ae4400022ccf864009016c62c01c20801f97001368801a53fa4400460805ae5000a08805613c75c007801aedc000cb89fc4000608005cf53c798801e0b3ecc000603055000600c26f000520801a89084e94809807415c000603c7d0004008000d3096ed080e00804c21010750800408014d5003f1880020800e3500ae2c80100829d77000ce48030080116300b2a48036b91be8005a0800043038ba480c049a694003807e0f4025211b1f001bc5c5658054c08ec3cb000020801204cd84001631b930009c34d6b800900ece6800081b4c58001002e968001e0858bd90000fc80420873063000138801e0f6ad400062d34800014080013708003f5013499004008000c70971288006023d8400080381ac005408731bf0000748010,
  0x804a41000aec802402409c001417059c006c097264006403bcc40096d998c0000651c54c001825ccbc002010a8fc00c60802263001058803408019a30a5330803608138430000fc801e3dde38009c0801ac90012f08038080052946190080400806179000d8080365658fc001808005930040bc80fc0810933003e7c80f60800a13b3a60080f03db120009802e67000bac9b68c001e01dbc00202513e1c007a058f2800e40802e3701c28082640879fd900008881da0bf83c002ed63cc800060802fd102727c80120800cf1015d08809608028d900147c80680801f6710de7c811a080009508004b10232d90022139a1c002a121dd0003c441d08003208005a708dd4c801e08002837e524880043452d0001208002b302d57c807e08001850cc81080480806869003de08008080052f136bb0800a095bdc500002480d208078950007c880c808013df0039b880ac,
  0x54b68c002a08003e50c66b88006080049302a2ec80660800db70038c0800618cc8c002416352c0024544124002a080e6b7006af0803a080002b08004a906c53501680802a890012fc8002080cf3700036881ba3eb68c0014686e7c0036379e80007c1a1e8800b60800d8b22d14c8060025c24020a08529a5000088801c080003b08001331cb8d1006c08009a905eed880384aff9800f603fafc005808031c7077dcc80a208062d7013a8880681c9438016e08008830052e4801e08000c7029900800c528818006a145d4c002a08007551a964080300800e952df120803c0863031000048804a541f04000a080435702e140800c1f31e8007e0802065020b5c8054081e0e9000ccc806c080013300bcdc811008000e9011d04804231c6a8042c0bcb90002e3af46400f6054b28001e0800ed10824c48026080973700cfa080823e813400780814bb70002ac801808030790020ac8060,
  0x80152900d4a880120801a17164074800a08007db0061b080542cf6b8009e8feef40046080002b08002e3086c410002080b999000cf48132475328006ab286cc000e08098b9000a8880240800e8700106080060800655053bc48070080033b08007ed005a6d00140800071066154813c763044007e7208b80434094750001c0803f0d00a098806e08001070152bc804608010fd34ecf080c01db9b0010e080081534b96c811a08000c7012e40805662217400220806b0f00a3b081700800833089210800c080130d0014f880660810271000254803608011d7051a60805e0901791000024802064b74c00366f0538001e3704540036020390002408081590060388004080062b002c4080c80801229267b30801e096fa400c40800b991129bc813209feb800c626a27c0050081dabb0005fc803a0800851027fd882a00803091000738801408006852d038080701cd3a000180801543001050808c136ef80036,
  0x8025430151d480ea080122b023da880c8a87bc8039608106af0003ac81806fd0840042080103f010838808208000ef03c6cc80fc2fe7c4001e991c50001e08011ef0313d4800608036ad018ac88014271b20001608007eb69fb7c8008bf7d1c004208006111e36a08030024800009408005b37961e8801208006bb003c0c80540801349004c748066080010db8d4c080b40807bef0005b88012d17e34003c080a8d700dcbc80660804801009c3080421f4d8400506d11a400229596e80006080003d080006d06a73500482a4ca4001241cf58008c54e390009608001cd010b4480fa0708f002d8040be0013c08044f90039d8846e0bf3ac001e080008b08001cf0664b1001a1eb974002808007270105fc804e1d5c50005c0800d7902bf1880060800ae5694ed480c0164bf4003450a3b40050084449d0000a48012080336b0441408016041ff40008037c3c004e,
  0x8011c305cf64801e08039ef000c48803c080017f08004cf01290100c256077c005408116950037c48034080065b14f724806e0804d290240d0801218061c00704968cc00800801ead006fec80105ed574004a050228004c64cd40000c08002b312649880444210a000780ce470006a0980640006080011927885082c62a33d4005edb1cc8001a1cefbc0090155534001008010af0a143c80080800dd500278c80cc083e84f00056c809608061cd005cc082a60833c7100017c81f20800c5b001ab080640801273190db8801808006df02cec8803e038a5c0028080006b08001a508025d002605f200006637bd3c003a1ef9c0003e038f2400040b7864007228c0c80008080008b08000bf0476a9002a24d3b40016095b965000018803808000f101f928811208004a90068948116080a70f00c36880f0081c48d00071880480235e80022296e740024088aed70000548018,
  0x8005d515414080a25200d401caa56ab8009a20cc6402840442940156931e80006cc8f4680024080151703fb208004100b78001a21a1440058080794b00a5cc80660803325025158801259415c001e080032b0093788006080067f002e74800c01b684006608c1d800922db92400721afad0006408004cd005658807a089354053a08c0079000020800609b2dc006408002090c64a48018117324008481bb5c005466dca400720af1280002125474000a766350002416cf38001e080085f0195b4801ece2110000e9e3bcc004608062d5011c288054080064d0581a080c00800617009ba0828a08022bd017aac801208d6043000068806008006796633588040080fbf3000108801a0c692c000608149990003988064080103909e8e0808c081681d001a1881ba1e306c03120e42100072452544000c,
  0x800d031c7bec80fe08010a3001160810c08233770000788036051204006e0800815006740803a3d380c0042ad1f4800660807883000384819208bbd2700001884a60d29a4009402f2ec00120807beb0008408006080075508c82c804208654c10000f0802c084386d000428801ec6ae4c000462ac54006e5164a8002808030d707ca288038344938003c297880003662daac001808243bb00067480a6370e180066080021d1e3714800801ffac0010054b0400560a5d70001c0804e3d000888808c08007d30699a083ca08008f917cf7c80d4080a3c70018ec803607dc7800d2c0910400880800b6f01019480120d5ba0001408014d5008ff88004080006d0800137058ad1402a08000df080026b0d93d50014065fe4000608a2473000028802808023ef004308806c3c1440011008000df1f0720814ab04e7401f20807051000a48800a08003f112abe48006164c580024,
  0x7ef9fc00360804ec1009ff0803208152e1000a7c801010f1dc02cc08002cf07f2ec80ee0800281012168811a08017c903f2dc817c33bd140018080035506a2ec801e0809f6d0020c08010100002b5159a0801801ccb0001a0801a4d00aba4807008005e7060ce4801e082db650002a080442f55f8001669c834001a080763f0064a8800a0426cc00660811e57000168800c0800257013140801ed1679c001e050aa80026088874001240a5a80022080138b1a9c4c80440802d1d003aac818002309c008a080009708001335f11e905d008037750594e881c20800c5b1a1cc480c06f5b7c00161278d800a40360a0000408d0c93000018803c080017b0503a080141805180042080061f00531480104bc4ec0024082d5dd00030c800c08011a7001704801e080c3cb000318801e080010701f1c4801208018e5017b38802c080058108005ad0046410018081171d001af0809c08b08630000b88028058a880036,
  0x350d40096a120700034080a2a900c1688044080043f0058c08018080116939de708096026e54018c05637400180431e4006c091aa40046071da8001403f410004e09c79f9000014802208077050094b08032080c17b00031c80047ca76c0038080195b007034803a0801d53009d208032080091d0035bc80462b4130003c080555b0161288008044db8001c0802a9d056010803c08000a7029f5880c88ed068002402942000040800b9b07d68880b4080756b0018f0813808021f105dc00832005654001f614e464001e080156b009738806601ba740032025da800361723f400f608001f7769db0804208039fb000b5480940da6dc00021472600048071f90000a0800ac100b4cc814c02fb4c011e08001c90afa28800222652c00060f783800100800f431e4398803c22c14000c2731ccc000c0800ef9009c0480f4,
  0x2b3d4002a0801bd7006ed08006083ed7700003c80080800e1709e2ac808e1d98680018790fc800240f456000780802ccb05c0d08002855844005a08006fd03e978802a6bf554001208019510074808006080099b01ed048088080ad5f00045c80440dfd74001e080661d001820803c08002ef0223e8805222764c01f8d306d4032a0803cdd01494081880801981035a70803608005cf00c53c8006080009d02519880c008c648002820d3a8000208ce02300004c805a2a3bb000d20f5404003a7093c800ec08023ad0822408016080051b0031748030b3565c000c2abebc0078080392f02628c80020801ec1001268802408000650736a080820436740014081bb83000e0c80600a220c002851924c00c811e30c002e01a92801a4080010f012ed0805a7147ec050a0800abd01d538803002092800680809931001718804808024dd0b0f488006,
  0xd3ba8007229d684008608000a3025748800408004550800649005f110074082ee95000418800a02abdc04bc0802e0300a62c802031468c001c08002410428c4801202c6400006846a14001e0804be5012fa880081736d80034080a28b00048080e0080161b0532c081001a5440008cceeb5800d80800bdd00e2b882200800251012b58801e0800233d502ac8024080538300209480300801ce1000894802c06fb8400420803af3008e788016080094f0155f48050036fec0018a816c40006086a4ed0000508018080501d0004408090b59ae000880800a130bd03080da4195b40046080076100e0d0806c0238980020080010f0a58f884c00806f1700e47882127bdfb40036098668002a08001b100dd44808808001851f3ca4804a034f700012409364000608005b3007a008024475c28001c0244800032116f2400f6080f1af0001d080167dc88c01b0,
  0x824193000138801ec1008c001a122ab8007c13b930009602fe4400568b9078004611301c001e0801bd10035d0801a02b3c4004008234c70000cc801402c56c00108a0f540006c37d2800841f5d200024080b2a9001b488032080f121000914800408010c1007c2c802a1ad378000e0800683262a2c80e2081344700037881221618b4010c080132d045624801e09d7a000a808005a70546f08032080d9f7000fdc800c02659c00600800b99001bf480469a59d8025a08004253d0edc821c080386500062c800a080136d048cd8801808058a3000468815e02a4dc00040801139004884803c0801c550194ac800e08152b7002d4080840800971087e18815a08005290c1d7c814c080024102096c800c080010f080011902a1dd007e2b16780018246c980004098be0000608714400682f0cfc0010d419cc011c081f8b9000664801e183d900034,
  0x4af1a000480482f00064080247d008568805c08003ad0133908042094e4fb00001480660800295d156408010080017b0334e0807e080082722a0ac802c106834008831496400060801df910ee10802a080298300bc64809e08114b9000820802a080be5d003c34801c0800301216c548026217858000c383dd0005e02eb24064a080227f001420814ea0a754021208003f537d0608042036acc000a0f00a800180814fad000318801e0805e9f00059480141bba94004607ebb8000c08039bb00af508002080103d296e84804e08089c3000230800c1256080064080007f0af7708002080f5cf00056c804e2a2e3000700800e5d0297f0802408079690026e8801e837d2c00120802d490277c8805c14eab001c608025b100086480140820795000b84835a024f9804f8085e7b1000068800a08135a90019ec803c2ce6d4000608001a3077100801809ec7000441286780028,
  0x568e400040800511c5e9d4801e7042c800240801b3700bdc0803c080010103f108801a01c0fc000a080001119e600802a31632c006c0250bc02060818235001958837e0803b2d008c448304080146f000c548006c05b98003048ae48001e080014b033c24802a08006070e20688026080305b0048c480101ba284000608407750000f0803e08012b9001c4c80b2130fb0005a08002a502a51c800204c7680024030c100048036e20004e897c34002208065210042008042d9d97c002c08009fd0031548006aa2b58000417607000420804b1301632c8050040274009011e5dc000a08006f100e6b880120800edb4ba2e48030c25f14000c0808c0b000bf480f20cdcd800a608079cf000a5c8002027b780022b90e8c029a08020ef00555081a408002239463088408080134f001818805608001d3579754802e68355000320816e8300028c8006,
  0x2e77000120800b895538e48006080050b0b8fe08024080c455000168801437d93000340800f25118128803204e16c003c793c3c009c1072cc002497ffb400120aa0f8002412e2400018c19090002802f4c000386d6210002e7cc83c007e080130d063678804a813bec02e25acf20033608534c01081d269c01e0a2b83c00ea4458b0000a2dec94000c473d0c004e080587b00f948801e42c50400060802e6f016b0080140803d1902d47880c408003df017eb0800608004550099fc801872b19c003067989c000c0659ac0018080010700e36480060804c5500ebe0804408014592e1df880280977289000018806e0800f293f6c64801c082def30004ec802a080057709fa20803c0869601000138800c0800aed0e9010801208382bd00027c804e1e2c1000140800bcf27e54880160813a69002e44800c08003470284ac808c,
  0x80023b2ed290803c0817c5d0000c880460802c9f00f38480120800d2b001a5880c00807721000438802a081f73f000e64811a080006d08000df026d014006080076100963c804a0bdb60000408153c500010880b408a0db7000030800c088c9800840800aa9006c30800608331c00360820def0005588032080653f00dbdc81c83c3b8c006a080a23100a3b0809e0800e1d03b20c817408009a34f583c80e2080041b4df6e8827008007d30b4eb8801a041adc005804038c00783438b4003c0811d110002f4800c0803b53002cc480680801df9000fd480460c3e5800300815bff000318802a38e7dc0006080010d058458805c080003b1207d08010044a30005c01aab8012008001cd05a008826857e8c8009005fa48003218344c002408006a126d3f480041e0984002c08003d101e5e4801208e2880034658a700038080e131001d80800608023b105f144805e0800d5511bde8870e1d7e7c0006,
  0x80008b08000c10b20390008084b45d000038801e0a401402220838fcf0000888028080022d01087880ae086e7b30000e4800c0800a2107f3d48014241214009a025b78005a08000b5407c04802a08008db0102c0803c081e517000078804a0801ec10050848090a79efc005a08054d1006a6080d80806317026ef080100e5470030e24d994004e02f73800540831675000130804c477e5800720804cfd017c4c801208010f35570108078569a60015e3bf05c00c466d43401380801357000fb4814408170e100068480f6048468004821ead80026047b1c00cc029b24000601ecf80018080151f000d8880240800a49192800801201a44c002204015800142508b0001c084e691000168802c08001510bb2e0802208087f700c65481440a4b18f00000c823c01c3c4007e0800a21004420811a080610f00029c821c0807a570005748012080038f04dd50801e0800c2f1d386480d2,
  0x8001070800337012789006c312710013c08059ed0033a880e00801d1b00095882a00806791000628801c08185890002408002c90724004e05a4a0000608001f300b4f480840800fb30125fc801608003b3559da0805a0802a01089a848128080015d080088300ed75028e080026b08004430089c1017e084c3f9000054801809d6ec0002081e2650016d080368795e4000608d8cb3000028801c08008690a80608024042e88004a093d0400ac080321d025b84826a0803f5f016548802a0801c3d00416481020800a6f0108008002080553900094c80580784a400320807393000218800c8211d0001208005cb0064848042080017b04b268807608003cb03228c81be08133810001c0805206732c00320278080018265c8800460a89fc001e155dc0008a2bb8f40024080143b001b9c80023af2a001440800a7f0d368881ae08013450085ec829407e1ec010a75a1c00142080015d2a3b1c800808cce4009a,
  0x84213d0000dc801c2c8f5c0018083846b00015c804e105c48003c01b9900084039c18001e0808f3f00110480260800e2f02d640807c0f3558001416f7e0002805b6b0001a0493f4003009c9bc004608003f52353b0800608020b106d11c80300801f7b000a5c80240813c0100294c8002086716900011881fe08020ab00d96c80345418cc0032a251b0000608186cb0008cc80107c19f4003606550800180800aab0032e8800c7510b0024c08133d90006a8852eac2d14001427325400060800cb30244e8807205a11c00220800089080010701b601008408000e50af9f8800e08009fd51dcb48016475590005c0c6208000608025b100b17c80780fa75400ac035fac00080807f5b00056c80703b5e8400ae080bfe1000288804e17eb6c001a08000e90198c8800c01f090002808001df023be08008080c4f10083308022081dbf30017c48002,
  0x81fe5b00030c80cc1b0b6400e4ccf68400240800e2f370a9480fe0800eb968e60080ac0aa9b800188319a8004a080f2ed000194804e080037716640880be0803b11002a6c8062080f79f00180880640584400002030f5c002a0802275002e88803c191690001608010c100efdc80180379bc01a66d733800be080008b08000f1166d05044adaf298016428ffd00042081cc0d00008c805408016ed019d54800a11c25000f80d30c0003408023290014b8801a104d34005408007ed00d0cc8004032a9c002408001a300bf94807e0800455004dd08014080229d0058e880ca0804a3903b24480147f3d240016610f20002402b638002a0734340032080132d1eb5a080a008033cb024660815e67054c00467631e800da0800d8700247c8078297034022e962b7800f63f45f4022e1ca690003a08499db00003c8012084e5800b6,
  0x53b9a000700a6680001808011a51c9ef081d65f23f402a47e6864023a041d48009e08001f701001c80408ff0040038080adcb0021148006026fb0002808000c504b06081ac0804fd901a648818c0bd8500022080e92d000bdc806208c7cfd00002880340802867067c80801a0a4c0c004c0be5e4000837c5ec001e0611a8001619908c00ba080059f0316c8800e08007c9007754820201d6e800e001e86802e209828c300001480967c89680028038658001e08003fd04b21c800848bc24004008189f500054c809c1a505c003c0804bcb00066c81fa17e85800a0b0de5800bc03d5800082022644003e080003b08003df16bb0100580820fa50002108012168a14005a0800bb9152e08815e0800ed502b96c8036d34330006061477000467aaa4401e8aaf144020a080857b0096a0800a18a43400b4,
  0x28935c003610c77000b601e6f4005a345c100040080c8ef0001b080263ed874001c08000fb080014b26b43500cc080048121b7fc80120805fcf001050800608009490677ac820c080668900034c804806f95c015a03b448032a080064d53f994815c0800125064bb480c04171d4000c03678c0014a7f0ec001601cb30002608023bf03c034806608012710085b8801c080015d086ca080261acfd4001e0801541003ea88094080097104071080240864db9000048802c0e1df001a40800edb02bd388180081ab8025e02398c01f81dc084003c0800da311caac8016080491f039228807e18ec64002608005bf0032b08016080205f0cfc248054728acc000608003fb017d90802a026664000838aa0401360806e0301dc4080120800d7907b21c803c0a56fc0038089163f00001c80061058380040b6bf6800265701c4002e080014b0b67008050,
  0x80e2430002808036081b4e7001c1c801c08002330593ac807e08007130c3ba0802a080102b2b230c806226b058000408000ad0bf94080260800dab00166c806608000b501d60880a00331980074080181d060e8082c208089ef0003b4803608007510116d0800201b56c00de1208500010122010001a148b8c009a0800029080004f0cb9b9006e08004630200b4807804442c002407659400ae0800ae753fff880340804067058e30800e081eadb0002ec80be0804efb002fe881089403980002080009529cb9c803c0800449020314808e080a7d10009f0805ab423f4012808027c500365c80d8217a24041401a33c000a08003730093c08006080c45700096c800e024868007c080006b0cee20803c0810cd30000d880420800455163f44800e0801433004be88028022cc8003c081048900024080440800251006e78805a4741cc0022038940007e0807a5f00c954801e0a5e88000e080e2d9002ac48028,
  0xd189000064081fa35000138800c08000b3080020b1f04a1001408f80f300002880301bf028002a087f1630000dc80a80dee6c00160800a21005b688020080138708e8f8801008213e3000c48801e0805281000444806e080ef27000130800c0f1bf8001eaf666c004808000e9d5baf4802a0520b800b8218f880108ab7d2800e60a9b3403f0b63dd4008a52dd38004c01a6400012080137b21822c8006083cd000060800ac10aa934800608002e30134e8805a95865c0066080011b119148804428cdf0007208001df080020902a2bd004c080101f057c9c80140800aed01c64c802208b372b000018838a01f11c001408008054642cc80400846f63000054800e0837cf90000708048bf57200028b59f500014b43908000408004550a01a0802c08048e502bce880d8080e2f30001e881c0243288027cc0cea0007aa83b6c003c0801a23000b54802a0890a630000208030,
  0x802777001ce08014080082700d2588018080d3c90071c880280800b7b5165e88110081ec43000098807c0802a5506462081be0801a7d0087ac8010080a5e3000384804405a8140010080624100b7e480ec8dded400520800301015d20802a08007b503caec800eb3aad0000c0803cf7000938821c080232901fea0822004a460014008013450379a081a8080035b01ec90803c022398005058d918003c0809af700a300801e1ed85c0142080741500f3c0800239c8a4002a080015d08001a50167690090080078b2d9aa880720808b0900ec1480424a4ce0000c045a88000c08df481000010800602e0c4003408010391bb7b480120347b800480802e39000e88803c4503300078178fe0002a0885891000084832a080006708006d302380903f008010791a1198800c8c9a0000380803c65005ef0800a03086400e60631d0007c080c17b0022c8800c080044f01242081ac2c8f7800120803aa50005b48012,
  0x25042000721848ac000408058c702496c800204327000f408001df2490a8800201a504001e08004074b377880764d076c02ea081a8f700027881360a44b2f00000c804e080650b0002408012cd538400120807d3f0015a8806e084e5350002ec801e08283b50000e080100b1cc000740801b5508c2a880181d6558000a08c8ae900006c80b408861400305d9f54006208179db001568813e179a5c007c0804751001d94810a05c380004c1a1bb8007408006834cb80080220adc040038093d3a7000014808408151a900202c801c0800151051b1c8036080f35b0001208056080051b0038cc800a08039af000d20800e080004f7c8344841e080010103aab882ee1ac07c000c08004b10c3c6c802a080017565b1408012080060dcfe0f480205859040024a7194c00a208016db048ad08004080121d0ec268801404efe0009c08d6a41000028811242c384000608003fd1caef8806c,
  0x86df3f00012c807a10313800c4080a7d7008910816210dbec0368080fceb0006d4805e0800b8d0082e0803208021b50008548054080008908001010ac93d00e402a364002a08002930341a88006080d73f00091c80400a920c000c0fb12400120810e470004508026081ed40142051d2000240382c8001a080154123d404803a081d4ad000c90803801d8400190b12d60004a06b0fc005a08014e70543c8803a069b040014080121d204cd4801c08041b70141fc8042080031d0e1c008102080017b164a3c814a080013713e5288030080013d0624a8802625f5ac004801c4e40184467754035408005ab00b5a4803e08020ab007c00804e541d0c004002d0fc0012080010f08002410ffcc100660800355b5bf24801a0283c0004008ac8350000c08032036b5400060800d013065b0804e09473c500001c800c3b2d7400280802e850065f480e606fe0000fa0831ced0001a48176,
  0x2744c801380800f4d0011f88598080f367000318805c0324e0017a78c80c00160802f7d010c80802c08003e50578a8808e0814c39001eb4800e074a70001208004690543348016760320002c30371800041bedc000a82fd69000120ba69c0090081920100024c8006080364d01aca0801808013bb02c070800c1bf858000e080028d41ec3c80040800293007fd48164510ca4001e08003730087b080fc08017cb0294c884d20816f370000fc800e1f21b80298349128003e11611c001008003b337f794802004804c00c6080035f08003f5016ee1005e080013708b7dc804409432d500001c805805f9c400140fff64006c081e97f000404800409e48400200800c2f273ab4804608004eb0166f88006080059f0fc774808c01f16c000a08009e302e4a080546ddd48006e27f3c40030080c7bd00391480524a0aa800800206f8002e1cc2fc0228,
  0x80063d060894804a13cd8001f016eba000aa0802f0b0005248010080127103828c801a6ba968000a08010bb2c3c4c80720804000068914590007e02d3640042080001f7abf70801e080a6d50012ac805e129b58012820ae1800ac17ac3003000805419002fd081b60800dcd02daec80600804ad5000624800e082bd0f000098800c08017b300163080285bb8a0007a091c00900002c801c321aa40020080958f000d0480300809bf90044fc8034085fa0b00014480383dba7c00482e3754006c08009eb0ee984809c4d85f4007208005a7012308803408066b901ec30802608053630048dc8042088a649000100806c098248003cb16fd0008a106724005a083a2790003e8801608017270285e48080126c0400040802c35009324800e0800509162a4880c404497000720806bff0003e480560809fdf002680801c080074f002fe880200802ba300ae988006083dcaf0000dc8102,
  0x801cb701c0388140080969d0115d8803c1000061043970802e0a0ac400980528dc005208000a7039600810e0800167547df4805a088e7c500009080480804c0d00a5608036d245fc001a080006b02aa0080120800de712174480060808d29006ad0805a01a43404ec69a5740010080ac9300a7ac801a08004430800727006e51005a0800a9f0016e480160808c3b00bc1080060800a6f008664802437580400540800cb915828c80980298c402da080658d000c308002080c2cf00032c80840800ce30d8a4c80120800d1300650080ba080013301015c8034080011908001f310e385008c3cd64c0034189f6c00b6080e22b005c788058080d74d002a4880240802e2d005040804202a6e4002c080016101e5d483880802beb001bfc8120695424004402da7c000a21d2a800240816f51000210800808001eb02e8a08060080074b009820808408010b108d838802a432884004604bf1800960810c030000fc8006080023b007ec08096,
  0x8001b108004ff00cf49002003792800400937080024254100001408025970021c8802802da0800380475b80028070968003c080024b0bc25080481b1140007408002ab64ffb8804208007b500f8ec800a08005db009b40811c082c3db00015880b401a1a0011452b8f800ee098d84002a088b5cb0000a8814616ecac0028038ff40032080601101cfe8806401a7c001949af048023e092e21b00000c81d609037000220801e4d00183c80620801777001a6880346034800014080060d025ad8801c100008b33a4a080480800407b148f0801e01b5ac00080801ec707b28c80300ce526d00000480042700e4000613ff50003208043a500d75480600800fb50380bc8030080178d0012c4821a08589c900007882425ae3d4002201b93000a20802f75001c74804e032f10000635e464009004aafc00ce08037010012c8801655896c002a,
  0x834de700074482000808ca7008134826408094e7004804814a080fb3f0003c8803002e358001c568650002a080013d080039700bc9500a2139b7800cc0800209093780801808001a300b67080de39228c00b00802c770008fc8030081eec001008000e501f854800e1ee6380064080427302b05080c0081a91b000a50802c294aa800dc08004a90393c080241e34f800480807f630036488362080b7c10009348108080d34b0010248094631104002611abe00018080501b0060708016080042700c9fc8042ac9a4000861b36dc0064098dcc003809293c020a08018130074a88088081d13d001c688132080183505c784804a094dea10000208070080082122bf00801e4642a40026080066529f4f8805e0800043080008b035d6d0002dd2448005e08026830006b48006024750001ac5c86c00360814477001910807e080800b0081748172080090500d2f081800804b130009f080e404489802d0,
  0x2e269c007808018d90752c4808a08b3b5b00003080060801fff000a74804a080079f990a90805278828c001418fc7c00640811b37000a8c803095ba7c00020801b25080db882c818f22800328d730c005a08fe2ff000010804e0822bc008208938b70000f080180801ad5024480802404936801c42221f004620d888400061f7b60002208002390155ac80060800061080035f075f31002a080028300f45c809c4a63940074a02e5c0004080013d08001df101d6d00061ff548005638ba44009071a7e401f2573148002e08009556f7b6c8096dbc33000980801ad700172080d203c2e400482f51bc001608001cd00e640808a08001a5011ed48024080164f001a64800c0803f5f00594c8068080128f001c24801008012af00a2e4800c02e8cc001e1e03780014038da0003c527e58001c08029e900627080f20219ec001608001cf00a4a0807e,
  0xe66d000920816589000bfc80ac041fdc002a32d7e0009c080024b0b9358803808002d700a1c88030183fc800ee03087c006e0801b9d000fa080700802f83050400808a866c1c00d4080008308002ef06e7a5022c0808ce9001224803c02e164004a08036070070a080c0080d5230007a08096080089b003f0483ba080033b01b74080d8051c10006008068170016d08052080156b08100c80a204dc28000eaf954400180aad1c005210000116b85a8800e08a143100007c803426f214008a42f66000240803b1105f238805a080044536975c801208228950000c0801205f2bc0008080106911eb148004aaff040042080016700e70082c00800151014f808168080031d69ca90849c08001cd008f5880301000013b10738802a0824040008080953900823c8028024b1c008c0800b8d0359e4800c0805c05013994806608642770000e8801808a8ba5000038800c027560003c0800251d03978800a,
  0x20ceb40018084336300007c82d412261c02ba080634f001a9080460ef9ac002008001c1080023307cb1d000c08019cf0d1c8c8094080055728433480a208472eb0002a0804a08030cb0055f4832e0943653000030807e7ff17c0032081325b0027d080360801e13001e7c8012080026900a3c0807808079af00e6f0803c0800043056e288004080101f0b6cd08032080c613000404801c080032902f34c802408014590931ec80420802593032f88803608000e50313d480740801723257eb4809c0af12c02100f69d40010080026904fd4c80140804f6700e2e4802e08001b70999a880180813caf00055882060800b118978fc840801c43c003c080655f009ebc805808001eb081d5c8012080006103a98080448d5f08000a082625d00027c8074080c27b0019c48126080129706c23080160801acf002ea4804e080023b0478f8c01a08478f30001ac801c1e28bc00b408003b940188c800cae50dc001a080047f003548804001ce48005447efe00018,
  0x801da703aed880660800049080011b7fb8050018080020987bcf4804e05ce500014022cd802c4080094f00640083180802335000e5080e8080001f36fc008024123018002608046c9000f1c80040800e7107ad2480606d81140020080560f0047cc800a0cc6f0006e839e2400f4a172940012080357b0005b8800610859400483e1e94001e2e7250005c09df94b000008803a080103f00594c80c207d720011815efd0004e0696b4000205b91000420801979030b7480940804541007d7c802c0801253000c2c808209e12b90000188254080154303d0a080640800ddb24aa28802a080c7c100558c803e080c6230003c8801e22015401960fca200122c7195c005404157c001208004fd247f70805e085be401200808d0100330c803209cd80f000010804ec3463c000408001b192bbcc8018086f0790001ec803208460510001e88052b3c2d4002a080049d009cc08002,
  0x34b5b000540837295000058804c2d5f100036ab636c003e2dae880046080076d0062ac803c0803ec504770c80909adf4c003203ce0000460810b8300050480080af52c002a081dfcb0012508046082d3b300033c802408000ef08002c50212dd002a08002e7cd1d7880380a2b0800220816dbd000cfc800cc517d4003c08003df3f434480060cb688000c08014cb37c3808140080050bb4580080be2210c4007e5d457800560802d4d0073f4804c27e55c010457b1ec01e4080056506f594818c0800a13017c6483c8080835100a18480cc0c88c400a8732f1c00040800de54853948006190f50004adc0d2c002408021d700d4bc803c0802fdd000974800a08013d510cdb8802a08028750aaafc803c242a6c00242e524c000e08011151bd0d880780802063075298806a0a6e9c006619ed08001e080017b31fbb4800802753c00040801b9d01e6b48006,
  0xa2098004008e251f0000488024080003d10001330432f100804d3e3000161d8344000808099cb008384806403a3d4000834e52c005e0800fd9007740801e41ac0c0044081a44f0003148010080121d000f84802a08000ad0f1ab88020021b98010008002414664e882ca083d007000234800c080246704c08c8492100001d740b98809008000fb0f7de8802c2ff180000a08192d30000fc804205479800320cc424000c080210d001234800c3df26400340810f61000174802603ece0001c0800fd10426a8804a083105d00022c800604b84800a24967ec0012080003d1cba608012021974003406ccb4001e02401800c6081c8c10003e4803208055390085b88078090598000c080021db2fde08028711e70005c6bd0b8003a0802969026fac8036080094907dce88080062258021c0804a8700178081d408005150ef5d88022038d6c0044019f0403ae,
  0xef730006808060f5000ce081320800bcf04a57c82be08000e3dd4280800c0801fa5030208800a0800067076104800c19dff4001e0800779080a008074090855d00002880b80800815124e788008993c38005a024f8c002e036dc8002408004eb09774080360f530400420802c6907a6d0803c0630480072194c1c003e34c9e8004604b7bc004e08000e900f5d080c008005f3269490806e08006471d072c80f4080040f028c7480fe716a50007e9c97840148081c4ab0000e480c82d248c001c080064100bf7c801e080121f3d9c8080e001d54001da0808df5000e3c802e080050b035eb0805a0361bc0080080098f5cbe5c80a027510c0012080155f00f5288002080002f0962fc80c4080282100a13481885864840450196cc4007208025f902711880100800293080048b00b9b9001e4d97cc003608057e50018f0803808002f9080030101f9c1004608987c1000054804208003c7692670802c,
  0xa6ed14002405c36401040802ed3001a54814e0804ee90013e0805004cc00001e29668c00042b3c14001808051970051b48006080016f017880803c08275d10003788024323dc00032020d34000408043c7012f6c801e0a4778003245cb14002402695400240800b29077bb4807608002bd08003050346c900360801e0100aca4800607d940046a46493c00061467e0001c08af21d0000188002080139100331480040a7b44001a08001c9088c588058080008910e7c882b4080052f1c9430812a080032b0656dc80420cf4c800e00801a87003b7881b636b21c001e0800305877df0802807224000120bb14c002ac832c80032080288100238c802a080c4b70004d0801c080003b06c7c8800e1986d4007608092c5001a70800c09315c900001880387b4dc802525aa0fc011e0803103002c88801208218ed0000cc802008006d9011e5480643f609c00c6,
  0x11a934004608011ab001758800c080038b0055b0804408024cd001b68802808002810736088066042f3c00360810213001740804216cc14008abf8428000694ea2c00480805b19001cd4803e03dd5000c608eb5c008208958001c40528e8014a0577e4022e0223a8001208052c900031c804608007bb319a28811a08054b30083f4816808011a702e3ec80c812a8a40142080a60d001bc0802408c2d19000018800c0800295080036d023be1000208402c004672c150002a080bb2d00a8cc801a811a78000408182b1000540801e08004091e6d14803608012b500295880e00800827027a28800c08016f90cc0408072080156b1d069c808208000c70179e8803808012d101a13880060f0dfc00ca0869043000138801201f374044c1aa1e401d408076c300370c80040800a3104b3cc803c08006fda2b1e4807a8cbc10006a080611b0005dc801e08027550776a080e008055630011e0800a,
  0x80102b0c8820806c061b1800b408033eb0004e0801808003fd0faef0801e080f60d000abc80440800191048044803a08001a3025938807e08011a500501c801a08014450133588058d70c8802700acde8033c0801951015540805a184d04005c07d644006c08ca1c3000014801207ff48001803e7f8000a09bf61d00000c80081360b4000a0e10f0005a01f02c0012ae223800140809c1100f790805a08005bf0073c48016080052900393080cc07462800380382e800760e0034002008016a90186dc801c45bb5c00740807703001ccc804e16dea00288109cd000cc080121f00369883a8080228703671881200a0cf3f000008805208007eb1dccac802a080010f010e90800208000ad01bf64809403e1b4003008526030000b4812e06f7180052027e64004208004c1754fe0800c0800b1b001b188002080193104147c801808151b50005a480160b0dd8007a,
  0x63f0400040805135031b84800c080008b700fd480140921c150000348030291a0c001c14dda4006608000e51039e0827c1847e8020a01be7c019a0805a6700622080460976bc0032080ed00084080047f0ddd08802e0882db70000cc802401beac00602c4f0c0008084c0ff00003480ba0803e6302b88081442a926800100804ed1000cd8809c06ca20000e0b3e240024080ea850026d480661e7af000d207a0ec00600803aeb018184801057d644004e08001337f0410803e8a679c001e15bc6800580800fbb26bc38804e0800035080013d42417d04d6083a27f0001a0801008000710748808320080e61500284080060808747004a9c805421cbec001c10005c00600801b2f0065ac80420801f9d002610809c08814f9000078802013e3c801020803ad5000c44802808017230019148062080049300ad80802401a3a800100800b932072b880080813c150006c88034,
  0x8aeebf000024800c080521b02394c8054080470f02022c8014a4d8cc0058be749c00425a3e2800c2080dac3002fb480160800a99001758801465b6f00076081645d00027c803c0862ec0002055718005e06b9c4005a0922a590000188002080006708001370288ad00160800b237bc9a8808a08148d30010a4801e2e06f80026647c8400820800bcf02a498801a0800923084a04801c05fa84005c02519c02d408009e36d71cc816a2058c802ac02e49000d0080141b039c90801419f318001608004251de3ec8120080263b03d65c808008032090335a480820806a7500c918800803281800220d56b40002080016700f6208004080030104edc8800c072d80000e08003ad015604803a056c1000121cb36c00bc02f23400160800871477048803c080062b008250802a0807bb300606c802008003f534e484800413fb540086587e1800d00802a2f0820c8818e,
  0x30c140064080316703797481b8080134303e774806c08067bd00197c84980802c87010354829408009f50019348036080019100a100807c505968000808002c500cd2880340802ff500381080200d4e70000409f796f00001880660491c4000c080090701d4b48012080031309f9c0801ea130c400020e4a00006a080139301c13480180820335000bac80a80818613000c6c800ec91e1000048cc898000c0800449124ad08012081693300141c8060320c4c0054083747b0000fc801808139bd0001bc80022cfff000540698a800c41cc68000380803ab7044ed0807c037248007e080004f13d97c80c8080017500c10c812c5637a4028212dd30057a0a43e2700000c803608088fd00033080140801cf902bfa880040800517086b2080300800eb111c4c0800c08047c302a6a8804448b2a000180479300064080003b0dc368801e080078d42879c8026080220f010460802a0fea640004,
  0x50c1800422e12fc003c08078d3000484807ed2e9e0001244f9ec002a0824cd7000fe8804c0821b810004b0804ec03c9c00ec08259370000d4812c0828ec700016480041f602c000c080013776dd9c8032080112d00f8c080227ab3d400b4080003d053d2480080367fc005a8625b0004e8396a4005e0800139080018503e62900180807033007908800e03718c008e081c67f001a7080120997d5900002480c823f68405e69ab630002a080014b0ae65480440801549020164800a0800db7003f6080300738c000320800115246c4c80580807d59007ac4810a08dc4770000588220080017571fec88050051e38003c08001df10274080042ba538000271a694003c08020e300103c808808031db003e9480260804fbb0061a0803c080015d08001e701dc7900340812c0100078081080800a6703a53080060caa9400129747c0003288b68c0046029f10001a0604340024,
  0x41b840000a080682d015ec48012080148d1a9ec880064b8f94010e080277309daa0804808008f9004dd0802a0800dff008f94800c0802975020c04800e08003470ba5c8805a08001b703deac80520800445025cb080260804b6d003cec827a52c9b002240801c4b0078c8812c084152500005081f8080158f00a16080120812365000784800c0818ee900013480100800a3900335480020881a6300004080340ded68000622f7040012c886c80038081352f000f58801c131b8000120800053080016f0b3f4d00180800e95006bc4809c09ef34001e08005ab0523c8801441d430001c08000651ad048803e2ed7f400d039ab6c0018080da3f000ef480f60850e0016e080035f2d8244813e080062f3e3cb8800c08009ad06bf70842808023ef001d2080060801337018604801e0816a2300024880468e38cc002408026dd000a8c817c080012501203480dc08035710005dc801e8366e8000e31474400040807a0f001df4800e,
  0x81e7310013e080080818c970000d0800c08001df07c2988024045b5000640802fcf0799c880f292158c002a0876b0001e624b6c00060800071767078801603b33400320800b112e9838812a0897fb100003c806c0801fd315434480486e490c00125c2608001a035d440028080299b0101f48120080427300d38c8254cdcb4c0048c7ce1402ca08041bd01fe8880dc08009230482708032435aac000408019ed2051048020039b0c0022080406d00264080c839b350001007daf0008008013df0048108072056df400d00565a4005c08018fd17e0b4803a0801d41045ba08018080c06d001fb0804e21a0a40006080450504126880141d0da000acd58bf8021203729403360800971001e68800a0801e1700759c800208d760003c080b999000448800a01c0a4007e0f83b8008a095b5c00c888ea3400220eeef00098,
  0x8001b14bac08803208089cf0004248054023a7c00227604e8001e0bfd8400421989180018dbb058003e080ef9300080c801e08002e300e42080120d964c00640802d650066848060783e4c0018080adf90010d4800e15e9f8001603ec640014b8303c005806a85400081d3e04003011619400666226b800480803437012e68802801fb48005a3bd18c01b80800f0d004b74808a12a7f0003009d5de300001080b4d03f58037c080056518c09080301b8250007e20526c0018082e5400020800851139e8080045e84f8004e84df440044094c61700001480340801b470017948012477c7800302f9ad800242c38e000740cc308005e0813ba30007a4800e0801525007de08024a6e6c801ae127e8401280904ac001c04674c007e080782b0022f8824808162d9002d8880c4,
  0x711f18002a5cd3fc00320808411002ad080bec3f8ac00bc08060d90002fc804c2ea5d40014083386b00031480420d4878000c08007f701e3a080709df20000120800b5700402c801a08023c9011d08809a081036d0004448048237cb40024182b440066080473503ad1083000e097002a60328ec015002345401ac036244009c4abdbc00220801393000db080260800b8903b024802a0800d6900aa90800c43e68800422bd5f4001e5c7bc8001c0fd4a0005a237fb400a40c0af40012276140003a699864002403bd240072181ce0007e08000652a410480540bcb440032433d7800a20800fa701052c80ae0805dd7000388803c08378001de0275dc02b2021c600026074f2c03d20800463004210800608039b3004b34807609b39af00001880080807441000488800a0800d1f120bc4801e,
  0x80030105a90880dc28eea00206080018509cf7c8120080151700a34c802a08000596dc040820808001a500cf3080e08500f002fe080010f00d8cc803608021130239b880060fcd1400500c6fd4003a0800eb700c58880500a6b9800040800595009840807a0800dd5012254803c0340ac001c080002f080051b10722d007e0fc7e0006624d95c0044083c0590003c48010080005905bac4806c028764000ccff2940062086863b00014880e21442ac000e0e28e8003a080877f00021c80803a5074000c080cac9000cbc80900c7f9b700000481a858b8dc002c74dd6400a80852d8d00015480ac06e3c40134321b6c004608a3e7900007884ee080017502285c801608002d70304e080060800e7501de5c80181198d40038089aec700008c80ae03d598004e0e047c00640b667c00da0800b3f0082008004184c98000e0800a9f8749b4809a0800f67631b488060,
  0x8002776d16e8803c080006708003f103222100300477c000e0352c00007222b25400a0081685b002bec8002310858007c0e84a000240345a800080802d61016ec880f00800515025fe8800c0802063025210803a080114706b7b4833608002bd3e87d081260809929005fc480240801ce102a7ec803204ca68002a04120c00ba08004b10979d0802a08050d500044c806c021634003c0bae0c0024080685d01652c802ece6c88010215b3ac038a0804ac3031950800e08030710032cc801808000d3027904808208011c3069840805c0803c1f001508801e35f65400060800061036740801808000a7080067901745100963e0dec001e052e8803a008001bb01f488804e08002a5102f8480260800af3098180800c08001373da0688040125fb800080b744d1000008801208008330026fc80185d70e400b243c6e000500800ddb075680801c0819b790004388048080e6570001f88030338cb80020,
  0x7af000036080413f0032ec801039f2dc000cca77cc003c2e0194003c080900700f6cc8036476700000e0800a39651a8480d233dfc000360855a330000748300081e57500008c801e07c718000a0802cb300cd8c80540448bc004434af7403ea0804307032d8081c803be70003c194d08003c01a900000a0800a6706fc0c80180800a6100903c800808001b700bf8c8082080268f0e61d8803e072224002484d85c004608004c146417880660802dc704613480069208800054080095500fa98803c080058f021060802a080024103851480ba0800f4d681708800c14478000600800dfd0018c080320800239038fd4804c08005110036fc800840b6340256bdf768026a080004908000df3ffa2d0032d588f000640801a7d05dfa8803e080130d00b39c80b20802c0f00088882482610580094080003b0728d0803226861c00720407d8001e0806f1f0075f4812a,
  0x2e95e0000a081bc610002dc802a08000c1014f28802ac1853400fc0800335015c9c8014072c94002208096fb0004808066080017b080037701b2c500120802e3f03357080360800527019584801e080026b007e788006080a2310089dc8018080071f1c56fc806e0a2ee6300001083d008001a305d990830608490e700008480f0091d0400080f5a64002a08134ef0000e0803a498dec00320800e2727b528804001d958004408000a3022000801c080067f06cd68808019b548006a347364000608006230a92188078de17280014080061730d45080ea0811fcf00016c800a0802e0706a038804a25ec74002a0800455b77a00803415b8f80002080bc03001b34802439178c01fe1cbb500246080083f1af27c831c08150f70005f4805c08050530003ac800ca4062c001c081ea6f000f3c8032134660002804dfd000c608028ed00e1548006080599f00079880963da0640042082089f0004388044,
  0xd6a28007e0811365000e1c800667bf0000140806641000e088004080011924efd08002b31e74000a080003d4f67588020118108005a952ec4000a052590003e01ccf4010008012cd06005480c09f2e5c003c4c67f40074074dd40088048bf4009e0801e250008c8807009ff18021c080002b8375d0800e0e4814000608065f300d6e8803046e7e8001e07bcac003c0ae3ac002a95dd60007c292b48047609abb85000014801203ae980034080021d81c4508032192f44002a0cc4b800241e6b900010a0d91000560806fcb0054ec8016189e2800c80843cb700003880109b4618001a0f0ac4013208001bb28fc30803a08002b300579c80140820d5900007c80660883880066080021d011854801c053fac00200bd65430000048046080562f01bb2880bc08023dd00c800801603201c001a,
  0x800a9f0ec9408020080224f009d00807e0801ab1178234800a08000b50beb90802a049704005008845ff00002c8010046dc40032038de8003c235c00002e081e265000c2480442099cc0214021bac00120807aa1003ab0803c0479880024080025100c0f0801407d87800be17b0140006080d727000120801408042050151e8803c25f34000780dd330007e08000ef017764825cb19e34022e08006f7013a4080240a9ab8000208016b500c094804e0800cf7104a08805a9274f4006a0802065005a90807e08002a10cfa44800e080030502fc18805408006470c6b50800608000dfc26a3480760b3c8800c6080d0330001a4802c10af3c0078080011500fd1c800a01ee70002436df0801861b9aa400083920840016076f20009808087bb004cd0815c0805b67017638810240b82c04600ad8d4000208023f3004790800a0801ec7084fe4802a,
  0xda22240176081fff30008d88012d1383c0046069d98000e2209c406dc080016102b23c80020815c8f0001c0804608004bd0503f480e665eec8000c5c2f70001e0830fc004061836c003808001010c26bc801c49dae40030080597500d854801803bd3c000e082d32b0009408048021e300078383240000c08102df000358800a08003fd0340d48026028e38003a1206e4002a179d0000d2080149f2c838c80180812347002eec80144e0c740004037dc4004208004271e9bb8801a24a1e4021480b2240122972058037cab29a002549eed78001e025e2c0058080118d04307480720805917008c58809802b2680010080045d02bf9880902b32180012081474f00015c80200807705002a2c804608088f300e898802653083c002408181a90005cc802a0803b2d0053208022022fa4002608002590152f08028,
  0x3bb940042080008b08000c71091c10028081c6130003f0807e0522240080080096b33bc448016b35f380026080031307a53c80a2080135d0028788046499a9400900800fb301c74c805417f9dc007208005ad00d680800801d6500052080074b16767c8092154c28005e0800ed1035ea4806208103bb0042b880b4050140001c16f2a800060800abd0225b4801808005db007a64801a097288008a083d37500028c80060845d2d000058806a0a38f2d00000c80b0051f2c02b00800c91004b6c844c080074504587480e227e388013e30dd04006e0800427080079d003af100060c397b900000480102f2cec006e305e1800180815605000748805208012d10020948012054bd00042080b7910009b48032080575f0027e880a005080800740800565048760800408197690001388014029a1000100e1c30000262882c00123b76f8001808013df000ce8801204e9640010,
  0x802ed30018d8808c0802627000be08012134e64002a01ff18008461c4e0001c08007f701bfa88048080001f0d07b8805a2a425400320801b05024dc0805a1575c400e80825c810000fc81ca08005570ac8b8824601df44039608003f1037390804c08100030003a8802a0810b550008ac80140802ccf0075448022a22898003879b6e80064c72360009619800c00aa7608e0001e08d49d7000014803466b06400060275d00024080013302d91880180797b8002a01ae8c001402fe04001c080a86d001bfc8050080b03f0002d4802e0803d1f00457880180801979023e68803669161400c6c65160002064e9a000ba08000a7084e84800a080486d0091f880600800a1f002808805408001390336f08056068d8c005e080008305d0a880c22874ac0042080047f6b3240844e04059c008a18e19000ae08003973c0b94801208000e5040dd08026,
  0x10c5400094083592d000348802c01a740001808007e11712508052080078b0023dc80da0450c8000ca53b60004e888314001e0804f0901e51881c6241b24009805570c02c4080545f02b40c819823e9fc00f001d4ac00280856f290000b4820c081a6d70001b4802201aaa8003808fcc4f00005880100800f47001518802a0800bfb00225c80300815c0d000bf4805a0800053080064d067891001208123370000fc80ba051df800240800e57002670801e0801bc5013fec80620810f61002fb080040bb4580060b667a8005c06a09000940801459018558801808010fd0e9bf88002026b34001e0f9aa800460800dc72ad28480ce0813d0500023082320579e40542080121f002de8802a03751400360827c1700035880469e8134009008017f500a584800e52acc0005203aefc005a08a4b97000018801273a274006e0b3f18001008005f3020ef88048,
  0xae55c4000a080a49b0005a0801e080093506327c809e05532800700834e47000618803e122bb4010601b0c0000e9a025c000a0800071041250803c12e598002006ede800e4a5cb3000660804a7d03e15c80761155d800141344700034080011508004cd00d72900480814e0d0001f8803c054b40008002a940007602c454000c0803d370010a4801408001af1d7b4480b408009c7069fdc808a0801655275d688024281bf0000a30fa44002602843000fa08053ef00177c803808008f514305480fcbeb37401741eb80c026a0800c412102c881f6080016721036c82580800359265ac48042d4f808000c080028700e2e0805c080202d0053a880061fa21c00660800905945070802808003d73cc6c08012080018514c9ac80020cf698001c30c060005a080012500d5b480d8080097164d3ac801808000c5080052f01c4ad000cdd7804003c080016104a22c803e,
  0x83d0b50004a8801615bea400260806113008aa0802a08001a301462c804e9d63f00048065c20003008006ad15c80080100800a496e6ca0806008145f9001860802c272918000626fbc40018085258300007483b20cc67803d40800c77005c8081428caa5c00021aed380076104fac00022186d8004e11e6b400520800df3005088801e74baac00562b28200028034e9000a80231c0003c0801367001038804806f3d80054086e64100003080b4087f48001404390000100801d4b08b1a08002080059f01c83480ba0803bb90008a8813c08000c5080011918f391001a5b929400048bbd2c0006080275300679880080800293007118804201d1f4000a31c800008c07b0b80078080061f004ef880100806b390038b88374023270056a080091d17c9248018c6bf2c0004080092f004e5480360b9388000c0301200056,
  0x8008a5006618803208026ef0009f48088030cb40014080114700114480d008031c3000ccc81ee3f8d8002a60802f0500768480340800b8d004a6481ca03720801ae08043370290f48014080149900196480300801f9700523c8018080095f00485c80240800551007c948052080c25d000168800c052aa0007e0803dbb00c564803ccf7404007408004632713cc802208788f3000180805c7fed88001c0bfeb0005a080026913d2bc806614e470005a0800d013e277c80a41000071992a7c801005dda400540306e4001a08002f90800529004d090052080468b010a1c801408041110017a481902149140198080808f000294811608310c30005b08214ab2d1801980840cf3000048800e080010f080011501271d006c1ba724001c0804627001254802c226cac0012077ab00040080042d0053108008080175d000bc0808808006fb1495508090236490002001fc90009008001f308003ad01d2d1011e08137e700018c800e,
  0x2a27800220acbc0100000c802a084c4510002d0806c08002b30c2b68804808000ad0f1c98800c085c6fb000030804e2140bc003cb900dc001e0ad52001e2080085906f23c82100800a1f2956948034080096b24d044806c0805f2700aadc8200080014b08002e700fa9500c001ba54001203ed980028036cd801e208051b9033484815a0b40f0002c914ba800826d005c00120bd87000a2107a54001a6db1b8010e08004d506502c800a08022f7006f18804408000830aca60800a0801b31009564800606f240007e08030a90005dc806e02406800300813f1900162882fa080122b1d338c804e050038003408000c109b910804808000ef01a70080c0155e8000620805df1023d0481b008016750014fc80babe45880004084943900006080b0080015b035980802a080016111dfec800a6149e8001208005cf0032dc8066233da8000c8627d0001208124790001bc802a,
  0x9fc0c001202245800060c1614000e03e090002a035434000412c594000c080004308000e350240500e608f0df900005080340809f430004088002021664001c080179b01b72c803850a764001808004c705344c80120804f9102d3e8807003898800440800757025a8081bc080056501091883c00ade78005e080028105c16c80a20580980014dc046000180801597001690801e0a6e2c002808051df004c5c800808270230001248094080004703bc7c801e080026b5574908036080156b0062c48018080351d081264802a04f74000d20317f400e408016f92e6efc81c20826fd5000f9080f2359fbc0012080f223005648800a08041f300105c801a784700004e02d964003c53b76c040c01b2ac01880825ca5000154803618e93800540330d0000c03ee18001e08017d5023b7c805209512f700001880200800337aa23b8806c0808159000520800c,
  0xa00a8403640809e95007c7480445a29b400702ca54c007208d438003208007272f05048058166e2400260802ddf000668805208089570001ec8048080191501e72c800608115f100232880bc080043f0066e08018080207d12d030800c0804603001e08801e041ad40028080024b030d5c8024086754005c0469cc002a15fe18002208243af0010448024081e3a9000ffc805a0b19a800080802519008ab880300800ac1012728800c08008cb0078108016266acc007208001850be0e0800e08066d100023c80a20801b831badc0800608005d13c2ef4803008075d100770c802a0800c0700d4808022080048b0be34480a808011e70031d4858808004c100a0bc81dc17b6e400465f00e8009617e5b4001a074d3800303f2a980052062c6400da0829e21000080800c080028d007f58802208103a3002cdc801a080f7630050f0803c3aef0800467cee94000802726c0100,
  0x810dcb000138801208003f50074f4801e72cd38002607d2c4002a0816a33000118800a080364d00210c803c0808e630001a480e40803703023d9c80920800d2d4e3670803c08882470000388010080100f117fd8800e375eb400240841897000424801e126a88004015ba18004e080091d00a11c80380804efb001bac800a080444b03259880a2273d14006e16d938005e08060bb0007a480542f0de4002c08006650045ac808e334ec000560b5e8c0016073878007e080775d00606c815e615230040008002e30d16d08140080069d06e21080c608002d7080032900de95005a470ef00034080032b2a81a8806e03baf400660816c67000860806c08002690ae008804c080081503b370804208143fb00027c8060080159b1e4e84801808000bf29e86c804e03b760005c07ff2800460812f910000cc802c07ab9c001e054778006408000f1080042d02a0c100141a1d580154737eb00392,
  0x5d9c2400a208011ef03c0608044b5cd1800a0068268004e030c6c00e603f5f000d244bedc00820802ff500da88803618f7d40006029490003e021afc001208001eb080020905f59100460800bb900de2480e00800607083f4482f403178c01da032e2801f2042374001c0a26eaf00000c80362ca30000240805afb003f18800c08005f308016080780800b1101f770805a040d1c000e0800049a91ea0802408224e90000c8805498d7f0003a679644004e08010870789608012080385301d5d48006da33700086283a9c00e208000e501c4a08024080b2c7000348800c082b1a7000480806e03c754001208255ef001180801c0800dd3052f9880d808011fb00121880540f23700042080009503104480740bf8c4000407941c0012080055700cc18824e08022310026cc8370047634021e02e5a000b81f3050002c08134ff0023388028,
  0x3e18fc03780d877c00601d02ac002e8817f00006080150502f97c802a0251d000080804ecd011080801c0819c45000108802a02547c00d2a20030000e24136c003a0800409016d408044081da9d0000c881f2d503ec00d80804b070005fc813c1000035a3ffd480120812547000198801e08071ad00450c800210a518005e0bea34001a080167501e6b8802808008f9001ab88068828668002816f39800e422686002062e70d4008a080008308000a7024281007e0ee8bc01ae080016f01159880a4080020b00bba0806a06fe0400f06746f40018a343f40038c49c0c0010080038f4d009480020806b11005c98801c13e930003c07e5b800780800ab5002f58804406efc0002e037314033875700c0006080001d0cbc48803008086a700125880120800a312f501c8040080028700d7948006080064909de18803e0800511043124801c,
  0x3afcb4003408012bf0d18ec802408003fd00a77c801449306c001e0c95f8007008001eb04f5d8803e08746b30000ec80c00813adb00289c82880800cb31f49d4813208096a70009f8803468970000e606e3d400e4642a84000a080aa5d000798807e08029d70135848006080240b0075308002111d3c002e4d5890009c08002c5238a888014047c50004009f45000360801cb510770c8006080016104ddd8807e1fb834009c08017ff02135481ee08008bd00dd48802e080028112b04c80a807cdc4003c0802359009ec480142f120c00644c4bbc02760814bb10009a8809808150df0000c880160800f6b0013a4802608678650000a080fc0800c5b02bec880940954c002ba387fbc0004080122b03a3bc801e08007ed012978800c066e7000126b721c001a080125f08dad8804606c0cc00060800e9b116a008014080003508001af10dac900b208010210e5fa480020800515005710823a,
  0x23e5800840800059730000801c08020650022688038097198000467eb100048080003b0bb440800e22dd5c00d608018771ad91881bc08005a708006b900318102120802e57005dbc80dc5bbeac003c2dcce403c821f0d4001808bc24001c080a70f00822c801a022300002e08454a5000054803c0800dd36f2c1c8044080276d00068c8016080759700cc78805a099c0cf000024803230efe000060801a4d0019dc8034057204002a832d280062080227300bec48214045744014a08055b700cbb88038080198105a848800a03000c002c0803335009a7c81260808bf70003d0807005a4b0003e0802c9300090480660831b890002d88022097229b00000c805a0800265080036d016ef102e8080082300540081c45db9780036080163302368c80520800209080070900d549009e081bec300077c802ac02f3800460890a9300003c809803ccec002e0b01c0000c9cd308002c08000b53337108042,
  0x7f2b84003c089900500002c816608004eb005310816e0a5775300000c80e608051490029f8820a84f314001808018430013dc803a08002e7042b108056080024b01fa3c821c08036af029c248024166a6c005e1b95e8002a081c24f000b7c800e0800c6d0043288042037f64003a080059f034e00800c074dd8003201bb0c0016c9217800020c619400b437c92400be091b3000300baff00044029d88005e08006d303eba4801808051d300f15c8018080065363d53c8014080151f158ffc83be080344500c64880120808a8500246c80560801ab9000aa8804008001992dfd0880900652f8006608001b704d1b48284052d440052081e05b0001e0815e0800287012a348004080144d102ef480620804ffd005638806a080008b135ef4801a0807741000950805808005e7016e6080027b407c0040083544008c0b7d4c0084080089b001aa480180766b400100a8f0c0152,
  0x80a1050030f88028100005316117880ea08005d1071e148050080187707ae84804817ee5c001051aa7c008a080029500c69080060800a8b001524801e0e533800184f2ac8002c080375d00484080640a46b8000601b4d4003601c5000020056bc00012d3f72c000a085a49d0001f880120800cb50c777c802c080051102b07c8102080460100425880281a6a18014608f3bc000c2977b400220a98900006081b1810007bc8068080340f00cd1c8058143ed4040208514000ea080475d001e6c8314081d59f0002448030080e95f00065c80105b79dc006208197bd00020080e8148290002408072c701c45880500800577c5a9b8801e080136719a26c801825799c001c08004e19d4a84807a0800e87025250801208007ed002f5c805a64b0380016080529300063c8036080027727da40807e07544400087ff6c400e80800f310014048194080110504145c8024,
  0xa13e8c006c02d8ac007a2fbb6801660802627035ebc835a024f48004abefb5c001c0801d69004bb480021d80e800e40800515263ea0809abbf86c02480801ee304e26c8060080006d02851c806a08005ab05b9c8802c169c90006c26b9b8003001ce5800184b2ea800040800f430045c080a208009a300b07c80200801ae302ef4c80340800e210018cc80080b09a40060098474006605bb58000c08009eb006620800a080061703389482f07d291c015a0f1ba800623ed7cc002e081259f0003d8805408004e1c26970803c593e08000c080007f08003a101d2e1006608001070a9284808c0804a4500208c800a02a8e800020803eef023984802208021f100be2080324c5544001e01ad400028080139d005010806e64413400520805045000c3080c8044a200184080ac090032e8809c6ecbe002ae08006ad48cbb4821c0800b650039bc817a,
  0x8004190065f4812c17a71400180ed27c0018087dbe100015c8018080e35100426c80020801bc5002140804c080037706c8b8802608005c9012e848048082d0bf000adc801e080013d030f70805e08000f10ceb14806e2dd898005a0d7194006a0803d910013b0800e0806899009974800a081755d0020408012082888b000c24805a081925f000c4880080800e210a0b6880701f0fc800620801bbf10412c8030862744007008178d500012c82e4080341b0049fc8496080098f0b940080b01f2ca0003a063d2c002c08002e3004d54801e1d2bb800ac259440001a0801c550144c4803a417ac8000c0c4680002c0804c0700239880280ff948000e81ae9400400800de7027384805a3b47980044080052708c50080c03a70800030021ca000760a69a4004231da90012671d33c000e0815749001e88803c082b751000250801c08008334b0d988014064af00016,
  0x164804001c0844ec90004ec805041df34001c3069b4002a0a7328002c083c01d0002908082083832d00018c8012a88f5800d2080ab070030b48008023ec4000a02b02000a404c0d80024075fd0005859f9a000180f55b00026052abc013057eb740032b4b7e0070e0802383037d0c800c0800b7b005ef480d808009e306e6d4801008007370046d4807e084f0db0001e08050080374900208080d008000a310ede080500656c00018035450005208754fd00006c801808003cb02f84480420801c190008b88008170078005205b074002408198f5000a8c803208a868000c0802ec3000ac0802e0833b9300006c80240807885008cc480180361740014080a4b900c2bc800a111330006619c47c01a6033bd80246885094002e40c3b0001208025d9001bfc803e05b090001e080521902a47c80fc0800dd303736c8058,
  0x1bea800ba0825a630007f48094031ee400260800b9b07c51080a008407930002d08278196d2004c608014b108a6fc8036080a9d90003a880664921a4005408178e70002048042808d10000e0803b2304fa14806c05be7400102a01a400ce0800557002fc08012080356502d5ec8010082bded0002ac80903bc19c0020080570b016754803a01b0480098042ed800640945300014080b11100033880240800869dc1cc0803c0804357001ce8803c1b82d0008a04463c0252080121f0057e8800a080194500bed4803003d98c00fe08008512829088216081510f0001b4849c0802a6d09b22c80182a7734000c51957c001e0df140000e074894004221f32000066d6ba4005a080258108a02080220801eef005f94801208005f30b0358800621f204003c0972067000024801a08390890001c0806c08004eb2c0728804605874c00bc08088ed00a6f4800c,
  0xb0844002411439c002c3abcc4012a080958900058880240d2a20000208004e1019ab4801c03f6e4004a08041350262d0804608c0a27000024801a08000b3080013901f9310028080028d292e008018080138b01f530800808003777f544080280800805004fb0800202ecc4002a058748002809e9e8001a084c72900008c801208005ad010b7080460800cf10052ec80780800e71003d44802c080290301fa1481fe09256000dc1f01e80060080055143a088802c0800fa30038b080160c2b5c000e08006f100b9a8816859313802fa02adb4032a0802a650d3090806408000e5038b08802a0564e4000c0801633020fc4800e080263b000ca0804c6450a80018080118d2db088800608006fd2aac14803008010f30f62948012409638003c08001c10da4308014036a8800220972d3500000c8008690a7c0010080249b02b95c802cb774a4000a08111e50000d8806c0802ba5004bf080bc,
  0xaf8bc0052080569b0005e880560802947000dfc8078722e3c00467da4b000960760d40018020e5c0128345a1c00180804f2502c00c81180a7bbc002608039ef00ff38806a1a9dcc001809ce7c004813371c001808002dd2c2e9c80cc03603c004e0800011132cc0802615671c03300806c9b000bb481c20801e1702623081da08001f300cf7c805a0802203000a888004480720001e0800fa100a044801208042890012c0802accd284004e0800d8b002fd0802608002bd01e8e480040f83c400660801727006a508026080026b147e24801612f828001e5af00c004e080023308004c70118e1001a06b674000c1f0d74005a692da0001c08009233fd848802a080106903906c80200c0dd53000004814a08000d3023a80802e09675c00501af3b4033a0837e2500015084820807d3b0003a4808208ac480020080e6ad000118801e039c4c00b8,
  0x5f65800500841ff9000038833008002dd08003a900d2b9001e040dcc005208002a502dca88018080193300367880120804c1b009a2c806e02dc8800100803d0301e4688038080010d0680688030027938008402c57000600859d0700023080a0081436f0000f0804a080089f0227b4806c080185500135482a608016ed00390880bebef35c0036081d843000090805408e7d67000018800e080169706572c80460805189001bc0805a080219705b3bc8006211800001a8cd3dc000a3b73a800320801327001604805e080259d002bf880720f61a401200800b8d008d54832c023414002e6852c000c80802fdb003490802808008bd021d2080200800e4b0114e080820ab9b4003208005518fa63880403d83480056080199901093c844408001910109ac80a804ff24003649fdf800220c290400360813523000288801a5c7eb4008e080b659000d988036080009708004190323950062080048b029318801e,
  0x804bd900d1e480120802069107db8800c0649000016c499bc003c080026907b654800e080003b22bf40c04808032cf0325f0801808031d500aa808058dd10f0002008002f9015bf083c008002ab065bf080c60806673006dac802a01be3000c60248e400341a367c0242080079f0026c8817a080095f1d5c54804e26bd18003615fd64002e080005908000df041761000c0801f9900e448807808003050df728800c0802aeb009b40801e2fe49400601c473c001a0b7290006a347b8c00540824d7b00018c8078c8d32400f6080024b027678818ebfbe740106080006d9fbaf0817ca74ab8004e04c064006408159c1002ff4805c932f9c00220649080032080023b00643480461716a8038408177010000c0802c8dcb680028080017b080037303e8390002080049d07d6a4800408005db002f34805641a0a0005a0f538400dc08011590078b480200827b330000a480be,
  0x874c40016080014b00bbb0806203163c001e08110c90007308058080314501416080960a159b100000c801808028610060e48098080013d05b36c802e02a738004a5bfb8c003a080de6100057080060800cbb54d28480d4080082774624c800433d3a4002c080909d01009480ca0800851ae5da88012080a207000a74800208000e30362e0808e0ffa2c000801cbec0004218094002c4985d4000a08017b317730080780801aab0012f0834e0800125297ec4856a26aa20009608097b70031ec801406fe14000a0800083080008b02c179003c0800239080035f00bf41004403ec98001008005cf0dc7e88026080f517000284800a080045d1334e8804208000c10b445c80200b1094004e080025f031558800ca46b400040080172303e340809e89ce24000c080c655001ae4803c080439300a39c802408128dd000cbc803a3e1b28000208000950be12c800c040874006a082fd830003a8800c0820b3d0004b0807a,
  0x800c3100a14c80320801f670fcb38803c1d13a0001008007c30f3000809e0805b1f00dff48006507ab800d2080028d04219c80248c28a4004c08013d900f6cc804ebe93c800240805395009450804223d2dc000e63d97000900800455a372f080ea0800139080080f013425075a065868006008003fd0065b8803008964070001088014080a1290041c0802808362d5000390801e514e84004a4d68a000e2097295d000024807e036c600038080024b0c1250800a06255c003c08039250006548002080029304f0a0806c080285d0048f8803606661c004c0800da3052314800824811c0048080559700332c80520805dd3005940802a03d2cc00180299940038093c36700002c8004080a6d500024c807a31583000ca0333cc01fa1d62b8000abbe38404fa54c940002a20e82c0036080119b0036808016bdf18c004e0801615024a08800c0798600032,
  0xb7c7fc02dc08067ab008fb4807c2e4db4001a08006d90d54488054080002b3395808036159bbc00606edadc000a08002a52b4dc080180800ad980c5b08062080a349005d34808e080470500045080b408007090034c8806c099ed00084158b98005a080521b000534801e0e3a18000c08003cb08a8a0808cdaab780010120e5800120828af3000bac8024104a840068080023b080038b00b615001608012bf0378c080d20597cc0002a11ab8003c03ab200010ced30000fe1e0cec00340801cb50095348704057ddc00186727dc00600803f5f0003d480528c4f0000240313c8000e080055102a3ec80160669f00036080019147174480c20800e3b423c8080100836595000060800608000ad0193bc803004f7c400140800c61065c24807e0802c390011b08082080246b06461480a208023dd005898805a08001df008bec8012080001708002f90c411100500eb9d0000a,
  0x80037305c2b08032096c127000014803a1012c800026f8c2c00a008031d500369c8098080187d1d974c8084ce3adc032419eeec039008031f7060964815c08014400520702d8000201dbfc00460804465012a08801e0869f3d0000248032c65cf80010033258000c0868f810000f0802c3eafb800a609c39c005c080079d030704800ada4c00000c3b8ea800300fedd800620802f5109158c8058037ddc00140805f630007848036080024b030c80837c0800c73042a388306081008d0000fc80fc08001a30800305040e8540840b297400143289b4004e0800a850115a8804601c23c00cc0800185052a048036083660b00004880560808c5d0099048042080275f001388801e08010e7076da48016080008b019cb0802606f4b4003c080078b471c4c8036080a5cb003c2080a0087f78f00006080500800cb504fb808090165020001e08021dd002aac8028080215b0bae1c8464,
  0x809793005b6880187f01b80054a35cc0005632e904002807175400720800a851a38208002080092f38444c810c6ee404000608273ef000138807e085c5a500012c802a08092ab00a0988006080092b072a448042080017b01657881520800a9f0fbb84801208397e1000050800a025044000208020770012f880b407c390007608000653119c4813e1ac56801507ea66803c80810f370028d8802803706800983f1fb8004251c764001e08278a500084880120800fb3033404803408006173c60cc811a08000bf2b105882065c1b9c001c0800049080061f036d15001445488c004208012370049d8803c080015b01d5f08118080b20000608005290041648068bb9364005e0805341002178801808001cd012d08807a87bf240060100018d035da480340805cc9010044800208d87800280824643000888801808017d5005fe8801e080ebd5000e64801e9d8a80002008003a1011e408028,
  0x67bd60000a0d167c00420805e07021798803202fe24005205e740004e0800acf03a9d480d408061390038cc80120800283013888803404a1f000b4059f88050c08003b91105108028080085300b4608030080022d00a1408032887fd4003a02f748002c02c110002402007800423eece4005e08016b5044088805c8b97f003b408008bd068e88802408007135a9b608010025800000c080138700f2288062088609f00008c8064c4898400320499a80004080441700f030809008003f1228330800c08001a308001bb00ac09000c080316d054d2080061b56f400a20cf210008a09fb51100000c8054080cbb300080480320875f430000b0808808003fbc2d420802c527ea8019205eb2c006c25d22400480806607001f0c804c080652100030c804e0807781007638802450ea400012080ac8b005184803c080022d0100ec804408001e700850c8052080249b0009a88030,
  0x819e7d00077080180801c8d06454080420a0364000a160d880060080177b043f68811c08011d7001af0805e080214105fd54800c03765c001408ce3400360aba8eb000008802a08026050115e480160463f8000208045f700fcac804c08038d7065a5480ae08f909b000030800808026290449c0819208ffdc900001c80286a1cdc01beac805005520806c8f000284801c0800f070b7714800203311000160ea2ac004e0224880056acf2f40004080826f00ab0c800222f210003602537c009c08bfd9100002c80280c7ddc005a0491e80012072864005a0803029036f90800c0c80e800ce08010850397c4810602601000c0080139300153080aa540b440010081ad070000b4800c08007eb0252e48020961aec004e0800d875d8af88016196df4001808001eb03f4d4804a08055790027f880d008000950d84c881760801df901118c8136089062f0001208080,
  0x8009250df1ac80062f2aa000ae48d6d4001401fe5c00b40800ac116f70c80a60818edb0001f882de08005e7003e14802e0800859914cd08168080049d00570081700800b233d1d2080be080199300a37480021e9fe000820801c330046a4802c1d58d4001008005cb7b402c805008151cd00019480d275e6e0002e08000b38fe1ac8084080107b008694806c08012fd001fa48086052c780024080003b6a1530801c08008c3001ea880380812599000958801c0801a69001410806e7f501400f64a0408004608516400ae08003590bb2c0806c080004703eaa880020492a400b2080030104a880801e08003ad02c754812c080582b01eb0480a80fa94400020805873016dc88532b6504400bc15172c001e080051b5cf48080100843b0d000060808c1be57800780800b3f00b218806408059b30005d0802434c3f80014b2426000480226d0004203d894007e3b42b00090,
  0x80076107257c800680f8200050089ac87000040807e08279470000f480a0195b1c007208004550797a080a2080015b0df3a480140800445006c3480840800f07001a44805a08d468f000088804e08279d70001f4803623fc90001003fcf000200813919000490800a03486c001a143158015625509400284bb16c01a6080034706d700804e06028400460ada4800689759e801860800c8900f19c8064083ea4d0002dc84100810b95002bc4825e080144d0041c8802208001bb59613c800e080139d000bf8800c080325d004a60805e0299f40018033f3c002a038d60005a080044f00c8dc806808002ef0204d48010080009502d21c808a2c6778002a080041b75cf2480180bdb7c00360801c2b06c1988054080296503eaf0802a13b4d40024473664001208003c7017fd0805c0812ccb0003988160080095f017388803809cdb3d000008802881a78800140823eeb0006b08082,
  0x817acd0000d48028080181d002eec80500800167129e6c80540fb074001e08006d90114c88082b338a4000c27e8d400260a1f300030454f7000280800047036240805056ca2000c61d15fc00665ed00800de028e2c001c01bfe4004a080c8290002c080280800d8101f230802405bf680084080044f00c6608020734ea0021a0803b4501617c818208961801a80a85280276,
]

theorem S0 : RSFrame.seg 52999841000000 52999841997146 0x410400000151540114011154111400415410014551545115441514510414514515114415514514404554510414551555554555555555415415515514545545555555555555514554415555515555555554555454554514555555554550555515515511554555551555555555555555554555515515555555555555555555555555555554554555555555515555555555555555555515555555514555555555555555515554555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999840991808 0x0 D0 7619 = true := by decide +kernel

theorem F : RSFrame.finOK 52999841000000 52999842000000 52999841997146 0x410400000151540114011154111400415410014551545115441514510414514515114415514514404554510414551555554555555555415415515514545545555555555555514554415555515555555554555454554514555555554550555515515511554555551555555555555555554555515515555555555555555555555555555554554555555555515555555555555555555515555555514555555555555555515554555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999841 * 1000000 ≤ n → n < 52999842 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999841000000 52999840991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999841 <= b) (hhi : b < 52999842) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999841 52999842 RSData.cov b hb hlo hhi
