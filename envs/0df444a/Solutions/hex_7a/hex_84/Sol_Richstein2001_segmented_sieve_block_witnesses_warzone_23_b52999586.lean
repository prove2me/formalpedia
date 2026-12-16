-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999586
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:04.202232+00:00
-- url     : https://prove2.me/submissions/0e301689-61b0-4804-990c-ccaa2fa08620

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999586. Every even n in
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
  0x2532880022080164f004194808408526c90000b4804e08010c91be250803e819cdc00280800d038a0ffc804401fcc40006080042713c8d080060803c0d05290480183abd0c008a08e63e1000040807608004252637fc80a8080697100336c802c032734001660bb80001a08023ef00067c80640820f7500021c8066500bf8011009ccb8008a0567ec0042620900005a23d6a4047a0809d15001378827c08029ab01d560800c0866a2d0001588028074e08007403f83000400307b0003c0800209189be8805cce0aa00058bf32b0000c0802b8d000dc8801e3f0234005608002c5053930801c032ad8000c0800049043620802a08000e90db594800c1220ac004a0805b4b01c3a080340800257018d0880022418d40010b2abbc00180816a950000fc804408009fd00dcdc800494fa7c00740800b7b05b324803c7639640022b71b30163c,
  0x50a91c00040803b53003a44805cbf8934000c08074b900a90c800cab33c4006023b57c00520802b4b001578803c1ca79000a80800fe952da0080b4080be79002d78827e7591c40376188f10003c0800da3010098805a08000890800233030e35001208004d50800685006061000608019cf00c83480502c7d0c00366c7a38001038a19800b6080071f12ac6480482a962c01ec11db440024092a2c0030080632f00784c80be080332f00c2d08090080006d4e8790800c0801147003558800e0d99ac008418892c002805bbe4000ec8916800040f3ae00038103b70000a069624002c080033500f9d4800658e2c80022079e54000c01c32c001e0801ec508d7208054dca718001211c55c0026080014b08001a5075509014473114001840800fad0e60e883e4080090700201081a008001fd1488d0810c06de18000c0800097080022d02d6010014,
  0x8ff39c005a0800641049df8889a02aafc000a0a4fd0003008050c9000db0800c06c5b8006251bb6c000608004930116688064082a05f000060800608001390cd9a48024080554f000654801808bda19000054801a08031f702d578803c762550001e0907f400b4080013d00fd0c80de0c0f700006252dfc002a08029e30b149080520ccc84000c0800dd533e34c80628e2e30001c0800905003f488012081491700053480380824e83000f4c80120800313013a80804c04be580020080065b274a98805e0800ffb070c2c8042080002f134688803c024450008c0268180040768048007e081495900012c80aa3b1b68001e206ad401fc0805b8700d5e4828a0809941000340803408000e92fc628806c0811800086212134004608000c50b92c8801403d4c0001c0800305080064d009679047c42eed00016202344004a08021b3003410802202cacc0038,
  0x29275400de2ea1f8003a0501fc0006172d58010a2e7c3c0004080011b08001330194ad007805316c0044497a2c0042080020908ccf080520801d4b001dc4814408022b7010bcc82040800359051f5481381486440314080008b01e26c801801be5c001c0800061080009d02f30540020807f870005f88036050c0c00640dc404001e080011501b258800c4f605000080b43e0001e0800119026a94806a01c2900038081cf5b000320808408065a501f86880060801b050d7ffc800c080abb900319c82e60c59e801d608058d500584c801208005f36e219880540800e71002fb0800a0800b230134f4800608000d31097d0802c052df8000a0297cc00180509040038034bec01d20800059030660803608108a700465c800828d474003c080205f002f5480641348140014080ce7b0029d4801e36ae80000c0808f2d0005a8806c0800c2f004750804602ebcc008c,
  0x800347005bc8801a0802d9d00068c800a0800c5b473fd080300208b0000808004d5004600803a0b3e2c00500792dc00ae9cbc30006c0b7ae8005a048b5c0018177ac400460805209007f988032a5ca3c0018080028d04f12c8060025654003608dfa3f0000688064cd07400018080110b164430808c04928800060803bff0004dc800c08029d5035534801ea485f8006608026b304c5ac801c0a3944001e080480b0055c8800232d404001c080086901082480a408037df0021bc8004080138100d1ac800c0800e716a020c80203a828c001e120a88004e02155c01600800f5b0f237c8368145b34021c04276c00be0810d0f000948804a080179b004ebc802475a0ac00180d48cc0028bb4394002ad07b680002089d07f00001c802e080345501a5c88048080d661007c38805a01c3a4000e08000a3297a18804c08039fb0550508026,
  0x844abf000450800808002230f7100804c081fab7000138801a084411d00016c80960800bb700567880120800f1714e9248030080856f006dc48016046038003c0707a00006035d6c00200492dc0028244f14008a0854901000030802a080178d01179c802c1dcaec00060807dfb010b588028318cd800f8080015d011fd88124323bb000c04bc330018ebdfc040004080004f08006f103f3250024ced984003c0801a5102d384801201ddd80446151c0c00de096220001e320a94008208042c5003ba080922eb88c001208c6a80004080ba070023d0800802558000161bf324005a1205a000260802ba9017584800402b11c00620800a13c2f2d88010073128003608001c10218ac801a0d5c6800be2a02ac008408024b50212dc805c068ffc00880b600406783e3d9c004a08005c9742528804608178e7001b3c805a,
  0x800cfb14c91880ee08020ff03ef04800e08009070019d0802810000110800013201001000c211bd801ac0809f370080b0821c0f108801200802573000cf8805e08014210052a4807808c544002c08002d7006c4480a00a0f1d700000c807a2db720003408006df144e88806c25cce0002607bbb400fc03050c0034447b34001e080dde7002d4881520c8e4c004801ce34012c0c1bd401d4080cbe90012ac80520446a0000c0801e0108e9f8807208008bd19464c807a080015d0653b08064661368002c0868e85000070802e0b8d1c003607a1780026282afc0016080074b0ea270802608064c1018fa48012080017b00b860800408002a101d5f8803c881460046ea9ce54000e1e5f08001208068d70019dc808e0249d8010a02d22c03c44596540060080cbb3000324802008019cf00c364800c08036af002dec800a068820001a08000f12df874802e,
  0x8005573b8e34804039edb400900800b11003e348074080b56f0007dc8582036ec80090080009708000fb03825900a00800e210827b880060273cc002a0801f4b0191b880080b19e0b000008800c0b6350006438a5b8002c08002dd49d9b08060081c7fb000190804001af10003c0814783001ea8809008779800e06fea5800fa0801d3f02115c80060800c9d097bd8800c080065b006ea080d2352794002c053a040010080c9df000b04804a08031910017b0806a08a3b0700003c803211ebf800be0800a1fab5acc85407e64ec002608001390800449020391000c081ac150008f8800a09ed0c000605c0580008080576d0019d8816802831801000806d31004c9880a40801d69045e5081c8140240007c080836f00082880200810543005938801e08006650de9f4801c45b25c00540806b390037bc80d8081b41500008480b008636d100002c8046088f699000030817602ac5c009a08009050b7ff08134,
  0x37ecc032005cb9c00e2080024b080099b006b290026080008303b6248114034994036c03993400a6080033d0d7eb08018080b657000e40801a080191502b0ac80040d73040030080010f080013d1417ed00783a7a0c001408136b10035cc80280821385000bac8006081dcb7000db0800219e0c4002240d118003672959400722a7a580014450d90008208003131824e48002080503f000878807e79a89c00962e6e40004e080335f004c1c8108081f58900063480280804f63000624850a08037f706a2f08002080db910001648078080036d0040dc80ae081959d000560817808043a500045081a4064518001e8ba964001801af4c003c9078540032080142100cbe0800c08031c3036c688082080018508005270192e5004408008e90410ec802a0800397733fe8802a20b3ac005a08009a3028ae08024080ec0b0010d8803c114b20000608001fd00b084804002eb84001819815c0020,
  0x9df56800487fc9a8011253d36c00201a41cc004e6206980474156e20028c0800fa3053b38801402b8e000900800f6703ba80804e08003b3bb9fb4800a0f6a500020080908b00bd70800a9734c400380806c5f00dd54800a08024c5024978806c0c7620014015c860007008002ef1082408012c660cc000c08010e7008a848032b635a0012a08055b700039c8020038234000a5738e800141ba2b000401f37d00026bbcdb40016080283d00b6e88026080025900be3481060807105000300859c118168000a080072703431480ae080094d00bfe8804275141c000206b690001e775acc00b404c04c00761e2940008409b295d00001880b608044c9013d7480180803925000c2c80660c4630000a01a784002a314cb800a85ff2f80032080024b853bbc8004080229f017d84803cadf5740054,
  0x81b3fb00037080300800301006610807e3dcdbc00220800089088650802a080ba250023dc80680cb4740040080832d002acc80181888a40006080008b08003e503bdf100d208184510000cc8032041f0800520800b653cc06c80c25569c0000408007450338e8802a08005ab0463d480bc0800e7d002d5c800c080091d03157480160818d750013c8804e080016f011cc48036080006d06576080600800d2d023be0802c080457d001598809c05a550002a0800df300121480160800b11029190801a1befcc001e167060000a0802b6903a9bc80300a7c340132080815900c438863c08058d5021390810273b264000c02c2a40026081263b00096880041c5c600044084b97d000208800c081533500038080764fb4ec001208004cd008190804801ed20000c080121d01093880320223c400240e05dc00241c87b4007c0803ec3010b248056067870004e082bfc100047c80060532d80018,
  0x2cf85400460807cd500ad288036082f5c026c080169f02de3c801e053788004621e31c001e037d10005008003a901195080de081653d000154801e080ce470001188028a4b398005c10fff000ca83ab7c0012058518010408005f3003f108006081799500056c8078bab8c400244dc864004c08014e300be8c802c08001f70077bc80400a1cc4003e050b40040e081b82f000a9c809c08001331077bc807c27ac7400060efa48001216a39400f00d31040008080013d0178f4829808000590800175033e95012808003ad004c04800c0803df3006afc8006080031308b1b0800a02649c000c08000613ae42c80a80800653003564808c062d8c000601e850000a080fe1d003b648026051f70000a0800821058014800c01f224001e08616d30001088044080187f0131c081840808c9f004b7881c4c9b1b00418080039717a48080b6080a6ab00b2548012,
  0xc72b74004608001510cd92080020230ec001c08009850385d4805603d7c8001808009ad070f18802e0809d150006fc808c043514016009cd740014047fcc0054154a2401d20f97e0015e0804eb30015a480160329e8008408008e100f330801804d7c0006801d5f00028086fb57000120802a080202d13c9d4801a080078d003c28803408503bd00003080662f309400180800f4d2dd83c814a0801241034f2080560800d5500685481a2080010f0800257010a11005c1a96a800120841ecd0004fc8016028ab8002c100008306e210802451ce1800961314d400e2036a380018081de130001f8805a1e9a5c004a32d6a0005403e108002a0800abd01342c801c0801d9f0007d4829c836fe4003408008a55fa054801e039c9000381384a000cc0d406802b0080e93b005898805008066410060b8800422e780006c080e4c70005888002,
  0x56fae400620800137080036d00e38100300807d4500ec608004ce6e380008080006d546de8800a080517900396c80120800d79003030801a08693ad0000ac806a307a280026493c2400546de80c019c08015d70028d482540986d40030d7fe1c00720801d21001ab0801e399c94000c9547f40010094c14004e2996a00074080392f0006588010d0edc8002c07f040043842de50005801d9a000500800071066e8080dc35a85800b008231bf0001588010bb76b8001a2aa904000a09150000303e202000f608034bb0073a48326083fbc5000578800c4ab030002e0e45c400360800d0f19f5d8808008001fd00a6b8800a2e69a4000c080017b01686c808401b09c000e7c8b1800d608948f1000024804e0919b0002029ecf000100804d29000cf0802a0800dcd4900d484be0f92c0006c072a58001e,
  0x801b4f0046e080504800002ad4be6c2b602e6a4007a08005cb003fe0801262831c0046061f500024080012503ad8880b6080033508003b30173a500363f06500010080067900c990800e0c03a4005408052c90090bc80160800493031740806c08002ab39adb880d401d740008e08000b5015354825a080130d1aaa7081cc08009f7004e78808a06810c0062751c00019e08f20400ba04853001a80801039002400804208007cf662c7c802c0830dd90003dc80103c828c000c074afc001a0800065498c08801e0e0264003408032990005dc809e0d0d78003408228b90000f0803e08003a9118e5c800a080071f0031e0803012b8800036041784003847a70c0022085228900012080bc26373802aa0833c0b00075c8332080011904741080ca08c581500002481bc97191c003844b33c00781d521400ba0800ce301a59080b20dae140050a432fc0004,
  0x8001a502c5ec80020806c8300d4c08060080010d949180801808052c3000530801c080008b3b2518802a0c4e8400960801d3509e568810a0bd5a4024a6918f000bc0800065080058f06caa9001c08000131b77408012032bd4007e080021d014e20807808866e7000030813a08002098770fc818c033afc000a080101f01e7508012568df40012c0b95800320800d2d003c14800c080cee30012a4801e2d47f0005a08002330387ec80a038cd6c002a0820885000a68815e112b2c00540805c0b00081480f6080cbd50009b8813605756400e408220850000e4800808021a110267480280803d91012e1c8048080f40d002c64823a080009524e22082b4081285d000928800adb71040008019ed4008808019db161274804a444dd0006cc5ff080018034d38001808001af04a2a881da64a89c0058080c9eb0049d4801e084cd63000078805c12916000660a147c002e080028d08c898806c,
  0x80127d00d0208062523de4000a080094f0df66880069213840044b9e1a4002e0e590800f04b6708029a0803e0f038c0480c60800685125538817c0813e770001c0804604adfc0084080131900c80480262ca5200208094b981000030801a05947400364a34b000a808009a908cd20803a01d25c000e08008275f7a70802a3ddf8c001e0bfe4000062951bc0046bd562800124cce3c003c888504007a08037a90007a8801c804ea0001a080bf87004c6c80d00807879015c5480260802ccf04fc40838808001df08002cf025d11009c0a552800180d7d18002c080038f00c010802e080042500ca2c801a080acf70033e0803408000ad038d7880060829ad700018c805c0802eb7005dd480305876ec0006052c580018acc018004208119e700034c8024065fa40058284d3c0518225f14004808010a304ca9c80060389500046,
  0x8003c74452b0802408039af02a788803a05c04c000c0800c9106c69c802c08003a9014cd4800608021b30babf88030080a27d00b7b88004085c65f0002708020081fb7f0007f0804203f3a4000a0800593008a48802c08043b5045200803a1254b40020083029f0001b4803c1c0f9400400800853058f44803e0801e0716dcf88018032098000a080026501175480f0048dbc001e03178800181485d8004808009770c9d388044080f0010006d0802808000252d74a0825a0803eef01d5c480de080f69b0003b0803a0800ffb06776480185afcb40086079ac000a2095fe4700001485160800c31002270806608030b903da9c804e080044900d418800a0c771c0006a5b178001402692000420318a4001c08115e7003234802a2dbf70001e08000a3036f54807e0800923009948804805d4980002080630d005dc4804608049d3008358802408002a100b130804a43d8c4009603ab500088,
  0x80011900eb50803e07f81c006a9834c000240808da7000a98801e080317301077c801e088b0000240808927000f788054080102151cbd080749e38d80030119a88006008027d10011c8801e08001af4765b480360679600054080026b080032b00ddc9001008002bd0800595011da901383005e80144bb4760002c08042730017d88022080385f0007748104026af4007e08001515b70008070476b20001839b3d00074080245f00f84882fa209e240138049fdc00240804efb02338480a203614801b005d1a800462127fc00246093fc000e58751800a6080062fceb47c801808ba8270000848012080b8070002b8800808065c50198e8806408039bb03b5b0801e3c012c004a054080002804b510001a08020a100580c808408037f1000a9480282f30340096080012500c43880303305b806fe97320400b4080004f04138480402b8bdc0032,
  0xb6690000a080092b01beac80e40800cf10094a4801a080009d080016f052181000408069c100b4a88066105a74000808078ad0136f4801c080030500747c800c91140c009c08044c9000984802008005e70c1534807031b18c0042080243d021e10801a7bfbcc01f20805e13008c4886a60800859080092f001c8d004410498c001601a118001809fec3d000018806e105e440004080018508ac84802a06ce10004e080cac900015c8078090a57b00002480120cb340005c11a688000c082dfbf000170813214b93c001c161bd4001ec1db68003608006a3054d7480300800a6fc5709c80084c6e34001e08438c1000080800c08024b5009178801c080017f0e98b0806e2aa804005a08012c10044e0803406f5b8000c27ba6003b60803fbf02412481960817b910008b8801e08004c102211c80e6cc9b80037c23a52800022de7dc000c0803c5b01508c8010cc2004001e,
  0x2974440030080050b21db9c80364c9470005036b510007008008ad077f708018c5e7a0021c209178043a02202400120b51500018ce402000061f7c5c0018084315f000094801044e52400f6b8b558001e04eef402520808bd5008a188006080148d00171c80145bae9c0046080143b018dc88014b634700076080ab01000d148056080008b0800827021e1900421db28c00360321e8001008008bd016ed88036426cb4001e080004f080040f0771c100ea0800eed02a1bc803e126490005408001cf797eb88018430ce80006080064d0f5be4805208002cf537168800e0802fed02c084800a830a78008008001f70224d880960800c830148f481aa0a7f68004808023290006b88262720894003e081773b0010e8802a081325b00088c814a080061100fe00833c043c580030080e9d70001b8804608020890062ac801208008ef020ce880424cd79c0032,
  0x3557ac002a0800241007d8882ac0810f610050d081fa0c756400a6081280b0000f080265bbf1400340827ccd00012c802c0805d5b01aad480a80807e2b00ebf4801021972c023a11f280008c0e0798002a14916400040809f8f00078c80140800c5f0065bc804604ae3800420800355085b9c803c074d2400120401880174080107b07adf0800220285c004206c66800de08004695fb48c800c08267ef000f2c802a39b4e0002e08000a308000f102dfb5001eb2cde80002080b7d30005e48060340d5401ec0805fcf0017d4821c08004c70062fc80120218f0001e08039b3000704803608004a901cb088064bd8460006e1ad994015c08002e71f90dc801caff6bc005c08004072edbdc800a5669b800de0385ec00320809241000368801e01aca4002831e3b4003208005770700d8801cb6724000120803c010512dc80a40cb53c001c,
  0x802a73001368803802b85803ea03319401fe0817ef9000c588166037cd40006028290000608012370010a480200802291001d54809473c31400680c160c00580802593000c54806608a38e300009080ba5f823c000e0794c000040801655001de8809c0c3300007e059f4c00080821b9f00032c802e09052ad0000488014042cb0001c58c3c800480c565800062089ec000e085ef8b000080802408008ad026db880940811f3900063080180806dc300066080a2082f0ed00020480e0080263f0c09ac818002f6ec02940808c9f00020c800cc8095c005404cc7c0004080045503cb64806013c5e4006818c56c00662987b0000a081a7af0003e4801ea2bc400030188d600060080038f006960800c0802ea50009d8808c022510000a01a16c00180eef8c0032080095f0023a8800408003f5018fc080387f3f30003a,
  0x661f000640805b870020b880240801813058c20805a12f5c4003e082d7870007308064080001d0ac788816a0802e6f01c22c81ba08a3079000060818608001d3008fdc806c15251400064f611000de96567c001813ee0400140800779017fbc80a60c3690030e0802acd00a6648106080ef27002358804a0804f250076cc80040307bc0032ae0b38001c04ffb0004a0800049b3777c801e085f9cf0001a080064cbcc400120800b23029c50800c080026b0070a8808425f6f002c8088d2db0000c082b8080007f0d197080440804c67000458809a0d66bc009208023c9016510800a0806f610019ec8018088ac4002001cb7c000a080043f1638d880120815f3d0002f4818c3dda8400360806e33001a7081b05d7830000e9cd34c000c2f9e3c0070081032b0001bc80020801345001148809a36b754003e18000131992b88036d615fc003008070a5004c64800a,
  0xfb524008802a4a4004a08040eb01ec2080180389b00066055ce400a20c65e00084080032b033598800408006831a90108050080766300029080a008005150342f0823a08111290035dc80cc05ce7401f239d500000c8f1438000803572800960807859000ba480460fb220008c08000650a5898803a09f6240114081d93300024c802608034c906a1e0803c6c206800580811cb30025f882700628c8001a185ccc002a08021e50077f08024cb489800725a4b1c000a080580f000f908044081f8cd0014c8800c065470001e080158300541c800c08001cd1fc1fc802e08003a18c8200806202738c02be0804de101b1c0836061510000220805bc901716c8018080154910902c801e01c710005c0800b4758e9c8809c08075b50038e0801c180000726ea88805408014cb040f80803e04b4e400546fe05400040800a39001cec803008001a5016b848002,
  0x20b9800020809737004e648010a39adc000c0800c95001d4c800c080009508001a313f98d00081194140016087eb8000c08026b300312080240d7028000e08036ad03cefc806a066eb8002a08001c104a88c805a080089b0043e080d8082a749000d50848e0829a890008a48004092d5ad00000c802a0802f41000d98802a0802e0d004af48008094ee73000014801e0805d4700057880280800223016788813810db98002405a330008408049030074b8800e927f940024022a74009a0de2d000e408019330ca2a880140800f0d001e4080246e89b800185e3978001e1503140046080015108003d7041d0100803d400000040800eb7034d58814a03126c004a1c3c9000d2080f2330001948054050a440160137ebc02e408722650000ac8024080057704390480160ac518001401a020003a0749dc001e0800a613cd4d080440800409041c488066080850900c29c80cc,
  0x8002bd00727c80463be4700036c701ac00600ebbe4006002457c03ba821fd003b6081234100023c800a0800b2d045e1080124538f4002a038c58000e08002ab0102bc804c35a2f40050266a14004c08091130006cc8032080005908001af4456d9019c0807d8d00369080420803d430066b4800c0797ac006e10ed4800301293f80004080298f00f8d0801aa395a4000c0800119080022300dcdd001e080025100bc488018040228001208004d500b5b4805a0802d71004700800a08001af08001d30a8f3d00443969bc00160c1c380078060258007a17c3cc00a6080157d07861882e4082199700014081b60803d7300c5d482760800b8d4e2c68804208095ad0003a480223ed12000380803ca700c41080a60813c93001a04803623c0b800ae20ac6c003c32c4fc007408469a900032c8096120010000608dfa59000014801c08020ab0008c4801acda7380088,
  0x9007f8004203027c0020067214002a0800c77006aa0801601c914000608003f51b55088030376878003e08011a7000e9c80360828529000e20803a0803995001344801a0801df5002ee8854cd0c42000040e80c80006bace4c00061a388000e408c718004a0800b2d11968c800a0817f9f000cf0802416e8e800b608000430800095075f4500040804dc901079480140b43c400245378fc00340275ac004808028bb00075c8042c7b708001e080040f00d05c8014080c01100337c804082b534007208d7e00072457c1404ac080011b114e6c80ac080207700227480a408780490000ac8012080023b0f4820802808083b1014df0802a0800b1b002b14807208000672d16c8801405d5900088080060d008d60807408006bb1abeb8800a08000c7022ca4801e0867180002bae7d400ac11f13c001408014b10012bc805e040338000e0800a7f02b30c8138,
  0xd0a7c00360803701028cb0802a081d8730003848050080011b06dc048054080143b00c064807c08634c90001d48036086767500009080122d297c008a95be48004879fba800140800ad904b50081a4086c7bb0000288040080279d025338804a6f08a4002208001d33320a0805a0800e9b0089dc8008080f2410003ac801c08035ef01092c80ae01c15800d408070ed0003a08328080002f2bd1f0800208010e7002ee4811895cdcc001a080b393009c6881020801ee300097c8034080023908002ab012a5d008008007ed00455c805e080b5df000a80809208044fb0139dc80281ffe2400364cae20001e2493e400060803bff0004c8803808033a1000518802e0800923b989bc80ea08005770838c8815e080274d01cb04817218000172b57f88038077a88000408002bd04a0a08014080079d75d448801002ce98003c535b600110080083301424083664c38c400461156c80060080280d024558800203190c0016,
  0x8011e7005e988014082303b0001108024031e58004e08040a30017bc804c01ef6c003e20af08011883b87800141729600370034080012608777bf000174801e084f933000048800e03ab8c00e208000bfa34118800e0f827c0060080bbf9002f0c80060800eb900ca308004c1ca8800422d0834009029c9dc00120804c2103bee0803e2aa39c00b208000e94dfe80812e67313c009a080011b0b703080360804ea1008514801408ae8c0078823b3400a20802b4b0af1388558080042d08004a300a1c9000a17fff40038277b14002a175a20002808003d7034530802a080281b000bc480e4080201100155480440d1e04003c0802f2904756c807001eb04001e279228014408147dd0017d081340810271001738801c164a90004e156aa40050b0d83c004205957000600af87000fc080015b048e78806c6602600022,
  0x510e40566080011b9e27c8803001daf8004c0dabe0002c346ac800520800f7f02882480e0b4e3cc002e083f9590000488024080094f01518080020bcb540048080cbb9001244801e2452f0003a170cc400143b087c001268cdb0003c08004cfc57da8803aa03284000e08011d10f60f880580800ed100d3688002081be870015ec805a08013df057280800a0801445121d64801a0713c800360800a8504166c81540d8954005a1a50b002880db7e0012e0649f40076080694700985884e008011a10062b880020800b933de5b480520801039244cb0801a04f38400820dbb880014080006d0d49f08016d3ac34001408000e91386d480041d816400421aa09000140806e75009bc8805208740e7000174803208000ef03e2c080060803aa9002104802a0a4060004e08004b100d1d4801e8315380042080139d011ccc80360800139029d2880a0,
  0x81014b0001c882be0800d0300111c837e080222505ff7080260e3174002464ba0c00240804f2d00032c8010080be9f00012c801e03040800320af99c003c0e836400121787d8001603951c012208005f300737880041430a000140b47b390000088004080293f01c17080540801a9306dc9880209a199800540661a000226d97f40044080564b0014b48022080018d14ef50809208767c008e706170016a08008a523b13c812a3d9b78013208285ad0007a4824e0811f590005f881b003af4800b81959180074080184302bf708004080021d6436c8807403e3000052082cb130001d480440801e4f08acdc802201b81000180814b87000120801e08017b900204c801a0800aed004850805ebc238c001a0804dd702de0080124a782c00288f9664004808001997f3bfc80501cf85c005e53d06001ce01c23c00f8be540400b8,
  0x805afd00d1a880040801edd126930800208007730d55fc800408013bb28a45480184b1614002c080260b01b994803030230c009a2d18a80038080065b002c38804e0ce195500000480f434aacc001e08001bb067de8801206129c006c080663b0075b480320848f05000238803c080022d0219e0801804ff70006cb9d2c8002808007370403088156080170900678c801a085ada3000088868808020e7012b88802008307ed00050880480be47800280800bcb1d5ab8810a081a22d00008c8022158fa000260801d7d0090bc803a08001f303a020805c3d944800300800f4f0aaa28805e080166901d784803c081202b00054c8050080b8eb000134800608001fd0800241059a39007c08000fb080026503fe11003208070cf000a84806402486400920812ac7000320803608105bb00029c80220800e9b076ad080380a22800042080068502399c800a0819513001158806e0801de104973c801e1339900004081fddb0006a8808a48903c02d6,
  0x80df870008f880102e2a9800020800acfa67ce4801c08f37c003004c524003e1d7310000c437d8800a00816025002a488020d40848000608dfa4008e080015d271470802a0683ac001408043f9020164803a14bb0000740800371027238828e03364c02460a6af004862d6ddc00b20800a635af00080140801f7b019f2880160815d2b000144805a08d34b1000048800608007bb4562ac80060802c770197a0801208056d500422480240800757002afc8002080061701027080580c3cc000184ceed0001e96f75c003808035c3002e84800a08136b1003db0802a0594fc002c0805ffb023954802808005fb1c29e480120894be5000030806208061b500c0bc800ab80b78009e7399f400a01594bc00721c53a800f2b4e02c00a86bd86c04ea7ca970039c7ab608000edb802c00040f3f3c00020299b0003c,
  0x887dbd000030801e0800dab01b534805a22f7a0000608000a7137a5481160800755009b98801e89a46400287aee6c00fe46be20007e4b1384013c08244250011f483f6080696b00d44083440800dc90034b8802808169d30001088012daef8c001a080166f2ce910803c08012b90ea5a8800c080b71d000c808040a04d0000500800125010de0806a0801ac900396c806e08d136b0000508016081b47300072c80441800005db527c80b4762dfc0016080050b006b2880060801ec10698f4806e080004f08000b5132e810022095e67100000c801491a3e40006599a68004209179c0058080043f08004a900aa1d00e6080f0770000f882ec08000a7020c10800808c451700002080ca0802c2304527c8044de268403ac08034f102795481382196fc00a208350770000a8800235830c00100e3a6c002a0800f6b0472808044033ec8001c089eb730000c0801e08001bb08003d101aa850032035320006608046e5018e5c8036,
  0x825ac9000390801e0800125232a4c800608006470360a8801e83a7140020041294002a0802d1f007b6880160ddd0c000608007d30394e080260811fe30039ec803c3928ac00d6080028700ed90807a08000ef08002ef04832d031627b85001c2090008500002480ea08000610f7b188068081180d000d2880a60dc74c00ae0803d3f02e5c08030080010f53976080b60801619058f7c80a608028ed000888802c0800cc7001250806c1030d800b49972d00018080a44d0018e080180ed91000282540a0000c0800ceb10a29880121062e400c2080118d0023e080060362bc01740854e7d00008c852266ba080022261384007e080018d7ab7b8804e08074dd001ca4811693ba200046ce70fc00688488cc000a0802597012e70809e531f34000c656fec005e08004eb004fe080548461f800020804bb500731c80940800b230048fc80620802e6f001388807808024dd0007a88004,
  0x4821b8006a3c468c011034a02c0012080013708001b1077241007223c78c0018037b1400340268a4003098b65c00aa08031270035f08064080003b08005150800b900f22e39fc0544080463d02d57c80360963900048080011b080051101332102345bc9c800d808002cf1f7b98804e082726f00009c800c033ec4001a0b43200054080b377004c58801208126d70000ec800614e9d8001e01e47c0070d49f7c00300800071222c9c801a0802beb000ad8800a0d797c000e0808f9f00317880100b96e80014080c27b0078208006bc1b3c003c0dce4c003615173000a608000610265d4805c0803805008dc480521c7a18051e023abc01b6080548f00a2a0839a080062f002a5480680809c4d0060d4800412acd40006058218002005b388001c08021f5001530804a08236930001248012080a5df000578801e039d3c000c6f9efc000a,
  0x208c0004607374c0006080009d080064d01e919000285177c00160800aab002e9880600801253002478800c08008f5014460802a5ac414006208027b30006b8801c0378f0004a080027708004a9009b6d00342b6f8c0120031974027e08024290bc9f881980524a8016e104824004608006c500360080501d55a00006024c5c0022080475102a090805408551f5000228800e0bb55c00460802135046bc08026080103d00a94c804639c588002a4294a4003008005ab082a64806807929400540801ec7018e9c801e080ed5900568084de5a627c005002c0fc0088081e973001914808a080003d080006db2bc0101c80e4b7001d0c993b00004080013901bf18809c080075100693080240800a93045348803008039ef0058388020041228000a0833d1300014480380803235001d2480542d6044002208010c101a9b8803e0801a0300341c803a08272f30002b88002080033b01976c8036,
  0x337ac0066080035b00ace88016d181c400c82b3d14027c0871d6b0000dc841a8a15b000780800dbd64d480805201c5e4001a60fe3800060c3759f000004806a04acb80144037d40001e08069bb00b76c80123c19e00060911820000c08000a71ce738800e0811b21000b0c8010a996ec005408e884003208000a3080013d117f41004c0803cf7005028805c0a1e1d1000010801e0785cc001e081eeb100042881b419371002d2a14eec00f008006df005b7c8270080014b014084800a660f7800242bfe3000140230c8001815b7e8001c9af2c000b40804541000408805c08007550d2b20808a030d6c001c080002b0553d4c0e472f5ac000e832e5000300533900036080031300f134806a2615100014094eac500002880340309c0006e08031f7000f948136080a18d000288803e02a46c015c0287fc01c2,
  0xb44c8004e08000c1016344801a0859e9700006880460805afd029154800e08008bf43b8b0801089bd10006808005113d5c808016080020b00789c800878ba140046b3de5800480800065080039703754900120801541001aac8006080107302eb48800608177df00048c80083bafdc0084080023303c77c802e08017ff0f7a58802a08014bd0011048044052b5c001608004a90319b0804408005cb05c78880400800acf02d1988018275388000e60f4cc0076022a1000ae08003fd01f49480d808000a312aa348264080095516949485c4084d95700015c8018080082700c504807e080fa970054188032080248500637c801e08000b54a5058801008000e90161b8800e0801949075b8c800a084f4ad0002e88014080002b096c70801808011450026e0801e0af78c004807909c009030e96c002420008400647cbd1400120818b570000c0805008009850408208010045480002c0dcee800e4080083f8994a0801e,
  0x8001cd00e54480080828bd700008c8030080122b0031ac80407e26640074080094d0f665c800a52b000001e14eddc00180df404007e0646c8000c080004908000c707c381001e060aa400b6c979480010081a42b0000a88002033374000c837c7c006608206590000b0809c2d98a800909f2de8003008020e3012d288096081c7d100037485d004dfe400363141a000040800b6502425880c00800be1064488804808037f1001098800808306350005c880400803c1f01a86880240802335005730800e0f6bb4001e18e2a80076080207d004af480060802267046560803e08040eb0416cc800a01aa900036082fc9b00020480780bf4fc00e031a1d400cc06940c0034b1192c0042086f30d0000f08032080646700143c803c02982406c60802c87004508800a6a6dc400b405b4040054080006708006110345fd002008016cf002b34802808000bf08003a90757750036,
  0x8134470005648026119e900016093e61100003c802005884c00a608f277100001880360c825c002a0800655003eb8807208072710004d48036139ab8002408000ad01f740802a08003f5263bbc80b608016af001700857001fa20001008001a52db4008012dd63f4000e080062b007b40809c0a84880010a0186800420805dc7000bf4809619cc380044034a50002a0800ad900be64800a08018fd00dcc8802a0800c31002c1c80625ccbf0004003c7500012094a36d00000c801e0801df900c9f0814c071f18009a052e84001808020ab0410f4801e080500300fa08807e08007f7064b6c801e08001f7249060800c0800d8b001068801424c020009403c018004812dd88001e9b7a44002c740a74000a08018df01c140801e084b8d500006c806c080006108003e5068a6d001408bb0010000a4830a08001af9def9082d0033630000e6a6064010e080326f0035188256,
  0x800083026130801808047bf0004e080140a46947000008805208006b9044124802c080134f22675c801e4c2e000028024330001403ac88007c287c70007208092ab00df44803e019fd0003a080778100ff248066080999b002130801208021950075fc80e608000ad025c0082a0064ac001b409652800de08074ab015a448038347ec4007c08001c1128d6c800808018d711a97c80ea08075fb00b210800a0820e5500117c802408024bb0c8ba480c608525d90001c8811c9e6570006ccf4c48003401b4b0000c0487980072080052712684c80200801c45000eec8028080010101386c8080081716d002dbc8028872e14001e649cf8007a06cf34003a150ed0002c030b980150160c7802820b9b04000a0ca9e000260800287289bac8022080021d0990f0803208042c50003bc8096086a0b1000040822e080042d16e6bc801e0860c8b0000288028078f78001e,
  0x8006df00da34803c0800f3100837c8014080a79300148c805e080050ba78f38816408037a305a640804e57743c000a03b07003f2028fc4003652da40001605016c001420ab5400a6080a27d0041a0800c08032ed012fa88060080092f73d6e8800ebb1b84038e0818d09000750808c0800c41054848803412495000060d06ec002a0802beb004c508024041da8007e0800eb1042e34807e08669d30000f0806c0800295019d88802c0811f2d001e40801019d2200018080562f02b47080207bad50000a0cecf400320800445109c888088080230b022d5880624328cc00460801b470654d8801a0800ed1098adc803634d54800160802f110013ec810402d53c00d23c3b6007566f8f6c005a08819a3000080804008003f101da00801450fdb8002a0b5514002e08003cb0f1ab8802a080008b053d248002892e5000220807ef1005dcc80729cdcf8000c,
  0x8000fb08007c90159e500561049600034080067f021e8880240820281000090805012a670002a080df330024a480d2080489b0095d8829402035000169cc33c009e080051b00c3c8802808052e50118c8802c08002591747a0802208092d50004bc80c008004fd006b1c80180800c6d003c24804a0f5f0800280800133022158801a081339100038c803c099b6c000a3d1d4800801cf7d8002e08f3833000024805008ddd0500001c80220800a670015d88084080045d09b100803017e7a00002080993b00469c81cc080189b0396b480080888ac001e08027c5000ff8802824c8e8008c0806e93010070819c086760700004881d67bc0d4001008008db1f208482be91dfd000d44c0a48004e080169f00c674815c080017501129c800a080a2bb000b408036080095530cd44801e127c68004a07e8d40022080013316f14080b6545a440012058a5000884bdfe0007a685a9c0064,
  0x445f4001208007f700f260802a0507040054021ae4001808284b1000a6c803008003d702452c8012082b3d5000710804208038a701a444807c21153c002008011d705da0c8124080660100324c81a0080156509779c801e0801b370416f0802221ee5c0020080661d018ae48012080015d0d074880a60fab8402be08007577aa300803c0822591000bb883240800a7b019d4080740805029001fb880ca080033b058eb480320a51a00006135cac003c08031030007dc80a2080060d0363f8801808004e10610788012080032b1bd39480060816c61002768802408044d701bf70801c34d8c8004e08001750a4ed4800c080009508001cd06ad1d007a085df31000250805a0801613009c448028b019e4001e027930008cbc3968003c080037105dc40803c0e61f8006008018e50e5538800c0800737058af080648f06b800b4045b40007a08016c300a9fc80f60800581003520806c08001a500dfd882ee83a1840010,
  0x80022309c70c8022082d79f000360803c2232480012193fbc00622bebc0000a08012b3044214815e71165001ae297e9400b40803e0f00e4fc8018081662b0000fc8014ccf724000a0d29c0009c0800199017ef8800808058ff0162f8803c08001e70609808070080025f02ce2080cc0570d800680816ff900053880880819cff000d3881b8a785f8009a2a30fc02ca053af000080808c3b001d60802808065390179d0802607dd74006608195d10000c8801208007b50fe7ec801008004bd11be54800e080191b007ca88004080103f0022508044080cdc1000208806c08003290b1b50804808000e925e0e0803408023510676f880020a178c001208030fb0267d0802a080892d0004f480e208055850006188288088db802b2080041b02750480140265cc00540341e4000c080398307013c803a02b51800120800ae717f7b48014113e4c001608004b1048cf0807404b5f80042,
  0x74a5840016080b4bf0031b0806206f224002208112cf0002288020a01e4800ae0800f7f001564800ca3db6c00a8080cdf10007f483b2088f52d0000608212080025900fd4c807c08001f30800265064d6500200864a3b000104800c06d2c4004211c9a8005408005030030408154095a78003808000e30800209080ca9000a174ad4001e08b2a8001808031450009a88024080037100606080a414ad88003a0240cc001e0800dff4a93b880320616ac00580de99c0140093595500001c805eaccea800120800581012264800e08008711dd2988028080017f00df0880360c1af400ba08005cb00829880f0c956e8019a08022030922cc84560800f0d0026c880400310c8007808008e90031f8803e03217c003a0801997001a28809002ad68006c0801993012cf0800e080018d0484e480dc66954c001a611bd800480800b15002618801e0804091002df480304d7b3c003c,
  0x5d97c00300858991000154832e1e4bd8002602749c000c59597c00281026e4001e0800449236238807e080159b000ec4803e080056500b060802e0806dc3000c3c802a2269b0005c4025d8009c0f184000ae1f9ffc016e06de8800d602b134003e0802a13020ea0800a0801ad50224948146be21c000ea39323c00120840009000068801c08003fdafff50804801bc00001a080063d6bb574808e080035b00843081d09fcf100046083cdc0030082b6db0002dc802a184b3000180a93e0001802c2b0012c08017d50012d8800c0809c11003300801825d130003202089c00600808cab001b5c80a61b756004620784a4006c085d9fb0001a480141b0544002a058df8001c08007090185108036a8e5ec004e099a68009e08017e900175c800c0e31c4000a0c5a60003e080072729884c8054,
  0x791e8018808005fb103888800a08006a10041ac800e08045f7006788805e5dc684003808002235f533c8016080179505b770801845fea000244b8b3800140800a63001a9080f40801fff0018a8801208229f300009c80ba08017e907f6b0805a12135c044608074890020f082b00801505104910803008f5b0001442f1d8001808003011190d8802a18290c001e0b08f87000008806cd8ee70002438e4780138d231d800f407df10001808050b7000a20800c080061f005118800e047c9c001e0308b000103a3770005408208e70000a880fe0802dc500396481cc03725400b608001b1025aa880180fc60800764fc92c008c08055e70012a4800a4dad20003c0801537002cb88038110a68014208005650038f48360080071302ca3c80cc9d72d40164064fac0024099ee40034080d873006834802a19b510000e081dbfd0000948018,
  0x80042d0800599005da100ea08001a508005e70089a500b808004c1313c5c807808016af1c82f4800c0805b4b0047648036113e68003608001cf03840c8096096bd00168081b60b0000c08044167f38000c0d6ea0000a0800aab0022d4801e0805273005010800208060bf00f314800408013810a1ae480749c3bfc0004082519f00024c806001b834001ab7b7e0003008000bf08001cf07c281006a08026f5001314807204510802ea080980b0088e4820e9ffc1801b808002a5283fe88048027fe8000c08009490163c08004d4c7a800ae0800061336ec4803e080e37d0003e081148f054800220811539000174804e080015b00ece8803803b758000a0a122c0066166ae8000ea394bc004608ee6000d808024d9016e90800c25a8080038042c58004008015d7004c38803236dffc03fa0801169002c10802003085000ba08052bb000874810e5add00011a170ad40052,
  0x7e346802a8abfa8801c6048e4c0114083be4500014480c808001eb2b9d8480d6a58b98002603e47c002a01a4b80094080065315f540809e0804d590392b480520800011356a6080080809a7f00aed080ba084549100004c801264b308009c08000971dad008034080159700c288800e039304007c13be3400200801115041dd480dc08007cf00c594819e0800bb923f8b082122eb734000a0c88c8001a06b864000a080e8930002d0802a08210730001748026a9b910000a0857cd10000b4806808420730000ac8022a06c38003e08007d37e3b148160080085900a05c805608018550165a08130080013d474fc080262306cc00fa0800469b4e880804e03c98400d22eee4000020800e8f00286481080800b5157b014805ea6f05000ba0378cc00da0801a11002518811a0800c0b06ebfc810208043a503491081d2080028d0802448002160a08007202f2cc00d2,
  0xabd5990000088006d72ab40052c5299800265d769400be080064d13eb408092020f5c011831791c004e032f70011608000830328fc810c08003a100417c803e0802047007fd0801e0800dff05eb64805a09376001c008105bb00246080ec0816aff0019b8824c05b3300028085637100006080440800e59008458805e0804c7f012e04807e08010b10067208012081353700135c800c0800ce50070448002080c51d005860802808f1300002271354009c080066525e16c804e0790580088027af801be08357bf00062c82a0085d65500023c8166081564f0001e0802c2a38a8002e081c8fd00191480844b01bc00140800e5d26428c80243308e40010037af40006c284b800140800e756b4c20801e02678c005202f7c0003c08a9ffd0000a8803c10d310000205acec00220800029080023b182e99003602db1c002608005030a3f7080ee1d2ee40096,
  0x800dff04f4d0806c080335b0007688006081d8cf000bac80f6080087196fd8081be08035510045ec81921019600006080025701d15c805408005d100b4d4801c254f04001e080033792b1e8805a08027b3001464800c02ba1c004201ff38003c8dcd50006008c00b5000090800e02756c000a080010f3519008048080549d015bd08012080003b24bd8480321a90a8006a3070bc018e47fc08006a06a71c00960de408008c68c2a0007e22d854000a0505b00012192e34002a0685c8003c0801a35000f60800e05e3c40040a058c400f0080058f002dfc817abc8ef001160802a01002f2481600aedbc02486beccc003008003ad0cb4a4800c44ee64005e080024102b2c0800208154d50010f4803c06ba94005e0755880036080026513fb54807e08000f135e920801a080040f080049d00544d003c08004275cf42c801c036f0c00c2,
  0xfeadc00060800481037ca8805e09010c900002480e61189d0005407676800162a9edc001237c15800180658c800267be5e40018080017b0badcc804e080224b000a908030973e700138080109d0ce420838a59edbc00360802fed000a60815a080844f00692481f87214f400260867cf700019080f008003b3007f308046081e167000474805408007db0238bc80240806b110003fc80300800c5b00744c8018080009d25e3b480029ef3c0000a27cc6c001446f804006c326b04000c264574004608426bb0001088072080012502cf948216080025f066df8834a0807105000f7480067b5048006c07b08000040832a53000288808c08058550045e0801601fb840008084a7d70000f4804c10f29c0036087420004467f868005408393350005b0837808013490016008084082fd7f000058802e080009708001eb01b9cd007208090df005fb8808c0ad0600028,
  0x8005113b8e60801e0803cdf007104804e033e2801022c99340162081d15b000180840e0409d4008a081646b00075080020e31ac00120801a0306bf48801816c01800a2377e3c00540cf32c001608003fb00aaa08014086d47b00002880dc081c427000f0080fc044b080032080214f000cec80060802f41064f8880520803f37012f84801202df900002080097100bdec80ae08003b902e610800636022c001659092800060fb40c00680818e6f00273480e20c24780234080132700f09082f4698208002c0938d97000010804c081cc31000378801e08000e5015354801a816c3800585c65380062033eb400b4065fcc000cc5618c00240805f5700061c803608440210004c0804e080088300364c80300800985019d2480d6080061f01b258802608672c000a0800665423588804e0802e85009bc480060842d000aa0801aab00cb8c80060324100036,
  0x8026f50041cc800c08187610000bc8036080625f00c470807208178af00019480ac080062b006c2480240801ecb0821f4800c080fb0f005574802a080556300036080541d539800064257b4001a08a49b7000028801e08024850280dc8036547190008a3a5d64000c070324003a01ba50000608cdb79000024809208021e5004180803a08000710800335026c7d000608008152cd900803609807c008c080102500cc04807e05818001ce080148d0021ac83343a427402a2080b1800b8cbde88001a36646c003a0812c530001208066a661f4001416c07c003608016cf0162408048080170900361081720815a5100030c800c0c98f4001a0eb600000a03606c00140800377407c6c800462ab1c005a08023030b16d8803007dc58003e07b17c00a208007eb023d6880dc020e5001462451bc006c08008a508bc64802808017e10064d480840813b8f000dd4802a,
  0x1961b0001c6c7398001e08013c300ce7c80e40801615000d8c82305e06c401a431670c00fc04c84c003a2bb1e0005a0800db7001614802a30e8c800020db644008e39010800740805c8901379080e801a580003e09a4a4004608012df0030a88114080014b0406508018a8d020009e08006c50e3eac80b212f480024e11588c0046098d780086083af9900012480060802d1f0134c0801c67606800062d521400320b5768003a5615dc01340804e6703cf14800c0807eb9008c8480242e4f24001608002390854d08018080d4e1002400803008015cd014b20802a08002d70127bc8096071be0015e0856840028024774004a0803f79002d80803c0841515000248804208199070000c4815a08000a3054ab0815216c3c4048a080137b0064c880022e18cc00280806065019914803c31251c00d20805efd00031880aa,
  0x38b9c007e02c4e0001208004b1018ebc804e1764200072080195b004274800a0801357008da8800808000bf01cda8802e08033f1002afc806601fef0002604f85c038e0800025080002b1da97901222203b4002e219ac800260650bc002a988e5800040823e27000a80800c08000bf06fb5881040800295006220807c0802e010263e88038380d88002808006ad00ccd8801e0c2d6c005a080385300142880fc8e7dc0002641873c0118ca76dc01860b48e8008608c65c001e08001390800287025b51005408130af001688800c3368f000220801567001ecc800820a84400de52e8200006080beb10001cc8034080040f195c84800608028d900102080241c594800681cd37800480800e9503f77881120802eeb041afc813e080006b04d1d88008081980b001d38801e0801df911ac7481620cb69801f2080540d023a5c8034080102b000f6c80061b9f900020,
  0x800dab2f76c8804639ca7401ac01ae1c02460302c8000c0832701000100801c033018002620f12c00340801d6300fb7c800c4e2f4c007a0473c801140801b730051e080760ebeb4000c056f04000e080577d00bd40804208004070b656c80160281d0016801d1c000f2081be2d0000c4801eac46e00024080025103531880a00802bf305dc7881bc1395600006477f0c048c820c140012080143b017b9880380b100eb00000880160802add001cd4807a08000650256b880520829d4d000084801a1b96d0003c0453f80052019e8400ec681be4004865a9dc007c0806ebf000d44805626e918001208008690d769c806a08012bf215550806c06a3f800bc0800a93072100807808032b700d250800c08070e5004fb8804209c362d00001c80181599d40048af76cc002403bdbc00540846b4700011c801c0c729c0038,
  0x8021a1001b18802c039a6000b4080ed070000f880842bb5b0026abd1804016e0800097032600808a2705cc021010000710dc38482e80800c9d0aedcc80046f32c4002402c70c00300802d6107fe6c8020080df7300386c801013ddb4000c080394d0059ac80120d8f90000c080083300aff88014088582f00013080dc2ac978006202768c003a06b88000b401d148001e0800d8d01c0748002081c43b0002a8804021b56800120803df302a30c8008751b4c017e08005d55226d880e408007b564eba082be0800047080016129a96d00e434a3dc002002a7fc00a6080028d080051b00927100326ffb9c00220802a2506c648803002d708017a35bd7c00540800841013c148026080013d240220801806b9b000a0080ccd10001b0809c0802231005c588032b1d2bc006408011d72de484804a0715d8007e04d864004e0faba0000632fddc0006,
  0x72c6c00b09bb09400880802af101653c813a12398803a80d7c18001cb22d50000c08003ad025518803c768a8000180800a816f885080487740c00030330a20002008454d30000a080480c0e300010077d9000980800599010cc0803c0801147008638800a065cac00140bc9bc00ae08004090037108018080005307a0008016d791b4004a21824000a008037f700de00826008007db75cf4080c015ba4001780add900012078c540002026ae8004e8933bc0070025134014a08001af0117d8808c080cc9b003e808190080022308ade0817a080050900896481380802ce10819fc802c08f35c00181cbb5c001008008cb0063b480260800f9501d248800608031990036bc80a00802d1f008424803e0800c4109f4c080c00800397a22a40802e0800cb900b4fc801e069558004202c9040012080a907005b808078080dd7d000750800c,
  0x262498006c0801c730088d08028080ad5d004c208134081275b002f088018ac6ee80010419448000c080031d238770801424da680136089e14006c080066573b57c80022db420006a08009850c4df4807e08080230127b0812c09e465b0000188026161dd4005808006fd01827c80f2080de590013188066080188f001204816608001990659408042080085f0999fc800e121220000620b36400360801d3506293880100800599b1a9c8803c05fd30005007c1b0007c2da3c8012c53bc2001b60e9afc01c4080253d0007b480060506600016081119700012c800808034c9004954801e01e2c80028108738006008008bd277ea8801201f50c0050082c5d500068c80a82df10400721f15a000100800949775b00801e0855a3300012c803c118adc00e60800acf002a80801e1c73d400e40804d3301a24c80dc08d00450000548036402d6802ee,
  0x14995001326dc2bc01ce080654d000550800a08006a3006aa480180800139063f54804a01ffa8000a8b4c7c005a10a9d000f2440c3c006c080187f04418c81900881c710000e4803201ea90012408005bf0cc498804808083d70014e8800cb58d20001a08000e55c4644801e08111e5000410800a080078d17684480980e0144003a0800557058ea8803c0801567072240800c080052f132588805009dd529000008801c0800853003750804808002a500eac0817c0811a2300272881028c04c4045002bd3c00600803805018614800c05d904000a204bb801700783e800b4149dd0008e080a4c30002f4801202a5d0003e7e28b4003c02184400a00a32840050d5ff94000a0800c410020b8802a25d784000608023c905e6c88032080051b4b3944803a080048100a6b0804219086c00060800ffd0061808098465ef0001c08021490072d88068,
  0x12a020002a0dd55c00120803623020148805408021fb05bc80802612c814002e071568002c0802ce1059480809c1dcff80082080529d000b4c8002080268f025e408084369578002a02a28c042a0802be7094110835a080458f02fc1c807a0800fd1001fb8802a089c64700001c801c080006504dd3c800e080e717002140809668e21c000a080042d007b0080080248f000120f4ed4001608000c10800443012ba100080390d0003008349930001d0802808011d7005ca0806808011ef003b50804808007573c8780800608002930180ec8016397bd8001a08009c707cfcc800c082223d000dac800c0450a4003c08002f90cade4801602064000326f2c440036848330009008007ed117c50808a0800be10b974480b20804fdb00c0488084080790100843080682089000010080008b080038b01e5a10036dd571c00aa3089e00036b41abc019008047fb0016d480ce0800fa12c2d0880e4,
  0x32f878004207093c001e0bdab8005808001bb010e18805c080015b08002cf016f410004080008912da88801a080017b00a81c803a0801b0502f3d0804e023e74000e0800269012238809c04ace0035a0a451c014a0802c41000628836c60fb00004c01b918002a6c471c0026260cc8000408000d30180c0800e080028d080042501ceed002e0801c4b08d378805a080a5d3001c748042080015b08001a50953d1000c054f18007e08006c50223a48066080177b09f3308062080035f0d6d9c802208004810087188042080009d080010f40c2e5001a0cee3000300800d8b03b1d08064be94b800140861967000220804808ad100024082ed530007a8853e105444004806ddc400260471b0000a0802fd10142d4803c0861b950001148038054b84000a0c4020007a2916d4000c91fcac003408fa6c001e09a2f00036083bec0024b3ba94005427f33c011a,
  0x8186cb000700802e0802d49000eac809607de0800265c6dbc00660800a57343ae0800613f394004e037468004808144c10003988040080364f001e18815e3c1b5c027ca8433c035208295210002d0800208086a7002894802e08005bf0684908018080014b1770c080aa2522440028aa4a5c0002063d78003c2febe000541fb30800400800de502e39880120800dbd0175d480540800fe909fef4806e026f500012089c9c700005c8052023ad8003808015050059d88094080033b0800761006b7100380800095080025f1ce401001008002410113a0805a080002908001750ae81d004a9aed780010094f98004a080006508003b3072cad004604e1080120080028700a2d8864a080068300ad9c80480800ac10025b4802e01d4480018c3cb5800780804c21042768806206ec5c00589f9c3c0008080006508000ef039f8d00be042348000c080043f2149e08008034d300024080230b004c888090,
  0x1e19000720af73c0076080074f7dd9c082ea080e54b0036a4803608007eb011f00800a1228a400925b511802d60eab2c01d4080143b11c69c806003709c00100801e0b0afa4c80180800e2f00b6f4800c080035f0108248062081099900018880100800d8b002208803608001396b298c807a082a6650001b88048080a9930003388064087d57500015080125959d40018089b143000054806e08001fd009280800401c518003c080110534380080544a0658000805331800220a1fd9100000c80361e2bc8023a03e91c01928a9300000208038ff00339480d206cb68002808032ad0033a881c2080011901d64c839e08002bd01cb9880460807fed00270c80060a57b0006c24f4f80042081069f0032f48014ae724c000a01e798001a7e09ac004003987c00060800335005478800608004eb5de724800e0804b5903aff0800608023f902d3ac800408000c70800133030955000e,
  0x8d23640066a72578009608003fd00df8c804e21a5000014083f9bb000158806497b750003808005a70032e08004080300101111880120800283080038b01a965002a01c260002a0803e090018fc8078049f8c001a095cd7f000028802a080038f00efbc808208035bf0099f0809606962400060801d7100f58880360fc264001a08104ad0010d880280809287000cd880d802ec080030080051104258880ba0826b6d00024c800c0800b9b07e75c800c88ab5c00122325300066c4668c008a08012d1000c30807a0838fdd00009480a208054eb0003c880544c9f70000c030ef8000a080002b08001a312bed501bc0807a9300383481f86400d400fe05f800002408009f5480c688034c4ae5000360800cb503561c803c0529bc0060080377f01424480de080247902013080600800b652a2310800e08007c30062bc802e080020b00fd38c00e0800089bc6a94800a08004bd262338805608070c30005cc8066,
  0x820f8300018480460800101398010810808002232b3320801e082b001000234801e08002410df6f880a2080051107074c801208a3c00020043a80003c024388014208008211bd6bc826c08105430025f4808202fb6803620d196c005e01eb580008c3ad9800180800a9f020ed880042a6060005401cf68003e082605300041c804c64521c002c062be4005408b89d300002c806a08000536fe7f0809c0800373005b68803c08002d701ed20801805b470002408001c1cbe008800eb4caac0010086286f00012c80bc0906a3900003483120800233080076d007c710102d6a824035a020738012607e5fc0040080064903d53c803c0802e5702784c801808e4940080225344001e163ac800520804c99002c6480620806b0f00028080049ee8d8003c0800089080018d1683010006080529302475c80bc310ab400342e46f4002a222fc0000c024828008a,
  0x80019108005d101ac55029e050b800072129084043a080191b012368800a080115f0c885c802c12428c00a60800ab569e1f0808a04dde40056080051502d530805808001250800259022501004e08008f50759cc80a40803c2904218480220803b7b0030d880720e0eec000806d13c002a21937000701593f00014081316300213880180800b2902e08880ac0802897017700803e08005090d01d4802a080074f00391080120581840046080009d080011563b581007403fe7801c606755400b00801a1100d7a484a20294d80030080102b216e588014080040f004760802808000b57f16d08024499518006e0800b6f00eda4806408006f70945cc805608034af0047488006a258b40028080018502a774803e0800d7900d46080dca0ff0800140803ee70004408010084ba8b000060800c08065210052f8809608136ab0001a4800e0800dfd0127c0803c3482480072d6795c004604660800b608004490057948018,
  0x6a442000240291280094026a90004403ad680070080003b080006d13be2900080800b23044a98801c0267c000500808f2d0003a0807e08002a541bccc8040080f88100318c80060220c8010a084364000a055d7000e42e9ff800903c4bd8007a0806f6500054480d008001b10238ec804e082cfcf000078800e46f11400040994d4000208026c3002710801c78cd38005619b86c00400801763000984803808087f700036480e208000ef06817880c0154db8009c08179050002a0801432d398005a07841c045008025b100091c81840802965000fb4802004726c006c0db68c007608001c90269e8803e1f3b64002a080007f036d18808808001cd64f908807208002dd01f41c806201ecd00040036570004e1214f400a8080082745e6c4801418379c00ae029de0002804d31000362fdf6c006e080069d1ebd588006,
  0x81fccd0003b4800e08002930800295007089009c08003fb005890803a42d2e400128a3f180012080052f01a8448002081053d00163080040800655003e8880540808159000360803203ba140004080011902b0ec805c08046b100fecc801008000ef080016f01c9bd00121468c8000c02dd200072080002f08003d123d51d004e0800d0300f2a080300800095097e00817608006832c9b848196080a98b0037c881ce080017f0800283024bad00f20a356eb000008800602f4a40004d24a7c000e080006705ea6880880804c67001818803c0801c2b00093081be07619c0040388a1c003208035c3000850804601a10c0038080005908002571e6e3d002a07af00004c2352480036080b40d0008f480140801087071bcc803a08000b5080015b0587a1003208002f503037c85ac080161b0108ac801e08008710033388048080dd3500044880040319b0000608001b701eeac803c08014b70027e4804e0800067080017b0336f1003c0800097034b18804216a6f40018080261500642c8092,
  0x2fb174003008cec69000034801e5801f00196083fdf300005480c21751000028080d369002f10800608043f100e0dc80cc080269f00e30480d813632c00120958c800da0800209080042500f6a5003033169400240442240042080008308003710e6ed90046080508300981c800808c255d000034800a9eeae8004a0249c401de0800035080029509d78904e6199ee40014838ffc001217b7c0001015eca0019e1b3624003e024808002408d4a0000a081dad10009248002b60108003001d038001e08185f5001e8c808a080027708005fb00b5d900060800859001dfc80420bdf3800760ca76400060800f5901b630804a08005f31c985c80820818125000648800c08002570d2960801880e23000560801b7f01999c802a0f27500088080624b024c608002080d21f00772480f008003ad080040f006bbd04da29cf680366027be4004c04749c00387e221c0028,
  0x80037100477c8020104f540142080a4ff00a51881989bb4e800ba0800c77003f24815e0800dd300155881ba0e43540068044a64000a08046010007b0802408322d90008e8804e0405fc0014641a1c008208000ad08003770743a100680805441000b5080420b8312f000004800608039a7010940803a2144ac0038080386500ec14806a0805777000dc88006082ecb70003fc80542534ac004427f794003a5db268014a04d9f4023c2386b4003a08005ad00a0c88030268f080068080637d0003c8817208041e705874c80600800fe900bbd48162080033703564080200802b3f00598080180807f330078d0800a080005907a994808c080b46b0099f48016086d93d00016881ac1426a001441c11e80016080134f000ccc8108064efc0074085dfe900011c827a02e500001a62356400ee080058f004770806c080021d3c2d7880a40800e4b13b4708022080038b08008ef00482500180a12bb500000c8008,
  0x8000b39504008060034740002c08006b9028ee8805a179ee400480800043a8021480840803835008d4c8078080047f08006cd0037e500a60833b4100006080200800ce304cae0804608eb19300003c83de08093dd002c8882dc51276000022774cc008a08001df03ecc8801c080006508000fb565591000208007550132bc800608020ef0083c080e208000a701be64803208089b300041880120eea8c0066080027705c848800a080038ba034f480080816e5b0000ec808a0fd610003c0800599003278811208021af003a1480360399a800780804291000a38803e080a3ff004e5c81c00804c4b007d4c805c4428ac01860286b800480810d2300014880b20800b1b5ffc94801e080464501f6f8803e469e640058080010f080018d01da2500202e32ec00c60805a3b00041081bc08024bb007ec8817ac422cc008e080109141be4880244b1a40004e9428c400320813e1f0032c08022ae1e54002a08014bd284b08801a0802db500959c8064,
  0x80009508000c721528100561c3eac0046080025100b1d88098c269d8001e08015cd005e9c80d6224190002413f8a800207793c8005808129d9000168803c0801c9900ac808072098f8bd00000c804a20def8020a08005e711194481020287b001ce080c14900526c810208019a90a9210804c3580f8000608007ed3f35f4c0368268c00006107e44003009e694001e080060d358728800e02566400e401d36c00fc08898b100004c80c4d6c38c000608629770000488012080051b0ae0cc80601b2b5c00f60804879000828812203871404c0919ca4000c0201cc00080802543008c14800ac83688000808006a11161c8802203b97c00500a2a0400780269ec00be0b81e800500b38cc9000008801c5b4820003001f5c0002c0803d0d00a9a8800a04632c001a080144d0101608112080b3e30010ec802608007610146908058,
  0x8660bf00006c800c08054710004d480060804453020418803008000ef08001070297d90018080001d080017f7e847900660a69acd00000c804a080035f00fbf880060707cc00042c00f40020080524b00571c81080c668c01143f8cfc00e4037894002208011fb0148e080c00f3ba0004208973310000b4835608172030006b0800a0f90e4019a0800c9101d488800a0800b033a9fd48012080a76b000ed08042080758b00069c800c081d177000a148030080a75700540c80d4081fc030001f4807008001cf00ec4c8030032eec00a45640d4000614ba1800be080386f007ddc801201cb48005c08003010960a08040080015d08003d7021121009c32b1580002187de4003a2fe59000480daee000121c677c00023718e800640800e8736d2908048123120001208001a304c1c4802a4f7d180014058100006065c840001e6ca8f400a005ffdc006e08283b50000c88034,
  0x822d690001b880a067afe800862bac24004e08004d5022d00802a5783ec01a2080049300b178801451f440008a08150b500060480280a9254007208002f9044208801a080481903b0248036080c4eb00063880220c7d0400aa20d440001008174eb00012080ec0972e801082bbbf801a2081e04020608000e3080032908a4a9001c0800bcf0035d080d8080061701de80803203808c018606b770001c7260d8001e0c3d4400509f1a9c003a0802f290008e880320807fc9000334801c080300d015ce480980cdb2c00340894e89000054809e5250580036d5790c0040cf88bc00660800095231ea08012115e9c001e342300003c1b8ef801c4080015d5b31008048076150003c0a76f803220800e7d0011c480060808321001e788054080097100b700804408003c7018838807e080476f00e78c81ae0800c6d020d6080540800a9707fde88096,
  0x8002a50b3f34800c8df4ec00420d020000088e05b00022081aa5b000a5c8288080032908befc806e0800071afb7c0805e095049300000c8006080467b001248802008033790008d880120800137080016100dcdd019001cb24005a0800649033540802606c08c004c081735f0001bc807e080002f299be080f2080042700a8a4804608014710468908038080008b0800493030e01000cb883c800760801e1700431482540588bc0012081eb0007008229630007b0803008054f70044108014051e6800344415a0005a02087400500806629005ca480304aa34c002e0801c4b00bdf0800eab77e40012126a1000360800853002c5c80460772380276cbb4c401f801e414002c06e56c001208004c1c9f2c0803433a6c8018c089919d0000c0800e54853c00240d8d9400d8080203301213c805a08006bb002848801005b338002a1d7d8c003008007c9671484815e,
  0x8609dd00004880ec042d90029a94c42402dc08111eb000f348052080050b060000800e08013c30e1a7c80160801fd300bce88008080266f0658a880040800265007ce08030080a7950012c0804814ff70003808abefb000040802e0800115161b44801e29d64803f20801aad03efb4801208affd9000020803a0800f1701b684801e080002f080038f194d31006633504c0062a2d5a000220316bc003c089f4c000e081952b000b98805a08008050acd6c803c081bd2b0000ec800401e7ec00200a9d24002208013eb0029d08048080013d00fb40800808025b1005f3082e608033fd07e41480660800c9d004158808c0800737263a808064080023319c42880600803a87009978801408033f10030d0802e080159b0a1c7c801208011f5050430811a08586db00017480065ac210002c08dd2c300005881020804e2b004acc80d2081224d0008b080c6080074500894482924f06e000d41bf5a8003608002dd0067cc804608318890005408012,
  0x80002f08000710c3121005a07f95c003c17eefc004e49bdc8009c14cfa0003602a03c001a17ad000004095278f000018815008001612d9af8800cce16c0002a08009850c08f4805a08008e9021738802408001011a091080060d950c007e05da9800080800481006988800a13b63c000c080043f031ca4800e080006b08007cf02ab5100e4080025f0073d8840627fe9400ce165ca000420801b05061e44804002b08c0018d8a86c00140800d0f03527c8016080006d10ada880cc08000ad0800281016501000e080d09f008324800a0614d000120820d250001a4801e08722c90000f080a8080164f0016e0802c02921800460590f4002a08015c5011fe8808cb05a5002da54512400140bad7ef00000480361b5588000a0af0ec00380304cc0036080a6f70001e8801608f27b300003c800c06ea6c0008266d1c005208002f50059a0804808070bb00a4708054,
  0x32c5a0004e083981100049c8004080011908007c9014875001a0805d4f009038805802a858000e081d77300084480580800ffd59a09c806608005ad044d00802a0805e2d01b444801e082ab45000270801ab7f37c001c0800e5d1ae2b480480800e1d01db14805402b83c0080da3534010c0802f4107da3c802616c23802e0085ef7f000048803608e04df00002483364b2fd0001e0810c8d0016bc80fe32ca28000a08025430014ac800e08024f70023a8804221a6040012080194920344080c00800265013dc080f4080038f269b08804a0809cd7000bd480461773a8002a0d8a44006c17b41c0104083f4570004e481000800065080014b026c7d0098025d1402fa080159b01f120810208030fb013b648030080035f010804803c080061702159c805e0800a7f0357d880200800989091fb8804c6e8890001e081895b001f2c804a08008ef03e6e081f80330b00006028da400588915f400060801b2512db788024,
  0x3e03000580801a210011a0809008007c30050408012080041b4b477c8020080044500587c806638cbd0006a080c6b90017ac8078080045d025b0c802608003f10e9800801816c210005a080015d00cc64846c0800ac100539483265d2ac801de08a31bd000024802a0800907c2ca18800267471c002e0800347300a388014080230901e8608034735ca8003c048a80004808019990008d0800c65be48002c0818103000580800608015bb0053548042080037300cfd0803c055d480036068e3c004608003fd003d80807403513801120800a390596f481aa08000830f7da0804a0806d990167cc801e08049e5002e30814ab90824052c0802d6100aaf4801a3b0ad00028511ce000380800fd90430308048080011901b220800c080060719b0f8801c06c4b000140801541006b48808e2fd8c40036080b9a7003d2080240800071022f08804a7ed874002202dcc0004e080306707e6e48002,
  0x800af30041d08110044650006001a1d000340803ec9003c188042080055d00690c82ae08005cb002d588054245d4000340807ba9002508801801e13800ba06a98c000c080206300285c8074ad83cc007e08016d90094b8800609fb4750000148090080228703f52481f008011a701c5fc8170080441700598c80040803af30333fc805a1d77b000245f959801fa069fec00049ae99c000e0804c550389908034080059f818958801a0800df3004c04801208022b7001790805e08080e10040a4803808009350069c4800a0e8f5000060af77c00800803f5f00193481cc54fa14029a56e6f80006a9875c000808001190178dc80120805a9d01a97880180802a010019b880420800d030021d481660348a803a8080122301b438809202ac7400180805d310012ec800a080018d08001a301a821000650454c000e08032b70034d880280800427014f588036078ad4008c90a2bc002a,
  0x4f27c4000a5d807000aa06065c001e080047f02f9c080340803565001158803614dce4001e080128f2f0a9080240800b6f01dcb8805c08002f586b9d0806c44e288001e02119c001609345000081347a000700800fa70d3b00801a0804f6d0009d48088200000d17331c806e6a69a0032431fa9800e808001a50d2f78804808107290002b8803c0806d0d020640801290d4040014081e2c9000424808e08381790000a883da1f5bb400ac08205130007bc8078495cb4002a0800d85027f4880060dc224007827d4dc000e9bf510000a15c33c00260801163001e508012088624001e083d700042ab623c00300800347080064900914d000a08003fd007c088038024ed8000a0820fdb000e94803825f984004208004190116c081384b667001d8080529d00c06081ee08da5a300004c804c0800515010a4c8032081647500014880120201f4000a,
  0x8042cb03d480801ed4bf040010081f9ed0002ac806e035648006c0800281047650800608000a76784e4808208079b10158a08018080003520f1908012049c8c003e728dd0006a080aa150004bc819e08137470001808164080064900b2588504080bcf300025080120800a6f23d32c800aae9f4800122f136c005a0804d05000c60800e0c34933000004809c17c1d400100803761000b4c804201c3680012080004f292ecc8066019fc8004e019fd400d40801c2d00b4dc80460800665026b3880506bda280072080321500549480645cd9fc0038d6a77c000c08011ef00380c80760804ea1000bb8803e0b47b40064221f1c00620cb6600124080006d07354883c0b83b780032080a69900056c8030080387d0067ac804608002950115f8800e0808bbb000b148006021ca0005e080092f695f1c8068080931f002984805e019f68003e027ddc02a679ccd000f6,
  0x8003c7003ebc8034087f949000054800608006ad46f62080420800a850027e480cc94118400f00800025080040719e69d00e6080c89300014880360809b6f000184803c0801a2308b42c802808157d3000114816801b564058808075eb004ee4804808009a35f724c80185eebf40012d435e000269056b400480944ec00820800139023d008008c165b0000c08052810005d880100800b5d001c38805047c8d8001e46501c00400801b4f1b26c480606f08dc00de08000e903b6a08026084828f00019c80400800ae500147c802008081af001abc80186d2c0400a2080023b0294a08030180001f0cc400817e08098cf0003fc844c080240b00222482aa082a07900049880300802aeb003318805a080135d000fb480085a190c000408001072d563480920804c57000638804212e69c00460ed948004a03e14c002e594ca80008080067f175e2880280804d410029e8805650dc34000c080027701ad748012,
  0x800aed11fb488016080013d01b8048132081d0f9000678844408003f10099c08234080055d050748807e115134000c7a6e2c005a04347000087cf600000c0801dc50287c880760803fcd0595ec80180801fff000c248014080373f00117480063e910800543fee100028080062314baa0809008002ef005e80805a3e9db40050120b4400184bfb9c009c0b35ac00060520780012060c8c00ba080046909a460802e036d8c0024080312705553c82300945ac00720800665039998801808000a35aeb48802a08032cb00535c80c60805387004eb880060803a2b000d7c80400801fd300e64c8048080dc7500468c805014873c0090097067500001c82daa2b9b802160420b4001a18e51800640808bd5001530802c08008e105be68800c271000001808026b3046930800a08001cd015804805a08001f7076c98803c0804bdf001fb0809208007e101339480a00800e9501197c808c,
  0x88c4cc015a498fd8001821e4d8004e3253d40012080059f1c7bc880561900040030080089f04382c808a080122300110880540805093026cb08004080094dd0d2c880ec3f259000940800aab0042d88116080430f02416c80460c23d000020821ec000a09be9ad00001880121566fc00a40800469027dac8010021264012213e368001808010e703e4c8801844b8e80034081ff9d00096081ca29d874049c737ab4006008008698b24ec801a080f2000301f5dc0002878c390000ca8685800020cb3b71000004801e08005d101a6388010037f08000c080014b08002091156210014080020b053908804e08003cb03053c80d8061cac00e208000590800305093eb9003e080062301564c8006080016f080017f02a1a10046080026908a36c806808005fb13b2fc80100800647084ec480020c7f6000180801337004190806a08002812f97fc803c08001df28bd74804a144e90009c,
  0x5cfbc005a0807361001b08800424d02000120800a933ed24c802a08005ad02f9288090057498002408bbc0002c08002575fd0f8802412956000640897e2b000018824e01b0f40370080ea7100018c8026191110003a0800377080067f009bdd01980820dc1000d1482ea08052b1009ab8801c08056b100a9e0801a080008908001e707471d0016080178d04dd008036083b4df00027c804a0b1a00002a080003d03a46c800408062db002c648024080161503825c800ea2dfc00006080c3850002e4800c0807993015f4c80460802c87007b30801a08002bd1dbaa48088081bd6f00057c809e06c95000109fab90011415c7380062c798bc057a080085909ee50802604a7c400c01e7cb400ba08007bb04ef70803408001252f365880380800869042f88802a095709f000014802811bc14000ea882b800103a36f80078081e0cb00034880201c6ca8001e080090519501c804c0802501025fa4802c,
  0x8011f50715708036087e5c006a036330001208002e301b27c802c080bdeb006ddc803c96b14c004802210c00300800493053684802a0801a89000fe88004080462501a2b080360799a4002408046010003b48014441b8400820808c3b006c90804808001b1080025102a301006ea8ce240028080201b1362e4802608028d9000f58801e08d3af300004c804672cb4000a2080065b00f99c800c08033eb0081e48042080fdeb0002a08068080007f0ba8908178080052f21e2e080ea158f64000c13ca64001209ad1000600801a6900333080e6085d1bd00016480a61bdf08015e756334018a85e2b800148e75c0006032e18000c40800641032208807804e9a800440801e4d007d8082460813f2500015481800800e750033ec80282f979c0006080391d0006188036080d9d3000c548014080147527421c800408329a500044480380800eb10022e4804c0801343001cd4807808247970008348014,
  0x5d1a4001808010210027e480022543b000220412a400b40e340c0006059f88003c08008510189c080541ce1f8006ca91ac0005c08011c30058b881982f972804120807277001d94815e04d75800100802c8002a01cbb4003008f28c0096080004308004cf0bbff900a409629290000108010545d30002018bcb000b20809ba700120c801e0801cf9037230800208003f103ea7c8052080035b08006df00982900f0080496902a528802c0818449001670800c10920800ca0801ec70efe748012696900001e0800047080006708fe4500020800b11006140801c080002b08007eb085ae94018080e8010069a8801a08005d508007790034e5000c0802b6f002dbc800a081187f000a6880082a0ff8010c0811de50017d08032080524502390c8004628fd400aa0800407004850803a06318c0084080120d02f04c801233a77000149ab7a8002a080041904db648046080127100784881d463d4400668,
  0x8006b9079d14801608250790006608092083006d0000dc81b60334d000220edb040134080010795421480160808fb70008b8804eb5f2fc000e0801a03000e00801e080164f0267d4803a061590001a08008e97574cc806087de0400900834eb90000448088034a4c0042080009508004b101a479014c089bce30000b085f2236b5c0032247eb80010115c380068045c38001c080042501aa60802409e8080078081a25d000228800e01ff4c003009f13c004608008ef0448e0809e0845fdf00022c80168df2e8003c272b80002a7711d40044c35f3c0112060480001a289aec00c608077e90010c0808802e47000440801fb50018b8833a08003d7018c0c80360800b7b00616880442ddfc002bc080067904882880f80627f8003c08002a5080035b01096100060800d7901334c800a080009501ecc08038080264b002170801e0800a7f00a7e48028080009d08000ad124e550090,
  0x81631f00292c80fc9fe5040034c3f024036e08000a302e1b0802a086f011000044804c080027700756c80542fd1ec0024577efc028a08002e7017200830c08067bd023bb8801608008f9113cdc801404c354004c080635f017bbc80187a4e04000220496800b207c8840012080023b0800265031ec1002c08079570072c8800a08002f500b22c800608005d5188d78803e02ac6400840717ac003a564c90003e0e18e400361033e8003c0800dd57b6af0801011b0b002d808007cd003d6080160805e75001b848050c9e98c00880800923c8076c803c0803a87001464801408004cf02ab8480824781a000440800e3500161880dc08004932c2ce084626392dc016208010f10a34b8804e318c6c0002080759700a378804e09107c001608025190bc970801a09216d5000014803609ad4e500001080061b7c7c001c0803e290114fc8078061dac003c080afb70097ec802c,
  0x842fc045601a76800c6081b5f90001cc802208003a914b5488006080d29d0003fc8030080011519982480686f0e54006009c46ef00001c80100834e1f00006c80aa08013d90017a88136080f9cd0000e480260800c5b0050c0802808012bf318ab0801404b6f800c0042938001008004bd03f9a8800208000a306f0748006080055d11d6088040bca438004208003770635f4800c080acf9005d848036487230001e08030b9022ecc801e224f58007e08004d50402cc8012051d98001408003a102cd508298080069d0052e080f01ce24002540802849008c38834c080df99001c80805008000c504b6a0802e129984002a081e0f100087080140800a3d01245880400806bbd000d0880140800515013820800a0546cc00381451cc009608972c700005080360801f490081d4802208000c7014100806e1c694c007c37ce9c001208024a1005988800e080c7ff002e84800608559f7000320803a08086410108cc8020,
  0x81511500050080580410100006034fa4001454ecec000608000f1519d7080040d6788001a082e5b500015480220800d8d0036308032572c74003008001af177ed48046080341b003b408024032b380014082a9eb0000b080100801b2f038bb0801a49521400720800115080016f00dcd90102a7859400ca08010212a270080061244f4003c080931900120c802a44d64801e608001bb080059f0080650024080010d113b44800808a84f100002c80d8086b00900005c8060080957500838c8240080613900088480ae5400f8025671eb54001a182cf8000617ce1c005e0805b25002970807a6ee4fc004808ceeab00002c809418d13400140e045c00220800f4f3b1a3880720800a13013464801e0e9568000c080017b08003590369c1005402d5e800540270300036080612d00066c80380801ab900734c804c13dbbc005008046cf00c3c480a008146650002c48024085913500012c8278,
  0x17cec800488011c800080809fa3000a88802a080307d001c0c80460800355004998802008000591006788064b32830004e479f640048074184001a0a6189b00001081b40800905003a688044b81200002408011ab001258809a34c8cc003e08003977085f8801c0800fd10a9b30804e0800301cb13e480a40c752c004e081653d00155080820802bf901b9fc80e6086616d0000808184d89528046296e82c002a5f3e20006c2fc3e8003e397b940006080016f047900805808bef390000308038080006708000a72f83a10004bc9dd8014a080007108000a7020575001a080060701403080ae122674001e08060d9002708802808011a74270c8801882c158002628c15c0136080063d00384080544660c800720802cff0014ac801450fcd4001807c2dc004803620c004076ab14005c081dc4100049c820a08000c786ab80836408016a90075a8833c0802fdb0008408020,
  0xcf632c000409938401e60800551821f40802008003a1009200801e08024b503043c802814daa400380f1eec0078080125f1fe65c81ec0ac1840058bec7ac006e299590002e08134ef0031d480a40880b2700003481380802f83012fac801c0805d6d018fb4801411a68c00525d310800664b28ec001a0800ae5974c788016080377500684c812e035590024c080005944ed78803c08016ed001900807235a4fc007c85185c00720800175080040700abc10014085d48007e1707bc004023a174001208005f30070088078080006b080007107474900aa4de52c00ac08029f3013854826c090367900001c800a0801e89024510801e08cb5c004408000bf034c4c80220aa928001e0801aab0073bc8030257ebc0020047ddc001c08087a9005994803c030d14009c081fae30014f4801a080028d325f90833c05c3d803460e3db4004e0c8850003c,
  0x2212c00f6080037101dde881ae271a7c00a26b7498011001cfa800100803a5101825880240801253001c5080567e5b1c003a080026b0888f0802007f0d0003c08002c50f8d6880f008002330099e8804ec0e99c004c0802e03001c74803856c14c008203f570003608076330040a48092044fc0008a0804a23000614807808047b100cfac804c1c9c5c001408017ff0d85bc8276080199901127082d0080387d004030816e5a6464002a08098cf00fec0801c08002a100bbf880260801147106ffc8052080546d00ab188078135a3800120805003007f8c8114c69b94000e1394c00004021be8000808006230030e8801c080c56b00033080720fc12c00240801d410320f4801e08713801ec08002e700b8b080b60b0c24001e0803e2f00239880d803d5c8011e17db4c0120cd80b4012e080015d521800802e2f2344003008001c908001fd00c2650098,
  0x80112d06a20c80020522f8002e0801aa7116364805c080eac50026d4800c08002ef90bf2c801e08000df03faf080100724b000723b5d0400060800d1f113520801408026270e414880180812e9f0009b8805a26273c00060810159002f3882dca3bf1000480800f29015940800c08034c90086f8864e0370fc004808021fb0097cc8034095c85300000c804208008bd71b3b0800608007c302d15c80180801855044a3c800e08032cb000f88801c18000050800097aff501001213cecc005a04ecd8002a0800581013b3c8008085c6fb000074805e083c5b70005e880143abaa0000c01fd68006a08000610cc54c80020800277047110802808086c30013208006080116300147c802a08005cb00fb40802a082a269000144803003c7bc002c19a2dc011e08109570015188084089af0008c0b009803ac0800f53342480801e08018a71c22ac8084080c92f008fc4801808566d70001ec802c52f1b4001e6f1d48005a,
  0x801db30f686080182a67100090080d2610040d0800c4459a800340800b230a4cd080300663f0006c10e858001e0800191039edc8084081d56300128480020801583007550806008027b90035f0809c0959a800360c9f09f000004802412a864006408014e30154bc80c204f528044e080152b0c3f3c83a2083e7ad000528803278364c0036081f2d70012088046240114003c0817e370013bc802601b838001e0803481015604802e0801de1009900800c1d7d38000808005570c3428807202645c00600810c030002a4804608167f9000768802008c578000a080121d0c81548068395924000408010c90283a4803c08002ab459c8480920a80a0004e23801c0030ba5b940226080655f00df98857009bb33900001882540df850004c080017b0c175880240800db7003930800c060498008a0801d9904c824806208fa2d1000040801e225974001008042b50195fc8024,
  0x8099fb00393c8492080042d0387a8802605102c001c080026b0083ac802408691b10000cc802c082a4eb0000ac8028081dd610010d480480878ac005416bb3400080816d59000b0c8006080004f20b120809a08268190000cc80260800fd10042e0805408507fb0000b8801e067d8c001008000fb17db94806298cd68001608009550bcc6480620b4f9800040802a1301d7608008027fb00030081acdd00065080d20801ee300098c8006034c00000604946c002a0915333000020803487c858001e08132cd00135c80266381d000580df2000014080336b0050c88066133cdc001c1ef6cc0062030910006a0801997001d1c80680810f1b0009a4800608009f7008c2080280800a814de230801e3506640050020c0c00be0800f250fd6c882581e66180230080059f6552f88024080010708001393a4da1003c081cf0f0002f88048251a28010608d2e3900005482063602c00030,
  0x16524800224cc9ec00246593dc0002080139f1cc208801e080214f025e2c807c13830c00f008008bf027da4851036fb64007a081240900169080dc0800b473b6448801e28a7fc0042080047f032538800203faac001808002692be0dc804c081f9c000e0c63b0004c087545500007880140dfbb0002801d88000c0080001d100002b313501002008007c30461c0804c0857bef00007880de08a8f5f00002480080800223080064100995d002208000c70298f88018031ff80038856388023e138e34006e50bba001ec0816505000118807603ca5c001a0800bf500530880a0080fbc5000a688074080004909b5008282082f03b0009ac802408004a90158d48088081b2570002c48060080001f0800071425965000c0c78cc000c842e140014080513501220c8054080028708002e3011f9d0018087029d00005c80480802b6d023914803c2d7f34001008019c70247d480a808e0b5b00006c805c01c8a4019c,
  0x7c7110002404b0c8000a1b8e740018080e995000324801e0802ac50b83c8809c080554f0015908014a54268004e126734006a4d08f8009c0801f39006cc08044026b4800220d4ed40038080045500da9c802a05fc30000c080692901ad2880c4084b1b1000030800e0800185052a24806a029b2001ee14a98c00b202d96001e2318514000a086a46b0000a880480801a050039d881f40624b000060a8494001e08022bd00dc7880160234b40012087dc65000078804e1f27d4002012c2e400160804b0b006c90806c08003c708a40884b84114d80004b17c20008a32a4ec003c02b674000e0abb485000008809c080015d08002ab00bcc1010c458e98000608246a700006c801203f4c8002602c59c00a2080296f0012f8803c08087f700521080ba08009f500667c805a08003a100f59880ca08000a703c834820072e5640006,
  0x8002931a94e0800601f2ec00240801a690d05a480128f3ea800106e3a78002408106bd0005408038b0b7b0001c7b1db8001a547d0c002208000bf1913a0800202f8dc000a050118006e8c468c002805ab7c016a65cff8051a0800577002a54803e080af4f0010b8802208009ef005de48006080005931030881580a4a78100000881f808063b3011cf881600800d2d54bc58800202440c0010137e44001a7e25f0003c2355e8001c080006d08001cf15a3e1008c0b4a2130000088006036ba400100a290c00067e76b0001206522c00060849de70000608044021e48000a100005914c424802a0819819001710804e0934f7100000c8062080aa8d000410805e0800823cc2d54809ec7c46800d020d618021c080832d000f00826a347acc01c4080445300b66c80040800509004a64800e08089ff00518080240800097080011b164709005a08012c1038fb4823a,
  0xa5ef0003408002770098b88012080c205003984802441129400540800f4f01472480600802a8b001bfc816432159c02b67d6be000f2270de4013608002573950d0804e01f014002a0800175050be0803208940401c003de84013a080041901c4d880ac5928f0002608014b1003524801603f64800422f3c940002bcb570001eb6bdd4002e0934e7f0000188002080143b00e704802252443000680800edb001580801698996400260817527000ce8809a02ba94002a08016f9000a808018085024f0001b0800660aa4c00ec08073e70010f4851c2c920c03a2056ff0004c960fa8001ea9a694002407a544000c3d94640066080283d00df5080080830bf50003a0801008295c10009c080060804b31000d8c80365cba28001e080e90b00228c8054081c1350005348042d4c220000c0807e9b0083b8808008010690108088054,
  0x800ddb009888802c01f5b0004e1bf1ac0030080a9df00097c800c31f0c4002a1225880024080149f1799608040080031d004860800808000890800139040f11010e080044f022dbc802808009f7216aec806203922000ac0830d69000168805a08001d31873ec800c1a2ac4007408004cf616b94805433037c02320802063011b3883621e46dc0202065c40001808012733b08b0801408007cf00dad8807019f848002008fe78001608013f306fa4480aa080786d00027880e206a55400844eb16c00060847d850001b0800208004c104c52c8012280378008e0d0b240026391420002e0618fc001814c25c000c0800757065004809862881400840825f93000dc483d00804d9b00c68480180715a400380dd98c005a08619ab0000508396778b4c00060800e7100242880a62cd774000c0800d81269b2c80083fa9e4000c0801d9f0009a4801e,
  0x11f5a4004208001370a05f08020cbf050001e08032090248fc81f202cfb002087c4ac001a6080bbcf00115480c608141af0002a8808a0803167000cd481b008009f5004c7c80ac7378ec002a09826800d2080615500107480180897e40024080191b009504804207ea6800b44833c0000c080107b191e08801e080d93300345c8014078374011a080032b006a70807c033b28003e0801d71006784806ca3e99400162bc758002008092cb0019e8800a01da54000608c628002c081a0230000e080100802395005f4080b49794b80084080023300ef108062085018300007c8022080329f02b008800c084b1b7000090803870abc00136bb400403fe1fb088030a0808bbb003f84800e064408001c049ad00006488bec003608009a30043c880060802c77005bec805c08045bb00033480d205ff50005a08021590dbd6c800a2268480030,
  0x8008ef023d00800e0802f81007d2c80160801c4f00aed8800c08097f70003608078080119b023a90809208029ab030e2c82b82b49b4048c0825da70001dc803c08822c00060af180004c6d24c8006c08003c752491080203a5430000c0802777001df8800a07e3840150303b34003e0800fa30018388016081987100081c803c082da930000548006080535d010668805c78c620000c038fa80076183594000e0ebc00001e08024af002be4806a20000076af1d0802a3f26640084080348b000ef480300a44b400a8c76cbc00c60817825000498832c5000002a771fac1a81b1830001e92f904011c0c5999b000004806a080bee70006a8806caa25f000501609d000427a6f74000a2d7c0800480800e9b00994880ae019e8400bc680a1c001e0806d99002228802804dec800ce0836dcd0007348016022920000870a6b0002e,
  0x817cdb0009108046080406d000384803604195800060aa42400360805855000600803608341210003e48032b0c33000c04f1d7000be0800065b95f14800c478ecc001202c088002a0800a9f274c5c82d815bbac002a2505e0003c5e38f80088657498004202cf7c001408000e308003b3018eb500dc04281c01328a97b000140809ef900f898801809f3c8000602cd94004608004fd025da0805008039bb008fc080160800167080020b07cf5d004e08000df080014b03b08900020806e9500020c804e1338c800486429e802c808004cf00c04882060803055005bfc80c42295240054080063d01e93c80120801bd71dd558800e9b786c014a0702e8003c10f510020808043e1000ba08036b115cc002a03fde0000802c9b0005e78176400200800287006c44801208021c1009530808a0802ec301ee9c805a0805e1300066880d0080041b00a4288024,
  0x58838001c0829b390001e0802c47d6980088d0fdb800d40825dcb0003d0802479a67800040acc80001a2d2324006409844c300000c800e654098003a38366400bc0764a4002e03dda0003808009f709f47087560801ec700df948016080040903f6d8803008229c70008b88018080025f00cb88803c08000c101c350800c027a9800422310cc0030d4589c00781a2014000208000fb00f4608058372c30000c0800427011d7880900804de1000948802408005930a34d080444fabe80004080009d08002e30be7a10002052934004008043a9008c4c8018180000b96c96c802608259e10000a080160802e5b0228fc802a3f0720002408cfc9500007880260807fc3003af48028087ebef0000248020080006d080028706449d00280384b400f2080103f02bf8882b808005d1051ef880600802ce3007d6883c608231b50000dc801c0a371c000c0426e4002a08005db06e38880bc,
  0x69c038001e6740ec00ba080022d0800301036c6900967e82cc02200800b9b0054cc82e4080247f001cf48186080240b000968803603379400a60768c000ae063edc00568196b8000a08004c10337ec8044080146b007cfc8028025fec002001dddc007608080e7005ca0804e08212cf001554800c08002f5050304801214d2280018080033d04bc4880800b40b800460801297003abc80740967dc00460800acf015f48805408086b3014f108008092360000c01bb1800665b06040004065ab4000e02fed8008808015110011b880b608011a704de54809a0800761047e68806e080ff1d000124825c08018eb00584485ac625d040002080141b00117880580804423000ca8800c08001c10e7e70802608001cf086f7480181b53cc0042cbc870001c080057739e26880a204895400120db1b0001e21f7440074c1bf5c0060549034002a,
  0x26fb00054072fc8022c08003731bf270800c0feda8003c022ce0006208001b10800269027fa5013c0806e7b0049448032101e0000101a72a000200800239007d60801e55bcc4003a0800119050cd0800e09cc4c0042179ad0003408062db0002e8807e080102502651480840806ff50007bc805a042f9000085ad4e000fc3c21e801a808003d1008c588230084d7b300009881780802e79001d888036a022dc000608001df0188d0800c1bafc8004408070e50043d080280800ffb00492080f20805fcf00f3bc833a08038330004f8801a0800115948704803008147e300198480660826111000328805801de680060106c08001a08011a103b38c8082dad6c0001e24375c001804053c002c080694f00112c80820804c0d000cd8800c028c20004a0ce35c000c1bf2ec0034b26df400260851c29000280801c29e1580072c9aca4003e,
  0x81b43300009880d608010e74bfd8c816808009a90023ac8002434f18007208022db03fefc801c01fa4c004401be2c006408018492505e4805a0857923000078806e08002832799948030080838f006e44800a0801ee30035b8800e0809949000a6c807624054000126c0bdc002ca84b1400602c1bec00b802657405d232aa10021008005bfc1237080181463e0001e5f5034001e3e6ab8002e5e7a540008054424005e0c048000120803aeb0289ec8032081d9c30001b880160cbc4c0008163fb4000a0805dfd008778807aaf8e9c015a0800bdd35f4008024080151700dcf8802c08119390012e0804c0275b80068042868002a02a904003401ab5c002a0fad5800180519a8000c0801bef005be08026074d140016084000700007880080802aeb010538807203bee40058db888c00363849180374,
  0xa332c00540d28c4002c0801c13003814801e08005b30cb230802a080a7ab00687480525ba9e800087befa8009606fb440034080295d000894801a08000b534240080060800869789a848060a062d400d2080014b03cd70803608035bf010ec4804e080062b08009250029d9001c095d3000540803c5300097881320f2f1c06380800a6763085c80300b69a400120802ff500061080041607280002080a05b000fec80604840f4001e037d4800160800fa12c3e5c802608027190007d0803609e7940010080177701269c800c2fa6e4003e08012b90028108004028908008408012c100186080840801c2d0013f880c63b14ec002c08019ab023494800a155a6001463304640130164d3c001a06ba800004bfcd4800186845b800e0080161904677880a2cc42f40166080080f062ad880a208829c008a08009f7018d2080b012d3c00204,
  0x80074f2138d08116682cb400d8045a0c002815b2d4005a3155d000f2080ed5b006d4c8018085c231000034800406b6dc002c08090b90026bc801008004bdd237748006b56470003c1a9b980032081c7fb000f9480dc039c5400540800d872d9474856642a29800be084ef550000b48048bfc604005a08014990e7d6880020800685005d4c803008083d7002dac803408015b5009594801a5385b80004480ae000062b09bc0086057a8800c60801f670008e4804e0800065050aa08106b00214003008000f1080040901ae8d016a080a6c1000ee0802808008510059708024080078d006bb880742609600012291484003c0c922c00100a87b2100000c803808006530042dc808a08025b101046083580800ceb6fd7d082580800287008a008108b1ff90001a8bf1e4000c4fe2b400120800a13004780807008027730144608108100006108000e902b8f10014080002f080030107c8b9002e,
  0x8337a900009080444b24b8004832c5d80030440cc801de944afc03ae48b70000320802d4900d1ec8034080892700969c80984844ec0036278f48001603e4cc000c26c1b4001e088008007e447d44000207e6080054081244f00049080ae0802669001e74806008001bb0800239009a8500120801c8d061510802e19971c001408000ef034444801e080028d0a48f080700802d9d0145508030083ddb70001b0805608146870010e480241bcc7c001e01bd00005408002e302490880f0ab5528003a198f5400300b2c8c0080081961f0000c4809c6e115404fc4665cc000e08029e900c718807c03ca20003895cb10005e0801c2700590480062c1468007204377c001801f35c001a08001fd009220800c0f0e3800361250e4000a9a9d8800c804e808000408003f5075e10800e0850dcd0001348052,
  0x538cc0007c080009508002f5064f0900501d3d0800b839c198000c08002331103a0803c08005bf0031388134020b4003360acc4c025c0231b40006508e300044080056509c6c8809608019db03515c805208462050000788012080553d00135c81ce0802f050009d880ea01c26c0092080083f00d480802a0d60ac001e0800b29001910801008014710030f0803c08009710022f88002080c14500413c80220803145000db080ec6f93e8000a0299dc010e01d718000808024af00ea58800608002814898fc801008004d5036d4480440800f5908eff480cc0c6004010e08003fbbf4e30816e08073610056e482aa0801525018f60800c08032b30014e880020802921005cfc802408021950039bc8004080914f00857480386eef240022080013d04314080440b2838001c04b7800066285e1c0002c3cb90005408069e5006a28822c079d7001bc080163d08f4d8800c08008f92300a08048,
  0x4dc40006e08a78f1000044801e080728f004b088012081039f001edc800c0801475001c9c80160ed9c0004e2ed814004408002930574048190080ff2b00021c85ea24eb78005a080127102bdec801012fe1c0084800d0c007e08006ad009210809c0801f3905a318818e1f4eb4002e08a138f000060801e165bc4000e63219800100802fcf045c4880180358c80038080236b0015e880167f5684002c08066cd00539c800a075150002c080363503c548800c0800649065e00807808009ad004970800408000ad393828805a080096b17dd4480a406ca64009a21e2c80080083305f000488815620eea40280080024b043a64807a080335f05de38819001bca8010e08000c71d268c82480551e4006408018df06c0b480362fe3f800207a1ab80010080058f056dd88002c0a66c001008251db00081c801a0801afb01b6808018039c70000a5f0844003e,
  0x9498dc00280559ec000eb564b00046080023900900c8068081a68100052c806a19b780006e01f13c05f40803401018794800a0800f47001f988024080044904cf20806818e4b0002e0801df900090c8018082110700069c800e367eb800160801273002a54801a08000e307cb28803c10f450004008c70a9000030813401eae8000a084380700014480620800dd54f88f0802805af0000140801faf02e38880ae1067cc007c080a8d700174c800c0800a63480bac804808922c01680802ccf0264b48588080038f117ef480380695ec001c0806c050008f480300daa0c00c208040bd016ed0803c03a6a80024069230003008000e5019270802843c80000420866f5500005480360808ca700243080141cc6e8003408003716c13808026080292308a00480400805ad30008c4807e0764b80038080164f00c2c8803086c66800e408006d9ac8e6080540800ab5005278801c,
  0xb47104004808017b9085ee4800c072684006c080001f08001390f59c50050305584009a0800b890bbce08078080b8f7000c9081b84f7e4001da0819d9b00127c805e0801c5500135080083a0840002816a0d00048080040f00b8e080240800371006558802a080f4bd000fb481707530a40064020a540036081d5390008d08008272ae000400800269013260801805cc70003808001a5016180813608006f10040bc801a672320007607f11c00360809aff000378805608011a10015bc808250e3c801d0080039700e488824a082832d00008481760c3038005208014b7061d0480b005cc740082080005906ddd0801805b080001a0800e8f0010cc804020ac0c00500800c9d53bfcc80121232180052317634015cbcca8401ca080010f080028d0401c900460800fd306d4ac801e08003293d527080440800f950038d880040800119010140808c118498008a02dadc003c,
  0x196850000c080bbed0001b880040800c5b00f090803808c1e000480800035080006b0be7b100060800b030eabe4802408079070194fc804e0c3b2000e203ee5c003602c730003c0800815009318809e291a940012080da1d0001a880344c3a10002a2073b4001242493800540880b00038729ca0001279264408c2082b7f9000078804a080a3a50002d4801c0802c57001074800cb6696400604c926c002c0da7a40042080099b06dda8801245832400340801981007b0c802a08032c9052278801408236d5000110808a0839b5d0000648034080040701302c802a2e5660005408001c90097988072080ab730012e4801a08002f5194860800c08ee9510000288012044fcc006008002a55b7f6c8064082328d0002c480620404a80138a093280040080011b0b33288036080142102757c80bc08011c300224c809a080008b08000b32d8df100060886a910000b4802608ac380082,
  0x40808400960802821054048800c0828dd5000960806e080f21d001874817e08029c3013578803206cc44001008038e1000cfc801a281750040c080038b068cb8819405bb70009a0800175053b8c800e080035500718080129f743c000414df24001207c3b00002080207d00974c803a08c06cd0000a881680800a9f00946880300800853002c8881c43aff000052080179500f954800e089e1c1000040802833f69000320801c8105df4480245ede94006403bdfc004e0801acf01092080140801f0f0b2558807617e56c0008081082300011c802eb8746001521e25340514080e0b70001bc80088c030c00300800f5302e594802e06aed800aa08219c0072022e10000a0667a400a432d4cc01ea08011a1001da080c016bea00042080db4300281480180803fdd0139ec8056080019139c380802a03904c00300a4e0c001608000bf080048b0460e10038,
  0x8003a900ad0c80540800ed504c59480b20826fb300015080d20fbb1400980c7b36d0000048036116e70004208593a10001648004080041b0037bc806604ce7800d23b5d1c007208002410076b08126080095f1b492c80a45c6a7c0048092255d00001c801e236110019e04e794000a0803e0502e5c08086095293b00001c80a008002bd015c9c802006e8cc01802f3fd401440803e81006f94824c08006fd01b7c48046080021d039dc8804e155de400b4684984001e6b1dc80054080103f00d1a080203529a0005e311d5400a208000e33af7a0801806d8900012080bdb30040bc800608005e7004c808090080157f0025208020080a0df0002e0806008077f300b4a0804608019c00180361ec003808b14cd00008c803003047c00222cf0d000480800329046e0080300689a000300800089030fc08138779a30004e080133700b784800e084d789000128809a,
  0x1a8b0001222b324000e082dd49000b30801610d52c0024080058f006fcc804408022b701bdcc80340812b350003fc805a08001bb07a7d88002259c9c00520546300032213ba40006080585b0065e080703795c000140a9a26500000880a20803dc900dfc48036080e1770006e8806608000df50e02480185f860c001e0800649005890802403b3a8003608005db0a57ac82b6080302300183083a4095ee80096080015d08001a5071b4d00180c52191000004801204ddb800420203840004ac287c004839dfa40032080a0ab00ee18804608054530013d4808a08004c18104c88012080244105c634802608026c900083880185b7a680034104160005008015b51c400080240342380018080f2b300027880a608000710404ac809608007733741f0802a04547400d24662180012081ba250001a4800e0800ec3000ff8805808b3387000048805c0802f4500095080120821740198,
  0x83543b0000e4808008007d318f0c480b87cda2400420804eaf00c738801e062bec005010f1bc002a080025f0135c8801003e808000c080154100fc3080a4080015101d6d88040080002b0cf168807e0801ddb0012b487020bdcd800b401c62000481ce5d0001eb3121c000806595c00240818abb0018f4802e08003f1c0bca080200826a130000e080480802dc5004690805e0800aed002754804808089fb00155480140b23540012101fd800160809887008c64801403677c001e032488001e0820a8900008c8028080004f12b574800208032f902a7a880662d286c006a08001cd0436988014080468104f51080dc08001af0a7238800e05b1a4000a08089cf000768800e26cc84004c080264b03a404806208006f700425082a408095b900019885e208000d35f7c548038084d2e50002bc80460423d80066080030505ab1c80620222b8001e0800f5900bbe4800c5d847c003a,
  0x5fe380014083e8db0000508058080008b0e5c8080180380d000a209734b500000c80682f4124006a79a448008608004fd005a0481080801bd907f894836c1e4b1c027c02e96c00c4080008b3917dc803c04c7ac002c08002ef00b70480dc0800d2d0014ac801208000c501405880b44cb2a000800b3420001e08001c109e854809608065390003e88064154b90000c080ae49002f28800c021780005a080061f008964808a0ff1f8001a9781fc001e0800dd5228f28805208011f500c0e480f81769bc002489b7a4000a02734801161c15fc017e0801223020b50824c080040921f88880aa08010c109cefc80842e4cfc00240be60401845e3c8c0162080033b2f40d8805050cf98000c0800617016570805408000c1013eb880609c6b68003a3a2024002a08011270039c08014203278003c0fc2e00030054d40000a,
  0x8007cd00b7008174081e44b000d98804a01dda4003c33850c00061eb90000300888bd1000020800a01ead4003e04f8d0004602f18400ea08002ab00c39080180802a89000d808002080043f031e34801e0801591045740800c12fde8004c0884ed7000030803e0538f400b89f516c01343bdb2c01fe0800f07018bc081420679ec00b0080a1ed0002e480cc805d6c004e17d058003c080345700059080be080048b00330c80563152780052080337f03b8448008080154100f22c806a080004f0800115612001001210422c00080800313044444800405fe2c002413cdc4003e1df500002e0809f0500132c80c0080064100ee5c819409ae8c0670709dac00e60800d0f5ab8f0806a08000ef066e64802a045df8002c0421f000040800257494808801a08212a1000de4801e0805b670252088054247d50001608003a901244480500b86b40046,
  0xa3950800280800c890061f880180813c39000198802608002690397cc830c08000c10184c4804608000ad171b88806208010390080d4803608001eb014728800608004eb2757f480d2bb6598037e082a0c004c08d63e700003c802a080009782ac40800c4bc88800140801d71034700807e30dd240022084f3a50000c08072283d94000c9cdd1c001e080010f00e808805a0810843003354803e080658f0095a880fc1d2b2001a2129cb401f408765c00121bd4b0001c0801d0907e5e880060247a4013e081dfd1000ab0801e08005cb5fd02480920801511005c9080040803d43002178802a020424010e080605300a0388008080042d77b10880707ced38001a0bf414001eca7ee8004613c46401ec0801d99089ab481b00828c9f00015c8008034a74002a01af300042149ca400a804d37400181e278c00160807507001ec08054080204d0115c8830c,
  0x8006f7a4e74480e20804f250175f8803c0800e753cc1b0824204b404006a67759800420800ec3001314809e080088331a91881d40803bcb00073080280801ac9004560806208873eb00005c80344f3134002c080545500abc480120805e1b000ae8800a08004630043a4806209f56000360806949000284802825e53400603693cc0090023de4001e080867d006378809c080061718795080f00800419652a7082a8100051b004a608064080013d09c88880f23a71d4019608f238008cb4d870009a02f1240074087f9b70000ec8088086566f0001ec8018080eb3f0031d4800e08718430001a8800a0801b41167a848020080023b011cfc8058080281302a7bc812c08023a7001fbc803808018491bd8748286081e3b90002a08170277d0000b419aff80016080043f0af5e48024080060d01b77480320ed1c0009a080f47f00129c8030080074b356ba4802608006a1c4126080700803215005400801e128e2c0026,
  0x2000003080002f92a731004a16039c00880a32e4007208023c901e3788048152268004208001bb0942b4805403d0d4013a084ea800060203740024080300d00a9c48018090dac00040800cf7239acc800617148000a806e3d0006601d1e4004e080013d0140b880480810519004bd880aa5e7f3c034e08001cf03a5e880340ab96000120803109003c3c8008080335f00086c808e08000430af9b080780802195038d60803c04e22800720801d69005c0480120800abd1a1a2080d20807603000264810a08004a3004d98811419e04000ee02d3b4007e01fed800240800f0d108c60801208072fd01428c806282d5e8002808000b50336a880842698200008080044328d930800c98b238002e08066890006e480480bcebc00081d6c740048080040f007c9c80460800977013920810402f96801240800c2510f29080500d17b0002a1eb9ec0018,
  0x8019db17ca90805608140fb001da4809c4d9efc0046080006d07b1e0807e08000fb01971c803608005770767e880c808442801b4738c00005408116db0003a88014080047f1bf9b080126df1440096407d2004a83501f0024208016c3000fec801c06f2ac00502f3564003a0817e33000240807208000fb0189b480140341a4002e080144534a028800208175a300017c801c080040f16d10c805008c0e4002204735800060808095000e64805c8e04a4004008001f702beb4809e136a9800c60800eb70011e4805408a79510000a4801008004e101719c80e4080017b020e5c809008004270090b480140a5afc0030066314002a08030d10618e0800c08007eb003f888004080013d0a36808092a6907c00d02e4c640128cfe08c02640802a89000ba4833c13e36400f608076550061c0803cac4ae8000419b8400018092af0001e0804fa90006fc8042,
  0x8005db006964801205db50036a0806b2d00033c81e808001cf00c1fc80300803a790214ac80220809f37001818800802f0f8003008095ad000e48800a0a7fdc00381cccb4001c086214005a0803d7b001fc88002155e54004cce8e0c00e60e38a001ec0829c450000b8801c0800b65160cb0805a355b9c000c081dc5d00008480e47321d40018100006b34a784801e0800e3b09e490803208004bd00ff04806a080078b017fe8802c0805ae500acc0802e080016702916c801804fdc4001a08003d700578080761a20bc003e0801421069a78824c080074f032d80825808000c708ea508010b7b8b00012080dcc700131480482008ec00246bb41c006e097b319000028803c3d8a6000720238c40054080cfef00020c80100801471000b1c801e0800b8d1ae3f8807e027eac00302eb12c004808014753649bc8030080279d041fac80061382a0003c0c7548006c,
  0x7fdd2c003a031c500048220860000e080089f68addc8018021f1c007e0a80dab0000088048080035569b3388046080151f005dfc81ac0e8d5402b82f78ec010e08001df086fc88036149a940010158f940026083559900020080100800dc706fd2080180a22d0003808010930667c0800408000c708001b703cd09000608016a9002dcc80180800be900153c8012080020b019c088018080042d01fea8808a08004d5012774805010fbc4008808e239f000024802a879e7001e203a9fc01ec0800287381d7c82e80a4f6c007c255144001e08003ad0bb77080241de9c800140800b9b6ab98080160806d73009204800c18e0dc00ba10b7f80078080033753a3a880ce5606a400120b05d8001e275e5400940800035059484801408131c50000dc801e080033526aa70801c0483a800fc08000656248a082521b0a8c00080519d400300808cf300080c803c,
  0xa0f8f100000c8006081e1f30006a8805408001f708003a101ec010006083824b000684804403e1a4001e084eeab0001d08006804dc400100242c400322a6b2000300801091002cc0800c35e6a8001261da44003a080006708002bd121bf10050af1b3000300abd30001e048dfc003651ff58007e084c34004c10583400500801fe1003c5c805e048138000e0809c11006014804805bb7400880800061046a6481400800f0b001054810c08c59e300005481bc0801a350016ec8228536dcc02c036f8b4001608001390b4e10801e0800c319b058c8036080019128af5880145b69600004080009d022f68802a08403b100003c80020801ec100e800803a22c11c00a40800755931fb4801e4533b800360aec8c003c080b0bf0016dc801815233c006a08001c90298e0804208013810117e4801a1a63c800dedbcd6c03ac082d39b00009c801e3be3f8007a,
  0x801e17000f248080084488d00010c804e5ec400003008027530015208070943a40005a080007f11cb8c802a09dfb3d000018807408070ed000310802208005bfab3da480b4080051701fb24801a0416b00010b56650006e01be74000a082748700006080800b4160002e080018d080035900ac7500361cb22802780323a8008a0b382403ee08082b1002d48816e080081506042c80240802f8302e64480180496bc0050080033b00455c80780800281720694800408002a10061748002120778000c8cfe30001005cf70002a61c2540026240af000720807825001f64804208005a73810b88078080e6ef00030880ca0800cfb0050dc8032080391d0461e080ca0801237109cec80260286400046080006708001510be3d5023a1089c0014a32b194003e166df0003c0800f95386ac88012023dd400400803bb70010ec800e06179800b474881000d62d3f6c0498,
  0x80210d002d6c812e4bc3b000dc080274d00079880780382c8001e15dc8c00c24e0008014a08219a70000d4827a080076d1846208044081d65d0007a88054080e16d0004d080180800029162580806408000d3080017f0a76590182092b9c000a0800fbb378f60801e065eec000e0800185080044502240900180887d7300003880700801b6b002958800608004c1005334800e08005b307457080220e0f04005a111258009c080722501362083601736a000ba0804b43002d24804e080b8a500015080200800301360b9080240800c831522788066ca520c003c0805a170162dc80e809960c0056ca028801f205a224002a0799f000120800d0f06657480de082a6d10001908040655c50001208009fd6c255c802413c29c001a080c659002ab0801008002d716503080a40809ce300081880120801223395c8c80be02a768002408728950000c081f80b58f000bc08021c7003d1882e80804e050011488136,
  0x1a9b8008a059e14009c080a80500026480a21c135801d6074b94001c08001a5012edc80c0a98e7c01c202a4e0038605090c014217181000180800a9f01eae08006080017f010ddc801808035b70176948018764f040024080763f00048c800e4da13000460a120d100000c805c0801f51026c448006032780000c08072a3000308804e0801b7f09c2fc801206d378009040e838023a12a97c00c4080ba0700015c80320edb1800340803f79000b408104084726f0001188096080025f04c9dc81e005e81c00f4093b26500002480300342cc001a023f3000a0086aba7000090803279547c017e03273001924df03401a00bbbec000486fea4008c08023dd00811c802a08021e500c988801c0800095070aa0800808015970068b0802263de6c003026a41400563e0ec000840800265006fb880dc080010708001370ddb81002a,
  0x8059f300144c802a08017f5001c68800802c0c800240855115000340802a08001850ef2cc8040081799b000b4c807e089c3d70000f0809008002f50705f0823a08e9df1000024804404109c00c60800c3100f0c8821c0800c895a70d081cc0825f45000078803021d00800548b2750001e080045d0091ec800208005930b4d308042644344003a08046f9003e88808612f43c0070cf9a8c00685b20a40006bc9b1000540e8b38001e0801159012a54832a0626780064080157d2e8b708014080cc1d00158880e8266f8800360800e210038ac8024080050b2f484c80a20800a570f0c00800c0804dcf000a98837a368c5c00f42eb5ac0038dd96d4001e0758200054081125d00087880281c8c78005c0800061046190809043c310002e08003fd07ec84800e08302e30002188054081370001608079f30064148002080249b004040801208008ef003bec800a080040f08d5b88018,
  0x272748004408000ad08001cd088481007021e3a0004408001a300c02881968a8e4403b008425d500041c8040080121f008604800c0800f6b0010448018dbd91402c092731c00760800a7b209928812e080102b00336480120806efb00057880360817ce70001fc8058080531500894c809c0d9f14002a0802f570593d0804425a1c80042080fc9500025c802808393dd000264800e0800df3001da8808410000832403b080360325540004080cef500125480380802e33010f64805a080495500699880060d49a400280804111000ec480aa08012473252f8801208e6940022080009d045000801e02fed40470080572300059c828608e1395000048834e08784390000b4803008006a300375c801804e294000608016db000f60800608188090015b4800808005a7010d8c805208001e7080048b007fe10026028a6c003c0800dff00299c800a0801505003348803c0a3050002008add0002407f7d800181365080076,
  0x800c110213f4807698df60015608002dd0796bc81ca08016ed00292080061e86a4000a41cc4000380800737002cb080b208003ad036a5c801e08017e102997080147141180024080004f08f2c080362d3cd400040800f250ac6bc802408008db029de4807e0801e6d02fe38809205f5b4001803d0240076b06dd8000801d128000408000e906093080aa0b6e9c00a00800295921c84801e1800017c9b8e0800808049190037708028dbb40000aa22aec40258c815e4049e0f90400040045fc000cebf9f74001c0800fa7018a1480200acc8401e60800e35003020801808015f701a4b080820800eef026934804221d158000273993c00280804d05015a5c803c082961100024c801a1ebd08004c080a543003e70806c080015b08001c108ca4900740a9bd000100861c070000308024082237f00034880364311fc0024080012503a32c803e0801871044a388058,
  0x8cdac000300801b3b00c6e080ea247784002adcd2580276081c46300013c804233c4a8000c045170006a0802cad081e64800e122240006408041ef039b28803c0800071055800800803bc90008e0cbb5c004408001eb0fde448034080035900df7480c008577870000cc81140800305080033b01b1d5004a68ea3800e40261e002c808005297f2810801e080a83b000ccc806c08006d338306480a8047d24001e44c370000e048bcc001008018df0ecc3480140807c8b0079cc804033b82c002608314fb000080809429254801220800ae50792ac822e0797c8021c080130d068f80800408006491673e8801408167cf0001308012b11da4005815deb4001e01f7400006b7ef4c001808009c70d1d0c80480e01b400a408044bf04f78c803a080106901963880b407aeb000020800a13026e04800a080772d0002b88024083191f0000f0812c01fba802c6,
  0x36870012002a5d0014c4bd26800960800259080026506f52503040800b5d01038c802c0800c7700c23c802405d644011e080051501eac88008083d37f000068802e0801a8906df1480120e26c8005c080577701dc208006080025f0077248052080006571d8d08348047fa000f008055d901cb0080300277e0003c0803275001d88802038a9680048c839d8001208017e10503e4805a0800d8d00c6808060080115f1bd7c081241330f8000e080065b00c2d482f8099ce3500000c802c0808353000fd480520e0970002608199190002b48024033d3c00c409061b300003c80300801edd00906c8002395cb0001813694000100846ab70001e080023365b40028121b0c0020027dcc00726152c801060800e3b11009480d4080217d004bf480d00802c5700290480900803fe900a67481bc047f6401f408027190b067480a01b138c004861560c00de080061f004d288044,
  0x369d80008080028d01b9b8800a08001cd0b74bc800c65307c004251faf8001e092ed400360888999000120802402494800d8080a4ef000b888054080121f00eb808002084bb2100017c801ccff26405000f179c0168080c72d001bac802e2c4bb800860829201000374800c14783c000a080016700c8a0803046f080000e0acfb400120268400004080490d00451880a40803565000a70804008bad0003c08045a300ece8803c068b800030080187d134160807808003e506789080500802add0171b08052099a2d900002480b03a3a6c00f608003b92038a0803a1790c400c80800e710173d481a208009c70b5248824c023f4002707055a0000808001b70e7e5080940806db700199881220b84bc002e021828000e08143950007fc80343da964000e0aedd80006080383300391c801618e2b00014080d37b004eb8803c7ac5d000a0,
  0xabf32b000008802404b730003c1c54a80064136f50008a0800dab067fec804a485128004c080d9f70001b08006081a809000114801250cdc0009608006cd279f3c800208002b3080033500fbf100289d5540004e47ba4c007808005b3728eec80080804e9b0009748052080029503fd808078084a4cb000330802a03897c007e08001af138e40800e3acaa4005eb819e8000c0801af3001d10805a08001a506ee74825201f12800382ccf6800cc0801f9702d2f0800609793c001208006fd04b5c080047cb4c800840800e355456708134085192f00008881de080010105283c841cbc5004000a0b31c0006203b68c001c087faff0000cc80143602bc003c0b7eb4000a029f700042080df2b007584801e080074b011f7080260e10d40006099b08009606f6ac00640800295080033700dc2d00202aafe4019e13b5f801980724180028,
  0x80250702bc38800647bddc00120800fd3468dc880180800b7b006738802490711000480801b73000b40808c0801169003458814e08089d100024c81e808042050068cc802a0a0146f000008804608000d3080012501dba50012d71828001e0804f3f0011ac80060804a89000330801e01d79c01440801ca5003384812288fcb801d2081032b00024c807a54fd3000120f5674002a5190c80028080062b005d48820c01f8d0003a081fbeb000144803c0803085008b2c8038080463300082c8016035958007a49315c00c008b05bb00009481e4091f525000024806e0800709367390802a09fe0c003a7054080036c7d94c0096431fd00020032530009adba7ac001801ca1c0014081d9dd00027480701816d4007e091fc80152080018508001d300e225004c0802e7900ab2480b00260d400de08013492d51b081f0080031d00675080560213bc005406b99c0402,
  0x8001192307fc8060b30e8c0006080a58b000c00808cac167802ac8b0430031c08065c500910880140949daf00001080222b11e40014077d7c001690db4800140801999015e50800a08009f500d6ec800e65c440004c0825a87000ac8808a080043f006abc801e0801a3f1281d8803626b224006c49e60c0030ae9cfc00de08000bf1c6b7880080800ad9006cc8802a0833c7100024480b40817ad300033480a808089fb002dc4818c0e2cf4021008044db00304482e208537cb0000a0800a080016f00c60c80960800191907860801208008ad9b3de4802413d4240092080cf5f001130803acb5014001a3e5b0801e60805633007c4c802208000650636a880064a20a4008401bd7400263b42c800160a220bb00000c80125a6e28003c0800dc700d890801ec946a4000e722e1800960802e9701847c80b8080002b1e55bc8128080a76f008aa480f603e8000004,
  0xe8844001c0800853005fc4804e08004b1c64f80801e080587b00173480187d4bf400060800a61b07f4880140800049080022d031ba1007208003b91da0448022080aa3b00031881b0b51aa800fcb17260009c080090508ed588018080e02d002178809202a53c006a0666000050091e20006ca40d380046079f8c00c00809953002c9480da080058f04e5c883a01ffab80002070e3400240bae74005abecc48003c080227f00bed08028080421f013bc0800e0800b6500d58c8010981864005c084e3830002bc80041122e4006803b1f4003c08006ad035734802a03d0b8008a035b3401ec7240840168a10d4c0016080c2ff003cc0800608003a101455c807e22e7f800860e8fb4000a08018e5023268801a1cfc94004c08005cb1a688c80360743a00018032010002402b3c8001a65d57400280807091000bf4800c,
  0x800503028d34806608005ab006a808114d89828010e080f60d000b1c82b82a26340186080158f04d640801e080260f00069c80361bea48006808aad800421239440018080bff3005194800a081a8e10001808032437924000608350f9000110805a08394bb0001c4800c080403f00367480545608dc0018064d3c005a0800fb30372e88006080127302af2c807e0800617005410800a08006d9003bc480142747b400d009249c002a080097110c980824808009f7060a70806a053c64000c1392540030383b8c006e080d2a3000c58805408002410132a08306022364010e023ae8000a5de06401080800de5395cdc803008024df010dc48030080032b6c8334802424f68400721ddd08001e0800463003c0c800e08002bd008d5080a80801aa70c454080b4c25fd801b604dd5c001603c3c000cc669f48004e17c91c0006083444b0006008056,
  0x83d7f500023080180bd7600004059b38001e087651f000084802008013492340ec804e08028bd00134080880809b8d005310800e080d99f0018348100080084100a50c809059cb14000608006cd002e08800e081234d000394802a081b5d70000c8801e0802f0b000d0c804e02a2e0003602cf3c0078080411100050c813c08001fd0111cc824608011ab001a408338080f8630002b08030080011b559af0802a0640ac013c0800115079a04808420cc94005005c6a40012080100f05e8f8800c0800449004940804e08002935050b4801eac0be8003a14b38c0006080047f04cf38803808003551955c8803608064c1002794803a091dfc7000048801408020ed0d0310807e3f007c0040b838e4000661d628002008001df04d8788118080149f0018d8805c0806ae10070c082c20820197000684802a080137b409818802c0a42f0005418e3d8000c08000f1187810800a13994400621f17280016,
  0x86285b0000f0800e080a93100023c80040888321000114800e0814d55000b30800602d5e4002e0803761000558806e0228040108100fb400ac0800445068934811608000e509293883d80801cb7002bb881ae0d5b640030080004908002bd05cf1d0014080016101a7ac809408245d5000864805c035e6c001207036000160801ae301cee48014080894500a834802205b1e80062080df330008548088b38ca40086080ca370018b8802a080fe750009f480b80800a6700999c80a41038f4001c1f48d400120802cdb043e008018028a100024d286b8007435de20001808077f9004270809a4e6bc400b40c363c0008080024b0200e480823339c000260800e17367a74801e9664a801b4079230015024bdf0019a0811f4b000154814808006f101bcfc801409c1540034080fadf0001a4800e08001a302c14080ee08001af018624828208fa6000f602d2940032,
  0x151038001408001bb0b2a50800a080ddcf00240c80200801849001e8c81060828fc7000390817c08003055652c8842607da4c00360804fbb001e20804c080103d2c04d8803c43f5f0000e3e4efc004608026ad00136880a40bf1e0011815b3700044075a5800e48234e0000a3682d4000608fdc0005402f5c800180803979068418801e0819171000eac800c170a9c00420800de5058110802a08001fd08004cf015dd5008a712cf801b2080dc6f0023e4801c35b73400120551b8004408e5200036081dfd700079c801c09d8b40018080161b000dbc86c2768bd8000a02f22c003008030a30513e48008324ac40034089688d00002480140808bbb001db48006034108000c082eff3000050805808002332f06a08038080008308003130528b140403caad00020704f90000a0803941023fdc806c6abfcc02cc08011ab010cb48010080017f06b274801e,
  0x29c7c002402a1ec0072052860000608010bb017a6c8038081f6a50000dc81c6179d480060219dc800c00576d8007421faf001ba044e44007a088b1e7000038837215ad5c001008029d7000a8c802c1dae540006062a200064080349d00e358804e08003fb02223c8020080075700c88c807022a724006608031f7000e70804208000fb080013731374d00800800de702828c8004080025f2a74dc80500802dc700901c80a6511d88014c2065c00142080013d017dfc807408137350007b48048815eac0022080acaf00108080320800fb35b4714804606fab00032732a64000a080082307cfc88018082505b000288809c080107900d5f0817c08020ab0069e880be0820651000b4c810a02294800580800a99066408825a0801edd0154b48066080128f0029488028081af80012a8744c000e0801387066368809403abc000441418d8007c080002f0ec6408054,
  0x801ecb094afc8030055814005e10d130014c0813c750009b880121ab5d4007003c87c005029fce400240801c2b003fac8030240a3c0004070e3c008c080044f004474802e041c10003c0802f27032d18802c080ece70005208070080d9730066008018028ad000200801c270115308004080052900a3f880b40800a1f0020a0800e08022910029ec804046fca4006204bdc0000462b578002c8c54200036080143301600480be08003590332b88096050b74001493eb34058c3d9c2c0344080032b0de17c80900801fff0088dc801608072070003a8806e080023902890480180838dcb000484801808001f71d0f6c802803c5ac0012067cc8007a0c5e84005208005bf1a7c908008080191b003460804e0800c3103f32c80340f779400120800035080025f3ccaf9002602bc4c0046448aa000188dfed000960bda14004e031218004e,
  0x32e3400252020e4c003a081e589000078802a094518f00000c800c19d4fc001a08001bb00a98880180800d0100bc08803a0805ffb000eac805a04f2f0000622f08c003216fc40001002eaa000500800617011500801c0806dc101816880b40800d7919c4a08060080201d04f6e080780855f0003c0928d19000018800e0320e40058080c7bb0001a48050078b540030027f64009a1d4678000c08001070d0da080120800eef0030b48030243d44000e025180006a080299b003d2c802c074924002808024cb0e786481b808229c700061c85ec080683f021f0c806c2a95c4005c,
]

theorem S0 : RSFrame.seg 52999586000000 52999586998436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410014510410104514145550004515151451510451555454555551555555555555555555551554515555555555555551455551555554555555455555555555555551555555555555555455515555555555555555554555555555555555555555555555555555551555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999585991808 0x0 D0 7629 = true := by decide +kernel

theorem F : RSFrame.finOK 52999586000000 52999587000000 52999586998436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410014510410104514145550004515151451510451555454555551555555555555555555551554515555555555555551455551555554555555455555555555555551555555555555555455515555555555555555554555555555555555555555555555555555551555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999586 * 1000000 ≤ n → n < 52999587 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999586000000 52999585991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999586 <= b) (hhi : b < 52999587) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999586 52999587 RSData.cov b hb hlo hhi
