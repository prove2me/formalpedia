-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999664
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:42.603355+00:00
-- url     : https://prove2.me/submissions/fbb5060b-c03b-4166-9c39-4297f5bf4465

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999664. Every even n in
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
  0x804e950196e0802a085bb01000054801e080100300a1d0803c022968000c8e9b00001a08165b5001c84801e08032cf018470802a08299f30000a4809c33e56c004608016d3007bd8802a0800b5103c4ec80a80766140006080a3510099a88056a2c524001e0d08e0001e02658400d001a574002a08001c102751081520a5cdc04e408021dd0d50fc83c808052db002da480286cf93c00140802ce300632c80180801b41000b3c8016086e729000060800e080594b0007f4800608001df5eeec880580801f670064088066028944000608001671ab350803008001d312e610801e09c5ac003c052adc0020080682d01b1ac800a08005d502b63880124d31fc0002080033505582080160803e77007f5c8008081cec70001cc802a0804d0503e2f0809408060bb000528804401a92000240befa8000a0800089769efc809c087c6c002a01c7e8006c258d20003e0802527001ba49616,
  0x86f3af0000c0804e42fb1c003c083cf6700003c802602f3e000ba02a82c009405976c018e4b5668041a1643ec01f804b46c002801e5f40092d3fc70000408000c7d886b8804a080028108002bd007fdd0064080877f001ee480020807f61007a088054084bf610004008030783e20001e080011900f27480e208000c12cb7a08036080095f002b8c801e086a9c10001f88146056b84004c080722f016b6c804204029000180bb7a000180800053154dd08006080015104404c806204e560008408035e704b3f88010080180701b19880900ce028007e08011692c2734805401cac40012690ab00156166cd401ac1a4ddc04e485fc7401580803b030122cc8040036294000c262374004a04b878001e260bfc00100802dc706afec808c03c32c000608043570171388022080247d0968f48008080393d0005fc8016080a4630001c88024,
  0x801c2d0dee2c82a6080ce470006d0828e0f5c8403d217219000b209b724003c6405e4002a08000c7162600802a8577540012431d180032095172d00001480220801c4f0029a0804e01b744000c0c01a4000e080386f025c70800a08027d100ebbc800e09459bb00002080c0025820008a2895a4000a08a1863000048804e0801eef000c6c80020410180070080136d0015788036082823d0003e481441628340254080644900036482b808a6ac000a08007cd01f458801403be3000220357fc0006083af970004208042080009536e55c80300804c1b0243fc80060802bbd002130808003ec9000580803ffd007080802a0805fa10046ec826c164adc0006080326b00365880180ac3e8008e0807c190088ec8024031e84001408377770002e48022085930f0002b8805014465800764fd5a4016a020de8000a08001bb011f4cc018358e540072,
  0x8008dd0088808098081e205000c10806a186dd400620a46d67000008826e080061f01692c80cc0801b9d03c48c843247eda0002c080028d0a0ef8805a082bfd30001ac804e04d46800169eb1c4000608000677e24008014081b515000308805a03dc6401600999e400300875e9b0000e4803e0852c8009a0a9e9c0032087f53700013080100800071024090802008002cf006d70803c0801a87001da880a601c8fc000208001fd019e38801608079af00039c80120800167281bf880140800871001bd083600c52f003a2043bbc011209e478d000018801408207df0001008022051a5c004e08001bb0081608048080821f002b50804208028db0acb3c80b078683c004c080118d0749dc800e176f48001c08000473ce640802608000ef07d97480460800853003c78800c082742d000450801e08008a51ede54801a08008510036e08016c54cfc002008745e70000bc808208001750a21b08030080021d01cc5080aa,
  0x80039700bc04805408011a725f374800c080bc33001914803608054fd000d50802408b2a5d000078807824e89800200dcbe800b238f16c0098bf626404621bfbe0004e6ca934002808006f70039cc802a08003ad080075500462100060af80c000208085a5003c1080160d9464000e08001750139d88060a48598001c0806f8f00039080aa3d862c00120cf4b800040800377012c90805609891070000148028080017f020814805408006554b7e3c804408006bb13b2fc8024080281f0063d484245d617400600ec4fc00067611780032429f64000a08005f322d2b080122567ac020c52fb1c007810543400520800815867b40808a095ab0700000c815e0811ae50001108016144a5c0006069d9800260804ac3000a848016122640000e0808b5d001f9c804c080033b011454802a049b7800bc090c4000821d8b84006208003ad058418807c,
  0x80aaab0049ec81b808016a908c4a481f8ce38b401ae210db0004a048b44004608003730053d080060804b3b01c374802c4a9654001c0a8f0c00c642fb28004a3c24c4016e080c88d002c78813008078dd0009a880128e5ef4001808041650019bc801a5205d0000408001eb2c881880b0259bf80036317fec00040801ec505a954803c08000e3055674803608003a138f910821e0804f2d000f948300244cfc001ecd8e380016080395b00a83c80244710e400181f821c0012080cf3b0003f0805a01b84c008a09625800c6080476f0023f480b6080a4b90034d0826e0447fc018635ad9800020802b6d006c44801e08004ff003c98801208149c5000124800c0878ddb00004c802e080033508005a7004651006208ca2d700007c800608014a1010ee08108031750009a06728401040855c4500025c81ce0800cb303bcc881840881c410001508014061a680016,
  0x8009c71717a48030080ba0d00033c800c080093500927c807a337cd8002402aaf0006408171410004c881a0957a4802520977240064080187f153ad4801a0800a81002638801c0800293161670808a13f614010e712c80003c0805e0701d628803001d388003208d57db00004c807e20f638001c080016107b870800608001bb080024b063d1500360808353016068805609d28c002a0802d4303248880289697680090431358006e08154fd0001e48040080008b05543480a20800101a8103881b80442280142037c140500425fd4001037de2c003206e65000060801d4105a89c804210568000a0080008b08000a30594c1000c1adbe8004208cb1df00005480c80414ac000c0a75940066031c100012080351d05828c803408003b912147c8038cb8d5c00420800e090069d0808808011ab3445e0802a080485b0005f480ba08010af05aeb881582b8ff8008e,
  0x815a000f001c2c0002408031ed015678806607ce0c0008080005309a0f48016080011b08001af040dd1016a080020902db748286081c051000090801435654800400f76f800a2064d4c000e0324b80450080235103b438810208008f9ac095480900c82b4001c0e850c002608002390247c08016080faed00072c804e0801387011148802c0783a000060803f91000884803ac44520000c08010fd002058803c0801997149010801801ec6000d217bb54001408027c50ea09480cc0c1fe400dea2454001fe08001af036a4c805208002ab4ac820801e88f14c0012240cc0000e44ac0400c4080092f00f924800c0800e1749e8f4800208008e90088008022080023332adec80900263dc006c0800301007ddc809008003291a45ac80180835657000084807e080b1a90009a88072031fa4009008274e5000324804e0800ffb4c13288020907dc800d2467f0c0058,
  0x7d5f4008e02f838019e531f3c001a080aec5009d7882081160b8041009c0f80010080015b080020b02e7e900260df2740024080142139baf480d20457000004080085d01bee8807208018d70008f4801e081de190004c8800c080253d00abc080080c4b50000605ec640036272288001cbeb90000020806b570009a4803a7cdc8800c6331d1c0086ae01d0006c0827dab0000c8800a08008ef00369c806218c14000660822f9f00035c80460c4068004e0efbec0024080161b003cfc802c2ebca400d6080068303180081dc0804bbb007a38828e0802c39010b3481aa750f980004194130003c08004cf08aac880bc0253a00292080287501b0fc80249075fc002608d8c80058080143311cda8801e15d1dc000e13ce20006008032d108b2e080180a0390001204cfac00ca0800107080029300f79900060800cb9004efc8066,
  0x4dda5000d208038dd01b954800e0800f0b132550801c7ea218000c0f4620002408004090083b880689e436801360800a5702accc81221a67c8011e1d9cdc001e0801549006ae0852a18f8b4004608042f1009c00801208000f105c2ec805a0800d8754e778800e0800d0f16dc9c8022085398003208016d910f1fc803c08009ad005a9480060e36e0001008001371802408018080295d0b2170801402cb580030a49f78008a08135f50004c4809408090530048cc80c0080164f0bbf44837208003290d48088080d16d9803c001e20800400597d8000e0800e8f048644809ad18038002408002a109bbb0801e021294002c39dfcc002e081e79700036080140800c9d0024c88046080038f00600c801a08155fb000128803c034b8000300d53200094142968004a080495501c094804c08004cd019e24800830145400100804b3101469480060807fcf000ff0803e,
  0x8010910137988078081c0d500035880220958ec01322f232001380478b00008198fe0050207cf74004a91572800040801ba7008dc0803c0802a5500d8a88042080c9190006e48014080e9d7003e84803605e1900106080944b00bcac802004d09c007e0cbac800be033564000e2d3af0001c07a7d8005c059c6000280730b00002026fbc00281535f4001a08db08006cc1e970008208b8cc0158080a76b004c9c81b60800283028e1081300800905001cb0800e070ed400420bf350000408001cd080029306121900180816e730000d880c0aa4ac8003605d5f4005a01c93805241cf8b000124345b4001e0722f0007608478390000b48026086bea3000188809601b0dc0022080143b027288802408766000201897a0000a2cd4a4002605d50000460800449080049d00d6a500a2,
  0x12f0640004080013d086c34803c7f134c009c5fada4001a080001f0b4cf8814e092d3df0000248032024058006c080028708ea90807e1e2cbc004008000c5080055d02fdcd00e4080011b00d3a4801e0546f0002602ea8c00b4080b1dd000374802e0809665001ce0814402bde8017c08002390930a0812c38f54800780800557da9548800c0f0dc00012080bf330001ac8016080003b08000e30654f1018073953002d608011fb0266c4800883ee340084082df650002e48022177c480018080122b00be38805c0812b99002300802a11daac003008005c9024004802a08000c70840c8805294c9a40018080094d09e184814c080067f039bd4801e080644301969080280807ef10168008026080a59700022c808208003e5016290808488b46800080806731001c2880160800047063d44812208033d3025aa8801c08000f101d4908042608604002608003df2efee080de08006df003f748006039f580030,
  0x726ad003b208004eb00954c802a0800293ae6d38808c080067f002d808006033c0400060801229001868801e08a3d0f00001c800a162bb80008032d28006a8a329400020800955095290802a080024b07889c802e08001bb512880801e08005e703a89c828208000430452408348838a1000320803b2d0063c4801e080224f0d3c7080365fc714007608019b521a038800811933800ac08006cd50dc90806026faf000b4080050900517880140800293022f00801e94060c000c2c563c00340800cbb071cc48006035988006e0d4fb4001e094a8f90000208006080055101f26480120807e050023b0804e08009a900463c8054087de4001802d5bc001608003a100f2d0804417157800d67c83cc03c8274bec00fc098d1c0286219bb8006602fa6c0020089bcc000c01f2ec001216e5c0001620016c002601dc48002a,
  0x2e71c004201d05800540801459001c8080503384a00046818fac0024440cc40006080033b171c00805a080c8dd00762c806c0809a7f00024c80667296a800320801945164c448012080a87d00236080120427340034b5a10c04fe209dd8000e19ad140088339294002008001850363c48024080a00100016c8006032698000a0bc93400447cfcac001e475c0004bc08054d1002c488010080139d0035e8800e0e929c003a9e35c800660824b6b00018c801e080035f041970801408006790eb6e880600801391221bb8801208ba79900001c80720800d81001520805204a03403080801ebb065a04800a082aec30008e8802a08000c1080041b068515009c52d5a400140c7afc0084992e240036082bb0007c0b8578002408043e701d6d080ec080184322710880349dcad00002084a0530000948018080003d0857e4809cda7f5c005a,
  0x800829003fc880843d6fd0001808006d91ea240801c216a080032080151f000fa480b20807c490012c081d00295a0009008007098cc90083b267d03400060802e57015450800801f78000700844e0000e08002cf06a664800408007d31161b4802c04cbd4003c6da9e4001c080314b000bf480540a992c0060080085d11fcc4800c080909d0046a4800808029bf0009ec80a02bf6ec00120801dd700c180809802fd5001ead7a384006e080038fb4a1e0808a3f698c0060084c66f00009481f236ed5800ba0805d17013b74801808057af00140c8138ba538c009a0877c87000120805a3786cc0036afd580003c0802ea5000768804e349a04008a0800053037ae8803c14016000743017d800cc080ae4900016080841fa7e8005293360c000c0800b6506924c8014029a9400461adc48003208080cb00200c822c3197dc00c0,
  0x866b40070028d1c001208000ad08002ab0ab3d9004408040250056f08024043e08014e0a0494005008020e308c6748004b142cc003225aea0000c04f70800760919d400b608001c10b7eb08112089c5f3000024825a0b8da8016c2bbfc0030808008e9154870810e027664000a0800f3103b880806671e98c005a08001eb894000801e08001f33f0b7c800208b20730000408058049fb0001208038b70006cc80d2080963b0007f880260965bc001608017f50b8fb0809866fe2000060868f4100004c802408024b500c6ec819e0988119000010807c08001df03dfc881b80a8076b00000880826a707c01b8080214900e53c800a0d3da000380203b0001016ad900072131994002a08000b508000bf2f98390020081cd930010e880340b85900018079080007e0800a390065dc802c80fb04011a08029050332488298128898003c06ae90002c,
  0x3cd770000210000251c2a648004080609d001df48012080b249008b80804e080018d0497dc803001afdc001408005bf002b5480820800cf1008cb8805a095424300000c801e0807897001998806009a1b69000018808008064a30006c8803008010730355e880160809275001d3480300ba48c00780801f510a1e8c809845da8c006a080061111ad08800e08003fd01aeac810223e088000c08013450017b080125b34d4001c0801c99012d8c803c080fa0d00051c802a080013908001910db1c9008a0806bff00cb0480860a40ba100000881d408008e103052080402b58a0068a08019990032f4800608001df080026504a40100081f6310001008037a3000db0800c022b78000c080044f0b2c20804e0fb7fc00320460a000340801b6504d118806c7c1be000260803be3002b7c80060a6e68005a080275f000a3480220889da300009080b008001eb2a9a3080400250b000e00801d75001d908024075f38001808103a30045e8804e,
  0x800a610a11a880800807cf70002c88042080064d00533c80100801ca5041d84803608002bd018a68803c083da2100036080185d7590014608034e10004fc80880a17fc008a2167800456239604020a583a4001104626e000063fbc0c0042252c100004032e98008408002e704650080960800455013b3c802a083bca5000180805c0906380012080591700457c8030080055106cb74805a0a9010006c2517f8003c0800c6d00f9408018051b50003a0d80cc0062080013d49cb08801e04b7f4000c2641fc009608264a10001b880400808021000288804e3e832c006208a31a500002880120cdbac002e08004cf3778388062086f65b00004c806a08061570002a0816407ca7802ee1180c403f008e204000a476c28007e0d305c004a089f7ff000038807612168c000c080022d2081c4801a073c00001808000c70199d08010,
  0x80016701f00080220804531007614802c0800e7533406c80600800cc716fff4828621448800c645cfe401e2080107b0036988022080cd3d0001ec80020800599139c008012080092f02d82c8046096bd00138080010d1874a080d4080100f002618813c296ac0017c0e7488000c0802a130007d080c60f55ac005208004bd0bec808054080042532e248801e0800b890040d48014d13704003a0802b27000600802402f748002c080467f000560800c92b028001810a36800660800287005c6c814203ff18020a080813b0116f484c408127a90006c48012080eaf5006c3880120800b7b00cae4800c0813429000af48016157e6000060800611009eac805a05b8600002081182700069480420795080016080994000e08000c10fc91080cc08019c702c73880ae0430f4002e08059750039c0805007c8e00084081b1b700101880b496b950001c08020c30e96b880380800f31009d488010,
  0x9825d500002480980800fd12da31c811e08001676b0b20808c080704f0013d8800a0892ec002004ac840052ab7d7000140803c0d0023f8800409daa0000c08001af05bd888012729abc00b0049b5c00ae05c90800340201c0002c05f40800060800aa90027c4801215bac801300800061032778836c0807c93000a80804808016130cec7080080801835002d2080220803e29024a44802098729c0078080103905f6fc80820801d7d000cd8814a67f13401800a7bec016a08000711aea0080640802beb0066a8805c297280001208bcdeb00006480367af93000040f3528001a080011b65c144804208036b9001a90801e0b066c0066d95c68005209bf52f00000c8152080142f000da080240734680250081861f000ca8814c0f9be0003a0801a170092048054432f540014080059523e99c804208121210006b8803c0809a55000fa080225225ac006e,
  0x3a098005408020e7001b9081f808028810056a0802c080094d18362880700800347606ee8801a08010694fed54800c080817d000a1c800637e350006a16749c00360801039001a70804a081320b00016c80f008001cd034cdc81ea5d418803ea03a17c0024080486d00279c80263b9960002e0800061080044302994d00320801253014de0807e08fe6c00780ba5a4000c0815a21000a6c803402a054003c122124000808002e7028804803c08002c500551c800c01b13c001e502720000a0802fdd01dd248008091ad400a009a8b2500000c80141eaabc004c041ebc00560800f67014170800608004bd6a45dc80be080006d1fbaf880aedd319c004208004d52597e8800c08066970007b080140bbbf800060837aad0000bc80223513d8000c0800101068ac08044033ef800d208003b301636c803c0804783000c2c815a0caed801940801337000d4083be080037100459c80fc,
  0x8002c502e364805e0d41f0004a16e7dc001608a0f000500231d0000408006a141c80880480ccfd8002a56354400120802d650021c0800c1076580006080b9f9001adc80060805387012150801808000954975e0807203e3340098a63d2c0010080006708000ad09566500b449f854002c08032750057d4803c0e3e4c007c0813f3f00219c800e6c20200028d3e6f00056080b3ed000acc8010098b44003608009ef119d788074625090005808000b50192c0831408062e9009c688102080135704186c84660273d8011c08032ed0011b080040802fed007cc8805c0805e9f0011f080047e2058003808056330142e8802208000e5080050b0170dd007a080003d08000e911e9a1002a0f5074000608005cf00e6c0802421bae80012039a4c00580b601c000c05ced40012128ce8001e082a88d0003fc804e1b2130001a04a0e4013c08136db0006548096,
  0x80143b002c1880ca08003f100891c801208002f500d0b0802008002770800527012a7100520800dff123abc803813444c00281a0dcc005a8ee528000607d6dc000608230a70001e0805077b280005808137cf0007b082a22065f4060494f7c4002402355c0084080004908000970a55dd003208009a3150770801e0815913000e9c80043f2c34001a57fc8800340800565003330800c080048b2da4e8806808001bb00e6a88028044a18006e13e544002e4bf18000060877f4100003c805a08000530300c080080802513004ed0801608024d9075c24802608017771fac68803c0804613000bc080460941a6f00000c807208059b10053d0804e09cc84001408004d500968c801208004930048c8800405aba000600eaea00068c802f001e6080119b000e8c81b01f9eec005a05749006060801087003014800608020ed00104880048927d0004e085916d00003c807802565c002c,
  0x800455322eb0801e02437c00a075a2cc001e0868a710000a88014668f3000700801b25011fd0805a087b7c021232d6380054c287300082080017b0308ac806208003f501304881b003f0680094080f1550001808014af77980372068a5c00e24c437000c0080241901ff50803c05530800060a4e80900000c803808003f100fa6c801821332c002e61c530000e0800c950016f4804c0801d9f0ebb3c80121152a800488a9078006008018350066a880360815b690010bc80e00806a6900e284800608156f5001790808a091e7c00c608003fd01d510804608001b722e9e4805c08000c1028cdc876801ceac0016080011904b0f0808c080017ba3f4a88018c6def800060800e8f041f8c80460800a750d0e308032080013d0a01548012856b68008e08016cf0431ac8002952ef800be0b5aac000636e46000020e3c9c008408072cb00e6248006,
  0x800a31009a5c80660807eb9000a80806008000fb080030501dc41002002d980002408001b100b138805a20ec9401f6021048009608018d900d32c8020080064902afdc81140d53ec048a0801fb50cfb7080780800065b10300804808009550868b0800c05fe9800080ca108005201ff5c001208003fd398b80800607fdac004a097160002a0800a632423fc807e08014a10016d080160809d3d0002c481e8080161903c064800c080018d02b324800c4a0f8c001c080478703288c80081ce18400160888001000150803814a880002a26503400580800c61006f24801e080044f031bc081881b1f700246080057701db0483701c4c640006ba58080054080092b0027308006080a56d00d73480020802405000a00803a080157f0dea74801812d3bc00024e321800583ee0980204080843b0007e080500808f99003400801680ea1c00020986fd10000108016081370b0000fc804a,
  0x802fab049130802a08a4f09000094806a3debb8006c0803fad0004508110081af7b0007d0834c0800fa3263cb8806e0801b4100773c804c0808c6f001a7c80200800ed5004dfc80065f0af800241f3610003a0801cb50617648044080be2100698c8370843a1401160800679004258806617bf9c0004a9722c001403b32c002e2766900012091284000e2c07d00088080014b059160803e080ea2f0005b48052048b40002a0c717c000808002590094b48070765984003802ed74005410d6e40076097df0b00001880d40aae9000220800a75002f6480b408003130db594816408006f7010ffc822608027af00b73082ba08046d3001bd480a2037d1800461fc98c002c08318c50005248034534c9c009608000430e51a080680800d0f0286d08030054430008808004a3006ba0800e08020c500816480300800dff3b3bac801608001d304e0d8806608ef10b0000248030,
  0x8027c10018608050080017505b1808288248710057a08fd6d900003c80720800ab500a248800827cfc8001c080003b08000a716d731000e30335c005a08011c5006280805e19b2dc007485a9cc0058d79cac00120802c350037c880660862e2d0002648026084a52d000230801e080005307a6fc806601c418003c0667d0009c06810800a65e611c00120821193001308800c0800af3214d708078721bc000600294000014080058f04229880c0082b2800a803e4b8012c06b71002caa30bbc025c0800f31005e2c819a080009508001070e0b31002808001b1008be0803608bde6f000054808a0324600002080089f1bb2ac801c0800737008b748018122a9c004e0807a0f001188806c0800be143788080141718f8001202846c00340805a95000ce480328531a8002208005650cb5ec805a0800fd10f83d0826604241c008e19e948005408bd75d0000608008,
  0x805c3300175480f6080a1530037a080480800b5d5c38d080460800581369e648006020778005c145f000048095139f000010801c08007eb02bf988018673f98002c1390f000b843d4c0001e998b7400480800b570fa74c80321bd9f0001e0801675017a0480600358f400ca063a8000420802c59006834801e0438c000180800061080023903177101b0024cf00158080f281003080852008001f7026ac080c6080028d2965a48018080222101bb4c80141605ac001c75f95400780800b9346ae74802c1000061bb0d8480040d7bd4004a0800f95019840802a0466dc00060817dc1001ae0800c144b18004812605800280818b530001f8803c080d1c30002708008358520003008001b114050080cc21fe480064080044918e820807e1c311c002c0820cbd00052c80460804b25002dc08038c1ea30007c08022a30d07b8802601ba3c002e086656f0001508048,
  0x800aa944ec98807a0800b7b002a5c81f0080006d0e1384806608bcda100001880140850fad00016080160218c40026056f48006603cc14000a08018c100097880248b6c8000120800d8548324c8036080279d00303080480a09e000c208222d30000f480240856f7b000034806a05d840003c080035b9771d8811606add4029a01d3c80342085aeb100005c800c0345bc0066080127d06cf808094080038f4fc33880360a7964000608006b9008160800c0812701000108801e09b52c0006258d80000608a8127000024802640af480010082395d0001f880ea0814aad00330c816808019990011dc80c83df0840064080044908004a30076150002b944b800220800b9903b42481821c3640025239d4b40042320e1800041fdcd001502ed8b000360aa814007e380ef800180803419002568801ebf126400720802ff5001a288078080290503aff8803e,
  0x9314c00ca0800a67009c488024086d1c90000f0803c080010f0117d8802c082d08f00076080467c869c00180807d1d00024c80140801feb002a4c807801d9b400280359dc00720800eed00b328808005ac08011208006ad3f9b7c80180803e63026acc800c080016f0a19dc800e0812b69000170800a01a30400440c331c00be3d6908018e13c2d401982784dc01ae0803119019a7080f0080059f00345081280801ad707126080ea1c99b4002e025290004a0802f510454cc8034080065b02987480200ed2cc003408031c305a1748006080004908000b3374881000c9438180080080efdb0002f88040080cb59000b288054080000d165540810a08004e18aa21c80300800e57056a748046080006b6cef40801208006530023648066080071300a950801a080f931005b6c809a0866f97000048808c0803a150006d080f608060ad009184807e0801337268418816c08001676b9f108212086e53d00002c802a106eb801d8,
  0x86dfc700017c801608001e7014ac0803c9a15f8003208091510002a4806a080002f095a90820a08029d5056004804a08190bb0002d882082193d800b41000035c1eff0801408300230001788040080013d07df5880362f86d4010410c754002816d454005674a98802584844f801720806f8f00126c8048d458b4000e798c0800220808ee700bebc80680559ac00300801aad05206c803c0810bd70001cc80960800373004880800408001250bdf788018080159b26125880181023a8004e08020ef001fa480c80803599002134817a0800d2d17cc7882169f73dc016008002c518c99c809c080004f83ba948020080107b00250480a0655ee40012080191500a2308072b7a62c0006080492b005dc080665c6394016a046b2000360c4e54f00000480040807991002eec801e03f5100056080134500227c800c080149f002c24800a04747801d6082e20d0005b482ee0802303032b908282,
  0x8003a9012238801e038e7c000a62dd0800663651fc0006080393d008ac080320803fe90513c4800c08020ab0081ac84060747d8019a7bd09c0052080011b024960800608006bb007cec800c0de7bc00960e0d9000140797180046080015d08002f501aeed001208001d32c94a8805008016cf29696880180888ef70000f8801008000b501b0a88054080606b00036080420804a5d00da3480680800eb10566ec81200a1b0c01a234bf480066080183700f6b480560d2610000c0800b7b113168801c08001cd080034701818100ea0800d2d0018cc801e080033d07acd0808a82e114000c0a335c00480802eeb004b54801a0802f6f02be8080580800443056370803c080a1fb00271880360802d4301fa1c80960801acf06fb40803e08198170001ac82ca022db0006a08023d500228c809e3ddde000280804e6700f570806e266cec009c998ecc000408057470096fc806c4ee5bc017c080041b13d1d4803c,
  0x34ddc004a026410007208050b7001334809c1b2734004c080096b005b2c806c01bb94001a01bb90013e086dded0000c4818c01f15c000a1dc1180092029224002402420c0004294264001a0804ec100a5a080161b64d4009e0a2e68000408002dda91970806c09b68801f4031cf003344fe49801c211703c00bc20060c00040800a630122f4801e08010bb068b38805003134800ba082c5630008fc800a080002b08001b10e4de100a80800557034bf0804208005db0062dc800608064a30012c0804a0c49e1b000004803c082e3c10001c480a80802209001dd480060eb0b800c008139d50000c8803c081a0990000a080ee08003593de5ac8002040d80002808199a500087080c2189be4018a081839700013880ce033ae4003c0829099000bd483123ef4e000ca0816c4f00036c800608003b30903c0800c080401b001068801409f380000c,
  0x8004e10445208102767bd4004814175c000e0f61f0009c080013301d5d881ba088a5e700006c80ba08031670018f08090080224f0009f0804e0800eb1015b1c802a0805d670009008024080716300c498805c929000002a0800d870080bc80340225e4008024f22c0406082a0bf000108822203c324002047a20c0012080dfb70011f080069fd7bc007c080056593a2cc800e080093500259080100800ae52612108032080a74d005d14804c09ddf40032080153d00229080a8332ba0009c08000c5013c58818608003b903116c801e080042d02bf60803c6a33e8000c04105000460800095080013d356c050002080028d08003d100f80100520806a910007ec8050080199700a57c801002925c000808002830338e48040080195b00647480240804f6d002b14807208001010191a080740800581058ac88072054874007008734e100002480a80800f953816e480a20800cbb13c260838c0b85c80196080181d007734800c,
  0x5e1ee4004e081caff0011e0801608000b529321480623acc7000a808001990800641008de1017408000e902a4d8808208006791858a480200d858c0078106cb40148067fa4006c0800071080018d0ec52d001e0800cf10014a080086832f000540800a9f001d6880ac08003d7017970816808000a3080037304a64101d00800025295e20808208105850001d481d008000a708002e3024add001608006c50042f080420422ac004e08032f30160b08048080006b0d6ce0800caecf78011a080067f01d3c4809e082e3030000b8803a080187d005424803e0327380024080690b009aa0808408145f30000c881ec05cc80004e0800ae500373c808e08112990004f8804e33b5bc00780800443009dbc8014081141f0014148012080079d0383f08052080040f1b9c0c8044ad6fd401720807d390007208054410cb8005c04e580028e08016eb0045d4804c080384b012bf4804a032978000c08024bb02aee080904d0c00000a0800097080022d0836f50006,
  0x1ea970002808002a5061aa0807408002e71684b880460801d9513f0a4800c0800b7b004f7480140e61a4001c047ab400480800101066c248044080c0190082cc81360808a6d0006f0807493d6e80076b585dc00423abe5800ec08006cd691ac0801008003d1014fa08036069f54001208016e5002610803e081fe3b000254804c0800dff07da3c807805cea40026057dc0001009cc60002607525c000a0800d3f006fc080324c826c01ae08000496819008074080d1ff0004a881740884d850000508046080003b12e1fc80125b5a80005c08043690031d88142080127d000f0c81c2080013902034081be08f1a400420806b75002cc0807802ced00022080233301ad0c806e095b9000522642c4003c1c31940078080030101953c80bc08002dd080049d0065b5002a080097772ad08807c0803cdd018a2080362732340060096f54007e02c17800aa0850b730002448054,
  0x620c00144085b59d00029880ee080015b01ffd4801408002d701ae84801e0800e6b004058812408003770247b08086081344700011c8060a130bc0022080052900a92080de0e6d0c0518234df4001808017e90dce14806457da04000e08455050000e0805808001390771f080080808c6f000f2080284ef630005a08049e7000c9c802a0804c7f0027d880180800ad900df088038057698008a0cf77c0046099ec830000188006733134001208005db3cc048801a080299b0564f480a03e2b540006cfe9880032441d3c0030b52cac000c08115d9000b44806c14735c0096373d38003008006ad09ec78830408001a301f6b080140801f9901d788801202d3ac005e89f208001830fb58053c1f0ca000700800035080009d19b541002c0800d8500c74880362da084006608000c50b29d0800a08064270083f4800e0801c190488808058727a10003258261c001e,
  0x1fa554001e08002f90091a0800c2ce3a800b2080240502a0e4806c08000ad02b7ac854808016b502849c80180805035000c64804e0e6b30000608016a900f1e4802a08302b10005f080de0800503143204806a080110b003b408014d7f5a80024c65270003a0801459006d44804405bc8400280800455005244802608002390261b880169e25b4002a0802e2501b5b88020081890d00009880100800a1300f258812201f3c400660218d80058080007f02f058802a080963100027c80021d7940001e188a2c002e08101a500142885040800eb10d7160816408fb8802aa17a0e400200837f2500007c80ae052a18000476c620000c08009890738a88038078ed800540803a8701b9708012081a11d0008e480a20800fad003d58802208002e700ccb480360803ad5062a7880240802abb008eb0804a0e12ec000a08054130031f8800281bda4003c396d1c007c089cccd000054807a,
  0x8000bf027258802402bc50003008007eb00e550801e09edfc004208007550038d0807408005fb0088b8800c055010004811d400007e2211040054d6cd44019801e8a401860802f090010a0802e0839f610005048024080056500c12c80066d0470004e08088850016d4801e08079f30001f8801a09a97c006a96825002de080159701880c80240dc2bc01da1702a8005e080064900900c805604b3100178100040903e580801223d5dc002408008f90020ac802c748d9c001e0805c2f000b8080405eb60000240d6c080032074c14001608000b5ccb988800c080e2f300045080b4080eed5000858805c08415030000b081e408000e917da0880067e222c00382dbdc4004e0857efb000250800c2beff8000a08005a7028f1480ae0802a6b008b08810875ea48002a08003ad080058100549d000c080052951dc5c80d2080177b043b7880022ddd440024,
  0x24078002700626a001040806c310176f8801c08185ef000960800808038ff001370802e08829370000e4804e0800653053e38800817fae80028039828002c08005f3233e60806a1aacfc00200aa624004e37f870004e0800709c02eb4801e08004e100e10880dc567f6000020bf39c0036082666b00047080900801997001610800c08000b5080022d119c49000a08008212f7b6480501b7aec0004115a7c002c08647c002a087d5f900005080b40781b80058080051b027d6880380801f67002168801808002ab010fe88042080303701505c80424bb810059ab350f400785c70d4002e0823ff90000f0802a0802615001d7c805a1ea99801a008004090349e8806404050000209afc40000a08e38c006c0460740072080031d0427b080560490040022080189b039000800c08008cb1b5f2880360226bc000c0e52cc00203e546c0016,
  0x8098c9000b04804a021b0000102d9f60001e0803071000d5c83c8101164005e050bc801b65881bc005c08039a10004b480880800bdd00bf648126b5b4980062081614004e08001911156d8802408019ed00abb0804e43256c0006648f38001e08007bb0f43348060c33e3c00d6955c200036080010f725f94800c650a3c00c80cc2d400dc080163302328c80560802f510014c881f6080c1e1001254826a0800b5d0165a880120801cb70f22bc80540800fd3029b74805c079ed4007803c05c01783d7fac00b6247888004c0800a7f00b34080023724f40016073e30006e08000fb08001010525c500302d11bc006cd7074c00c40802327073674808c587804015a080007f039558804e59ce7400020815e590002a8800408000df08002f9026d0100080fbc500016222024001a08001b7080055d0081b1008a12bbc40046080521b0009308438,
  0x802f2903c77c806a0800e2f3f8478803001fc68000e080004904f68480a607ed200006080204d04467c8032080760f0027d080dc36e92803d80800a3d2ea5c8801408af7d7000020802239b76c0008080ab7100026c806608001fd1f2640803006b8a000180804d6b0017b08040080669500057080860800bcb297ed4803a080047f004bf080fc080f0e90008b8800274713400e2081fdf30000f080840800a39001cf880240800a5700e8e0801a083adab00029c8042444b9800b808000ef080010102b87902a20d5dac01f808032cb06482c8198026c1400785f1a5400d0d8954c005c3f49cc0004275ebc003208002832ada60806c080108700398880060800fe9001ea480240801cc90fae64801008200c30007bc805c080008b080017503f07d000a04e828004e0804b3b0004ec814008003ad0edd6480b8080311900f51c80140801bbf0014cc800489e13400840805ea5016ecc804e163728001808057e50009788012,
  0x29f48019202d33400040811ed9000cfc80120bb128000241266400400741b400320803a6d06f34080dc0800e8707fae88014029c60002e01c53c002408014450c2e5c801e08000170ed30080501a4fa0001c07b498009808005110788488276067cdc003a08000e90800577010e19047608706af0000dc80720805347005bd8803c13ced0001c0801c4f0fab7880960800cbb02241c802a0e01d8007e08f98e300003c80300fa59c00060804be90236d08054078198003c0801ce1015930803e08005b34a0efc801c43ca9400600804d050009fc801a8bab78001e08016ed00661c80181cc144000624e9b0001808082c700cd408004080224b0ba5e88024080113904a6708014080c02f002c7880d20816249001e7c801c080b1730013a480200386140046080399503216080420e4bc4054008005f304206c803208007c3036cf880040eac3000141fedd80006,
  0x80075101aa84800208006d900ac5880186e96d8005a17a59c01fc080018d08002650a886502b208000e3080049d041179001208000c501cc8c801417d16c019286dda800d808120b3002de8802a08115250019dc8072081e2570016c0802202325c003e44b88000480c16700006080051500677c804690a2a80060066b5800060802b4f0017ac80a808120df0003e4815e8b8280022808a3213000050800a064f8c003c0813115001824800c080141b000f6c800c08010211a94b4804a080af2700782080240283d80040029868012606f3e4012e08007612d60b08024080c8db0003988004080050902c3a0802408000bf038b08806e096794011208006a3003c4880140800a390052f0805e2e443c001a080614b00a34080180801bd9000d30806a6b8f4400e608f139300001081e60800427062d2c807207acc0013c0800029080022d35b219003c8b4250008a080003d08000b5068a6d002c08024bb0050bc80f6,
  0x1f65fc014613ade8002a0e2874001e1fe5c80028035778001e01aacc000e08009890039b080e208000df080033702817d006608005ad00ac208006085477b0000848002080cf4d006e508040cfd65000b00800b8913d53082bc01b468001808051a30020e8800601a4b4004e0a84e0007e0f807c00e0084f873000274805a03a8100010080cca3008c10803624d47c006e080350903e2a880a0080013700f3d880b0a836e8005e0808dc5005754805c0f409c00760800fef060be8800201f41401b608b5e4d000058800401e5d0017008006110084d08102115aa400360807217002840811e09479400180be374003c08159cb001e0c800c080119b3a3ac481400802fc30060c480280f67bc00d8080071f00f6548054080085300683482a80534f4002e086067f0000f08008028ea000280802597052a70800e0819d9b000b6c801604ebb80036,
  0x80110b2e4688800808002590347d8801c08003d7072c00802a080343703b13c80080800251a51d44802a07b27800720fb99c015c07b0c402aa080025142c558801a08000d308000e905bc0d001e08018d7107cc88052080013901251c801402a37c002a46e36800280689b800cc0804fa9000720803c1b616800180800b2921853880020813c970004f4800608397db0000c880400803d1b04dfe8800608001cd01de5c80801dd8fc00cc0e3af402b0080227f001734824607b1f8007408b424500007080100801aad11dcf0809e027af400161a90b80038080046316b0e8801808075bb00303880220801127029eec804a065230010608002e302e8fc80f80800133010b7c81e01e62b4002e1d8938002a046884003208034af0015e0801e080100f00b9b48096080259d0108388016b23fd400600800089062f7c80480800dc700b6948134088c15f0000f480d81874fc018c1c07b400ac,
  0x80d603000b1c8068b9408c002408a290100003480ba124c1800100816bdf0025f8803c1800005b1e700800e03a7bc0012081f657001640801e08000c50a0594801e08002ef00a0588064029e800354142ea8009c08000c1080023b0b50e100860800a750017cc80540609c4000608006850f49a0801ed15094001e34590800040804a0302532080b6088ff40022081a0ad00009082baad750c0048080663b00868481960801115029b80800808005811e1e70802a0e5c54002201f0f80044080009d28d990803c1de2e800600a50745000008802810d2f800184a55a800420805a2f0282fc80a40805dd700c05c80ac080bdb30046448204080304002c13637c003c2dd6e40006080443f0253f0816c08c8315000018804e92c8bc0032080015b069c28803a080353b001eb481ac080009508000d33a435d03ee0816f13000270801e0812d9d0006e480680ffcdc002808022b7017e5c8036,
  0x831c2d000050803404ea080038114de8005a02b7cc00fa08003e5051ab0827808be2000161482fc002a01f560001a065e64000408003470a2d2c80ba0800f0b017f70822aa65b74033a080006b042a68804809fdc80008080658d0002a8801e0801d410144c480120b8f4800d20802e9d016c348016082848900052880801d685800540802b6f000a90801e0800071080021d0330ed002ec2b6f8000e52eb74005a01db88001603cdbc005a0aaa480030097a58001a080009d01738c8010080145907ee048050114d34005808024cb00b31c80420801fe70055e081fe08162df000174827208000b5077000802e411054000ed16e580010090df8002a0803ffd01956c849808063c50002c4802a0800c5f300ed080200811fff003b50803c02c64800ac08000a302a480802c0801e4d018e68803628f9ac001e0800649003380802a080017b00a5348004,
  0x800ceb083d64805811e644030e22e6d0004e0800529036524807c08000a7080022305046d007809608400144d21ec004c01cc1400840d68cc0060030fe4001ac1eeb000820801619048c3c806e0800ef92f9c50802e08ad02100003c80440829ef30000ac805e080014b08002a505097100080a4d80004001ce00004a08004cf0a453c800a01a208003e95a22c001608000c701b510833002835001ce14678400020e5990000cd817c8007e061f9400be6a1ee0038c6bdc6800820800013080025f118bb50006082a79d00058880307d47c800324a95f40012082dfc700019080220800061085a4c805608001b70350208030080a1c5003c4080040c9198008008020c5045ad88090085212300023880046d8870001e8726dc000214c170005208000df83af0c803c161364006e21aee8004c0834c0003c0800dbd52ab38805c,
  0x413d68002a0803637010834808a08084ef002da0836618068c016808001f308003ad021aad01ce083fd9300003880060c9aa97000004802451f31c001e080f17b001138800a0800a6138046c801229802000320800fd100140c803a0800985004c68804e06a77c004a772f88001012b5c8003c08006f11f86c0802a0805a3b03000c80540803fbf00bd6c82ac080025100f90c8072027468004475a580000a1b0594001e0810f19002c1080c608009f709a32c82280800c110f5f648014ac01fc008208038d5000528820a08010af04c974814a080043f0e11808006080083f001d64804a356f20001208065fb0003d4800a02b728000208022e5002c0c80de89c828003008058bd00c448802e19ed74003208170ff0002d8801e08014450f21c4800c08010b100b734801e0800e4b1a88088018506a08001008025ab0016f8803e08047fb0057ec804c8946540284159c7c01c211a1780096,
  0x14e73c001c6fb004003e382b6800ba080223906502c8004080b0870019bc801abea9380028082d60d000ac880260d79bc00060800bdd0165a080eea682dc073208199390011a08056096154003c0ebb2c001803d9cc0010080022d0287948072024e88005008139310008188012b208d40030080718700058c801207b7c0001808063f50027708048086010f000080809c080016f06a4c8803a080434f012ef4800c080058f1276a4805408000ad080020b177d8d007e0800059039378803608606400c608098290007e081ca862e8c00580801acf033e7c802c08011591624dc8246080017f5c07f882080805cbf007f6880da4ce0f4003008cce9f00001480400800d2d0010ec800e6599c800a0083267d00004880060800e9500cec4800e198770005290863400fca9bda401f208000c708001c10204910020080417701e290804c0808ce30051a880500800133080016700fb49004608f2440002,
  0x1c58400142d2d14004e176698011e08002cf268224811610415001c00264300026495f04009a080002933a290808a4881cc002608002a503149080841b7088003c07d0f00282080fbf30007c4810c08008a500e7cc814a02b0200002aa2b640012080ba610001b88012139b64004c08000830bf58c80120615d8007a08001c9009a34801c094a92300000c809c080051700617480427d4e1000808812900006021a54003408000b3035d54808a023da80074080047f34064080d60800fa301f8b4823602e0d802d608b8bc010208026f504e47881c20be57750000048022080a3d5002d908024080043f0369d8801a080645d0025fc8024082893f00006480ac632034002a080c019000540801213c494000c1d32a4007e08013ed01b828809608dd74005a08001a300f70880540be68000568f3edc001cbf14140038,
  0x800bb90b9288802a026cb4004843a03c003a0eb9b00008032bc0002208181d5001f14800241f1f80006bffc8401c208019ed0e59e8803c2a91300052d95b04004e20de10003c2669e8000e080505303178c804c080f4db000384800c0812bad00027c8032080037708005cb00c17900160806703003c248012075258004e080052900308480e61eccb000d6044ed4038c2d3f4c00280800df300867c805c0bff6af000004801e02a398003c086ee270000b080040800713004248802a9ee74c008008266890004ac801608001eb00b928800808029d7000d2880780801f1b0012c881a8080bdbb001bd882300800e09001d68805208025b104ab5c815e0802e2d00d4d8802e08000e30a026c8014021c1400ae080051100f0f8804008008c3111d9880c808dd18003408014590f456080620816a950005448016080099b048b708018080022d012b40807e080004f05bfa4800c718b2400a8,
  0x84af870003ac82ce0801bf7000fc081220805ced00758c801008044590086948074082afd1000244802a0885200012a645b40306055bd0002e0800b5102ea7c80a404447c004e035650001608002590066cc8030080039700ff5480a2082e4e700006080360953e0500000c801e145968000c080001d080003519c6210050080004f550f0080b2040044016a08017e900b248809a08036d104b3e4800e0804a0f02c108805e0802eeb00134480f008001011fc0ec80920803383000bd880ae5c2b7400e408d20c000cc261bc003051e53c000c0801a0500193480521d8560001858c4d000661558ec0036085dc85000138801a080021d79610c802a080968f000c708078080041b0c578080d008002f500cc60800c125388013806e2680080076a3804da0800d8701cf3c806002213c005e413358003803ec3800581147c8002a080127d0177b4800c0404f401fa,
  0x1fb70050808005fb008a0080060800a490375848074087dc4700011c8024c1154c003061073c000a39d2f0000c081f69d00034880186836b8002610000e552b02c8034040a64004eb74ae800b049721801ce080002b0b3204808a08011a10f9008803408007e1254f40803c0242e8001e10449c001e08041110031b08008080005908000650334c1001044c2e00044080b435004ef8802826b1e8000c080097700c5108018080016101560080740217e8001e4701a4005817787c00420802c5702a4c880ba5f9d540684062d24022808070e500051c809c0524f40002b95de0002e08014990195cc807808030d1001d7c808c080a9eb0038bc805a16e2f8001801b38800127632ac0016080ef9b00064880061000035080007f12102d0002026bd80004080075703df5080180800d870426c0801a1b1064004e0806fd300ee108052085654b0001448038,
  0x8001bb0e5f38800ed1f284000ad13958000e2b25a4002a080033b183e68804808007cd009e68802849198800082da988000a0800757007f448012082fac70001208002738d54002803357c00780801093004ca481f40813bc000c080551b000dcc802808001e700dd948026080048b1aae0082200b8a40003010000298a3960801e0801b9d00cd5c80200ab12403f036d1b40012234560008208006c50abb948018080034700d65c804a08012370028d88048080771d01452880ac080630d000390800c022938003c0800a850077a08036099f05100000c802a0a46a00078081f8a30004b080620801c130907fc80ac0587dc00ae08001e73907688006277dc400c60800ec300126080029e634400d20841489000208802a08019db000d6c80580801bc51e380480200800409013fac803a0800359008e80803e03433400640c6c240066aea53001040b0138012c,
  0x23844004e08005510dbd80806e0800a3d50bd9c806411178c001808077ad004f44800808011450936f4800a08184a9001ed88020080249b010b2880b408000a306436082b68e2474009c066e6404fa0bcca8000c278170001c083ff550001c880060819c1f001f74801a4bc1480052080774b0019d480560800aedce73888004080021d01c1a0802408006fb01a8c8803c08001cf1189e0804a08069c1002174804c081ff9d000cb4805c021494004e08002ef0454a0807068e5c0002c0806899006b98800a0b031c004e080063d025308802a08051c1008d84804a08005f3017210801e75f214000c075cec002a081dfd7000098801208768d900008c803c08297d100067c80a80803ae500176c803608051350006708070155d90007808000f1080017505ad81018e09601c00160b1b58002c089171d000020802206c47401920801ec50187c880f8082891900006882f80a67b802f00877b090000988088,
  0x8b01c0016066dc8003e08006070047b4801c3d2e94002c08008690f207480420df9a8001c080004708001a34b9e11000638d93c0038080118d00600480b4088acad00006481900df764010e08009d902eef081e0080f781004fb0806c080015d060dc8803c0c9a8003542bdbf80174083677b000630803e0800e87064d8c801808007d303010480180e7c8c007807b44c000a0804e1701a7f0803e15064c001c0801369036b048050082dec00462c7330015c04f5d8002631f01c0024080099b00dde480180809b77000a9c803c0819f2100097c800c01ec4400360804b1f0006c8808a080380b00a09c806a46e09000b0080077901673080a0094df5f000030801a0508ac02e80a6a5c038aa59da8001c080b8c10089a0801808003f10048f0804e080694300b8ec8008043a0c00100690cc0062067420003408026c3001d2880324a99d4001c,
  0x80032b09c058803c1ac230000a0800e3b00261c80605bd004001e0802c5900b880803219f2ac007c0694140024080b4770003b48024080002905fdfc816a01a14006840803df3004fd88004080187f00b430803803994000186bbab0001c08001250222a8803c0800c5f89fe208024063a680006080446f0071f4805008eafc100001c80040804681004d7c802c04b7ac001c3173c4003c0802c6900099c809e128920002808040f9006570802c0804327004408800c08006ad002ce0802e08006df0d6efc802a314d3000b6059b4c049202632002b008416a50000c080660d2a4400084b2c8c003a0803fdd0105908032200000b16493c8076080006d0232e080b6053624002208045ef0027908018080343700054080846d2d3800140802113000d70801608004c7003954804408010e7002abc80542f0584004008045bb000ef4802a082aa00014822a58008a,
  0x3551000181040c00016c87dd4001207419002c63841c400060801517003518809c3ce7a000100810d11002d008020084b70f0000408006756b84002a0819bad0003208030080716900160080240c572800220504540006aa0778003c080005302bb9080180803d6f0006c080144c85780010088f98d00004881aa65d4d4002007fd6c004208007e1076fa080a00245a0000203cd8400186e7fc400422cab780018080151f002138804e897e14001208004810c01e8825c023f4003b478fee801e81d940800645517c000440800a310092c8801008013372183b88008080adf90068488016089cc0100006c8038022bdc001c06344400fe080035b0228b88024024f1000c40808447003288808019cd08000a0544a4009c08001cd0188c4800e08013d5004d00806002fa40005429b76801c8,
  0x48140001806b1d0001608230810002c48024562e6c00121102c8001a2ba14400040800af1143a54804808007c300300c80d20233e8011662909c00240814e5d00011c801c080fbe9005b4480060c7d700002a3762c00a0080c8290004748162080d12f0024d8810a04207c004808152a1000694803408038c500231c80120800cb3009d68802635d5cc00824abc0800080800eb700701880ca08000f102475c80300801c8b0007ec81ee08003d1004168825e081bb9500027480d2272438004693ae0c0128534c34005e080351d002190800e0bcb63b000004804208047990006508010080046905d45080420d839c002a080202700b9e880380800397940f28805e080045501e684808a5c311800080803a1301aae880042a48000020025340002408003fb41a5788034080346d00aad08122165fd400a608012b502bc8083a808a206b000030804e080089f0541ec8092,
  0x80169f00c708801e5cbc74003808ec3c004c0800ae500dfec8014546a84005401e0d4001e080033500aa98804608006c53b86a48020080564b02452c801617a420001e081684001e1fa178006047b0380020080043f01c8688118080016f854148800e082c4350004fc80720800a1f020ee88078085424d00012881a4080012502c18080a0080017b08001fd009cc102de08b6f4001c08066c500bbbc80a2049ab801fe080041b01c98c8006082d6a3000300802ab17b3c000c08004eb00453c801204ad30006c08587cb0000a8802c0800b65004dc080280425d0007408020b100266880341bf120009008007eb26bf80800e10c5dc00a26a9d200048081cfb50005b080b404c9b8015c42905001ae080026945d044802671cd08000c08000b308000b501c071001c08000496feb388002841c3c00b20800a7b006b708038080041b00706082882808b003701dd2d00038,
  0x2af900026080009d1f16ec801608005f303a938809c0804e9b021840803c905718000808147dd000248801008001cd08b0f8803608001cf1459bc8042d29fa80008045778000c080010f3f5a808058144570005001a330005808022ed0016808096080357102772c80de186468002408044fb000b70801473092800660801613040a24825826ae6c00beb939d002423756d401360402c0002c65d89800ac7db11000260806ff1000524805a08008ef1b43d081cc0b2488002608000c50e6104800c08008ad04c73c801208014e301c7f0800408013910e6298800e0800d4f04b1848028051474000e08006c50e99608088080db910001508108083b5930000c08066080d6c300107480d20800515003c9080360801dc500e7fc81100800fa111c72c8168080204d0064dc800a080001f0800151781c2104a010af6000d60800a8100185480a2080210d098c1080029152fc00425128580040,
  0x8044bf005ee482e8080188516eb2c805a048dc000be0800fb501af1c80429fda400048080166f024270800c0803cdd0170b8801a080055da12c8480060803e63005dc880240807af5001c7080b20800b290053dc80543c2a540002da59000010080028d01cb60803008001150112808006093654008c08004433006a480b499159403e804299c00a408003f5191c248052032f28007a08002dd02a4948124080146b0012e4828415db5c00540803401001894812008079ff003afc803a255a3800180603180012080099b428de48002080031d2ec1c0800c0807bc70027288088080120d002c8880480800af1970b78803c080260b0238b0801e083fdd3000204808408010e70101c4801808000fb080019101026d00ae080166d0033c08020080221b016f00838a09166e100001480b4080121f20e39c83cc7319ec003a48997800140800469940b1080640806157003408804e08335e300011480420805a130043c8802684c53c0016,
  0x804ded02ae14813013c014003c42fc54000c080003d04194c802008011a5001f8481840b5dc400cc03a8fc004a4d3170000c954a4800640806b27005550806298432c0022080757700a188818e08052c900f53c804e225cb00466080c6230052a480680803afd0023cc800a05c880004208044ad03045c8038767dd4004006f4ec00680806713004f3c800608033fd02d530805808004cf03c180800c080009d08000c10232c900360805363002ed480b06a1aa400d60825f81000e70832c080098500abb880d24a6a6400281335e4001e0800757028668801808040a9013c08803201f60c002808002f906744c8042757b0000482a069000142239d8001c63c4500054080076d002fb880386b8b6800360802add0007b4802213b768000608000c72123c48012082c6fb000828803008b5799000078803e1c783c000a08019ab000f18823608009ef3e11dc83fc,
  0xe31c802080800a13002e9883320800eed003584804e024c38000a080023b145c5c8038083029900046c801c08022850a52dc8066080008903d0808012080f79f000264806e08004bd151d80803402b428003808000e5126a88801e08263cb00008c805a7efec8005e081ddd300069c803608001b1dc353080ba31410c000e08065e3000d00801e02bc34000c080742d000244802a2c9cf8001cd7e920014404b678002408163150020d0802003bd500172080669500183c802a08d2d150000488080a373680250083263f00004881ac080c8e7001a6081ba08003d109e84481b8084672f0000ac802e100c20002a080aee900063c80060800647040d40800c0804c150005288062096be400340db54c00900801b83000e3480180800b9350013c80140811a950007dc802a08001bb086510806c082f6830009b8803c080078b01a1208070080006d0a5000811c081b4ff000538807896bc080094090e10003e,
  0x288818009a97a6f4001e080143b017f88802c080413502da4080600800469380c008030080022d0264208070080001d0b4fc08024080be8b00421880020328c40076410208003e080031d05ac1480880803277001d34805408019ed01acdc803c08018d7050274803208039bf0042c880101000035d211b8800208000e9022a9c812a08057a9006c008246080008906ed84801e167088003230311c000a08012290111c080860813f0d0000c4808808006a10317f4801208004b1033d80802a080008b08002c501d6dd002c227ad4016c0800a6305ae64832003074c0060080753d0030ec803c08017b3058a9c80120801e250199a08066080178d00262c80300806b89000704801c08049e1003e1c8050080128f02fd8c8112065d480042489c0c00320806dc10002308064080019901b288801e0801c73035fac802a080025f0993a88038823dc80036080619d001574813844105c001c0be1dc00ce027158000a1de0740356,
  0x8008f50050d08048080010d05ba40801e080047f5f71d4800c9fee8c0032025b0800120803bcb0026fc803017ccec004210f7000012081fa03000ac4804e2298400016080035f048e64806c051504004808010c1348b4c83000b0784012c14742c008604cf58003c17f45000406588f0001e080022308004a9006d4500c8081545d0001fc800a0805e39001110806808008bf01ab60803c1b32480066080313901c1a4803608e35d9000010800c08048a10024b8801e080362305e57480720851f67000038801e08179f500020c801808002ab0130ac801008000df01f3148038080022d065234803a623e08002c08179050011508084082223d00008880b80db9780006085f13d000174846a0800f0d0017d88022073284000e1e88d80058080014b4b83b8800241a4f4001e684b18002a08001150928ac818a0635a000505e43c0007819db300250080315d02fa308014,
  0x7f5428008408a695d00002082d476a478000c0812f710041a0800e08124b500016c804608015670032888050207748001e0800b93002654800608038570007d0801e020bfc00760800aa90aabc8803e080040713f40c800a023118004a08011ef0027d48018080024111878c800a08053450006c0800208005ab008e1c80660807bf1002b908082080015b0283ec813e2b2e10010408030df001a68804018f6a8031a0800a9701459c81ea0800ac1d280a08380080040f232ca08010080061f28cbc0800e0801df5146924800a170c100014080646700456880460800a7b0d8a8c802c08005c900884c800a0839d0d0001b0804a08112f9000254801c439f2c0032024a4000180810e77002570804e4d2ff4004c370f5c002a0a1838008c080c289001f9081900803445013bf0809639a8b4002a0800bf50416108096321dd40014274bdc00648268e4003808013ed00138481f6080082137fc0882c4,
  0x8434f300007880d40802861002ae0801c08011f53441a8808a5850e4001e080164523c3588056080094fdbb9d48036d4f2400036080887b000544805a02c660002a080051105e8a4828008013d5001a9480fe028c1000dc0801a87009228803c0800185111ea08032080055100453480700379ec0014080062b0180ec81ce2b9448002a080252700808c815c1088b4001e0696100024080013d0800167059d89001007a3e8001a080771b00222480640734c40090080210d01254c80f6080cdfd0001e080cc57dd58009c0809b77000a50804a0803b59039f04813ea7b180000c0ec0d800109e6718004e08017f30239f4804a143d58035213344c00020800b7b001370800a18051c003016cadc000203e038001236f7b4002a0800427007b808010080006d080011902436100120891eb900006c804a0813643000148801c021b100276080064d0c7f74808a080440903aa1080a4,
  0x8b5f210000a080b41b6ea800182f9b7800227a715c001e10000a314b698802a080147500be1480183487d400127909e00006080011902f31c803c0803325003ec480541619f4010e08001910a77188302080360701a24c805208532e50002108050080128f00cc5082f80800f6b0013e0800604e8f40026dbe9c80138080112700548880d20809cc10001f4802a0802659022b20809608247850001b4800a080064d4e042080240800409838ae880244b9c3000ae8ebc9c00020b3fb0000c089e31b00008880420810f190007ac808219f65000181510e0001402148800a0914e08003808293090001a8811e0800dbd076434824808005cb00f1fc802a0806a0700156880f408004c7013680800606db3c000c08013bb0fdfa4801e08063c50007208056080103d0ec5ac80340d7dfc0320030b74010c24a524001808005d1012f9c807a106c30004e08013870027f48076,
  0x800425148b6c804e08056ad017220800c0800e59002478807811e7b800060a215c008608016eb01ac80801850f530001e0800bb71a54848022280000397a65080c608007c9302eec800c08004fd007854803008000e503b0c481b204af78007e08017771a101c802808001e700b2d4803008013ff02e05c80de080001d08002096d92010044692c480028c13b78004814a16800440678d00010871a1000080393e0003c0800d4f012f6880420fdf04003408199f90005dc8012744b58005a9019d400540935f1900000c803c0a2807d00000c813208021f50115208056c96784010814289401800892ed50000ac835a0217f002a00801357143d5080880801981000a2080321ff0dc002a0800f2909f218802808024fb005988800c0803929000fc0801a083535100022c80161591e0003c1e61f8000e080570701a2dc802e08001af7189508018cfcfc00054023838005c,
  0x800ed5013e18801809e508006008020ed13687880d2496bfc000c34d49c00022032b800de0800b5d0147148136508e0002a60800e9b00c41481f4019e94015a055a58003e08007c376433c81b008003fd0041fc806a2589a80020082f0e7000118801e08005db4bc1ac8052b2a568001a15d1cc000608032ad000ad8807808032f900abf8806a0d0b24003c08013570833c48080081944009a5ca618006008090850030d8856689b8f4006602af40001605da14008608167ad00021880be0800f5945cf0c800e08021b50029b0805a0803a2b0004848058d896cc002608059bd000ac0805208021950b98d4803c3f492c000c0807b4f017fdc800608c88001e20800f7f010b94801c088fe2d00002480140647d4001608017e9001b30804a080046900e32c806c1334fc005885dbbc00c2a52bd002400814e7300023083541a6df80016,
  0x32e74007808001751e4fec800e3a53100468088c83f00004083ac0800ceb15ece8803c08057d1029550804e79fdc4000e0822bef0000e8802e0800db718decc804409987400284447d4005c02560c00823b080801800806c77000228805601f84c0016043110003872a780001008000a7080010d1879e1001417f70800301468180124080913d0008d0804e0809f4300e43c813e0800ed14a46d8802c08001b700f2e080409b2920003e094af35000014801e024dd8002a08039010008e48084740b24009006191c02da0800af190c25881dc0800a316cbe00803a041c7c000c4a19fc007403ae1c008a0821401000178813024fe5800c03d6128000608016b5000f3c806255997800426dbe1400781f640c0040080664d010584801410ee2c00063d83a0016e01a6bc000a086790003201d074003a,
  0xb68cc0090080e07b000c34803c06389c001e0676e8002a080931901040c802e0804a3902bea8806608000c508003350553ed002a04c27800720cc23400c285988000be084056100014480f008007f7046bfc800c172d64004208016551f8b2880148ba560005224cd1405a808018f500184c806c0800fb3001c9480182e3324003c0801a21002d9480b208003290797e880780800a7f0d81f8808c5b4780001808351d9000250803c08004fd2114c880b2080aa9500015c800602ba28001a083e31b00013c80824f059000140862275000058806c080035f00a1508060093770003419c96800180801795052c688008092405700003880100802273000e2880185ca768004e0802a2f08fd548036080016f0800293009cf10068080116f00f6a0801e5a94dc00361d6428000a0367740032080069d378580802a0800ed5085d74802e0801a89010770800208046cf009cc4801215a2e80046,
  0x8002b300caf882a80801c8b000c58801e7aa10c0012083ad9b00008880520ecc34001e0809cd7000f78806c080002b07bf608032080017b080023301caa5003c165d7c0018080e143000c8c800621a2e8001e0824adf000a9c80f44ba044005c09829400a0097610100002481340800167030904808237f44000f0080100339cc6080441f92f8001e08020ed00161c801c080028107d36480020800c5b38d2e0804805da300028068580004806669004be08003d100a87c80220851d0000c0748f8000e054b840028080039702f30480b62dc440003008005cf0151a080e808caf0005a08000ad06651c80840d1b2c0008993ff40012080c7190003a0805a080188508f894818c080534500037480f408e1c3b00006c80f208018ad006478813e0ba4c402d608016b5035420800a0801f0109327c804e173850000608001854b851480322a604000540802d890005088006,
  0xa6d88003001d8c8002c6d013000280800647669660808417011800500800b2d0811888090081013b0000f8807c080006505676080020a336c00180800119046db482269ff1e00174080cf1900016880729c357c000e08005db21a348803c08003fb0505c080100800e1d007e608008081e445000710800601e0740088063cfc004408062ff000cdc81ba02a97802360995f3d000014818008639e900025c805abcc4280010087101700007880303ade68003602247c001a08009f707ac9880840815ef9000550807c0e0d780096159bdc003c02d7a4001a06df6000ee410bbc015eb8f11800a20da49400160834180006080388f012c9c801e08038e3009f308020080229d0086b080042872c800062593ec005a6971e8001e0855e050000b480208c833c001c187a7c014a3ca8c000300800d8504e7e083cc,
  0x8009a928dbf08028080083f0c93c080380801d23000b30805a28a16400580808491000264805c1ca7ac0004180001749cfd4801408049e100076480460807039016db88174080023b013dd080140805ea5001d38801e3a0174004808529570001dc808e0800af301db808248083305f0002b081540800481006bb8836c08001df0221d08012513d8c0002240998006c117e50007608002a108120480483c26f400080c22cc00044a8aac003208001c1038ee8801c0800b510e33408014121e88009608001af041bdc80420a1e4af00000880480800bcb00881880128c61d400540809fc100d4b480340843d35000144811608020e7002f6884202281280010081b6550000d880720814905000ffc8006080026b008cb8804a080175d0076b48018510c4401981e0bcc00b4083cc230004c480360890e0006a66d1f4002c505bc400225b34d0001a08000bf080013301f99500224ff3380048,
  0x8001af224700801408019450051b88430080067f0b140880301a3448004a0b845a70000048028080055747952c800608000c551b328800e4da87400580ebc7400447f3c1c002208032770032708018080005308006b902f6a10014067ec800e8074b08015e0829a290003d4800c04795c00480c757c007c02505c000e0800aab0059f08012080031d080065300c045016c224cac00380899017000064803a080073704e270802c0b20880042084f83b0000a4800c08690c0012103a68004208008ad2b05bc8090080a06100bbf4800a080055d006e4080660a5c6c0264080037700cf0c8012080038f39f64882e80dce7800302b3f0800d8134bc800501939b8002a0800acf02ad3c80121d42b0001801a3200010b94e400024443b3800540804553008df0816208000e90c8ff48134080051b00f6a480040800cbb0056dc8032029ac80004080856d0002708050,
  0x5b1d88004808301090002088036722e9402f408001750565f483e8028adc015831bc04005e08505cf000288802c080241900260080060929240028097db4b00002480484bdd0400de0608b80012080050900623480120800397025f50800210000119d53dc802a0806f2f0028b88046481824006008009ef4dd6fc80020803847017a98801e1f2b74003408001fd08e1f4807408002a50c359c800c01f14400160800709141d68817406bb5000a40801471000f3880041a7c6001380802b970159908126080006d04c58481f408130d900016c8006080d981000fd081500842b000b40800db7004df8815608007730038e4802e080024bb6c160815e080007117a28480ae210a280096789514001608009710023d0801808010fd0fae00802a0b061c00324b3e0800280802b27001ba8800c0755a0004e04a5ec011008059401e6c5a4480040080033b315978806c,
  0x86e03900003082e408005b3002a88827a0837f5d0000cc80540800f4d04b4a48026073000008a0804a3900119c800608019b50447e081200276e0002e0c5064002409009bd00002480080561a40084080713300025c801034a2740096084af4b000438800e94af6c0024669ff4001e08043cf019a78803608001af092cbc804e080018d1011b0800608339a90005fc80180c0a4c004602143800ba081d47300009c80320806f790060d0805404b038003c026630003a89de4c008a08013eb00394880e00a9c28044e083a21300057c81c20373f8007205dcfc00780d791c003808079d9004c2480060807c73005708804e081d0030001c4803408039dd02001c80120898b0002a080015b02d21c804e0800a138ad7a0802a0800b5d6cbe5c803e08018e500263080480800185009500801c65260800981bad38001e08030df008954801ea378a0001008001cf2049008044,
  0x8001fd06d2f080620802a97003ee480540800a610068e480540801e3d001ef4807e295f0003160800b230034748102080f9a900027080140f32f800240800b570027e0801008023e300a2c080425e8e7c00020d57b8000c0800c310027a080580808ef70018f080f0afdcd000441fff18002a49c4cc003a56c3400002083f46f00023c8048082de170005bc8172080b93b0003a880064cfc5c030e0bec6003000800dd501ee60800408017330d24f880260e9044004608001390270c08020080009d08000e51687010064080112700793880ba13464c00e65a5438000c08001cf0800565008261002a08001df00a81c80040800ae7003d44801e0802ba5003a38801a8208940028065e2c000e08034ff001f2880600800bf50017d8805801d478008c4956a0000643039c00340801e8914c27480120800bcb0014e880b60f718400160806989001830806c0800029182fb880300558780204,
  0x8037f3006f6c8480093b04f00000c800808004bd2cbd9c800a13d610001a080eb5b0033c4801004595400a407253c00180800529023194800c07490c001008000bf015c0c8026080832900a400800a08001fd0829bc800cc6cc6c0002080474b030fb0809c0800b8935e4c880040c57f0003202d6440084080e4b5000d548028080045500336c80b40801237014484803802092c001e1f48c000162dff24001e0801f01003198800806092800ae3774dc003c861a0c0018552014003667a7b8003c474f20001c09a6c8016201aeec00a408452390005248142080006d02c80880bc115ba000280804aef010dd0800e13a44400422a58d000700801c4f1dc310808a8e0f5c0014080235108719c805e1c62a80014046c9000120c3154001c08038710007ec804a080640100754080dc03e1a80026204dc40016,
  0x8004cd0047f8802a082cb13000604800a08020ff04371080d2295c5c002c0957f3100002c8058080035f0bfc7c80b48a4dac0020167a040022080032b22840880060a24d40060080d5770001a4806c1248cc001e082548d0001c880cc6576c0006608d3e4900008480ba08006a3351d80800e0800335169aec801e08d3b8003c0801b37023ed0805808000d35e6800807e083e15b00051c8248086960100005c80760809df100b38881c418460002ee0fa8dc004e080a0390001b8800a08002d702fae480480800c113cd224813808009d9008b8c80320800a99005ef0807e67ebd4007008020ab071784808008002930074cc80120803e7701549080460396cc002a3c825000bc6a9ee8000c08001073f016080a0106260004a0800a1f2bf86480540809f3700025c802808003ad00444c806e081c9330001588010716e080056080071f00814c80d053f61c002a08058030035e882580807439000258820a,
  0x7013e000ca04b54c0134080c575001f04804802f36c00520800a21001c5081da0804d81001adc83a80879d2d0000fc801a05651800280800f4d027b2880320dde64006c02c2ac000c445d5400460801e13028b1880aa080147100bedc8082080136d00ed308002024c9400240802d71000674805208005ab10fa408098066f100042197a2c006004165c0042080121f0091788022171b94002608052c90044688012080e80f0002e480120801d350040d08016085896f00003c808a080166d0503d0801a080151f0020ec80060800bdd0106d0805e01b99c000e045d18005409a2fd5000010824c1155f8019008b8a800860846b6b0002a4801c08008a509453c806c080319f002f94800c08037070007a4802a0804813049ad080d2080009708002810588fd0068029e7c0018080543500c844809c34e154023a084aa002220804423002d4480360811827002090802e01f3bc000e,
  0x80103d008e1c8048080086900a90480160802d650008b8807e17e74c003608000530b85c0808c080642b000ad880640223200014216dd8000a08034ff01c3d483d408034d3058a4480c602027001b0157bd0003a0402e4006c582744004820993400121635f0008a8ec3a4002002fb340022080013324b208800631ed2c006c0864d9900005480060221b8003c03c8100012021c6c002608000ef08000f10cbf21009a080035501806c8018288d14007810c974001e0a3b30000c080015b0f1c98802001b458002802a4f80044080439300046080de62da9400285e9bcc008008f2a4d00001480660878fc5000128804e08113ad000244805a08150e3000a7880522c11ec001e0cb6280032081f9510008b480b20280500012091c2c00420a48c800540312c000960d53b4001808025010006848062,
  0xaa52100046124c8c0002239c80004c1e1158001e081f1ab001554801408016390026fc804608008db00ff78800e0828aa10003dc8046080033d41e3b0803205bad4001e2592500010120390005c080da510047a8804808005292ce3288006080011b08001330af51500ee044d60002a1d6334012e08095ad00a5d080520721ec00120f4818005c0804555002db0805e09983b5000024800e030b0806960c7904001013c404001e080024b032a908032034f7c000a0fa968000e0802203010924800a051138000208007090180c48030082b1c00c41ef39c001e080127304e30080860800b1b0028f48034080164528b8c480181dd444001a080167502c85880120806fcb00186480366fc518003a08002b30bc5d48012080079fb4e400805c08003df1e0b688046080677900201c8030080619100185480aa08149ef0000f880706fff180104100001f08000432e6ee1001e,
  0x4b73c4001e080035b075778805e080071f36524480420802a89011d1880860801ec515dd7480240801f4b04eb14809a08111ad000300805c031f5803340800b7b004c2082ae0802f6f0858a4803408dfe400620800827051a18801c813a20004208005fb0598d4804a1f1408002208010e700153c8050080510d0060648006080732b0009e8801608011630231cc80620d101800280801f85000a3880ea0b373c00322fd92000287366b000b00801ac9000ad0809a0d1cdc01e2076208008266f534009e083c4990000688078088378f000038801e0800f7f001cb480161372e0000e245584004208000e3080026b045941008a428cb4001608037c900468080c60800b2d006024801408061390013e4800c0829dd900007c813c0803347000a8c81100bc2df1000004827408000e5050334801e0804a89000528803008022b700091880723491c400b012554c000a08028bb001d408104080b327006ad88414,
  0x4d118000181254f0007433708800a8080c6410001888282ab5624057c0827d4b00031c800a0805a5b00e898800c334230001463d19800284c8ee8001e08007cddd5a04800201f3a8006c080025711b8e0808208012293012cc802a08005931189c8806e0800ddb0018f4806a07ee880054081bcef0015f0806c5e1d480018d1d7c80024b68e60003008000ad180c00803608004e1005b8c808029e4ec001808000833325f48028080050303c66c8072080102b0122d0801408004cf395f98804c05463000e608004d51639ac80283dfc7406140805e9f00265c80be0800053422f70805c0800119080025102dcc9000c0ccee0004e3743b400100800d3d317634809c08000832dd6bc801e0477f0006c080b1bf0001c8804408942f1000050803c080332f04e688806c08ef00004008010bb1fa58080f0080059f0182a0803ccab018002656f55400282c65140044,
  0x33a40009004ed60028801d3f00118080118d066ea0832608009d95502dc81b409e13c001408011c502b484801208007c300f6208028081badb0003f0801a08001bb08001d30d2f1d00ca2af468003008006fb002d1880380800f31003068806408000a701839080140ae32800280924de9000018801208206990006b48024d3c5cc003e441fb00082080006b08000a302835d008c08014cb10cc3c8234053f3c00360801b650054a080700800ae7022b00801202cae4000c08001c1080052901d39500726be7a0000e060db4001008029690736d4805a17a510007208065b9005cc4803e0802011063fb081181b08a00450080120d0810c081d61cb5b40006c2be880012c5ce3c00220815b41002e20805a08000b53b87f4803008000e504cbe480140a12fc006c2225ec002208014e7008208800608005ad00980480664530300014a1d0380066276cf4006c0970cfb0000148112,
  0x8021e9002bf88092080025900d8bc8058080099b1638e480020802e97000df080120a45cc00965c3f20003008003350c3640800a08030670004ec80360803c8500a440802c54b6a80046080050300a9a4805a0303a800680800eb1002a68802e3a8d2c0038080061704526c80b408001cf0fdcfc8118d91634016e080013d0800293056b090732048e340006081dcb1001188801a2409ac006c028484001008775c003e0b4c80001e09671c0016080001d08002bd0c18d9002008493430001488024080092f007b708030083c9230001d080160802b97014a3c805a080046300a9b0802c62c7c8004c039c600008587f900024080541300e818806c08004c7007250801e0d1f2c002e083b609000288803835d958000410a760008c080f35f00029880221dbfd4013208001b1038be08006cbd8dc0026019e28001c0801d69089490808001a9b000064f91d40042,
  0x823940001c0801f1b105e58802a30fdbc0012081869500093080380805b67003e208036870cdc00521811100294080becf003108804414d3200030080309502b700800a9aaed400440802e370019ac82da0d1a3001dc0b424fd000008809c080023903a84080584cb9f000b6084e631000064807208061c7009440802e1d928c0014060914000c080850d000c5c800a07c05000200256f0000a1269b4005009788c007603927000326d502c003c0234bc002e08006ad26380881fa0808a5b000434804e08007096876888096080a4630001fc8046080033700d9b08042080021d080042d019b3d0002322b98001c1c53f0004808000df08000e30187e1005408000fb01ce18804408009f702fb90813201bbb4010023dbdc025e0803d75000a50800208061f1003554801e08018fd016ff0800c0803ec9013be88030080ca8d000568806408002953f4ef080080800f7f3d0b80801c,
  0x202e3000b608017f50b117c801c080363700045c8012080009d0800137095ad900302e3b1800e00807897014b488010080076d00352880420801ec5001b9c800e1682d800961d274400a23950a801fc0801b370019e0829a179574017a1414f800a80800107080018503cd990030080022d1091888002098e8ab0000148030dac9d40010080d73f0068ac80060806d0d001ab880202c1728004802af28001208004490219c4800a0808bbb005a30803e06d604004e0a487fd0000088012dcfe74002a0802f4100836081e017cba001b00800cf116480080420d208c005e0808ad100fe408068080830b0017b0804292866c0028080265907a37c8068080637f0010dc82080802b6f0006b480ea080026505c3e880660a2ec4025408000b304397c800c2db5ac000a0802d0701a9b8803838e4a80006080158304ee74806a0250f80098080397d0011788016494574003c0e3eec0032,
  0x807f8d00459880420803ee700959c803aa72bc0005645c9d4004c080064758fb9c804e0803a4b00822080141fd73800c4069ab00086080557900c91482b8080521f000b1481fc0806fd700084c8012081548d00016880840f165000c0080044f027d5080ba080015b5485bc80900803a6d000bdc80080260e4005209643d1000018804e11d894003e034bd0007208008e911a70c80527997580098d2da68013c0800295062280807e0801d9f01c6a4802608008ad27a4088066040bf40072082b7510007d880ac39df50005c0bf36800b207af1c007208001c1018810834408002f5005f7880e8081573d0002288008312568000c080046300be308010081136b0018f08066d28cdc0030080060d02756480140804c4b01030c800c274534009a1b7c5001687d26e000aa08016c3001a8c800408000c708000e5058c5d005cdafa5c00480807bc7000b3c80ba5f1538016c,
  0x47f04400160800493125d60807e0884640072059580001a080269f0283ac80360801f9d010b20801e2170e4003007e1fc007e0867a630000e8807e0800c5f03fd0c80120801b59024e08800a2afd4400660801999003f188090036d68033e0808717005ccc819643578001a408053f500166881dc0bc4800016099e7c008c0802f090047d4800c0af36c0018082b7090000bc80061c983800540800eb904a540800616a2340028c1af0400180bd8f400240585cc00180866040072034ea800260801c27000c94808a03ec18007c08030a9030f00805c08001cd5827d8825c0a9950028e0347f400c608019db000f78808c08053ff0005f081de0846aad00036c80680800269428ffc801e0801459001df880060800ed1002a5c8042084c7a1000098803c080359b027a008094080006d03181880803bf308004684501c003c1535c4000e,
  0xd0c8c006e1c0bb0000401c42800440801d410026e0800c0810f69002fc8807e0800db700715c804608006cd16cb00805486b3680144080412101605080ec01c2b8003030e2280622083fcd10004bc808a08000c50e04c080180800e3563c750804404a09800060c65b5f000004800408170410001bc801a054140002a032b5401ae5da4d0002a08023c90033848002080d3690026088046080259d01236c80b00800d8d5a2a9481181fc3a40080084ca290001e48078083017f00011c80160800061d9cb00802c0804ce7014d88801e08001eb0c3d9480280a3a0a100000c806ed4cbc0000615ea8c016c26a48c00787ce2340428133e5c000406c144001e86494800ce080358d00092c8028080038b016c8c806e08011a701e1f08060035a500010057990001e03d6bc002a08019cf002ca0808a0805723004efc80200800b5d08f524802808006a301f85481b8,
  0x1b40800d22c820c01e019fd640014080481d00083c812405759400080802e0d058e7c80060259e800960801a2f05455c80060804c7f01ca208228ab385000060830f230009d480b8080bdcd000b1c8012080002b071610804e0800bdd18be8c800e0800841131798808e50030400420800089059808804a8d27440028050b1401500809e3b0013ec816808017b302394c802c0806c5f0013348024080cb090049ac804e08006650d9898814a77b64c0118080246b04eec48236cb6fa800760800233080031300bd850026131aa00090080012501318080580814395003090805693688400520b4780002a027ce400fc1f752c009263e390007004791003d4028e9800120c317c004e7d882800be373c2c003e03f430001c02332800ce3ad5b4003c1c03fc000a6c7b3000181ac94000c897f9900052,
  0xad5c4003a084b9110000f080140f5708000aaf440c000802110c0022080215b0e2380804408013430136288120080d069001348811a03f55c022e1630d8007c08002c5561870802a04e72c001808292b70000cc802a08002572c58a8803608040310008048032033d280186087f92d000034843e0800359497f00801e25114c000a0c8eb0002a7e97d4005008002d71c368480160800e9b153ff08018080022d00b3a080780801f0104b21080180801e95018cc0801a0df964001e080058f006bf0813c08001c90ad9e88062a4c14c0034080477d003d14802406ce9400180f888c0018080142100be4480fc080546b014dfc801e108ab0004802afc00038b6f2d0005e08005bf06b84480262ea4c800ca1256940002080008b024e30805e2c5cd400240800f0d00ae6c80080800161010534810e0825dcf000680808816ee10009008f88c90000308024,
  0x2f684000a0801ecb0007f88002045c1c000c1159fc003a0806ebd0002b8801408011ef039310805a0823773000ecc803a0800397028848800803e518005208001750192e480360801fe1010b7880240800053032fa0805c081c5a3000538801608011e704622480240802c8101110c80080800a3903251c800c0d459400640800c7303d374806608014e311c838804801ad48009e28accc00ee083caa30000f0809e08005ab013e6480c404dc940056080012500c9e0808a06aef4039a0804bbf000438800ed0f45400100800107011544804803c1ec002079f624006a02794800de3dcaf401f2032d4800360806ac1005544800e355670002a2e967c0016080049d162390808077fab000180b92a0000408038a700073880ba0800511003d8c808a0822553000b1081823e75bc00d80803dbb001ab480420828277000208801e08296a10003d481d843b8940014,
  0x1878f4000c0934eb500001c81260800335008b9080b408016bd003a788004080cdf1001020803c08009d9008118800c05a21000180800fd90c65a0800608aa28100008480500860c9b0000ec801208029210612508082115fd4003c62f04c007a08000c7043be0825ea1f20c02342c3edc023803c1440066a344c00036080832d00270c801e080507100d06880f2116d2c01f81d3eb4002856370c004208002511d3fd0803e01c66c004c08000d3018f3c801403ca9400101401fc000602c268003c080040717787080a808005d101bfc0800c8a1b7800360871f2300009c801201a418001201f194000e668158008a028b4c003408003b9b271e4803806f98c000a033888004a29ecdc01bc29c6b403ca0800083026ec880680800089080025102004900340800a8b1ba68080ba08003470067d4820008c96b900001c80a0075b940008,
  0x818e63000888805a26810400ce0800b8d1eb79882021e09fc00d80801073005604818e0802ff903a0788150080033700c2f8801008001d31eff788030080e807001548805002652800460800c1105cb74804802e89c00020800373318098801e15fb0c009483868c001e080eb31000bb88008080d1bd0021c880040826e690002a08074afc688007c06ac80013e080166d01c49480020800407014900805808000ad53fbb080c60269f4002a1baad001805c3f7000620805f7b00971c800608001d38c0860807810e430006410f12802de082c1430008e4801611790000360d752c00380874ac00220864ff1000120803e21c0dc02762e6a08001e17eb34000c82705c00100801d0900117c81380800d0106345c80b408028f7063f9c801e080605300159080f20802b310b29f4801205c698001c08000f1094ef080140800de500117880be080bcd1008c4c820c,
  0x8111fd0018b0801c0db0a8003e0888fcd000064800c35970400280ad003500000c80620800bcf03791080400800e950044d08006089ba8500003c8012080373f002280800e02d6d4001c214bfc00b60800623003a408096039b5400c60297e80058082063b0005888002069bcc00d008a5af100002480b49f17f400f02d1cbc012608082bd0160e085420800137026a1c802e080300d0018c080320800c9d62a95c801e087cc6f000020802e0804ce7002ae4803c171a74003e0801003092110800addd9540002911548000a0803023007d0480500800e210573d4800420a7a4001408000fb080023b021555002e01f3f8005408000950804908162080045500dc2c812266917800060807aa1000fd4805408029ab0397fc800a08012530f9180802a1a6fc4005a75103800082b6198033a0801d9900450c801a080177b02884080ea0285ac000c03d7fc003a0803bd70275a08024,
  0x806ae1002430805c0293f8000a0292bc008c05c1c4006435b6ec003208005d101d12080a0080011512d320813294d7fc06066b9b5000f001afd000025dfab400181e70b40072080078d001f48801008074dd01b4c8802008000b306bdc8804007a598006808007610037b880b430ece0004819b95000180845caf0002608024c76528005e15f17400120803b59022f088042080263f026b14804a080cf5f0001a0801208013df0075948022080a59700604880082c75c8008208000712bc4dc8048080e44700096c817008020ff0030c480161481e8001a08977401e45d897c030264cc58036408064ab000240802a0800b5100cccc801843e81c007a846548003a08167270000cc8018080035900771c801216f0800008080052f0045d080480d3ea000300803413018f8080360ca37c006c080028708005cf00ae75003a077748005c,
  0x80102500d2c480fa05fdf002960800e57009484803c0a2b0c000a08b7947000078809608002d74a20a4802a08021730087a8808a3f663c00f8138acc00062ce28800bac45a54004e1000017717268804c029340000808001cd74537080341918f8002408001a58f2500802008015491d7c40800a14c9340116080105102c38080a8033dd000e2080e9690000fc8018081b09d00009c8066080001726115080c21d123c010c080129700f1d48020085e4ab0001c4800a080f5cf001f80806c0810f73004f98805c0d5f1003483492e00198080015d080026b07e7f1001c12e9b800b41191300078081417d0001e0800c080834d00178880140800aed004460801e83bf7c001e080038b03f608804204f5ac0034080075501089c803e0887800046087dd17000114802a080d74500012080180860c05000150800c0800ce57b838880b6080e24300674c8016080467b00084080420f22ec0066,
  0x1f0e0000e08409ab0002548012094db7b000020801c080022d01e7f8822469b420023205148c00300dbb94002c08002a105da548012080aea700122080180d8eb00042026f5c0090493d2c00960800ed1003920806c26e4080012084ba5d00026c800acab7500014080b7ef00039880304ecbc800700ac968005c0800cf1009ef0800c0802bf90030f8804208b7a4004634e4c80008db15f80052683274000e080026b201e68802408e850002a0801115083204804e10ae00002803e85000f208005270df784803c131f24004e08004bd702c6880040802c2f048630805408a440b0000188038019ec8003a48699c00380800ad901195c808808086c300267c809c1a0acc000c40c14c0048a6a3940030257acc008002a2ec00529f8040011a08001990229148198028fec003e08005fb030e60819e,
  0x95ed4000a80806e33000b10800c08430970000788138a40b38006c08003b305091080ea0811a910000cc8104080015d29c77c801c01e90c01400800e8f00943c80a8080060d0049ac8096039f8000d209e2640058080088300be7480e059641c004857b0ec0006129fd0001c080072701d05880720424d4009e08034e1018038824667e2840010429324000c5ddbe40012021150003808023830933e0801c027e580032080045d00845c80b208001d30b2b608008d3e0d002a41d23c800cc1c3c50000e0819f2700011c801c0800c250111848048a1ae04001e026c10003c080009d2614688060046e78000c0807d77003840805408016d9003468801a0806253015c5c80848f7cdc0046090cc27000030811406280800720906045000024803008012710ca38c80960800d3f003f48804408021c1011ed080600ab610001e0817c6b000fbc806a,
  0x56d4100058080064d06fcc0808014434000a229d22c018401f4f400f00803235021ef4852a080006708002ab07544100180820a550000708030abbe30001659f2d4001408a0d7700004c80280803daf0005348032082326d0012f8803a13547400140de584004208036230024e880600801e01001e6880580802cb300055880420ebfbc0144082332900008480329a2de8003a0800047080006733e7e5005a08008c3038b8080080f7bb0001e0800709c853dc80ae0800773a70ea8801c0221a00020bea9e0004e61e73402be2e1f38014a08002837d7a04806c080d5fb00436c800a0828f63000438804e080baa100063c800e0305f00034080ba410004c88042083f5bd0005dc80448da354003408002f501395c809e0800b991a90a88192080dee30003d4803a080023b1d2560801a06c46402ec01a3640038c93dfc0018027554002808a72c000c0803c2904c5e48006,
  0x8149170001188018048b68001c2fda80007804f950005c080606b01ac6880fac9045c029c08011ab035b3c801c08025f700605480a4089e24006c059b340094080710500a9ec8062272f98002a058ebc001608010e7467ce880b60800cf10011d48222021f9800120816d17001d448006b1c148001c080c27b0006f080309fabf0002008101ab002870806007315000b802cd0000a20800bb72a65648006080552b00fa50836808229c9000220802e08002599b1abc80660804bb3000ac88030026118008c08013430043c080240819e0d000388814e02328c00ce08001c10578c081cc08b9b1f00001882f40800d81158c4080120801877005cdc8006035550000622fefc0008080025702b75c802a1979e0003c6562d8004809a4d800160800277025e24c0545aec4c0050025264006008009ef004d8c801036d47c014c06770c001e,
  0x82ac4001e049fb000500873d450000708030080900700fa90821c953348001c0802291002760805a02cf4c005a08001250152e880320805c0b02919480360851f410000b880220805aa100093c8056080e8a9000cc88064110eb000960fa3a400e4080009729d504804201b018002caa7920006649187c001c080417b0082bc806c080070901aa54800208006fb025840804608001eb0250ec80980801ce1014504803a0e49f000500800eb900281084669d644c0032186a40002e080021daf5144806e40dd38001c080163d015d50800608000e3029d548038081c06d00011c805a1165a00058ce77b000f22abdbc00ae08005e7009af082160806737001abc802a0800a3d020810802401e3e8001c6ace90004206d47c006e08020b1006eb08028080137b000d80804e081997b00042c802a08034910017d0804208045ef0029f481bc08001cd00ddc4804e087f5b90001088008,
  0x8006651952708108080001d080002b330c0102780800c832a49f08210080044902ab508034080001f080004907b049005404a76000069adea4003019e924001e09006e1000018800603b43c00620802acd0a7b58800c2524d0001c01c698007a08007cd005f6c80f6abc6380004080cc8900039080241233d8002c056990000a09bd17b00000c804e08001017b8520804e5150040078080008b08000ad01c76501104a04c40232080008b3adcd083300de3f000300800377080041b008e5101ce0800f070069b4802008142c90000c480ba08035dd000740809a04332c00021c977800060802329064a14800403a314001a080018d0166c08012023d7c00460800a8b1ff2f0800c080024b0800e8802a019fec0012080529d004b0080260801181047204803c0a207400a2ade288005e42b0dc0050080ebed00622c80d2080e983000608832408008e1005930817e0ca74c004408005a7cd22548010,
  0x8007db006b88802408024430053708066080773500e3648020922634004e08006c5008a8880100800bfb0a7b68800c0c81900002a5361c008e080848b000ed08036080025700804c805a0804e35000db080b026c2f0001c08001af18b1a88002028a5400463f59b80042117aec005c0802f0b04ed9480521299a8005a080943f00054c80fe01cd48041408093190001d0811408000e501c768802408017e1021ce080241e129800b8084459f0000d8801802b21800021af5f4002808e7c400440803ff100127c8052080269f00f8e8800c4580a0003c08002dd5000e8803001ff6800c0093f085000018802a080169703723c80240800827015f54813408eb0e50000348004d5c45c00124975c8006e0802875030dcc80040fb6340038095614002a3866f00066083a7b30002d48004080e68d00024c803c0d5b94005c06ab94012c0809ce300ae4c8202,
  0x80033d044818800c0807271008da08006080004f5c695c81e4080037709189c800808046030008d48004049794001a08052bb00c0808046080003d080039706f0cd002001a44400880847a6b00005480020ab86000582af1b000b0a9913000b4a4957800721c00c401ae2e3068016e79461c01b608003d703bb20832c080374f000a1880100c631800aa81d3dc002208e9d49000030807e080d2b300029480680801b6b16ac848006080015101a888801e080e83300472c807808001e701aeb4800408035d50042848006080d3b100025880360800e0900d8e4803808004b109ffec801808070c30078f4803c68e064007208227e30000d0838e080310900057c80021094b0009408003295e5648801a081e27d0007f4804208b0e250000508004081962b000978801208000bf080013d1a37250050a4750c013e0801021065f6880780e765802dc097be0006a05c5d4001a0237680004080405d000930809c,
  0x98362c0016180000756bc2080262b27940040080a65100257480184f3524002a67f2f00026046a6c004210cd00005805d33001465fd1dc007010f6bc009e082afd700012884f208407c002e080004908a6d88014080015d2b8a4080342c3808006c080005905fa00803203172c001208001bb0a0568802a026944003c08005e746ff64800a08002a10ac878802c080332f05f240800408003f5024258803c0aecc0000605384400080802ff905b82c8012080008b134980805e0800bcf7834d480301410fc002a5dc270006008022870b775080140800209011a08801c0804e4f013a70802408035810009488024250620008a3436ec001808015c500dd34801a0800c2f007f28809c02191001f0080065b00a7d0815c1a6ce8013848802801380800f0b12c6a882d208232c70000f4805a080016700cc20807208007f701969c80040d0fbc009e,
  0xc4c000078020f9000780800a990076a0807c080013908002510346f9001a01e9a400400801bf70130bc8030080438d00099c80020524b0008e08013930042e4804e6dd3b8018e341fd4007c080038b00abb480a8422b2c03da080010d347a4081ea04959c011c0808621002dd4805a2bb6800030080072701b620801e080bcff0002bc800c3116ec003a0801ab1072a388066080074fc264cc804808011a715198c801208015170200b8801208003f505b5cc80021d76b0003a0206ac00449836e400249bf78c000608000df08006b901c521000a459714003603bfa00374371618014e0800b5d9b43fc80ba0800fa11110a8802a080042d048b34802608084ef003c3880640801cf9003a8080020802eeb0a1d74801e0885657000140801208310c70005d480042a67d4019a1d13a000d00800b11006cc0806201db0c00cc156b9c022c0801ca506f81c8018080105100b0648008,
  0x88b47b00002c802a030c28009606151c00220bbb78002408014450021c0804e2cebcc001e08001010d3d58801a01e4dc000a096ae0009608099490011f4805a69a440019808012c10679b0812842c64000ac0800ffd00859880c24e602c00460260b8005a16a0f4010208006d3192f60812e61c3ac00420e0740004001e840035a1b6474008a0cebf8005c42ea40001eddf2dc0010080384b00b03480020370a0004008001bb0494a0800e02926c0022089a0000320800a571bc21480a221aad8013230f32c02f20800167079530800e08c0c7700001c80067e8cd8001c0903a63000030801410a5280010080001f0a2df880420805a17004cd4804a0800cf70a3df0800a097014300002481a608005c9b4b950810e0806065022b8c80ea080669b01790080d60244d4003212ea50005e2a8e8c001a,
  0x8002412e28f4802c0fb35c00040877dd7000024802008181f700277480180800e2700736c80120801b2f11c068806c4f5560009408005d5b6c7a8805a2da674000208000e90a5dc0805202642401e80801e070d3e1480360efc60011e045a74037e39fac8015c0800971472ad081140805a7f01036880960b532c000e1f5380002408023c90006c880428578e4004608002cf009d3880060800eb70024cc80a20802507000a08803808006d900218880420801a930041448004b904cc0002048058000c086b407000040801e0800293005b9c80160803e0f005fe8800e23c6e400882b8f0c006208000c508001a31895f9002a08027190fc6bc83d2080139101b89080d80804d6b0005c082dc080745d007e68805e03abfc005a080bacb0045a880749edc70000a8443ec006608000fb08003df014fd1006614d6b400241b105c001408009c7031d44803009f7fc0016078708009e,
  0x80003d28a760809608dce400145aa75c008e0b0490001a080dc9300634c801c080e4010002dc808402763c003220bb8800f008000a70300e8800a08361c008c08013930797d48162080650b000ab8872c080018d04baf0806c23da28003c041c20000c9c94d8002a0801b3b04cb4c803408070cf011ba480241b54cc0002080050922c000803402a228004282cd640020080144500155c80101c4c34004802f184000e02982800465a82a40024080013911529c80540800989049314801208016c322eb5880300803d0d0550c880080d2c98005e0801a21007d04804208182c90004f8821603e8ec03bc01ffe4027a085cb8b000060811608084f1001e8c804008014cb0073ec800e0816325000868806008038e100498880040800fd1112e30800e44845c0058081d827000294802a4329f0006c0803c010109c8803008994f9000108803e080189d029a7c8028,
  0x800cb3306dec802c16b67c00669c0160002209af5c0180087cc390000cc809608029ab029b5080080807f8700596080e408c0f800340800f4300d6b080180801499079380802c0a8068004679d07c006808003ad00ca2481f2080065500d59881f20806641000344801604daa800180801159100218806c081e04900129080240800a6f2e91e8801a63a0f4002811280c00360802fb302071880c2080010f0203e482a00800d3d001e2c804e0801357010bc880462a2cc40012080000d08005ad1878d9001808015c50021a8801a0800397487bdc80520823ffb001080803206fd5401aa081495900078884980823a65000128803c11176000220800d1303bd0c80ba0800905004548809c03d9500030102810000e08abcc00100d22ac0024080229f002cac8030060e94002408003f50735cc808410f11c00680393d4001059be24000e08a03af0000b08028080018d07a0408030,
  0x8002691be370800c2a4248000c235200003c0800c0700b3b8806c080036d0ce3108084b898d80044080c0d70083e0810c1256e800c018000058c1a08800c0e3550004e3e466c00de088bd8008408004810ba3f0811c08005bf0038a880a69191f4011cd3165400ea0801b911b8480833a25e3e400022ed498003a080039702d5f4802a0800c918730c080180db7b00032080161904c9e4803cd4d2b400040909981000054801a0814cdd00012880067438e40022020e3800a4080ca090006a080a2435a6c0070055fd40384c5dc3c0002080033503e75080280801d750b0160800608006ad006b948014047374000c0283e4003a08008511df2e080440800133080026b00fd1900c008003a10bcf98805e0801ff3003b1c80d2080002f08000b51770d900c80800d13002608801e220e14043e0802e25004970800408009f7002a488024080042d8cf8208044080033d00ea28800a,
  0x8003b300453080202db9f00054080023302f258801008265d5000078803c08003b9009e70800c08006555661a88030139ae8000c4461c0001a0800641006e5480160821067000960800e0846f39000074804c080156b00d9bc804a965bd80040046818002a051504001208005092d3d20803e080042d0522748022086081d000060800e04648c006a3ee8900018bcd3c0003e4b5c6c008a080cbb300347087200821965000070801208001b71deb4c805a16eb080058085baed0001f88014c73540000a0807c190056ac8054080120d16a13c80020800a6f01d900800a1bff3c005407a49c00140804dfb007744805a080121f00177880901f8938011420ae20005a5f94f40034080657d01188c8048081fd270001d480241000049b05bcc802008014b708c71c8022045a6800600263b800840805d4700066080140802c870307d8800a080091d01d73c80800800151046604803a,
  0x2a3dfc003c081c1b3000dac8036098eda70000108004080ca69000648801e0801b3b009f0c801408038a70092148064377e8c0014780ed4000c029464001608000ef02f3d08020711170007c08cb933000018802c080103d0077e08046156aa403120800ae70569d081740800e8f670ea884c84e0198004e3ca9bc0032512828002a74d89c004608120d3000588801a08414e900017c803c10000c119a5dc801c8259cc000c087d52100003c80a20801b310058f880020805c6f002194803a28f9e0000808009d901e050800a08003970133bc80984052740006080076132e58080541d65e8001e15f3a4004e08009fd0f1900807c0800dc71d25d8817608006fb01a41c80d605de10008c15b678006001a57801ec3271c003f00800d010032e080a008010bb1e82e080180801a2302883080a206312c00180f4a7c0014742864007c0805f63000e1c8006,
  0x363918007ab91bec000c597c94002e080008b08000c11cdc71004e080058f0134dc80184574f401a40808ec00320800a974fc028802a01b59c00580803ae50005c4803e0800af3001718806c080006b080041902a981000683323400540800e21002dac804c081e57500009c800208020ef094cf08016269244009c2c307c02580807621000ccc8050082c9b90002cc81620807b4f0032f880ee01bc9c026c08007dbc63f2c801e05bd38001c080074503b730807a08004bd005884801603b2b0003c08001c912b0b8800208226bd00014c800a431be0004402a368001608000c10800101197ed500680998bc00060805a77009190806c08002d7ab7e68802a02ad1c00280823a2b001314800e025d1800e2cbe7dc03f60c232801f808000ad036f4880a201fe24003c08015f7004ddc80ce0803bc300064080400800c31002c4080382924300054ca3888007e0807f43002594803c,
  0x70f0d8000a08002f5071f1c802008072b3000364802e83515800181f0fc8009c080021d02607080a8be248000ba15d55401580800c0b00c0d4801e08038570099e08108154750010e080008902689c8258509a2c000a08005ab02277084c21552d400124633380020080a5dd000b6880160de7d4004228ce7800020800b0301d524801e08001eb00b8d8803c08316250000a0809608000a7080026b0f81c5000a0802b9909c720803c32aac80012071d24005a13bb7000200800133015310801ec58dfc001c0800329009c6c801a0803805002c6880460800fb3219fb4801e0800ffd00cd20807808006df01bbd08050d40ef0001c080024b0078a8801253fb74003e0a706ad00000880100800de501f488808c080021d0ca0008064c1da78003cacf5c0011a08a13b900003c803e0a5350003053d4f0001e22ae0c01a808007d3019ddc83386c5a44017e,
  0x7f6ef00026080029501183c803053cc9c005208000291ad420803c081cf4b00034880021bf89c000c080002b50e3dc800a081180d0001388050080263f020c0880960e1de40064035f04001e0804a450366a880620800b3f00757c806a080a349000bd0802a02d6cc00b60800e4b006890825e080204d00d574818a08123730002408212034f4c004c08007eb0095dc80ba080071f8926b080149ecc3800540894cfd0000408142027a74019a02c998001c75a950008c080277f00069880240805f7b0013908040443bb000786483000018080121d000f90800c0401b8003c100001d7530c0802656a08c001e08005d5012f58803a08001510ec87480e6080012513cc488438081a8c3000938810e1af414001602d8400006080abb900356480863d7258001e0800449006b74801e11ec10003a080022d10dcf4803613f59000180800fe9016fe0809608018eb007e3c8086,
  0x6ad38014e05f964008a4ab5a800aa08020e30010848076028c08003208283a3000a6480120804a7d00053080060dc8bc001c06c5c4010268bed800620379b4019008095810001d4814c0801337006c5c8018441e4400883cfb0400bc550ea4002a080263b024e00812c231658023e08005c9008664814603fb60003a080023b080024102685d004a202228001c0b9820005c0801ec504bb38805808000830405d880182fcfb8004a0cb4751000004808808392e30004448014080eea300395c80123fed98000a08035e7020d9c809608007bb06dba8801e0809445005a548002128d68001c0801b83000c60803c080006d08001992a8869001e01ee0402ea021478040808805f1000028800408010f3010080808008014b7094780801c08018e50018d880d2080f26900030c808418c54c0062080010d0800449028bb9014808007ed0071b8805cc220900012080373f00158c805e,
  0x2c23400240801445001604800608006a3005140803a080092b00897c808c0802e3300cca482584283b40006ac0268006a1d9994003c08009eb1c71548048118644006008006d3093c848002a04a8800640800c410a63b080ae080c4f700165c801408267670006d480420800737035a9880589f8298004204758c017a08000ad074fa0830208333c500021480ee08000590c8280806804f310001808113650014808064029028003608000c1024ccc817a3e51e8005c08022b7000e20806c0801aad008408801c13ebd000840808663000ca8808009b6f8003c0800fa127caf0805408000c71e8b4880160802a9d00183c80140801e1314161480c608034010146a880b40800bb901256080880800f7f016650838608006c50059ec80ee4d1ac801b0222b58000e9d7384004e0984b0001c081ee11000168802c23ea8000040768a800380838d95000358802208008c3002334803e,
  0x8002bd00b704800437a0ac00203deab400b40f7864004e08d1da900002080660830a4001ca12014000e0800e7d13ab40802e0800d3f006b34803e099fe800461ada74002c08092150003648076083ea410000d880420751bc000e39c3e8001e0613f40160cc159c01f2080110b001c388312094b11b000024805c0caf94003008072c7001a7480040802e3f0a97648006080bcab000fa8806604eb4c000801bd9400720a1b77d000008802408016d3000bc0800c2a2ee80016080189b001b548002088f30300003880a60801c13004434800208031d500933880340801835008940801e080541101ccbc83320800cf70016a08184080d1030016f8804408075a70006108052080052901890c803c465c6c001208001eb0094b080020894d3f0000648018080061102dd7c808a0800133029d288084586780005e08001af00941483260800e17329ae88058080f17b00073880065f6eec0014,
  0x8008e9035bb0804a02a67c00248d9e24009a080166f02e62080300819e230018c080c6080534700173480c20800fe900869080b826424000180805da90008108198080003d080006106432101ce142f5c008a02c3d000e40e1948003c081012300027080180410400038a2d5d0008410ce5800be0800b2903d464821c044cdc002c069d24003c080028302822c805a12a190000608023d5000e2480185d688c006c081d37d00064c80ac0800c91005ae4805608ceda700002880120800d1300118c807c09426c005a7041780014033500001e0802a5f0ad594803008674950000648126080059900a3188358031128003e089ea3b000044800c0ca70f5000004806a01e00000124ce53400062ff7f0006c6abe88000c08001c9018c60801808016c3000cf0802c692bd80012486d7c0142041f70032003937000940800251013f38800e,
  0x801d7d16bf4c80160801cb701303880c00896f6d000048801408008512d8420803a0f074400300800107080026b0af4350036080161b0176a080029c2ec400300800fef00137c8006050b7000100800115080023902e291001431a33800a0080011b08002e702989900a40801091003e20800a080085f0020dc802c585e14005a046ac0001c0815d4500250882d808025e10036988006080413b04223c80422f1598001c08008050dcdd080240801d9f001458802c06faf000361cbcac05fa5e9b5000a20c1c84004658014000060802cb7000a1480142d265c0016080059911b6208024025548003c08000e308001c10a9621000208109d5004984801e080157d2a81e08034080028d007e788080c81ab8022e08000b3021f4c8066538630000a0808a5f000d5c801e0fc30000360d4fac001a0801fe70222e0802a0800059080007102c4a5001c080022d0bbf44808408038210016d48020080169700122c801c0806227017f1c8012,
  0x87543d000090804a02747c004c080037700d4dc804a23de50005208009f7005dcc805a0800293016ba880084a13f80064080002f080043f117b41006008038ff03f3008060a437c0001802e170002a093e28300003c803e02aac0001608006a3002784801e0825c670000a880fe0838fcb00043480de08078e500046080460806d0f00fb0481c4962eb402468e71800022c2043c0042a35e28007208005f301c3ec80381b45ec003a08002e3007dd0802408212b30004088048082cce700034880540800e2f00eaf08140080254301e47080220802be700ca5c80840801d990043bc80540802203034374804a080036d06d5588042439c5400180800a6700267480220806949000f3081460811407000224807e080052fceb0d88120242258003a9a185c003023676c00ae0800a3d002628803c100000708000a380400100420343ec00201cd0cc000420613c003608008ad11cdd882580802a6501159883f2,
  0x801ef700c17080b80800a7b008580802408005f30064c880085b00a80004080762d005ee0803e086d8310000a4802223c820006e08017ff0bd28480b8080686b0005c480b437aacc02724b9578001e08618f10000bc8010081e3b900078c801e0493b0006208013450021ec8096703e40010c08002f5163cf882244a19e000700800083a27b0080542ba418004eb3cc0401500587f4003e0334a0007c0800a85005358808ab7792c006208004ffae9890804043bf900008080664d000c40802a0c6e0c000a0803bc3029bc8802c373d80005a20f834002a080089f00480880760800d2b1977fc800610a58000080802795000e508042080757700037480220bf8c800c80800a630017f8806c2ecfc002e8080577703337081a2044e7400bc155fcc0168075ae4012c4b8e1c002808070c701647c804808002f504404c807a7f84280004,
  0x721ee000240fc7a80114080100300a19080480801d950011608024ba4e0800460800f530011dc804a0801c4f001cb8801009a368002a0bf5a4000c2c07840050181a84014a23e65801d208004493c9534834a6e348000c033ad0000100218a0002a080a855000f3c8068080047f03353c802e080229d0041a0808a4dc6c4004808000df8616cc802a08005bf0a27688048058d58003244c824006a08092bf0001e0800c08765a1000048806e08000ef080043f01fead00420623a8001058d4180012080477d00186c80240801733281754803801c48c00ae080008b030310806a29b2cc0164080266f006d9c80cc0800481019894802e249b40000c6f6ac800742d674000fa9a890c01280801e250016c483a6b15bb001b21c6f54008a5095d8000a08023dd000e4c806e92e7a80022080f0f1005d2480a40805cbf00c3f48066,
  0x803f8b00491c8016080a4570009f0801a0805cc900556480940fd7c400422384100008080127305c180800a3ed624003008015c500f1a4800cc7ec9c00c80805bfd009fac8390080aa810003c4825e7402480078080033b1e3868800c0800427150880802ebfba64003c0800c9510a034802c6aa794002a080451100100080820801c4b00105c8012080092b00aba88078200000d2fb578806208271a300008c80d008198d300051c801e08009e31d99b8800e0e77c400460809401001ce0801e1d7e34002a064890005008006f700a01080d00802c69016b3080bc090ad80154029a9000de080172707107c821e46280800100802e9300e9e880121d985c006820fa7c002e0804d3300d6c8800e080d655000254804601f620001e0804f7b0056c4808408047dd00eacc801e0800061040320804408048550037a8806402bef003140806fb50002f880b803edd800182210e80014,
  0x744270001e38328c000808048ef0442ac80dc045924001a08c738000a0800c891f1484803c092c64000e0cbf50003c080269b000d88802801ccf80008080370104aee88040083e1530000d88014bcf23000be0800bf500759c80780800b15153bf481260800283129f4880863db6bc00940805c0f0008348012081196f001b60806033fd200074087c40f00002881a208014e31b12cc810a08000110800269bbd2610042080c0b500724c801e0b8e2002ca08011fb00137c82b8043d3c003ca4f2cc000c01f3f4002e08172e7000390802a0806d990033cc807a0f4d980028080062f011fe88002058aec000a0823fb1000180809c235398001ea7ed4c002a28dbf8003c090840005a08011d700aefc828893824401680803fe900279c8008080341b00065c801808459c002a023f18006c0800565027340804c0803e770006d880740708400012,
  0x80410900cfb080780800c6d060ca08136acae5c0066080321d00052880b408000a705be00830008066c50120008002080486d00ff64803007765c0024080356f0083248004084333f00006c8098025e2c00520800a7f0240d883a808b932100004880200800ed50a15b880540416c000180800e9b001210802e0800c414eb46c803807aef4001808001f70800425014bb5006a2556c000e608054e90006f4800cd410dc00761c4850004e0802867072714805a2231a0000262ee7c00340809d9f00b22c809287bb70002a0800d2b00673480180213ec00cc08bedad00005c80c007aa1c00520800a81004b908026173fa4004808d37c015c080041941afdc800a08004ff8fa7c880180908b3b0000188008989278001209bfb400280fa35c04408d47ec0072032ab000a80b504000040f376800443da2d003300800a1f01f8d0807008002a502e3b08090,
  0x54680000605b84c001808011d702ab6c801008008ddaaa834811a16fc5001200800a93399f9080120805deb006f3c801404816c002210caa000805e402000040800ce308eab880860ba79c00820800a7b00955880c2605ddc013801f4a4015a28f6e000b40805f330002588138080a9df0001c8804203084c001a080335f001150804e216764003a08003a9af9ec0800808000b32764d0803c0f1ac800884e78780026348c8c002e21ac80018003ca80002605b23402be0800713020e48801e01f12c004e080b33f005320825c09fcf8d000018802608004cf01a29c8010080086902562c808c080026900de5c80220847ea3000120804205351401be63f8e0007e6cdc3400d20f9ec000280800745026bb08054080076d0023b8801e0806dc3006e9480264cd14000160db2c400140803cf701c88c809c0803cd10339dc8012,
  0x80033b06a29c800808023f9016f948066057f880070080399b002e388014043820001e089b1c000a080014b0bceb0800608001b700a80c805c029adc007e08af1d7000070801e08009eb0da04480100804369004b6c8014080166f003fec811e08007db4c5f9082cad7949c02c00778b4000a0802f8300055880960803f3b0045fc80680800a6f0133fc80481d5e74002e0800043080041b043f8100020809c2300216480100802bbd01413c802c0804483001894801e080d37b000158803a080078b1111ec80500800fa100161c80dc1760c400121b3c18002c021680000c08002a11f0b2880f60417bc003a0800c916a3a28805408021dd00fde080c86a74700042080ea2f0002b481320a14bcb0000088004020a60007208008f901a7548050080f859005944813c1b020401b20800c116c628080880806dc1000f90816208010f300141c80620b7f98009008018a70012388004081bb1d0005408006080050302151c819a,
  0x80b0410010a480660800971339b58805c08005bf019c90810c0721f80008080011b00db38803a811b3c00a2080042d00bc70805a08006fb050334800c3e14a401740804cf10017dc80087077ec002e0801343000db0801e0800133208b9c80a2080040700e3d080b60c4d0290000048024080195b005d2c80340805c09000a8c807a0a042000e808067bd000450819e0800443449994802099758c005a08382730000a08004087a6270000a880140800eb70128b080587779c0000202f974000608016eb10c9d080762657f4005c08044ab01bd3c80b20326880036080013d1def8c800808006f70ebc6c800c080067900db64801c0868e4b00012c80960aa370008c03a958005a0816f93000ab48360080064d3f2414827408006530044948026080245f027b50801608019db00defc80ce0800ec30148588010033df8004a01c99c002211ed7000386a46c00028080327505ab108056080a28900115c81c0,
  0x258d000160800f17008b8c805608005110247e8800c08082250030e0800a0e06ac000208199070001788010cf41580054081f5e90000c0802c16d40800160800ceb002274820a489e5800f0080009720b4e8809e08001390d10748082080691701d5388002080e46d00523481de30ce880276bcd324001e0401a000500800a751e0c808036968ec4005aaebce0005e21e52c004a0800db70206f0808808001b109fc0080184faeb0008adaab4c00200800f4302554c800a0cad88006608017090676bc800e01d180002234652400443e79d400840cb56c00120bd6c8001e08002cf3140d48018080b63900074c802811e95c01dc0802543000c4481f20a73b001320810edd00085480580b15ac0026080689f004f1080480218c0026408000c50800293013eb900600801d9f0d3d38801c08004cf01a280800c191298002a08010a50094148030,
  0x801f85001734801804a3f40030d1538c001e08005cb1614f0801e080061f0235a4806e0b1e98001215a3c4000ad77c60003008004a9020700800601e084004e083659b0002b8801208153d1002a6c804a0801a03000ee0801008005654d5f8080a408038e3025b0881d408002570218b0827c0f1468004c0800049080009507c501001e191a0c000608000e3017778802008031270231888058bda4e8002c01f5b0005808008c3004140801208d324005a6c08b801700800f59001c88805e02807402ae1ccf9000241f9f48003a08005d59f867c807a08d5c0004e391d14004c03c27c005a07efd8001808024c500f76880b4086f1090000c082dc460d28006e0310fc0030080008903aea4800c0803383005524802208000fb080028d0337b1002c7d579800a608026dd00794481d60801ec50057e080961d9c74029808080ad00324c8188080048b22bc048012,
  0x80058f004a1480b4080025900b264808a06ce68006497d1c0003e080398300c9d4800a0887281000030809602778c00540801543086c4c803e080116f009a60800a5196cc0002080d6e1000148809c907a50024408045bb011a4880241af1c0002605c944000c0822fbb0002b4801c08314d100060c829a12477001e0847170037a08010a551824c809a080037704df28800c51ed90000e0800859295454807e0a0dff7000008804e080092f05e24c801c155d9c0002080144508cb00803a0800ed53ed654804a08100ab00012880105538180096036d440036080121d009840801408176930005f880041980f000f00800d01687690800e0801e4d12793c80480e0a2c00460800e59002d48806e0cbadc00100803fbf0335f4809e2021c00186080a59d00023c805443e454038e08005fb1aff1084942bd348001e17ade400302cb3f4002a0800101080010d030989002e,
  0x844bb70000a080546a50080076080079f0647348390080cdf70004448056080048b0436c08048090a435000010801c08006ad02acd8802c354220000603d4b4002a0801c130009408094080074b02e9c8800801d5a8000c027650008a080020bda24148010089f085000024804408009490062a4804cb840940434080065b073cb48108080080f2e964c801608002e39fa6c8806608015f70073a4805c080474d0004fc8040080114503606c807208032cb006cf080480811bdf000c00804408020ff005d68800a08016cf009e94805c06b59c00722902b80016080095500a8fc80800800185014abc82820800e9b1c54a8802208085a500222c805a0800301022aa0800602ad1400304b0e94000e0800b57197f78801c29d420000208006a100bcb4807e0800d4f019720800603ea64008a081d49b0007c080ac0821ab50003a880ea0f674401ec080262700e934824e513560015481913800f810c4680042,
  0x8007132260208024080025f2e1b98805a0802ce902d12c803e08027a70555e882860802afb00393c800608006470b4b1080240802947003048801408012b523c9e0801c0800f4d00634880b40f204000200800053050000837266d04c00ca0800a1301ba6880ae0804f2d000504801a08057890004a8804e08533c007008005a70423b4804e080001d237a20806e1abe9400a2073840000a0813fc0050080c2ff005fe480460800db7031c8080740801c3d0057088028080016708005e700bec9004808002a5012b58804e01dd6c000c080521500af44801e08003b900a218800c08036bb0064b0801a080228500076c8030863cfc00345ce7340224080143b00f78480b40ff05c00ae080990d00b738801006eb08007e080067f0340a4801239b418006603cc3c007208001d30655f883a8080006708000d31b6e890074080df850048808096082f1950003d4800a08256b70003c08002cfadd4001608029c3001fb080300800fa700e9d08008,
  0x800abd03bab0819e081caff000094801c08002590d1e44800808009254903048052080850d000288806c080006708000b5232ad100c208061550019c4817a0c34580142080076d145e6c80062b4508006c080201d116e508074040d98001808003b900405880360406c400160848d670002408038080069d11ebd0810c080042700781880480836e5f0004388026155e24002e0bcd00001236b874003cc2b4f40008080061f06b47c81d408123cb0003a4858233fff801aa048b4400120af8b000640ad568005c08fd4f50000108010080099b003b10803c27e4a8001808000ef6468a880300853f8002a08014a10d8a5c801837c61400600800af301cefc8092080487900032080360519ec000617ab38000408007550181e0803c0c98b800240800bcb2f30a0800c027c780042084bc4000c0801807001644805cc97844001c080570500e1b480201ed634008e,
  0x8001bb12ffb4809e08013df08f21081ce01cfe400060800a39124508800c080025909c7d0802e0800e27038b8c800c08734bd00003c801e08005f3030de08054080187d0023e8806002b818001e080cde7000fb480320885c4500002880460800be90013ec8020d639c40034080ecc30002ac807801e3b401160d5428011e080109d02c96480ce08383f3000470802475dd4800460800dcd4e3e648012ca3a58005c080009d096140801c080147102575886500235a8004210fe64001e01c408001c061d10001e01d0dc00420aa0d0006008042dd023730808c0351880040092ba37000018801a21eecc007c2c28b4002408892850000b480022c8a60002a958a0c004c1c52dc0018080069d099024800e8b29680018054b680030c9c548004603f1ec00627fc14800340809c110005a080b645530c03168b5d6800bc,
  0x8e397b0000248074081480f00215c808e3dd38800c6080045d01011c808c08068b1000c1c80160907c800242bd970005408c509f000048803c08001a512abf080061eb5740018321894001208000e30aee7080200824f5f000430807e081e5bd0000a482b217f090004c14ad3800540800dbd4cd070803c53e548007e080158f02265c8102080064d00da5881a6083057d0000c4804c0800443178af4802013873c001c0d1a24000870a80400060820c710004a080125fb1ec00c4080067f01a30480020811a13004d3082380894000086080062f004a8c8096080c011003d78801c429ff000500800517005c308040080b07d000210801408d9e8002e08004cd1b48248012030648008608005db07225c82826d971801260b47dc025e06bfb000180800e3502018080880800fd9013950807808005c900498080180800aa907bb7080240800cb3318ee880062173d40018,
  0xa9f13000605c6c3000f495d8b8041408340330000c082dc08032b7000888801a4e5174003c08001af00edbc80dc1d5e0c0066080033d00dba88056080275f003ab48016080220f039a808020191d4000820802ae30261e480200804b1f0043fc8040c1422c0018034af40002798ce80060080160f00264880660bb386f00000480420a49180042080872b008dc4809c08000ef02d35c8028080020b09ad1c80200805d1700032c802a0733d8006c10000b53d06c0800601f5c4006014110400127853500010085e237000030811408044ad0426d880500800a3106a3b8818c0800de55b6fd083b41fa128000608019c7012a4c8024073834005208bd10000608023450007a4800c0800043078474804a081ac15000098800a0804273002514800e07a8a8000c081c08b0007d080d20800f7f00e77c8016083240d000360808c0801a05068ba880a218d4fc00d615f5880006,
  0x800fd32d5b04804602b188003c0800257a6716080182a24f0002c735718002802347800480800b5100a7588026082cc4100005c802a0328e80082080044f02e0a4809e121fb8004608199390006b480ea01a208028a08409270003dc802e08002692ef2a881aa08192a70004d4801e02d2e8008008003f107e5488016080261503522c806e0800ffd25e07080460801147009a2c81be080b7f5001ec8806c157c70001808024670031a080643e2ae800bc08005e700e42081420eed4c001e0800ae5129de08006080dd9b0003e4805008194e30007fc80b40800b991c09fc804c08031c300168c8068086f9bf00003480780e94ac0052cc37b00152080193309db1c802201d4d8001408009f500218080341c6338001408001a30104b0801c2d5598005a149a3c0012080468d0041a080020801da500113c80880e904c000e0e4fb0002e080135d00aa1c8024bc83bc00fe,
  0x80580f000700805e080e63f0004a480ba08012470ffdb081b229bfcc018020a8a4003402840400600808f71005d84803622e70800300801c8b009378801e62f22c003c1fed14014c0800617010064807c0fee8c016408029e900567480120813b0b000818806047265800160800115080017b01a70d006208000e50148b8800c02d280002208002c5c0b0f480322efe380028052c9801e609c054002c0800233234a0c80ae133748002a080253100832c802a08de3610000208124713088041408022bd0050d0810831d8e00008080398b001bd0809450f1d80038191858003c25304000100800b9b012a2080680806c6501ad508030b4c4d000100805cd10067508002080bfdd00035c802a0802135029b78806c0803f8b0082a080280801bd7003b108020039910004208179b900032c801001e5340080080036d03b2c4800c06b44402b208002f5080064100a1b10006,
  0x8020c30015e4804e0821fe900144080a8084d50010427ae98001e0803119005c6c803c08342e90000dc805a08009c700988080540b8c4801363296f4003c081aa2f00033c802c08002e75be4e4800608063170046d08010970b30000c4235b80038080006b15f4e8806604559c005e7fa0a000bc08063c5000388801e0d34ec00101748340084082fe5b00030c802c7b2b9c002208227a7000af8803e08020ff0074a48040080637d0150848068081ace10009d4806608039af003a70810608009fd0295ec81340800edb006acc81cc61a10c011a046ef0004e080170902c1b480142e8e5c000c07a534003408005bf01a12481e8080087102bc34824610003fb005b3080582ff34000385291b00016080003d0800137069b050002080106910a7a0802a03d71400ae142b50007c07f368000229ab8c00060800a610a52f8807008002572bb91881b8c27fe8000c,
  0x301a4001a0809af3009c68838e080023367b984803642df20003001b540008c08029ab0020c8806a082065d000864817c1dee7c00880801bbf002d6c80240325140002d74580001250977c002208012fd016a8881ee098ad400960802605004990807008005c9006810806c35d0780048080085f00bb08800e08001bb008554800a0a6c6800860810111000bbc80242bd654003a033ed00140081337900011081200801273064af0832a0800ed100427c80cc0839e230006c480a808132c003a08011c54664a0804a08003d100eb1c804009e544000608033d3030240801808000470a4250805008002a14cb3b081300f8af001f208000253046d480360800251cd3740801e080089f00ad9480120205e000260c95a400303531d4003631851800162a29dc006e080cf7d000ec0807603f6fc03e60800bf50025588004233580002649d8dc00ac,
  0x800815002360804c7e433800260f697400340807ba900045c80120428d0003008000b3058e308020080030105eff0801640ea2c006c096221100000c81f2080981500034881ca080041900523c825008041ab016a948026082824f0008c88172020ebc001a2763100046080570b000d748092062020009a1d721c003208058b500afa880423ddbb40016bf512801f20805f270006cc8068080034700d85c80244effac001c165cb400200807a0f00042480180806c5b000d9c800412a5240042086c58008c0805d9500463082cea63b0c01d60803ca70033f880a866d618000a0810975001a7c803e0801eef1793a8803c08017f3000fd080520800ce300e55c80300804ec102ccac801208000df08002650a97b9009e0802d8900b114803c11a76c000a0fd500001e04f29c00d208000c708001cd038fa1003208003e50469dc809004d6e4009c08001b700860c800a2e755000ba,
  0x80022d0621388070080e2ff000408801a08008bf08a454802208002930140d080420993fcd00000c8018073bfc005c08000e5042f44804208022a30444808034081604f000d08823608010bb0016fc801011c2bc007404fc5400cc0800f43007f3c8064080184305bbfc85b40a37740010187284000803f6bc000a04762800725c6ab40002099990f0000108006080bf39001b1c8066b250380010043c6800180826c93000c788002027e2c00ba2186300040080276b00501080420800617013ac4804e12c6300018080001d08000532283c1001a2bb55c000608000fb08006c501e10100103cb9a001220a6c8401420801e4d0aedc880aa482764001008007cf450b04800e085088012408020b90563408018080001f1076708074094738031c060db0000804d96000240af842d00000881da085b6af00003480a2080050b011da080ca0811ce3003c5480266d72c00030,
  0x91cd802fa03b35c000a1510500038082a4a3000140807c08000e3022f988018080021d14146880140f757000407c20f000120ec9dc00621c481800b8121848002008011ab001f5880760800fa1010c4480ba0800eb70256c88272021c2c0018bc992400fa2143b000b6060fa400160800bf5008b088002059f54008803294c00364dd5b800180800b9b00a8d880aa03151c008e080008308003d1077269008c2a6f2000ea080022302b67c806a060d38022a474de401b6052c78001c0801a2d016800800e080042700dd5c801c03c774008a0800649232f0880bc0800061cf51a081f601f5cc002a08009a32e8de0800c0994fe900001880241a928000020b71f4015408052ab00051c808a080015b42c0c0800c8b11480098085cd2f00006880120f50fc00460767e8007408019fd007ea0800c,
]

theorem S0 : RSFrame.seg 52999664000000 52999664998112 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004410555550004415154515414515510510555451515555114555450455551554515554511514555555555155555555455555415555555455455555555554514554515555555555555555555555455455555455555555555515554555555415555555555555555555455555551555555555555455555555551555555555555555555551515551555555555555515555555555555555555551455555555555555555555555555555555555555551555455555555555555555555415555555555555551555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999663991808 0x0 D0 7545 = true := by decide +kernel

theorem F : RSFrame.finOK 52999664000000 52999665000000 52999664998112 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004410555550004415154515414515510510555451515555114555450455551554515554511514555555555155555555455555415555555455455555555554514554515555555555555555555555455455555455555555555515554555555415555555555555555555455555551555555555555455555555551555555555555555555551515551555555555555515555555555555555555551455555555555555555555555555555555555555551555455555555555555555555415555555555555551555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999664 * 1000000 ≤ n → n < 52999665 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999664000000 52999663991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999664 <= b) (hhi : b < 52999665) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999664 52999665 RSData.cov b hb hlo hhi
