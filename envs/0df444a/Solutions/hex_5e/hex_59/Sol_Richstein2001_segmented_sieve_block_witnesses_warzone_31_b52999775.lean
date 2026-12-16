-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999775
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:49.918954+00:00
-- url     : https://prove2.me/submissions/5639f3bb-fc09-45fa-a236-7e124d259c51

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999775. Every even n in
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
  0x80fa6d00202080960f74bc001608008e90fee98801e080349704a4fc806208405bb000238800a0800935d54fa4805a080152b000d808006356f7c0012080b80f00abf0812c03ccd8000c080187f002160804408003ad01fa38862e0801381025674801a08042e3003598821a0801115001efc80841d77d4000808beb0700004c807e080032911cc808018080a943006d30804208001b100a1b48006081209b00014080480c3610000a0f4884002008006830122cc80129a67c800827af8a40042033c90004a08070ff0074b48006020fb000342d6e28006608a6fa300002480240821d670002f4802a08010690e0c40800e2f41dc0030080017b0190cc800a03cb10004e080008b4aaf9c8012080188f1b1b30802a080195104a22c80120824709000288807a2d2864003c08020770936d4801e030250005a08fdd0f00001480b808021dd003e048012080043f03f1688008080007108003cb07b4a9002a08008e92901149616,
  0x800b892dec44806001cccc009a5deda8002c085eecd0000b0808e3fc4bc012608002c50487c8805c08008712b7e1080f4080492b00fc4880bc08001fdbc3750812a15660c051808009c709da3c802806ceac00620802975009728807e08018c70009f4803408005f3619554803008010b10b45f480420801c1919b99080b40d15c80090080b53f00bc58800e29aebc007e0800527359db0802a080018d09905c800408042f10307bc804e080091d0020e880f2103804003c08044ab004fdc802216a6b80002080002f08001396ef1f5005a080026b00f320809a0790bc0036080077902c1c080c29a4744001e263600004e083152500006480d2080005308007b5037b410648046f10000405a468001a19b674001611c80800f20815a1f000124804c080685700125480024df8780048af9d98006a0cdf5c00f21006631003700800a0803d2d000b7c800c080049d21caa48012080170f003cf08008,
  0x8001b70fde34816e440b8805640800511002f80811803fed000900802db3028dd0806c08001c903aab8801a0800b4767c4a48004125a6c002a08011fb000f18802612a9fc0016080b1f5000270801e457a94004e07d0e8005001deb8003005ad48000ac4a25c000c76403400b008063d901018c804850201c0012590b880088080017f080019105a4090026080a9eb000cdc80b4080590300262c81b0063a3c078a0801bd101800080060806dcd000654800c0d446c001e020820002433fe5800060800f0b024e04800e1d7c50008e233ebc00180801f1b00b76c80360800c5f1a959880060e48640018025c14006e08888d100002080241047e8009a4321ec005414682c0044ae9fac001c08008ef2c046c801a299008003c4f5af0000608001370513c48078d6793c001c0802405114264803608006112b32f0801a,
  0x80004f080007170bf1501c6080959b0029e880360bd0b400920801eef0016b8804808b004b000028803a088ccbf00005482c6080468100c248807008001c100fe88814c4a5cd00024906d5800b8080277702e818808c0ea200002403477800b8081a0a10006a8801208000970d5f0c803c02484c0158081719500016c809c08050e30237bc80048ba6ac00060800c2503b5b08014080552b00368880940815d4900042080aa03220c0034080004908000a77e3c5500f29e7a4002aa0e0f7c003c3321e40030093b1c0006115848002a0804739003e94804e05ad6800140800679007a5080b813da0000f8080191b005ff080040801025144e28803808000a72d11f8803404b6f0001210e30c002a0817b910001f8802601c9e4003a2f6628002c080159b0025a0800a0808a4f006f9c803208030cb00ae2880160800277022bcc80540870fc0020080050b00b05480e40acdec0114,
  0xbe34a400049941f400061d5e7800140f5ec0004208004070351bc803c462a4c00e20800047080006ddcb18104be08035510560fc801c0800c5b56fafc815001ff440434bc347400420800955001cc0802208296b1000144800e08e7d69000020800c080230b027da880180ab08800180810d0f003328802e1077e4003c08021b301fcec80441d875c004608001c10e868080120800101012d2c800c08242b300024c801a0802335001a308036087e5ed000044801020502c004a080510700c7d08016080039764ab1480ae379728039224130c003008008f504fa7480360837f850002788010060108002008006df003f28817a080f827003764826a295df00046032b8c00f608052190065e881040ffe500094080099b001c38805608001eb20ac2c8052080019102032880480800eb706ade8803c020070005c01d4c8001e0803bd1009ea4803a0e3b08003e6801a4003c,
  0x80083f20e34c80a8080660101ab34801e2e9f5800be47bcd402180808207005aec8040272ea40104080821500f1fc83e8150624006808033f10100648060080417701f69c80540809c01003884801e08006a30588b0808a0801f7b000f8c800408002a100ffe480304208f4005a0800fa712ca8080022a340c0046a919700074087208003c080028d04a830802208001510affd480183f567c001a0800853007b28802208013ed0dab44800e9706e800be083a4630004448092080782b0027e880c008010fd00b4c8801604401c001e080032b004e00801408000ad1d8888800c08035710094408036024cc40136396a3802dc08000351909b083a405721801aa34e7dc00224ce510000608080db00375c804208001af025140801208002f501607480320800557002a8880ca04a91c004e04aec800980800fd100185880120802029003e74805801ad9c000208138950001008042,
  0x27cc800dc0809ba10070b08012080c68500083480680e8214008a08b28e9000098801610671c000e08003fb099440802808143c3000390803e12346400b43ab04c0004088620f000024800e0801edd0043b8809a0802ff5001b54800208005bfa61e70806ccb1518015a08092a100b51480c8081f2350000ac846e0800ac128e33880fa0801aa700b18480505b108c0066082063b000268800a05f46c001e3feda800780cb8c80038080010d08001151ddb99000a080065501dfc480260e8d38002802068800fc080120d008e80804a081490f0015c4822c205224001821e46c002428a9c40036080096b03c030804e27534c0110081cd1b000f4c80043113f4005097e16c002adb49a8000c10fc60001606b43c001a86fd800112080a061001ecc80780c012c000e0816d710008f08016080009517271c812c28fdac008432c0f40008,
  0x8003734981f882840800fa301a0f0805408010b11893e8800a2100b4001808023d5001884809e081178003c08001c9089ad080125eb8a400a00973a4900000c8018a1bf74003e08004fd0548e0832a06edec007e1559f0001c080ac15000948801e0819def000d2c80660800061080008902f0d1006608041bd000534804248714000183688b000320802d61018acc808235f3e8000608031430056ac803c15bf64013a2c8b5001380801e89000940806a03ebd4002a08003fb0a648880560802c410061cc806a01fe1800060800d69081204805c080492b0026ec806a08003a1022c80824e0802fdd0004f4816c08001bb01457482d20c252800220802e33014d5480602b58dc000e083bac70004288006082d80b00041c8022080486d025a28803e08c42770000148076081a7d10001b0808c081221100014880ac080004f08001073593a10026091d24005e08005db00ec288120d0a77800480800bc3204ca88140,
  0x8003e51102bc800c27c81c0018126564000e08010c108ee3880700800595003e2880b00814cf5001fb8801c0819cc3001650801e22959c00328bf9d0001e0801253006ee48048080016701214c801c031a6400480800c83002f1c801e0800b1b091140810805c790006e080058f095c14805a099125b00002080120c194c7000004803008006cdaffbf4804804b7fc0088067224001a0823ffb000aa8809a141f9c03d808026f50092dc82d6080499701cc08800c6482a0003e11005400fa080048b00495080600801fe7075e10806e40262c0066859dc8005208026c30086348044c24a3400120801087482b48801eb0ff14001e08035d5017900806a0defb4007e080027700be50800201f78c0058080517900099c8012080067901870880380891c8002e08001f349bb648014080032b29426c8066080526100a74880c0080386500a318806a080090508f3f480b60815edb002c6881c0,
  0x86be3900019082c4080055109c208818c080011b062f508060080031302aad0808208012cd00146480720809c2b000cd8804e08001cf02bbb48098080a6030012f4804c08010e700e93480540807b1d0154bc801208002b30dab08801408001f30099108012080110541d4e48016080046312a50080d23effdc001408089d10084c4805208002a5005fd0801a080397d0006a4802a5df538030a0801ac9025cec8536176738005a0a10d40004076fec003608039a1000a2080300800061122a00801479443800182bed5800f40417c00002050884001ca7eddc000e08002a5091d08803003e0a8001c08025ab000810809808014a1010ea0800a083e42b00003c800e01ead0008808182330001e0800c0ecb380014081240900056080585113500066c1b9cc00d408e22cb00005c800a0805bf301e1f8803808003d701cb8881ce126c4c017e05f9a0048e05819c0186080065501ad388016,
  0x3ee680062080095501835c80cc978dac00480801eef00497c80ee13a25000321e93ac001208003ad00a7a8804008002bd115db8806c0c98d0003c159738005c3e7aa000280c96f001ac13aa5800a80800b57053818836a080c8810052a481ee0e7e38002e080120d0032048036080277305475080a2677c94009608000c50164408008305e900060080f6ad004c7080360e080c00040800d3d002eec801a08037f107bd4880040dfec0002a0813f6d000324818c5c342400082e7c5400220800053074700803e0800503005b9c8012b05ba0002e1d5bfc0032027c20000c5672c8005a081cab700076c800a08000254fac40c01e0faadc022a080314b0128f0801e08049df00658c8024080064909685c8012082fb8d000278806a08006530025d4807220df3001ce08308f50000b4803c035124004808365890004bc8012080c2e3001c98808c,
  0x8254d70002dc803c03d77c005a096b880044080061f0194b08054093a71f000038801208b5d3f00002c808811403c00140d50f4014a089a5c1000038800412abf0001408058b500245883ea1257bc005e0800c0b1c73b8801a07f8a4005808068ef0011c48012080003b080028308e711004a10386402520830d57000148801009466a50000188014080275f003230801008001a302fdf080200804df900a390800a079d3400c680d090000203cd94001008013f301407c801e08127b70034b0802a08005ab003d2c800c08003552b4f64804233a3800014076e88002a24052c007008006f7003dbc81563fae180090604b480018099a119000018803c08010bb00b1f0802603adcc030604dd68031c0800c73007620803c027c18000884ffb8000c24ab8000300800199199d60800a0211d4005c0803a51004844809408002830147cc80de0800097024db0803c,
  0x806c6700086480b6080b9ad0011f88130315eb803c6080568300f47482d00806209002cc48012083b4eb000138801e022eb4008640c6f0007801eca0003c0800ce51d68a880a006dff800201598780090089e2d500009880100801ce102ecf880740800d6905dd40804608001250413ac80122551b0003e0800b99054fec800c082be050002ec8006080597b021950806a1686b400380830cc50000648048030dc4002e08000ef00ffc0803e0247ac00ea0a7254900001081fe0807b8b004c0c80b20679b000260806415000f14801204972000100800823047280801a08015171ff7fc8106080127900144080380a323790000108046080029509b0c48048080fa13004ca4804e0394f8022a080009502551482ce08196550001688206080004f08000670b77cd00061b1810003a080e1f7005e8c80780800083041db4801208012230252d8801408002772c1460807c05da380060b67ee800540800025111600804e,
  0x26e1a8003408008291c6290800c0800199016c08803c080009507674080bc5086d800220936025000024802441a564000e0336a0007e528eec011208000e301f80080180801aad0012f0805008103db002050800608007b501509480300800edb01bb54800a0803ab700945080740800f6b0032988046080045500ef9480320ccfc800100800cbb00a9f880d803130800681d5c58014a1f2f8c052e08010390089f8810e0807d3f00ab7c802a084653100008880581082b8003c024810001208028030703bc80428a8da8003008008f500dde880960801ff3006fb4800c0801607003234807408574d3000064802a08075770061e8800c080157f0185f0804008018d103699080140800bdd5125d8803402fd0000367ddc6c006c08076550078cc8030aa5dac004e080003bc792c0800e081bec00280a8ef400380928533000034800a080025f7efd508060080020b008c10806008007b5002850804e,
  0x41bc001b4259608002677c6d4002a08aef8001c08000f10f9f008048138f300026080cf19001c6c804c0800c951376c4801a549db800b208017cb0535bc80201c0ad4002a080002908000fb508ee100580800b5d010ef08048080014ba9f26080600800e3b001aa0800608714400ce1131b8031608013d50ecd9c837a78c14800b208015051cbd2c801e0800905009978805c51e8c0001c53b818006e08016090018ac80720809257000608800c080220901c510801008121730002d080f0080032b007cb08018067e000014080024b08005db008559003a08028d505775c80bc08047dd001f5480043396b400627038e000060220f40042080dd7d004ed0805e06074400140800115080016f00d48d00c4080055d00d68c8164080465d00044c856e18000078e9680809608000e50113dc8002099c35b00001080f008005e7192250802a130f1c0030115e4c001605637000067e129c0026,
  0x1dff9401fa1214200262081439f000b7c804a093298009a080079da90d34807208001f3026970802403dcf80006080df01000a5c8038b334f400461cec60006e080830b011c7480540fbb7c0036082ee1d0001108154082dbe100019880c8031fb800640574b000fc08004c70055c8807208005175fd4ec801431c7b4002873cf5c00aa573a18004292845c01cc0bd63c02de306e300036080a72d0032bc8028770f1c001e0800a93010c088048080003b0ac5a8804a04f184003c6a0204006c6144f4004e08022310017488030080183b000f6880820800527842e8c802a08009d9006270806cac7b6800240800a81001710805008003a101a390807c08008f90701588254080123703323081a2297aec001e0832c8300033080320800097034f54802a0800829004558808a121cdc007808005152b25d481fc3e394c007a3416680174,
  0x3e884000640c8e800b808052bb004f98800247cdac007c080110b00107480920817f350001e882701e4658000c0800985001db0804660c2dc0018080279d00105c80121aed100014080b32d0001a8800c149bd0003a045654008a08003718d844880180803ee7002ec880b039ba9801de080546b00c11484080800d01075b3480320866c80058385cf8001408001a5014ab0802e08095f9006c3c802413617c004e027b10001409720800840bf720002202d174009e08028ed00fb6080ac01d2c8009c3c9ab00036094a8f900000c803883dca4002a75f1600064042ee8001484fa90000c080179f1616c8802e08f4e2900003c801408002d7008a34802a082422d000200801204ad4400720800a7f00b45880300800e1748561880ca09a23c021808089ff007274800a5a5dc000c2088ce9100001c80ea025d08006a,
  0x966d840088a0baa4000864ad7c00240b88397000004802203a1d000063041040006080226710dda880360833d0300024c80140513f4000430ee7400540c840c00420804a5d001890808c0287c800161a37cc009808c41ef00002c8028080561500057c8038080031302be5c80e8087f8610000b481020800c9500172885409d66f8025e08016690037748056050ba0001008003fd0dea808018093150004a080151f00166480180803fad00297480280c642c001e203d000060080099b0c2640800210000e522edf4803c080163d003fac8036080015d34d228802408a2397000050802a592a1400420805d1300095880060af0ac00044d7c3c007a0817819000b9080040f13f801320800bfb87e22c8026080146b02f7988006080d099000c748012043888037608006cd0cbe5c823018a544002410c45c0018080045500739c8042080038b00ce00804e,
  0x801feb002a5480423255480020080de4100287880d61a54c400cc0b1c0c00fe08111470002d8800a035a540012080af09000690804a0802e2509cd94801e0de020006a080236b01c9bc800e41e13000420800125080014b08e775006c0d7f840040080d76b002e44838c0804a4101d9d48084080037704765c8328946e84009814317c004623e6f8000c0804d0f00cc90803c4177f8005002061800f608006830eb58c803616dc20001c0342480098080006b071ca8803c080280d0028c0800a46bf840006080051103af20806c080a4d100db488002080510d022934808e0800acf004158804208032e9080544800208001d3008a208054336a7800400b8d28001a0844e4026a08fc0b50000108294080100f01208882a608035ef039904801c231ce4005a071a900006080321700c7a48018080016105352c8038084ab67000134802808007d3ae116481400d41a4003c,
  0x80122b0a4d4480540801aff0023bc801e046da800722f26f40034045eac006c12e484020403a7c404860803e810007e080c0085131d00006080500800097080024b03c1010006080148d0164a48048080a931000b0c803a081f5d30000f08020080010f0826d0802a0b7c357000004800a0302b800c862dfe80012032054004c0801cc91d3cf4806008001c12dab6c801a0a9c18003c25571000400800b6f006330801201f074006c080006519161c800202e2d000122aa01c004e0e75f000060876ac001e080f859000538804008000fb012a08814608f54c002408019cf01205c800a0818629001c2080d211b494011608002dd00a010854008072770029308132160b94004008000530fcc0c805c08040f900c60480280806c650198e4803c080028708003f500d285003c127af400060806943002f58804a0800d0300a4b48042080025f08006fd007b71003408c48ad00001880060809a8b00282c8018,
  0x80010103a7d08002051f04001c687e1c002c01e16c008449aa4c00540b6024002a080115f00426881266c1e7c08ee080008b080009d644ab100fa92b404001e391d40002033a580000a080041b04089c8012080b30300b568800c0837f07000210800206a09c00280806ee300f7a480080be0447000004806612fa00000a8a55ec00180800503823f2c807a08015290068d8806c4b2330000c28f898000417cdf000060809343002544805c080636d000bb4801c0812f130001a480ae080095520791880180804c2d037968808608002332cd82c81f208002ab56bf5883460801981010e548104081da950003f4804002e17c00380854359000304806008005930176bc80ee089c2bd000048800cdbefa000180822477000090803e080b96300547480400800ed54540bc80ba0dbd800066087893500006c801a08001191f95808040080037708940080120800017080016f835555002617cef0002a,
  0x804a0300374480900800b511eca2c80e60800d2d0077508132080183700e6748282080346d00084881f2027f3400de712a7800d20eda9400b20da880002ca560e8000c3699b000360802c2f000bfc8024080058f005dc480820809f050011e880720ce97c000e08021e513d2e8805208002830134648072080035500ab30804808000a301f2c0803008004a9007aa0804a0b79bb3000004804603c540002a08004cd026f9480120800a63011ad8801ecfc35400120806c9b000438803008037df04e8888084c87a800630080010d0b06a080260803865000b24800c080044908005d1003545006c2de66c00be5e6b48013e5d7f14000c142b6c00080800199080026903785d002a0784d0009619e5bc00520807d330167a0801a0372bc001e096cd0000a081e8d50000b4800e08001bb1c3c00804e066b140052080ce2f0087c080b40803775030af880140805cd700119080301389700010,
  0x80008906eb5c8068593744002e080006b1b322880920b25ac00a008043f101665c832cb9cdac0070080024105f9dc801a0800c0700a118800a08002a11ce864805a0397b0005c2054a8018619fb4c00dc0800a8114f5d48006093115b000018807eb39d84003c05e2fc0014044ef4000a931158000e08004d5014edc807804493c002a080401b0023c8800c147280002a18970c0006080010f01e460804e79378400e2258fc0013406e3080274080016706b2b0822e4763f4003c19d34c003e08013190033e0803a0819f2500231c80560801d99001000810c08cf6ad00004880c0082ee610000a8800e083407f00067480640801039013d6480420809215000300804469d2e8013808005cf0091e880220804c57012bdc807840b2c4000e08004c117d9f8806c08000fb080011900f4610022080016700ae84803218e2b800060800aa90058ac803c4012e4001c,
  0x665580048b55df800565332f401aa081f9a300143880300ac67800d01e2f58001e0801079058c14810425574c0004231f9c006e08035a1001a80810c0803dcf00049882d00d7fe8005c0800ae5052d30805e0a2355900000c800e0817879000808806a09e6be100000c813208000df035a00815e080051701d42c80420800e3b00104080820b7c3c002ad33068002608000f10125fc80460804fcf01b3f0803208003770114f480360800a132890408024430648009a08004c73fb9dc80e00cd2adb0000048376cad14801a0080036d155f68805804708800020807939003674800c080552b000554803c01aa5c000608000970ec858801e081e79700190c80220800ac100f7c88060080c88f007458809808034bb0542188064487dd0001e164cac005a08316750005a08054080100f4ecc48800e01b8440024080025902c8f480b43452a4018408000ad080017f0a901500d806c33c0060,
  0x88b69700011c80c02b94a4011a08005b300f620800670505c00220804e7901f9b08012084a8c90000b48018081f7db000e04801a1d0c6800d0085c2c10001388038a143f8009005103806f60f9a9c00040851b3300015c804208070e5000960804a02181400040801df9021d14801a0a15d0001c70dce80048080bd710081488018057348000204c5f400220800359008790809c8cdb88003c03cd2000502a92c000120801bbf00241c80100800337039eac801e0207c00036279c9c001a0800bcf0cfe60800a080431f002b2c804408002a1083f1483de064fe80048080074f0119c8805e080082104e0e4805a0d8e5800725391cc006608299170000d8807835dc1800308304d800020819783000094801e08013490094188046022e2400c60802383002130800c0362e8006006b238003205e13c0090b4a084002e,
  0x6170dc000208049e50014c8807608004ff19b42c800c13ddb400fe08d908700006880ae082a7ff000aac81ba0872e77000078803c0804bbf01c2f0802a080025f01e8f4827c0800b574ff88482cc382694000608051470083e0801c0fdc68002408000710245a080b008040db000dc080164e6ffc009e08018eb0a2e18803a08008c30163a4801a080876b000d10802e080038b003ffc802c080faab0000f480043a41e4000c10d04c0008112a0c00161f716000ae2f9c7c004a080050913a2f080480e25e000ea05749c00ba080094d0311c88028080027703847880f808002958569d8802e08a7a402f6853bb001421660740018649644005008acec005a080d141002548802a59f6b4027a01cb0000f606e3ac0030026a3c003614abe8002608006df13e50c802a0800a9fb1f12880ac08877e100003080262ff0a40058080013308f8a48080,
  0x8a70c00100810f3700066c8054080221b0064d480542365140062b021380040080063d1736288024080030120b5c080140804db3000848806c08362ff000440800c0469d8003c08026c903fbb0800c0805dd300605880120800d0100ddcc80360800593003c3882d008004c1028678809c0803103002d5083d808002931d3200822227ebc40004080094f0064ec801aa34a80000c10e9c8001c080005904029080540801b41002928803c080001f410a90802408002bd02bae8801201c4ac00423bdf6000ba0803b9b001194803608004630687c0801e657a4400061724880012080009503a04480060800fd30fc1c8801a08031450020bc802a0801381079640805207d7840008080af9f00352c80103e69ac002a0809deb00e628801208000b3080022d025945001a4a14c0008808072d7013bf0812c08000ef08002cf0547690062059b0c0066080018501d3a880041c014000127e882c001e048a200042,
  0x158f8400a0021d7400c205e658006408003d708004250093c1002c080df6700033880765a44ac000c4597d4001e21f528002408001850382e0800608092e70005ac80120800c61004110807a080033b00d2f4804e080074f00472080ba01d13400f40800c7704f1f4841036a37c01b6080416b0591c8816c0804f63000ae0803c08058d5004cc8804a76a8e4000a1803c0001a0815799002a14804e080676f00089080661d5f1c002207c3e0000e08000a7080044904d265001611269800560d8194006677e3a000d0080004f080031d03b1010030080153d00ace0803805ab50002808004ff0208e080140207b800f0080a85f006b78829e082e95b0000cc827c080acf700b1e483d2080011b049800801a2b29440006035840000c08004451fef8880122c7bbc00540865cc001c081370f0001448008105a54000c457594001e328640000a0800a570e286c8038,
  0x80032b03b14c80c008022db00190480406b613c00180a398c00960805a01006048802a080504500041480240b886c001808005a70032f480180a263c003208006d90fbe88803c0e666000100ba480004e1540ec0062080145908eee0809a0802e330011dc80780800d0103d6ec813e080025f080028101c3810206b41504013686f5380062080122b001b2c81d80376a4009806055c0064080549d0009fc80ec05591c002408062d70004fc81300800d1f400eb4801a080219501c14880540800f2522bec08028080a423008970801e0801f9700393c8032022df000f4080d06900319880140801c811780c081841143d800442b3ab00016080001d1aeb54803608434800301c8408005c715400001c4baf6805e408002b30af0008034080f2b3001bd8803e0800599003c4c802e08006d30021c08026084bc5b00010c800a080133702ece0802a0800101080018d02916d00b6796060002a,
  0x8119e10003bc801040c044001a09e2000036379b7c00720204d0004608017f500d29c8032102a40001e0d5cf400600800cfb00e20c803008005bf0b8f848060080bfad000e8c804217f12000400800c3104f320801e01a2ec01140818e9b0008f48072034e78002a0806f3d003084805c080070901f274801e7e3cd00030080023b03b15080180c0380002486c068003008031b10326a880c0082223d000a2880b80801237099d98810a524c5c001e0800d1f0023788012d11cf4000402ca3c007a02a2c80060080e52100629884ce174ecc0004b54a84001a79e460005246b8ac00780802ba9003ccc80f20811767003b48816227706400160802773022218800229423c00100a4dbc700000c802446b624006c0800a85037af480240830af9000054803c08ac26700002480a40a8e5400e2080624b00bad8801e16b99c002c,
  0x8127010021b4808c025ad400580279840014081b0e3000104803a3d056000680800955004270804c2cb6c801fa08061cd00b8f4802803776400c2732a90006a0f0264000e377ec0004c09fb580032572c6c000a3ad7900006080247d034134801402263c005808022870116dc829a05f418011c08006411dc62080662d7634007c080016108005db00dd1d004a080220910403880a001ad4800e602aac400b408003fd044b64802a031240004696198c000e08045e30108288018053068009c05eb10000a0ad67c00060800745a28af0805c119a28000a75a4c400d208011ab0e4120806c0253c800de08078d901448480d2043b7800620800925d485dc802271e1a0008c081eeef000d7880a01865e800f0080013918ef58827c3ce5b0024c5ee28800de030d2c000e0a24c00036,
  0x405ec0009408010f11c057880180865c800200801421001148802808006bb007cc880060813e400182b206c002c08001510415c480c00802a5f0044d48028080b647000b04809e080147500210880420800c7720670483dc080014b081744802a080637100487880560801867006964800408000e308001c90de2350068030acc003caab73c00780800737002c14804cc08574006c09017400aa0801319031018812c0807dcb005260822808004fd00637080a606327c0002080160f000e80801008097a5006de080180e181000c6080023307029c800c83ca2400300808db500021c801802d054001a0553e8002a051f4c002a0804b770009a08006227c0c00e43cc68c04bc08008270025e4812608030c702813880220837e050002648006029c28002608166af000b74801c34bf84002a080073701bde0806008037a30008a0800608020e3036f54803608107db0001f8803c08005510642f08036,
  0x81b14b0001b0800c08e3bab00007880620822a05000c2c8006a730380078bf4c88003a08074b10006b4800608002870e73a8808c68bd6000240800f29092948802e08002a504fd94800208013ff002e5880d8080c4bb0062d8801652a27400020802089006d2880422bd65c00ac01a5a4002a0801c55003d08814640302402d00c497c7000004815a0800665550d288236024bbc00de0801237021ce080480804e95003e50802219028400060802bcd0009c080c6433ecc0146138ce800180ab67b900000880121b4b940004081674100126c801a0882511000028801c08006b91fef608048a49610006e0800f31001964800a0a19a0003e291434000a08a2d310000308042106ca4005a08cc9b500001883ec6a97c000d0082ecb5000960815808004430058908012c028fc00340800ce5001d9480080800445028144804c362cf4019426e31c00b20809aeb00069081b8,
  0x804a7d01ad34809c8ce37c0006c36568003603f81400424ca15800760800595003a44800e0808acb00f86080a002d42000d8088bd69000030803601a10c000c0249fc00300801357008ae48008080d745007954804e080063d0030e080ae01d3fc014a096133900001086f608062a501466c804c0329c4000e0801cf3000df0801e080040703ec8c804e41d488001e08ef4e500001c80de08009710b3300802e08000f1080047f036f9d00360806f8301af28801808024bb022ea8804a096dcc001203133000400817edb0011708054b0b0c80024080031d080041b006961003608006cd01c6bc802a08020c503ab60800816735000100c0db000ae0e96dc002408000bf3cf93c8018168054007e080156b0034208146a7795c034814ccec0082079e00000c0800c9d30ff78804e080671f002634801803c864004208083b9002148804e027c6c004208026c9010a288054,
  0x8145f90012248002046540000a0800fbb005d6c803208d0267000058801c05b5f0002a081ba87000d2c800608162c50017708014b94b78000a067b24003208021dd002ad080160806697000984808418e79c000808056ff0053e4801006c45c003c0a9c440032933a30000a64f254007a080074b1f344880401672c802cc0804d9b001f9080127473d400040886aad000024800608030ef0089b88018080232901c2a880020800259c885f4806405727c00384e30f4000a0805455002328800e08006cd00f1fc800424caa400240812f97000a44802c06a8f40004080d535001674804408041930010f4801e051fb8007c0800e6b045a5080a808000490da5e0808a0800175093c9c81f8083b5af0001d483c6154b900108080039708003c700a081005008124bd000c20801808147bf001d30804008036bb001350802008003050060b08004080152900e23880680b53eed00000880421b640c003c,
  0x8001fd0b2758800c062160004410ea480046080507100228c80180801cf3009bac80a2731a4800061636a40018ab8154000808079b700c1c48016715e60003627adac002008007e1162074805808004810052d4804802aef400bc080486d001b8c81300854a5700024c823001d35c00b2047bf8005408001b1031ad0805a080208911c094803c0801a9313b23484500804eaf00d974808408020a10fca44802a08008050070688062a727cc007850995c0028086d06100003c8026081984f0001d8800c7260a000463db33c000e0800a7b09746880187b08a800a01a7498001a08005db03353c802e0f5118003c11fd00003635768400260a8e48002852ed9800500835191000218800603081400b483e304003c080028d08003d101353501fe5621300070031470072e23d91400400800ad90063cc800608026ef019f988072,
  0x2ffe000400478e0000c08019b10041b8802404d940003c01a0b8011c08030910029f081800801c1901b370823292043c00c80800175017b24810c080161303f1d482662503580012154b040078080017f080019902b19d003407113c008404eeac001a08000b5422c0080b2130ecc004a04b5f8004c08020ed0f76b08014080fd0d000338802e0800fb30024e4801208016c3021ca880080f59d80034083fa8b000450801e080bbdb00023480020827b99000850806c080569b000778817e0b969400380801d1b1b42ac8048082c20d00070c80945f6874022a19054000640802a130846d8801408002ef0800511009cb10076029ea4002a0802a1d0c37508120080ca7500081080060800c9d0144548036080040f7f1178809e080871d0064648078080016f09b9ec83f60806fcd019ac0800608001cf09a5c4808a080022d075e2080340e17f800442db7d0000a081be1b001d3480aa08015f70026088028,
  0x80015b012f84800e0802ba30b4a908006080111500bdec805808003a900627c802407d97c00bc11345c00c08888d4003c080637f0007f4801c0615cc0102080003d0a15e080b40802afb03a728811a7ab6bc032008009eb008d1c80ee02f23801205f09b800bab515a401982a25d4005608001cd01166880780812ab7001228801e4457ec0010467afc002c08017a50039d48036080543b000628804c08004cf0030f080f694296c001a0800eb901e910800c080e6c5001ca8800c06bba0001008000e3363e408062523e9400480818053000e2480d20918b4d0000288034092a60002a3c84fc00b052844c036408001df0079d481dc0c599c007e086b76b000050807c0841f4d0003a88060083838001847cfb800c2080135701c1b4800608011d100e8b8805e5e211400022800005699028803608004cd00cc7c801e83f75000100800700008,
  0x11ff78003c0800577002f2080460e0544009e0cdac800402fa858009c3000005439ce081d0080169300110080180809da50005b080f001ec1000521d1d5c00181a1354001288aaa8006c08000b5019aa0807a06e944011e0808015001350823008070f9003530802a0800a4902da3c8058241104003c261234001a0800bc3005ba0801077a240003e080029501be9c803a4d571000200800239030490803405c688004a080ccd1006014819008086d7000c5481320807415003030802c0800e1d0106888016080763d00021c8126083082d0009c08326080230303a354800c080121f002dec803c08083ed00fa1c8058083440f0000b4800e26d178002e34aae4003c0801d230043448176080061f006b1881124e927c0086a0b3f8008a04bd3400160801aa700d068801a08021f100836c800a0857ff70001208036080211300089480202cae8c00888c25e4003c,
  0x2ea6680058a1aa98005c08000fb080050b02d671001c08819a3000048807e08a15c00e6080a02100553080a0096bd0000c08005d50186788048041868001a0da89c00520800095043350801408001af056428800a08034c90004ec80e0080074b00970c801009702c00120802a55000d5080ae0809d3d00354c824e080980b00210880b204c374027e387238007209636400303d6bac003608011590f2068803a08010510011ac8012aecf900012287b44003209315b10000388052081ad1900012c803c08037ab000bf48020066f8c002a1c5e1800d673016400ba6f34c8033e50d8fc0060080049d0b037481980800e4b21b084804809054ed000014805208001330800337078139002a0ac1640038086e00300010480b8089d1db0000cc80620800061080016f050681004c5482c8001e080002f567b948014080012508002f501209500ac01bc2403180a6298700000c8002080027718ddf88030,
  0x9993000140081e9c7000280801604004405be08098dd002cb880308a130800840800281008790800208039b30005d480361fcf0000220800287016dc4806e08504530000e08010081dcc50002408050080c51d0005e0801e08005d108005db004d550028079efc008408000ef08001b10853a50002046a980016080188f1b891c80500801e3d07abb4804209594800d663366c000e080038b0832f0809c08027550034788040080024107a65880a418fb30003a2d0b7c005a080434f0350e880a8033f4800d2378e0401463cba58004c0269d0003c683058015207981c008e0800bc30b9988800e0801a7d00a0ac803a028c680096080050b004af480080897ec005e0800b1b0c91b0803c08001cf080070900e5c90062080058f00467c80ac69df1401fa0a70f8010c080a81d0003f0801a080e705000254804e67fa00021c24dca800e408001a318380080cc080854f000cb88078,
  0x12629000220822bd900093c804ed47870004e0800a13002ae480200823be700011c803a35e620003c0800935003d68806c09364b1000030801e08023f301a64c802008054c5001c0c801e080749b0033b88282080051b004b1c817441f77400940219540024080032900c7d480200386bc000a28fa28002ad1ef440146023cd8001009c7b8d0000188042026c64008a080003564e9f081a0593c30000a0e6ff4006c057ec40044080010f0292fc81f608007eb00e7f0819a0241b4006601db70004c0800fd30388388084022d1000503986b0021045c77000940800cb3096798800632298c00420800737034e1880260800d69032ac4803c0822da7000fc4806023fccc00180803067047f9c80640b4894004208664eb0001988072084120f0000fc80c0080f5b10003fc80620800dd50053b080220361d400500800de50021a481600716340006,
  0x80c115004a68804695c8bc004802316c005a06ce88027203373402580804859001acc80360803469000b08801c6bb950001203f17400260800067040b4080f0408560009a03470400021445c8000a1e3ef400300808e91006bac80080e8b34003c0f1b9403000e1d6c01c608042b5004320800c437aa800147c3de00054b37aa80034085986f0000f0803608010690068f4803004acc400305b782c023a0820def0000f0824c200448000e08029c3017fb4801c0805e31003534800e1b15f8003622bc74001809d3340046080955f00018080c803bf90011a04412c016e08000830a2b20807611a45c00420800b2918d29081d00806e33000290802808066eb00558080180805399003bd080241555c8003e024d240016080060725f6e08038080e34d000790810e0802abb028e8c827c7eea1c01e6,
  0x20f18004c08507770000f0803e01e41c02b88e7a2c00c4080971500fd7481221d7908000a080386f00435c80380800133014bcc801e086be9300011880520b7e34000c080b53f00045c80260801c2d013c30804e080215b02e1bc806403f3cc000c080096b00915c81ca03aa2000340431880008080d8cd000578801808005f31af908800a08090af0001bc8030027a1400d208009250620a080e49f0ee8008c08002dd00adc08052080014b08003c700aced0084080064d00996c80c208002e706bf90814a080043f0cf8a480a025ff74001a080025100992880240801da5000dc08228080029300f3d080e4081714f0000c88022c7a54400a8030c540002080552b005390802e0382d4001e0710e8005a17585400d408029bf006f748006080122300ba108106080024b04a0c4802a0811a790023108212080204700610480a0080d6bd004dac81e60e6700007434dea80006081413d0000dc802a,
  0x1108c400304f262c001e08430e50002f08016086ccc100005480fe14dba8002808000c7080011b479ef9004a08016c30cb90c8052085464f000060801a080106903201480b402f5e402e80800851039d348210080156b00aa5481ba053220001840809000140858e800220803c1f0237cc805a080041b0045f080480800035276180800608004bd004f74801208002095a53d081a008000970466d0800408002cf19d38880320833b400540300f40010080468b04638c801e01bba00002080035f00691480161f56900056080e13500011c80ac0801525000d5c8026058060034c0801087008088807a17ee1400f60800427080049d00da4900f408001390800259018e410014080703901ad58805e08063b3000c2480aa08003a10077f8802a0dd75c00288689a400020801ecb0174e08028081c94f001110801e0801835002acc80b05afbfc0004b84394010ea21230001a4c9cdc037c084ca4100003c800e,
  0x81e5b70002a080143eaf68003c080056511c00080124c44dc002a080e8e5005588802e0a20e40068838154007808061790008ec80060800233404b60804808a0bad0000b0801c080085f054d08801209038400323ff9b000481f92800030082d1970004a080160810651002e2c8032c33610001214158c00107c8b1c001a080040945a448801e080080509d594801c205f2c002c0b4df4004808011151498548018080283102c8dc822608d24002f00808c390006e080fa0800bfb003354802ca59cdc007c08000a302af54800e0807ca300bf0080420a603c000608001850114d080d6080033508003c70056c50222494280006c080faab000df8801e02fcdc00023465c800a60814a970001a48020080099b01a24c802a2a95a800b80801c8d03d9f880180804f8500067880b6080224b0011a480601f8a9c005a080150b32b10880760807e3501659c803608011451dd1b08002,
  0x801cf30a3cb88006080909d000494800c081cd6f0001f480343a8b7c0038080028d0198948028349044007e03e1f0002c032a6800220804e1901acf4805a0800b5d00570080205fa7c0004208001bb0238848072075f88001008007790044e88020080003d04f3288042173dac005e4184b8001e080035f02df8484f801e9cc024e0800a8b00fdd080240854ba100020880522ce65c004408095e300026c8280080006b08001510a242d00021af4e800100800abd30be08807208005cf099d14801a0901c0005e0736bc00060694f8001408eb3ab000010801008004450984308032026954002408001d3080062b00871500180907b40006080bd9d004858803c08496c3000190800c033a48001c080012501248080020800f4d001b14800a0c8a18007a080082700826c803a0ce10000d20808621002ba4869008006bb0064bc81680800463005b14803208045c7000b48802a08094e7000184800a,
  0x244c800680800b15001cb880401d1e5800848d00900018080078b03d740801211c3ac00300800b1b00d8cc802c122eac001c08003df0848ac802a0800a9700979880720217740054087c4ad00018c800208005113d86688094080116f022fe081280801aab0065f0816808003a901948082320231cc004e08008ad1f488080ce6f39c40054285724000c22978c0306057718002820e4b800507e4af800c608833390000c4801c086a240002503ba0006a083478100015c8018080a3f10046ec804209523f300001880020800fd30f2f6c802201c7d000180800c95003360808c08003f50062c880460228b4004a080031d007b6880584dafa801f8487cc8036008049b50028f883c27e22640052080015b08001a3045c6100300803d2100bf40801408062170005c8800c618200003a08034690295a48002080947b0009f88070080060d252918800608010c10013748002,
  0x3e44b00006080566b0004748032021b600046080090707641c803602ac480012080352d00342c8006080013708002dd0258d9001805bde8000c080036d065f70802617b39c0006099a28002a24cee40046c5abe8003c024cc00012c2618400420800bcb0ae40880421c488c000c086ea77000054803c08595bd0001148032494360002e7545e40018c838ec007808000715d815480380e5724007002a4a4000c080fe09000dec8030080ba65001644802008008db0046c4801008005fb007e9c80020804903016cd880300806fcb006118805e0810f79002fdc828a1a8f5804183623880032059204001810f79c005e0800a8b004458805c080013394075080280800ed10d2b4080446bdad8000603029c005807799400120fdae8000c08003c7089f40808a0811f6f00099c81d62a4400004e01b4ac005a27aff00034,
  0x80a213000b7480720802821000ea880520a6704004a0e1520011409816800282bfd28001208006b933eea4801e08005c924a9688008031ee800822002ec008408007575821ec80e608006470116e084e00245e0008e152e2c002a0877ea300003080420806b89019104801288381800c0080031d01966880680816ceb0020d880a608000ef0173f481520801085026e88800a080031300fa5c8036081e911001a58802a09eba400360802c170096d88018086d9630000d880da0480440004080059f002ebc80060c6390000e0a136c00120800b2905ef70800c254b780132080091d0a8d5482b20800935d002508258080010790b500802231296c001816d634005608013d9000fe080d010f5c00062080086901070c80a0ad300400260800c310067f082b80806bef01b880802e05fc1c001204fe000042080112701242c804e08207fd000120802a025704001e,
  0x800281006740804208db1f700004c804e0800d2103c860800a081d4530006e4805608027530a676080b811c4f000066b7fcc001808021c7106eb480203afc040468c0ac9400760c3ac8005408cb0a5000030804e02b6bc00300814dcb000a14825a04e460001e30cf2c003008032e9001dec8052119ca000c002a720000608003fd03f00c801408028750a23dc80180802029000814800645ab5000940801981000d688006080089b1fc284803048236400620aee48008a08024a10ee58c806608050d5004ad880964dce840004080c3a70001d4804e4c36f8006c965550004e080010f08001c101104d002a0802f1102b3e0801e088fae500003c82dc0801a8700b9f4803e884e3003ca020c34002607ddb000521e507c016e03237000b608002a5671944800a08001b7063b10800218033400360800515399e20807202f7640028c25e9c0038,
  0x801aff0018f8800a39735c005608fb98f00002881d41ce790009a05e2240012080068348bd188020038098006a145d040066080049d09c88882467066bc000608016a902376082be08012af1ed14c82d008003b91130648030063b3400a2a9b5a0003e081764b0001fc800c4fb89c004208d42800166df9a400080884e11000154803608002690df220806cb1a208002a0800427569aec80242c73ec00820800593003a98804408001eb020aa0800a032694004a0805f470088e8802a257a9400360844ff9000508802801a7a800200df5e802b65012dc02c01817fc005208007e1140a78800e08022ed03f56c8022080178d0010088038080de4d0021c88078080692900a62880100832be700034880f00800137080065b00c649000e35fc5c029a287968001c080015b2222d0803e046dfc0058dccfd4001808fcd7900002480129bb5900008,
  0x8000610515a0804e08028db0523a480442deb3c001e08046f9002f80803c0c01e80082080002b12dfa4800e0336b8006c08054d1005d108016080103927c6fc806208068ef00086081ba14606401ac0810975000e3c80345c37fc0008080137b0bdd3480bac679b8020a08046d30287bc82a62d9548000a022d04000c08005db1a6a6c814a0800f6b025b48805a08008a5b0d6b4804403fae400183aafbc001008013ed004bcc801e0802479023e8080540800c2f103368803c080028101c4a080087863b0001e0807721000794800a08002930ac80080800800e5d22cf0080d6080399100087c82b8039c5400380800ce50faa74801c91b98400560804c5700575080100e3d30006c0800c73063618813801ba3801520277e402a6080016100ad9881fc080015d080029500b941000c0800223013128800e08011fb17ddcc80180a4cfc00062d5db0001011355000085885200024,
  0x806601002a2c8058080269f00a5b48018120fe4008c221204000602a0580018490e68008a02fcfc008209e91000ec0803a150068a8804008026c30d05a880b616fb4c000608001331ba4e08064080152902bae88018080474d0167e8803c02d5d000bc08027c10007788084020f900060080157f000d7084300800481006e10806c08374802b432101000163624fc0036080183b203c28809207bd0c00540803d1900046c801608016db001680802008ff24500004080120d258c00900ef5cc0010080690d02196c8012080004f05de88808c03c9e00016080044f03c474810411c614008e4dc370004e95b014016a19a42000060d72540022080274d001410850a127224000208030550a4a68804c01f0e0003208377b90002bc80540c145c0072041bf000045c8248000c0518d0006808003a1033b008010,
  0x3a027c00ac4f5624004208003fd7bc5a081b21dd5b4015a0801183001158800c08022e5000bd0803832bac00042058f7c00543b86c40022080003d08000430bdf9100601cd1900230255fb00354080015d05c0a8801608001371aec8c8006019e30009212bb6c00280e913c0044022aa4002e40da48002c08005270ef3e0806a080e35f00063c800208000c5013718808e2d2b8c00600803161045c24811a0800233118848808644ce0c0022870af800380805633001288800a080227f1068fc8012081381d0000c080600806a2b00a68080f6033d14000846fe940042953000002808003d1015330809c084475b0000a880ae1b60b402b4072f4c03e23b75d0001a08015cd00a21c8034080543501e63c805c0f700c000a0800d1305e1888038080de83004768806c6b99c0005208001f300cabc80780800bc30022ec806608008050328e08032,
  0x2b335c01c408001c90e2edc815406e1cc003008b1b0f00006c800c0fecf4020645893802160801afb00db7c81664182f00014080d2e30002f8809008008cb0ca028807609a4a9700000c800642c27000365a0da400420806f3d000de08072080db9100207c800604167000141f58c8003c262f30005208018c704a574803c08034f10044ac801e080031303b8f8800e08162b30022dc808a1860e8000a094ddc042e086368b000068800c080c365000740804021b94000721c31c4006208023511366b88064080403105ac3080120800b93006f9c800e080285d001b1080ba58516c000a161298013aaba2a4024408011690014348084081d18b00014481b80815bdb0001648010080585d000a14800e0802831000b4880100800565003f4880262388ec003c23758c000c080050300305c8130080021d4cb7448072062f580074080095900f350810808029ed00b4e08072,
  0x813751000438804808302950001f8802a0801e13005ed4803c326934002429807400121f38c0026618901400703cb454001a0429a0000423cd480036c2fdfc0048080051b06093c80fe01cd6001c8083f62300005080120800869001dbc806ada1e8801040803e1d00cb9081140800241023348800c55c5500064080079f0d96c8808419fa40009e5270a400100801aa700e244804808d324007a05d6a000ee1c076400480803c3503b5a4809e7c800800ee059ebc010a080660700053880541800e0009a080022302a3fc801a18d20800103455b800180800d014dc65880840800257356a60802a4b6aec00780815d37001adc803206b6a800b22655fc0018ad83a4002408021e5001464802608001190484d08024268208002e080061729a324808a080972b000768804808002696d23d8806e4bf2440058,
  0x8071fb00113880c002e088001c08007c30915c080121de6740054080023b0c0fb48006086d639000078802a08110e30005ac802a0800c2f0e5a408168081801100099083f00802911029070817a23463c01800800a930106ec801a290338003c080fe4b000230805408005a700d858801202a0ec004655bcd801160800f4f2441cc80ea63b51800060800a9f00b02c80460800407131a00800c05cf880020083e92d0000f88012ce3aac0012058de0004608000b56015e4803e0c6bc800ac0801d2100c900800e0809bdd0014bc8018080876b00352c80ba09b54000d809bd19300001081ea080245f013644808c164b040054cff73c0016163410003e02003c00282e26cc0044080ab110066bc807c046d1c01ac03debc000608020b11567a082aa080018d0771b4804408021c1002bc4800c0806e0300341c8082082965100070880c808199a50000c881bc2a6220004c,
  0x80636700075880e408000a301e980800a080406700113480663a8ea000722e70640036080008b0bd7b0807e08024bb00a95c82400825bcd0003fc849e02ddc8015208019b1001ff480480806b0f01e9ac80762351b8006208002bd0be84c8004080cf6500018c80200809161000e8c8030083daad0000bc804c08000bf080015b018c3d001e08001eb08002590076c9005602218400b808002dd008664804808033d306f57c80140408440030080152b04cc6c806a0265b0024010d7900002080448300128c801c22ccd4000808541a30000448004880adc00260803a67012c50807608c1b403e404032c011408000a308001cf16df65003e02fbd8019606819c003e08005990373708048080003507a4808012022e340054080042d08005c90043fd00361eafa8001608001cdcd73dc80500800cf133d22c805408028bd0034f4804c4802c4003e51adc0002a09debc0024067ffc012615a6480030,
  0x8089ef000b6080d2080003b08003c70b1cf5026e081abe100186080300aa700000c7954c800a40b41a00060080bd0d0006e0801eb10ddc00a0023c1c01d608017d504c97881cc080061f3d7ca0800c080070901081880086718580022302f1c0042080010d08003ad03db31006e0800095059bb4805e13d868008c0802975083a80804601e98400300804be5000aa4805a081fa5f0006608024648258004808010910065b88002080031305953c806c0807207007abc80be244b90002601ff9400400800cc7083a24801e08002ab0093788032081c53b00037c830c138f6405100c9e9f10000048078882314004008003290703ec800202396800a003bf580024080096b31e93080c60278ac001e68bc98001e96f4d4002ac7120800509098680096de0134000c080457f0017548010024fe4000c207e34007802277c00020802beb0049d88030,
  0x1c68c004408008212caa8480060815df70026c8806408000e3bd087080d40800a21001928801208993d9000094839a080003d08004a90537f100c6db02c40038040ad400420800503096410803c02901800160820083000edc800c066a5c009c04787400440848731000224804808006170da69c809a08001f700c3308068088e5770000808244b973480020081fc1f000118805a080026b10bc7480348c5ecc007408135590008cc804c081ccc700009c80a808342910000848080082738b00008c80a808079cf0020ec805208036e300061880f234b6d401a2080b1b300069080e613de540094080ee19000d74816e0801d9f0035a080c66f8acc00140a7354000a0801fd300103880080807c73000578800a080015d01cb9c80480804f07000354803e08051df000e9880782ca45800f41c3cb000d804d8e0005401fa280090214d5800143635500192080013d080014b00b61500241627cc0012,
  0x806f8500ae48802ad8d9ec000809db1c00420804e8b0005308016080040700675c80300802f450aee7c805c08010030358f480762298600122080028300915480e8082017100074482b204378800140800a7556cc0080b20800551042e7c801e02f460002a036d44026408026ef0054fc81a0080872b0035e48006080229d0017f88040043c98002a080143b0273e4802c1e002c003003687400fa080285b005ad880440803ff1002530801e080289f00689c80120801c4b00ac9080066656cc00300e3ec40124081f6cd00168c80ea7af9880020035b88006408003fb04380083000800fa10876008002080364d028c1c80b8196344003c080096b00384c803c05a36c000e080dc7500508080ba22c3e4002809fb940248080696b0057dc80460679e0000e08087350006c4800c08013df1af864806a0800017164748802a71829c00920802fe700efe080e80548d00072,
  0x46eebc0030080438d01ed0c803c65113400705e1a9c003808002e3020654804c1ddd7400e409330c0122c53be8078608632400480800665006a0480583ea39c006e0802e2d0008808036081c6370005fc8012020530004e080015b0146ec803c080c8ef001ec480340800eef0025bc802a08007731d9fa080129d335c001e0837c450003c080300241e00060b329e0003c08001c10101e8801e319f44001e080510d0043b0804e5dc1d400240854c670000e48066080064d0a1400800e09a7e4000a0fde90006008000172d627080d21db26c00e003e11401264f41a004920803be3004d8480ac166d0401c40c437c00841aa64c001203f41000667c1a2c008a0849f030002f080100c0810009008761b1000030801e583fec0006080044f252d68805c08003cb13b5f0807c0801813013ae88012075c6c001e,
  0x9b54f500001480121498b8000c0800af3008020803a282aa4002408255ef0008dc801208000bf2c3a008030036ba0000e0db134004069ad4c0014047bfc009a08ee83700001880080801c2b001bf8800a080092b00954c8066880f38005a081c93d0000cc80c03697bc00c2082d0f7000b008060177a4000240804bf10012e880160800d79011c1c80060802e57002dc0807208019cf001ecc800808479bf0004c48046080098f0e5740808408ac4801a408009a3005f1083508b5a10001c080096b1d4b2880320806a91000284802208006410127b08030022fb0005a54908401f4080044901384480c60313e8007008020770025f88078080fc59004f38801808026d5027e28808a0800b1b00630c80b409b5c7100000c804808000830ceae480060257100002080c8930004848010083d840050c23144000a08005770572b8803c080012507cc8080020cfae4002a614228005a,
  0x8038dd02d3c080980816fc70003d08012080051505fa8c802a08104ad000d28802e08040210028bc80180232a4002a08671a7000108801a50e844008a08029e3008f50807c080092500f768807408001fd080028302497100a0132b1000fe08024f701fec480c6cce4f8013608022090afbcc85ea08001510800397012bf9005e0ae56400020800b9b44e73880be0c0f6c002c19970c003a08016552d9c0080380865f6b000070807252c10c000aa3b528003205105c001c080529300f6cc800c08022a30424a48008080195b0f0f14803a0a43a00018058bf0003814aac000d808042290099d0801017f250004e05b104006e0800c91004f7880102705280072d3cbb4004211ddb00024039be8049a2cee1404a287f450000e08000970519f4800c080c06d006874807008001390dea74801208018ad0052f8803008021e5014d188002080260b03686c800408b3e990000248038,
  0x804409043428815eb4101c004e15322000100bbe000032093b853000034803608068e1007b508034082638009c080240b09afb0802a01df04001e08011e724150080782403f001d40800dd305b2488140153a88046e1513f40096d34020003a7fb8ac000608013d5001f208042d48b6c001808020890025a480020818431000118801c0ee230004a080048100cd94806405d30c0012080043f11805080540800c770046688056080020b034d3c801c080210d01d2bc800c080009708001bb01a0050032084160f0000c8801c054f9000aa0a6c64005a1368380162080922100c60481387533bc0076029c88004e080ec0b002454802a080ada5003dc881d40800665031fb080ae09fb7c03740816723000394800608008bd00242080220805f65001254801474edbc00460805213003708805a08331e50004d4804808002d746b2ac80bc0800eef00473c801008015170899348006,
  0x5eb9640030082ec4b00017c80c06e593402880805455001874819207250804689f64d800340234c0001204752c003c2fc0c40018081984f000bdc800ea3335800960800907b20a9c80160800683010e008066080024b01baa4802a08003050056a0801a08009ef00a92480120253b800160813987000294802621f9b0005e08017b3190ee4802466d7f4000e08109c90002b080300801d6304529080540800481080b48803abb4994003e3aec08008239c44400725d657000e00868fb90000b0800a080ed110028d4801e08005cf003f00800c124998005a02f94c00322498f0007c080621d024468805607610c002e080143303edf0808a08056f3002ba4818808000df010fcc837008000e904a7cc810440dd64018014a5bc002401a84c0012c86728002e8457e40054082b5190000fc800cbf88e400de032e800084,
  0x3f5b4026a08017b90d4c18803a0801a210a0794801208a89b3000060800c1a7b88000c0800f7f07c1d080300801f99000a5080a80f82800284c4ed2800c09665c800241ddcb000ac0800e5d033f788026080148d00ef2480340800bcf019fec804e080003508001371c1bc9001e32283c000c080011508002d70113f5001a08002950800443010781002e08136c90004d4803cad2e840008033f5c002e08003731a1fc08006072abc00a8067074002001af44017a08002dd08003f1005ef10160c7fe9000f61bea5402fa08000bf060ab0816803d440003e080a153001294809a080606500045080a4767ba800063bbd8c006a0803067024ca8802c24a510000427d728003c38c790002a0803d7b000ef4803008016130031148042096de69000018803208047e1007bf480780800b2900af54800c405d1c008a0801b6b0bafe8804c08020ff000e4080186651f0004a08008bd06fefc8078,
  0x800f0d037970800c0a2418000c08000e53e32a08046125cf400060802615002358804a0e4c340088080020b02b6d481ce08001a30443b88266080518f000c5c807e4000002ba3f4cc046a28b2c00201f8a7c001608253630006a8817c08008e9024110806008000e37da41080580800b9300396080b40cbe38020a08137c900065480860807bef0150e880300800cb30016d8801008f5725000048803e23b8ec003a295b48001808045ef000b88800202528c0060081edd500035c801e0858f910001b8802a07597403a0080145905ee0c80f20802cef077c008088080006708005c90355510018080103f2478c08020080c56b003880808a0993dc00ac080cb170003b4804410d7d40058048fe400180816b1d00081c8018083034003e0596000052d5b46c0062037f2802344ea3f000a02f3bb0000e28a65c014a08008ef495740802eb7e25c004e1aa738003e,
  0xfca140006080033537c440800e08001a5155d7c802e04e6d8000c0801ee303fbd0801e080139f024d4480500dc3c4002a295d00000608037f300085c800c0804297003fbc80280800f4d000f6c802008029d70013dc801e0800e950c72b0809a080012500c69c80a208000c5018678808007ff7801c208e7d67000044847a698c20001008012d1003c0080a20804a870003b48002d6f258031e22415c0030080078b00224c804e080565d000380801808044bd009c50808801a1c000600800959057780801a08001610402f48094ae37d4000602abb8001808006d3016db8800603c7740006331350001808015d7001da0802401dbc8003c08001390e2fe0801801fbf000720cee4400020800b1b3819b880a80b45857000008804833bff8025203214c020408002930f3b9c804008016f700c62480246ce36400a2080019101d6d0804216773c001e0800fb30012f08050,
  0x6691c0042058868003a0800e9500a59c80320862ba300020080f40803dab004428800808008db962be8800a080359b0008ac804e08011833fd2a8804a08008a502f0fc803a0801247001590808405c8f800080800b2d0684e880049772b000240802e6f000d9880322c19c4017a3b5c100070268b3006cc08009ad004a8880a41bce30006008001c101ccf080180805dd3001d20804e06581c001201f360006408009ef002d78800c068dc00050080082143796080c611b034002a08000c70ce74080160ea12c00120800151036b708012083b3d700029480023a0c180042d67f740018080fc4f0015dc80a6080d2bf0024a8801404e82000100800d2b064e008014081801300140880427153cc004e0801e95069508807008002f906ce5881440801afb219c9085300c3350017e08006f70036fc81fa08015290e6000800c080230b0024388048082984f00012880404b56880006,
  0x800cfb0021dc803a04c8d8004ed43c7c0024b8d1540042080006b08000c105d2a100f208006d9aeb69c802e080ac63002be0800c080071f366d98800e09403c009408071db000aa48006080028102d1f8802c08020ef000ce08124cf3a0800267ed864005804fa4c0140025c4c044e10d7c00030080017f355b608054409ff800189b48e8000e05506c006608006df2fbea0801008007cd05eb00806c08038e301144880920864baf00005c803608009f50092d8800a08004d51eb6dc8108842a840024080074f0eabf4804208001d3080028301bfd9006eac07bc00e2081ede100007880127958dc0042080035905f220801a08007f7008fd4803c0c35b4001e08001cf02b598808404a6b002080801f9100bfa0832c1e923802ce080109100480c806c0800c9d07254c80140a3b74000c0a05bc000c0809f530003c48042080032b018c6880580801d7105cce8801802d798003e,
  0x3ae7cc00580817b9900039c80020805d17001b708024d56b7800a208fdcb700004c8238080065bc4811482f63b7cb8002e03956400a4a7f05c00c413be1c001808004ff01ad54803808315f700007c800a082de2f0005888030080178d01e8b8801e080153700381c8042080015b00b7d8803c08002837e2b50802c17da48006a081293b001e6c8162080002b080003b0dc80100483573f000420884dc008a08041b70014b8802426a3f000440805b87002018802a30f4dc00120805713002510803c406d68007031c578003c0492c0001a08037a90046dc805a08009232048d8800a1d75f400c6673668004808012df01579880f8080151100ad7880b416f970021c0a0544d0000088516089783b000064800c1dc944001626614800060dc014000c220e3c00240bf2ec001493fe9c003408019fd02ddd480020803fcd051398805a89b0f4003c,
  0x5428000a801ba30000a0802ff5055f1480324183b80028081116d00025880b61841e401f008841c00d40800107018d1c8048080732b00032c8042518b60002201ffec02be08000b308005c901956100f8080169706985080420806fd3000a0c80041ce984001e0800f590017288008027178001c05f3a0000e0817dc0120027ac400700802531015cb4805a0800c0b003ff080aa2c562400ca0805683003738802c1288d00018084b3a10002c0801008014cb0020a0801a6f631c0028080366b000f6c800e080157f034b80809a08013df19c05c80ce08007370021d08088080d393000360832a080044302369481dc08006df8c51cc80a00801145001374804a08000593274c080b20f6ec400f0ce408400020801565180bd88018080187f00bc1880460800bcb0045548002080022d044f48800414c610009c0a79b8005c08004fd003bc08064080121f252078803e0800c9d012d84803c,
  0x81929d00097880260e92dc0012081b473000628800409069002461e449401d00803c35017e4c800c14dcdc007208117df0008c880120a123c001008041930017dc800e0809de700afe880d80b7058005a03b93c001608c76b1000078814a080098f04bce4803608013d531dd1880c608000592bd3348366030900006c0cc948001455f000009604e584003a08172bb0017a0801a0839ce50003bc8064229a6400ae080c665000a088108080149f1cb91880d808000c108000fb7888f90110786a18000c055d500030121d30002a08046df003b44800608011ef004030800603bbf4000a0750f000ec52aa580126081dbbb00023c811e3c39300116347b9c03a608039af00f2b8800609f354000e080a4cb002050801001a0d000740ddf4800040800c910811e08144080007f02d64880121de49400200801c33008ecc801c3d98fc003e,
  0x80ce4d005bc0810e074e2400a05de16c006628a6b8002608003478f51fc8004bde8ec004e0801ae3026c2880f802ac6800400802d9d0b66b8809805e7380024083e3ef000140805808003a9007770801a08036070005e4809408001bb0152948044080108509ef0c802807649400180ea4bc0006080206500492080300800bcf7f0ec0815809d68fd000010801620a5340006240b5800323e85dc04440801391021db484b6181a80000a058e0c004a080048b132128800a08017bf0144b4803008c157d00003c8032080007f7eef008016080532300294c8024080484700645c80380810c79001c24801003a8cc000208010af000e98801c080013d00f3c0802c05577800460800241006ec480c60835e3100027080260801e130c5e0480ee08011d1035fb884620809b77002ea4806c08002f9b6e47c8050bd1754009c0822705000ed480b8060d14006e211a48003c0d3b100004,
  0x800cb900323c814a02b61000e8aadf60001a180000d3b195c805208009a30aa118803c2b4a3000fc282618002008001b7008fc8802e08005bf004344806201e418001e080833f00073480160802cb300f4b080f80801c2b00176080d808003350318108108021fa00004080085f073f38806606ede4001a78b978004608018e501098c80f29a80e800520801efd00d95c82b808200b10001a4801809bf3400720800647daf1c0808c0800ab529acf88028081e5bf0000d88014197890007c0801aab1733b8800622cbb400067491600014080b8850001a880600f7c88005e1e44f4003808787d30000dc81ce35a37001ba17291400121f7838000204076c006a080708d006180802a0800f4f00b664803c589cd4008c02b1b4002408065ad004a84801e0fec780016103524002042a7bc00160244800056080010d3097c4844a,
  0x80008b047628803809f8d8005208014cb078b04814c0808105009214818c0800e2102872c825e09fd815000008804608008f5002754808c080366d00b1dc801c08001cd080041b008e2d00321b1a38029a0805345000b84819ec00b68002a0801ff30acd54800a08029e3001020803c080091d0ff1388030617028007a2da414001c08016190072e4801208005510700f88066080c6a1001254802a0800b2d047118803c080160901eae080ea0800d030b7a2c803e080008308001a303e0310034080122911e728809e08009e30032b4814208000f108001a50abfd901e608017b300132c80060814ef70002108054a483f8008c01ccd0009c082fb55000088800a143b44002c08c866500004c808829b4dc005408036050006e480ec444554010808de37700005c8034052c7400b6080481d000ba881f20808e6300d91c801e0806785021958801622a10c009e080352d003f70823e5665ec009c08045f5004e84801208000e597708880b0043b0800ba,
  0x436b24004e0801849007578801a03c2540270139bdc012c08c758900002c818c23a3a400180809b9500160c8010082cfcf000054801208001eb00c270804204dc94001889cd240042080039727c6488036100f5c002608010c900af0080189610d0000a080322907d6ac80543e061c000c0ae09c002a08002579270a8800c080152501c1d080ec027da8000a080e3750041dc812e0e8a68005206a38c00c60870a8012e3465bc015409fe42100000c80082cbe64000a086174d0002708026a1122400340801105156cb4801a3057b80042296744004c36eebc0030080032b0c396c8164080679100055481b41a886c008603163002620854e450000548006050280003008001c92ed820800208033f100071c801c06939c003e080020900ed08802205f3c4003808003fb13dd8c801c08011e700252c813805337c002a,
  0x80349d00c7d4802008002dd0800481010505001646c8a8004808174eb0011b8800e58862c002e6924f000aa0800599061a9c809a0800f07007e7880ec107990017a0800e6b024ba482380800035080003d0457a501d40800a57120b64800e10e508004c0c5430003e080189d008534807c08001390126fc802627a61000660800d0300147480d00802c17083f1c809e080017f95bf78804601fb6c00b60813b89000490806408015170d32a8801e08031b10008c480200802f750a3d14802408027e3022c7c802859d59400a405ceb4032408549c002a231590001e0800dff00355c8016964c9800062fcfdc001a424c48001e57b53c006a7764d801b808011f5252448810e042a54021c0800ac1004b648028080299b00b43c802c09cb5c0040080149f283404801e08000e5080040f01eed1000c0800709043f0880ae43efb40006080033701ae50802a0b5a1c00240889f4d0000848048,
  0x806f6100084080260398b4001e0433280054080010f05867080460801f0f1028ac806e08001330159588010158bc800ae08010e70188f48042080539900070880d208205c300030c802a08008c3d87b308048080122b0cd8608008055f700006432034006a0800ce302d8d0800608008cb191e1480500800209080050900f9ed00842f794c000c08031c305126c807e08012b300714880184683080022080006d02520c800e01eec8000c9bd14000961b6dc400360793e80028080016708004090121c9000215deac000c4f429c003c0803e1104ee8480d80821fe900022480160800047215688803e08007db0c85fc8058c2658c019a6bf19801262039d400a808021b5022334811e08e5e65000030803e030afc00220e93100092a71bec011805283c029c060de4003408000591aa1448090080166900702c80184683e400020854bb10002a880285d43c8008a,
  0x80071300c158807c08004255c48a0804e22077c0012081d20000c08019150b3da88018080235300db78801201c08c005aaae80000120800dd30c0e7c807248e2f8000604518c001e080e8e5005cd080e00801d090048b080185842c0001e080a7e30005d480420800359127c00804c0800683029dd8812008005c9ad530880d808026810036a88032081d80100067480540800dcd01dbe4867803c7b4000634175000300821703000130800a1e3c9c00602182ec001e0806209021000806213018400120800dbd008318800c08166a5000700803a01a874000c058344002071f1f4001008058ff002544805001bddc000a0800ae5018420804408003fd3805d8804c7fdf40010e08005650077ac80382e499c0046071a48006c0800ffb1ab0b08036474d4400660800f4723e0988050027cc800c40800025080013d1574d101b608001a56b700c801e06f4080504,
  0x80314b0128c4801e0805aa3000c18821e080041931f2ec80ae08016cf0b6c208138080259f0796d0801e7f01fc00849f21140034021a7400307091640008c024ac003c022f2400400800a4903a314803c07a034002608037f3003c68808a0b8c0400644a7c84003016f794002a10b55800bc01b3d003f408008bd05101881b008018e509dc0882120805d130002ec803a08000f1065c70807822f3800066080b28b0026c4803c080c013005ed4806074c9dc007805877c002008013bb001964801e08018c119f0f0803008039ef000a90805aa7f14c00344be1b40068117b6c002408000ef080017b1dcf55000c044e54004c19041c005408edf4100002480260869ca7000028803008348ef0006f88126080325d001ffc802e081ac2900045081d00827f110002b0815c080009d08001157552d90526080e46d00273c8002306e98005a080101f001a5480461011480008,
  0x80f60d000570802a0226d40044080016101c4ec801c0808041002904808a041ef80014080faab000d0080a20800fd30285148064a5b8ec002c04c5ac02b608053e9001bf080a2049d0400184a6a9c000e080013d27c82080063b12ec003c0803f91000d4c809001d404001e080125f0205c0806a13188c00784a6dcc010403f3ac02b60800e2100ea18806e3abf940018201ac400062c6c500028076aa0003808056230002f0801e11feac006c080534b000c348042130e280052080016f1966bc803079dc34010a0800ed5001600815c1009b800760a82dc001801f76400a410e1dc001e065de801e6080067f00b1ac80220804a1d008358801803a0c80012080d981001824800c31139400140801645002ec480160800bdd2c572880ec08009253a660080ae18bb3c03ac082ccbf0000cc803008614ff000144803c,
  0x80c93700026c8022089c74500004880240be8c000480800065079530806c08001850125e880020540d4002a58b58004b40800cbb001218802a080015b013434800c65466c00120800011776b68808c0800607060ef0803408032c9001b48802608001c90149ec80340806d5d0099b4801202a0300020080062b484610803a0801e4905454c8032082b0850001b88016080013301d19c803008020b101b24c80c0109a940002080629f00fbf8805a080107307186c80ae3abe08006a0f5fac02d80801db3001364801024251401b802440c00a00a1fb0900000c804827f63c0054c2ea94003201d3c8001804f598005291196400e4a71114002c0a618c00fa080a0f300a7a082f0080b04700134080065e0bdc003c080aa5700044c80a2ce3158001c080387d0021c080ea080007f02fed480389d204c00d2080013308004c1016149027a08019fd0013d4808008004091feac4800a,
  0x46e33c0014080010708008cb00d9f5002e080e5a500034880a80800cc7707508821e0210ac019c0e9f0400200802755004c348090346dec000a0807fcf005670801a080016108002e701b89d001808009fd009824800a026088007e0800cb501116c8006096ff0006608001fd034a04802a0e4f900044087798d0000588052048ce4009c0805a290273e4829c0806f4d001c5480520811ff90000f0800c081ba15000df88042c7a694028e08005810041e8806e11b384005a08063e900024880240800199596d80802a08020a100166c80ae0801e2f001e7080d0d969b0006c08075a10009d88014b5351000120723ac004c60d37401ee0807d630072e880180802fdd006ed8812a0804f0901089c80320800251080025f021c51003c058958004008006b951ee08809245cc340102301090009c08b7bd10000988022080127301671c8072080017501d6708006081a0050009b480d4084f37500008c823408762c500002c8024,
  0x80007f08002f5023f410018080006d08000e904eff1005009b71000100900ea9000030803630801c001e155508000c48d7d00018080ac61004020803001da00009240567c00c00821df30002bc846008003b3013ca4801802b0a4000808001195e4fe48030080a6f1000c1c800a08003d700a938803643fd1c00360804a87001230802c247fd8004c0800b230de360802c08763150000e880300e0588003602f644016c07064403660802513015f4880180829b1500073880563ad62c005e082195f0000c0805a2537f4001e081cb7100009080300800cf70022b0803218ec8c00126ab8a8005e0adf04003e41dfb0000620efcc0054bc4bec008a08011630019888042c07da4002a92c570003c08325010001b8805e0945ff900000c824e0499c0021605f60c00cc080c51d00557c803cc95bac004803c5cc001c0800907096e648048,
  0x81e26f0007c882ba02ab84002a5f0770012c11bbe800c60801a2101fd9c82d41800007c1d2bc80a4080aee3005e7c8034089b82700003c800c08011150109a48002080188f003e9880c4b586f00008435d6000280802ce302bbf0800e080004f0800059056cb5003a0803c53001a40800c4c13e800080802fc300bc9881a8ce29c80074019fa0001c0803bad002e988054824e80010a080045532e85c805e10a970003008592c30000f0806605e5cc00300b7bc4004e08086c500091880ae0818ac009208000a70296c8805a020804001e08002870074c8805a34f03400720803b59012f8082fa080112d007d54823847a6240006071a30000201eba40028338b1400e01bdf6c0132951988005e0822ab700075c801a08006475ad048801c859830000c0803ad5000ca880500884c8035a0804e9500709c809c0645a4003607df600010,
  0x8006bb002ec080100800529041820807a080150b001c54800a081961b000828814c01cf000040021780006611d21c00980841c4d000434803c0537a400b201aec8001e089db40026080035500c860800a0806c0500042c802008319310002bc80ae458ef0006a19c83c0044080778100f3ec8006527d6800361ca114006408004fd006e4c8212686dd001e40805c09000af8809208173c90000a4802e2a3eb800080800dab00b408802a664a740058080b43d0002dc80ce039928024428df1000d8151c80006e03814c001808012794700d480c0033d24001e0800ef9208ac8802848c1c8008c0809a4b000cd0800c080004709c488806621922c0040020fdc0020b8f664000c05a6ec002e0828c7f0006d8800c0801aad042ea08036080067f0162b480425662b001020800c610052ec8096034b0000200295400034,
  0x8006d90030cc8042080026b81b880801e0319ec001408032d1019bec801808002e304070c80a6083121f00012080a808001f702f4f08002080d59100833c805808045e30127d48026182bd0000a08000676203048018038a84001e72f0f0006830470000529e316c017c080037308003c701b5450292080018d019740801809135000480800853002b808026080092509d384808e2c9bc8006e8f315c006c1f979c00060801981143cd8804617f85c00968b85a0004a0802b3f04a0cc80343455c4003646852800e634807c008801e8dc00540803dc00980bdca40018080406100937c8006060c98003cbf671000460800745118cbc8054109044010e080004f236280856a080001d9991d480440800a3d56e10c808420bebc001c20f8d40002081bbd7000e60801e080015b01dc54803613f778001e0803aa9009c4c80060800c890182908018,
  0x802b7b00b498800a1abc8c00921eeab0000c08001752e8ab88010080103f004098800608003df00540c804234e978000e01c684009408005d108508c80d20800191822f00825e0801edd000cfc800e2f723800a2081212b0006d480068c6798003608b11190000448010080028306a98c8030084c2d700035480b6dda68001b627f7b4012608003730f2b7880b2046f8c0018080146f01080c810e0823ec1000378807408102fd000230814408027c1000598801c08018df0b8170800c08001cf007c08801e12b9640024080b31d000e4c8176285c980168048f680018081e751000088800c6be810001c080020b01081880480803bf5001ab8808c0815605000190805808002cf39b940800c0808acd0072d8803c0801c810031b0801e0251ac015834013c0432080636d00026080480801871002e9080220801813067a1c80600801c4b0cc81c80500847c5f000154803a08027b906e5f8801e0800ad946be7c803c,
  0x8002ef5d2a3c806c080c905000444810808002bd04cbfc80380485d40090db0b6c03c0452d44033008027ef002bdc8036082e7690002908048080011500d8208004080eb9d0006a8801808052c900c58880b408004631a5140802a0802ff901fc1480360a5a80001e0985ad900000c803e08105190009888064528000005005c1200064080006108001911b4d890014080166f0027b0801e0803ae100dda4801208e430000c023c0800463146c4007222a2c8007e0800b6f010f2c805403ae54004e081aa2f0004f8807810e798000c2eb0c0005008002dd00986080280800ae50b3d908102099834003c0bfae4024c01f20c02b40837bb900004c808205601001ec08348170003d8800e0564f400b4080c59b00082c802416546c001c080229d004e5480486bc43c002c0800b93007de4800a1a0688002c080079d0043a0800c094be800f6080326301d2cc81da,
  0x3ea59c004e130f30006a288ce4004803528c0032020eb8002a08007b5004154804211ec30002407773800461e195c01a008679930000dc81ec08015c125963c83640824ecf00021c804808007c00020a72a17000008820e75885c000e08504490000d0804e0802947000ac4805a08014d500496080480a3af2f000010802e1607c4001812bdcc00360801127003948802c080035f0137c0805a080015100eb24801e0a053e5000010800c0802f5100438880286f79380008081ccd5000298807608038b7000744804408afd9900001c80040a6134005c07b3dc01c80800679015a548040084cb6b000054803c08023e3001b9c80a40e962c00100801a21004adc80080a7d1c002e6a3ba8006e052c940010082950300039c8036080044f026a6080688b7030001c97fab8000c58e9c0004244cf4c0036080019908004cd023c71002a0f37ec0024,
  0x63ef7000180800191485520812008068ed00282080261ac764008a08006796685c080a01b6180001e7286c402a80800e9502a10480040805683000f9c80140b1f3400643db144046a11b678005a3015f40024086e8cd0000c4802a082140100011880120801d390061f4800ca8712c00640bb83c00300826e7300015c8006d026780024080c6dd0005a0802a0802573004b9c816e084d8b10000308006081b14f000144800e08046a9006908805e0800067080006b0f19a500f20807b55014378813c05bef004f80800e1700dbc08024088b7800140ec410003c0800251276ab8801008430f7000048809c08002ab01c9808054d6db68000608188b90016bc802c080521f001844801c0802b6f0423b480080a56040016080018501ce0080625a5384000c58fa140006041cc8001623409c00304c0bcc001a0804f190009b8807804208800040800029080006505d061001a,
  0x80039701238480809144d4007202da70001808029e902fea0807216aeac0622080074527cbe8805a08007cf002a24808ac4f9500048080026b00c960800c020628000805b1380030032cf80078095bbbd00002880165b7184000c0802e9d0009cc803c080025f080042500915d002c0218d400420800af309fa708004083e5ff0000d8800c0800509486b1080140800301720ad880ae090bec0046023b200164080055111a008812409c7500060b0a390003c08f478003e08002690311b480462e1fd000080802e25005600805e030c9c0002080aac90007c0807c080094301ab38801424bf600082080499700075c81fa081898b000e98832eca9524009840ca54004601e0f00012990c84004a11d8a80024046e7000641a99b80072080044901a37c80800801df5001144808408104290019ac80c6081b60b00023080700800017080001f1587310030,
  0x7d85c000821c5a40082074e98001a080198117d73c806c28a7c4001c0f012c002623cf3800220800a3d8a74f480321a9420004e080112d0061e480363be888008a080794b00e75c801002181c002c10ae54004c08001071056cc800c0800295520f4480620c1438000c08189850017c080b4074248001c6ba7e000186927900038080013d03c200802a1bef540054080751f000f4c8058080009705e11c83ae19a05805040800f590074d0802a0805bf1019884800e60278000040805bf300067880480c46f8000e08066b5013b04805a0820ce30000988004080571f00d65080180b8f2000b0081c8fd001a8080240ab448006408031db0094b0804e080089f6faa64802075c20c001e080132d29e1a88018063098001e08003b3275c9c800c5a2fe4000c0835e8b00025c802a0802ce3002018803a08002e30a8f9c80320802d4d000df081ae,
  0x190cf8001801fcc801260828f1f000e04806e6fdac000b805b6b0014a1cf16403620f8ee80072049fc4001208003a1006310808a1e00740046600390002c870d780016d38b040032083c0df000158823a0810cd300068c80040801297003bac805a0800bf5866b088084a14690006e02240c001208013452a965080c40800529b5d988800e02da240024080357b022804802e08001f78ba17880a208000f107d6dc84bc080164f0c1e3c80060870e190001e080200e8ca0000c26ae98001008000491959d880080689c800660e46c4016c080e17100024c801241a630005c585f28016c081db6100084080ba030e04002c080055d01024c802208008230105f08030080001d30bf1080440818cb90003b8801803ca88013e080eac700053c810875be2404de0698700014905218006c080089f0c9a3080280804283041400802a,
  0x9fdf94004610000253200288020081f5d30000f880d837df3800b8d36ea8000c0800035080013708a51100120801a1119bbc4802a08003d704f878801a085ac7d0001548072024340006408a16c5000048801208002efb35eb4800608006f7005e0880480806f2f00241880025ede3400be40b288007a02f53c00ba0c823002500307b0006e08007510740248030055d5c00cc080a64b008b5482ee05570001800a040000220803dbb0235748006472b90002aaaf67c011a4f69680024080011504752080660350ac000e0803f3b02006880182d9598000408352f90000c080840918f31000018802c48eba0001008098e3000240819a080247f002adc802208005fb0ef838806008000f101e6488026026c2c000a526f380006080891b002034800e080015105d880803008013ed0e9020800a0800d3d179724806c080408700315c802c080279d0010e4815608003f10172d0804c,
  0xc2e248001438fed000520fd9bc0036020fa000180800371165450801e08005957c80cc8006352f680054081f33f000480802a0539940048080274d02d5ac801a0c72c80088328de8009c03b6a002dc08011050041e8801a08825a70001248078080157f093cdc800c08095e90003ac847e0800b99008250800e0800b29001fe4803c032efc001084849c0054080085f0de444802c088b2d700002c804c0fce640074ceb90400460801c7300087080180801273178ec080149f942800d8081dd970000c88004080ad050031e080180800d79073a10807808004c7030b4080141497f8008428f2d00012b0e08400180800e3500749c802a081779d0000988010083af9f000258804886d25800440ba4f0006c080004f080016704c77900840807cd5013f1080941cdcb800c208002a100667483e408007bb02bb0483f4080308502e914801406cf5c0016022e600026,
  0xd8fe4c002ad18440000208cbc2700004c804e0a4ce000228f6ba408340801bd105129480060800be1014a78803e0809faf000c2c806a2dd788002405ed70002c080130d000ce8803408004fd1de6b080260801091060a9c8084080694f022a74800c080129700821c8058128a5400020808ba30013308066080260b0022b4804e080914f000a48800c097836100001080060f661c00180800d4f05176c80360aa297d000008801e080727701c594802a5f01b8004808020c5000bf8801008005d502d7988014080078b007660801e8bbc7c000407ceb4015c3a221c007a0801cb501583081d40808ab300a34886c6207cc4005a0826f6500009880280514980024c6a6b0003e02e0fc0024080159b03ad1480460800db7718ce0801409f022b000008802895e1e8002408012df03672080060800c0b01179c803c7ea2fc004e08010b101b3c0801409bd8dd00000880180806bef010ac88088,
  0xaafb80014080ab710006a084d81d82f000b602239400160801b23008658800c08007ed00b6408062081888d0003ec8106080486b0017108014396f8800820e33ac0044098dcf300001c800c08030fb035f9c801c080048100ecdc80802ca86c00c6abd5a00024282598005803229800f003484800020813d5100012480cc0800be100137c80600801c27004544800a0800265040b48806008011a704b8e880540806f53003690808a080dfab001cec809809a85c700001c82ca080049d120a7880d208000b30389bc834c04832400240f75cc0066080be7f001518800c08005f3465390804424f7e800049d776000128022b4005c01aa74010852bbd4007e024548002809a1787000018802c0f605000600802c39000c108118155a600080080d5130003a080102bbe40001e0803fd300da4c800e3305d8004eae87c40004080062b01341c8018,
  0x8011d700be6080ac1ce738017c080274d04b5f080160814c23000204803e0a9969900000880c408010391f2de080ea33d4f402ae08019811180f0800c046a08004c3b70c00018080ecbf000810803c080145917d31881400285f80042021e1400180802e030013348084080b3c500805480460803f41029f70813a082afd700031c81d8080059502da14807a0d7fd8019c08001d3258c0080080807ced018910800a0986ec3000024801208006ad70fa5880080780f80022080f4c300228c800612b238000208080cb000e24804808036b90008bc838e080036d04a92881e843d39800720e3fa4007609b72a1000018800608eaac001a529498000a03a5240044080e90f000fac806c02ce3400520800eef0025b08096080001d21b55c807408005a73033f480100947ac003008018b315d3ec800201ad68004c08001df04128080f8080279b0173b0802abd0074001c237dbc001e,
  0xc49b2b000004804c0801279074e74805002a3bc0090305f14006c0870a9b00017c8102080c0b30014c08028128d3000740803d1b00161880b408392d10003a080a608000c108002e70390e500f2080016752ab3080ac08114350002b8804207740c01f40899b950000dc819c03b55c0168054bc402dc48e46c0026080076105ed2080103c9f000002081c8f5000ab4800c0837fa30001dc8028361434002093d1140064080047f3a725c802608000490800061ad2cc1005202f3f4000e1000107069b80803c09c09b10000088024037940001008425fb0001e0808408012411e682882d22291cc00b881a58401220805f6500bfc080660533a4007609e208001a01cdd4003023b13c0142026df0018e3449bc015a080008b0595e080027afc24000a2b57c8002c08000650429b0803a49680c001e080b795000480803202e71400340801d69002c34804a,
  0x8000250a0f8c8012100006533b280804a02458c01560808d37010240825212ac240022de27d801740803d21000810803c08000e9080013d034819018c080010d0d836083c20c5d897000004800c08005a70072148006080157f01e2a88004080010106a2f0803c1a9dd8002c1d6f20004009cde00012080031d03e724800e901760000a73308c00127b24480002080577700155c801e080008b022748800a06216c0056090a641000028803a14cafc00140809c2f00d9b480840b8e34000a432ab0000803a4600024080275f0770a881da08019150b16a480c40fa19401587cbbbc000a080af1300a24881880802f6f00890880046b2140008c2bc55800880801613002c8883d20b1a8c014c0800bb900431c800401a3ac005a080183700102080320800083064afc8010080005907371c802a8d4c38002408000b501bf008050089ba00018081784b0000b0801e,
  0x8075bb014ca8801e080153d2f740c80dec344b0005a1ee75c004e08041bd0078a0805e080baa300a2cc80244d37e4001e080007f080028d0c6a21001810395000365a117c00aa2429b000b8075240003c490ba8000801eb68005808010790171a8802a24246c001e0f8688002c080038f05566080a0152b20015c0b2d8800f808127f700467881b08bbf98000a080110b02c124804802db94001858707c000e081395100017880120800e57005e4c81980805d19000374816c09df14007e0802b310090c0830c10f1280036033684001208023ad04b528802c0862a830000408040080492b002ac0802c1da278000c592930004608004250089f48186581f2800921528040012080060d07a770800a02a21c01263cc810009811c8a0000603af34006608ad2e70000b88010304308000288320400a0,
  0x803b53000c7080703680d000324207fc00300801cb503d6248010081fe490002048050080dd57000de4801cdb6e040030080013705562c80180ab148f00000c81040800ce3082fcc80d8080c06500105483ae021d700046124d7c003c1602cc0038030d2400220800c5b003108800c17df00001e080b40b00125480260807fc300a56882ec08003f10122a08026080038f004424819608092570005e8802608160330001fc8042398228002e088fd4002c8a00a4001e0896053000038804c0800035068fd0804e080018508002650188c500620800c9d8cbe5080c0081b1330007908058080000b29874080366c38f4004e082bebf000108803c082190b000e40807a0804c57016c0c804e25f39001ae307434010a0800bcb05c74085ac4655c8004e080b92f003fc4800a27faf8004a0c7f54002859592c0006a044a8009c083f86f000210800e6c5e9c000408003132bcd7c8062,
  0x5d9840024b04114005c080160903460c803c1bd58c00400806f610020c4804420aadc013c22a0640048080317300099c827e1eebc000160803fcd0049d4831e528be80074083d53d0000b08018028940000cadeaa800280800259007d2880509d1278003401e63000262220f4005ad0d1d0003a0800b5106a8b480b60be19000780d0e800028773850001e4f241400305b0ddc000e081a4e3001958807002c86800060800a7508163c80780802d61051c848032082106700011880f444e7d0000e080ba6100013c8004080031d015bdc803c08024b503687c802675fe68002a080030103007480241e0cdc005208016db00f168848c3231f000d80800c7700456080da08022e5000a2482bc08016eb000b4c80d4ccd544000c08004eb3bbea480100800115032c4c80140806c55000f448090040f94006c08031910044fc8012,
  0x312d98004e22a07c0002ca01a801120e8c8c00840800883127f8c812c07380c012e0ca0b8017e6ba69c002c08077ef0118ac801e3bce88004208018d100c19483dc1b0ffc01200800a1f00245480026fd168000608003a1009b9c80347d26d4002c0f60dc009c08088670005b480280800b5d18ecdc80a208001e7d65000802008005e70038c0803608005cf00851c8028036a44003c69e7b4007408043f1001114802e080078b0332e8801204782c001408004c700a8dc8036084db5100013080640838c9f0000d8809e09d5a45000014816c080d97300500482c0c0b81c001e06dfa803c65536cc00180800c7700b084803c0580b4004002c79c00660466c8001a0583540040080004f080008b111bf50042885cc00090080df85000120801a080023901d6b4802a080008b059de8804c026d0000a4a6070800ee034a1c000c,
  0xad8d14004eabb968001606e18400a268f56800080800053843538800a0aaed4002008d8a6700001c81180800b8d8c001c80ea5875b0004a080489700293c80521d97d8047a0806ebd000dd48048080ac8b00252c8044082f4430008d4802a0397780006082650f000934808e080016f065a90800c4c3668006208085ff0015a4801208006d9002f90805229ee24000c0800b9b1f1ff4806e057ad8003c0800823001ba080e805a81001c808149ef00294080e00800b6f001780809666cdac001808196d30001ac80840a8124002808005cf3b388c8020020a34036c05f494016c0800c2514cc7c811608000e508f750800c0853027000128802e080a9eb00039c801a080993d001198807e0800c0b00150480046435b40072087b49700006080020a26085000014801c0808d0b0004d48018080030528086c80200806e03014704801c080a32b0001d480c00807e470026c481466814100004,
  0x800e7d586fc8803008001c1413d1882c610001c901070c811a09e535300000880f00297c8001608005e708007ed00351d008008000e308003a9073fc500480b2c2400242bebfc001e0800c5f04b0c88028087342f0000788054080edfb0006c08030180c600044080316d000c088034087b10002a080aabf004d6480ae3dbb40005008018e5000fe0819e03b8ac01aa08004ff00fc508028663240001e25509c00240800af108c54480189c3fe4001a2256e80004080275f0a55d08072080096b04a904804208016d900e0e8801e080006d08000e521faa500de084c7f30000f08608080e1b5000520802437bbf8000a0b26ec00320801f9d002da0804008009770030608014080413f00dfb8802208010930077ac80cc0800b7b0401f480426356580014080d04f001d90803c08034c9000778800617854c00460800b99002460802408039fb042c48801208001cd05e7ac801e1d8818001806f228005a8c32d401b8,
  0x811ccb0028f08034063e580056080006502c69c84f217fd2801d208122750009248062652790000408000c708001c90abbb9000c2cd1b00008080843b0005e08096080271900232c80100802573000e34801e092b25100001880543add9000f60870ff90000fc80201c0cb4001c08015b500561c800e104830008e08000e50113348006080016714cb98800808001bb080026505ad89000c0800c6d0258a08064028b18002046d7b80138080026b010f7880ee0803b5f00acec80c0080007108001bb2cf01d0284083f6c005a45a3f00082080314500690c812e0806a4b00181081cc080076100214881b6087c9f10000e4804810a69400141c181c001608001eb4d6148804808091f90010988012baa0ec0038080094f0021bc8024081297f0007dc81c20803d2d0047c8803c080421f0005e082260800301d5561c8026083806f0000e8805a0800185093e74805208005514196d0809208006f79603acc04e082e1db00077080220801e0b008844805a,
  0x9074c006ca9d90c002e01f038001403a9a00022080b81900042c800c89c52c0038084c46b00008c805a0800427008b6080960e50c4007808004c147269c810c0dd36400320802fcf039dd88018a551f800520803e63018ffc804408002590234f48058080ee4f00029484be028d80006a01d2a40036080139d002dc08014080151100b9d8801c0800b8d0121e08002700eec00cc023c2c00244606ac003a2f69e8035408000530586e0806013a6a0000809bbd00006b9fcfc001287f5e0004e08001cf00d0348018030fbc009008014210039ec800a0a1be0008c129748000a6e9afc001e0801345001a58805008001e70080d8800c0801cc90af640801e0804f1900bb94808a0800cfb001a308006020aa403e4100008b1cb2cc800a08000ad0762788008080085d0091d8802e08f71770000548018081e6b9000084800e023b700030,
  0x22b2dc02a8080580f0015c48280b495f4007837005c005c0800053a761a480044defd4002408095b1004d04800e07ca480024832a8000100800425b4d020801808c169f000030801e080022300e874819e0803055003e28814004583800ac08000950268e0803e110ee40042d1bb200010032040002651790c0006080022308005b30112a9001827a388002e62427c005c080138100b84c8022080116f00a62080321d19dc00280802c770005ac80b0080275f001fcc801208153910010588034198fc00020080068500bc0080960659e40016c8c38800680af62ab000008800c3ac64000b80804807018d508114095718009e080551b01102c83100800bfb00374481b80ae674007643d1900014090308006c025e7000660c542c002208048ef0008a08038080055732c99081ba0800c9100501c81f2cc78d800029d1fe4000c,
  0x830eb30000708012080c0470069f483580f615c00a208000e9167e98813a0824f550002ec8058080e40b00540c801410ef94004e57c970004007581000180802849006ba08038d46870000a034d7c0026080b46b00763080ac049ab80042228d8c0026080d7bd0011c8801045e418008c0800b5d004c30805409c358007e01b604007c08083e7000dec8002084a30002a088322d00002c80a804af24000a080db8f005f28815c17bf2000b608004e10a53ac805a08007730332c0801608003ad0139748396080078d70924880200eea18001e0816211000784804c0f9ec400980800acf009574800c1753c400822cc148000c8bd550002c080ef9b00074880240801e250009d0808203686400a8082452f0007148242cdd6d80052081be29000174801410cef4002401cf9c005a0800d030088d0808408001e70500788094080135d07500080ea,
  0x80269b02a19080300803d3f005ff0806c0800a810050d880544d885001241d7d08000e080011b0bc62c80160800449007bc0806211bb1401da0800ce3015ef8802408020ab000b808010100f20001e02aec4006202d8e0007008043a9001f80821008957eb0000608174023bc800380883b73000028808e60b25c00c09b550c00c60800935016e6080082b7690000c1e95c800300800e750050c88048082b591000148800ac574a4001a100e8000a60810f0d0004d484100801e8901ad1480180800d2b0066dc805a01d7b0002875c96000020800ceb001b9480340800a972b3c74802aa59a20002c01d228000c08018b30037f0827408179e10005b8800208172030005b4801207822000420214b40006080008908002f90343f1002808061cd0003c0814c080a02100021880100800481ad55a8801e087433500009c80867206400094181b18001808003a10e1768808c,
  0x3b50a4000e036278003c0802ce30008b0812c09eeb801d40800a930120708040080649f004b3080246f9bb8005c0805491000bb0801c080059f00f168801e040e84001270c2a8000c080006507698080d40d0148004c08007c3003540806608001670800239037e250020751894000a0be26000e40801c33068178811a08349370001d4806208069e50128e080280874b310000f080480807ded005880803e080189b00d72c80d6080040708005cb005d19000208003fb00e72c802a080130705920080b408014cb13844880580b5338050c05f3f000460814a2b00018c80140803497003efc802a022fa8006c0803761009ef0803c0383f8001c0b9dc0001e080017f00972c8014083f2390000dc800a08001fd009df880120885a5300009c822a0800779052cf08198180000d47ad608016080007f7eb5748048053c7c002c0cd567b000004800a0d4958002a08197cf0008348002038320001008040310013808068,
  0x817afd00021080600807a65003cf081ac0800259008b28828629243401d42bf2840008c4160c001e0800bb99dea1880720f2624006c0801f9d0aa9b480120803085001a68805408b45000c40800bdd249348801e080a765001cd480140800095063254800401fd94000e0801387042020801008005fb003a8080440ce8a8009c080564d0005c080040807591008718801a08014bd2d6904805a0807faf00ec3080a2080028113d33c80b2080003d15c19880d20800241579f9c8036080153d00c8b880200928e80024052210002a0e9074001c08011a1001c5c806803f2ec019002eb3c00e0407e94009c0800251090db485f494d5340016084596700025880260801393004c3c80040a8f54003e030c58006c090fe0006a042e04006808155b1000124801607a4f00018080444b000720802a50bbe4001e5a98d0005a03d464004ed62a80001e,
  0x57cad400240800aed30beec800c08004250194c4806e08000a30999d080187f910000541b94b80018087f70f000058801208017b90064648012110f60002208029e903660c802608005d1045b508012082cb4000467392c001a08044d70006d080060800a973756ec804e080dd7d0002488084343e4000121c9a5403900878ec050808008e101137c80d4034b04004c0801df50015cc800823767c005201e52800322c2144002208071c9002a90804a0800d850016c48016080079d4c3650800c08000c50193c8800c080357b018ea08038162d30001e08a8a40028195dd4004a080183b14533080040800419190db88054080098f00e0a0804e04e69c0014301934004808eb13300002c8028562d1c00d2080036d20f0e8800c0801da500204080320850c4500019480ba1fde48002808000970459488180b777e800148f3c5000b808000610ca50080d8,
  0x2f930400060800ef90065a080d80c5df00086080b9a70001b4807e02e2e8004e03b1c40052080628300f8e880b6030b3c002e0802cb300e160802c0a698800060ccfbc008208002d701a4a882c00a956800d0080a37b00025881260801ec700c38482e8080096bbe18d48086081bb3b0001d08024085485f0000588006ad7824006410000bf0569ac806002ae0400141335bc00840801ce1000874805a0800281006710805208002f501baa4806e40111000540801dd70821788046081758d00009c801a080417b04b62880240800fef002a808016080143b03db9c802020d734000a907200001e0801d7d060c6c8054085213500024c8036080c3e30009f0812c0801af30112088192094404024c083621500005484a41399440002cfdbd00084080019908002d702bfa900060512fc004606c750004e080008b0711548006368688001208070bb00042c802a0821cd10006308012,
  0xdb30c000c0a5b6ef00000c80260663d0002a080009d13ad7c80122b2fe800280801a0500667880500801433069cc880d00808680008099b0800b439209001540812479000138806808458e300006880a202c5fc006c0801231051f5c80a8080475100085c80c608011a700f3a08546080628d000aac804808000e308000fb06e7bd00160944e80006080038f00aa1c80720800239024a0880060b3334006661a0d0003c0801f010009d880183fcee800060800a9706758480360800cf10fa1d080183cb70000740801eef03f7a880ee0800a8b070fa4803c08002814922f4828aa8c8f00012046fdc001802cc3c000402aad4001e0ad808001e090554b000024800e2a8540001e0e5b74001c0809c7f0009248248080003d080031d0603d500ee080521900066080da08110d7000d3480e80a64f4025a1fad58004208005d50334dc8004105ec400080800e4b0025348010,
  0x813df900041c80c4156924002006a00400cc0801d39008954808812816c00180bcacc006c09459c001441e624000c08250b50000a480120800b8d0038f88042835d14000c08000957674c480660800dab001580800a080006b080011504ca35000c0525cc003220cff0004c0803e410017e8800e77ce94013c08004a900df5c81f208000610800199217fe1036008134d70003608002096bfc0330055e74006c2092c40048094714001c081624001802e2e40048087e08300009c806208006fd00d32880240800db717c1d080185260a0003c038ac8003c08703970001708006019e7c008e1fadd8005a01c41c0018035634000e080274d07f718805208057af02abac83720a158000d87d1390003208009550255348036080175d0e6300800c0802b3f055a08802809641a70000188056ab438400d6080b107009fc0809c08003fdc74a48802a,
  0x360c20027c08041210039c8801e10b8240028300000369588c80081f2b2c0070305eec0006080026b14b860804408020b901e5d880465fe5fc00b40d9aac054c0803dc100b8a4802c08000e513277c800c080438b039b0c805a38f018001608194e90003b4801208002230079688050080027715eac8800a1cb09c00143e4dc4000c0801c99097a3c8058ace66c00aa08005291262e0804008018fd0463e080240800e5d000f7880720800757002c7c807e08001992c0bc8803242c494000a080037102d3c0801e1f3fec0002081428700038080666a665400e208002414f1370805413768800ba08005030121ec801808016bd0d833c80080801a69001084803a12af2000025ebd6c002408001df03784c8048080013909129480480826e570006d4800c030adc069a022188003016156800620800fa100b75c800c0808b930001dc800c01bdcc0090d7db140018,
  0x961b0d000028801e081bc9100051480302295ec00368da8a0009c16083800280801e2b015858801e0801d4115fffc8038191da4005e0f30f0013a098fd400ac08000b511ca84823681e6d800b80a7b380056d1162c014e030d80017c080c4b7006a58822e0b907fd000004800618c6a000220803b9f000774808a08000950fd45880260800dc701fdbc80964ea130000c08031b1002af8801c080783d0039008024080135d0168a8804a10f76c000a0b1390003c22d68800320c3a18f000004802a080ac8b0003208016080153700861c807e083512b000768800c080022d01ed2080f2080d66100027483640804a45002544802a080329903786080f2090dea300003481980800b650040b4808408043ed041be4800608041e7000a28805808016e10ef148800604f85400120803a6702f2f8803808030c70020d8801008c890f000018801e3127440042086808001e0915c0300003c8116,
  0xc64f8006c6242a0027c080181d00b41880a80800edb27b6e880020800a6100d76c807208025cf00fd908060080096b1f2910801c0800c95005478802608003b9041cbc801846edfc00640d8bc400080f9a34002408007f700d36c800608006fd667e50801208074b10025c480160804f49006000808608498b90002fc807292c3300096aacaec016e086b0cf000068800408000133cf6008044d75a78001e66dfb4006408216490000b482ba082b57d000100801e74da94003408000fb0acfbc806e080008308000e95ccd81001604fe54002a61d70000a86d5f3003540ea978024c0803ec500f7b080380e2c0000060802b13099ae480060f3ea80070029c58006008126ad000498802ca7e1500034080040f08aa388062082a3ad00050c8030080351d00107c801817dc7c00b202b1d0004808195a30000c0800e085d58f0000bc802a080032b02cbf08048080cd5b006740806c,
  0x800dd5077288802a083e2190003a480224cd490002c038488000608007db0866cc8070080130d00aa6480e608007c908eb20800a08000e500fb048066080a0d9000cc0808a02b584008608000c108002590180a1007e0321a400b8087ebd100002481280823edb0002bc866608003ad0843f88006180ab400120800065080058f05a9e9004607c31400080a2f1c001608082f100192080bc0803e1100d228801806da9800583fed1800420800e71001164800c052a1c00302a30240054081d12f000d44806c080005922f25480125a59580114080004f181e0080309196e00006080614b01106480240800407015e4c801a986c78004e080008308000c10544050060080015d273064804c083965b00030c804a04c4b0005e0f7a4c01400b5e5c00b808019cf0170f48186080010d044f2882d60806e4500081c8060d675d400140801ca5020e6480242a3d84001e53e6c0002a080d15d0008e4803a,
  0x80063d11e27880240800ec3028d1080367a91cc002029cb9c00d0080b5fd0011ac80841b3ec402100835d050000fc81c41e413c0018198274003c1d18cc003a08030ef000c1880140801003002630802a07badc001c031a1c00083a0994002a08007e114a800808802d930002a08005990574a480aa0800dfd00fde881240f8d000350080062b0ecae080160ccf5400921ffc30002208006d9002874808a08006494d122880200c296800060800641120fdc802208003770049388024080cf89002fa080ce08012b91c37bc811e0800f9500430881a408007373170408008080085f004cd080240801633000ce8802209b018700000c803208057c5012ec0802a08009f702ab0c8012170ba8000a08290990000fc809805a80c00541026ac00820800f0b0038e883b61b2ad4018008236a700038c81ae01b570001808017f503a860803c080406d0202f8800c47e5300044,
  0x8008052b7b2c80203c82ac00280802b6901b7bc80080803f7d008c3c8046080045d0075a8803c100006b05b860805403e7a80054080069d00453080500801c1300cb50800c087f35b00002880280800871020e6880660800d79016c5c8078165ec40074080229f000c8c80460803e63063b8880860802593004234826208000ad9839e880ec0800d8d00709080188983000034035e38002408098c3008bb0806e033a0400f008006d9004894814a08005650d570081f874b2d0002e0800a490f990c816a511ae0000608b76c008216ef3000240804847038c88806008008db01a478801e14f76c009823166400100251dc001e0803ee1000c00805008157a50005e08016230514007a04db40002e0235a40002080b7d10017208004c901c8003608865c000e08016e5035ad08228059900007c080016104405882d629ab34004e0800dcd00e7c080200aa6800004,
  0x80011b0341348062046ef8000a02f6f400021d9200003c171268006621259c005801bfe400fc05964c0348080006b134754807a3af1900022080122b00bb14813808005950bc55c80123006a800380803749045338800627ab14006408024bb00b0f48008049274000c08069df004c54801c07157400200486d40030080401b02e55c802808000b308c094805c080c941000a3c803c080806500026c8016159af8034a18ae640090168ea4000a19e000001a20c0e4009612b5a0002e080210d000744801e08003130a2dc88008080120d0702588054aa9b70006a0804e350014ac800e67c5e000c02a566000047d76d801d00800b2906c5c88024082f70011a08001d301df748040092eff900000c80600800c0b2798f480a21dbf6800fc080009508000c1028ec105d20c1abc001802117c001808496cd000124801c,
  0x397350006e08066730004cc80600e510c0006114008037608025b102e11c800808001b740687c803408049970084e48066081104d00010880143916f000700800af3034fb080120803ad5004dc4801a0fd058003c08070630021a082200800b23028da0812803f6d00036080022d006db4826405f57c00240800af10a4f9c801c1b50dc007285ace80024080e09f004d708018d491000050cab6e0001c52a9b80030031668001a124444007608001eb029688800201d5f4005e08000171c39f880ba4a8b3c0164080007f01eadc801808009430043dc840c03e4cc00124ca4c0002c02d458002e0e63c4004a89c188002408026690a4950801e185564001608051f7004f3880cc088089300009080180800107080015d014581000e02137403b8081abc30000fc806c08008590414b4802a08005a7005a1880744359e000763f1764000c,
  0x8118e500315480369489e0001e19712c002e08030d10035b88062027554002a081548d000250801e081e77f000224804e080abc1002338801c200b20001e081bd79000654802c2c9a640130096c0c0192080057705b9c8807208014bd003594800e0808fb7002f488084035c000018080068384bfb0802816278000920800101032a8c802808001611d2374809808016d302ed8c8034bd9fb400500800a13008b0c82560804a6b009ca8801a03c5e4005408036e900d1e4801208000ef01605880181e1ac8008a0c5d4c002a3259d0001001f950000e08fa70b00001c80465c99b801ee27e93c022808002d706fcac8244104b2c0018cb9994003608000bf037ae880244b8f1000060803ea101b06c806208020770693e0810025c3e0003008009250039008008080bfa10059b080286b562000840801c271d80988080023bb800c00251380064,
  0xbd0d80014080069d07d050802208bbc3900006c80140800a31253c64805a08025bd000a70801202b144006608007b50b92608022081d405000d2c801a2e74c80004083e200024080281b0197e880cc11cac0009208008c3dd6654804608009eb001ad0806e08042b50010ac80c41c2f3c0104078d84006cd4c15c002e108bd00032080041b1e481480400800607012dec828e080226702b5f0820063a810019031917001ca7433b4001c080009708001196d392d003e08020ab001b28804c4d81d0002a080085d01b33c8054cead8c000e035038006a0e5b6c00240807183000834801875819c002c0825b0500073c8036c59d08008e01c8e4001a0e6de8012c034760003c0800cc700138880781141a800524a3a54000809b69ef0000148066100003537f678802a08066eb0061548154c470c401082405ac04620d3068000e,
  0x8003d7014730805074e4b000540805b4b0032d880ae0801279111b6c807e8efc3000dc080127d0c4188807e08006d908007bb0025bd000e08026290160a08004179ef8003201b764011201fa1002d0794d3002cc2df3b8000c080064702a5808028929cd0004a78077c00ea080856d0082d880720804fb700395c8030081ae270001cc8016080f293002f288044032690007008d6c25000030802a08002e700fc9c80ae08070870009c080c80800d870a8790800a08018df01586480240957fdb000024801808133c30004bc805c08003470815ec80180800b89012d34807e0800dd519064080043b25a800540800e2f167370807a97bd6400306d7354000a036018000c081e9cb0000f0805c07aea8001e1c939401780800eb702004c808c06fbb401569d83e8028c0ebdd0001e08002570bb734800c04aa6c00860801669002b1081ea08035bd0622a4809024609c0012,
  0x802e0d00d824803c0aa1ea900000c809602950800060800a6f0087b480a405662c0004107d3c007a0820ba50007a8815408014b7085f20808c280e3801a4080017b01a180805408002b308004690151d9014808019b1021e88803c23103000e6349e3400d8080046300a1b48354189df4004008be4410000248024080006703e9f4800849e7b4000408099fb00a254804e08001a501a8b0804e0800dd5001314800e3e9f98000c080c9370022a0809a04efb400242d08f4001e08004ff003648805401ad000068081c8e90000d0802e3eb9d400fc08008238ef92c807a0803eef01328880160567e400da0f653800d21ec2e4002808001070101c480660719e8003c08005bf06375080606e2170028a090ffcf00001480be23c5800152124a8c0006093efdd00001080600824b6500113080160818be30006b4801e08030850013c880068299140024080b63300048c8042,
  0x8034c9048a9080c4b23e18006e08034d3009eec81e64a72e00010080016700f000805a08078bf00056480c299e9380064157b0000ae0b45ac005a0800833098b508216080314500e91c81ec2a9c3c001a080074f89e568809608030d10083cc80ac0801e89002a0c801e0807f4b00118880a80831fcf0007088044080016105e760801608030710041648014119b94005a0800529016cd88112080794b0011c4821c8c37240030c4e534001a0242080018027488000c080006508002f514c2a10010080b9a70003c0803e1ccb640034531bf4024c08052150010148056079a0800240800fef1574b0801008000e908005c9025711002c16ad6800061cf3f4002808016db01118480260804e850011f080847b3d8801680801c0911244880b2124cbc00aa0800ce338d4a0805a080b1b90066a4807002f3dc00b608863f500002081e60800647021bcc82140801f1b01c0d48012080403f0088988006,
  0x2a10800781d0b0800720f1c2c000ecbd9b8006ab2ac7c02ca089f700024080094902b1b880140805cc90004a08018600890004e0b06bc00842599f4000a08004b1016188808c152fe0012a1219d400a825ccec041402a414005c08dfe3b00004c80c4080319901ae8c80260801181306788800c0802fcf0223d0800c6c503800884b2c28005408032630220e080300800017080016112da41001e869d5400200806bbf01193c80340801f9900935480140e25c4004208ab011000050801e08004c1040934800c01bdac001e080047f00e6608034081df770005e8801408be50004c161a4801e20801bd105fe54822e080333500570881a44d91d00072035234005a08071db01535880e40abcd00012080032b00f1cc800a0800239007ff880120800751060ef480240869827000024803008013690effdc805a030cd80012081b14b0001a48002,
  0x764c0801741bfee0000c0800da3002528807638b0bc0012089c5800380807bd3004b08800a08018b3052af480540dee1c0092080b131003178807216a9e400280de744004208095bd001890802c3a4ed800a0080856f00d3988060152ad800500861cc300003880dc08001d3c0b9408008080125f003c10803a01db14000e080836900cfa0804608003a1005cf480ae4409e8000c08003df00726080ea08017331cdbd4803008fa6d50000248056080351d000c40800a08002d7005bec80062a5a60005608567850000dc80dc1362e402c004e52400dc08089ef00207c837e08f679700001880060329dc00140214dc006a5eec0000020809d610062b4803c08001af00b59c8024020f5c0006080132700b9b0804c080003b8790d8802a445134000c01c7c400b40800827001fec8068080085f232034802208008a50155108030080485500f8708032080398b00413c8022,
  0x803f7d0468b4802c080207700ad6c800608044f900f878800a081f0670006e4800208000c10476308018100035f0a4ae0802e0801df90e694c80785e4a0c0008c88a140022080557900510080122629ec00120800d8b274ff88042a3ad3c003c08083350003cc81f8080132706ff24800e0c93d000340802a4f070c08801e0a119c0042080009701df88803013a298006e07634c00d20c1df8001008013073d12988008080332f05ca68808a0804a2304397c81600800ac1006a74854e08645ef0000c880280800be900250880080217e8000a54ea9c00141ac62c0016080001108000d382bcc10018040350007e08116a100012c80020294d000600800cc70013d08006080370700338c800a36e0d000bc0ca108004208007cf00985c801e08a9c2100006880a2080758900341c800a07512000540467e8004a0775f400460803c89017c588312038ba4001a080006b07fa80833c,
  0x1000043080009709fbe1002e08075f50095dc803802905400520800035088a70801a080012502014c80100802beb0055bc802408006858998ec801e0802be70007088048080052f012558806208000df03a7b4800403bebc000e01df2000340800161080083300ef8900f208041cb0009d4843e0800805002218829e0800fbb02046c80240820fa50000e4801a085655b00032080040800ce500b208805a50a66c007408097d90003ac803a08003df18c768800c14e0b00062080cc9b0009a4800c118fdc003a0c3de000540930c970000188012bbd58c00de080035f961758802a08003b3041f1c804e564b28000c08011812beab080060801af302772c8002521080000c0623a80096080a31f00a40c80d608093dd0116d0807469c36800402f0448004a08009a90076c4822e080013901c1388078080dde9003ae88040080268f0042d8805a7814f400f008047c302af84837408082490006ac82220800359004558804c0752100012,
  0x808f990096c0800c0800841200148800e08003f102554c802203ead8000e0e3c840012a9341800720cb8ac001c080066501e4bc803e0801cc9106190806080ac500058a00e00007e07e6cc0024080c07f004d1c80200801a1100110c802808021730b0bec80620800623831a58803a02ed34005c080a18d002c748030083e8db00004c816c08001f7080065b00b4e501c2080adf300cd80807ec24fcc002a08012310ad610803e0800a93004dd4808a0800305277ae0801895ae50005802f640004208069d3002c3480249942e400140fc98c00d00a116a300000c81b80800b6f01b68c804e0800d6903a660808a08007794b671c801e024b500018080075754e620826808000e509d410803c0ade98000208010c9021a3480660275a800340800f4d1ae1a0804a0b59f4006666b5c0001e08016a900139c800c0733f4005805bcd4012e81ce2000d808003770190308168,
  0x80385f00099c80540804d5100d86c801208001fd057bb8803842149800040800277990f00803e886cb4011402123c0004282384000e12582801e6088e1c3000034806a08002dd25429880909469c8001a080160f04054c80640800139015c0c80480803cd102beb4801208003a90055c8808408128390009c0815008047710029a082b2080371b000b4c81a00d311400241471340064080975b00038480b408000430800083776dfd003e080748d01a5488024025c4000667f5b0c0012080018504537080180811b0d0009a0803a08000ad0800233029965001e08000c125fcb080300848a8700009080140b568800a2082808d0001cc80129caa80000a0803611001d9480060245a000420d7c1c003208003fb0acdc880be08004450870b48072081294300019881760803ea104087c807002f9f400440802681004afc811208000b5044a60813e04a22c008a08002d70063f0804a1eb2c4000c082d81d00036484d2,
  0xd59cc005a088b8550001088050673e38021cbfa85000d8cd118002ce0802b5500570c80320802ff90033808016080137b05b194816a85018000e4080007108bee88180080147101c178804e081cebf0000c4801c083f7c002a0257d000140696e80088080010f071e38804208000a3080025904c26d006008556cf0000b4801e608628002a08003370358d480120801e71105360800c0801ec700328880020aefd400281e0504005a0802fc300dec0800e080460304de248022080040707ffe0824008521230002a080060e79e400506d4114018a08009eb02202082cc07b30800180800d4f08d3588004082de1b00021080083514c0001221afdc000c080089b001c0c80341f16dc000c03051c009c19e18c00e008007b515c424843e0800fad0232d0801604b3e400620803be100a1e0803001aec000fa086373f00006c801abfd5a800240805c7d0250308046,
  0x802a250081d884d0080e053004e5880160fba3c003816108400be0800dc9004dd0801808267e5000fc0801208001e70bdc84800681d410005009cb719000010804c114738001208007b503248480020801625002b10800a02523c0014616ed40004081683d0002ac803e080082900d9d0801c08709f10000488054ae5df0002008008c3008690801808002872fd620802ed7e7c400142d92740004074e44004a08018f5003880800608008e101091c80220800137041010800c08003370536e8808a08001cf01d0f480060234a8009808167cf000ed8801c085f4f500003081220807f13000bb4810608002a5679bc080480802dd30007b0805624f314000c90397c00720800b23033f08800a10000970739d4803c26a3fc001a08022871386e8803629a40c00180801247015b8c800a0801d0909b1a88002080163300add480be176268008603dbec000608004a900aa00801c3b62380006,
  0x801835000cdc805e080368f045708806e0800fd90d02a480165c6520004e08015370021cc803e4a06780066080089f11625480c4080be9f000234804202115000380801d7b039bc0801876e97001141cc9d80094048fc001620800a3101529483c808010af0017fc8094081a77d000ffc80606193a40006081b671001158801e0808e1500e04c808640937001f00e295000085b46c0002a095d1c00180801b4f04ae248004080af0900075c8098080883d004b14802208790eb0000c080125e2ef40062080244304a4e8801c0801dd7003c6080ba0800125026a9c801ade2b78000c080136904d0e08034080019109ee38800e0800cb50b66cc801e0815a43002860802a080023b5aa294803a0813f990001f880380801c9900176880220800115026e8c800c027024006e074450007808073e500c1c0803c1c9648001c08137c9000150804a0807dd50001c480be08008331b168083d40412280058,
  0x537acc018406d94400020852cf300004080060800f53009f74801c080988300f06c81e208fc98f000028805808010fd0158e88050059f18019608078d9003f3c81d6080046900c37080ccafa15801c60800dff040df4800808018fd04f63c80169a43100014080015b01c768804e082fa55000104809a1a2d88000611475c0008da68840004080009d040c1480086593d400663c90c8000a080d427001e0c805003eaac0058038cac00720836a55000090800608002dd83421c80300800647003b34813a080b3450062b081b483e7e8000c0800e9500339082120818397000c94803a080c5950029e8803230cc6402bc115fa4026c01be5c0004080080f023a6c803e11ccc0006a0809a5500d2b4800808206510001c4802aa700f800281a0fb8003c0800455435e408062080269b0039a4800408003a100dd1c801eafae08003234951c007e080e9690002d880ba,
  0x8006411c37988012026dac002a0800293045a10800408000710cdd888030029da800ba08097cd00489c802008007c30098e480ee081ee4d000108819a16f0f4002408445fd00004c83e2080727700046881920800f7f012f84806e080033d01515880400801e4d000f488086209f8c004208004a303fcb880400800ac100754880480250080068055eb8009003e408000a08d114000c080340f004b3c8032122d980036702ecc004609ffc000420803c2901a07c80b60820e1900049080100667500038c5b3c0003a31995c01400800ed118573480340a30140092080006b216c4085da080808d00050480180c521400240800ef9001584804214b710019e08021f1002844804252e4b0004a088c909000034805a0387680018080991700a8c8803a08002f9007b0c801e080055d01abf8800201a7dc00646426cc003e0843fe700022080fa682ee40050,
  0x8ebc0012c0800c25009768832a0bd6b4046e0801d5d0013c8801a0802c9f000bcc803c0806aa300125c809021e9140004113a54000210c8e00012080164f00145c805e336180001a080fed7000214800a0800493006d6880380800dc700423880185e1e28003c080d8cd002ea080820801f67014fac80020801ecb00c2d8801886af58003a02298c002003fc0400461ac208000e09cdfc007003c7440014080560b0247fc80400782c4002408001f300972c805402fc64000e08005571814188004080059f0bf850802008014cb00c3d080be0b7c5401440b565c02a8080259f00070c817e08007cd033ae0800e0814a0100013480ea0803d850092b0804c022db8013408003d100a6d0801e27046c020802616c001291140000180800107295ad0806808384a7000100804041358000425cd144000e0801391198d6080460824daf00036c8026,
  0x800cc710873880020dc03c001c080028d0ce49c80206d03e400280812e0500102c808609119eb000010802209c00a900000c800c080002b0770c4803008005f34c38cc8018080050b00327c80480a71240026059f980012080b25b001414805e0800065070ab8801201f7c4004208003b926934080a40904b8000a080144d00807c800c25e0e400800810349004304801213c8380054238300017a0823e090004e480d2086f69d000178860c11bcf000188b24600018548cf000060c9fd4006c26ab2c00ba08008db00cc68804608014e715bc1c8066197940000e53c89c01020800fd1001a20804c08006f1055d58802a87a17c001808017272b9d1c8026082bb55000148801612da1c00320801f7b01aa2880041c86600018080079f043b30800208007550b3ce48018cdfb4c00100801df5002e74809c080099b01da24801e0802cef0039a8805408015c12c5c808060,
  0x9ee50001a0c031c006008019ed095dec801e0280c00076085e5c500015c8024225e1c000208001070a04d88018825728001013dc88002a08000350534b4809c1e1bfc001e080008319f590810a09e08c06c63c9f7000900800397019630803a08002b310089c8014100dec0046080564b0107e8807208007c30cb36480720839ce50000c080665b280400200803fcd0059a48016080037302f838803007213800560206e400600800f59002c44802205e7e8005408ac21d0000308044533d88002209901a500002480120800359009360803008008bf01c9808002093834f000034818608000c108002b31052b102be08257c003a0815f4300018080240801105003a68800208aef59000064801208062ff01f930800a0802a4f06375c80363f96f0009c053e6805c05f58e8014408030a3002b90806ac908c400026cc278000a03543c006e08026690129888010,
  0x80c0b300032c80dc6af88403720f37f800080354b8009c080006108002230a5f4100180207d0008e2cdf240044080803f003844800c042e7400600801e170ee264801c080063d008964809c0a57a4002c08a9a2d00004c800c0f206c00300c1ed4000c268cfc007806c23c00760809ea1000ae080380878ca90000d0800a080009708000a3081a15005604abf0000c0e59780046081810300078c800274d6b8004208001c90172648028080215b03fcb4802a08a66cd000060802613072c006615b038002e96798c0018080013d015954803803b7c4014208047230046c880c00800265080062b00793902ea20c0fc0214080031d0050dc81684df094006861b17c005a080094d01ce88804e0836f550004fc80064590d0002a08037d5039cec8016021c900006021c840032093095d00002080720de64c001e0806c000100806b110088208018,
  0x8007ed038a18803211eb940046080913300a1b8800e0805b2b00d70c80280f7284007808002a5112a7c81e8c76cc401380800b6f0029e480dc081427500017480cca178c4000c0801edd00317480260807d1d000368803621b3cc00060803275003220800a080003d59b2fc805631fb20001008000f15ed580808c08019b1004d08805e0819dab00057c802c080020b1a321c80720845091000130802a0811d5300025480c4d243bc04380801fff001e3c80cc2779d401f808009250f7fa48084080507100074480080802f2902df5c802a032870000c08000470522988006147af4006a08008530041588024032910005a01d2a400a8c3b97c004a01cb9800060347a4000462ddbc003e0841a710000b8800a9e7b1c00aa080006506e8608036083285b000094802a080909d000e60801607107c00444489b4000c080962f00d1bc80420830acd00011080400808d0d00acb081d6,
  0x1e4f8000208003b90800871003e4501083b02c40006080065b0adea880ae0805e850004cc803601f150001ebef09c004c08061c70258e4802c08041150035bc800c080efb3000dfc80ea08031430006c8804c08000c10585c080540b9658001a02f13400300800cbb02e33c8006195808004e074f5c0016080050b0ec5b0801e08003d101194c8092080085300523080e80801475210900819a04d764000661dd40000c08061c9006e7880586c1f68007a3ccb8400d6087a129000048801a020a94004602a558003c21fa20002a30000036fb5fcc01a0808b5d0055d8809609e73403e20e96b800144d43800066282dcc002e08001df09fc18803c0800a3130156080540802b8d0020b8803805f488009408328550000608006080042d0800481007a3500920807aa1004ab0815408000891a7e58812205c83c00220462c000442af1b800ac080786d0074a08024,
  0x800623028860802a278c4c002a1e59580038080033b17985880341e1c20007208001c123e0d480240806d0d010fa4802008029a101a98481ae3db13800060317640230080229d01cba4804c0802a6b002b2c8044038cec00163061200042027bdc00260800d690012108004060bb80084080127915dd40802408008c3016008806205a944002e08053470074888096080006b054f8481e00ce97c02069c862000942441b8006c081f93d0012608038080ca7f007690807612abfc00b6035dc801184a911800ce0abf7c0034080159700cce4804e080086901e9d88026080c81100205c80242d13e4001208b56d90000708096080004f53dbb480e208004b10aad608174c084d800140804ac5007fd0800c0815145000338804c080017f1553a08050087547500004080780f8b3002fe0805b0f000bdc80a8080493d00219c804e0801d530d75c8826408026590975608024,
  0x934f08000c080cdf10032a080120872a910000fc80380811041000bb4800ad5f978005a054fe4001a08001cf7a2f10800a080adf9004c2c802aa4d8b800087d7aa8000a480a4400b408004cd01ba44800e3f65000022176e44005c08000a7024004823e0801835061ea8818c0800abd00ad7081bc08000650955f880320801fbb01f11480d6ca828800d208060df001f7482520802f09012d20801e080199314348480a20cba60002c0289e80006080141b15aaec8024080232700166c806602e6b8001e08afcd900005c80302c6a8c00660806727000940800ab0808c003e081bc710006d0808a08000c508002dd012f0502d60202f00028080103d010620802c080110b00551880762c487c00ae08000fb01f200801412881800060808dd9006c5c80160800b470116a08206083c2e10000648294b7a9e4000c0806b8700d63481140801ddb0023fc800a040728002c08aba910000408010,
  0x808d0b00b10483a008001610161348012080099b7c08f0802a087125d00003c806c0807ca300048c8212081c7d10000e080b455632802be08003a164841c8090080bdb300310c804c0fea24000e08001394d385880580987480050080092f2f9d288010,
]

theorem S0 : RSFrame.seg 52999775000000 52999775997902 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414155041441011450551450451511450555451055455051555551411455015455511454411455455411451451455540541515455455454550401051451455440555551050451541555051455451451555555415451451450550455555515455454551555515455454551555511555554510451455555554551505545555551551555555415555551555415555555451555510455555554401555445511555545554511555455515555555454551555545415454555554551455554451455555515551554555555454515450555511555555554555445515555515555554555555515555555511455555555555555555555555551555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999774991808 0x0 D0 7511 = true := by decide +kernel

theorem F : RSFrame.finOK 52999775000000 52999776000000 52999775997902 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414155041441011450551450451511450555451055455051555551411455015455511454411455455411451451455540541515455455454550401051451455440555551050451541555051455451451555555415451451450550455555515455454551555515455454551555511555554510451455555554551505545555551551555555415555551555415555555451555510455555554401555445511555545554511555455515555555454551555545415454555554551455554451455555515551554555555454515450555511555555554555445515555515555554555555515555555511455555555555555555555555551555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999775 * 1000000 ≤ n → n < 52999776 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999775000000 52999774991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999775 <= b) (hhi : b < 52999776) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999775 52999776 RSData.cov b hb hlo hhi
