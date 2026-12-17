-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065454
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:24.648677+00:00
-- url     : https://prove2.me/submissions/26d077be-4ea1-4086-835d-676085415eaa

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065454. Every even n in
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
  0x5de10001e1f98e4000225ca90005812e100009203dc1c00400da18400200800b65007b7c808a08350a5000088803c1ca0f00024083292300005880240800fef009700809a034cbc003208013d50623d880646907e0001e080e1bb002f64803808008f5034c94803a08010a3361380809c0800d4f002a7880320800ae513e15480220801ec7002a608060090120002c057908005a081f2290001b483c0080286700081484a40829d070000dc80360815e0000a0800e35002604801e0801d2301ccb0801e17c6dc004a08004b1004780802e08077f300eacc801e080130d001638800618a704000c04b15c003c0811da1001e6c8062521f98001c090627f00003080500801c33015d30800c4df378001c08000a75831a0802c463198003a08012d100288c80320802f830118f080404a5ef000080327a0001c0806bbf001d8880201214c80070370ae81628,
  0xc6ac8001405d31000228d4cec002a08073930002588002061d5400a6080049d14b308800e0d57940042080c49d0015088066080130d14abcc801608076b5000570803e0806c29018974806408001f702046c808a41ac48001e0804219004c44801a08009d9a15178807e080157f00863c807e0895d000a80801ad704d560848a080ca7f000654814c0b597c000c080240b005dc4805e08000e9011fa080b40813559001818800c08005810ec9a0808a0814263000a2c8074053eb400060312b8003c053f2000365bafd4000603ac7800b408007bb0f7a80801e12daa4000a02cb50000c08007ed75b4d8806e11eab40066085acef000070800408005ab077c28802408016b501cc208006902b44003e09338800160800dc700a38c823a0ca158001408001910273b085a0583fd000061a7fac00460804783000708800208004433ff0dc801c122eec0066,
  0x8000a3016c608034080374f004e1880a808007eb002418806c080014b08001990b2ad101460eed7400100802c090008ac806c08020c5000864800c0e5e8400320800d3f02ca10805408002330800337008a8900d8d70ac8016008043ed003e88809c183d80000202743400541ca684005e08015cd00a6c8820c181d0000fc4f2d58015c0815c8f002ff0800a89b71c00021dd068004c0821c61000960803e202274001e029468005a08080ab005f84801608008db01c578801a1a221400161c084800320800d01002c14802a0800061080010f03dd31001c0804a0f0005e8803c0809cf10009c082c6080006502ee3481060811731002628803ccbda500056080033b0b721480be0801ce10063d880e00800167017c4880f61b6f340076028590001e32c4e4002a080011908001eb05bfe1003c080026508a40880020800bf55f78e4801c080092b001eb48018157bb40012327f1800b4080df6900171081ec,
  0x913830002604e674002a080058f01939080ac17e7b8020c080158300ef20813c38689802e4080038b20a8e081e40801bc50015d880ba1f3c5c0042019e600002093699f00001c800a20cd180026080760301426c800a08001990f8a48805c08015f7000fd08006080003b25b31c818a08203810007b08002bc8dfc004e12b0f0001c02032800020c154c00289f471c001408031d5006f9480780801877002fcc800c0803659000d2482ac0df834017408b871100001480400801acf0011348006080438b0056b8801e056acc00cc085d5f9000054801801c974005608030fb000b488010080001f080078b082a290386b8c59400460800233020f408024080010708001fd04fb19002c080a0db00d8a0800a01c6bc002a08f8f800120803dc90018e4800c08003fd2d951c809208b718000408032b300489080784d8fe0008007802002b80376f0002a08023f9000e24801e,
  0x800053080013902b879000c4a2b300018024de00008254930001608182330000fc8050086111500002c80b8cf44ac000c11ef2c00686e5214000a0800cfb07acb8851874936800d808a4c57000098806a080038f080051500a26d00360800c0703091880300811b810002e8804458cff000640800b290015188030032aa800a2080d1bd0014dc804e0f58380020080c3d300395880167c047c01280803d2d000b248024082301b00037480183be0540018aaab1400240b9f9c100000480520801b370008e88036080010f00f60c800808eab402220801eef00515886000cce38002e0805e1b003b4c803e08002ab00dea0802a080313900abc4802e080151f001d1080149304b800223bdcfc0042080000d355200c014025dc8004623a4ec000c0451bc005a02208000120a3584000e082521d0001c080e2080495501d13c800e08006831909a0801c0991f15000018803c,
  0x2596240058c9020400a2080285100820880560800ae50017d4837008058f101980c808601ae30002408017c90a20f880227a561401347d56ac00240bd28c000a08d78af000060807408008bdbcdb18801c0800cbb3f4b0080507353a0001208017bf0137cc8016037dd000060800aed1cac0480b001e044007e080009707884881f8d73af8002e086a69300003c804e0800107048b4080d801e330001e082a2770004bc806808123eb00128c80520e3760000e0806d7b00211c803a08002650071108110080b0510007f08144897ef8030c4563100004053538004e08040a3017124800c080a699000234804e080d7a100016880260800bcb0019f48028080217300270c800213b7580004080a1a50002708060080004f0800191591691000c0802467007cc881be1417cc01380801e2500661c812c0b494c00340808867009cfc806c12267c001e107c28002c0801591001de0807c,
  0x6f5cac002c0800355004a54814a080103d0b604880120b4bbc002aa5d0a0000a04ca1c01140809e2700846c8054080022d0077648074b0f91405aa0dd7c000bc0813e8f0000f8800a07bcfc001e288d98001a08045110136ac8036b3ea7800ac0802da1000780807a49fccc001c080076d03d374806e02ebf8001e08421c700008c800c081999300068c801208034d301130080480800f4f09d130808e0a4c7c100000c807808005d501d58c8012d0bb40002a0247a4001e15af500050080006d024350801218cf5c001c0a6c5c00fc0800745002f64817a080d2f100124883aa080017f00fd1c800a47dde0001a080747b000d048058080138709a2fc80440453bc008e5cc688003e2e0bc4011e08002bd1fc020814008000a7a5c9e080300367c000ba477f4c00580801085081d5c8060126294001422d18c0072b3e150002a,
  0x8005570046b080b4080071f00acc8803608005ab00621c8020080026901a234819e0a97000108c38e70040608143c30012cc816a2d8570000c080091dacb9e8800a080044301104c80aa083410003a08568190001a48030094455f000024801408c16400060508d8005e0807a4b000d74800e29dd70004c080393d0005b880ea23169c008ab577f0016a08093550006448070080214101e75c804a080060dd45478800c1d4890001c08000d3015c78800c08000ad03d68080686b56d0000a4b9fb4016208005c904e0a88006080063d1d95ec8018080288100179480360801c2d064650852e0800f9504f2e4803c08014cb1314fc800204efe8001807d918007208001751e940480460800fb5000e5880e60ad71c0040080153704c52480440f80fc000c05cda4003c045ebc002a0800c9114da008022080103f09444c802a0264a80008080427d002fd8800a0801d7d0138b480c0,
  0x6c4cc004c084c5c500003c801e08030c702553081bc8ce458004e0cf54c0002080007130fe6880d00805b190016c8806208024cb00148c8036d30378006c027df0004e57e02c010609b5980002424664004008fd321000024808c0aeb4400d20678e80072040a5c00c4080095f0419ac81621cf2d8002a68af8400787279740012beda90023a080016702ebfc800c0db21c0056046f28008a5ee92c003c13aadc00060801a17037e2080280801c81003210806e0800a7500a24c80640804adb00152482c408178df0002ac805c34667c01d40801d9f001c64810c082fd850004ec80c8d26b6c001e08080ff0112608018080044f0038f080540800cb5002a98806401b180010a550e64009a0504a8000c080038b00bd6080f803ee300118083ea43000600802a069c6c0078080035503a854803208002e301a5188004,
  0x5d0d20009208ab1b10000948024081cdc300007c80240831f2b00008c80300801ca30085dc80360802185141160804c08019a90a1688802a09a8e400c8086e02900008c807008005657939bc802608001cf0863f8800a0bc2140096119ce800960800ab50dd784809e1a2b5001246872e800e008063c500e578813e1a5b2c001c0804e95002cc480140825055000b2c800ab830f8003e579764008e08022870ecdc0806c05c1d800f201b17c004c055e9c026c080015b08c6a4804001a40c00bc07accc003a0801a2d015c488014080083f081b00803401ca58005a0803bf500312c800c080059500552c806208009f515d5f881180951075000018802605f8fc0066080296501fe4081f2d5e0e40174080de97000df4813208002a5008d7080106c4a10001e080006bbacdec801808007b500d5b480740800a8105937480b805ec5c004809b85c001e080091d095a60800e,
  0x80009508001af03a891003c03be9800120802359000e64802c5621d400605760a400a208004090187b8815c050420000c080003b076e0881260801319000bec8114904dcc00040805fe3003c0c809e080040700a51084b0190c7000c008004fd360070800a08009c75d4fec803004ba2c0012050898002a0800ed10968dc802aa01bb0004209987c000c0804897031fd48042041010005a0844bbb0002ac80ae09e6400038313390005201b7ec001e080041b6e6c70806e16f3640048084acc002849034400429ca410003e3fe0e40064080026506d8e48102059a78004a05ec340010080014b0e92d4801a0812b35000f80803a6640140026100001d50f8c080a808006ad03c6708132080097149867c80a6081574f0012c0837808039b300b7f0818c5228b801f2be524c0002080007f18a2d0800a080268f003894800882a6240046,
  0x10ef58000c108c20000a8c7b1c006c0800337026d9c85c60296f8000408068b1002ca08014082ca67000058803c080665b00fd4080240396e8000a40ab8c006c0800557d4742c803c08220250002f4804208001a30a7550804e08003e5009f54823008e13e900003480104152fc0014084084700059c800c795be4000408007bb05d93c80360809d610006c0802008002a5265480801e0fe704001808005930800683004c3d000a08000fb282900802c080a283000458803c06ef9000100800ae7014250802c0f16d800700800b511061e8805c080010d03b1e080700342c006840818143000e28818c07db20007a0476e4000ac284b8000208003d734bfc4804c0802b9900221480f208000c502dd48804e080aeb9000d9c800a080064d04c008802c031250001e080474b000644802a08002c50e980080280b3850001a15c41c003a01d4d8005c0857539000050806c1445780034,
  0x190f7c000601f6a800cc080a75700020080882ccc7000e4080080fae367880cc0fce70002008030fd004610801c08107f90003188008046d4800580803a670029288020080028d00714880287b3c4802b47a8760052643d3ac0032081b5c300019080040824bf5000d3880560804ec100058c801206efd8001894bba800280820add0010c880500803805000a1880669e856400e4100006781e564802a08006a34afa7080060801d951bb0d4807608ad50d000018800c0c5940000e080374900266c803a0390f0001e08021d7000d7480200433f4001e0adf23b000008802808ba2d1000018800e0803e2f00041c802a0801fff001f1880280800419080059900412900320806673015b6c8004025eb4001a08004930fae3880ac2c4090007e3852e40086080024102025880b225f1ac000e080055700f4b880760d773c00bc08022730006f4801e08000c1080022d185999007c29ac9001ac,
  0x18b1d400160cf21000a40801dd700e63880400803fe90034988018080233300bc58801aa840cc0060082103500059c8072019760000c080050b00fc58805408023dd081320804ed6a1c400760802b5508d0188048080570b000a38800c0800d010021f0803c0c5928004222a57400a20801147007dd080da0805387000dfc83785efc9c001e0805a7f000710807e08178e70004048040bd3c0c000215f1d0001808dcbdd0000208216081a5c300112c828e0800f290397b8801c08000e30a91a08018084b3b5000030801a084c4c50000dc80180805c2f007d748010080a3db00021c801e0805e73005370802a080011b080015d016e0d005a08006d3003be88012080179500362480120800f4d0fb160801808027c5001110804408045490008988040081ed850003788018080002906208880180800665058f0880060805f5d001f4481140816a810016a480120801a3f001cb080d4080d727001648805811b6f8001260fb940018087bfeb0000248050,
  0x2b79ac003e616d78001206a154008408007eb04ddbc80360491000004080801d000be88078080605f0063a8806e064bc4004608002512e24e08008080103d001310800c080090502853880605a6638002a08001a595f09c8052082728300084080560802fc300633480d28a1130057008005e7006c7080cc21f0f8007608045a30037bc800808003a111060c801c08012af02f994800e08019b1009728803402ff40005a080059f0037d4801a0a34f8001862f218000a5d2d9c001202d930003c0527b800020800a6104c1cc800a0469e00030cb2200000c080139f07f668807408001cf49d900801c0809b77000648811408000df22d16080ec08011e7369278807603a68c00740c197c007630cb580032080146f003ddc8010082e8cb0001ec800e080c9970006e8803a06d9d40408130bfc00c0059fac01f208000bf080016f015a81003ea11e8c0054,
  0x287cf400480805071022a94801a0353e000280800aa9b8137080502be850001e080178d006bbc80668b6b5800347977c000260b775400660808867001a78800408f169d000060804808010f10366f0806c08043b5004818815063bbf802c60a635400f008007730224bc843c021a1400c208005170235708010985fb0003809ab0610000208024080157d2f57d8800408001fd038970807e2ff01c00622fb0d0000c08031d5000d4880360771a4001c21d77c0050080f06b00278c80420ecdd000409f6ed0001e080082109aaf4800c08024df001a94803602499000060c357c00087d9fb400760807f5b000d98822446b16000ca023e74066c08017cb050394801808de4790000548002081b91f0005008028080046304623080260a268c002265b8600062080068317d2d480189905ec007ca740e40018ad29140078,
  0xd8e78000c08000c1080017b079e810006080109d505c64800a09bb2000060800de500339c809e0801e4d0355788016091cc69000024800610bc60001808040eb000c90800808051350387e0802e080015b080024b087cfd010419abfc010e09538f9000020806a0803367053c4c8008485a2c001e080163d0a61008016084595f000054801a1a73e001fc080017b0782e880a20806fe900021c84ec081bda90000b480080c7534000c080028716f5bc80640825595000f3c80c60807a110043b0800e08f240b0000448076080387d002058800e812eac0030019fc4006c080ca090002bc801e08115ff0023c88018038b48001c01d7f00066080972500027c80180800805001bb48048080002b08000add132ed0062085f8eb0001c08028080ab4d0090f0808c0979a8004c080099b3e8bc0813e02a78c009825ba3c00f008053f3001474828623c41803aa080002f05311cc03408447c100021c801e05aa50002604d3540040,
  0x800eb718a80c80020801f01046828800608004550067fc800460d4dc0030080e8a90001448014040e2c00163078f00044072848004e080c42d0001f48028081328300030c801e080072700ac8080bcb237f8003408002570090608138080501b00747080d8645a8000502102200042af7edc00180818e87000404808408d9663000014804e29b868000c08020e702deb08076080042702dbc4800e1b8c68029408a210f000040828c03d54800603b4b880014081f037000140800a0f02940090080035b9e5a64801e080043f080078d003b71000808002f900e1408010514da00020080022d0b64e0800a08172e50001a4807209b02d700001880380808c7b00453880f001b7d800a022dd78017008f37d50000388006080349d004f94805e08025e10066f0800c080d6e10003488162138ec4004401edcc002a75a3d8025615a49401e2080035f63bb5880b201e2040206,
  0x8022670add20803c08001af0134a8801c080c6a10003f0802a080013d08001bb03acbd001e0808c1d000a20800e118a74002a41e970000a0ef8440080d7c4ac000608df23d000010803c1a6308000a3591e400620803b9b01d800817e08023a71121348080080fdb70002a4801002913c001a08012bf1063d0801c08005b308dd9880ec080092b0450208112081280500014481ac080240b0eade481620800061062920802e080099b034c74804a08031f7003670800a02645400303c6384011a96a1e80018122bf8002001d0d8000a080eaeb00047480e408005819ce814802a080008915d3f8803c080061707a850815e0bf3ec001c1efb640002206d6802289455c8004c0800b7b007b30800e1815c400a624d578002011a05802ec08018d10063f083c6298d0400442c5ea4000a08f5c8000c0803127003690802c0a8416b000008802205577c003c,
  0x8026050017fc80400800e4b040cec8030b9c43c009c08019fd0825e48002c576c80034b0484000080837c630000508082046bcc002a080035b004578802003873800e43e1f10016802290005be0c122c002a08000fb0800161014f91001e06afac009608006831ae868803c080243d00a3d0803a65ad8c001e0db1e000060807925003f6c8054360cfc001a08bb7d500005880065c663c004208000c101db78800408003fb007020801205c9ac002a04f8480018025bd80018080051738a828800c0803d7304ce3080aa0802813073d8c80106c84b4001208008c3295ed8805a0800aab56975480aa08031a902dad080a0c5d63000fc0801139027858807ac905ec00a67fd598005408009e32fa9f0800c0818ded000678805003b45800fa082f9530005048038080134f00206c80a834fcac043c08ab3400060801f490d6c80805618b7c4005a,
  0x80064700990083680808981000af08316080096b144a74808608466ab000038803c8f3c80004008000950c0000802c0802983001768804c0800a49247830803c0aad1800540febb00014827db8000a08010a31842fc804406151c00489ed2a400168a3b70002630fbe4006a0800b297b657080062af294004e08221a100010880080801391000b6880220815e59000e34804e38797800381d834800160761c400680805747029f9c801c192dd40042da4f90001a01d5e4001cb23bcc003e05e168009c0f7c10002a23acd4012a080085f016d2882a002f83801205c6c2803aa0800c4104ebbc80060800ce5005608802e0ea18c0050080183707fd3c804809b98c0012080039705f078800c100002908000610de6a1001e08083330011548016080661d003888808c09882bb0000208006081fb6500026c806c05cd74006475765c0098,
  0x179c4c00200812f790022ac802e2ca03000140800b47002ee8803c01f330005a0812acd0004cc800a0877a11000138803c0821eab000510803e547d24005260ed90001e11aa2c001a0800833295600802e03470401a03da824003041f94406be056c28004e08037490004448006b7342000601b1260007258a844003c08065ad000534802008006df01723c8082080078b0070808014088bf8002a1dd71c001e08181a90001488084080184301f240801008001f3360f60802a9b5af4000808003350df804802a590de800480c8e7800885d25c80030680418000606f27c002408003d70800581009ccd000e1beee8006c08000e505d920803a08001b1119a5480260800455005de0800408e6ebb00001880600801ab1001848800e071164000640be9000a0093ff0001408020ed006ad8800a08000f101862480ec0816d4014e,
  0x100001f07339880780800c9d03739880c66972e40014084bce500013c805a080195b00106080543ad3a8007e989984088e0853ed900022080f6080bc33003734806c0807bd3005f0c80280800f0b001f5c803008000a3080015d395a6d002a080172718aff8803008006bb2587f88008080336b053ff8804630bf34002c0317ec001c08006d9053304800808023dd000de480348d3984000e01bc5800040802dd300d35080420800ad914951480120802329018bb8803c2a24f0006208048970074a480360807ded000ca0801c0800cf710171880264412540004080095f0ec0dc80a8093114008a1fdd3000021e3b6c002a066f9800282212380384080006d08000d3028f810440107600001c2028a8006c0802bcd000b70801808011690036c08006a16de4001a5d3f800078256310005a0800dd500256481a8080664d018e04800c56a1bc0068080019103400c80360820b4f0003f88016,
  0x80892d000244801608008c3016b6080020800a7b0017b4805a01adb800361be704006a5cfb08001208088f3000ad48030080289702844c80540806ef30005ac803c69606c003008002d702382c806208001f71077a08028080089f01c4d080b4034a5800360c9594001e064a40001a08004ff01dac4805e03cb10007408d3fd900002880186859d800040800095041bb080780840c3d000240809208153b9001834800a08015cd001968811cbc501001623084f4006c4d42fc0534080486b00ccf482a0a123dc001010ae8c00300805ced0005c480180219b40020bd5a64000608001cf080020b00d07100223aa04c001a0601a800040800e2f0064b080360710dc0006c903a800060800337967d64802c047654000a080027709ab60800e03625c0022080166f11c1c080209f1700004c877c38001208034190011f4806008038e1003e348006,
  0x82049100096880460802501027b9480c0080010f08004fd027235000eb16ef0008e05fa3c000803e7a4014a68269001aac750040276081b49d0000d0844804e66000209fa120002e59f97c005c30891400e808001e7014f4c803c08018b300e64c8008025e04001608aaf8001e0801a350045e4801206f2e8001e2d954c002aced73800120810279001a048012080003d080064905b4d10018080051b0896a080320805d3100596c800a10cc680038233918002a0800ffd007f6c80520808fc9007140800608135e90005c480b4035de400323987280034080037100a50080440800871001bb882da080426100b8a4810a0800fb3031df0800a9efb140072080049d229d88801844da38004208114eb0002dc804208004550dc98080148a63e800c6080ecf300013483840dc87c0034080015d08001af107ab5006c08008ad08457c806208005a70431c0803a527afc0020,
  0x80023b00ef88802c0800fbb0065b0803a08020630403a480024ae5080024080181d2589b080340809d01000e28805a6d046400d4025e5c001c0803daf031cd480d41c099c00240803edb00071c807008001672ec98c8096080101f0029e8801408000e56b1b508064080380b0024a8802406a8c000029b91140028080052f2b4cc4804e1a38b0005408150c10031c88104080083f005860800a080045d54f84c802a080fa5b000228800e080504500b74480061165f0003c080018501866880400801247006af8804208005e703978c804a968e0000f40976e090000188212082662f00005c808808001e70b8eb482be080002905d228844601e9d4001c08000978ee2f4801a06e590007008009050103b0804432fb48002e1962b4000e0800e3b0d5530800c0800d2d003868800a080013701253480120a9bc00002080d4e7002f4480168f55f0001e08001bb08003350086dd001e0f5598004428343000fc,
  0x80002b0785c8800408039fb00bac08014987e18003a03fd740056080a5e9000a8880ac2cb32000da08f11c00180801183002d7c80f076aa8c001c08004cf4b684c816208000b30901e08050080089f0038c0801e06bc14000608006fd06bb4880ac0803605015c608012080050900b2d48044c0697c002e080c1190008288026a9958c002a20af28001038c4a800d210b51c01167e7f2803a801cd780010914ad8003e2e824400600800b8d029c24805208004e10116e8800ea865d4004c9a2e6400320810817001ea0808208013c300ef4c801eabdce0006299b33c014a080002f08000592968d900228908bc000608003df048498807e08025ab0058a4801e08003472cca008030080332f03c12080240817161001308803852a0780028051ca800364167cc001e080677900045080840b8d58006c0800161025a7081e2080122900779c8262,
  0x802a5f0b1f28800a08002510294cc8018081a96b00027c80200355c4005402f43400220a7ef8003c080050b076560802a045a5c008c0801ce1000bbc818a01aa60024810c0d00042080e4230002b480ca08001cd04b3488002b74ccc001c08001eb01101c805417de340018080258100381c8084267a8c003c71db940062080187110456080e80800acf00b6d081f4080004f14250880a05c32f8015ea8b6b40016023c4000209d2c800040019b00007807e4b0007e1753bc0038081a02d0001048012d9b680000608000e508001a301ed1d00460990bbb0000188026080215f0262f480760844f290000f0828e06717c01aaa5b040019a41b7fc00ca084dd5b0002e881926bf85c002c08002cf2d997c8010080078d002bbc80240802e19006a2c800e054638005403c8f0001008120df003bd08068028120000608115f900136c8006,
  0x8022e500118482bc452c64009006dee4005c08008c303785c804e08006550299f8809a0800ae5254334826a080009d17ba10800e0667640004080473900032480a408014e30015448352081dd77000480800c09cb88003602fb14001408036e3000cf48048080dbcd000e2480280b4a8c0044081ffff0004fc807e10e430000a7da24c000e03f7c0009c182df80018032408000aa8644402ca76d070003c3ed9a8009e080002f2af634800a08089fb0052f88096080276d0008ac80a2069c78006e08001fd2cd6148012ad7b68000c0240a0017a03a46c01ce08000c1015f50803a0801faf000bf4801e2be8a0000e0855b9d000034804602e038020624c16400d8080286100137c82b80806a93003334800a08003b90548b88050153b680028132b88003c08023ef012210803c136278003008038b70130c88032084155d0000748006,
  0x801d9f00322080b801b690002008f6695000010801c382578004808003e5154908805a07a574001a1a3600003a01a48401800801ad7007b2480c808009ef9e4d4c800608001af010f7080cc08016a90036e88052047d0c001a0802fd1084f8080f408010a5023598804a08000e9081acc8028081304b0003e48236044918038e080db730046a48072080165500f558801a0385b400940861cd900009c804406c67400280801e250277a48044019e14004608021f5053400800e08966c002e2c14f8002a08002bd12e18480a2bf8590001257fc2400262871800070080004908000b30b946100f87503b000f40e227800800800191041b18826a7b6ddc00400815d63000174802608002d70052a880348349c00020080106900bf8081121457ac000e080015b2e30c0801c01d538002a08006fb0082ec800c08000bf6ff27c804acf3d28001608044650061bc802c,
  0x2892fc009008072f50031a480380805d170030bc802408001af049f34800c15f614002a01dae0005403074800480857c800168011bc00240801367002ff4803e080094d5b0748803a08000e504ce2480840805e9f001b6c802a01a77800b00800cf71811f880d603b5a403b4033c84002002edcc009c050f4403d00ba3e4003c08006fd4d96ac80540806b390039548020029e3c001e4d6c00000c0800115094018805873c0f8003e08a04cb00003480663936d000463d419c0026082e625000ae8805822855800480f220800840800779078ed0800e05426c0018baff5c00606e500c00de29ff6801e0080349d008f48800a08075eb000dd48018080040776d9c4805005e07c001819c49c00f402937c008a080335f002b98814c6e09e003180806ae1007ff0802e0a0b54004808016db014b748092,
  0xa3d248006c081058300062080340801c4f0208c8802a1521b4007e080a55b00082880ba02a1a4003844e54400d608004a30032b882b8080002f5bc908828e08000c708002f906876d00240886f5300003c80080800833058cf480a20833fa7000050802a08006a10422ec804608007c3002910806c0804ee9001ab88360d9c2d8000608000a708001150229d5000c08c198d00006c8012509b50000e080020b00956c80061e1ec800120801505000b6c80720801da7065e40801e089aaff0000bc80780801a87066494807002634c001208052ab005f1080920985fc00467066200038080174100247080300800dab0040d0813608009e380e194800208114710005208018564d10001e9132ec0018110c2c001208008050fa5a0803008017a5005a8086820806341000edc819a4936b800280901d710000188006080010f0b32a4800e0800d870c2f30801008000d308dbd080860800cfb0144148042082ccb70000a0801eaa0adc0040,
  0x6c7970001008051c100339080180800af339204081e82216300184080063db9ef3880c2081fc19000274822009272f700000c823c0a927c007c04fddc0024080e6d5000bf4800c0249e4000c0d6ee4003202e28800240800f590022108048430d8000580e9f70001250c8bc0020310894000ad1800800e6080153d0dc47480d20c8758000c1384f0007e085efc100002c801e101158027674ead4005a08003b9004898866a0812be90004748048080bd1d00228c80085ea2f4002808043b500c42c80182cf154000ec9a8e8002ad62a7c005a86b5a0003c0804d8100fb188016080023300705c800608000650231308020c2317000280801edd00f5a0806861943000040803fdd00049880741d8de0001808015650019d080342a93d8002a93f87c00321fef1001d80431a000380800f170138d0803c,
  0x95506000900914c002407033c0013e0627440028041904002a0800b9b9a2ae08030080c42d00234080182c0610004e081732d0007bc8012093690001a08010870010ac80240802135011b8480180ada4400180815edd000314806a08000593ed420802408001df00bb08800e93aa140042040da8007008000bf02761881ec080090501008080bc0803bf5027938846c02f9d0023408009d90167e8803c04e5d00078080101f08f6a0800e01c70c002439e81c0004031c4400121a7570000e63eb9400420802c1701be90801826f50000640800a63002178800e0806bdb00032c809008399970002a4800608099cb0017f080660c5ddc000408021e90048b4802c08001c9011bc480060800959ab4318805403037000720812eed002434806c039d3c00a80819cc900043c8064080195b038184800208057d100a98880300b689ad00000880160a1b44000e,
  0x36834000540803dcf000d0880123cb16c001e080755f001248809808020b100b22880ba08bf02d0000348060084c29500034480060809b45002008800a08004a903a6748036080082303ae78807816579800303efb08005c0800b2d905d4080280800359016290801208273f100024c806008033eb037344807e080066528fe9080560800a99007d3c80703d697400745d9e140106080008b08000c1023af102580800a750a28a081040800d3f656648805815c7f8001808001912ecf38801a9231a403d0080021d306f84805078d05400120804229000b60806ca38b0800180800515030338801290e4f40016032f88004e082973d000bac802408001af00906c80d20800115080020902cd010054080031d026a18800824f83800b20800137017e7480320884097000080807c41c65800de3a6ee4001a08001bb03e87880460800edb4fd72480087fdc9c006608019cf1b7e70801608016330035c480b40303b4045e,
  0x515ab400384fa56c00281c27ec001821f2ac007a080550d001190808a5cfc8c013e08a160003c04dc3800be0b960400480800137018234808a080260b008778804a0845f590004ac826a0804a6b003a6082464115d403240de0a4022813db8400162f4d5000080800175015b80808e08013c300246c800208c420007c052cf8000c08011d11745d0801408003f10077d88030058b58000408000e371d6c080060800119021c24802a144ba0000c09c1c8000c01b570001e080560b005b748032080029308cbf0801c05749800840ed330006008032590195f0817a5caad4001e0833b9b0001208068080033d1ce37080be080025900c0fc80aa08003fd14044085ca0f3cec007608005ad3120c0810408038650008d8801608379f30005f4808c080c6a10032fc80220803d0d00d9b08032038a1c001e080007f08000e903db71000c080036d0193e8801c,
  0x33120002001a720000a01c3a4000808009d905f584803c14944400f0080f31900018480dc08016390a6bcc80240361d400c8c676b4004e134528006a01c2e4008c0803167003f74833454f1ec0308087d55700005c802262feb000ea13cfd400120a6428006e080ad4000a080187707ee288014a3b380001608011d700851480080b5964002830771c000e091e080010030f480068120c980040227d78003e080079f004024800c080184d18947c8012092f90010825c8a001325201d402a0080232908b58c80a2052768038e08000e50465fc824008012df055a64803208000df014708800c08004e10043a080240805beb000328802e10dcc400241fd04c002a08011f50043e0804e08001e725d1cc803008089b3000504805a0800c0b0023d0801418a048002e08017e90594e48044080c005001bc48028,
  0x800e170034f880a20803af300789c80060802681001908832047447800166f89ac004403b5cc002a05ae60000cacc108004239163c00a008022a30b32ec80320800223039fa081427328dc00e6080099b0218908310080008b085d708086080009702fa14802208000c738346080302e89c00020080065540298080120808699001b44803a080010f04522880ae04698c001e0800bb78b509080380864d510000e080184b277000060801c2b000c8c801008003f1145c8c8026121aa8002a46ca3c011e03c2580398080370700660880700815a99000a08802a0818ca10009fc808a2d9570001401dbe8001273eca4001c080663b004d04802c041b8400240800295024f4c81300800fe901c04480c0093c48300000c803629574000960805c4700af2c80a42c91dc0028080316d01c5cc803e0814707000580807e080265300a58c806c0804045004fdc8010249abc0036,
  0x3bf934004e629370005428a238002a08049550480b4803c1169040038066b0c005a08024c50456c880e808db1bd00001883440802e070176808096080033701a9e4807006db3c017a08002a50ca680805c08008531c7a28800c40ccf0000c17f978002829cd48000e0f9b44004c030e4c0042080071f0334508014080016100ad9880cc096bf0003008002090a35b080760800821c25524803008012b9040adc804208007090d6c20800629f16c004a21ad8001aa08013f3045fc4840808ce55100003482140802af1000abc81fe08004ff13d9e880300802069001a58807a080727f000c348006055f7800160ee6bc004e0805639006f90805a0800167a30f5c801467802c0012081e521000c508090d17b90001c0802a550088688030049398001e180000751f33cc04a1a5cb8001e100e7400b20802f8300b8388044279aa00022082580700009c8012,
  0x1ddc4c0016087788d000060802408002e70d9de88042080009701fa1c8024080011914d0fc809e3b3a7000364443ec005a080eae5000610802408009850050088006266944009a07a62800b0078c28007c0800a6f01acd082180800c0b066fa080a80819d65000d9082281446400204080035f184868800c0804897000d60800a5dd8cc001a08006fd014a5880820985a400aa25960000520a45ec0068088220100010c8172022c980012029f340078096e70900000c80240801997012b0480180800dd5001e84802a0801271022e78803008001510736f8802a0815e4500150c8030329334006601f3f8005608001cd0c84c480ea086f75100018880d6080581500f6fc8006080156b001c508054080033500b62880688a2038004e081fbeb0005b480824b9c180084080135d03a9b0841604f4b4000c080083f017d2c8048266d2c000c56fa740010092439f00003c803c,
  0x800883001c98803c3831f0001e08004630e0cf48144080078b0158dc80d8dbdb84004e08001e709816080200800c0701b62080300a0240003408006231bbe08800c08000b308000c1a284c1000808006cd5894908066472514002a0802615002d70801808a1a0005423bd18007608477350000b4803008000b50194ac810413499c011a0800dc90207108372081406500016480de094b627000010837002127000120801f7503ccfc801a0a1af8001608005f30db2f48014117fc4004e082f04500014880060800d7900ea34804c080265900099c80020800a390dccc080100800a990a92608006081639900192c8006080b303000ac88030a1593800020813a99000b2c800a0873b0b0000f0801205ebe4002008001d30150f480a80800883004c84816c080071f8e947c8012029d6004b008003fd03ed00807a380ce4000c05f54c002863a23c00b0080012508002a100f6f500e81c5f2400d207ad300062,
  0x3c2994004e08021c10009d8809008039dd059fb88008022d18017a080c1e100017c807808006d31c75dc81204e007c000aa10cd000a2080045d03a14c801e0f00f0004a42bd74004c0800101707e5c80c0081090d001aac801e0815d310015a8801e0800b9b06591c800c0800a750023c482f40805da3000834805a0818283000ac8804a0890140018080a12f0004cc80c4080dc0d0021b481be0554b0001c591138000e02a6dc004c080240b0039cc802439e49c0018080055d1625ac800e0809539002ed081ce2007bc007c08032f3000e0481b8024a64000602bba0005e081ee93000eac803208030cb08e4c08048064690003c08010734bf758800438745001f4285868007c0a431001a01089b0001c08005577b6738802a0806037005cdc80060514c80008080083300551880462424cc02de0800137199d60801208006bb0a24cc8004053b140006,
  0x81def1000648801aad288c00f6c234b800342406f001e808057130003208046080777100209480023f82d0003008001f30241d0805e081989100048c801e0e4498004e36d01400080800359078f148090148a240004080a76b000ccc800c0801e4f03384c812e01ba7000d008000c71693b0801e043ddc011c0f30f402ca10be78000a083616100009c80780555fc000c358a04000202373800100800acf987048802a1d606400a8388cbc012e4bb7980144080088301438081200308c0005acfce2c0012387e08003a4f0eb40072814230002a1a5f5c002404eda4000c02f15400060800ac173395080385ec66002100826db90001c0813e08018670018748040081b22d00069c8054080be21001b54802a080017b0123188014047ae000160ae5ac008a235aa0003c08242b3000078802a,
  0x3fca400a846a75c00a2085026300036880900cad38002a1bcf4c02aa1227c0006275f10c069426f33400120805507014e508006084c64300027c8006d21188000e08003fda59bfc800a18bc28001a074b84000458194c001a0270f8009004c918000a08003a900d1ac805608062fb000b4880461f7cf400080816d29002d748006080065505b39080286eaba000fe08135fd0004ac800a08005cb1ffad0807808001cd08001f70083a1001201cc8c00020800dfd0c0f68806a0801b9d0174cc8086491ab801f6083a4390000cc802c080015d0389bc80f009614c00244d84cc000608022f704af60800c080dc6f00018885a60802ac50060c4801e086181f000200800ad3dd24002008027190bdd1c801206021800185014d8006a2d7f7400180801a6903275480c00800223080050b0074c500060804f63001ab88012082b87d000264800c08000f108001f7031bb5008a,
  0x6ecc4000608004092b1d00804e0805789001074801a087208b0000d0800c4d352800fa15ccb40072030e4001642ebd2801f20802a8b0012ec808e080032b00c73883b40800c0701e810800e11b56400100802c0900f51c8006080019106d9f8801a05d7dc002808021d700d67480e40852399000174803e08001eb009b008012a91554009a02bcf8000808034bb07f468805808037f3018fa88014080398b02d5c0806a080001708000d3319d65405408a9df90000548006525a38008c081afe90002e080121013840046086368b0000308062080358d03cd0c82aa08516730000488156a4fd2405760eebc0002a3950f400180803e41003a44801801ddcc005c02888c000403147c001a08005b3011ed880220a8114002a191b80000e04addc0064083bf8700006c804a0800cbb215878801e08115430001e480480816b830002bc802abda3d8001202c18c0054,
  0x80017b0164a48052080019901636880f07034e802460800167080091d00b995004e0289e003360800977ab9edc80080733cc0006571aa800180800bb9001aa88006080007f021f4c80180805633011ffc802a0857d6700026880729cc9dc01f608008bf2d8a4880c60804285025494810408003df04ad04802a08001e70800265012021006c9ad888000c41b450001c0800a21001d58802a46c29c007a08069e3006dd080120815c23000d0c80760800dfd0016e081e008005ad0191a0801a5efb1c00e21e7e18005a645fb400201a851c000a08220c1000ae08066080004f129dec806808001b12f368c80a2080326f02ddc081de0802225015c6c80b006984403701686e400240ab41400aaca5d780018080010f03f6288024037e10008a08001df99941c80f0080b8d50004ac801e05a700002a1d6a64001c176e8c00380802a250063bc8004cdbfe4004809ca2c0030,
  0x8001b108001e701d539002a0800d850dbdd4804408004ff685114802a0a11ffd00000880840803923022fc0804e080037300980c8076083d73500016880a408005cb00475082d00c007003a6aefa4400660829a970008e881940fc7f00030080336b06c1f08010080057737cd70801e5aa7f4001e0800de70043c8802c3bd040004e02e004000c2d8e6400120800c252846c8802a0809a7500406c8012080786d001270800a9a01dc00487b0a14000c0800b51029484812602eb7800a4d1bba0001e30842c004607a2680008080068529493880cc0800011360250801c080033741716883143b7ef0006408039bb000e888062c9760c002e024d080150108ee802f6080a897000314801e080064d1f6a20801008005e70063008008080406d024a30801c08006cd0036d8802c080003d0e462080360cdbc400a031974c000e08002930a4978801001f188007a0801727059a74803c,
  0x8002810a6a888020082ea47000118800a08001910a305c808c08045af0013c4805a643d18007c14f6d000900882abd000090802c1368c8000aab6fcc001e069be8001408029d70199c0801c081421f00061880500960e19000028801850fa880108022708004208002f963ea448076080458f008478802a08000c5234e7c803c08043c7044184807802a0fc01520e74e8001208026650164cc804e618cb800ba02444c0118411e4c01da021b40012602c88c0174080153700123c8164080782b00150480540818c4900106c80d6101070001408009f500cef880f61835a40012080050b1b0938802e899c7c00604d1edc003612baf0001847f700006e0800dab02ae5c800c532664003c030be4005a4c83e0005860093000380804b6d0019c0802a0801c33000f1480340c542400209ba214009601dc480010,
  0x60f6fc011c9dd96c00be9ac1e800020800745003154802eb93ef800683f5c480004080002b069930800608010a500444c804ac8053000160806fcb008034800e0812ce5000b0880a608096d3004efc801e0801e890385e080020803995045604803402910c00f806f3f403300800d69044d8c8004158214007e0803ebd0004e080140a375a100000880600800167035fc8800408005d10028b0801408586e50001d880341829a000c8080083f04001082b6080014b037ecc812810000d30a1a04814436df0c004030003c002a08000f18902388012befdf4000c0800175c70c2c80e402ec2c00140dcacc0018062cbc007e08942c100002080041ba818001e0802467005094804e07b840003e578c840048133174002e83fce8004470da1000d2091a840610080026b08002e302360501e20804d2901143880c408001af0417c080200809203002a80801c,
  0x13a104010e766370003a080ace1001224806c2a68f4000c08f34c005a3e2a28001202574c002677bdc8000a080032b0baffc80960804f4901cd28802a0e775c00022764d0002e56514c007a080080f002bc080520802db5001614802430acec0078080102b01c08c80845aefc400f2080254b008948805a0443bc013e08001b141052880e808005ab89002881ac505fa000580800089037bf0824008013ed0030308068080072700c22080540800371007e5880064ff07c00100b0274014008040a90084dc80781c0f7c0010080094f6b9874804408176450002a4805263f15000080800cb30044008010d1e1a000080801ec7027590806408000fb1b3828802a08020c5005274801a0800bdd4fe98080640e3238011619f2ac00fc080294703beac80ae86dd4800a0080149f0865f880683c3b6804d20930b65000024801a08167cb000670800a,
  0x80102b011350801803c3e000280803b59036d50801a080003d056be4805e0ec52000b0084417f000140804008000ad04734080bab32be400325a773800721e0b240010080060d012624805483ba340072092ccd90000188188459e0800a21c4944002408092750007dc8018ac346c00166076e0001e08001d3c11094803c080100f068364807830ac74038a0800b99002328834225bcfc0018080b49d000c54808408001374a7aa4806c08001670213fc800c0c3d5c0008097204000c10f41400a208000e308002e30165b1004208016cf00acdc803612aea000b20804be30032dc802c10a23c00820c2fa000241000007080015156c3b900e008006cd129f3880060800a9f005384800c08004cd5b318480a636f0480020068b2800302a8c4800660801fff00b7ac808201df8800080800b2d01ebf88136080079d02d6b4807a0800239097928826a02dc7c02f4,
  0x800c0713c1f081724ce7a4000603fc00003c08003b900d278800e0f1d3c00365add000004032ce800300800a8500e62880020b7bceb000004802e3068b800d208001e7080021d024205002008285f700010482d002fbac01da0801ead03c10081840642780020080565d007028801808013190059c8800a0808acd00ab248066080531d009588807808000c762c208800ccfb7600074061d3800b402bc70002a0cc394008e0800a1305df60804803cab000380807ced00a460803a035d0c00600ce1b40060080019102ca24805012604c00461566c0004a080015d08001cf011e9d01620a8831700000881c608017a5000f0c851e10b460000c237ae800280800aa901b768802408000b501d97080480801273070c208048080010d9427508006512cdc001480ee2c004826ec6400280800e7d08202c80020453880028353f8800783c83e80074,
  0x80092303c87c80860801c550231d0800a06f2c4000c0a009ab00000c803221dfa00022080db250001148060080007103dd7c802608003f502dcb080300800905002b7081fe19148c012c035aac001c292194009c214c14018c080008b265d7c80900800f59137c948288082bca900027c818c11a894001a08034f1014e18803c08000df080025102c6e10010080159b0c06c080260800d2d48928c800a176d60005a0571bc00aa0802cdb088198800a6b8614002c08019fd003fdc8048021104011e17a660002c080012500d7a8809a0803c6501404c80f008001fd018c0c800e3c5a88000a32af9c0074239584000a09bc28003e081fe5b0013c4825c03d1c400da081da610007a08082bd78b40050080153d290134800c08142630002cc80225782e0000202173c0054080fd9900092c806414897401760806c830007c0811a08001bb083f2c80ca5c59c801c4,
  0x8026c306e0e4801e08095b7003838807008320800300812c1f000f4880300808e7500043880d2198534001203fb700188080011b08002b3022061024c8d48680114d1a460009401c0c8000c0f5b2000067df244000e0802abb001078802e080002525029c8048336aec003c0800067080024b283eb500b002aefc00100804b070083c4803c08249c100032480500881d13000044803a0809bb10003a8804e08032a70102fc8080080246b0652dc8006316b20004e08029ab0013948424080059901bc84803201d098000a0806f830030e4803008012fd05f3ac801295ea40004208015970d611c8018080045500354c801e0425100018080030502fbe0802605017c02983b751c00800930f4007e41bb8800283592c800cc199bc00134483b6800340804d1b012b70802626ee2c00180206bc0022080136902a810802c08001cd1069e8800a08000df080013344de950024,
  0x81387d001ad4803c025dfc00160802c0900e4c0800e080723b000664805a570cd0000a080df69000c5480140803b23004d9c806408002770320ac81680816bcd0001ec811c080011508002a1011c85004008005ad04a37c802006ee0400220811a3b00042080203f0b60002807d730000e184b7c000661d25800460abd74008cd8bfe4009a08000715b7490847015fef000cc08001b1009db8803c4ff9a0001c1016580060088e717000108801e0800fd9003504802c066afc002e04fae800541d13f000d20803eef0026048008081723d0009c4825228b89800040800f0b0a2ab0800e0800233645a54801008607850001ec804a01e4a00016080213511741480e4168b3400067519e00018080013703b550800c0805a7702d82880c601ff74008a0813069003b88802609a55f100001c8022080475100dc98803c080a12f0053d081140814dc70034c8808606335c00b4,
  0x1ac10004a080006b08000ad1fcd8d00180354f4000653920000160800b5d0220ec80260a4b5eb000008806001e7b800a0080023900d2d8803202cad400e20800b650088e080080801de10c82f084de080815f0015fc8018d410cc0066080059f00b478800e080bf39000f348060ae1eec001e08001a501fb808048096c331000010800c0af7380010077e98005408a6f000260a76e4001268c860014e08003c705c78480140800b510915ac802e08001df032280803e3ee38400660811d35001178801808002f90307d880463e74a4002c080ae59005054812c0802ed3010cc481c0062ebc0020080043fd35364800a167d18000808129c7003ae8806408000b347f220802a052f8c00420804aef01bf4880200884c806c420cb80000203f44c00280801a6b00228c80181bc084001a0802af1022e28802e0800ddb22f8e4800e0800ae501729080105e3cb00026,
  0x8033c105ee708016019bb4002a86055000741266c8015408003f10be8c08036080080f03bc1c832a19590000a80d09b0038a2841cc002013e3f40036050c90000608004cf6a1ef4806c2561fc0004080006d05a774807a080013d23093080181d7a60008246890c00ba10b6d800440c5fe0000a082c771000804801e087ebb3000150801a0800fa3009d3c800c0813ccd000ba4805ab2ca5000120803cdd008eac803608007d301ed00806a066dec001408bafc100002c801e081ab330011d8808408001af03bec0801c15208800027923a4000c01fccc004e0802ccb000550802a1fb13c00ca4839a801988595d802e20800df30bf9648014081a6bf00053c803c0a486c008a08000e90800241046cc100cc035858001608047cb00048c8006080810d00393080a20b12f40020049a4400ee53cc7001e60800cf700d68c80ba,
  0x80040f1b0bd0808c0801849000998801008007d36d5ee8800e0a8bb400220804ce102aca8800c080007108002e71069e100440802b270008d8800a0810e170001148002080326b005780801c08010af0fc1f8805008005f30667b88082081297f00140480d210a700004208013bb00d28480bc080d94300073c809c019b8c00100800191080020907c8cd00060800f5309cea0800c3ad778002a97616400060802ee7005a78801808006df091248801a1673bc00782f1c14001c035634000608001150135f080060824ddf00012c80367a9148007e75948c001e0802795030de080621cc4cc05820800b9b0acf2881da508dfc000a08001070256b08038082af950005608016081c0d5000ec4806608000a30331c880322c9cfc002e06b74800380800529068a98806c0800277123ca0801601d184005a07c800001e080035501e35480300809ded0001bc805006a744015a080a1110023d080140a6258000c,
  0x50ed8000a7abdf4002a081d64d000210803e040e440036080a289003428800c0800f670e0a108066169eac0024080421f0009048004057ad4002608008cb11cc6880fc06b4d0010008033790025508086092f92f000034806c21ab740418080061f080098500248503c2082bd17000118800c08170ab00058080120800337087d8480281ebacc00aa080015d503138800a092670100003c80020800883221ba0806008000e503f860804c2371c80024028500003c3c5c58004e080854f004674805466b8d4002a08012d10b0cd080a4083fb950002988024080016fcddc6080d80299f000b40801380016080127d0084fc80122c2428000c0846600030019c8000a2080080500ad94801203f9a800e608103e5000424824c18e774000a083e2000540805b7902ce6880c80b868801b608014e300215c83cc080024102e534808208007ed01c560803008008f90537008018,
  0x25ca400604e76a4000808047510299ec80060801a11083060802203345c00862f3b7000e80825b310000c0815c98af4800380844a41000058805e026ab4001a09beca500000880ae161834016e1b04f001ec080091d179e1880e4087e30000a0804bcb0003b4807a03275801f20801997078ac4801608003552b28e880180801619000c78808c29f510000a07e87c00141cbb54001008007bb259f2c8048083784f0007a480125e57e000a4080044f0091a881b616a47400160800fb5010c80804e08018d108cf04803c33000c00429b9b380032155c44005e026bf800506f12e802b006727800c2082f2a50000ec8058b39424022e66efb800fc080002b07914080200824583000100801c0800445955c0880a20803eff00095480146c7f4c0078080732b00025c803008000a3057014801c08001eb00f744804408004cf120f4c802a,
  0xb7ac04003c0826ba9000e6c817808009eb06d0748086080132d01ac80806a080f4a900549c803c4d0a6c00660b7df80534081aeab000c00801a080016f060c3480660800581003500801e21bda400160806e7b00049880180838575000138801408004435d10c0801619cb0c003e080616f028a68806a1db9d4002a08019ab03a1108050081cce5001130805e082414b0003e4802c0a703c00107404840062397e3800c414f0100218094b1bd00002080ae08088eb00220c823e67aad800262dac6c00040800acf303e348018080025101ddb480020f8d40000a08017631abecc804a080052700b2b8800608004a900b89c800c08009f710454c80a808b9d7d000014801c08092e70002c48006081bceb000360807204c88401e2080062301b96880f0107d6800d008000df01ff98800c9e9760000e053704007c08016070413c48038089315d00001c80c405391c029601d2880016,
  0x930c550000348016100003508e4708030080170f29b9b0801208011d71f6cec80020807d0900f868800a080092502f64c808c080514900be6c800ad3e0d8002a08017f50009b4801e0eb4580008463aa800a004e468005a54ae9c0032084347d0001308058081819d0001e0802a28fd0400321d268800ac02b65000360800bdd20dd8c801aaad370007e0800eef0b3dbc80ca080059300eb20802407dfb80042629b8c00320801ce100085082883cf520042008001fd058f60801669b4b4008ac7e4e0001a080023b103c24800a06be08004208003730054248068422a1c0112536220004224b3f400265743d00016080079d0029dc8024136cbc003e083dedd0002e0801c058098001208003d75745fc804a19ca5000a608007eb00cd748002041e6000460d841401020c5d90003e0800c2500878c8084080ed55005414800c,
  0x803d0300cf9c82a20803307005b30834e0802e01018e2c801c25ed440008091eec0094080020b271ee480c0080546d006144815c066ce402481534cc002e04d4600002080013315366480180209140040084294002a47d678000c08000950e5a40801a036eb40016033720005c1710e8001c080130707e810800e20bd0c0060080082900283c800408003a9005b14842208005090068c880643cc000003c08005db01e6a880120804483000564808c080013907c9ac802a080011908001330153c90094b8e57000300639f00066080602f0004ec801e08116f5000258800e1e3e3c00100a620c000e125fb00024080201d0015b8807842cb38049c0804e1700852080500800089080058f037001001208593810000f4805e0bf520000609b12400f008023bf03c264806e0807baf00108881c812b8e8020408000a7021340804e0800c5b31c804805208083350007808002,
  0x802d1f0244e0803c080ef9500067880f80804393000ad88150429428000a01d0340090393444003004248c000e080089b02e4d8801e122abc001008003590087b480e40802c8100093c80c20810525001e80807608009770b8ca4806218077000641fef18003641697c01d638e75000880800065080017f3cac21003810000292e4390802808002930d3920802402f8c801e811b6180244081012d001080807e11cc34000e08090fd0003588006080065313135480240443a40070080a8d700036c806c19611c015e080007f08000a310d4210016084214300005480020af9f000b405d028003a080ac450001bc8066c86c88002652729c015401b7440134080680900088480ae2ab7d0002e0808621001dc48018080d8110070ec8086707fa80024047b90006402b788009608038d700171c80060800d0100f69080140d473800760817849000aec8024,
  0x80013d13fc68822a02665c00181f2ae4001e080383504595880220dd724004e49a1d800e0080003b0740a8c0245ee16003fc09a71800ee081763900057c81040273dc000413235400480800fa100e1848054b9460c002a0838b0000e080634f016dfc80180801d9f021224801e2b7518007e047b9c000a080031308003fd008c5900363b3034001e5c1bd0004a7a143c001c085240f00003c805c0800239008464824c080539f0012d484c8b08b1c0004080214905a7d480b608000c50334f08004080016708002870231790026050cfc002808175f9000b64804208005938f8188807209266401be08006c51afe1881440800aab015c80800a07a1e400240aa97c00840c1a34001e0813301000d20802008013ff297260801c4ee508002c08026ef06b4b0807609ea89700000c80069452b8005a92982c0006080d7db00307880120807b9b001a34802a,
  0xacbf88001201c2140054b8c7ec00ee080052700a56085dc0cc558004408001cf2c61e08004be5ee80014080187d000f708024080175d063ad8800a10dc7c000207e410000c166148005e1a9bbc00a4080013d01ca44801c0837ad100029480325c1368000a08009496a1634800802107400160833475000078805a08b628500003c806862c4bc023a08013693c92b0823a02431400b2064a8800320fdb4400760800295005e38819a79fcfc02b088c2fc000e0eb468004c081c477000120802408000fb0800115017da900060802ecd05d444801e0dbe700062081538b0000d48016080006708000ad0afe6100122d64a40014080552b0119248052080010d23f730804a9ba22c000a2d0ee8006008037d5004f38800c0803f65043d10803c2b5888002a0800281035ea4807e08004c7008d188014a32280007c0800c31070c68808005261801c0,
  0x8009ad04fb7880d208030c7007bfc80ea227c40008c081a5690008a8811e397c2c0110092f8c0006080483102e8408016113ab400080981f4000608019a9004c28800a080ed37000324802408018f500cd14802c1313a400364ad3b80004080443f01209081022afa4402880803ba7056f94833e302cc000341c3c9800180803ebf029c588074080028107c240803408002e357c31880140800a810b19508016080011507fcbc803c46d67c000e261070001826f2c000c4092ae1900001880781b41b800fc08008bf008bb080080800a1f205dc080ccc382e8007808f861b000038819c0800337004500807802db10006e0804d29001a3c801e2a7f18007e0f7c4c006c080aa8d000314817208cac000c0120840002c13f168001208927bf0000ec80fc080095900eecc80100224ac006208098810004b88022126ef4003c0812e6b0008f48032,
  0x6a25ac000c080664100071480203e565400a6632e500116089e240142080038f06f720822808003050315f080601f0830000c080566b003e588002174df400a2020ed000780928a05000040814a08038e103eb04821a368958003808019b5049948800c632b300034080540d0200e8802408009a91158c081040801ec50301588046080020b007c5c809203542800120809a130017cc80160817eaf000558800e05939c000a08000e511ab88801808021dd02b60880f0728028001e0802fc3009d2c8146111190012c08003b902cd28821408006df057b708026027a340028351f84000c08000fb1823c4808004fce401500892305000034804e0803745005e40826a080298700b50480343383dc009c5a3984000e08051a1016bd08012080acd9003bec8058080a21300195c800e2212c000d2080040f0059fc801608207af00165080540800dcd00ab48803c054030000c,
  0x80b62900b8888012080006d0800233028c35000c01a75c007c08000df049644801e78e8c801c20801693037c2c80c62940d800ec08000b301913080364c563401aa0806df700bb1084a214ce740012040638004208016cf03e7cc803e0800409007cd88018080016100ed68800408005fb01101080241509d8009c08000f1107070802a787e240002119a88001e087969d00014c8022d9c0c8003c0802e9d06daa0801a08b4dc100001c80100801c2b00102c8026087bb4b000040815008c141500002081982d3df000b420733801b008002e7080045500a6290058080033d08f448804408004e1025d508046080010f04be4c8002072ca000588f1330001e0cba0c003c08005bf002f1c804e08a3d29000060801e01f1ac0024080006508000b59ee55500600801567002cc48014080230b1243dc8076080246b015be8801e081ba5100011480320addf80016080690d005a3c803608feb000140251f8015a,
  0x80059500eb408010085283500006080360800aab02d7ec800c0dbbdc003c0800f2500dfd480509489dc0022033e400236080e29d006a0480760800d2103f438805c080c0910028f08028080043f066c60804e039a74001a08004cd003eb08010080067f1e447080da889fac029808007e10d3a1c815c57ffe400440800d8b0128bc803c083700900013c80be080002f097818801a08009d9072794800a080042500e61080bc080163d007048803008002950577d8800a08000671e6c0c80bc19d21c00660808bd900082080340809f2300b59880747bf2b000640801b471d728882e443b500006488675800242733300014081e731001288800608008cb0204f48034019dc40048080439300618c8050080277f000b2480f408003010080c482de2c0f80004c080047f005a188024082718d00006080180a9230007492e228004c080fe2f0017708018a296c000380b8f10003a020d54007a,
  0x80003b51edc080c0080577d0006c080140800d690183b8802a69d8440012080c46100022081322fe474011e080033b00d08080e6084f87900011c80280d856400360800599007098800e0817ba3000eb4800c36634c0042080195b00dfc080300801edd002360800cda2f78001c0803e65000450803c080001fa815a8805a7b837c00140c60ea300000483240c5920b000004822c082cbcf00024c80369bcf1000200800c5b01c9708018081672f000bc080160806109000e4c805c09b9ac300001c8060080085103dafc802e06534000f6594c3c001e0800e750e9598804e055bfc010a1e8d58014e23de4c00d4080102b044ee48046019758005c0800a570054e0803c41c7c801144949c0028e08017a504fb5c8012114b80005e04251c009c0a0bcc00140817e7f000d3480b4bad20401120804e670061388134cc59b0000a0800b9957b7cc80660b6eb00068,
  0x2486d0006c08010f1016c088008080063d0d7438803a080e3230070ec80ce46f5e8001e0802033003c4480060800ef91a7e30800a0800a2101020c805c080024b009bfc800a2107b00012080079d003ad4803242966803a27971c40198a5b08400ac08003a10043bc803608019b502ead0822e0806221004224805a08002ab0074a080060802831049824804208006a10027308008080037700ee00805208282190004d480bc871bac00f681da68000408198fd0002108020046a30011e0804e2b00030c803c02a1d400020800ec3001288803408002cf95a690804a080309105705c80420805cbd0067788036b6fbf401daa5b1b801663a875c015e08e91f5000050836a097dab700000c801829afe400201ea654001e3106f000641092a8002a17a39c002a20cd60005008ea611000040800a780c2400180803ff100060c800c0c45cc006c08001cf00a8248066,
  0x801a23002c0480020800305005b1880ee08017f50014c4802a080006d3cdae8800eb0e96400540358fc001008004c706f4bc80560801e8900ae388018080064d00bac880360808eab00475c802427bf8402563f9a3800ec02e0a002621429d4037a38f228005204a1b4001e080227502a738800eaccaa40004082d56b00018c801e080275503dc3880600fbbc8001a08057890007e4804008001190800185024d15002c049634004624baf0005c38e028000447a4b00012616dc400420809ef90001c88020080016f254b588054080455504dfc080060800a9300256c80180800c250542748024026e1c016c0801c8d0091ec81a00f89bc00ae050df80196197544003e0602600034838248013a05f52400ca43edb0030e0809a4b000a0c80240800e27001e5c802878ba8400540307740078c59d6c00060509580024,
  0x180001145fca880261f820c002e08002cf4d8f20803c32d97800540a614000a80b9370008c0800e2126cd9880040801d390a35308006080357b0024cc8012075ae0001e34a334001a244e70007808021c700164086fa080dd9b0008ac802026d1c40052080d67b00199880360802bcd0014f480b60805395001bd0802a2400d400700800ad911109c804e08016f90057c080200802185003f80803a022ddc008a08241a900025880020c32ccd000004817408024df004bbc804e0426b0001008676550000308018080116f0044a0801e08003f501c1348062378f200046081518d000ec4802a3561c001340800a8b011b48816007ced8055a080019908004cd00d6b5003008007d325367c808208047cb002d00803c08008410323e880120a5929100000c800c087b1850000b480080801a7d002a34800a0806d99005418800c080044503ce108080081dabb0000b0802a08028c1002fbc801605c1f000300240900012,
  0x8000c1018b508070a2e3d0002a02e2e4004a0854f4f000338801833fe38000604052c005a0826bc7000a18800a080610f0015fc80141dc9a4005e08000f1101a00805c0b65d8000a0835a6500009c80180800ddb001d1c800c0800dd33fbf4c807a565eb8005808067790103388030080089b002298800e69f034001608008bf648f60806801cb5000223462840008082362300006480160eb2f00006527b5c005a306690004806900000681d4850000419ea9801b80bf998000a21f12c0020080251907176480e8152934007467444401a8033d5c01e821535401f2080201b00261880e808016931d80f88032068d94005408749b3000034802202da98000c0800fb51e2850806e08000431f219c80722df950008808010e7005fa0800e0803a030035a4801c080044504e81c800c080046327f144808c080006708000fb1fcb7d000a,
  0x8004191fc828800c0800407346be0809a124ca4001a0cca480004102bd0002c03e7b8003a08224e90005dc806810a4ac000608c8b7b000028800a080006b0349a48012080018500fdb080a408023c505a3f8803c0da5f0052e0803b45000b0c83060808119006c38809c0802027029410805e4dd23400085390e400400800b7b0021e4801e0804c21003b28800e019abc0040080a7d7001e84801232d13800140800d790f2e40800416c2d80060080e0800680800eb1012ad8805e02b4ac000c20702400cc0842d7b0002c480082d2a5c002e15da70007a143714003402751c002092dcac00280805e9f0017048062033620006ac1698c006668e200006608000b511ec2c813e72cf18046408001b739c4d0801808ccc00358080025f0a2cf0802c0801f9100aad880183d1b88004e08007eb7dd7b4800c62cc540012,
  0x80fa2100443480306f2b140042080003568a2288018199788005c2a0670000a050b2c03d20eb6980278491b2800228166b40044040334003a08000830ac1e8801891939800a4080121d08bb70802e0b07cc002631b2d8004c0801bd7005610809808008db08e94081c0050c40001a052cdc003c080041b1669ac80ae08007e1ba3008802e08de0070000548006080003d080004706b2b1003208000a72bef9480287e912c001215f52800363d5a5c001a79edd8005a08696c006a080044f09e8508038080d981000320801608006fd6b0ba4806e0801afb000b0880520801d89026c948008033cec00a80c3c9406c40542c4001a0301a8009a61ee340048082368d0003cc80ae090ac7b00001880063eda2c00d85eac04002a08076db000468812c080033d014010806008000d308000fb0188710006c7b48c001a05b130000c,
  0x80009d1b891c800608095b70024f08026080060d0487fc801e06ab98001c0802975023370800e4fd95c000a0379e000c807e170005a08002d708005110127ad000a0802a01036378800608007bb01efb4808a16162800480959e800440cd2b000106a047000f6c2b26c0068032c3c00b808418090000fc80d20800281068820805008008dd14f300804602786400329b6230004c608ec8002c0800737004820804c0800d792352188006083c1b10000b480185cc85c00544cc82400f60c1b78030815a79800a0080002527e77881e80801343004ce881740800f0701397080300f0c10001008028bb002c708044080078b05a27880060822e3100019c80462678d001a00800a990e6db0806a2171f400140716ec00460803821020418800808010a300131881500585f80022af31ac005c080214f00274c8054080275f010ffc804608095b90035588006,
  0x87120300017c802208310a50008b8800e08000a70290b480400810dff00042c80426f9648003208047990013e4804808e239f000014805808129c7000234811cd0621c0012080675b000938806c080681100f830805e063504000cb0c01c00a408087350036048066080f8ff0005788018080b23f00425880120b08640060081593b0001ac8174080055d918c6480ac038274002008173110014e480420800e3b1481b0812a08003a108003cb00579d03c26b118800ee01e6840006080025180487080320800eb7001684815a08002e78f3ec880266b51e4002817f4fc002054865c002a0802f27012d48803a1d15dc00122d3c90004a08287590000c4800c0854f6b00002c804608000c7080060d024a3900f603c3fc0062662f4800c45bb54000ec05a398017208006bb16092c801408016090101e4800408006f7005fac808c037e1c00064ec7d003f00800dcd0d5710c2be0972d4001c,
  0x88386400220800035080009d09d38100180e5e90000608177d30000cc807e098928009c080048b0ba9f0811c0801c190f0278804e089fcc0016080157d001530800606e424003016edbc00060800665002718803208006410113a4805e080017b0174188036080039744bcd480320805b4b004058802420bf600130080015108004a901e90102d20f18640024080f4df00026c822e01c46801605cef6800d403d7f000121831fc00220804db1030ac8809c08001fd1317308062080ff0700557c801008006a122cd94807229bd5801948054c00046062e8c0002af8950004608077410002dc80da021d7000300781900004092781d00001880921a9d5c001208007b50b09c0804821a6100106080230b000f6c833653587800803e02b8002a08468d30002748028080092500968481f208005570533108014080008908002cf0a0019006a080af090011ac808c0a2d540048,
  0x802e01019d288032080f8d700278c8012020980003417ad980006080009708000c5142ddd002608000493bbfc0802e0801c2d00a56c803c08015c100a7c48050746a04007e08e2b0001208070870008bc8006108aa0001250d554003405def4000e082244b0001288072031054000a02e3800066080089b55914c806e3d940800fa0746dc01fa08080030009b08054081b41900014881d2080132d046c4480fe08004cf05b67883280d456800d408e71ed000010804208006652f33d480120b0038002a6f1594002808002872912c48030058b84000e0800427008168805a362e340006080015d00e6a8801608005db018f9c80542344740006069d980026080374500047c80280808341000c3c80060e0be0006c08bc5f10000a8800c08013430475508012a5ccfc002605bcc0003c090d827000028842c5bec50004c043d580080d49548020a,
  0x8014bd08a07080640800377008c2880660a8462f00000c802008b5dcf0000ac8274080031d0821ac814c080083300277c806c0805cc900f88c800a0547b0006206011c0040080179f0c0234800e0800cb9003bf080460800b9301b36c802015ef14045008255ef00073c801e080264b00294880225626d4002c080079d032edc803a0800095046c08807a24f08c000608086f5003f6880900800359037ec8804208792d700002c803406354c000c2959bc00781d73e400060832b99000198805c080079f29d4c0804608000610466a48048080226701de2c81e208003df0045e0827a0804c150005ac802a08010250142f885a0084c183000348800c01e9c0000872d2b000180800c77619d8080603477400066080067906631c801e7618180016082308f0012b48038080abdd000fdc8034021564000608009070033a8800208002cf017cb48046080079d02e4288068c29348004005c98800320800a8b2e922c802e,
  0x1fa1dc016c22c32c0020081e12100061c804ed229b000343ac728003c080de0b000ed080cc083fe41000138823c080112700bae0803c08001a524e8e8801e49424c006402916c0200054eb40226d49f28000c0819867000a80804a08001b7038b848052269058002c080110b0010f080220804ccd01c374803e08014e3035930803413ddd8000c08002656bc7f0802c08a698004c52a34000385f465000ae080061124bdac802e080010d080013d04a089012c1872c0009802c930037208e86e50000348022080019908002a501c9c904105954c800109fc73800240376e000300ab000000ca3bdf8005a080ec21000dd480180800065039edc80720804b85035220805cb6ebf80012855d3c001e05c5d800420b15840022080012508001670183c1005c081886b00011880548affa000c60801ee3003364805208009eb04eff0805a082ecdb0002ac8146,
  0x801de101c28080ba12fb3c019c08026ad00477c815c080110b00f71480ea080074501ac58815e08029e908036c80e202a9780228082e86d000078801408ba109000050803c0d8158000431b390008a2a7d7c004264ada80014024d70000661a1c4000608005770237088064074310000e03314c002817fc1c0062088463500010081000d710000140dd72800784f3d68002a3978bc0022526230001a2ee884001608001b73949b0813208001e711bd648426080017f0120c08276080387d00396c800c08030d700fa2c80143350bc000c3d52140060592144001e08000e30cf80080480f23900064080017519b0d881020800e711cdcac8144029fac001e0800409004e6080080800c110066b0801259ea8400300ffe14000608032b300f4408022080003b58b0b4801a0806b410029d8802401d380004067e00000fe,
  0xba09400160d4190003c08012df00c4c8800802bf18006a02517c004a0800b5164a7a0801677703c00240802ed30007bc80b67cbd40006a1b32340194087c2c003a29cbb0008408014990ffeb8805c08001611a713080100289b000e00d6210005808001a3080022d02dc01003006bee0004e08058bd00054c803601a718002008018d1000c68812a07359c02420800137014c8080b843bf90013408004256b7f9880126511fc00160262f8001e9271a4004e262c800032080391d001aa480ae08018eb000f40835a09e9d4001c802e2400bc1002f4002e08004cf026400806c165c4800440834a0003408000a302c02880741a585000101a8cb0003212cf0400ae0801f3900bf5080520838bf100021c804834cbe4003ca0b1ec0026080015d0800161037e89005a04395400280c402c007a,
  0xad0514009e080051109bd708090080cab5008d50803620818c00f42e772400620809aff00a7f8801608303e90002ac803c0800f0d0dcd04807a0801f0f0cece08004082dc9b000918802029c5e800360510c400f008011811182ec81bc08e21c001e080259d0c8d28802808001070547f8802a11b8cc00120806ebf0044d08078080028d080043f01a161003e080119b0024f4803408000d3016ac482cc1b16cc0406035b680006080138b2cb65c8056065360001802b5b0003608a23d900001c800c24e71c0036798dc0004008006d9205ec080060819cdb00011480120392d0003008002930a72b0803608014a10e8a34803208b109d000020806a0c671400e69ee940020808156fb002df081560804e8b002c1c802a0af1100008034720001008005d501fc80800e08157e50018f480c036f1c400900802b4f00a48484d40291640004080b21300075c80140800de70a65d48018,
  0xbe9e8001e40b034000a06f9a800b408153d10001b0800c5a93d8000608016eb000bf48048080075519af7c800608066310006f080324a297c000a08eb1800d2080454100530480965f64d80014080189d000d00803c08000b3017ac880280803c4f004ab88054080040932565080480800e1d01a70080ba09c57c004a08005cf009d48809a080201b00246c80b606a29800a008018d90017e8817608dba402160800b0302aa0080ca0800e2f0272f4802608001190e82e0829a08003a1003f1c80d61421400018131e50003008008212a23d080540cd0680018021fd800180a64580056020edc006608013270034d0801604ed5c00022c3e00001c020868005603182c002823dbf400560841b3d00026080d0080023908004cd01458100a808000a36f207081761102640424080d2830005ac803008067e500402c800c0fb5bc0038085608f0001f48034,
  0xa3273c00c4080016f8c7d4480320800c95012b08802240c56c003c3425f400540e5014017008003e5ad0ee481980807d0300302c801e0dc378000c080080f03629080544134c8000a0805bd50032ac800608003dfc61d58800c0885dc3000030800c08005e700781880a81ceb28034e0801741065a24815608021490030c080140801d2300ba68803008d2e9b000058800607476400882f268c0008145ebc006a08187490004988038c664480048082bd1b0004a88012cdd00c01540801997047f7c8030100002b88e6fc80200816abf002abc81ae3af4d000b40800133080046302c8090084080264b024480805a080297500153c802008012973d571c80180569bc00060800757045230806008044450023f0802a08066950089748016ca041000ba214b0c011c01c0f4000a083dfff0003f0802c080b15b00ba8880be6a28c400380807a57001b5c832415805c0162ad4500030c,
  0x1444d4003208005ad032618801c0800517016650802a0800de51741d480900810691000edc8038800d04001e08504b30000508046095e5c00120807d5300480080866e9554003420823c015c08169970000cc8228d26294000e0dd6480022080009dd17a1480060800e8f007cf88056080093501ceec82ca0ae31cf00000880ca080a49b007404806c0801f0100e28c80ae08062d5007890819808001fdbec62080980800f1700347080125412bc006c0328540048080037700529480723eb7c00060080024b600b8080dea3e23c004c056bd4000608000c50f3720804a080046902bd6c805e0899d0003c05d648002a0a304400c808001c900997c80061b96f80022080346302a7bc807208002a5080044f0141c1003e0219bc0216620858047a0800b292a5ddc801208084ef002680802e08028070345cc801808012bf043a7c801823b704001e2a661800660801b3700456c811c,
  0x8024cd023690800c09aca800c60801d390087148064080a3fd00369c8090d2b2740012080ecdd000600806c0800419250968800c115110001a61309c0028080c133001d34801a0802363002518801006ce58006e080610f0015f48004507e1c0162610f50013a1dfb8401ea09c82ab00001880200805761003538808a08078fb00b14c801001b3cc00360e18b8000ca01370000624246c006e0807771005528801828b868002408012bf01c75080340802911015ee880121c401c00ea18a71000d249341c001e4e4d10000605e2cc00028f2520003a04464c0036239dc0002c0803413000818802a080007f0800773021765012c035534002208010b10025388012198ec400c8080058f22d4dc8552134c60007208581ff0000a48006083bc7d0003b0801c01ce48004e14b91400620601e800100802c2f0359b88006,
  0xb31aec0018056844000208cbcdd000038808819624800020805f09000bfc801e0800167020408800c047920002e07bb4c0012080227302f520807e4f32e40068081dc5d0001b4815625cf8801de0813409000ef48192080ace10007f881162e0474000a0805d1300b59880140801b470097a0801818e9b0001cb1d93800c607052400182e18d4003c08008330e3c7c80e4081c9c7001a04837a1de0480028022128000259e13c000c9c994400766ab93000380801003003a408028083ef47000150812608003a10121bc811a0817acd000390802c0212d8001810000951aefa8802a0804f870007fc801e08023270044688004c245d000840806887003a98802008b508000c12ae50009608009ef1725bc806c08164750001848106325da000cc93151800b004439800061a06e4020aabf2d80240b4d238000c,
  0x800b1b222f48806e0801fbb000a9c80ac2a0744002c0800f43001984800a14d378005c9e656000580408f0006021153003d80ef94000389ba250002e08085a500c15c800e3b1f68004208d36bb000014803c02c90c005808006a1013b84803215584800c00800b0300fed88102080406d00038c80ae08008ef0024c880b43d0e80011408031210067b8802e090809d000024808602a4100016080071300df5c802a08285bf000510802a13872c0036692f10001808001b72a318080126fc1ec00140800c113b40d4809a11a90000420800b7b9f6e4c802a478b18001408001c104ea0080640803ed701e01880920801f67000e4480c402151c039e080015b080028d05bbd1001c578268003c0800427072360800608001070800607013795000e0803df30306b8805a01a4ec029a080026b0de1f08114080028708007c3008729020249c164002404905c001e0800943428e208012,
  0x890c910000e4806608004451c584080860904f39000034804e08001c91c9c4880a8080075101dfd880a0032e38015201f87c000adaed70014008034e100077082d613af84007c2a72fc0086084ea310001608034080015b45e35880540331b0003e080006b080051503cdad01fe080016f01556881421c7094000c081d5d50001ec801808ba64003808009d911c60c80ae08000d382958080060801949001b7c80245459d400640fd944003c027984001e08005d1008d9080cc08004090140e880740805abb004150831e068f6c01ec06e12c009a080028300691880260800aa9280904802406171400040800a97c1e12c80260a730000b80807f430155d08012080667d01ab2c804408001011eb89c800a08004ff07c290801e0409d40030667f14003608638bd00004880240807d4d000d80802004aec000821718940078057a44000c08002dd016f5c819208282a10006f0806c,
  0x15ea9c0018a966bc0020080013923008c80340800cfb06e43c802007a7ac0028764064000e1e062000060aff9c00100803d1b000474803c98e3ec001e08000ef02b5c080a8080163d000b7080a20800527080060d00738d0096371b8000b4ccd5a8005a0804c67000a8c8068483b8400940801b55002c048026085523b0000a0845408066d1000be882402936b802b8080260f002d788002cf36440024080588d0012dc801e0800649181700800601dfb4000a0800269055020802c0800a39756a1880101ab2480024080004708f8e0800e080016702324c8054080094919a84c802a045cb800040806109004500809c080055d08df188026a9ca5c000c08009357c7234800402afcc0072080207d0013c8802408004c140c230800e0800b2308d94480700804c2101af7c809e0800e876282c8801e0806c9b00485c802a0808245003b3880542576c000180800869027f5080480a8200003a,
  0x1c218c000e1ceed80010080001708005f31c39f9001401bec000280832c7d0001b0807808004a30d4400802c03b7c8003008012b326699880660807dd500091c801cb5d4fc005a080cc91001950800803b68000240807e47001c18804247db3c00d001bf24001a081d587000160807e07af44001e4f2b08016c090630042e0801b3b000c4c82fe7f3cf8000e080581501b104804c02aabc0062573100006a08002cf07a49c80bc08004fd092d04801604fdb8009c175110001208064c7000954801402d0a400040800a6178591c801e0802773025740801408000e3013108802a5d598c000408024a10019ec80202273ec004e6cd520008408003c702343880341a7db001380803fbf0187808440080042507d90082b84b919001ec08003df029d8880de0800f5903572c8010c2f7b40020091641d0000148034026b440020d5962c0028,
  0x86a4e3000224800c1d0f9c001e3b7400002a43750c003a0800b5d12f4f880300800aed0050588050246fe8002e08013570deaec80ae080560b033a80800e40c4e4003abf7750005a3526a4007a080058f006c88803a96468c00504e2bcc06880801d3f01d36480c808004cd17818481900230f4002a3efbe00018081370f000150805a1083cc003808173e3001ffc809699b8a0003c08293d1000098804c080060704a97080020800295202c0c80580888e8f00003c802a080032b054918801a29c4dc002a272e00000c080474b040ca8800a468f6c000808053f3008a3480ae08000ef01625880061e64b4005e02d2a0000608006d312852c802666e45800c408013d9010bc0801807a8b0005c080008b08000b3028e3901cc0800097080062b02db410518080176300d3d080be0804963001c448024d11b04005a08009a3038dd8804e174f540108080042d00960c8024,
  0x80038f023eec801208002a100f28880b408005153da4308108413e20009c0800599050d7880060292ec000e080ada50002c080661024e4001e08029d5011f0880a0081720700025881a40814a2b0000f082fc0801d390013588030082d69d00056880241b2b30001e08003fb01015c806004b494003601d19800040801ca50007e08030080193113d94080540803bd1000fd880ae05736c029a094968000e0cd1adf00000480820c883800189404e800380801d4b001d48800408045a3020040803208030710005e48048517d4400240802141033824808e24559800982728a8001851d9a800101f264800243e616000300804c0f00084083b608005b34e778480d865795c03fa080121f051870805c08011a700245880120c3354900000480c408001f3060174807e21993000262b38f400520801db7022fe0800808004d536719080460762240012080e76b0010e08026,
  0x7bff40046ad4498002a080039700aee48294a6257c038a1acc28003e08157c7001aec8006080006107a900809a0f611400501310bc001c01a52c00140844975000064804e0801e71012eb0818c02c158005a080299b0006d4802444474c004608002d777f970812c080006b0800095131119003608000c10c785480620808021000658800608c60c00060800b7b0364108040080122b07209080240800805015738804a080586d000ac48016080069d08fe08805419ee4000e40841b79000378819a080f97100499486ba39ae5000046a636800025614f40072080013d01bf208054045548003607f75c0084654efc00ee080008903e3b8806c08096a70006908012080013d0800151081f85001408012b900383c8010044d9c004e08068390007988012080075525acc48012080074f006e4080060815a5500306c80240baedc002689bd600090080254f08df80816008004a9048b408042,
  0x56a0800a2082e3a30009c48228044bf400a808002650c45f480120ce5000064080122308980880de2f628c00fe08034ff0012808240080009703160080340801aa7000b58802a0800dc70011dc8042021fc000a23ad7b4001a0227a8002831d448000c0802b7b002760802a06ee2c01b802f96c008408026b3000a4c801c0816ed70008c4801e0310e00014412868002a18a444000a0227700036082c7400b6080137b02e01881063ddacc009e080003b08000c72cc451029411451802aa080017523d5c480560807e73000a48802e08209dd000c54800608000470b9fa08084440928000c08002c505f7c0801e01e96c000e08136330026788004080d35500102080b0080018d0f68808052080013d37a064826ccffea4001c08042e302a36c8020cc982c00120adfc80018080828100819880b40803d330003b080280a1e800008080a03f0005508066,
  0x793e000620806d93000c94806408004431bac74802604f778009c1b63d0009a05a75c035606889000b2022d940008080022d0ed374c3d6080329f000e1080622014fc000c1bd1cc002208007610111f0802408039a106a428805003491800580807c810006a8800607caf4010208125cb00136880021a99d400406797dc004a080420500403080600801b0508b190802a3fbaec00ae1fe400004c080028105467880aa08010210083cc81b60e62b800c408021590f9ae08050370e80001c31b018007e080062b00969c8006c7dc40004e0801f7b014a6c81c40840b2500007483787e9e8c002e08003b9151b9080060800f0708741480c21451c0003401fc98002a08072b3011694801208013bb19e7e080180b1c300014082252b000248806a02a594001e08118b5000168801201a9f400680e18ec0052482fa0002c,
  0x80151700e6c480240802135042d2c81100811f050001cc805a08002ab0346488004080285100420080080800757001f10803a080008903f534817a08000fb080011925fd5902dc08260090000f0800c08222250001088014080146b2b91b0807e080368b001de4800408008f5004a7c80205c453c007208002950105f880220dca7c002408019a9012c54801809484d700002480020932c800420800425120fd481242b199400bc072e5c033410af7c00c20805f330098d88018080429700077880180b654800a61fc88400420b9868001408e9afd000020803652bb0c0006025e880018080094d0019e8804028fbd8008008000b501cb8883788c06a800280800595016c68802c03c2e0001008001b10105c0806008000c104578080301255e0002609339a3000014802808004a904b30c802604efb800180801f0f0024588046080026b08004ff00f06d0006080152b002bb08066979adc0090080555b000c0c8012,
  0x10374005e808000d302aed0800244e9ac0022183ee8000608032090029dc800861cc34006a0800e6b0f9b58806e497e1c0066080006b25369080220acf7400ae08009073e0370803c0336d8000208297170000dc802a020320002a2c7ba4003014bcb4000a5ace8800140801b4f01369080060801e8f000b7480dc080e1610014ac804a0804a4502ac6881180800eb90035588048180b8800321c9124003ac117c0017c175f1801560eeb04034e08016d91d150080540803c29006b988028087f4e70000a88054080103d0700e0801808031d50005d080aa0c61640060a938a4006608006fb197d5081180801c2b0b54a08018080357d000ab0800e0801ebb0238e480107c84d4003c0810aff000e34802408007db4899b480680803bff00ef8c801c2a057c00240828af3000d44807208007f7182c40800c0800aa9004c08818209f207900001481ec0803a030009448154,
  0x26edb0003c085f1fd000218808808002bd0182b88020080008344a6b8806408000431c7d00801408a508002a080163900af84804603d09800180809f4300abd8802a08015b503366c80260801fff02787880480803d7b05eda88018080045d0f614880a8092d979000038802a0809bcb0014e4801e0806ebf0066c8803605e234003c0803b710103f48018080046900d0cc8070021684004a08004a9005600805a3f8d44002e08000a303a7d0822e080d50b002a24826c080007f2f404c829a080a28b00116880ae84b2f4004822147c00220536e800740800dfd04ceb0805e74856c00324f27d0000a06b31c00200b804c00160994b000848503c8005408001f702352080140819e23000098800aa6c8e40018083ca4500027c80320a0cf810000108078080095f00766081d40800eb701754881d8080a4270007c88032080629b0046c48028080947b00183c802a213600003c025d880024,
  0x705e8008e01f38c007408010a30101bc8052993510005008013433d0a30814225dbd4004415e98c001c08002f99e8644804808018d90086dc80a8b7b13c00022c1e980078080016724b6d880f608007e183b5dc80e20804be30003d8826c080092509eab0811408001cf008d68819e08044ab04448c8022895248001809df5c7000018808008014593612f8804008018eb02d558808a08001af08003e500abe5021e0812a630001a880a608007d3615e7c800c2e0df4009608000bf143d788038a3f478005a551714004c09d4dc003cd7088c002c080076d034e14800a0bc20800560808ed3000214801e04be9000240802a4f086f38800408000490858c08030573c6000260802add07423483642e9cd404da08000e3080021d0cd2a9002cb9ee40000a080ee6300309c80620d3fa8006608014e7002974812a08067ab0016c8801408048b9035ae0801619e6fc001807f5fc001a,
  0x82355b0000f0801801f6e0001e090ce4001a080373f002d50800c019a18001c0e4a20002602d41c0006d98f08001e08011ab1e93a480100ce1e400180809de700260480c203cc680034080dbf70004b080120800f2900129c80660f88e0003008000a710e180809608057ef0043a481bc0329f40302080e9e70001788076079f2c008c613d84000a08003b306aa40806808008230145d0802405c5a800280800dfd00223880021a884c000a08018850435c08192059dfc02f40b8efc00360816811002d1880380805b01001dd88016bb53fc003e0b39b0002807c0e000c2081808b00112c800c06ae640040579bf40060080014b0102fc802c081a2730017ec83ee08002510e1e10800219d62c0016083d9210002a08030325a4000080802063000f50800c25fd0800244595f000181294a0009c2a8ff80018,
  0x800191010220806c048638006608013d9039634800408008f903a9a4806eac92580024080005902cbf081488fd3c0001808000e306bf708120080857b00087080b40defa8058e0e508c0060034f1400020800f0d002a58801c080059f004890800c0809829000ac8800e08003c700f4f48078085fbc300007c8018080274d02749480ac08d48c00260802821003758807e06c694010e080023b059e408028446430001e2da464001804ca3400200801ab901c0ac8078032104004e1941380036155314007808029110069bc802408027b904ba5480340367a40018080607900045c803c0e08ec00080f613c000a08025ab000f60800821ba10003008022a30967f080ccb85958001e02233c000c0818569000d3c806007bafc045a08014b70016b080b008001df08005db0138d100542334b8016c0279f0002c08193450001d883521258d40012,
  0x801e2b0027e4804401e06400fc08006d90358ac8114080043f204b5c813809672f300001485b204e338003608058d3001b1480480800ffd056cb48024794bf400580800101014124800608000b308003f10156d9001207746c005a3b24d000121c24ec000e6f773000646d1f8800180800043080018d03e389000e108f44008208d702100001880306f6918008c08433f70000a080180801c330d37f0810008f07000a4b89b08007ca52b50009c0664c8001808005cf005298801a070fdc001204037000a6080953500413480cc428064006c0801b5901c5fc85a823da04004c0fcce40030caeef40056028f40000c02f468003a02eefc0006084e6d70000d8806c080002906c870808c08000c7082b0880ca05dce4006808008ef0383a4800c0800f4304dd6480043b514c001a01f9000012b70ae400be08008690024608020,
  0x8036d10015248054b037fc00e602d0e8061e081efcb0006ac802208007c30078a8802a0804fff000fb4804a08004c1003590801eab019c00ee08007c9541b48800c0f08a0004208011690123548066383c70003c080019108002690390d9005008008210022b88006080059900686c8042026ee800300366380034311b200050080187f03e24080041f4c28008c8172e001260848e402c808009851e3a74810e0800c955a2a78807e89aef402a2587fd800a86f5768001008010fd0044b880ec08cf3a7000020804c17fa480096971814000808011ef00595c801801b0c4001208000f101a518803002fc080088039a9800c60800b3f04d03480065602b00018bc1840002001ba0000060c9194000a1066200044080010d08001a3010bc9002e0802ccf000ccc801a048ff80054038de00024029518009008183770002c8803a,
  0x9ec547000008801e0d6bbc00100800371080085f005e75002608002cf05a8e0801010e84001683d0e900026080265302074480069de72800400802c1700d5a88012080015d00a8fc806c0806b95001c2c805c267e74001616a29800b408006f7054450800208358af00005c804c045ccc04da06ee80032a0a0434000635b7a000841019b8000e2b443400067b8f90004e0801307016ccc80ae080b41700150880960899ec00100804289001404800c040a4c00200805c3302021c8010080008308001070422f50056143e48000673cbac000c08001cf01c66c800661eda8003602c00c0076d49400006caf1fe8000e080e327004f5480100803445000dec802c08005110054bc808208064f90004508020040ff0009c0ef7b8015c1303a0000a080010fd31c04808c18fb74002e08032e90656e8804288eb7c000e2d28e80046,
  0x80033b06225080a808008710630008054080085903aed8807408133bd000a70802e080047f80e1f4801206e79000320530a4008e0800a990c0db0801a02560c00220801f0f0106c8801e0800445096f6c8096237a5000aa5057fc06ae080335b0090a080ea4effbc00cc3e178400341df964000608009550078008030083157d000060803e08006fbb302f48004048a8c002c2108d4001602677800140802f51004b5080940800bc3062e9880240800529022500805a080194505c93480140800443013b2c8088088b08700003c812039c414000c0cf954001808002dd00530480448bb9bc0012080020b08002ef0083e10036a65b3c00b208002e7092670804808014a113ae8080bc0800151224018806408174c50020408098080d4a5001990809c0d71b802ca5022ac01b61e369801740804b43012970801008016f701b99080360aeedc00380230b4002208041cb011e508014,
  0x80830b003f908008181dc00078358bd0001e080fee90027c4802220f130003808181db0000a08048081619f00031080061a8c24003408000c74d072480180312fc00bc169b7c006a0694e0005a07053c00d801c0ec01d0081005100327484a8080dc270001a4809818cdcc00160819be9000b70805a2f0fac001a08064db00039880649319800014083c0d90002f8800c0a28c0003c0922d800a80cf008000a084b8d500030c802c080434f000a6c805e69d5f0003608015cd123fb48012080015d0c15c0800208009490686fc808a0805c8900d5e8808a080b5a3002f24804c0852eaf0001ec801805ab64007a080051503d47880ca08003f5004794807e048d380398080026b504368820853ab28014a080010d09ba84803c0802add001fd4800e08003dfb5c3a0801e081228d002324808a080a37b00023080307381d0004c080112d03ffa8800e4d390c0016,
  0x80560f000bb880180812f310014888006080015d00dd04800c628fec00b60801675002f488040d0b64800149634a0007c08074a7000498809c04ebd00132086b75f00005480ba082be6500007881b00ac2a8000808003c704f9e8804e01db0c00be055770013a30d83401a4080030101fafc801e080e02d007ac8805805e3f8015e1302f4003408005657974b4804409bc463000014801e5ab54000a8080575f000e908004080115900166880023e584c004c093c9c002a0803c85023da8807a01fb640072080ba5f000fe080400c70e00078d4d3900002078f4400d65ab700000e04633c004e1750e8001e23b48c001808437450004e4802e0803c5b034f80813a08098cf00088c840c08000df014c1c80300853fbd00006c80b41c34ac0054080095910e5f4804e01c908011c0c2e1001da4ff59400640805b490004448072,
  0x8031c70071748078080031d4f358c8016ba4950006e0818efb00014c8010280000388f66c80960803b810026e8804e07f4dc010a080215f00645880060253dc001603a260001208000c50470f4813a0800199024698823808007130440b8803e08001b727d9dc80a035a20400380804a0f000d0c80466622e0003ea13354024a128eb0020a03825c0008080bee5009ba4802a3e9888003c08008ad08008f5001d6100400ac7a00030080349706774081340802eb10040d8800a537c6c003608000592489588056080003d08000431816050028080c56f0003fc802a8e156800200800f53001b98803c080159700c310802208003299a9cd4803808f29400820800a49002a7880600804f250003488044137ed000f017fb70045c085c803000058807e0c4c84027020bbbc009608000430561b08018180000b9c4600c00a08008c305c8bc806ea42c300034692418008a0818640066,
  0x80012500c5a080cc0391380024080021d24ca80804a98caf400240b73b67000004802469415400220800a81008508800208000e903cdfc800c38bfdc004808237c00760800b0300918080420800737022014801a08540cd000038809a08001f703cb94807a14d020001e08003f10800709004d45003a0216300014158db800520804e9b00c1d480500800d8b0c8bcc806416d604004e08088eb006960809008043cf015000806e17e6040006081f4210009088264080003b08000a744b5b1064208057890003ec804e0801525011170802278d28400060801d5d0050a080360802267006b7c800618b118002a274824006008008ad00bd54802a0804a4503b100809e02e3e400160b3628003e138a54000c4ec02c001e089b18000a081427f00212480421dac90001208000a783f4cc805a04a058004a080243d026e0c80462572f80020099d2800d0093495100001880e6,
  0x514e9c000e0800e2704d690802808062530033c0804406723800c608735c003008006df00955c801608005094fd760801e1506e400c00807e41000c3c800602bd58002c4dbd80001008006a100f7e08060a0902000a4080055d03d8988010059c58004a080dcd3004124826e0c2cb8014406fe400050081e44f0016a0808808019cf050370823c080134f002608817a08008ef0a544c801e05d458003408002bd00828080b0080682d00aa20802e0803e650527648042080028308002f900d5c10030080008b080010f0c5be100865f36b4002e08003350f3eb8803c0800a9700f3008032080060d0121948078080023900b60c80524224a8001814fa18003664d84400360800337004e0080b6080013917c7dc80100800d8700684c80623976d0000c02e1a800b20813aed00066c80241bde6c0090286d7c00068fd840005408004c7011898808408008c307017082822687c402d6,
  0x5d6b400200800dc7006e14802a0955f0b0000108016080521b00063c801208002cf08f0a08030080001708000654f1a01003c0800595043788802c0806c55004190803c64e3380022035844004808000590800871027aed006e08044f90011a880160800d8b00105c807e080130740f0e0800608003b301e33c859c22360c00fc11182400060223e8000c0a1680000408003d1005358809008130af000eb8801a0817a1d0001c480820800d3d223320808641917400641b57b4018824e8ac00a20800b8d0300c8803c01d18000420ed974002e082d3650002a0801208000b308001af051d45007a08000e903e3f8802e03429c00c0080004708001750fd165001e01a0700048043aa0000808002f9056e3080a80800e0900a78084420633e400200800e571781b4800a080007f31a8c88020080017b242f6880d20805d65017b6c8046080006d11c3288054080064d937cb081c40812e690002a88046080118d00308480625383a80106,
  0x803533000450803808002a13e8be0801c0802c5904ec4880780803e410004f8806602394c003e0a33f000580803ae5006180803008000fb20b92081440801369014598800c080002508000350a5a81001a080151108fcb4800a48b3b800500fe6c8000cdafc80001e30c554000a0800abdb1ca50800c08000610c4038801206357c006208021a101da108018080051b0031008438d3eef0045a080166d003a2c80140562b4000c153a4c004808002dd04f6c4804e0806ca101d0b08004080052700c6d8804a080023b04a62c8046080e423001128801ec42114003e080015b01c9d0802208005bf01ebc4803608000a308001f301b7e100860804a230004dc803a0807ce50001e0805a01c1c4001e08001fd007530803c2ae1a8006608004c1154344803e08020770118d080900807e4300c6b081f808e64ef000020855c0800a61077568806208019490020cc80be1ad07800440802e3f00a5a0802a08006650191ec8096080042d005060802e,
  0x800ce3001f5c803808009c70a29dc80060804fa9007b20802208136ab00204c80a8199734003e080decd00011080060800c830051a4802a16aa7000340b8ff8000808003f500770880520a64f400568a086800be0800053232a1c8602080289f006278805a21fb6c005a08009d901ec4080100801ac900102080320968c7d00002c800a03afc8001a080067f01becc808e0800a750086b8806c080032907bc0080fc08000e9080060d015d0900b40800bfb01a820812220a244000608038a7031df080160290f4005a080545f00d4d0808652a8cc003c13b614005e08030cb018cf08086134524006408069b30007a4800808028d909469c801808005651fe7dc805e17a4e0005c0801d53000848812c1b64d000781356a0000a08a510700003c805a04cc980084060ed0012e0f42440630ab599c001826ccec003a0801367005af080080801f4900676080460804d6b008e5c8042,
  0x8062d7000d20801e07f7c4003c0800c312d1af4803608019151c3ec08054084e251000048805c08008a50114e0800c0801a170a05088012084d2930003d4801208001390e7a00806404906800eab8dbec016a0528d0076008006fb071c10800c071ad800a408139bd001b108034080031d008e08800c0801b2f0040508056081727500098c80240802c23001a748010080078b0c455480020800edb0da0688010c2c8f8005408562450001b08002080193301b41c804e02fe30003a0800d3d03080480809909ec001e02f0c00028080dbaf002310801e08036ad00cd5c8036a16ec8001a08025f9003af48006c22b980078080169f00aa68808a080fef50002ec80580800359080050b00981d003632da08016e026214038c0f870401da0ee7c0024408014e3007998803e47f5ac002e0800935965fa0800eae908c0004066834007213b288002402d09000387b36e00022,
  0x80c577001f88803c0f2900003a086c0400140800107080032b01edad00ee1e2e3801220bcb0d700000481620800e21042280806408155b10001088488080443f00294881b608078d9003854803c08006bb867cac80520800a9900402080563c5d1c004204a4b0000407e918009608004c7013a0480480802e850012fc800201fe080042590234000a01d2b00054080013703133880380800f0d00fea8802e097344005408021b3000c24801a1a62c00004080139d000e58800c2266e000440800955038d08802e08053ff001adc803c3dfddc000848ad74000a0800185068ca0812e08010a300133c810806109c07a2084d1e900027080840802fed06ae18801a080010f0e7e8c802a080a351000ee0808408000c7080026b0144590006080071f003df480640809aeb001be4800c5a042c00240198b40032080ab890001c0800670424c00040800815004134803e08003552e9690801608000ef015f3c8012,
  0x191a3000120800755756474801208001fd027948806c0863e81000210802a0a2a44002608008f50373d08004081505f000df88006080144d0027fc80187d4e1c00120522d8004408000c5080010f0637a1010e71c70400c027950c001e0800d1300660880480f3788000a5c9b5c0006086aa800360800f0d0156b4804208060bf001848809c1ab95000c208003f50baab4810608000b508004a3014fa1007a24dab402640802b3104046c82740800c771512b480e408013430a4d6c81760800de746ac98800a1507140008083a9e50005e4804c08042dd0039cc801e080032b0095d0800e0b803ad000004802e080009508000b3abaf39002a0800a6f0033cc804a08017e10087d08196a3140c00080869b400342f09f4002015b34400460800b3f0636c0801403512800ba080818900034c806a089d9430000308006c71d84000208000ad080016717524100ac080199922b918804408001a51260e08012d9a7c400a2,
  0x93fb0004e530aac007c09e033500000c80900800d69006f6c803c0801c3300e424802408002592317bc804406d594002e08006fb003018812e080aa9500170c80406c507c002c3b4dac00ca08003b33c4dd0802c080003b0f7178806008058a30011f88012080402b00e6fc804808000d396d3f4805208032c9000ae08038080044f074ff080180800e1d011180801c08003b900a8488048080006108000c504a5c900e4080013901ca7081d6080011501543c808208000e302184081040800419088fb8805808000f1226f688036054fcc018208006790a4ca881aa28723c010208005b3002fc0805a02cdec00c4c1cc5c003c03f98400020a6f180016250e840066080fb1b0018f08080080041b005b10806a067074003e08001010268408048080092f76b710809c083528006a0804ab1002eec801e12b7a80012023a84000c081b4a3000bc480562adf00039c0804fbb0056088252080055d00836c806a,
  0x1e15e00004080016700eb38800608044bf002f1c801e080022d3365d080c83f4e400052081e637000714804e08000833fa98081fe0814ea30000b48008bb42dc0018060f8c008a08052bb005690804ea549f400223199b00062080553d001edc80640803cdd0013ec8174080386f00078c800208000b50ba3c8862a080166904fc6c8012080016f01cca0800408001bb080033d0204d9001208007ed011f34803e08074e70001e8800a080351d00048c80360800283080037101d7790050080834d0054b8805a08a54670000ac800c0800d1f00157c80540800c0701c93c800606add8016808002dd008728801e080056500f9ec80280800b65003174806e2ad0a000166aeedc000285f850002408220210007a880b20eed9400687246f4006408001e7080049d02055d0030093e34300003c806c08000670423b4809219eaf000640800139035b0880440800b470050c0804e34eacc00180232dc001010c85400840802a9d003b7c860e,
  0xa55f5000641045c8001e080006d08000950abf55002a01bc48008a06c3cc0080b06c54000604abb800a608003a900d5fc81b00801ac9008f7c8264080108700798c8234080ab73009da4801a08003370db2c880601814d800040a13a0001a5e34a4002a0801d4b008c3880883c4de80038496b88009a0b01fc002012a37c0090080006508000b5044fa5401e596d68001206fbfc000a080017fc5b650803808006cd0239208016516f6c009e08011c50931a880480847d800820530ac002c2e529c053202a25803ced31b7c000a0802173000d08800e08259ff0001e480460ed690004e08004e1011ae4800e0801f1b0dc5888010080004908000610412090002080025f01658c80643cfabc009808000a7034e74800408108f500015c8048080143b00128480547da594001a167128005208015b5001614801208037f30021c08008080059f65f2308048,
  0xaae808000a992e740020083ac4f000314800a029bb0001a5dc01c00540e14b40084090c1c01ae1741b004c2632c4c00020882f25000038802e080157d0014dc8026080040f008180807205386c0088080089b010dac8002040bc8000401c68000801d6a80004e0835b7500008c80c60800529071d2880280802bcd0008888006083167900006c800e02ff20005e027ffc000801c4e400040d3404005039b8b4004e0803f3b0340f083f00800a6f0a3390800a07533c003c08000fb06d70480260802033003c9880480558e8022e08001a3323dbc820419f72c00d80ba89c00280805e73000b04806c0865e670000cc800c029cac00180805e2b00147c802401c32c00020817bbd00185880640801c09072030802608031f700215c803a2918d000748ebaa8011e1694dc000c082395d00017480480800f7f028ddc801a,
  0x1c2d8000c58b33000020801db70a6294800c0811fc90009448058080092302d204807a089b57b0000d0800633b6d4001e0804c990254688030081ab37001e3880520b2674008093f31c00fa14d45000b0080664d007e5080420800607012e6c80f008006fb3a012480783060c400040800ab5007efc801208252df000090800c10000430d1478807e08bfec01b208001cf06291880be04698c059009532530000348024065eac0058080013d080015d20b71d001a080836501169080340821097000528803c0801b6b00681080180807cdb0004e0802408016390062e8802001cc580088080a3970005b8807ecade2c001834f614002c2cbd440028938b44009e080067f3cbc9880300800a4900384880160274d4005c0800dfd0a4f54803008003a102993c800a97fe0000320323fc00662e615000e208006d973370481ce080006508000ad069c31001e054aec000808018070240d48066,
  0x5baeac00304d6c8c01128ed79000622e0714000c080020b00a6dc8058080042757d14c803c07d5a4006c374c7c0134080033d0044ec8060080240500568480a6080003b29bf8080202c67400136059acc057e07f528001e03e23400840907063000014808a080014b04bf80805e08777df000024805c080163d0056d480044a7a74003814e55c0072080279d000890801065e0b00018080108508cb208020080dbeb001ea080040803bb9002ef8801e1e6474006225d3f8001208094e7003aac803a9ee680000c08000bf0174a880c616110c0146b7c35000041dab5802b208000590424a4800e0af34ef000008805a0f2c6c00420802965022990800c7d1068001608095cf00c1a4808c5bd044001e080352d0005d880b40820f0b000170810206226402106faec4017808004430d9d1c804208001af08001c10d64e9005a90054c004e,
  0x802beb05a8d88076080082302ace481aa08008f508c05883060808f2300024c801e080025f05cb5080440800517163898800a530e440122080186700479080340800515006be8801ad28bac0006040388003c080b2690014b0801808000e3139960800a2beb04001a01fe58005e080071319f2fc80020816c91002788801e0801b590445348070080030503d76482dc08104210001148008080136701001c801206dd300016080246b01404c80300898fa50000b48026842698007208453bf000134803c080021daf6fdc808e4b5100000e080079d002be480180806467005cb4805208001fd038850813a0226e4006038fa4c02f4d2611c00300803a67014d94802e086256d0000a8800608024bb002cc480180f12e400360801aff022b30806e080044900455c848424f864004a46e008005e080c839000204804e080016f0675c0802a6e2a04003c058f74003e0804ed7037a38801008016970b1a088002,
  0x800eb145cb9482d01b597c00180802be70006e480922d9830001808073930058008042080058118bb04801c080077300f59480864e6c980012044084001c0808047017184803e08003e5a1c7a080780747700030082b5d7000110803c1a4ae8004c080002b07c500804408421f1000088802a080b9470005fc801c0824b8d000a74805a0805db9004db8802608000b30800599024005004e8c79700040772530008a080159b1bca74804a0ce5d800bad4060c00a0080473900792c81b8083e4430000dc8108081e137000a7c83067afcc8014a080018503338c801001ec0c001a06b300003008138470003e0804c0801e130896b880080b0a380016219294005a08047bf008aa88024080002b9bbb30804808001375820c08024047238005a087611b00002480f24485e002140f55f80024080004308000650dd3d100380800b6f7c9780800a5065ec0054092bd4004a029dd0000c,
  0xfe8300370080121f2069d0800808b99e9000040807215161c008a080033700e4e88022081006f0000e480ba0c61b003fe435cd4001280fed00016065db4000661d298003e08031270164a480ee080045500be20801e210b3400b408013432fa8f4802c0ed3ac0010080005905c58c805623d39800120809de7009b54802e19cde80042080013908001df0fbf4d000808097150009f4801208045af022f6082a610986400dc0805b4b016524804ac2d718009c08046130404f080280801a2107434080240800c7722a748802c08142a90002e08060067a60001c091e399000018803e0813405000b3c8018080430f03b104802a08000f105a7a88022080296f02afb480d21e0e4000080395b0001608005ad009c8480420800e7d1768808026b03fa400160800eb9059358804a081a1c50003a4811e171ee8002c08000ad23e4e08030080002b080015d12488100483372b000462a47c40420,
  0x88c6c500005480185cdc240024080427301a274801e082748b00040880440800409c57a40800a0803ff103894c802a6aa8980080b9955800100801bbf12271880563971fc00586dee7c00327fbcf8001e080034700e464804605d69000260878d4008e080044f00b3b8804451d2400040b7e7c0009c0810dcb001ab8802c08000a31a74f080225721e4022a08018b3033098803a08025f9004c2c862c0803e0f029cd48022035a18003c088db1d000030802c05ecd8004c0800119058aa0801a080089b0710d480180836bfb0000f48006027f10000c031c880016080109321addc804e08000a36000f0803008001c100a5f0802a080274d0095ac8024973ecc001808003353b6c348042080ae13000660807e080112d0026948008080006b0519f4804208045ad01a8d0800a04d514001e163440001e080127100f86480060800409258d38801a04002400b8093f540092,
  0x25ef8016e08007f7048c7480125ca608000408000719ee290801208604a900003c802003af24002e080410900051080aa0803daf008a7c8108049edc00060801acf000880806a0802287000fcc801808001cd06978c800c080441700846c808c080308500107c801610d9a000308073c0002008113ef001d80801c083558d00007880c608013bb00147c80500327f40154031b240072085c6e9000090804208006bb0e669483fc080021d00993c800c0800511111ffc802023d2840034bed1b4008a080351703bdc080800d0fc0000434c518001e08057130002c4800e08cfe3f0000208096031e8c00360800b893ae3888012080468d00049c80282ecd7c0018080e4af00153c801e08001b1009918804e0faeb4027e08021e9010450800c080041b03099880160800dc752cc14801403f1ac007211678000704f84e0006822b950012c080b3450038f8847a24bef40004,
  0x9eafc000e080010101690080786ea490002e0dfd04001e0800d8504fd5880360820d7100009c801e34be10001808019ab034fe080c008002e323da2081100f0100008216f34400f60800185c33d50801ad23374003a6395580044080066500d160803a0cfc3c001e05289000240e1648005abd96fc00ea0801c8d00336081be0811cb900304c820e08000f1179418800c0585f0010e0936cc002013502c0006030818005215aee4002602d668004e08068d10003bc8064080526d020004806e11c428001612a944000e086270005402a35800480ad278005808000bf13f2d8807a080031d00a6cc803c1babd40030086954500011c80040c909c0012080005308005ab042bd1002a08014d50028ec8098028c9c00242c9da40154080107b0d7d8480c00226d40110080009d1485c4823a1664980258,
  0x57e3c001e08006b9002c508088038d0000aa088b94900001c80360800d0f22e640800c0408e80010080fe8f00151880082b3ad800060800e5d0055c4801c080127906b9c4805a3e3400001407ed78006c1ed700008208051790047f4806608000a705ee90801a2ebb74007e08009859de80082440800b1b1418e8862c08036cd000520801c080006b6d2d9880020a1fbc00304093e400ba04e49000280800cfb00204080600800107393c00804a08011a7010f24807c080033700582c8048b22714000e01af980034080876b007260804e0800f6b0502ec80140800fad01e3a4802a082348001e08000e9210e44808e01d49000d288b81c00800806f7901078480b4080107906a66c805e02989804281fc258016e04cb6400120802d3b009d78803a32ace4006c01a4fc00206302cc009a08060bb0020e88018082154b0000a880480801a2d2043d8801e,
  0x35ec68002a08004cd04caf48036080ebab0012d8800e081120d00218c800c09b474000a08001c94e930080b608003b902d47c801c05ca6c002c15af6400540802c59015e2c801608004b1d13c10803e052174001c1000047495a5c80201657040082266c2800080800bf500f1b88004080076100a3e080381cbb50000a532dac00120826617000768809208006836c0e2c8010489edc00145596dc0030080ad810051ac80340800359024dec803e08006a3028ad8803a22d4cc013408023c501e3c4804208038e100128886ea0800e95003814803603dd68004c080013d0177308014081e38001008020c50044e8800202a9d4001e0202e800060801645006634801608006531178d0801e380000354beec8036080024b2a4bd8806c0800fbb002370801207edec00aa083cc470000c8804e08dd6c00820a726800f05e3548005404fe9000240b5fc8000e,
  0x8005ad097b94800c08004d5a6c06c803008001cf01b5e48096080031306d088803008011d727bf68804c080093502c7c0801a080c829001964800408000bf08002690f44f50036086478000ed8d71400240b4d7c000c08004cf04b35c800c081a863001fdc800a080022d039090801203869401040eeafc001c08030c7000aec80549cf51c0026a7dcf80214080a5d9004e3081e808002571629208028080019901ee10843a080072700a8dc804e08000a7019b40800a08002837a0904803c08001850d69d480bc08001bb0800281027c5d00240805e4900a4d4809608001a5061568802208077350101dc8042080065baa3a00801407fb08009608000c5be13bc805e2f63d000020805da90017d4800c08a7af500002c801c3585cc001e411ea0003c0802c350042188086a3ed0c003a08059d1000408801e080c1ff0004448060506a6c0024022bfc01b805e70c010c200000308000496264f504e2080154901b09880fac0cffc016e,
  0x8446270002b8802a301554003215b4b000b80802e7f016fe0802a0805a85002ea4800c08000ad0800139158f6500661bf4c80018080003504b2e8800608061ff000f84804207636801f405654004aa0804d0f0114ac800408082fd0001ec8066100000d992d48c0080832647000178800a419c6400063b31a800240619e000300800e3b2b95c080061c2ffc0036225cd8000e0800edb18d394802a29fed8005a19c394002808005e70079bc80421a37900002060a940010338454002a082820b00034880f80809991001da8803484eb80009608094c300ad34805c21097c00340827feb0002dc8092091eb0000c083a5b3000058801c080363b000b408096080061f004a4c80860d7a5800580808f1d0042788102080003b08001a5218b45004808040df00447c800c1ac9c403ce0802ec3000fd082082c1d8000b008708290000e08028080110b0d059080c20804b6d0158d48138,
  0x41568000420800bfb0045cc802a08028310a1a188014080554f02eb80800c049288004801f898006c36f5000024080da7b00062880a032ed8800066406d40006628fe0002a0803ab70007ec804808013c3002a24803638205000d408018e504d918800c0804681000350803008176450007d080d208051f500346c80acc512c4025a04cdc0056409cfe80004080b7a900621080b439b50800ba08038c900312c801a498d60000a68c694000c4549a4000c6b0cdc003808000bf08001a304d9cd003002d61400280802b4b004bcc801e023ac000660806f7d003b4c802008234170001c48016badba800241caac000080321d00004188bf8004e083784008a0822f5d000558808c206ae000b40800f0b04205880c02d1a18012c08003050e0060800aa260fc005c042814001607de080012548e8c001e,
  0x2b0d200010081b27d00024080de08023c904ab8c80140801ad51662dc80520a8f180038082654f000f88805a0800dff00677c800c0800c3100dffc8022182178009e08161d70001348052034db8020604592c009c080052f79c54c800c021dcc004043140c00120fba7800260803b2300634c8040080028769de2480140c4774008a080ce7b001b5084f60802a8b00c9248026080486d00cf088054655390000a09837fd0000248054084ff2d000084803e28d9f800400a34e8001401fe10002e18eebc00320801471050230800a0800f4700137480a2080020b0c07c8800c080042700ab608128080090500fb9081a21c5114000e0801529081070803a080014b0a97f480120801fb500109880420803367009fcc80362d1938001418af00001e0640f400280800821041bd48078080026bcc7c2c855a0810f1b000170816008001f700cd508012080010106d584802a450948000c,
  0x40bbe8001e080130d2e5d148096289b60049408010a30053f882d00804f7500105880360803fe900056c801608001cfce52c08012080d3fd0045e480ae0802173000cc0800605d03c0020080c4f1000ab4800c3ccadc001008009770023f4802c088d01700011c802808001918c8134800c2a078c0018043ca4004a080560f00f6f880ac084d473000060802438b008007208577630000fc80420800577242f7080bc0818f350000e8800a0801c270bf4e48056070a48004c080083f1973a0800e1f9114016c4a31e40498076f14036008000671b55a4802c01fe340048300104004e080011b08001990267590012080c301000e9c802a15e30000a608127a30001ec8036077ce8001a75acfc0006080210d00981880220800511048534802a08e170000e08174c50003c480300b852c003a0800db73bda80803e10073c001e038df8002852ff3800300818b27000708805c,
  0x800a6f6c19a4800808380cf0006048028085bed100003c800e0828487000088807e08075910001f4803c08f264003c0804d5900ec2c80280807e7d00a974800e080094335d2908006087815b000154800a1b00300030080867500ab3080b6081c0ab0003348066080076d0063e8802a190d5400040800c9512ab54805a0804d27031cf8803c32ef50002008002230eadd08018081683d00092082760800b8d891c7c82f21ccef000c8074000005a1d434c006409f2ac001405f89c0022254358007e4b0804000227daa8003c0cb3e00096098ef0500001480c62b5508002a08023b10abe3c8052080141b026c108008083e3d10000a0807617e914000c08006b90cc2048030503cc4001e0800595022440800208001750cbd2c805208008291a0e68809c030ea0014c0800167052918806c0831117000110801008025f900237080140801bbf036848802401b9e00054080b141001df88058,
  0x4a9dc01261711b00110c1c0f0004e08002a1087bec803c5a3db4001ebba8c000160f1fa400320ba590003a0800de50b89ec803c81adc4000e0331d800763eb41c001e08000c708003e501d88100c6080366100a9bc801e08eb8fd00001880144384d0007ea9c26401c21d471002740966d8026001d3f80106080146b00431480ec080357b00162480100800fb30011dc80ba08161a10004b08012080ce2f00066c80061e72c000bc024668001e08017e9063d04805237f5180042080008302538c800e08001f31639e880361bf2bc00ae11f600000a091fec0006242820003c30364801b2080069d01c334801008007f7c8c9dc8038beff0c002408010c10089e48022146e38004a0702340124080067923166c837e0802add07e0f082b298f604002c3d7e9c000a080001f1b21c08038080013701b0b08076,
  0x80ee09000568849602b404007a0802ba3006638802408041b700e330800a4ef96c001808009071b0b4c80080464fc003408040250008dc8062272e90004c08001d3097c38800e1b0b24000a080051123515880440abfe00046c7266c0018080049d00528c804e0800edb0011e8808cc6ac9000481f8220005a0363a4004e037d300046a1a51c017002d76c01740800e7d00f34c850208ac48015e04eecc0006046c300022021474003001f4c4000c080003b080004304ba75002caabafc000a08004090278e8801a0c2134002221429000480803afd05730080180800cf12e6a10801a0800239080044900aa8d0028080bb3d0026ac80120800a4900b3288014080562f01d200800401e468003c080032900c780805a6c93e40026390580011a0817f830002a4801e042a70024408575c500010880200800ce501d24881c808038c9008a98805e,
  0x807e7100523080284d88c0005c0239180010082c68002a7394340012a831b0002c0801525017578802a178d5c003039a80400241f1494007802683c0018d80bd40052080008305de28825e080125f04c0a480362520300044214e380048080033d198cb8801c01d520000c8af6a8001208247670003b4820612edc802be08c7ec02ec0c9d74004e080383300f64880740800b23aedf40801847a7d0006008018d10095908022080a6cd0006b4801e08029d50088b0800c0801dc50043f8802010f9e800700612a800560806fe300049c800a08001c10641b8803e081aaf10005bc803408001012b4c6480801654ac0016080bc03000138800605795401a42c7324000e0a07d8009c081147f00032080d0077280016e0801b4f0049bc813208011a1004740809808001b7080022d098391001c084af8003e080e8bd00176c8042,
  0xb7858000c0300c000320801357273cec8022080004f2cd4f880307eac08003208149530011a48030080130701d95c801208002c5092b70807e0819937000194802e080107311014880b6080c4cf00464c802e0800d3f0028b0805a02b5cc006806561400460800a8b89c5e08524878d2802b685b35400204daf14003c0805b4b02737c8010abe1cc003c08080ab0023dc80140800119080033d00cf1d00b8080924700059480140492bc0004080d09f0037a4802a080006dc3618080080800493080085d003d110060080a693000dd0803a0812d2500014480060802f6f004c50801807560000c80385f000780800407010780806008001cf5e17408028080024b025a70801808006410255c08030081ee530005a0801e35ae1c004ec4e0480086080070900286c8082080fa07000d68802008025cf028358812a0ea414027608002e70291488470187418000c454480001c08165b30019f880060806ca9000aa48056,
  0x9f12e40012080045d022db88072be5f0c00800805bd500053c804e0fe9c800600800c118da9a880a808c88a3000058824c08001010d3130801609f9a9900000c8030080fcb500021c80b406d1dc038601b9d0003a08087710010a4800c0802e9d000a44800208380830006a080780807fcf0094f0800408089d100cf488018080008908001a50ca489001e086b23f0000fc800c0c009c0032080037113960080d2187b64010805833c003408002bd00882c80180f7ee400080821563000094801c0801db7000bf4804e08000a7915f3080fe08010f1000fa482b8638e9c00220800337525720803c080e7fb000198800c120510003604656c000c080017f03fe1c808002bb94004027ad040030038a5402000744bc02da0c12180006d28e2c00489c3e34000808031d500d724801e01f2b00048193700003a0805ca7002acc801a0693f8002205ff34001e,
  0x24915800a808001cd080025900a7d9003a08004d563a074800c08004eb003e7c801ecefe200200080a10b000ce0803c08013f30395c8800a083513500015c805a08a337f000060801a08000b5080011b01714d005e61101000240800035057288800206ac940064a1ace4004805a5340422080222106b338801e03bd74001c08164750012fc80a80992fb900000c80560802f1108a2a8807e08000e503749c8018080769f0015c48130061d1c000608051e3032b80803c080048b061db880440814665000e808208c46470002a4b4be4003619ecf000ae487e3c00200942a0b00001c80722b7e70007e086622d00002c8024603e0c001c095cdc00a206ecd001bc08604090001f88308024568003003bc78002819f3f8002008004550bd6c8803608085a30001b4804c080051b00a3d480f822a474004c0807dcb000a4480126f5bc800660c9f0c005604abf0000a,
  0x1ab44000e11ae080018299f3800660808acb001ff480282748540036030b700026080d3eb0001c4804809c774100001c805e026e98004208035410040bc81040c53cc0180080872b000694833608000650510e08004507f7800187021f80060025db80014080064700290080283bfbb000442f6d88000c080268300077080a6080e243000b0480aa43f9900106080079d800acc80f208000b3080052f02db8100060800713ae1d84804608017e11edbd8800c0800eef00e4f0801e080443f0007d4806208058270004108058080011b05982080740862905000038807208012bf0029fc802e080074b00409880060804177001eb4804e08008dd02fc7080960800a8b02f574805608127070009e881cc5bbae001d00804c7f0004c0813c514068010a5d6a9c01ea080010f0dbba08020020f600010080012500c480801e036174002007114c001c0ebaf400680770cc00a2,
  0x811abb001d008024080496900491880040de390001a020d5c0058039f0c001e08059f30038d0800c0804a4500b4a88018023bc80006023afc001808088cf00174c800e08881ef000070804c285af800980802b6d00f6b880f40800bc30159c083140710d804d40803d7900af10818602b27400187cf49c003a0747c0005a0809ba70005dc803608c10b50000608014022988001c25d1c0003c0807d5300145880020842440010057c9c005a080021d008d90802a06018c005c08016eb04780c801c2d65c4000c0802d43003594802c082218f00038c80423c12c8004c0800fb505442080682d4d5000f601c69c008208006c51fcb6082c00813e77000620802208095e30003cc80363630f0002a136e6c00720800709d975f8805c0800f0717c140818a60584402060886fc300002081ce084be400b84100c4003e0800607007238800a,
  0x116aac0022448c8000923fa0fc0676080060d195f90803808001b10181008004080006108000710268c9000e07052c000a0868f710000a88002069bcc003a0800c0b02aab080780803cb500066080480802ba303f930802a0c02dc00200275fc011e0801ad507260080321760ec001c0826d8f0000cc801e08016f9005bc88018080316700aae8800201eebc0006080009d0895a8811208185f500027c800602f6e8004e48e244000e080029308002bd00860100240801855002998801ea70144002e0a0ce000080806ac100193080060d4164000c3a7a6400341bf66c00c608000d30f5e388066033f3c014c0817ec300016c807201f91002d4081be1500028882f60405c4012c0800815001f5481ba0803a6d024ff08006045c0c000c01fb6c001408051970081ec8022080038b4c1c40801a51dde4000c08001cd0ac56480700a2aee100000c80120812dd30009f08038,
  0x883b09000078808408000df044880803c364d58000208693490001b4817808000bf01b60c80bc13839400dc082662300035482fc0802969000b14812a082119d0003488062080016f01cb448072080045d49f1f0808801fb6000020285dc001c2cdb6400540800d79019dc48020080d98b001ea4803a5f0ad800b408006fd003ae080b60801087006f4c81840801b3b0ab774803e035b70002408006470042b880220c42cc0006080017f0108d8802c02290000424f6064024408002a5080055d00e04d03ba0801a7d01f38080140800ed502e4f8802233e1e4002cbc43d40088080094305e11c804a080010700f5488096091c62900001c8066098d153000020804030ca20003c080016f023868802008d16d1000028807808075e5000e3880fa3fb844000802690c00280b847c001408465b30000bc80340800b651ab5e4803e08008ad004eb88006c505040042080425303f8f8809608eb7c018c,
  0x81eb390000cc8168080034708a5c481ec080a7c9001fd480c208024df0177e08078170990000602e60c004c0d4cc4017c2e53c4001208021f1073d3080ca08000a30a4ed480082b579c000608dead9000040800a0800ab50029dc80385d361c00160a1b5001aab642c400de05af0000f808091f3009e9080a03e48d0000e0800503251abc80060806da5000908800c895990000c0830a63000428803c080186703e5008034219978008c0801fd3006580802e08008832e200c807a080197901d8f0801ed36234002408795c00220801ba7020f88805088688800de02d05c059e03405000bc5719580040059e680026080658f0092ec802408042e3000aac800408006bb0079bc80aa0d3ad8000c080189b0026f08046086634004401e16c0016080137b0684908042080060d05f8d48012322db800740801c8d10030080d805f7d00064,
  0xab14380010080189d008e088054bada400024080079d00a398803608016e10098ac8012021c18003e19141c00761018800020721e4000b25c38a4001e08005992464208048081627d001290807e5ef7f4000201e8f0001c080013d915708800e01dd7402f46787ac01f8143284003608022e10068a8800408043af028fb0803c0800515652d288032080433700155c800a0800653d6248080a808002dd094110800e080018d08001b1017975001008009e30248c4802aa225e000480801ce1000810812008009430065708002080082100297482a60e5180005208000e308005a703104500068cac3000120807f3d008394804208009eb92860880300d8be8004e42b79c00020a18e80160080004f080079f031ff900120800acf05583c802a08006cd137f1080e0110e3000400812eed003450800863aa60002a5bdf8c004c11bfbc003c0803bb7006a14816a08000e908000ef54aad9008e,
  0x53153c002e080059f02e9e080320800acf00ac34804e05ada000a00738600030080384700ac80808a10000172af3cc800208004a9034f588018080b5a30001a880300e17880024024f700048703f00001c080009d28fb78820a085c58d0000b480260899b95000038811e137d3c046e4a6c70003c08199450001c881741882b0007a081c23b000214800c0806a2b000ae48006419588008e0807669001764801a08b3e800241aa4c0001c0800c8903a1288002080031d02de3c8042022880000408198f50000a880bc064d0000663e0aa400902177740150219f7c013e080149f0b2ac8801c080072700294080483f4a7000080877c830000a0803408000672c191880120812eb100021c8050339ab400460800c830054d8800c080c8cf000bd081be0810d6300011c83a2081f7db0000d081bc0802c57004408800608006fb2a6a4c801612b6a000180800b3f8f76308014,
  0x80201105693881120348cc006c08000652cd0e48018080440b0005f480ba0842a07000348802c053b700024080fe4b00020880540800b8d003880841ebb007400207795fc00220720c0003c0801fe70018488050080175d000aa880820800757023bec80360800eb10ac368800e1272f40016081b91f000630806e0801877000a7c80cc,
]

theorem S0 : RSFrame.seg 52065454000000 52065454997816 0x410400000110500114000114100000414410014410104104000000110004010004105041504004441404550000450405051151045551440451410550504451451141151454455550410455551450555551551451555515514551555155445515555554554555154455555555555555555515454555554451554555555455555555511555555154455511515554415555515555555554551455554555451514555551554555555554455554551555541555555555554551454555555555555555551555555515455554451550555555511415555511555554455555554515515555555555415455555554555455554555555555555555555555555455555555555555555515455555555555555555555515555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555511555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065453991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52065454000000 52065455000000 52065454997816 0x410400000110500114000114100000414410014410104104000000110004010004105041504004441404550000450405051151045551440451410550504451451141151454455550410455551450555551551451555515514551555155445515555554554555154455555555555555555515454555554451554555555455555555511555555154455511515554415555515555555554551455554555451514555551554555555554455554551555541555555555554551454555555555555555551555555515455554451550555555511415555511555554455555554515515555555555415455555554555455554555555555555555555555555455555555555555555515455555555555555555555515555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555511555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065454 * 1000000 ≤ n → n < 52065455 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065454000000 52065453991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065454 <= b) (hhi : b < 52065455) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065454 52065455 RSData.cov b hb hlo hhi
