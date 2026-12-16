-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999649
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:39.909667+00:00
-- url     : https://prove2.me/submissions/d8559e7e-cc06-49cc-9bf8-7021ab6c994c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999649. Every even n in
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
  0x72b9f000823cd43401ec0800cb915401482e410d11400540800295080032b007d55013c0802f4d00407480c6080002f0800191394021000e080c22f00217c8030080572301e3ac80822284e000260802635006ae48004080079f06dee4803c09c21c0060165d440038622aec006c023984000a08031d5035268807a08002e702e4a4801c08000ad08004190236950020080c2b30001b480189f3a6400f60800337ac39f0800a0810a710000e481ee0800989002140811822b990024808022730e9e00829a0be580b0000048022080031d128b68804e080026508eb0c8084ceff1c002608001072f0378803c0800da300dca08048081eeef0000d0801214f5b400460800e5911c2e0802a31ddcc001e07971000380272200018080694f00031080340a99c800060803df30030fc8012197c58005a0804aef009c24803c109b0c002c0c261010000048010053544003ed3de48004e9c798415f2,
  0x663c0008009e0c001f808195170012d080102c7bd0003c080017508004e101c279000cc34c200050080049329cf00803a0808cdd00623482c608004c135390080724bcbe4003c0803dc100160483d0080035b013fec8002080730d000200802e080063d0047c48006069df80006026c64008c082ec4b00006480220801a7b0015f08018080188f02280080682abe1000249a2818000c70823000462dcfe400780800b0300927c80120817500024081174f0027488012080b7470034d4805a0805b4b012f908084080257301447880cc08004253759f0816408016d90075288204081ab9f0000a08058c292b0001a9b63d400280828bd700006c81b830f5cc002401e26c006406075c001e08000bf644f10805abf976c00a8080006b08001a538e6ed00500809031007b4c800c083bae900008c800408087470007a480142e6e4c002208000f1010f808038081b79f000430801c1023480074,
  0x42b38008e181dac00180802051001b9c800608000a30378c0804838a390012808789c70000208070153d8000bc08027770ac9288154051a2000b002d40004e008008ad060c40802e09fe64700000c803c0807c49005bd4802a0801105053598800e166d3c009408009710f930c804404237400520800f5300da58803201d5b4007e08078830002c88070bc059800960c669c000c06b424003c08008694717d4801a0804555022318807008057a102104880120801127001a648098045ed40012080080f0264a08022081185100014480b644bcf000941a6388005005ffa8007e40302401260800b03002860833a2a6ce4004a1071080052080560f0012e482c41a919c003024264c00320800065326c98801602e404004208005d10402a880200803fdd003e0880120801087183c7c80f60817203001b68800608003df1cd48c801608017090059d08078,
  0x80040f17eaa8801c7ff4a0003c08427030002b8800c08000a7080010f4f989100500becd0006449108800a29abf0c001a080059902e73080163775bc006608019a30019f8801a081235b000efc8060c8a4b4002e086f33100007881bc0800fd30da0d0808a080b687007e24804e080006108001a30a17c10008083439f00011080d20802a2f00351480ae080155f00ac70803a0800eef0f34bc81b20801e010360e8811e03c5dc004e080071301ad008014aad9c8002248da7c00240e4894003c080b1b300069c800e08000b3079fa8804e41371401ea08075070027d88014080a2af0024e0801208acbc700002c802805e7640038080188f03260c854c080006d0c7dbc8016080006108ddc881380800aed00b86880740808be1000be080cc080010724e588801c0fed9000aa67a1ac0034080ec510001ec801e0801915007398801403c2b0002208bc73b00006c802c1ab3f4001c080024b012ad4804808051a7000ccc801a,
  0x80010f0c6c68800a08392b100060c88120801fb500832080163c5c94001ed8448800187a33280056badb8c00160800e5700f390802608001df212dd480b2b2d700002a89664c003008001e75e764c800e0822e83000ef080061b820c00220800985004da080120d7fdc0054080cc41002844806c0800517080052f0095050020088a5ad0000f480fa02c0e8021226ae840012201940001c14a5280032080013d080077900c225002a0a07b0008e030834004a08001c100bc60811ecb2fbc00060801b55009d088018080059305de28800e080029504dfa4803603896000c603175403b82aaee4000208132cb000260804e08045050022dc801008011d7011ebc800c0800685039a44803e08480f10002f080c4081cc4f0012d881680faae80002ac6f34000a080020b009ba0808c080017508bd0882a00801bd7022e5880d878f3f80036af5df400340de57c0056,
  0x80438d003b3c8010080065365e8fc803c0807bb3008fac804403de2c002a2644b8001e080970d001c348046493fe00080be5d6000ea0816ff90000c4803023092400040800905018a5c802c080269b001abc80460820801000180804808005fb0f0c3080f890d90000480802c5900aaf080fa080daf5000a14802008000c70c9ae480480357ac019e0c64900390137f9000b4447488000aac70c4003c2167a4003e080013308001610331a100880800355005490801e08034d301efcc805a08045f50055208074080eae50010788004080037312f6f0801e08119ad0000cc801a0804bcb005080808809e25000120803b7b01689c804a08011e71d82b88060315aa8006a0800959aa613c802c06867400460807ce500c0c080746916d8003a080071300548481140cd584000e080003b08000b307ca2100420ea9bc000408001eb00ef34800678dfc8003c2234d000422828c400da,
  0x74d168001a03973c007208056330008f0805a081c4fb000cf4802808000a7080015b0523a500020801b4f0009f880426c41fc05f403eb240072805f780046080767300ed3c80020267280070189a3800740803a51009b2081060800dcd56d204806604d2f8004226a03c00600800e3b004bcc80360808a4f008f28801408268d3000430804c080599f000a38804e08012cd0013a4804837938c000e0800bb90ed47080040f7038000801d678002208003e500df2c804e14d618001e08004ff0205a4800c5b0cec000878e1a40016a2f70801409d25080078080474d001a48845a02ea6403c00841e1b0000fc802a9a9a70000e080050bb13b0c802802e8fc00080819df30002cc80dc0801e01003dbc8056080ea43002830805208073c9000c6c80440800239080033b01a0d50010038fac001803ae3c000608003df0e1648808a084ca6900020480440800e57003dcc8018,
  0x2d6fd0005a080025f080051100bd65002e080373f01842080320800d3f00e34480280808951003bc4809608031210012c0802c02ea98036003c5a800164a301c000e081715300016080100800493039e40800c0262680044080017501342080e80801f67077490803e080017b00eda4805e0c84180006d3fa3400ae0800ddb0c4dd0803207982c028e080143b0b5a508010664bf001740803865000bb8806c08040eb00d590807e0825129000114804e080001d080006d091ba90002080cea50002a480181c70ec00240c6285700000480960803611000a70801033b2b00054086476f0000d8801a0801fa50022c482b008001af0a2984816e1b0ca800440b489000161fbd2c001208000e301e600807808019ab00f3f08074080091d002258805a6e2eec0016080001f0cd488802a080083301a994801403f3dc001c08000138c76fc8026080c27d002a28804205fdec00587b6c9c00509563e40046,
  0x8ff84500004c801008000950f468c8086080010108006d900e0a9007208026c9037634800c524a2c00b209b418007809dcc7d0000188002080204700b75c802a0800e210012b080d202179400ba3e3d38003408000532953b0804a0801fe1000afc8166080580d003630814009574510000108082191db400f216bff803fa0803e110007d480b0285ebc000a0801867094920801e06e094000c03c03c005a2ab9580008080025908003df0087f900420486dc00fa0a3e90003008257db0000908080710cf0004e08d5df700004c80d601a41800800802b270ae998802a1599f401200800199026e6c81900801085002274801e02bf98000e2d892400580964140042471a3803f208313bd00004c8112026fa00044046528001c0800089021360807808002c500e490800c0800e0900b568813e02d2040002081980b000118801208028070129dc80180ef51c002a,
  0x8151450001fc80120800293011b48808a12744400ae08093ef00036880fa05c1cc01ac080042dac4464804801f174013c0800b5700215483920844c93000080800a02daec000c5db1fc002c1699e40052080001d08003b313a35900180841e490000a88014080010f9f8b00809408022bd000f1880020807441014c748042080062b1694f080fa080055108005cb00623502b4084722d000044800a08263b90000608006080023908006110070d5007802bfa4000e0801085003398801c3290100044080a535000c288006081447f0000bc8046080051b0a55d080721bc93c01040c608c001008015bb0068ac80560801b8302d2a8801e080110516ee3c84f688c2f00014068e48005e0801b3b004dac8036082440004208e2b40026b75810000c080040900d7a880300810e07000f38805a08e455d00004c801c0803a31032e7480540802f0900177c821caf7e740072080254f00a1e88056080069d02879c800a08003cb0300d88032,
  0x8039eb001280801008006ad00f0608012088330300015c80aa08003fd08005db003a19003408043370199808012111c9c000208024cb00533880820808fb700b94c8042032cd001040800a21285ed880ac0804d950010508132080010f080028700fe65028e08004cd9c5190805c0479a8002201f224012804e74c00541b017c00840827dff0006f4804608a94a10000788138080004f0478f88114024ed000840853549000078800e13b7cc0078a5793c0012072058003c26c360000a01ccd400120800409197e6881b008129af000288800840ef98005a0a14dc004e02b018007e99c8bc008808001cf00fd5c804ab692b800240805623002bc0800c08029a1000b4880a80801faf0012e8807c080009502ffa080260cc8b4007e084a83900009880be080017b00f324802a080006dc84588802024297800a6080662900ffe4800223ec1800c0092af8003c2f84c0005a,
  0x2311d4006203bf38002a056c14001208024dd01a2c080762ddcd40002bae9b0001e08092c50033f4801e03df180012080015108002ab03535d005406ec3c004208027c1005e58801608099e50020948084095e0450000248042080af57009930802a08003f114a6cc805a33f0180014081b5c3000be0805408007b51dc758807602b224006c21dd4c011a0b910000aa0804e050080248190087d59300008480563207e0003cd6ab18001e084c66f0002ec809c091fcc02e20800293005bd080340800029080002f773e09002c0800de5053510802e55c6bc002c080092313d48c802808008db05514c801e080050b0acfb0800e0800bfb018ae48078b59de402b8080251906a87c804c0800593046ca4800e09fd0000821ca4b40006043410002c08029a70018b8804c080040f004500802408009890065b880120812f71002244806e1db5f800be0803f4102910c803e08087a9001f408120,
  0xd82d4801d008030d101631881a22e4154015e080014b08001a3146c9900220a13eab00000c801e080265300f6a8800e080041b017bfc804808013ed00373c805e080005302da20800e04ef7c001e73be38002e39a79400ec10a054001c197c1c001e080103f0404a0800c08000131308a8800e080006d080009503c57500361f4680007e080066501e5d48028080a94300126c826a085950d000060805a75ff24002a0801a89000918811608011ef003f94800a09c2b2f000018802a0800c6d0017c48500080632f00088c80cc08016f702d614802869f684000e091fec10000408070083ac43000720804aa4f32c004608000290843c080500801f010016a080047076580026080ed1f00017c8048080ba17000ee4801e121a00000a080246b0007ec801e0807bc70017d08062182d4c004682e7e000bc08023dd004c88800a46e834021608019b506dba881b6121d9402b2081ad4300151880c62061fc02e8,
  0x80018d0300e4801a5bb718003c3b7280008e08002a502970c8032080ba790046008046b4b16c001208000bf0154b0800c080377f0007f8800e02acd4000a080074500e238800609126c0032080155f0ac46880720803bc301c39c800606335800122bf3ac0078024c2c00421a44d000040212b8002423c340005621d2ac003c0a01a91000014801e080156704d260800c08003cb1230c88364080025f080052900e88105a8081289b001390801e0c7294004808004b137b194802a08028df036550800c056e5800100800101023e3880a836943800566d5364002e0801039002580800c08008ef00e1488060080052f0800727004ff900420800989ac0f8c803849f624006498295c00020a5f339000008805877332800a208009a900e7fc8026299fc8003c08131a1000f50801c0800443011ec8803c080167500af8080ec08217b7000308800a08000e3080016f01a04d006e08198670006f88388,
  0x8ae78004e08a4f9b00008c803002398c005e04b3f000482265c0005403a7b8009808008f90da5e881bc080548f00cf10843808006fbd4840080ba080020b657fd482740a6fd4006e576a58001e51f8a400160809e6f00b5e0805a09213ab00003c800e080570700599080045f70480032095c18500001c80285e569c00206880e40046080062b08008e90028c9000e9b7524002e08005090458d0803c080001f26716880480801b7300c078803241c95c00a2080072700ac60800a2458bc007408a798900008c800a080470504c1d0801e06570c0126034db8000e6a14ac0070080017b0c1674804a16c108009a786d44008c0f49dc001e2a469000340800d696adbc881d070f98805080801d7d18430880ba08d4ec001a6c82f0005e100002516149c8084080024b04707c803e085e0c7000130801208020b90024f480520811171004e18801e,
  0x3c3fa8002a47ad74000c0803929000984804408001c1080024b0134d5001e08008bf152b8880283f18a800e4d5d170003802e8e000123c5b9c00060800b2300bd50803608007510fe8f4803c08ae49100001c80e20808f6500358880180818fc1000138800c0800c892c898080089b8ab0002406e318006008098dd0047a8802408007cd00abe0806c08001c906cec8805a08004cd0084dc806a0800a6125b6c0852e08a5f6500003c839608203b30004088036c314ac000c3a1454005a0800d81020700801a0812faf0003ac8018394e5c003c1282640022233a60000e0805e6900101c805a080020b05b99080100bbb30002a081938b00030c804e08007cf070200802a080b9e7001a04800e1c60f0001e5b1c8c007208057c5026510803c060008004608010870271a4803c3db264004a0fbba0003025b20000340801159003ac8805c0800cbb67ace08030080c005001a80803c,
  0x3fd7fc000408003fd00a1c4803c080673f0018e4806c98b2840030213504000809d96c005a044bf000c0081a1a9000190820208084e3000a5c80b0080d4ab0055b480280dbeac004470228c001e084d6090000e8801008003b30feec8802408179e3000690802c2a44a8012a06a50c0044063fc401260859ee70001f083c6080134306011c81a25f6760000e792d34001e19b688001c08000a70e9070801808014e70191a080181d5ad000740800bf5264ad880420800955bb630480700907ec00c806565c0058080044307c77c802ad2e43000140b18b5d000008806c116a70000a08063b3001af4806c097ca40066182658000e03f10c000a06fdc8008c093fdc30000108028080061f04eb4084e00800011080008311040103c60276e4000208005c90108b080120805f27011264800c08017bf00530c80361f44b80060576fe80058,
  0x80009708000c113e6410058189b100008080247d0506008006da846c0046028b480044027f20001c0806fbb001608800208041350052f4801006fc6c005017551c00700800a8b07e324801808053e901148480c203a090006a0800b9b4bda9481aa158178001408000f102ad00803a033f0c010408411b90000ac83c4080103d001434829c080042504243c800a080010d0170708080331310000c080401b017a98802802a738000e08004c7003bd4801e0427f0003a0800ddb029604800202d1780018379388000a080a3a9002c3480721ce690000608009ef4e5b8c800c08000e908000f144be85004e05e5f000c201d4a4012a080009703e8c88002081d0f30016ac8106080018d00aa5880e602143c007c0804e1900230481be08134ef00026881e632d674028c0e562c002a080058148f1b080180800013708c0080021483cc0046080bb4b000a50802008072d70005908012,
  0x800d2d01780c800acce4d8007e092f9830000248116080013d2bd6c0801c08001990e1ca88068229cd8002e0806e4500d764801408068c500044c8016080049d0398e880060801ad5002d248018316fec00321194e80028027348005c0800cb5079b20812a080035500450c805605fc6003520805dd70086dc82b202dbe80200080013307b098801c4dd42000020806193000dac806cbcc89c0088b91894003219d230001808055510035e0800408000bf014f58805a327264002408089fb00804c800e080033d079300803a083f5bd00003c803208006534116588034080006d03c5408012081e8dd0000b480020801669002188802830b23800780800097076f3880020807c1b018224803c08012cd10b7dc80420832da30001b8805208006791dae4c81f408009430270dc810202bc7800ee17e2cc03421e4d88005a080006102748c83320800d8d4ba730802a09119c001205b3d8000c,
  0xc6902401860dc00800601b5f5800a419720000060a99ac001c08000f1080013d1807ed005acf661800180803e770036788006080127902f43c803e02d910004608004a30068c480e0081e4130015ec80a808005c9005c848174080188500e804815008014450044fc82200fefdc006208035b7056d588024292be00004b25f7800560805bc900031c82d00817deb000e14808808012df269ed4804e3df6e000300800053038b8080e4501d9800180803c0d00ba4880060805cd70150e4805608005d100c4708042080021d02326c802208066eb00055880ec6778700004080015b080016715acf900140800065055400804c080496303b718815e16f3dc03420800301211118804208cfb5d00001480340800d8700eeec806e080001fab61608048080856300199080ba0807079001e64811208000a704eb58805a0222b40122055cc000e20800a7b4571948008080ebfd000bd4802ead547000083389000042,
  0x85e3af00010480220800265065a48805629ccb40162175768009423fe8003a208022e5001104806e02e7e00016352d04006803de44007002ad1400620800f5b577cc0801808045bb008d70801c040d58003e4fe82400063e41f000340801acf08fa48806c0291f0004a5fcf84026808032b30208d481740d45bc0072080002b1390e08074098a595000028802a08013ff047adc8024883d9c005a080cbb300083880220812a73002994805c020b3c00880849b6d0000b481e002358c02665bd0f00006080f9a3000334803004721c0036080071f03c86880645fe170005c0803d03015c5880228a1134017c0c2eb6700000480c40809c2b0005f480e601df78001c0734d0001408dc97b000058802e1350e4000c080002f07031481d6080023908002ef0193e9005a0800dd50b4cbc802a0f9220004c080018d061338803287827c0088,
  0x4e4c800aa368a34037cb14644008c08000291ac584801c15a5e4003e09101df000050805208007b5b53f1480660804be5004bc08012bfa8ac000824bd14001e01b490002a08004c702a844802e02b0e0001e0802a0100062480140801ac90024ac804c1b279c002c08098bf00041c801e08002bd99feb08006080398b00283480be063b58006e05154400f608127fd00014084140807f610008f8816e0807dd5004f9c8046080071f054ab0800c0800059072258802008033ad000ae8805e08005db0569ac800608004fd003ff080420812445000294801e083f0e50002d081a4080574d00e178802a080023b48b7fc80c6080035b1cbd0880184a0c88003c080469d01c800800e08bc2d3000034806a9fea30004a08013d900b86c80240811a25001114800402123400c83e3f4400540541c4008a08058970006e081128eb63c001208007f7015eb88020505298006c08014e3011c808012,
  0x8002590132cc801803eab40030031b5400021cf67000640fbd78003c0808bbb0007b0801208031610030e480140812dc100061c80761f9cf800fe0800925057b9c80ae083220f000100802a080dc5100010480180803577000e14804201ede8008e17b89c00420803a31000858819a081758500171485403a5a1c002e080935500019880240818f11000c00801a0803cf70026fc8012081792900065880100226f8001a08072cd011abc800a0805bb10038408032080012519a92480762b017000020802fed009e84824c0821740022080044902edd08006080435703014480240d290c00680800f7f00124c802e08018eb11c130803c0800a13005da8800605b554003039fe34008c0364f4000c047f2c005208005bf020ad8803008029c3004038806206b444001008023270a8f3c8038088fdaf0000648016030c48002008057af01073881c0da3bc8027e08018ad0068ec803a,
  0x53918002a0800bcf00224c801608002510b0d1880420810bf5000b34803e081aa370002a88016b620d4000608d534d00006080328f993c007208008f5052838803008068ed013da88064081273f002fd08036080264b0460a48014080139d0048048004041f94000e417398002808178d500013880800801e131a80888046080074f3022bc845e0800565003be0813c318678006e080109d0024c48006475b800058080040903cf30803e083a9d90001048496101ec8001a0804ea1002684801603dc68000609c1ec00320878b0500005880420800d55081cc4802e08010b110e438803e0802b55000544801c080429d000d5c800e0236780004080dcbd0025208024080145900b328807408019c700f0508282080059331253c8286080044300be20805008022030659c0802a05a9c4001208837b90000b880405aefb8005a17328c0254080986f0093d482da0803d1f00256880183f403800060800db703ed24800c,
  0x341c5400160821605000f608006080010f1910f4803c080664100119480fc08066970009fc80aa083ad000480802231003f80801c1517b8005001e0b800340800dbd0087c080126b4984015e080038b04bca08448080009d0d4910802401d1480038081ba0900011880520800eef10805480bc218194019213bff8006c1d29000072088331d000044818a0801633001848806608004090050dc802c0802aeb000694802e0812ddf000ca88008080036d3d82a880160807e6b0008ac801e080001108002cf3a51b14002080129701d32c80521cd8c8001a028ce4002a56032000100816315000540804208003130a491c806c602db4008408098b9000c9c803208015c5070c58807e369c140022c217c8001a032c44001e08ec88004608001e71a79e480480430a4001a0418a800c41941300062080210d003a1c833a8ed6280326083e04b00023c82c20802ff50028c88008,
  0x80277f088314803c08007d317aa14801e08003290046f880740802b990007d0801cc74bc8012e58d7ac01020ddd6801ea467b8c000e0a8b4800a203df4c006a0ab9f0002c955f78003c0800c1102af4080280801b41019a70801242308400080b2dcc002808002097f29fc8126080033793cc6081020825357000e048122081543f0008f8806401e0300024082bba70009188066060e640332c10988002408c955d000070803c22df7800240a6e500004a0d50800260802b3d02828c805a0801b9d119f9881de16f38c01b20800373080064d005a99000a0801db3004b5480b02509f400220ee0b000740ba298001808012730027e881da08005c90035ec8022b06220004208006df90f6fc804208ed02f0000188054080007f072db0803c026c58001e08000e3ae186c8002080146b0020f880940dd670007a0b0b94002208000a75054288026,
  0x80312103a8a480160812ccb0002b8800c08008e90f3f30802408000a7c11cb8800c0801d890016b080a2751e540056870dc000300409a000d8080032b010150807808052c7000bc08102080e585001444808e09a9e00086685ab4034ecc78b80004561ff0001a080006d5413cc80280802f6f03498c80b4080dcd50062f48024081a70d00201c800e70d72003ac0293580012095c71500000c800808000c5019d5c800a0805123010680802a09fb1c00145a0f3400663d5f38004c08026050023a0804808018070015308030630c900032904e1c005a921418004608009a3033e648018176ff400062cf3d0001e01f7ac002a0809f770039c0802a1501a4001a5bede8009a71e98c009c08000498a02dc834a2324a800e48e7dd0001cab3d380006080703900d04480360ca5c00050a18520006608011630020e48004,
  0x2f88e0004808054b3006910805a033244004c0802ccb01683c803e080289f001aa8801203f764000c08007372bf9f4802808236d500087c81520803bc300cc38802808003df008fe88048081bcb30005888008080036d091a78801e080011b02141c800a0505c8001409b6900054080c8ef002018803a3ee4340002080078b00439080280803f3701920080320801ce10039f480300a1bdc0142415ea800ae0807a59002d84803e080208900226083424a3444026a08034a5070d0881200802d1d018808803408001bb015a208060080005305a120800c080227501a838804e0806b23001854805a080244d04cc38802a1a0c340048d0bb7c001408d86c00707ad1740012089142100010880320803841000434802a080997d000fb081a20805e2b005004801a07ea48006608005bf002864809a080155f00ec288006082b6e100065482a80800425028a1480de0883659000020803408005ad2eb5e88038080071f0022d8805a,
  0x80017507464c80aa09a078025e07b9dc0060080102b05558c8004c078fc005ab8ed5000300819ce50010b0805008084230001f081f03d8db00188c843800040080a69100030080b037ece000125d4e34000415dadc001e08131390002b880200b53537000008801c072cc000961a081400c6054a38018879d90800be04263c01380801a2117c01c8120154ecc007e0807fc30083d0800e0854f590000d480581414140014080085f8d861480460800551028d70808c022ad800cc0800bcb0054e0806008028c10046a08030b3b58000ea0800b514daee482da0b0da800f60879d770001148006157b00007e0800617107e44809e1b24c8001808003fb011548800a08003a103f3b48014021e8c00161eb61000860800a670024c4800c080b8a500268480763cc4200038080d3a50001d080065077c4008a08001bb0110908018,
  0x5a8e801160425bc035208000f1077b98833008cfd67000018801408029e9003cb0804c08522f7000078806e3b58bc001e04c720001804387000240275d8005408013df01b34080245d207800ac0800fb30530a0800808001e70140f0801208186d90000ec800a080028d018cd8802a080010701557c808a1c4eb00054080903b000858807e0801093005d9c807808001d3080048b0099cd008608003470a1b10803a080856300189c80300f9d5c003e082e3a3000280800c080fa5b00024880e2cb922c007e0806d0d0085f8823602da640112081cc51000d3881d43d227000d208003a901d5a4802608007e10abb808064080026b080028300bce90054b3901000782adce0010ecac26c01ee081df810000b880788a9218003698226400243bebac000a08013d90018f0800e0800595a9292c8010b571fc001a08038dd06eb00814e254664001a080c34f00025080429b152c0058,
  0x2298a800020dfb4c003608046010045b880cc0800bfb596dd0805ed418dc00420801391156c30802c08001b7663cc880d0080159b00a39885520800151012aa48048080016108e53c80620a69c00006083624001008016690f4584800e0821265000748800c080015b080029501d1a1003a0800e590101ac801e0a76d00038080123717b6c0806456d9a8003203b5fc01362aa158004408001cfce54208030270c4000040813621000e28801a081f1090014b4800c0740440046080038f01ff2080da08032ed0037dc8184039bf4010a149630022e239264019c08008cb0a69d48030056454004847ab4c00080817d7100013c803c075ba40012ce9e60001801f1f000241f66e8002204ff1400244241040012080020b0276a8802a080010f012264801e080006d080017f0c59b900a80667680098179468001e08002cf00b4dc80640800d8502afe4801e,
  0x8013c301359c808608051710047c88096233a94006a0803841008688806c20bbf0022202c67c001e2ff4300024100002f36f0d8800e080319f000b8c8012183478005a0804b770003c480344f77cc001e08038b7001650806e70292c002e080296f039738804408000e5a83bf080180800623651fe080240800313006da8801808003711dc9d8801c03d1d000141a89e80040080026b5a62b8801408008211241e0803c035cf8004201c28c000c086a2a1000044802a0e730800960d351c0102454c8806a6080363b0015fc8026201b3000469d7cac002608000df011dc880168156c40038080087100461c805e0800185080020b00a4410066694fbc004208018c706e19080089afa20008e080040f06e514804a119e1000100803d8500159080c608013452b45d480b66f07480034022e30001e080232f009edc801202b2f0002611db440046,
  0x8008db016d8080040800097d64208802c2bc5e0000c1052c80004080024107fe00800e080077900d7e4801e0801d870f759880242f6e60001e0800c070192048040084e6070000cc804847d5940044c9dea400be0800f6b002190806c0800db7324ee88050044458013e061124020e542a00004a045ddc000c05a76c002a1dc500000a08008e100fb6480080803b1b0262b4804604fa10005a0f5f64003620ca3000f002b830000608000a708c15481d6080007f056ab8c09a1f1d9c01d60801e070222f882560867439000114803802773c000405bbfc00305731a400021bf0b0007e080a24d000d3c8018187eec004202e480002408009ef00aa68803c4a7d40001c0801f750689588084081cfe5000480809e096066d00001c801e08001f700b48880c408000b303e88081b033efa0031e0554ac002a3000003563150801e,
  0x2712c00060801231000ee8800e082f5c900004c802e35fdf0005a28f854008608001330800175034b11001c0d9ff8001808005031196e8811408014b11dbaa0808608004cd3b641c8010c21dd40078080014b3a21a480200a2fd4000a080161b270a50805a080f79f000aec803cbe2bc40042080026503a440806627fb64006201c19003ca354ce4007a176a88007813e9f800a81cef880034080028d025f808032025684000c060ab4008a0806ee900023080520809a9d0009cc803e04ec10002808004bd31ae8080189364b0001e2a227400540dd8bc0114030b940104a90ab4006a080d117001a8880f607af940036a99b90002608004c70039dc801e08114dd000388807008057d3001668802c08022db0096d0803669d9b40070b7123c032a08040f9001b9082d0a2d530007e0800b470034bc80080800fbb037b4c8042,
  0x4e7f0002219932c001acd6838001c080fb930002a0807a0802d9d001a54802a5007c8000607e34400700800eed03a41c8036080025949bf00802608049190313cc803a08005f3054240803e0f41440088080017b20193c803c0800f0b00141c814c08004a3005b5480dc08000e90f2bd480c8044bc40064086435500003c804a04f9000118080fb0f0001b081fe080074f2b3adc806e080221b023af88042080150500777480345fcdfc008a0803f7d005f2881d06c525800d08667d800800803a51019078810e0aab54004e0800161012d008004081b2f30001088078081fae9000138800808170650000c880161fe1740062081f9090001188012080b8af0012a480f408003ad58491c800208017cb001ee8804e0263ec001605c9d00018080032b0132008038b8d5900004080279d000f18804833db78001e0852ae30000b480c0a7420400140a45f400060802e39003c68836a,
  0x8001fd080023b045ba10066032274003e21bc48009601e2cc00180802d1f0004f480160804e19019b90808405e3c8001e0804aef000d44804e01d010002c0810e2b0010d88054089b35900007080d208002cf027184808e0837fe70000f0800e3e01640046080027708007d3006f79000802cb5800f61ab69403e801b69c000208000fb080011502195900a00802fa503af988048a693f8000c08002330085b0800ec47164002a07ed60002a0839bad0005a4808836a1ac000c080022300bc34807208e14001700802f7d0012a082560dbbdc000c0800ae70b5974800607d610001a080092fd33a84801c3da46c008008370b10001048016080d04f005d78801a0804285012b8480d6082b0ab0001f8804408c5f0003a0803a6700fcfc803808003df7b7c5481000801d7d0030fc810203bb38000e08001a30638fc80060801c3d000880813c08211e100010881621000029a54b54805608017b90014488024,
  0x801ea10e391c802c17efc4003608077ad00130080b21e1b6c041054dcc4003608dff7300007080222effd4009834678c00540836b401f866de340024080307900928c8040080139d34ccbc802409c54c001ec68e38000e7d9f5c001608012530357f0806602316c00a81dcb440018080286707715480080282dc009408010f100812480080228f401cc080269b0ff63c802c0802e2d000824805801ff2c007a01fe080030086c68b000028806408006ad3110a08054080004f2f116880e401dc10002649da040018120eec001c0814bd30000cc80200800577d59554806008004070380cc803ac4a59800843acc8000f81a657000ac806e98051c080004303cc008162080c13300471c80f0085c93500006c80084f4c3c003c0801d5d000c1c80780803a8700a30c801e166a48002a0801a6900257c801e08019c7004408801c,
  0x87c9e4001412350c00760fc9f0006e59b66c00a208bf70000643114c008e080018d03de1880088c2e68014206492c01dc06fb5401e0080f3c10010b4808808000df010a9480e408001d30432b4807495c62c00280a42bc001e0801a110011108092211904004628344000320805e2101218480b80f045c0282080002b0fd458804a1a6164001815ff640018080493d0004fc802e08014712be8e880560e198c00c4081486300012c802c08000d308000ef5f2c3d00720649a8005e080001f0baa8c80321103d804020804c7f000bb480de05a7a80052080312d00423c806c080007f02cf4c80540225540042019e6000080806fd30002f08018387b20000a029a84000208159970000e880461b117c003017da4400a8088a03700003c82b40803ffd0003bc80520800061d4f400800610e0b4000e0804b3101f268800a,
  0x1c17402503f561c01c4080fe2f005174816c08000430800047056b8d004a0801163004b40801e0800b899f8bc48016086ab9d00004880080800265511bb8804e08002390461cc80640812db7001554802008074390004e480a20219a000280806b2d00027080080801af3003500801075e82000321ddf6400a6080348b0017d08102adad8c001a0802a01000b388010dbcac8002603d1b4002808032d102e74c803208034370076d881720815b7700018c80ec3ee78c000608000efcf617080120803db50003ec822c02030400b44b968403b6085b6a900004080100bc82000120808b130004a4804405ecf40028d18b84002c06541c001808008c3007cf480823264a8002a1afbbc00180803e6300e91c806e080012508001370503f9004608006550570cc8012080894d006ee88044080008917188080d0085a059000120817c08afb41000088808e08010730304bc802604058000100b7720001e,
  0x1ab33800380b2a480012084f75700027480180800e8f0396048034080785300da0480080800d8174c3448048d860c40028080229100cffc804a08002870116088042080813100073c802e080033712ee68801408002090aece0802a5ab2c4000a08003050154388032516fac00060843d8f000058803c083ec93000110802208005ab092f9480f208026f500f568825e080021d0069dc839c1d4d1c02c40800ddb7540c4801c08070c7000ec4806e0801343006ce88022080188510a1b480243062f4005c417d2400ba0839ec9000260802e08018d70e8fd48006c0b95800080812d250003b8802e2a255c00381c622c0016c5b8f0000c08000950568f880860812c53000904801606a860001267713c000c0802665000834806c0830bb30002dc800e0800851134a50805a5566fc0070080085f02afb481200810127001044809e5f096000c008229670007a080120801183025f948244581de40050,
  0x686b400640219e400360802e930536d081760803aa900565c803412d4dc00b4080fd6f00074480b602c228000697952c00dc080035f00a83c80680830cd100019480123d67b0002aa6a9a40010097fc2900000c80868d1130005808003e50104a0817c08000e341e58881f209a244007e2e359801660801d5d12ba6c803c08011f500615c80089bc1d40046dab30800540803a870018008024100046900e44882160800a75010d64811601be200016a1f91c000e0803c35000b78802a08034970187f480820dc8c00066171534003e97004800240812e0b000230801e0293ec003a02d180004805e470004408002ab133b08805a08579c00420804c0d006cb08022167b2c001e082463d00015080661bc27c053abb2990024608a444002a0800e6b00b3708014080014b042178808208000b501425c8024081171d0001ec8042,
  0x80f121006ca080360beb64005208028490ce4f0804408065c500ea68807008005778a24d8800c2064f0005a08005e7020c64806005c0f4024865b98400881db38c00ae08000ef02da2080080801f010c143080824e2244005a6af6f8000e08082450030a48144080229f03c4fc80ea081715f0000e0801c0800443773d788026092e0400c432d9cc01b206fad0007808049ab0034c080160b0b44007208004cf0067b08006080074f034a94803e1320f801ea08009401ac2bd914001c502a0400920303a00040080baa3006960800c2988a8001809eb0800420e964c0048081cc31000bac803e36f608005e08024850179ac81fa6f0bd800720e76dc004c0414e4009608010a322f8f0805a080059f0165cc801a0772180094080163d25a5208006081ef250005ac80aa080016f009b80813609e42400066bacd80032,
  0x83a6430000c4802e0809f95007f80802608001250800313038e1d0022184650007835a600009e42b5e400182aa0ac0004080a2910004bc800605b980007408001850170988054032e3000540800b3f274748802206b2d400a208012310449408050036220009a080c293006ad4802020ac74001e08345bf000050801e08013af11a79c802808000c501d84480081435f40118bdbb8c004ad4d790002e55b3cc002438454c00380dd5cc0078080048101947480706e559c0044080e143006b6c8106080050b0800607004a2900f89fe45802d00801c09000b68803c0800dfd00749084f0bf4bd000300803f6701ad9080020898fbf0000a4800a087e72b0000a8802c0be0600060527aa00012080015d91a8cc80b2080170f10ba08807204875c000e0807fcf00021880180802f4d07c078801608019930fd44c80125491980012080611b0111fc8030020e8c001a,
  0x806809006a5c809c0800aab0168b48048081ba250002648020093ebc001226ae6000340802737029ef880088e0318000c08036f7023630802e0ddacc003e08001cf03c0b8802408035ef0026b080de6dcf7c00ae0bf0d8046001eeb800120e411400444e82fc00460c13e000020802f05022e94800a0801fd30b7af88012081278b0001a481403ce59c01081990b400d608004ff009258800c5e6b90004a18e284003608003710aafb0806608002c5033ff48022080175d0261c080720dd54400de231ae000d40803fbf0029a88012080886100f2bc803c0800ffb009484802801ded4000808070cf00ae5c800cc2d47c0016cf03d8000c100058f009120802408025ab0023288198080008b0fe2f88464029ce001c80801bc5001cf0800a08026f5000f0c8006043c50001a0800e27038edc8016d0a790005a46773c001239f288000e,
  0x80157f0099c88046080b119005844806008001cf0e26448020928b5c00ee08079b70003c0805002f12000820802975008a0c84a00f9c4c02e211e348001608026590450cc80360800281019800800e2bb1fc001008004c123262c8002085079d000140804608001f7009b6480260ed6c8002808060790047e880200802285010568800c0776c0000c0802717006c2880402933b8000c080010f0b2e30801e081bc6100056480d205055001e8046f6000183e3f90001c080b1bf000168806257d78c00220800445369f90800208003b93ff36480124050c8000a083512b000894806210000258e65708022c1c9bc0072065ad800180a6578001455f8b0002808001390310e0828208095b100354c80e0413cec00de2d21200184080028708002d70400c9002a0800301080055d007bfd003608005ab2c335880240802b8d00267080b408083a700d098808008aaa80004080044f0071a0802a,
  0x2a54a8002001a15800280800067030228835608ad3c014405cd940028080d9ff00312c80500807a4b001e5c80720808851001ff08046c1bfb4001e080397d02b7e880a21869e40006255378004a08622ab00022c802e316b1800901193e80026080e72f0019f4800608458e30001308036025e44000a31ae50003e08000df0b530480107aec5c00cc058554009c08d3240048080494501419c801208000610800139140cd101400803bcb056770800a609924005408003378d50c480ce0828b250005c8810608000ef2c274c813408118c7000f6483d808038ff00065c800a08007cf00aec080060800565038acc805a089580003608570590000e480aa683b4000363d7f74001e021418001608007bb029cac80201426f4004e080160901e0508012505a0c003408005cf230424807808000c73642b480a20800b5d0458708048080003508000c19507c1003c0855a1b0000d88050,
  0x800097435120800c0800c5b004938800649d09400783cae84007e0802777002d3080a80802bfd057b408014080033b00866881ea0ed084007a0801229013fd081a20803ca70546fc801a08001af026438800622e0ec006c10db7c004e081ba3d0005c8844a0e02340022080001314520080429856a4000c04a31c009e080028126e598802a080051b06f284802834af94001e080016f00bec880ea2b802400aa050c6000100800d691c980081ca08049e501495c82bc27204c002408025cd04d2d48014080821f00110c802208000650366c0809604b33c000c080d711005eec800e080a75700706080640f1b48006208001370322b480d0019e9c005a080008b01d1008008027b300004023088006e15445c000a5e43e80020080035f02ac08808810000a7198f488066080065b00e2bc811040501403605897bc0004882a4400120e0d3000e4,
  0x2efec0000c08003a91a2ea8801408021f500c80080be04ef0c000e029498000a0800985028df4805667b9e80018080fb7d0009c880f00801b4101d84882448cea700074c6e738001608006a10f573c80d20f4968002608001cf01aa04814e5964f00396104364005a9727b000240748c800660254f400cc0684b4000e0800c0700ede88036081241b0036ac802811f4b4000c080207700114c8086308378000a080243d02607c80020816d710009b080461f4514000215f4c0004e0800557002d6480281b5db4005c2ae35c0042080079f0ae598820a08004eb01a3ec808a147dd0001608ffbed00003c800208001a5080045d024dc100700800ddb059be08060080036d35cfa0806e2f15d4008209f240004a1a330c00420800737251048826410000297980a081fc0800a3d034b4880c608092bf000504808c08024a1004c9c800a0375300048,
  0x1a81c00a608002f5080039700fd99000e08002ef0053bc804e2d0ee0001008008053e94c080200859b1f000280804808010fd050cf0800667124c038e14b57800386fa898001001c728004a0888ee500010c800a14ea7000061af16c004802e4940228080f5f900663c823a02b530015008000e38a0cf080d401aae8001c08084e300c03080a4622178001808059bd00d82880101aba880038089439700002880300800d690016b8801608011a126ddec80322d8098005403e59000180816bcd000220801e0810349002ee4813044ac9c00300800c0746ac1c803e080380b00173880122d169401b60804e19002158814e080b0b10001ec800cc88cec007408171b900044c80700800e210f44c481aa06202801b80805633024e98801e0492c4002a21207800b418f56002103f5780005208001df0116ac800e04bbc0002e06156c0012,
  0x80eec10029a0813a022b0404c608007eb0aa760804211691c005c380f9c00242168540010080147500b22c8060080161b0547a480a20936f2700001880d262355c001293a530003e0c3bb40012080001f1024d0802808042e30003c0800e0808ad100389c804008024d7006c24800c0804e9b0008ac80080806997000ebc80160805827004290804a0807a1b007c0c80ea0802f8300159880f053aa78007c15bc7000b00226700084080017f5139e884f0b740c8002613381c00d0049e6c0020085d4db0001dc808408068ed00a03480be2c0478000608017a50137048030098108d00000c801e94bf9000060a6601100000c800608003ad0048a8800208183cd0000c4802a0804de1000380801e0802033000844801064440c00720570c00030080b31d004860821c0fd7b8000cac61700008080136d008c8080be4243440032d65f20007e08009ef97663c8060,
  0x80079d00b558810c08039cd00090080240800ae5002b088086080019100bda480c6094660008a082172700013c801e09aa74900001080040816055002f8880240801c81000d808042414a5c020621edb000c60958bab000014802808004d5031524806e08016f7043508803a0e93c4000c01c7dc026c51d18c013e080445303b3c880ba0aa0840178080025f4d3154801eba0e280066080002b071154805a0825f150001988066080015d148dc480ce0800f310581b0800406c1080026080b6e3007a8c806a08057af00a458802408131990002a080120800c9500a824801a414db8002808012af2253d880685a01e800be13638c00123f17b8005c19f7f0003c179ed800160803ec90028d4804a2bbb68000c080e1e5000140800408054d1017fb880aa51095c0054080b495008e7c8046080496d0005708018832080001e0802af102f43c80b00801a05000b74804c080a3e500048c8216,
  0x8009230206ac807a0274b8001c19f050000c081d813000c788006032b8c006808052ab00575c802e01cce00020080baaf003f20804e08089ef000214807e022468003a08000c1190a0480b408003ad721fec80b608017f5000c408060080034708004fd00b90100488087f0002e088d62f0000e48068080042d00cf8c808e03bdd8012002f388071c035db0000c08006a1007e28804c08050e30177008050080025f33856080220814111000bc4802c63e894001e0800b2d19a338800ab55bdc0036080146f293b688002080062f002e94801c67b6fc0012080011906d6c8805058aae8004808086b7000268800a085295d00006c8006231a98006e493124002e02f0a000f876b53000a808001cd013f60845408053ef0004688048306df8003210bd64008a296e70002e08005930068ac802c26f1f400040801ebb00149480120800905008610802a0515dc00f2,
  0x1e7db801140800b8d03507080c2dd605401840eb77c0014080a29b00317c80425fcd68002e43c0bc002412b57400120800305734a30803c01ba3800560800d8101328c801c29694c005abe74600008cf39b0001c08019a300e0b88074080247d0069b080422dc01c000c03c544000a0800011313d408080080127108c3c080fa080033bd0922480c224a9a801200802e57014b488376080152b0116f4811030ec74016008028070203f48006243270004802dd20008008020630230e080840803b71012548809a080010d00f06c8006080004f02e1588020080d98b000458801e0bbd5c00c4080025901611c80420da730002c080094d0f5768801006a8180008080549d0046888006318914002a08000df59387880be01e6cc0090080271900336c84e27305f80030325568000c08005950d6990806c06d25800a6d9773c0048,
  0xa76a0012608017f5000cb4800e4c71c8002e0801b370014c4801808003b900a58480060305a00078080040f01c2908020041e10000431d5380042080109308f8a480184f401c001a4a8e40001e248524000432e32c004e0800dd30038a0806608023d50c693c80360802b6900d308802408036cd0026a08030080003d08000c74c0201000802c0b0005208001330556748008094cb4004630ac500014081fe3b000758804055bac801460af0dc006c087437d00003480be080d2c7006dc882b208222d70005c4800608009d909e5f880180800f7f000fd88014080c5c30043a080521be784022a89adb8018c06ac70000409fad2b000018801a433b7c002807a1fc003c0930e4006822cbdc0012083b7850003b8822e080183b02059480120acbba30000088010040ea8001e080152900399c8042080c2e3000ac8800808c6ebf0000988040194f580048,
  0x8002812854f0806c08022b700281880a6415e84005402aedc001e08199550001388030080b657001518802a08002575d012c804208005e701ccb0802008024df003c50801608000e301a8d480021ab7e0001e081116d00106480460800fd1337f3881fa61329400340803611041cf480601ce08400a208033ad000ca8803e081ead3000f2c818c0803fcd058d4482bc08009595f9d3c80600802ba3049cec8050080167517c9b4802e08008c300f2d080720802419002e8c806c0800061080062b047de50014acc7d40016080184d0689a080080806ae100083080060818d3d00010c80a00802d3b01434c8036080156b0cb5c88024081a93f0009908038c948a0003c080033708006f7007c7900100800de702299880980807ba900026880e40803af3010e50800c14801801cc080b5730002a0802022d02006a808004e10034108022badecc00241905540048080013d0743c4800e080017f0144e880240bb67000720207d4001008200290004ec8036,
  0x803e0902a8608076d95fe4000e03642800400801c5501324880865708e401ae080161500bd3080800800c5f485e9081485228a001100801a210ffdc080a0038b8000d40800829957fc880d8080f319001af881ec638710000402dd380026080260f01ca4480520c19c800060800641008a84805008003f1003e6c801608658000c005ca000018057750005401a3b8009276ae9c0052193f20000e08008bf0058dc8040080038f0144e481d00803c710161e482461d313800ba08001f309c6bc8094080329900057c806e08000a701682080464ef864000c03465c0036080a2af000b7080780805a9d012ae0801208005db01c1ac801229146800e008142a9000968801c08174370002a0806c01ccc8026c080092f00e150803608002ab063c4c80ba080089f18fbf080820801bd7063d4480c201a8a80028080f65b0006488036082f617000054804a080556f0005388354,
  0x810ad7002c3c80a6a7413800180803455046ea8803001cbd800260804a7d012d9c80287ce0e4003e254e00001c09dc7dd0000188014080fc9500236081ec240bf800ee080015108002f500d1ad00c834e77c013c080024b009684801a1bfa30003411ddf800060801e17006f2480020b7458000c0803bc30089208046082f8a900041480380805a770013ac802205d960003201ae84002a0c16e8003008263d7000d1880fa25455c009806be0c008808b95c026a08005b30a614080060801d410011ac806c120cfc001a02c6380100080164f010ae883b41833c000084a5f10003609845c001e4178a80036080210d066764811408006b942736c808808cb2c001408037df00896c800c080457d026abc804c033384003e080135d02d7d080820b3a9c0080aad3dc0172892ff8004210107c000608000530e6898805c,
  0x8005d5779634806008000c708001910ead450026080eb630040c0800c0804ab1007fa880160548c400200802273002924804e04f360002408ab68005a0802275005804809601cf88000675f26c01660805d4101332080260800161048bfc82e277c0500066080c71b004e5c85702783e4001c0851a0d00012c80180802309005c64801e080022d0078c0801e0ce58c001241c2e0000c08000b508000e501e139002613fd8c002a0b7ed8007603bf34000c67e0fc00260800e8f013f28800a01eb4c00061909c80002088aa400160983e80066080c2110003e48044080425500190c808e0807063000408800e08079c90136e4801001ce84009c080017f04581c801808055b10016ec801a533a4000b8080028702b1d08032080108700199c804646e8a000240800407126678805408007c90123f080320803a790049c48012585da8009c01cb5000ca0a52940494,
  0x802d49000630807808001610dd28080720800283080049300e6c500020800af10248d880480806c7700047880dc080130d04b27080d40dda08007208069e5003f2c867e080101f2776a881a808008c3005aa8801a08046e500805c800a0802467000690800c0834f4f0000d8800208ffbab00001c8010081bb3b0000b4800c0806bef00024c80260808261001630804008031610008108044479c78000c080048b022cf0800408004bd024dc8801808024d7018a6880300801393033c48805c08005d1004de080282147d0007e082a0110002c4803202b5100040049bf0006048c7b0009c082c983000498803c0b05800026080044329a6dc800a0806dc1002a60805c0814dcb000d8880c6080229f00257c80e808036bb00063c827c0800281009ccc846e03fd3800180850d97000378802008b268000a0808d8500b3c4802c08014e70d6ef48018041894000a0800a9f0128288020080227f00336880dc342f600048080019900bb508078080127301c920802a,
  0xbc9280066080092b0031ec82d25803e800640800ef9031d40801e0805d65000354801a0e12900016080002f08000c1066b35007208006f704104080082078b000880812fe500042080361bc0e4006c0800a85010c5c803edbf9e000960821979000f4c8024361874002e080055710cef0803219fa5c004c0946ec0012028470001404d608003c06de10025e028e64022e321b3800a80806f83000d48820a08108af00290c81600ed5340054219e4c00c001d39400901a228400c608001c1022bc0803c080048b006e58803c08000d305c730800608233a10004a4801a0411700024080201d001c48803a08073bd000e1c800c0800b2301287c80140729d4002a08033f100eb4080fc1b66b800f40802501053fa080a40801e1709845880a6813ffc003e611390002a0630a4001c080a3fd001e3c80780801c4500936c800808041cb009424806a,
  0x800a63012de080ae06f87c00cc08004fd305fc48222080e2c90001f8824e021e24009c10c71400306668ec0022080020b01287080086de52000220801a4d1314fc80380800b6f0aee848012080571f000e68803408022ed0169e0800247251c008abe3f48001c0803275000b70801808004a90515a081a4082f543000768801219ce54001e08001af3d0e788080021b68008408062fb004510805a0800283029a0480fa4542780066a440b400140800f4f021efc808208002771274d081162b7a8c00e40809ba700df94812401bc24005c080030503b80c80ac08007e108fbd480140805e69000814805a0800f95005638804e32d974005210d928001408032a700da8080b20880d40042080041b0800509007309000ea4e3fc00106aae74002a0800265064cf881100805e210154a881027198dc0352180000db72dc0807801b5d0005a08718b500003c80087f424c000a,
  0x54e880018d9bdf800602377080612664c4400e002ad0c00949e8be4002a07237800082653b800280d2ac800486e4d3800e6484754000674f960001e0800c73032b3480180812e9f00041c802e0800083021f78809808001511402a8801808002930e5f288036046c3400820800581002b6880a4080014b05e280804e080068396678480160800b150155e880a80537780062038b0c062e08043c7007ff880ae5169b400420432d8004469d820002201da0c0060080060700360c803e179c6000544a5748000a03d71c015c080d73f0013a4801a3fb318002408006c54740108004020da8008471b920002a08f2bc000c369b34000e09fa72b0000088016037014008c0801223013d6c801e080007f032618800a08277c1000564827e0e3398000c3b3ad0001e080076d3ab8e4800a,
  0x8001b108949080a41be038001008003d1055848804403aa800016081077d002f1c802608001a31586a8809c07399000760802ccf000cb4800608000e9cbcd78802a057ef4001208002772a0f60807a086c2c006608cee85000020804c01ced8006e174e9c00ac2e7b740026021ed8011808011450d6c98826405b95001920801c8b014f4c806c0214bc048c0800047080010f099ded006c0804dcf002a0c801401affc001e319c40001c34ad7800021ed67c000609b7c800241da170000470d538006807da58002e08005bf1b6bac80420b3f280038aec0b8006c080e323000170800c08000e508000ef062db9003c08152e100046080305f8e40006008018eb000b00800a02be84003844375c00361c17b0004e093fec00060909f80022418d1c003e0802173000d28809607220c00780316e4000a,
  0x8e7024001822c12c00720a4c7800fa08b2e400900801bd905b35c803e1430f80024081a5430000a0812a08074dd00075c80cc0c3084005c1a88ec000408012bf02d41480c2080caed000d908592a637dc00cc702c6c00086375f4002aac9790001c080048b00ade8800e0804d6b00311c80100801105234024800e025b80002808075eb00111080440800a61091fa8803a037e240098032b84004c089613d00006c805013088c000a0800af365374880fc0801d41000b4080f20801fff002eb4801c0800167155c348012083ffdf000480803e0801795112114801824172c00363bf97800162f3fdc0002080dc7b002b188030080033d00e588802208001f364ca64801e1c78f801b8080344502279882e2080a0d9003eec8462322820004e080d60300089c80462bc99800481aaee80018080241912154880180f2ce80024c16e000048,
  0x82d1f7000064800a08002cf00fb40800c01f0f80050084c02d000038801c08027e3019d7080c0080085320649081820e530c004608007eb777840806008030910010808032082d00d00022c80403f042c01be472e20000a080b215002bbc8038156044044408016150a3d7480ee08017e9028578808408013570012f080480800c5b02aa2080180802afb00081080500800ef900c65080060807ba10135bc80180829f230000c4800a0aba80003208b3f9f00002c804803c08c00400801a51034af4807208043b503ba48807408000c713e8c08028308cd00498314340002608000f108002e70139cd001008005fb01ad54804208003d700b4f0806636ceac00fc01e90c00c24450d80028b24658002c0cd060007e08023ad0056bc809c7fc8ac01da08007cd0173388052080051505ae4c803e080144d0014488006084931f000374804608001bb035dc0800601e2dc0018071c7c002a32a8700032,
  0x6eb60c004844eef4004e08030fd000bf082b60800c25023034824608085870001f88018080274d00bd188078121638000e7ae99c002a08008bf0ec1b880d027eda8004e2c98a40032392c180034080510d00150080560806f6500172c80244dda1c002445b794010c081d50d0000e482220801e0b04bcd8801a080008b01cc3c80223cf8d0008608011c30032cc80060f8c0801360801b6b1b5eec800810f49c005a0ae162300000880662176dc004e0858b61000040803a10548c003208036e9006298802a085eac50001c4825002bfa4005408020b1003414805c08000970ef6148016060ee80044080bbf9001d60800a0808923000a8c80200820e2b000d9c82bc08002b30157ec80cea981d802a40800a612482b08096080033d305844803808023f90011bc804e080064700590880f402e5f0000846118000580e7510001a0d8494000408002871d541c8020,
  0x9b5b000200800191bc6b1081d4c5ee68001202ec34000a7c4bb0002c080020b26eee880a81f4fa800e42b02a0005e0800577004bcc803067251c00200c9975f000004804608301c3000138801e09285c0036589d10004a0d29f400b4080287500aad4804c190b6c000608000e908002830156f100180801eef0018c08036080cd3f000534800c022d64006c0f2c64007e080186700b6288074080078d003a0080120800095091f948120487574000a052f0802ee0800685006d7480a208014b7009e88849a12b6140004080008902b0ec801a037ca800040801b83003a50804a01ac7400060800683033230800a0800709095bec801408004810041fc80069f7108005a0801393009c7c80523b1e7000060800eb90028ec800e089581300009880840294800036080060d0603a4802410b584000aae6be8008c08003ad003e20800a16d9940068,
  0x803aa5009b98803008003010e2eb8807608648c100003c8078a45a4c010208064c1001788800e0800b653264c481e60bba90000607988c00120801c27010b20804c1924380036022b8400b4080010f03ff24800c080554f001cec80563c7f30014808013931aac608144376668002008005651d5078841e0802513085284800c35df54005c489b9c000688e7c00006083e7a30002ec80100947dc00780800d2b43dfdc8044080c77f00529c8004ce682c0050ad32cc00060ac75c5000008802a0800c07003bec804008024af0e11ec805a089e99300006080bc0801ad70532d881d8061db80078080004f08001a5047539001a08a6ec001e08015910a881880280622c800480383b800ce086d35b00004c80480802c4108e2c4802a080f07900185881c861d88800a2080006108000c56619e50058080034705f9dc800e0a8878d000008804c38db40002a0afcbc00860257200418,
  0x80823f0002d080364b25a401283144bc000a08012d1008ca08044034a18002e0800dff011154801a2d534801240d8b40010408009c701bdb881f6386214021203d82800584c1118002608071cb0002bc82260800eb106fea0806838b190001c080065b004878802476c470001403dfa80018023a98002e4225bc003e080166d001ae080960800971aa3b9c80be0800c7327fee8802a02fcf400660349c8000e530bf4001e041a400046b571840104080f91d00014c80880800ce50732b4802c080312d083eac8016042e2800802ed1f8017208005950054b48006081eb8000e0924c4006a01a808010408000492319d080d8080649f005c8084727ce0cc0038050eb4001e09513cf00001080040315180042080134500f75c803c080009702d78c80421de908003008ca3df000018809c080004f10a910808c,
  0x802507000f6c8014088533f00007c81da08036f70161c8832a0800ec30012a4806a1fb450007805c220005a2dcdec00740696ac00100800209079af4808c18248c00b40792ac002a0806b95007e70803a0833b2300012c8018248e1400122009e8000c0800257080058f0153f1001e0800e5d007d94803c080259700144c804e080008308000e5ad5ce100500905c0001c083aa17000078803067ef780042032dcc0024080475100b4b4800e080110b106c40811e0815043000564800c080006b08001c10cfbc501ca1a8448003603e5840328051f84031205d348000c08000c519afa08020080a7d7007ba0801c08003c7006b58802c0203b0003cb8b33800640395100062080f7a5000e6c8006746200006008074e1000bc080460872aa90000cc801a01fb800090080003d0da36080be0542dc000808012970047d4804e826888000a053b74003208037f10006408028,
  0x8019a30040448044080487900d0c4800a0340980024080580f0271e080202586e003400541e0007e080894d000234812812de7400100cbd54005c080db91000284801c01e0b400fe35976800360802b6900851c800608006df005f308082031bcc00720971331000018801e4cd6c401ee740ad0013646dff400ce835eb80046080035902c88c82900800493090ea482c20800a9312f138800c0800301b4cd8080620800fd9003e6c800a08001073c75a8803c08285d30000f0807801af40009ec16ebc001035ac0c001a0800be100a0f0803c2702680036268d6c004646a1c0002c09717800041145a0001271a87c00bc08327d300004c80ea07417000c0081ca470014b0801c0800049080007f103ed900080846edf0000c880663a01a400c003088c00d005c0dc00480825c7b000b3480385481ac00520806b390063488042,
  0x1a5ca400500849ff30001648024080037100716c807e03af7800ba34419400360809b630001e88028083542500049880300802195137f88800c219a50003805d520003008002f50c3d40800408004bd3db348821216e1dc03e4080142f1d2a4482aa0820ab3000078805021f77800700727f8001410b6100046080366100341480e4080ad3f006324802a7ff908004e08063d90005648032097868d0000288016080128f1f59cc801208008330027d8804e0808ab3000e7c803808002a508c4dc801008081df0011948002045698000a0800425010b2480783e9b5c00027b2ae0004c0800e2f01759881580802335095e1880fa025374000e08003ad0070d880ccb7db50001c08034af006e2880ae03d49400541f6b24003e0fe7b800706d7088001e17fbd4014006abec000608000b301e4308246080357b03d9dc803489b11c00064549b00006,
  0x80149f01af68804601a61c000e08023e3001b708004adfec8007802f0e800546ddcd000380817e330005c0801608000970231cc80322884d000285e542000724cb09c0008080057700e32c808202ad68006e0814cc9000304803c0e3c5c02fe8d3168003c06a92000202789e0000408002830061c8804203a674004e1437a8004208007f700ed3c805a01fc80001a080015105f35c800c3416d4004805ad0400a008001f300ec64800e600308005a0801c9904f384816008048f70105cc84e035ed7c011008007b5009efc804633f7980032080ba2900a1cc8040080028752b6e480620803509016340806023900000ba0a8eec00ba080028d1c2578802a1df59400520800139080021d012ba1000605ee840030080125f00150c806e0810ca90034b880060806cf501073c8022080010d08001cd04ffc900061e5574002632e370000a,
  0xdc1854000409eb140086080368b01041881240800eed001e6082c0041da0018c080095f025538801c32cf70004e080045500ac44803015c8ac003e0e4e08005a036f4c000a08002ab015bd0801e08039b3016b0c800cceea3400380804d8100aa84805448c904012a080106905edd081b20a3bbc01e408018c100c71482d23c0a00001c080011b01ca28803608356b900057c807e08000430809a080069c6f2400086adf6c004e0800c89054308809a08073850059ac801e1ccba800260818d730010c480121a6f08001e09a844007277ded8003a08005812396348008080008b04c1e4805208019b5180a80801e7eda340002089e7c500004080541247a8052c0800e5701044080240abdf8001e08004ff00867c800e0825a8300086080460a971c002606cd18000a045f24001e5f24b8004a0bca8d30000048280c3addc0236,
  0x248e8008a08012973a776c80300802b8d0339fc8042028f20001e080116f49acc4801a08030c701b2b0803608035bf01abc48004084d137000084806e08026dd001760813c09378db000018803c0972f0006e117b5c0012c46c3000640b23c8007808042970055388140028c48010c759ae0000205e49c003a103b78002a080477d001044801a080083f007460800a02c6ac007a20ece80058083891d000048849e080193101d40c824c09120c0002080025918aab0803a0d5c54000c08009d90a01f4801411e7fc00220f0828003208045110006d48012080008908001bb0b64d1000c08001e7233be8804e0bd035d000004800c4c25a4002208184df0000c08096a47a14008c081617100025480420b7448004e035c84001608004ff0115508026034a14004c08030bf0018fc80980800e57004ed481740a1e84003a02f94001ec080159100ebf880b6,
  0x2dfb7c000c09017fd000024808447a9e400181b6edc00982587e40004080229d01a55c81ee080753d00227882e608000c1080013906129d002008d31c051c080074503c85c801c09221970000248018080158305d924800808066d100049c800a26932800d404f250000608fbdc007208001990bd7c080100229e000180800bc3021a508008080005908000e91ade21000a080a9df0004ec80482b86b400260acd500036a00c84002408016ed0098e4800a080617900dbd8802a08053450008dc807e0801147017028803cd2036000182310300066205fec000e0a4a8b3000008805e0a7334003c72aa1c004408010032f97ac802a0853419000238802a0333ac006a0fe010003203b984005e0800c8900e850817608f11401ae9aef7801e208031b100530c82ca0801e010138b081b608789cd0000ac800a080170f000ab0800208006a108e9ac800608000df1061c08034,
  0x80006d05b8c0801408008dd0056f8800408ef23f000030803e12ebf400580b5b9c0014080d7bd0001ac8016422970004e11c4240060080330700c7a4802cd62704002e0800e4b1323008006087dae900006c80180a89b4007808002830232148020080398b003fd4805a0800ab5050d2082320cbe140030024e640002a25858001615116400e4080be5d0005f4874c0803cdd0006a4802208008710024a8802c0f53b0002808002ab0206a0800c08002335ed5f8803c2ec4d0000e0825f4000603c1180012db316c004608001bb01ea38800c081187f002b208012165084000e0805d47003fa0805208003ad00d59c801a0802bcd003db88004042000003c0800f0d34e3a88050314528015a082f1950006cc806ecb44b800180a76eb900000880040803b7b05bda0805604ef4400b81318bc001a082051f0003b080a81d428000160800151159cb48024,
  0xaccd3c003a080091d8b0470803c0ecbf8001e01c50c004a0802e01000f9880300803c5300b078803a085605d00012c80aa1ecda00084aa0f980030080048b8daa688028080ef45000f788002080970d003ddc847a080023b0167f084140810223000838802e1799c400149fe2fc00280a335c000cc6249c003c080166d1756ec80180802a4f0100148036080004908000c1bfa73900a40b290000a8084a14700005080641802b8003e080017b017384800a198e28002008007ed002228801c05f3a000060803095001d9480020800a6300aeb0803a1626fc001e06d2600054655d28004260c414003c22b78c0090024d44005a08b9c80128080103f385eb88108080228500b66881740986e0043e0801bd7189c8c80f0080169700f80c8058024e0400860801b590048688010080045500d608806003e388001825864800244711500018,
  0x800c2f1520288002080024100e5c48036034a68003c28b8e00036a47fdc004008000a3310b24804e08012b5068f8880500826d79000578803086d2780024080243d000cb0820408005270b7bd882be2800007935fa480ac08084f100150c834404f66400300ad66c0004b4b42400a2080028301adc0800603adf400f0080103f08109c801e2be64800a40335b00058080003d0d08608006750a5c00140396440036932f80000a0801a21009d748030080185501b33c80300800527029de480480929640032080017b0e06c88202267f240062293e9000063fbe9c0036080622700176881ae0800ceb0066fc8560080e7c00220fbc580014080047f003b5080100801b410052b0803608002b308005cf00f1bd003e96b818007208002e7080041901409d0088080f6dd0056dc801a08000076acfc0c00408028bd000c18801e56c7fc00060800e1d3178b08084080a111003b288032,
  0x4d9cd4001c04547400180523740026080277f00c6e8800a0802629001824803c02405400a2080475d004368803204ac1400c480fb5c0074080052f0234ac80420ec0e000360805f6500c154801e2ad1d800060800e75010964803008003a100523c8064360bc4003c080e95f00026480029490580022080015d080028104aae5009c080038b0089948012028f3800662eaf7c00189b3ab400424ee508004806b568005a32e7c401c80800713033f2484f26e42d0004259ef5c000801b82c00160275100014132068004608013c3221dfc800e31f820002408000e50a9ad880780859149000028804e08001d3066b6c8036080abfd005660801c080007f08000d36f916900141243000054213668007802fc78001e02c864000408022870066cc800202206000483ce2d00058021660000c2b18c80060,
  0x1ac9d0001808002570069c0808c080fe03006118803c0804b6d00ca90812a080336706387c802408031c7015534806e08561f5000308802e15342c009e0afae0026a38449c01ba080001f080015d41158903cc08000831ddfc08116054634000a0800049080008912b401001274d2040008085738f0002cc801e0a417000101d3e50001e083c04002c01ddec00ba080094f180b38808808012531a1648800c0332400008080363101f6d0802a1c0bf4007e03dc6000700800ac110c2008012080dd3900017480720396d8024002d558000c084b9d10001e0802608106c9003e3c802208027190436b0806003de90006e71db8c00540bd863b000004808a09b618007c0952800014080089b1368388042080002b080013305317502fa0802e0300076081aa0801d6900275c81504c0984001208031d502e528801610803c001e08006530055208012080044f01bb0480620802fed004588801e,
  0x1b214002a080024102cec080640803d3700859880620802e93001ae4805201bf30010e080021d1479cc8020080103901c45c801608798370000d88008028e68000608002ab008c74800608016130c20e080300812f31000100800a3e80a4003220634800060626d4002e08000b3277e608080080b9cb0003e080ac0350280488101588001c08013f9008880826a0801e89001a04821e0bac1000123ddf7400120efea800400776580038c35fa8005e60b69400420800ce30033a8801a1183c400060864291000208800a4eaa34002008012cd01aaec804608016d901663880843f26d00012080913300096c80121451b8002092384800ba9f317c000c0c8f8c006408e314032c077ffc00b4080166f13a854809c437cbc000c08027a706d72c8018085770d000034801c0809f95002de4803e6256000064080ae67001a888024,
  0x2ed4c006e08085630025a88046020274002a080015b0bc268803803948800180800fe9001f4881022fe52c0036206e8801323061dc03b830d22403d4054854003c0892840034080205f12a10480185c670c000c074c34004a5506f0000a08002e33a49c4802408020ef0014dc80180803623005b8c801872a14c00500804f850088c4800a0d0c80000c618d98006e0800eed04b514808a081de8100044880960800f4f19f484805e0682500002074a4c00940c648c000c08175850000e4802408b677100003c800e5e0598000a07de5c00420d4490005a07ba5c00f010000117dadd4802a0876cbd00004880140802f8103c74080820419ac008c080159700ee54851a094b231000030823c080e5850002a8814202da2c00122e6170001808799b700006080180802b990ad130800c0802ff90662888050892fd80012,
  0x81b529000184812008018f5003fac801208000c7033f2080420801df9012724801208006c525b088807001dc8800860800b5d0f283480340800c6d2ed0c4809008011a5059a84805a0801d890551d0800e08a144d0000a48040080069d0330fc801a0808ba30002c0805e07ec3c0002081b9110007008082080033700dd1c806c08000470800265057b65005a16fd10002408008c3028e48801a08008a5083f9c801e10a6c8005ebc1e7c005c080008902623c805208027b90037e0807e03b03400424a0d6001320801c4f06cf0c80140da584002808000ad08000e305d9e500c2c5a14001a2080d11700534c82f00817e570002ec81e408030cb0533dc800e080295d075ba8804208550c10001ac811a01ae00004608000c508000df103d95001ecc03a800125544e400181d1cb400c832d844001e08054530008a8804c0801357203880806e03a9fc00fc1e6cac003aa02948007801b798000601ecfc0024,
  0x85e8880002082354500125c8018b33be4003c59e21c00460803e650010b0807e080efad0038048054086da5d000024805608006bb0170c08424080092301b468805a08006d90358a4802008009430090dc811a39145000580804fb7000a20817c0307180160080317300568880bc01fab000100800443058590800c195528001e0808f71005064806206dc580006084850900013c80cc03b0e4000c080033560f004804e843b6000040814669002ad880ba0801b911e9aa4800208016af025c6080480817beb00017080e21560540020083f7a90001f48154060b1c011c08008530c17548178080003d14f154803ca2e1e40044566d1c005a0530c80018080c2d5000148800a080198104977c802a26bd1000080801159001a60808e086163700011481b88c777c024a401a0000446c3d48001e284554006a21f258002c0804dc9001c30804602829c00e0,
  0x1627e401e6b9fad000540800043080004f03b939001602dec400f002342400d22bc0c800e6105c3400cc2d998c001c08000c501ac64801e080041b004980801e53b32c0038081b9050002d4801683e1b80078bb5dc800e6080004f08000ef4a4bed004e0f175002e6080115901acac8108610164002645af18001208231250002e4803a0d4250000e1efcac00060803c650009f880880c1d5802060ee25c0100098e74002012433c005e558f30001274487c001269f258008425ec0000a8a85070005a06543c004e080038f074ca0803c0803dc1000c788006080014b143a6c81ac0800abd00e3d4800c0801afb16ba7c8010088464001408003df02e2ac800c08001c980521c813e17ef30022008019490781b080147114780028080006114eea880548ba310000c081374d0003488084080b0530004508024,
  0x8028c100128880420801ba702ee1c807c0831e5300009c80d20800fd3309408803c743130001206ffcc00b608025f7011c0080642dd5780060c2c358001a05638400240812e69000b2c8058082f9e300039c806804632400460394b000ce080061142758c80be08250870002b8808c02674001442e74b803540800fad00ae70800a0df2e4002408004a31f8ccc800e080b65f003988809a03bf1c003608116b90002e8804408000ad038ef080780807e9b000500819e32c8e4016e080008308001190f7cd900460800eb1530994803c08002f90de594801e029ec800300e51b800540888efb000060804837bc300090076fb000321a2114004c080f2b300105c807808000f101c4ac808608039af00bff880780de748033a898434001256b4d0000c40cf08002c0772000018080110b1cd7b0808808009f7060e4080a4030968001618b3f40068,
  0x8004450162d0800a0800283151aac8006c210f0000808001f702aec080400384c0004e080057724075c80aa080021d05bbd08004080013302aa6880240803c5300e880803608048550081e4800eae3cf8001806486800240e428000060801445058664802e08192010019c8802042f50800ee0804ab10128f48044080d27f000164828c09f5c4003002433c0054080010103cf0c80060802c0f0156d8805c0806ebd00073080160f363c01500867e8300006c80f2155ae00118a2df500014080242901a6f8840608010910045248026080146f004ff0803408000d30146b8802c4f16b000220801d8701431c80380801bef06f76c803c081819900040c80d228af2000180802ce1018ad0801007a3d0000e28d68c00400800df300cec4802007f2a4004003936c002c6fb61400523256f800f808001cf171898801e904564001c080030100792c8054c2ef140062,
  0x8085cd0001d4800208001cf08003a900af290016080078b0068648080082358b00008c801e0801163001450803a082573f0003b4800c0802b3100ea24801e5ef7b8003e081b1cd00089c801208000678df838822e1def64002e0801c99006870807408016d9029d88805808002f50453d8807470483003f00800aed002290804c0804f2500aa88800c08000830765c0802a0800d0f02f514804808000c704005c807e0673e0006c0852c7f0001388038138458003a026ae400480800761065c9480080806c550071a480104f065c00ea04ff50004808000670280808018081753300039080b6080018501aa7c80b208013af0a3c80821e40d83c002a21a37000160804c01038ea4801445034c006a0800d1f006d3880321a269c000a08096ef0096f0809608126490017348002024e20001c197238008a0815bbd000624800e0a7757d00000880100800fa30c75a88056458254023a08049b500fce88352080432701a73c8032,
  0x8000ef0194f4803e8687f0001c08077cf00c4f8806e0814863000134804c0800293c84e7c8110080113901cdcc80be08001910304f88180080151700a00880540800af3001f2081946448d803400829209000df881200c0228003e0c8e4fb00000480240801bc5017ad4803408032f901e6e480380810181001a14802a044138005208003d100816c805607404800340d11f000500803ebd000910801208010bb02d55c8064dc8a140036ab595800506ad1e8003a0800c25003624800e104d880012041f2c000c9a157c000a8840e80012319bfc00c8080021d054ecc80e8080e70d0000fc81520800a1f0de23082a003fb3005ce052a1c000c4bbae4000802275400220858c8b0002b88012080268f00ed248006614f28002c080049d007460801c080006b080007f02bae90036065814002c08004fd00740c800c10f52c003608cfc7100002080040801e89086148801e,
  0x8011e70f6e488024080098f023e00802808189410006f08138080003b080004706fcc101ca0807f3900041c8006080028118bc208018080415901061080063902440022080243d00e3a08036038bd400480801f5107ac04803008000df08001c1028a1d005c08006473d066480fa0800b7b002f888134296ff000dc08002ab268398c032081d633001bac8034082933900006c80626fcff800ba0338cc00340e9dcc00660800f17317c408020066380004c080017b08001df03bf89007814c50800a203fe7c00da0804a8100be00804609548400980807ef100023c801608027b3000b58800e0802d3b0005ec806694ec1000641a1af800b408000e903390080b444d10800e607149400960801b5900686081ea080680300a53c8018080889300554480e029f4a400fa0801a7b10c06881e6088f429000114803002f6dc00b00263fc00f6062e700012080666100115480480806703000b748018080019100c5248040,
  0x8000490b69a0815608002c50662c48008029ecc003c0802635005fbc80b4069ddc000a6ef850002408005b31402c8802605c494003a01ccc8053a228aec000e2d3898003007f50800d02e0548001e2f6e140006035310001e62c0ac00063f62b80014080bdef00406080e416e17800904bb938000c0800869003ee08010169a4002fc080188f0bba3880040800095a5ffc0807e1b93cc001a0800527938b90800a0801c2b00092480c82ced54021050993c003448c7a40012084219d0000c08002080848b0001cc80040808f8300117c804a292b2000160802af1002c4c800e2a2728009008018a70090c880a2180d1c003004378c004608004ff0150788174080027701c7a080cc080aa8100127880c20802e030035e4806a0e86b0006e023b24003a03d6e00312080017f63fabc811c070d6c001e,
  0x82e84900015c806816011400782fc38400d80cb72670000048216918a400016b30de40048080177710848c800c08001b70626348006294d2000140805219016198808208088fd005d8480660802c93074a7880240802417017be0802008010870164e080a80805c330067f080b4080894500b638807c08001f305d8708056058ff403d608000df403008802c08001af00a88081da0830e4000c1237340046115e18002a67f3ec000225597000040800e75012678807a09ebc8f000014805e080031d1306f880540e1b100068152ce001ae08001012fc19c804208002810126c08066080006b08003470a8ad5002c02e87c003a0682980048080033d00acc880440860f0006c08009fd00ca588118133d2800122e21bc002c6ba52c007608004cf1e546080c80800679004d30810808001f301570081fe08000c10f8f6c8012041860007608000b3c0cc54804834f6bc0042,
  0x25c28003604a11c00ca0801ff3002148802a4a47bc00300e1a1403840800a493be9bc8396080008b0d104081ec084a080020080060d219598803c055bd00016082cfc3000aa4805008084cd003af480300c0c34000a0800f25002eb0800c08006a12bc968802c0800713017c80809053c7a00030080302309830080280800bb70019508032080aa1500233c800a0805e07002aa880840801843004a70800608068090071c4801e03b05800380801ba70032f8803c0800b1b007c0080240451280036080336b0073cc807e19717002d0080a6b5000cd082a094ded00028080a63d0002a0807a08001850ceaac8268080089b0140dc80120801b731d0958805a084c0f30001ec8042080013d0198008026185624001008001f30a2714809001e5ac0032082ab00016080088300d1dc810a0a2c100040648e100080d69d5000280a560000622958c4002a080efc50002688106,
  0x347b8000608002bd0f32ac800c080003d143b7480364814b800a801b5e80066080019900e424808a080307108f05880c6333aec003608000590800119999e71009e0a9a3c001008064f900d11c80180804bad0004d4806618b478003889ebf8008a02a8bc005e08000b308007bb01af290204081c38d001890848008001610464108062bca2e40040080933b00522c807e08000ef1a6730800601f8b400320549e0004c0399180018080c06d00013880740897b0000cbde0a80084080107300625080243d36280022080338306be1480142b7dbc0012080075504af08802a080518900bd5c80f6080143b100a18801809b9a8005e0a18f8300000c8258080ed8b000a2c808c08025ab051bcc8048258adc00640300840014081b685000ba4802a047bf000480d86e0001e081ab6f000674804c03852c000e081cfa3000170801c0822d4100058880f80800cbb1981d88090,
  0x8013d93d58b880140812143000e9080121b9f1c0006082f4bb000080803cace0c800040edf000048080352d041c70800e1d92fc00ca081351d000b40802c080292100821880820220d400503d3d24009a080357d008df08006316404006008099f10070bc81c4080163900ed04859408992c000429b3d400309c0ec4003e02d2b000041c3278000c0202b000ea086fa330000fc801406820c007c068b44001e080148d01b1e0803c0803f7d00067880242a0660004e0832def00066c801a0812dc100139081740807f63000208801e6c77e400521f840800240812c2f0015c0805a03378c00060806e95008b808012080014b00ba0c801208012790017e8802c2489e000289336300006080474b01604480541a73b4003c080006b14955c803c0802a890005f4800801a78c00662e3af0002808020ed00f6c080440ab1d80028,
  0x9429c003e110a98005808025190411788006bc646c007e01bc00001a0802335012674800a7b5778006e0804025025bd4802a080d7fb004e0880b408007db2ecea0806401d59806020800c9502227c801c082e97b0002c4805c04930400180a84b4002e59deb80072042e7c0038081b3890000dc80160800a4904fdb880aa08184310005fc800a1e4e90002408059f500aab880241800007a20a20806c063b88002608cfeb700001480220804ec1007c9880600800ce501abf8803c0806f61001a4080260800b29001b5c80040800f95543eac800c080421f00206480862adbc80040352b4800200807051004028806a08000e3080010f082c45023008005bf0413d4832208000e36043b0801e351bac00260830d1f0007a88244080006504920081580800dfd01c3f080dc08006fd0a80d880241c02f0000201bcdc001608036d10577208014254d6800820825f750004a480080805a01006eec8106,
  0x202c8003c19ee1000500813919000a30807e139f6c000a0803daf001d408020657980001808185e9001010822608009ad0246b48044080f85900121c80b408054d100a90c802a0800f950485c080a80801bd11e1eb08060047e3000ea0c5edc1000004810c08002658f6c04805a0801a210042908044080002b08000a3a17c69006605a1f40094080040fbda26c803c0ac515900000c80140b771c00540c6cc400640803c85029d54800c0aa63400ae0363f0009008010932787f081b842548000ac01fc38024e08005290deacc805a0801f4b002668804e0804e3500389c8046082918b00009080020811c3b00031c80d003e1b4000c0800bb902daec80900a4a4b700000c801aaa0ce000dc9bfc2800920801915084fbc80545afe140096080ba2b000dd0805407cc5800040800049080031d0764410008080ba4100023080582f3880000e080130d0727c480100800f592bedec800c9d496400fc,
  0x9d3f80476080023b059564805a08016cf009658809408001251a6d3080300801a93000c30801808008e10d36e080362d273c004833372c0026071ab8008e0800089080010101a7fd400e0ee420001c01d6e800080810585000988803a2337e40074a65ecc006a4cf068008a48837c000e09f83800348956500074518c18014a08002ab08006c50085ad00de083e0830000b882140b9e50016208451090001d482fa068e98000c14a8a0000205516c001030780c007a9f8f98002a38e25c003c08003cb2009ec80049f53ac001408002dd00b084802a08006a3008db8800a08000a304a754804a08011d1009710803c1ec33800040806e4500cab08038053c2000420803dc900071c800a64570803560264a40262218fe8006c0800259080034701a9410014a4f1e8005a05195c002a3e1650004c0801d35000ac88048,
  0x8000c111a66c805608006650051e080a0a87e60002a03383400240841bc0036162eb8007808000592538a880380538e800d608001f300ec94800253d1e80028080e66f002178801e2933f40018081fa6b0001d48038080471700f5748078080455301f5ac818408000d30142d4821208016d9080bc0801c08000f1080021d024b59002c3a2170006a080081519e204803008006c5004404804a067d780024147be000180816b17000c70801c23962801560802bfd000edc84440800fa300764480e008006f700b6b480405e308c00420805f9500864080a40807b4f0065c880346594300032080032b04c634805442bbcc000a0800139079d708096127b9c000e5c78680048080061f34bd78800a080551b000504805008014cb00316c804e084b93700003880064a1dc4003443c4ac005408011a13274d480862ff9200160051ea000e6153a24019e0808bdb0042e880d0,
  0x80238300084c8110080062300611c80340800685015594805008039e50125bc801e24a5580016080309500ec4c800e0800f0b170330809a0801f91000bdc803e0800923226c0080580939f0004e6c2d0c0152082c7550000d081aa8eba4c00460805639011970806c08000d3020c588044080decd00055080a2a24dfc02fa0ad158001008001a508003a901d539003e0804a89004fdc80163f28b0001e080134f09cbc4809608040eb04fba88036082050f0000cc804a9afe6800640817a35000120802008052450252e0804c0800593017a48800208d332100001c8010080019903842480aa0800a9f47baf080700801181023eb0804808003df9f46e0803208135fd0013cc8034053fdc0018080887b000624800635c1d800720804fbb0095f480ba080236300138080a429abc800460b838c02f00816c7b00170c804608005b3437c40804a46bf4c043208385a3000058805a2fe534006603ae58001c080010d080017f01e0910042,
  0x4ae7fc001201aa58000c080048b295e108022031b84009202d808008234752c005a021c30002416fb48001e8eb9e4003608000b301b900801e08202a500009c803c08003350296348018a48f14000e0831b2b00020080a20802c39010e5c84360808d2900129080a2080022d080060700977502e212d188021808b29800366e92fc00581ee4fc0020080013307255480060801b830adbd0804608040df00eacc802c08516b300003480341c0b0c001806d74c0032075290001608001b100c3b4802c07facc00280804ad5003864805a080118d30466880b408007f700fae08074041848001808008f50cbed880fa0801093004b24804208004b101077080aa0a526c0036394990015001e23000cc08002e70236088130024618012c080269f07e420814001c5e0008808004eb00777080060800ed501d934802a0917a2b000030808c49ec28011e,
  0x8048e500137080a60808b09012414807a0800cc700c0d0803a02eb240054031b0c00060920fd1000048803e0877ac7000104801e2c7e50000c080b91d0001a880460800bb9001524801414e874003402133c007e1000011277a40800e08001910120dc80300816f3900181c80ca0800859045bd0801e08001bb1dcbec8014475f4c0024080166f0f8ffc80ae02e1c8005e77100c002a080259d0bdd088036080026922aacc804208019811eb388808c08003d100677080340576d800500801003009698808a081f03d00094c86fc086f50500004c812c3fd3fc002a133a3000040804511001db880086f2428004c080323504bde08020151c60004003e6a000243eb548001e08012370053ac803007373400362ce95000840800d2d017ad8801208000491edf8c80060801a05003078803208009eb00d334800402e1c400780800a1300b73c8008021bec00843c430c000c,
  0x843d4004c1b7b0c000e023d80003a0800061080017f0cf60d012686a540000e15a5c40072055340002808001eb009690801ab41de400640249e4015605953800b4633120002c12408800060802ec101f6e480300e2f1c0016082579b0000f0803e5b808c002411bf9c005e0800b6f0b235085d052c470003e9db044008a0801f910517c0801c5ffe9800920cbddc300000480d08dae6c001e08014b104def8800809954800720810963000964806008002e7512ffc80183a595c000408001a5080082900a3150036080094306c030806008000e50a2c30802a12852c00260804e170038b0814a089a4b900001c800a3f6cd80042080214f016e248044d4519c001002420400d8310944001422543c020e0800e590062e880200ac2b25000008848a0945eb9000024801a581d80000c042d28004c0c96f000e0,
  0x801951009e8880320819ff7000cf4800c28f7440054080ed950019f480880ec1e4006e08b22250000288004738150003808000531f9dc080120800acf0057ac801804e0f4001c3818640026080486b01418880180eff18000c08003fd003d60800a07db140056080c88f0029e0809608000c12916348022080124100453080140800e1703faa880422746c4003025ea34001e080049d0de89880045d0f60001e080648d003aec801a08007db01703080180800de500b600801cc0b598002c08006bb266930801c080074500e5f8807808012bf2fc2388032081c85b001844805a376d9000ba101a04001e08c669100008080660803a51001edc803c080240b0010548018082b70900079c8046b9c88000080800d2d00317086a2082d65b000154804808019db004b7c8028081e93b00096c8002080a72900047880120800eb908b15c800a07da90002008072ef0006d080100800139080083f00c991000c0267a80032,
  0x93afb9000024804208021590747608008067af000420800e4b269dbc8042080030106f3988150537fc80052081c9f900039c803c0847a2500006c801e339330002432bd28002a080001708000b30eb53d005008549e900017c801202171000100814275000b708080d2ac70004caf53a8000e08008c30404a4801609fcf000a80b62e004ca0801f75129dac838e080107301539080fc0801ab9004c68801208037d500b28c801a7364e0000608155c30002448028080006737f17c803608ecc80038080928300165880181c341800243164b0002a01dd7c0006048cd0001008011a50018f0802608000d3041e34808408085db00244c80360439f00088080092f048f6080140268e8001827bdf8001e022b4c008203a578000c07e9f000481885e0000208001cf00da54806c08070e5000cec803a080004f047310802c0802eeb0051388244245a3005f4,
  0x84d12b00004080240800337010838803014d30800220800355080039701ca1d0006080080501339880840c5940001ec0fef40048059cac0030acc95c0078080380b002ae4801408089fb01435c803c02f38c03ba0403100078082380f000ca0802e2997e4001e0800115080017505f2090008262a68013619f77c00560800d690040a0805e080020b00cce4806808149050012bc80161005003002208802408000ef080015d016da10036080364d02a48c804e03a3f801f24b66e4002a080016f080033b020e21001408045a301289880640806689000bd080060807ef70022a4800c080005302b7648134182bcc00ca59d7b001d401a328005c0802e5b0012708018080795d006d00800a08211b700147c809c0793ec00440221fc01142c869c02f408032f900305c800c0fcd3400840801cc9000a54807e08006d39d7b00800a0800c0b014ba4801e038310002008017c900d010821c0833fb5000128806a,
  0x30cb9c0022080cad9000240804a086764f0000bc8012081e07f000118801c60a5f000360329f40092082654f000440805e08000d3032634801e09c162700001880ce9d843c018008529f7000044824001ae6c000408031f70010448042054120002408008ef0071888018080040715922880c81a20b801cc080002b1dca0081e20804a870007e480b205f9b80002080051100b2fc800a080319f0012c0806208e22410000348052080074b00412880180893d670000d8801a08001f700a9c48022080051bc387908012083b1fd00024c801e08013af004530802608493a50001f480820800095080018502c101004810c41000260803b59061a6c80040e4abc001a0801b65001e288096080df99001c3480840801fd300095c82680913d8300002480561ec2180076544fa4003e01ba1000c604b29c009493ca74001e08007db05802080c005c82000c80b737003ae0802383000ee4805802202c0002,
  0x800f950276ac80b4062fb4010c051054001208005fb4c1e50803c11f1180006083be8d00042c803c0e5fa4005008003550654a4806c1d4efc02d60802ec30019d082ca080062b0025f4800a080010d08002f5018d390008240f6800360823f1b0008bc800a08002f94e2a48801408440350005308088080008b2adc80804a70856c001c2f33c400240801d9500a02c808c222a2400a66e3fb800800800b5d0056f8802ab1a234009c08001cf45f48480b80846e400ea0802a9d00493880360800dfd0013a4804208002ef01300880360802ed300ae8480c60801247002a30809608000c73d24bc84a4198e7c00022663f80012080094d009694800c0801bbf00616c800a09652800c63257f400186be5240002083053b0003b8810c08345a1000630806e1a05b4004203c490001e0864b910001b4807c08000c103b64c803c0800e4b00786c809e0807a7d0002a882b608009ef00d314817c,
  0x131904000808007f7984874805a056518003605391400040804e35000ccc80360800fef005658801253af84000e080af33007b08804008005d5019518807a02344c004008010f124296480360384a8002ca75b80004208286b1000184800a1922e8000c080300103b97080aeadc70c004208025cd0059108032197404007c0e0f940012080065579fe908078354480015208051470008fc81425baa7803120800067080006d34680d0066020b980258022038001808f268000e080162500532c802e0a0ad000a4681c68000c3598f00034504af8007a03393400124663f00012080024b447ab480d20807807000c588004352020000608000bf62cc948014086eef300015480b41ee43400220800101080010d23808100800802dd302ed80800c033898003c08033f1020870805a041f6c004008000830ab06c8068caf714021c,
  0x5fa974004e08007c900ca78801608049e701a96480122f8f98005c08008a508ea808048721d50003c080006b33d4688006020564009adc600802ae0811fff001ab480fa08226250000a880480a94e80002081f6ed0008cc80a00239040014080359b007d0c803c080011507447c801c65adec000e08002b3039aa08006027ac40082080835d000c3080364ce534002c088cf2f00005c800c08145070030ac802808002ef0ec61c805412aa1c01fa034d7800dc080060d00a050817a32f4cc0018099899d00000c80b60b7100001c06802800420808bdb00168c800c0800f0706327c8026033b60004231ce44000608403cf0000508082080007138cafc809e0802f4d004490802417771800ee081c7e300135c801e080008b080051101b3910098080116f002680803008005c9ab3460817a0813f4900079483d208045d901cd38821c0804945002d70806608000df0800419020d15001c4c6fd40018,
  0x8ca6c03800506d4000a081858700018080620802e390017b480460815fa10003308024125e98002a0800151028a6480320801d5313b23080041fa8c8004208018d1000b7c80301ec45c0020436264014a23f4100184133bd8000208047bf01246c804808017f3004abc80348913fc004408feb4001c60f48c0062572a58002e2635ec00f80339a400ca080fe050051a882b803f5e800f2080118d0458d4803a631140004a0806df70021f4812c0804e6700226c8004080020b02da2c8018cb655c0002bb56c8001c0807063000720837a0801b23000b1480120800047108218804e080c349007384801058527c00081b98d4008803326400a208008330062e8801e080003508db948068274cf40046097410000608004816dc19480080aa6ec00be080038f28bd98804a034f6403d026135400cc6244140044,
  0x8016250ff8dc801e887658001a0e4c44013008062d5000c548024080d1b1004e24809608de72b000030802008018d9005c308018141ce00036d2c1b400060804613003d88802e0800b232dc8dc807aab2f0804801aa2f8012c080009508001a304c94100600785000052080023b1a2044803c080ec69000114801208000e30111c0802a0756cc001208000e503298880186a6fc8001a08008530021d4800a054e70001e08009e3019e9c806e0802fb3007508802a08001eb00d9c480b20800edb1cd400804a08009890059cc80ba4dbe5801c28ff714003c03d39c003a01e378003692445c0006c99750001a040b0400420800b11009448801c08028ed0490e0800607629c00244b30fc001e746c10002008003ad02ecf08016080038b050f4c805a1a5a10004208072fd00936c804808001b101ee7c80200802419006ed482b60714f00048080026525aee080c6,
  0x80019900c70880241ef72000d8080007108003550bc25105340269b800140800779030da082a410e5580068051128004c0bd75000060d78bc00688adfac00166b8578005008000b50ea8a880340f0de0000808003d7007a308028080008905280080f20897f1f00002c8006080d2a30010d0803c0829fff0003c880ea91dbfc000c082a6cd0000ac803a080abf1000a088020080064707f5888018080177b23cbb880160805a5b0005dc81743029f400d8047fac006815fca400120800e710014f0804e089d17d00005c8016455da804581e5a9800fc041020000a3be1640006080028701ba8080200802b310220c0800c08013ed0c5df8803c096e907000010803a35117400ce0800685002720809608046090100fc833a122d0000061f33bc007a080007f12c20080280806511009db0805a915d44001e08000f10609c0804e0800a970d1b14803e03f628000a,
  0x8c6d98001008007790270d8801808224bd0004f88006bb4acc003270c768004e05598402aa04c8d8004e08002510423b4802a03946802b408017b903d000803a3b838c00e009808c0006287bc00064080099b002508800cd1886000080463700094080229104a4d8802408000a765bf208006080007f080014b3410ad0002080013302fe10802a08002f9080032b0221e5000607a7b000282693a0003e0800cb300210480106f941400603ecb44031a0825939000e30828c05d4f8004ad4270c0064100026902a3fc808c44b00c002213554000ae0803e2301436480b408029a706bab480c8b244bc00be08002810e3250807408022090368c8809c08002dd0060108030080358d01a35080160801d1b000d14803c08349e10000848006081027d0012c0800808024c50012b08016080089b003174800e0801273006f8880b408032b301bb80809a86eca4003208132830028b880a0,
  0x8000710800137021b810168080c4330093b0802e0806a9300126c80720804273055c50805a05a234004808005e70800641002725003e301a900060172a30000408011fb005358800c5a1710009c03031800200b2e28300000880600801a6b0c4e88807c0800175d10be080e4021f48008001a70800a008475ff0003d8809c0800107098160805a080091dcf227480261c226000660802ea5001c94805a389f600030080287509a58080f068a9e0058c080050b9e728880085c42980004080141b00b7908024599a4800620802f7d00220c8028080005305abac802a0803d9d0003c0802c1bae58000a1f27bc006c0805347000e94801426b94c003a0800d2b00bd608014080436900c968800408002837a727080bc08036cd001f58800c0260e000180804285003e90805208001c908002e700cf6d004e214470002a0810c4b0043bc80300a72f8f00000c801e080002f0ef34080b6080002908000ef08035501060250380020,
  0x97eb5800440800eef028a008022080e3e10006248042080004708002bd046c0900e608003591ecae485940694ac0054023c0c0016080834d00c8d0800695c25c0054080120d022ddc800808fc51b00001c806c07fabc0040081ad1300114c80060805d1701024880121e9bf4003608177a7002268801e16bc9c0168080260f00543c8174064ca4001a08012290052d08064083c907000258800206a81c00123300e0002a4d4f8c0048080238f02239c803c07625c003c148ec4023e08004e108006a300411102f00805bfd00041081ec080029300dc58800a08037c900f66c801e080089b003be8802a08094e10004bc801822a1cc00323bf12000340c2718001e441894006202c888000a080077305e31481e66db8b8002c08d165700004080160803dcf00099c801208123710006f0803808578c500020080d2081fd2d000254809c0800a610165bc8078084f44100010480f4080974300105c8266,
  0x80009502e91480020800335009a708028080004f06ca80800603d5fc003208026ad000e50801005fe50001408117ad0010a8803c572a50000a29211c00080389bc001c0491c4008a0801b91039ae080720bd1a4002a0824ec50001f880f0a0ff08005408000bf085ce080240800095046b7880e615c574014a0803565000d2882160802a650089a480fc054fec007008001912e60d4804802d7740038083cd3700008c80f0080248500cddc83d25171f000280800355010ce0801e080011512399c803601b6a8003c080193100d380801a0801a2300907c8010080116f005e8c801e08016cf0014d0804208005091c1a24801803c054005a085e5d900028880180800a7b2a76688002bf81b4001c08010a30d6a7c8048080023902c40c800e44f0f0006a58abec002c0807e9b005cd4801e0a09a800f0080026501145880580257e8000608032f3005fac800208000a70691188070,
  0x802ee700562c802a085e3870001e88010080020b08bcf8805a08028750016d4801e08086d10009188006344c4c00080825c630000ec8082066858004e080150502d8ac800208017d5005858804c08005a700fe4080140801e010062788016080013701a004815c390ccc020423bb2400ce0801f5106455080940f0a980176080e6e9001e4c802ec74ee0000c081297f000708803c1d5fb00008080008b01ab0080ca0827c550000b4800808017bf0665748054080119b03989c80840f0c640054080065501159c806008140770003f480100896ceb00003c802a08001c184e190801a080ef1b005c9c8016080010d0293108048063960001a47e2a4000c0833811000244812c0e04d4075605215000460800469a11834801808002a5005e2c80029c2bd000580801f8500dc2080201924a0000a08031610036b4802408532c00202250f4000c56f74c003a102ac8016a0708ac0088,
  0x8016d9002cdc819a1e3ff8047e08000efb6799c8176d0bc50004008063c1006150804256568c002406fdd400560b7b38000c083efe30002e0801e0800295046b8c803a080f9e9003b1080260802683039b6c801808009ad001bdc80a608011ab065f2880680800083024548804803c7b800c649b5b4005208012290aabc8801a08003971322fc801c0eb5cc00240803491000f0c801e02fb680024080002b0f6ea08026080042708004a30053bd000a08319030009c08020082b1a7000a00802a036be400e4026b9c01f60800a9f22c5d8808c148be000e808000f1131850811c17e8e80066080215b01e2e4800a0540d800c808001f701cc78803a082f7cb00033c800c080085301c32c80203414d4003408a17d3000054829008b269f000014825208002415be13080180801127103fc08010080026b89ad20800e19682c00640d1124001e08000590c6000801801e15000080800e956c214083a2,
  0xb823c80028081d7010001f880420a8ef7300000c806808013c301378c801c8fdcfc002a0d0f0801be0800bcf011cb4801e09762df00001080600b4ef00010080446f045150800c0d46b8000603ceac001803a524009caa3fc4000c08003b300d8cc80480827b45000354801a030e18003408000431b3f00803c080033d5476f8806608010e72e7f7c80123ac8480014080cfcd00019080460800e5901d7cc82dc42f03c03140ab3ec01d408159970008cc80fc0a4984005e080808d0002e8805a19a52c0018080016719f194803c080006708001510f6f3d005608f8d83000020800607dd5c000408b886500009c80264c37c0002a080099b430aec80300806a7b00cb44801608c8e0001a0800ffb251944805a0801de100084880d00800f0d0a4058806008030850045a880300264d8004e0e831400202d07f4008208005812b78688012024d74001219ffb00042,
  0x801dd7001814802808145d90032348054080032b00dc2c801e09230ad00003080782ca4e0011c0c8e18012c080abd70047f0828008007734970708188080ef7100200080a6080139d00189c806608030590049c8801408082f10027408066080010d080015d01e9ad002e0c6e580050080f233000578801c08002e708cc408018080279b01edb08080031d30008a5f7cdc008e0800b5d00a320803c081f7bf000078801217f9c401860806aa301942880060f1a6400260805c510165a0803008002a1058c0080043d0398003c0d7880006e08032a7000764818008011f514b84480720800713003dc0806a0225cc016a404728054608116e7000bcc801675066000a20d6d7c001e080065b1af520804a0801a3f017b3c800a71b008000c080496d0023a080200800a390018a08088061d700060361c50001e080062f07376480060800c1101cae88002080229d062c6c80240806bbf02117c803601d630003c,
  0x80004704fa7c843a08001b10138d0800a4511f400480893c400600801d210215f480241ad48c0006882d6800aa080052703ee7c80160803ad50004c8800cb91f00001408099af0005f8804e0809fc100891480340a1604001401f13c0040080062b00786c8056080022304e580801c08072ef007e48803c080032b0cb1308074090928009608016f700230c8034080041b027dbc826c0802969005ce4827a080244104b6a8801808015c505f808802409fb700026081afed000994824c290324018498f28c0042158be0008008039eb01b0e0800601e56c000406b85c00aa0a9b933000008805201ec8400120804e5f01e03080d40260a801080802417001268803408036e301275080480800ac10045c0802a0ddfac0008d2f02c0046406a70003c080636701e648803808227b1000968803607da2c003a08000fbae193880e41137c001b23a26bc000c,
  0x800e7563efc480806ab95c000a12d4d0005a020604006208cda63000028802a0ce06a900000482800e1b1c01e8080005313c324810c08004eb00980482660800b51013fd081d204d28c00980818be300026c8046080080f112a10800c08003290473e880260810e71001a54800a08006f7009768809008004e1006288800e080bde30001b48004028a040020772a0c00060800ae7006428803c082751d000f5080280862ebb0001e080b608008833c1e34802a088060001008088190034808018080058f00dad08026090e9c00fc07933c015a0881a21000078808a0912240110080174041408161a500151c80362494f0006a0322d400142c7adc001c649284006608047a50003908090080d97300219080180809751006fc0802408151330001388032084313f00007c8042080044304fdf0800a0c3a4400420800f59009df8819a094889b000014816808003fd1389f480360fe0080022,
  0x8001256afb9c80ec080f41300199c80040602dc001a07142001242043d80084080003b0d30b080f6080102b0022d4837a08005ab04345080d8556fc0013206c3a40058021294002c0800d2100e30c802a0805f0900e7808058498d50006e080004f60bca480a0084175b0000cc803e087751300005880240801edd000d7080a00805cbf0002d0806205f324001e0309b000481fb760003409b1780008080016f08003290102990040080eb39000a68807e01f554000e223610002808057b500774080180801369033e70800658173c0054080041b004ddc81c2d25e68043a0279ac030c08045c7013d448028080220311ff94802a080e7e90010f880148519000058053430002c089905f0000b8805e08015bb012a8c808608bfd0005208021e50293f4800608029e9000780800208007c917b544803c0808b91000724802a0800335081070803608005f319dec4800c1380440004,
  0x800e3b008f1080540205c800560807dcb00338c8012082f1eb0000f880340801471001530802421b538002609fa54002a0882d8700002881ce0805f65001ce4806004507c00406f36e4003e3003b0005a0852ec00780d7d44009a08012b3006fd88014080006108001cd0f6291002208027a7000aec80ba08008e9008da880c20551740088db3e1c02640806493000a8c824808008057c529c80f40800eef0028a480240870763000144800608009891b83708012080065b003b94800e08087dd0006d0803c0a380eb00000881000808e91011b6881d0073b2800280800083080010f05416900c60493a400080825cd90003048018041d8c0048080480700b8b480b40c07e6100000480101a4a8c001e02f05801160800ae52e3e1c801e03ede0002208003133b3d24803e2f05a0001e01e394004c080443f000c6c818608000d301c200803008005c90053a0800c0803e2f0151f8800e0814b33000134801c,
  0x27bec0132080002bc472a080d6ab2544000608003016fa518803c6e75d00002330c6400786375dc0454080025702c13c8270ba05940012080016100e490804202e7f4004a095c78000a21c60c002002e72c001c46f50c001458937c000a29cfd0001e0800e6b009dd4800207e3700058080006b03b940804408004e114ead8803008051250009e88040121d2800c60800f9516a01c827001e204002ca8095c001ec4bbf8001e081f69100037480360f4bd0000a080258d05f22c806009f5f400b602d550019c08051df007158818627941400ce0a4141500001080220812a63001b24804413243c000a080035b06a950803e0800bfb00524c806c12b3e400520800d1f00d5a8800610c89c000e2f31b0002a0802a6b002e3482100800dc90017bc825008001990912b48008080036d0af37c801c08000ad01da9c8072,
  0x8005f3005d0c8018086e54500009c8018080346d038e44804808006df03c99c806e04c928004e08018132464fc802408038a701f7e480220800133047eb08020035e3000040804553026ec8802603806c000a01fcc8005a05dedc004e08000e904cf68801808178af002388808002dd5800e82089f800560801d9500c56c8034087a32f000084807e434958007e08020470019d4800e09e9f7300001082b603bd0c017c293c840046dab02000380804d0f000470803408001153d5f188012080c6230018cc8006080080f258fa880920800bb9002774801e04e0e80094080e5570003f081da080e38300015c804e0801e6d004740801208036af0335c4802a080febd0001688018080871d00022880500f37e80028080092f02c2c8800e08038ff03d99480660802eb1001f40801e667aec00dc3b93f4007a085a5c900006881740800281029c90803c394ac80010398208000208003a1080047f00946d0048,
  0x80316d00dd048048080052920766c803e08025e10083c080300802c93000860801222f3e4000c08047a5000e54801205d70000301bb6e0001e0b1b24009c080059900349c8012067ce8003a080578900191480bc0ff824003608068bd00f010802a0801c2d0309a4802e0800013113a00800e07fc1c002e0800c73009b28801e5f670c00120801bd708c418800206d75400de0e8f7800f69f3344024a0a1028046a080e32700019c8112dcf2f0002a0a9ac40032080022d1559788054105a7000042bb438002a11f2ec000219aab00024080095f02ac088028abee98001e080bbb10047dc800e08005bf8ab540801cacb6d800180b03b8004e0828d9500006c804808001190b3694806e080011b011e10801e080166d001574802408000c1549afc80fc6f079c0186080c3d1000158833c080006108002092b133102d008011a504259080127932ec0034,
  0x84be78000a08001afadbeb4801a08001376be7c0802808000e9480b7080c2080bd6b0001ac801c01eaec001208005db65e5f0804485b8c8000410d2800042080137b0238bc820c0da0240030023d340244b212a401040800419005e248046080f92500016880324ea19c001c0331d4007e0afa70035c34ba58000608016e50181dc80340365ac0048080819d001fd4809c08a0d410000b4807808140650010a4807a0800eed002588804204d66c003c080099b002564807808455630001dc80040820d6b00009c807a4222d0001e0624d40072090d4830000108016080017f00d8cc80320b44600022080228711f3c48044080cb63007ba48064080df33000d8c801e080028d779df0815e08006fd005df4806016495c0052080009703e85081920eccf40008081665500071c8048080007f0c7564802808001cd13658484b006a8cc012c092ab400020814ec7000f20806a,
  0x7f6340022d552f800180815af30000d8801a2f192c0004080139d0011c480d40800b934daea480820800dbd00c6c08050083d9090000a080be080064105d69c808a0365d004f80800a8100b9a080266308b4000c0996cbd000014806c0806179000364800608075d10007788088049458008c0800bcb00b630805208208010010bc8006080049304938080060cc4ec00140461ec00100800dc9002634804eda6490003808003f103a5a0807201b32c00c00800b7b001d9c80ae08e202d000020801c97e88800b00c4b680006080994900f2a480060806989000b90802208001f701425c8032036758004e080024107075c826a0803263015ba88018080013303a2f88036080037108e894805e06924002940802c0f03016883628d68bc005a6ef860001608005e7179c4c807a17e4800034081205f0001388054136770002409237eb000048802c08029d50304f0801608c58b500003c800e,
  0xb53dc01fc080aa170028a482f6062e5800300800f171cd678807e5c246c0012109478001602352c004e0d5e7000f61e37a40156080008308000bf2d3c7940024429f4004208b18f90000b080480814e8b0024e08018021010001e060e5400240b093c00ee0800371005df0803e0819df90000dc8028080e68d0056f4805402fb8c003010c20c00140801c45000e2c814801f91402280803e8103194480200bb09c000608037030506188012080082132776480ac080003d080004f2a993d000c6e9f6402d20800283046f30835a039a0400427197c80022025ee400302ebf6c00302877fc003c0a3cbc000e081cd150000e0801011ce80000c080baa30024188018039fd8000e087c4db000094811e080266f0c85e08008081f7f30002f081d293f3cc012811a004000a0800df3001c68801a5f030c002208001a3051030801a,
  0x8000ad077798805a080295d002d5c81cc080094920c19c81ca080040917ed7884ba080021d0ad12480300973d400207dde6c001e62e5580018dc68b8001208009554d7d64800a0800cb5020820809c05a5b8000208004c10617ec800a08000611da150803267f00c00040800d3f0522fc801e08009ad1580b880060801ff3009f9c8036080092b006b70801808003fd011a0082040802b4f028608802602f474005a08025b1105bc88006080061700821c80e20800329006a08804a0842d400100224dc02ee907f3803920800c2500202480060803299014b48803603808c0036080254b0703d0803a08002dd04536c80140801b2f007e7c8016286b1800060801d230479348086080103f47c3f0801008038a704c9b0804811ee00006e08001330125fc8072061340018408000a301b31882b4224b30002e0627b400120805c290003f08066100002555ae7480140802231001c0c80301103240060,
  0x1d3d0009e3142cc00340b502c00b40801bc50ea72c823c0802d3b002f9c8060080056500bb24809a0800649222dc8800c0800f29229b00801208001c90098348074093096f00002c801808004490ae85480a209a480026209cf6c0096024ff00054080085f684a38808408039410479a080e66eaf64003687b828001ebb52840028082b7f9000264805a1853b8002408004bd0265208080023560000c15ebb80054080032b210ce080f0081cd6f00008082920801a89008a9c80300800e6b0a4c048062080e8af005368802a08016f700d0ac802803f5340032080033d85471080ee7ee4cc00b02997ec0276080c7fd0005f88202050bd400180801d7b0022d4801201f950003008006b97114b0800e09eecc0006108fb8009a01ad54006008271e7000eac800e08001eb00ede8803a133b0c002a0800683010830800808005a70044c08046080080f2d5244803e,
  0x809ba700466c8018037984014a14350001b408047290439c8803208002d7005194800a04a0a00018938e5000180975c0001a06a76c000422c65c006008019510079d481c208007c304884081620aa7cc01281213cc016c01fa64002a0800371026a00801459ccf8004608020ed01371c805610000c724d42080342274d80024080022d22f170802a0803437016134802c08aa50300002c8024080059f002b34806608021c700757080b20f873c035c1e8354004e381ae8002834f728001a080055700e7dc810209325000d2080ab050013f4806c0800347004a24835a0800427684440800a08581cb0000e4800207d078005803e2f8000e0fdd9c00160290d000780803ffd01bfc0800615b724003e1637d800d008001c103f408802608476dd00007c809ac9a3c8010408030cb00065080d00800d03455b508084081dec1000228806c,
  0x8132ad002f8c807c080406100231c830008083690095c480022a6938007e10d42c00360330b0004e079b44009a08001af00a68080445fc8180030176ee8002a2b3b2c00840fc3bc007808017d50026e4800a0801d4b008b988008080022300aec88070080023316f8a8803c27657000380800fa30d85e080ea0800acf007b448028094df9b00000c80c811294c00720839e210006e880fc0800dc701e5f0800c02bc48002a082b73b00050c80042c8efc001424aa6c002a08256310000a0803c1b9068005e356cdc003008f8a4f0000248042041e980020080125f047ab88118080015108df1881d60bed0c00a8022b7c00160801381000c30803c08000c748ffa8802c08003590566e0813208088f300024481200803413021a54800608e690001002a99000720800dfd01e15c80120ad838011a3b97cc005a255ea0003208002a5024f4c803c,
  0x4518c00080800a49001a2480102aaf7400ba01f3380054080011b080024102af0100860b14dc01ec080097101474482201fa1cc001208cf8a1000018807a0d72cc008a081db6f0000b0802e0818ac700020480180800dd302a90c802a08c027b000030803c080058f066c18817c0821df3000260804001f320004808036530096f0800e13b0c40054084db4900036480c4098ed4004a1749500172080029500c69c811a5bf60800aa0ab004002a082264500085080c605c29c0028080017f08001c101ac35031e84790800500497f800480813adb001e288036080320900098c803a0803b2d008a188002041204003c051094002808009d900816c8056756110000c01c558003c080944b003880804e01ecbc000c083babb000094803a08001fd01ef78800c0808cad00cfc0801401e3f8007008da32f0000188026080026b080035500985d005204429800080800bcb1140f88042,
  0x800029080009d107671001a02062c031010e15c0032072f28010e086333700002c8024080d2c7004a2c80b41742a400340348b4008a0becb000d40ef8a8001c08000e50bdd508048028320003c268158002c08063670010d080609a80d00108534c4000180cf290004011b65000440801ec106e2a880300e3068013808022030007a8808e080876b0006fc801a08002e72e61f8808808009230f8b98804208001677b753c808a080002508000c13a6bc1064a1160b4007801c4a40004080003508f16c801a02d8000004080014b08004cd017e39002a01b4d400bc21ccec00580869ca70001a4800208f3c8003ad0929c0018080110501707c801a05d02000040282180044516d9000300800445005a5082280949bf100002080f60cfb14012608001bb45b468806004a8e80022028a4c001e38f448000c080050b550c508042,
  0x56801800760800d3f02157c8114080013900c9fc801408230e90005fc805e0800e8f06f3c082d8053cf0003c6dbd48001c0804783000ba08038b0a5b00006691d74000a0809c35000c30803601e60c002c08054f70053a480c44523f4003c735ccc001e02b290003c01bc1800120ac6ec006e080079d0029d8801c4fae200030080ad450036c080240800a390068b8801e098503900002480260801ca3042f508058025440017008111df0007608268075db0015808038dd006aa080fc3d7db800a23dd674001c0803c1f00855c803608016450102008006080020902ac9c802cc5e8a40042080034700a988805408013d50290b0808a1eae940070027a2c009e0800acf010fc082260839ed700009c8006080422904d9288074080005318680080b808004bd0f37b082a00800cb93daa908002071af4004608003e50888c0800c080521b0297a880140843aab0000808058,
  0x805803000e74809408005cb25fca48122b78570000408002a59061f8800208001010800397011d05001812bb24002a082ae8d000500804e101bb4029e5e2858012e33a1bc026e080028700c6908026080142f03b704802201fda0009008005e70afa4080140800d79002038806419503000020c6674003404c4ac0062080028d031ba0801c081028300013880c202c824000a080059f0145b0803206dfdc001c0b3e5c00780227f400a2cd8a8000c8080457d0009708030080293f01dbf0806602113c00e80801b7300270c80f80806703003e8c82ec0823fdb000dd4800c47a09c001ad450a0002a0800599424fdc810e08003d1594c5080780801b0500de8082f808003f1023af080180aed2000080800a311426f0807008005ab007d70800e089f5f300007c8018149a2c0010080b6630025d4801e106848001a0801a2d00103c803a08e5a0900006082000800c5f015ce080b4,
  0x7ccb8000408018fd002ca080300474c0001ad2c5ec010604ec0000488de7f00098082e5d90001c082f808e102f00003081643c764801560801b7f04b5ec800c08000b5023e54800a42471000140803b11017c1880465a1cec0072416cb800420824b1b000444804a0a240000ea075b8c0084370234001808028df00106c80040f74ac00081304d400220b3ce8001a08003f1004754819008024a1080ebc80481ff1dc00843051cc004e080049d4ec93080620c47fc0012029948009a07cdac006c08007cf2eb6848186080031300de30839608e44310000248126080042d10ea3880200818ded0000b8801042db78003e08019ab20011c8024086ac6d00007c80160800a2100fd9880443bd74000a601c04400a80800259080067f007d95001e037308007a08005033dccc48030082fa59000a24802a294940006c0800c41001ac881b6,
  0x19e18004a1a5124001e1801e8015a05622c0204080001d080015bb534ad001802cf64001414236c003608001370d1698801008002cf0a68a8818c0814e0d001d1080081754c00048084e14b000370802a7c8f340150080052909d8a482d408006f71be7e480660800a8b004098802603284c001e3b3840003008002e70f1ea0810e08004eb01d89480644b0b04006e081191b002620800a0f9894005adaed28002a08012cd008c9480140800a97006994801009ba6c006e0684e0013c02ce68018008b8a5f000018805008017d5223f48805441e3600012080033701c69c80b40803a7900058c80401da4a400140800f7f08fdec809c1de174001802c5840010d5294c008a08003df22509080840305e800e60800ab5001f0481540800f5918d92c80f0080bb97000ce480623413300060084c9e50001308012024fdc000c3e5ab40006,
  0x8027c505c5748008080e81b00017c865e0812d2d0000f0802c080038f0080a880040804be3003630804a02c10400120309f8003c08000bf08003cb07b98100122b491400720d4f48001c0369c0008c08001b106aa6880220490ec004a0800871040d9080340c8b68002c08007cd00b4b080061d0704003c08002a5d49284806408510830000b4808008009fd1daa3c801e026e2800040800f311f9b00801a070fcc004622c5c0003609056400200a6774004608011690662588170080080529a8f8838a082d9c00c005882c00183e44ac005a0800c73232ff0801008001cf028b9080c2087670300004482e20815dbd00026880100801d9f00571880560782cc005405a304000a08001af258240801e2411940018d5989400a808001df62712c800e086624d0001d8801c08110c3002910805a0800d010111cc800234bd28009a081619b0004d480de080013908002ef0285790018,
  0x810ab70015008060080003b08001a54617c1006608006d900f1ec800c1039bc002601a890001202ab0c005ad0e50800280801df50412f8800c01a73000200a26c73000010803c13e998003c0247a0003a0d03d4005608017ff031b808022030f9c00240809e2d0002dc80ae080010d014ce88008150a1800be17181c005a0800d85044598801e0a55dc0276080028d080039700d2f1042604ac94028208031f7002160800e081714f000194806412423c001e0827cd30000c0801a08042290147c4803001a434007801a0b4007608005151904108008189640000a0800bf5012e34801a360b98000608002ab023b54800c04864c008803b1240098281d4c008208001370800241013471000201c51400f0139c94001c08004250800755003da50002080326b014e70806c02af0800120801931058e74807e0d611800120e222c00ac087d4910000548210,
  0x8000ef0c404080ee38ca6c007a5c0f3000bed2b07c004ea0a5380084080665b0033908054093138000808013671618a883ee03adac01aa08007eb00c408801a08001bb562714800a3c9f600044028d78001e3b3704002408006bb00d54c803c037a840022080008b16f12880c008006a1032988802c08003fb009a00801e6ef02400240801aab003d04807208000e501449880580801877009348821208001df080033503e05d01543f81cc008a1000097075a088036080074508d1d4800e4caf8000340eedb80008080269b002c18805e0800833327fcc852e17f6d00032080ecc9006d3c806a1b75a80008080738000c08076db0002f08006080a6f1000f14800408105f5001c8c8006080011b05a4b08008080191b005a208048080009d05c210804608086c5012084804409ebcc01e0082aa3d00013c801e563bc000706dede0004a081938b000644804208013bb00561881e4,
  0x9fc28001e6da75c00a0549e64001e0b02e001ce14b13403f2080013708002510160a10030723ac0000608640b100005c813808003a901c35481bc0801b41001f1c803a357b5800121ce1d4001e08006496bde88800c08025cd0008a0800208001f730cb8c801cad001c000604969800680549b8004c080187f0046b080960802267005b44803208031db005860803c172a080060d05e78003a083ac6700008480b6080e4010004488450080bb09002ed88318080009708002b302ba49001608037f300c714800c08032750011048062d36510000a63d98c000808007c38abe0c80284c8aec014a2064a8000211561c00300800e2f02f7ec800a1f725000360a290c00680802f2902c7bc805e0813d2d000408804e0653c400b609f876f000010801608011c30040d4801e08037d5023148803259344c003080827c00a208592c30001c0802e091053700003c8212,
  0x87c0000cc084b6790000a880f008005ab09421880020801cc9032884807210000c511c1e08054026f68023a0801d4024a12c510006c08230f90009788012080047f02f454800c081ba150009fc801a8a7658004608001fd01545c80180802185001cbc803e0803dbb01c0f08004d9c788002a080b3870013ec807a08001a30800293008f61003004e5c00018040c70009002461000240807b1d000f68803a0efacc02d0082d8d500093c815608039a70030788032084ea1f00010c800a08b629100009080080800e59003220801e09376c00646b47bc018c8b9b840320086a8d70000ac80cc080100f4d212480700800c07004b248006080000b2a8a0080da08000c708003b306228500480804d83000514802a080ede5005428806c08000bf0800493014691005a35a8cc00280800883125cdc80020800083031e88801c080ab0b004a10800e0800eb917d2e4803016ff3400c60801499000b6880d608003fb003ef480360802ccb011cd0802c,
  0x5686c4001e08008e90149a8805808009f71824488008120bd800ac08000df08002ab024f61003c0813297001a58808c08007b5002510802e01a88c0050140d640262bfe590000e0809ef500a42c807e316318003458c2300026059cbc0006763118001c080463300090080ec0822e730004e88678080013d080062f00c27900760815175000174801a0ec498000a0cb2bc002cd83994001008089450002ac801e02e530000c78ecb8000c081082300132080029d0e8c003a08002ef004c988012088571b00003c801455616c001e081082f003ca080b29f6f24005a080059f2c2f0881e608004630618cc800808024f7001904800608005b303ffa0800c025cd80052121ecc0014080015b080026b04a0d5013c0c7914002a08001d3080062b009511018817f0e0002a083fdcd00004480e422dd5c01a268970000180800ed50355b0802408c8ff300007880aa03320c009a,
  0x8a8979000030808c0802f27043f78804c08057e50026a084ca0805e75005cfc806a08007e100bfb880020823bf100016c801e080a6bb00351880960de5ec026e01b8d00038080135d01f7c0800c088f48000a08003471024a480020800dc90034f0802e08004a902bdf480080806d61004f6c80160800e57290ce880bc080025901028080160800611004fec806e29dc68001602e80c00028abc7800f408090fd001aa0805c080139f000e38809a08006d300318c801808121f70042fc80324477a0004c0804549008bf88068086b0e30000988048080b9f9000cf8805a0800c8900a8d4806608017e903ee78801c09d170009604239c005a0321900044345cc800d2080015d06c154810008006792c3dfc823a09e67005360800c07004b2c804608007db00775880480802b8d00aed8800e8435cc003c74bb2c001e02c138003c08001f328666080040819729000108801808004fd2d271880240800a750bfbe08056,
  0x945b70050408036bb003fa881a455a16000068b587c0042081172f0002108008274280003a13680c00620801271002a8880240800a8bca400080044f90f8002c08003cb004660801205b9b40046080015b01f590802059d5f000340808aa300eec8801a2153cc0072142630004e9a69b40006080260b007ca8801eb1f77c00240b15b4001e084ce4d000038800a1265dc009c08000ef01d22c809e555740023408009fd011ae883940574b0017c0217b8001064d298001e06042c0032021628009c08004ff038540814806c4b000a2080008b12c564802cc2666c001803278c00040570cc0062319048001e080ebdf0027c4800a08096a7001d88801208b50c006e0e9788003421e760017c08002f9010bf88004033de00030ab82800024487ae80036080025f03f33c801e,
  0x800d0f02264480140202e4004286e91000180800f0d0024208024080566b00b37880789b136800060800ce5001e5c800608021f10016d0801e0800d8700c56c801e08011450132b88004093330009214666c001c0800443003e7c854c08002d704fddc803c080274d04d2bc80504f06ac0054026bdc00160c819000b4722dd8000808bef8002e0808f990023c480ae94a7c0001a4b5624000608006fd005500801816ad1000580805f330037e08026021d7c003c551fcc0004080070903ed0c804a06f5c0004c0805ad3002658809e1c628c001e0938173000010803c8db798003c0808a350007408048029ff000360801d6900196c8066080002549ed2880489c9a58001208044fb007d14802a03c8b0002e5290ec000e0805da902bb68807008004696bbd5880240805b0f0002d0801408001a52e87b8801e0805e85000d34832e0805c4b0003f08090,
  0x8000533800f48012b345a0001408008cb006b3880220803c710003b4803008000bf03d82480260800b5d001858803c0c42500010277ad000b40e2188001804efa800420310bc001a0898a0001e0fd00c001c01ee340050080103903a7e48022037f6800143aaae0003050ff000018080033d17431080a608087a1000a8c802608026f500842880a608006111aed7c8030080022d03dd04806c080b7290007bc80a8081e7930000e484020805411000720835c0cc7e800126a92f4003c08040b700400480f6080033506d120805208e87bd00003c800c02dabc0002b90360000408f7a8000e08037a901e19c802e080009d5e85a08018075c900020084735d0002b08018080046304f3c0800a0818b27000534805082a54c007208038650386c88256080e02d0006548048080569b00bcdc808a08023630ce92881b612ee1401aa080189b001c0880300804b13001698801e,
  0x87dc110000a080184b419000820803ee10231e480380803167025a44801609bc1000320229f400b2183cd80198080048102e5a880740245300006083b6c0048080b327000214808a09a9c000166a9f5c000614509800860c9eb5d00000480160801271004d70801216b7a4006c08001b700954c80800ed12400b80800047080006b13670500320802b2707100081b405974803b60858c40036080416b0007c080a008021950baa80801a081c6d5000364804c08065210039fc805a08055c900060080789dd3d001be07af6c000a42a6800002080406d014504801c08b9d400540e9d6c0032084389500053880be0802c87000dec80060800da300c5d08008a9ce2000960801feb01bc6480284850f4003e104cf8001c08002810811b0800c0800e4b148f98807a05a75400ac0800e57002874815203dad807f80866f4d000038802a0994840010,
  0x17138c0022080080f0070b0824c40f03800440805a4d02dad0800a0c699c000c2235e400320e4d400012080475d00462480040803ec5000eac80240801c1300dadc803602376000aa080015b016324805a0809f770003388118184e7803bc08003d1d7071080240800a7b006098804008ef75b0000488056176f8c00880801a3519259480322a96f8000c080068374be70804e164c8400166d9488000608031a90687b4804a3d4ff8001204bf64002210db20004a08006c500349c808412ca6400820800191013ec0819a08010bb05486c8172081fb3d0000788018494f88004e081fcc01c4044dbc0042080224b04c130801802d9e0004e240f5c000a08003591c37d0800608009550964a4843a0800f170136f08004080090715f5588072083ba1300015c802a2d4fb0004a0802beb00efb4800a1f7898003808014e70559888036080e35700014c8006,
  0x8021a103bf90806a0800ac10130d480b40816d7500168c804808000670387fc80e0080e545005d1480580811baf00156c800228585000180c19c000420aeafc001e01d500003a44355c014008000a30d5e748442088d51b0000488062080254f00aa8c80040803cd100375c801a080042d098a5880340815f67000360803208003b900b1c4814a0f4bb8003008001af0800269043a0902ee080289f002cec805403b35400361a2ce80010036dc8005408005f3004170801a22f634004c08075a1005604800c0800b15002e44801e0ba8d0002408000b305eab88054080116f00390080201000049056840800418b328001808002ab011c28800608002e3682adc80069bc250000608006fb00623480a8080b9dd003b34801e0800517c747488024088588300015080c808770003e209ef7c0140206c0c0052083b08f000348801408007450205d0803659b18c008a3eff50012a50d0840134,
  0x82acad0008a880fc08066f500d240801c20710800d808967130000d8805408058c7021e70803e08011271d35648064080729500401480080800977002974800a1f8a980020826dc8001c08000590800083471b110006843984002002470c000a083c70000c7865280024080040704797080540b45e80002262784019808001a5012454801c01f19402580800a9908ea1c81625c71f8002607d4f4003c08716401680803dcf0006ac80583872dc01ca04c19000c408465e30001f8801a03f05c002862ab4c001e1325b8001408012bf003ac080165a28bc0032,
]

theorem S0 : RSFrame.seg 52999649000000 52999649997152 0x410400000110500114000114100000414410014410104104000000110004010414504041554504115054515500411414410155455105545010410510104451054505111554415550455554500451555551551415515414555551505555455451554555515454555555515555551555555555555555555555555555551455555555555555555555555555555555551555555554555555555555455555455555555555555555555555555555555555555555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555551555555555555554551555555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999648991808 0x0 D0 7629 = true := by decide +kernel

theorem F : RSFrame.finOK 52999649000000 52999650000000 52999649997152 0x410400000110500114000114100000414410014410104104000000110004010414504041554504115054515500411414410155455105545010410510104451054505111554415550455554500451555551551415515414555551505555455451554555515454555555515555551555555555555555555555555555551455555555555555555555555555555555551555555554555555555555455555455555555555555555555555555555555555555555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555551555555555555554551555555555555551555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999649 * 1000000 ≤ n → n < 52999650 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999649000000 52999648991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999649 <= b) (hhi : b < 52999650) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999649 52999650 RSData.cov b hb hlo hhi
