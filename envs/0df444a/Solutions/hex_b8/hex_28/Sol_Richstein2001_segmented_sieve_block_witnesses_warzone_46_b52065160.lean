-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065160
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:44.677512+00:00
-- url     : https://prove2.me/submissions/13763d20-8fbf-4b46-bd13-70f008d47896

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065160. Every even n in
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
  0x2e56800040c6c90000808127630007008076080f28100218480628848f0000636c37c0058030e04019249f3b0000608025b100111c808008000fb75023c801608003df0eba28808c01b9e00012096e440036080022321b590809c1489480046080259d002acc8032082496500014880ae082883b00005c863c11952400dc0802a650017f48018080a00d001d1c80020800449023a0880640bdd20001e080060708007730032f500420803b030005a0806e03f2b400581bd3ec003e03db58000a080872b0003848002b74700005273524c0008080007f04fea4805872b8d4006c4ae3440048b51cc4003c080069d015cfc80a820de34004221be68000e1feebc0010084b8f50000fc802608002932877a080e40269f8005a081413d00080c807c31584c000e0801367004090808410000252e76d880040802bcd03e04080500800f951762a09614,
  0xd77cf8002a0800c2f2f820480606cac3c001c08018fd0018548042080509f015288802c080191b127420800a232bb4007438cb54018a08009d99fd83080c0080023302ed10805c4837e800b208060e90010a4831e0861141000048807419f9d0002e080040700945c808c08001f31f64a480e40800b57005764800c0811a1300157c801608000950181b0802077d050006c08003c734cc48802a144e74002201cfe00032080075502e924801608f250002601acbc000a027c30002029f9f0008e08000c108002a5021385009e08e929d00002880fc0812b87000c20800c0809f050017688060080dbb9003db8801e3a7bcc00280dfee4016a080049d27a4c880ee080681700288c804820ee6c004814c9dc0006167a600026553fcc0042080018508008f900973100e406cbc802e6077964008c0807b9b002854806c08b93b7000034801c930e04019e0803f5f0003a881a0,
  0x2c4ad4004e08002a1103bd8800e08000ad0800647029525001e22a0c000d208001fd40948c802a2102a8001e08001150aeadc80b20817b4f0005b880f00801c55002208803c0800ce318d7d08032080041b02d5d48042059de8002a080969d00058c800c13282c00f60ac550028213784c00dc0d893c00120810f510002708050d118f000180525e00010080073702f640801e0800287080031d00633d0038080079f00929c8060080e749001c0c847409c43c000408002f90d3c8c8060080107909cc0c8008080025900a02480249bb36c001cb3a30c00420808eff00021080020800e7d00319c800408026cb014ed4801e0800a7b00235880600800043080055d04e4f9007208004fd030f548006081e1ab000258801223acb4001855d70c00240fa7f400f608000fb1207b08078207a200104092d4c500003880ae1a92640022404118007eb39d8400fc0800af10022ec803c0801d230b04b48002,
  0xbe89c000c0800665003da4800208005811709f0800a08002f902a69c80663f42f00012080ab710017c480320455f8001c2e8330003c02c26800d40800d2b738dd0812c0804165027548802e08004070134c4803e080049d004060800406ca38002408006d30aacd0800e080867d000664804ea493d800a8080179509e548800c080968f000430805a399cf4046c080017f1ca1fc80a440af3c002206913800201abc18007c8b2ba0004264014c002c0800e71003364805e0458280030080007f120b88802c0a3ff00078077d20010c039d98004e0802a55000e4c800e08dddcd00001080101ca430000e0805ced0004dc801e0800049124358801c6060600030169e00013e044544000250ac8001800800907001e808006267b54002a0a4e60008a08007f70326a480180e140c00be081197500012082a6080074b0026c48030,
  0x6aaa8010c08000b3080061f034aa100ce08058a900ebcc800453e37400060800269006b70803c04d0e8004807be5800480805f95000498806c08001e704a100801e447f3c000e08015f7005378804608003b30bf88c80120bd5b8000899f868001c0808df7001d708002080341b0019dc80160806265020e808044080336b00ce68803008008830903888250080013d045ee880e40800199764910839001f59000363558fc0008040a3c004e080440b001b08800408053b90056d0805a080468d00171c80f00a5594004208004cd514668802a08008c30100ec809608884800c6075abc003201b4180078080043fb0637880a80800a4900225880060800551004a84800a08015b5081c78800e74bbf40024039fec0030080247d00092c8028080356f00078c809e1a6fa8005a082801300080c80e4080151f1e068c8136080c99d004b90805008003fb0b97b082407f1950010814126002da,
  0x80092500b20880d80800f31013c68801811950800c603021c007a083f7a9000388805e080368b0131c4800e0800943085730800a04a634006c08005c94c3efc800808024f7005eac80cc0800259075304800c08488d10000bc80120800989017ce0803c158668000619a624001eaed52000d237b0ec00b406eee400de0803d7b000fc882380802fc3024288800e08019cf000cec80c0080467f02611c81da0800a57071eb880f4080016f1bb4f08032081b4d900020c8046ab9fc000080803f37000cd0805e080d1ff0003e4801208020690006f0801a21b11c0022080023901a98880240800373080065300add100fc6687a800b4a85250002ca5f9f80064259d70002408000712442a8806608322690002c4803008029a10883ec81100392bc041a0800b2d00f51881860800ab501b8e4805a043ce800a20805cbf0009f480a8080100f06080c804829a60400040a3d1c0024051a44006e,
  0x42530c003a08000c18dc750800208006230c596c801e0a1cc4700001080f61fbaf40054081188d00016c801c02edc40012381fc0003801f61000280801eef0ce7008012080152b10955480e6088e7e90000d08010b1dbf000200800515009470805a08001fd0146cc802208934fd000018804e08000e508001510159550038043cdc05a408388fd00060c808cd5bc5c018c0728740016041a7800200d5758001e092a1401b008004fd00739c80460986a00006080061f00288c803c0963fc001411ea2c00120809991008b708022087ea5b00006c801a08063b30243f8802a080109d067f84800a08020650011d08018065dc00032080363b00077c800a080020b0b9c888006263b44001e04ec000026025e64000609bbe8004e080438b03db4c804c79d94c0162080775f00033080e411bae8003208058a30095ec80280493a401bc0800ceb02edac832a,
  0xa292a800cc08001a501ba00806408000c1097db8815c08005bf2cf88080da123e2403e40537ac0090021b6c00d80985f40012080ace70020f0804662457c000ccc617400300802a4f02031c801208001010244c880c8ce2fe8000c08028db00e3c080580800c41012930808ad2096c00b608001cd27a01081c208111b300058c800411ff64001e082a84500010880083f18c8004c0ed2a0000e080ae490016fc80d208006650846e0802808011470135908024cfbbf8004808005d10108d88026080ada1000b8c805208024bb00dbd8800e2488c4009a53353800060802f45006714807e080830b013830801208225c50001d480844102bc004e1bb62800320a0cfc01c607f608003c080061121e6408050080563f0057a0802a8b4d8c06bebb77900020052e500052051804001a03ddd800122ad784000a0800029121680800e,
  0x8c2a000420802267002234801e0881200076080016708001e70817bd00d2785e500098081fee3000560802808006490f4890804a0981040042080161b003608801872c308001e03f17c006a08001cf018888804461bdd000dc72c2580050063d280048696a48008a01d0d4002e080064dad55a880600801ec700f64880080231c8004e050c4400ee08003b92e1b5081e202c18c0040080ba2b001164806008000a70d085480127fa0880024080003d080096b03eca1005008030370007c0801c0907d89000048815c080009509abf0822e0800655004adc820408048190008dc81800a3b59b00000c800c080b91500102c802608007db045a18803664bd1c001e0803fad0025a08034051d68000e0800f6700120480061dd6b000240812c95002eb8804808001b719dcf8800608002ef01e8ec806a080075500aea880c8d39a1801120800d01006084807a03b290000c2fd6980060,
  0x66e0d400ac08000c108009710144850038952dec004601be40001e080018d153d44800208060df01b38080061026dc00240900ea700002c8024080079f0a047480945761d4003e080be1500014080121d1bfc0054027b2c008e081605500022880ae0807957000b4c807401d94401480886f8900006c81e20836f8f0004c08040057b400164080136703d28882f8050418004e0800883003c6c807474c4f400c0080095901258480663b6d6800a6036e4c0036080055702b8008014568d1800940801b41000870807808004090bacc0803226807c00e4679dcc007c34e60c008a52fb480014080009d18b960809a10380c005a0807b3500832880bc0800a49065200804266745400604e252400040800fd900d98c802008041c000a0a19a0000c0800aa9001b4880440ee840009408095cf001488812c08991c30000c083720800329072b64809e,
  0x731f4004a054770001c08b75b30000a8803812ad38002a0800c6150b9dc800c1a34dc006a0800047080014b099f19003e08c429b000014803a080132d1528088042c296ac005001ac3c00a608002d700ca088054080127300306080e031b620001e081391900063480a608006fb1c303880ea797cac00ce0800455007798800a08047ed00150c808608026ef01d2288156080672700079482827a58f80258235718002a388534007c0c0ffc0006080010d0197108006080153d00873c800c60854400020800683002608803a100002b9b7a8c8074080644f0003f4801608000f10f8ca0802c08158c3001f4880365bf03c0016080143b0078f0803c082dabd00007880fc1b6180006208014e700295480be08021c70030c081bc080855d00b718808c0c0f700058080017f0279008156c70a1c00ea080815f014b80803801fab000d80ba9a003343402d800ea4b8cf40008,
  0x8001670800185100c2900d00266b801880802635007b0882040ff6e002d44437a8015008036310413e880b4080bf710011d080122f757c001a0800c9106d5f8804008601ed000108803e02bcb40030080121f1c4a4c807008184fd0023dc8048080934300219c804209b74ff000018808694ca5c002a23bb38001e055ffc000608185f50006e08016080028300d2e480120801159019f508008090faa100004080240876e910000b8804e0ae88c0376080174121a53080389e2400006a082a02f000ce4805c030ba4011e081cac3000198803832e8b8002401ec80001e02434c01ae01b378003603e28c000e068f20003c08043ed03f848801608038e10309e481400800a851e715c80ea0d45880120034ad800583126a8000e4519e4001c038bd400240b02a4008408002570ce0f4803608044c90051d8808c01a29004ae080d24700011480a8,
  0x832dd10006cc802a08001fd25cf5081a408ec87f00004880740802ea30015a0816e0800fb301b46481a20800ae55403c080ba08000c508f9dc804a2dd988003a09702c000c08006471af9c480085e7f5400ae04ad40001e0800b9900394c80900800c0b0afdcc800682721800280f709800120801f4b005ebc80a80802cef04412480020809f770003b080060808d01000f2c80fa02949002c60855b0700007482dc079c34000a0806f79016698800e5e0f5400280800199056d3c8030729f540030080727f009984807a929c4801d408001610ce1d0807608001c101b90c805408005e7bcd2c4801203dba80012067fa4007808ea683000024800608004a92e636880300800e5700efe880060800827af8b348018080083f02157c80380346dc000c08019ed00571c809608495af0000c88040080416b000738800e023e54002e0e58f0008a086689f000084802608019150cf850800c0819cff0000b880c0,
  0x1000049693ef0812604a2ac01561d135801b40c3ff000801cd3f0007c080021d00a5a88042080c92f0058ec80c2080413f02ff9080060808411002a74813608005cf5b51c880240800061031f5080421ebe8c0014080014b04494480169a8bb8007a08795c006ad213b00020082ed9b00059080343c7ae8001e030c0c0036ae82e000601000071074460815e0811abf000d4c81f808006f1018c9480460335e800d4080343700dac084cc6e7348009608177df000f0c8020080289702263c8004080088392a12c801e0d2948000e08008bf001aec80103cebec008006eb24004e039260003603e2e40006080132701880880180264b8001e0461e4002e1ed7a0005a080074b039abc800e274130004c0800853048198808a08001cd00ba84801e0be7e80072079f8c00240800cfb019dc4806808aaf93000034835e04eff00006,
  0x8002c501e6cc803c1aef8c003e0800359014458800608004d51c76b4805288beb8002c080cd5700202080105b9140000e08116bf000fa480120800049080022d053601000608002ef014ccc801eadcf180078075c680028062bf8003208000c16709248066080006508001cf17e0a9004e3903a400041723a40050630c3400160800089063f7880323fe6bc021a02f4c00756080008908004c1049b2500084af194001e080006708001014867d9000c08004fd00929080760803b03000c5480060568f80014087490002208018c700b9f4802a5d2898000208042230016b4803a080110541a000800208004cf0057a4800cadf5e4001e0802afb0146a8806008002ab13c4c8805e08048f700557481dc0800b6f001f7c8064028adc0002080240b003758806c01e230003009cd70004006ebb0000208012b90235848006080008b08000a70c6021003a085af850000848032361fd8004c14535002c0,
  0x1faa00006da8c5c0018080011b113814801201c500005c4d5438008808046cf002b98805c5e25800820080164f0015c08002080014b18f5cc801e080b9ef000200806c0942580016cde084000815e524004c15735c001a091a1c90000208022062874001484e8cc00420804d3301d5308010080006d40443080ea0807aed0037a4803258fe6800360803d910060448004080055701035c8024084294f000054801e05d960002a08005b3011274806e080010708001eb0424f1001803968000300805aa3003760802a08038dd000af4802417a584003a056190008ca10d28001632b464005c09c15b100001c800c082efaf0004648004080a81d00060c806e4d4b7800062522bc0004080e43b0070d4803808135f5001574809608004070122d8804c080047f0031b0804e0800a6f7cffd4807e2fd13806a80627180218024c2800280802ea506aa888006,
  0x36c60004e080166d003e6480200e01a4000a24abf00096084ae9f00026480082935540006441698005404dc00000669714400221b7f500030080006108001850bc25100180619200026085d8cb00002c803c08057c502869c80464b9f9000bc08017cb150068803c0819de10000a080284b4a10000e080020b0c8edc80a8419e24007008000ef03d614802601d2e80096da1a6401200826a7900060483f6019ea00420091460000402ae88001e0803a5b07077c800808007d300745c804c01acf4000c08026530007bc802a0801b5502614880420802bfd00462c80142cc1a4002a08065ff0123b8808e0800b6f37773c80121fe258003c01df10000c6e875800020802a1d042c7c8054080130d0091cc8004488a54000c07f464001e047fd000b4081b9a7000228801a34581400229463500018080169f000ba08060,
  0x804787006798800206206c002808021e50131c48014083f8e90005ec802a08114890007b88058080020b03ea188030cbda68002a029d84000c080004f04a3348030080146b00b0ac80082e1ef400520801f9d00df38803c14fdf0000608400f300006c8090080738d00278480a80800f1729601c80e003c34c02eeb4668804fe02dc7c003407acdc0008151fb4000a0811221003870806604ed4400240802d1d0015cc805a080008b0f46c8802c0ab7100028080080503d440803008003050059a0804858a0d0001e08000f11e55bc8006080033514a16880080c5848001e080214102bd848088080170f0648e4807408027b900abf480124ff720002205a3b4002408001eb362f34808c080739f015d0c802e080009707ffe080420dc88400620ce908007c85f6e0019208047170012b4805608012fd0beaf080700808041006ed080380e4f4005a40821bcf000138800c,
  0x3ee8ac00160800b6f01e5a080c008219bb000ba080240801d9f00826881fa080014b017c5480f60a69780118088608020601d20c0010080016f01b66c829005161c000c081624900061c802408337eb0003a48028046b6c003e081e24100073080ca080959f000a5c800c0306b401320802ae30021c0800e028fac001001af7c00180876d29000144805a029b20000e080b993002b4c802a3babf0007c08214a90005e8802c332da0035808206fb0000908042173b44000c16b63c000208256310004d0802e08003b92d3624803008c5a7300009c80560800eed43ef888148197a48003008004631c0098801e01c584004a080092b69f6588040080254f0f4f0880185970d80008080022d011b48800a29106c001408021b304888c808a08003df07e2d8835408002e70f253081860803607003214804601b198000808f1b8001841e6a80028205c980030,
  0x44fb8001e08094450004a4806608003a101ad60801e0d488c011a08007731316708198080015b2a15c080020801a3f002ccc81c20b68b800d008001f70aedf8808a071eec00c2080065503aa0080120802051000d0c80222e7ce8009c065220002c0801c3d0245a881aa0818c010002e480ea080247f046420825cc934f8009208163430004fc802e4e9be800bc102130003ca97ca8000a36a854009001d34c008c0802da101798c80460801a6b0067e0803234cb7400100804f9100129c8060624f54004e08005e700360081fe26bbfc008c287bdc0094080c613002724800254f34000ca23e35c02c6046760015c0801c090078888006aac924002e080b9e7000180804e0226bc008a0801145038a90806204b0bc00420dd998003a080013d107f4c80500636f40012065090005e08013eb03e94c80802f5b1c0024,
  0x80146b01063c806408004eb04878c80d808001cd02aa44824e080044f07f6c080726916ac013c0802ff50007bc80720810e07000180805408130e100283880f00830e890000a8822208005570164ac8074080017b00b55480780267140004074cc400120800649002eb080425db964007a08010c10e8c8880be08004cf003354806204ff280018d12168000c08006119238f0801808049e1000980801ea57fc40138083928900017c85769326480004121aa0002a0802e3f001d64800e08003b93721f0804c080019102bf68801801e2b8000e08044f9009724800c0804337010e1c803a080059f0063008030080004931ea20800c08008bd26e9c8807a08039fb03ac34800a080195b069480802401a928004a0807ef101743480600800de50106e480e405370401ce080011502378080280800329440250800c080137b015e58801203717c000c0800bb700a854801a3affd8002808083dd0004f880720313ec0006,
  0x8011c3006040804608497390001a480aa1c66a0004602c2a4008a08007452e68c080144ae7a8002a080055103131c802a080808f001c908190200f100012902e1400480fc6b400bc0fe63c00280800773007bfc80ae080033d29e3388062024214009c1cfe74008e485b2000bc08001f300fb0880220c1464004802241c00088a1a440012080033b022f608028080004908001750e23b1001208001990396b4805408012cd00240c810e01c06801a408000df08000e907e121018e0ec89c024c080d181002a1480460803c4300042080de02e734006e08001e7081e48807c230a30009e98455c00109159e4004a0800dfd0e60e08042b437e4008286b9c80006080017f00e004802c657e24002a12a5200030080051501ee808096080ac3700014c806acfd680002604565c00b208418c70004b080a80e028000380809cc1006a10801e,
  0x276900026048d3c008a089e443000070802eac2e4c011404d01c042608825cb0000608258080006b0bedd081b80c3880000a0800f4d0e34248032088738002808000c506304880140807f630013708006080b9cb00068c8028027b940002080040f06b35080040800fad378a0880320734d4015020a92c001c0801565117804802a080023bce79a88044053d50002408013af0b89b88058100001d25c2d8803c0c6ae00006080204701b3fc8006080a349002c28806206a3b4002a01d890004c83ad38002c68818000a00249c001b6d3430400ec080049d01ba3481ce0800af3087e608004080102131cd288080079778001c080013700b5e080d235e1340012114588005608078850019cc824c081178b0029bc817499898400407010f4000c35ce7400082c65ac002e08005150258488006080024b072e34801e08154b70001e08050,
  0x200c9000240800aab01a06880164566fc006c01ad9c003e5ed188015088ad5802820813b6d0031c4803408024af015abc8024082ca91000234805a04f260033e083e1b500040c8124080556300648c813807961400c8022244002e080056525bb408042082709b000e048044080215b0033348024080013d080017b07412d0022233b980026081ccd900008c805801f83c0006cba960007802ca300032080013774ac64801e13b310006008026810016d0832e115d1c004a0822b670005e0803608076b5003ab4800a08001cf02ee60806608001af00c36c80500800b57012de481360821c0b0000a8807eb24f1c02100246840020080056508005ab003a85001e58327000d2080125f06da74800a084c7a1000078802c08001850105a0803c0802353027fb8803608002f501eb3c800c169504001817bb1c004e01c2b80028080228701bb2880320bc79490000048006d330a80004,
  0x801837000a088014075e20001008003df00420080187d1ed000020804d8d0006f48084080682d002bcc811e01f2a800fe03a324001e2ac530004208003b900d27c80880801b6518ec0480140805b01000694803a1059600020080076d10c6a0801881ee70001603edb4000e07f618006c9aead001980f64a000780800b29009010802a1db99400160810445000150806e082b4c009a08018c1000a20801e08016cf062a9c8006387d980014080161300f07080280828793000060801208000950800295030f3d008c080010d185dc480b20801231004380835608010693eebdc80a816fb7c02e6072a08001e08000c11ae734800601fd10002a03c1d40006cbdab000200800e27008110801c443cb8012c0375c000f2ca4fa400be3e9d60003e080064d0023cc802408561c00181fa23c00300818215000adc80220801ab90176e8808c,
  0x42908c040608019310b1a0881261d772c00d2b7a0f8001a0e93cc001c025104006e08002a10098b0805e0a9a7ff00000c801408026b300655c804808470e30000d4801004ab8c00140837f250005b4811a025ae000060802a970043c48018083243b00097c801080f0940006080043f6e3e98804a080010f0fbfe4802a0cd370005e298bcc000e0bf84800340802309000a50813408017bf01a3088394167ac0033e697514002408000bf071d04808403309400d0080097702bc8c801e5ee4f8001e080e08f003ad48030ab5664000e0800eed0053e0803008000f108001a3038901005208057e50258cc803004c6bc006e08026290024e08028091d7000082857c0009c08006f10aa6088022080dae900363c801e08009ef04a7a880200800409b4ae8880d20809da500058c805808013df00897c811a08003594077c08212066c74047e082b4e70001e0804e08059ed02769c801e,
  0x801537209ca880c4085012b00018080c0d7be0001860801e2b000a8c800e0803455006da8807c08005db0091e080720299940152c271a8007c1396e000e60808cb1003244801e0826ac70002988006022a9c00040833a2b00009c801a080001108000955c887100360829ff50003a4800608030fd0470188034080b43500015080de080079f010e9c803808022e10037dc813808004bd019fcc851420f9ac005608049ab011740800a0804723004464805408049e100036c8008080cb99003584804e089c48b000038800c6285400004053e68003ca139400030080059514bce080140801949005cd880a208000ad08004c702ae5d00101a6f94008a0b2a4000ec08002412912f8812008006fb00240880280800be900c768806c9fdf8000020801d7101738c801c080614b0232bc8054080ba1700039c8074080093500a654809408394e100018c803c1f6dc400240800c0b005acc803808e724001208002d7189c3880c002c7b800d2,
  0x54fd8002a2d4764003008008ef00f3fc804e080024b313ae880360c414c007a02e0a800e40822ecd000ca0816608003d700b7fc804e02ef380002080052f0052948058080014b03255c801e08025b1026028800c0800043080006d03ac510026080095f004d54800a083eb8700009080426e0ed401946614d401905a0b34004a08030cb0028d0801008001af080026900e911008c32d47800106e75b8006c089ac000c80e7dd0008203b96400c808001df017974803a1daee801f408002dd395440822008006fb002b80802c080368b003028802a311b7c002211ff1000440801231006538801608005170482dc80680ca78c00460800199014880806607b69c00260d1d68000a9dd78400064afc5800060802e0d0092f4801218b59800200811c1d00039880b41cacf0002a08003d7022ab480640800335011b8c81ce0800511004ae8828419a5d00054,
  0x8002870ad91c801e081c1ef0009d880360800377067164806e080019101dc308072218f440036b6ffe000a00805c75002a60807a08003a9006de48100080045d08004a300650500d4080bc77001894805229e560003604dfdc002a08002950b8920800206de2c00240e3e640082b0a8d0000e09d7e403000800a9f137d7480ae08003fb004378821c53cae000640ce98800a83bc1d8001408132970021e0800a08012d100699c8008080726700026c801c6a313400180972cc0030080453101809c8048683b74004208005cb006a20809059c88000ce0c938f7000004802a034d50007608259c00ce0877c17000058808a060a34001e0802b970005a880280800d690042a8802608128bf003a0c8028080009708005bf036f2500fc78a4f4003008006f70fcbac803c080018d7f8384806e0807e470029e0827626ab24020a4c61600174080078dd40438800651a2ac000a,
  0x801e89008964803c288c5401e2084a94500043082ac46407800663c6b440090128aac005e01a5500002675d54003c080b999003214809409291c00060801609084d208012083d4bf00006c801e08000dfb7e100800808000f1080030506f951002212d794000608008273c79e080360822f5d0000cc801a8e7600007610422c0380027f7c0006080094d006bf88016080020900e6f4802a040b48010a4cb2ec008251ba3000020802b5500d72c801c0800427054bdc801e05656800120800293080061f00ecdd00020823cfb001130801618c5ac00660801af3002898820c0397400064083a351000318802c2253a0001c0800d21031d5880a8080014b1093f88038080008908005170620390012a3c14401cc0802a8b00165c80380aecbc00360806db70073108066080d5650019ac81a401d11c03be0800fd121d980801e02f1e4002a080007f08000a7081271006208000610845cc801c,
  0x80025f323d548032206750003c0800bfb0263688084080004308002ab219cd1005295b6bc01140800509039ef4803c0800eb70fa71c806c081a9950000fc80366e2c98021208595402aa08586e5000270803608008050ec754803e08006d3007f5880167e6c6c009801abcc00b2080017500bf58808408001b708001f304cce1001808000592c307080501909f0009c080034700f9f8802e0813fbd001c5c80620801003007c48800a080092f00252c80ba5b7cd00086082af770000bc80ca4ac130003c084947500016880120804d5100234c80680801e4d00bbfc80886fbd2400020801307000f5080467aab3400027fc7c0000c887858007c080fb0f0001b0805a08004d500ae8480060b0fd001340808785000aa88016082be6500008480b40804d5900ec34823009049c014a98ab8000ea078fbc0052080018d03e32880540800c11008fa08018259890002aa6abbc0030080087101e3248018,
  0x4edd80046080348b0020f480540839907000234802415377400200802fc3003fd4800c08005510a340c80c0299954001c4ffadc00320802335001448801c080385706dbf0803c0811d4d00052880080800d8b044b5880700800493051978850a0849d6b0000b482fa2b1ee0001a05a3f400900800af10b18248060080029300608c80164435e0019e0808c6f008634809014d3e4001a0815719000350801c3182b800080806415016aa8800408001910aa4c0801a568f9c002a07dcc8006008015412232e8804c08004070580e0803801c7f000185e1ec0005808010fd08457081220380740498081394f00014c811a080008b02d988809608001df306fec80580574d4001e08003470526b0802a7afbd4000808065a100dc948006080387d00dc60801e1f83f40028034b6c002408076df0013ec8050c18a04003c08003ad00d69c805e07ebe800180801aad008238802a,
  0x80912700b06c80060803a2700050080520a6e54001aa58c98001808044c90005f8801008026c305d108800c08000893a41c080660af16400f8080856d000cbc81722b3fe002f008040b1000c4082bc080066517008880740802e330060a08028043110002c137df8006a1b16a4005c082da7b000b5480126c90880016c72b94000208dd58001c2d1c2000441a8258000c080083f0089808012080268100430480be08000430779a080361d1b94004e080064d0026e8802618a84c00d60800577017be082d224c5cc00f4b05d7c030e26aef8007c080201b00084080600ade8000140733e800760a7ec3300000c805c0800cb900dc3c800c0dbfdc0052081fb31000768801a01ae640018081db57000b24806a59a240000208001c1080044900a1b500a84b9a2400161cfa400102080263f0096b480205cf714001c05a2940026,
  0x800eb9072844800a08000e30a7b20802a021504001a0808119000308808e0b9d0c00de13ab80009c902268007a110e04008a080094d005cc081f00817849000660801808016550ffe70807408000b30570e881a2047cf40084080181d000bac8074080a3010003d480041d37540030365dfc007e08004bd39c210804a080958f00df3c801216839801f65b4dcc019208007093ef9e88014080240500274081300801d4b013da0808c03cda800220800115020604800808008db04996c803c68fb3c0040080bef3003bf480080c656c004e080016f9a84908048080fbc5004e4080880450300126d3a7b401fa2397d000280cf720001e0820c8f00059480141fa654000608000f108b2d0804c02e518006e1cc384047e08009f7012fc080a4080157d000d588144138cd0000a034d34000608adae5000090801a08016070371a4800a574ab800fe,
  0x219174000c08070910014c4801a0803001008fc0800a080319f00cd8c804823d21c009c08006b9ce0904800e1b74c8024603f81402863dd3d00066324ffc00662aed78000802d598000c1eeff000120805551009a3c80520806c6500e7a880262a5f3c00340449f4013eadf5f800380800f6b096e188048080bc6f002d2880d00263e800020800083080058f026d7d004001a97c00aed20e28000e0800773016004801e080045d0039e0802a036c64009aac53d8008c0800c41001300800a0aed14000c080076d0ba84c80a806294c004808e177900003c825a0964c001ba080018508002dd00b995024c023e5c002001e9040004c3810c00020c98380016080025100a704807a688c18003c13d1b000a008006a310f41080060800955013d1c80f2c9cc20004208031c703ef5c809c080193300dfe481d4080895700dba480e4,
  0x33e20001608006a30083f48048080154327258c800623bc68003808004fd6e50b88028080020900abd880ae0991baf00000c804801eec400a221dde8005c081f8ef0013f08076a30cec008c0811de5001024802e0801813003b708054281d780012080007f08001cf03d98d009009f2ac000e08233a10005a8804c0b1b100042148ee4002a0800e4b0331c88056080163900a5ec80520800199016d28803c080153d001950803608000490ffffc803001c74c001405f54c03040800119080025f03a6d50060532f8c00805f8d9c00700a2864001e0800c610117d8801808003f1345df880387ce54800640800b3f4fe750808a30bfdc00b608000b508000ef083db1015c0800ae71cd2d880180803be102c198801605f034002cbd54f400a6080138b02755880a8726a6800302171b8003061b588005408214c90008a080240800b6f0c54488020041ac800ea02af8c001c,
  0x846f7500003c802c1c6954003a080277f00b26880203447b80042054a2400121d59f000340800869007e18801e0801ca500218480080277640016081a42b000e10803656442c00da4c98b000c4a406e8001a0800d016bf5c4823acf47e0016202a91c01ae0800301089dc081b8064f70005a6cfd9c00160800b03a65090800c080163d013248800801e4d800a207a35c004c0803cf1000aa4800c36540c001e01c908015c908be00072096031300000c803e01f780004209a7cc00a201a3c80034080dbb9002d30801e12dfec0024069a140018080048b28461c80e008c504100003481a40819d290003f4802e08002830156d88032080066500820c822208001193b123081f8080701f006820806017a3e000640800097384168803608f2a73000024807e08001cd04e930803c391ae8004e0e31b400b0081187f00089c80ae,
  0x1f88e00024080010f074558802e08033cb0024cc80844b91740096176c8800b61393fc0042080cf550002a88054080325d021310806408000e3495eb880e008000b31a2ec8804c08009e309e55083c0136e30029008077d5001bd08018375ac000b8080010100f030808c080891100b6388088ab02b800140800bcb0cb68080580c4b9000b08c9a700042d903e40054083496700005c80220802da101fb008002081f3fd0001b480d003f18c001a0803a1f000b988022c1b0fc0050080592100029c80160803af3064e18801208000c1bacdec8048028ee4001208006c5004a40812208022b7081634804e08033c1000be080a008004c70067208044520988003408007cf052cb080c022d61000920469ac0162080017b021d88801c08008dd0a6770802a080115f00225c80ec21d90403cc0ec464017e08023630012308024080463d000b58800260683c002208004190087c0807e,
  0x6c465401b00b562400400806f7900081c80240801c1900ca2c802410359c003008001cd01167c8054080032b1310ac80da080d96d00138880780801ff30e4ef883c40853e4f000060810e4b40d4003c0699cc00743a3cac003451d0440060049d34000c0802681001a04809e0801253000c88802248e88c004e080008308000a7045b2900260802a8901177c80040800dab00b55c8024083c3b3000444806e080008b0efd10800c17dab8001801a188002e08022a301901480200801efd0d27548076080010112b1008096080044500909c803208006a3003e30801c02e128002446fcb0004208000b3143b7481b8080541100044c82dc01f8a40256058db800a80800d0f25b7f8803e084f2cd00015480720805fb301c348810c081516d001830801a080025f1fe83c804808049e100049c800a82fc0800721c2d2c004455da6400be0d9470000c9583f800081e9dd80024,
  0x87d3330000248008080421f01b1ac805808015410264848092080004908002390372c90064080008b080014b07a4610006080015108002e700ec05004e029b980056502394000a08039bb000e58803006c5880042080083f058fa480840caddc00f00d1c0400a42da3dc000a511890001401b42800180806d7b0008f8804c0bb920004e08012df00bab4801ad6fc7000040ab85800380e5a7800600486b803e40800be9663370808a0804531008bac8010040a1c00180f6e0400060dffe000183c39f00018080003b080016f13e1810026034c24051c08005cf45faf48144ad233c000a1255e000120803cd101cd04802a67daa8001a338e3c0022080022d13e0f080020805d6d0083fc80401d643c002a0801c8d02bae8803646842c00080800e174befa480160800cf71266908042673b6c00301fe63c0024080062ba6af1c803c080016f01b4bc8044,
  0x902785000034816c0801183010df4805008003fb0a982c803429538c007208068030006c08032400a8400702121cc00180802d6100051c81b201a7c8025e12d564011208039dd0013088042084f76f00006c809c0800751003f0c808a02ae28007401ce70002e080012506660c804817d2040026080f0710006b8804808004090036b8806c33ca70002a10394c00528510e8010a080e401000c448070234774008c65eb1c01729cf07800ce068794002a01fec8003a082ee790007d4805c080368b04e12480340d2e640020080233500135482560922f801200800593005208802608031f700c0f4802e1ed9500036080e9d70003e4803e08005adb04a7880940800151069f608002026cb400de080015d0180a083eabdfd0c00762d57600030080010f6385808044081523300045880340813a8f0002d0804808000111dc70080060545f40054,
  0x421c0005408007e11de88880780800971006a28804e08018e5003124800a1071d800300800e7500a128806e04f53400ca55b3d800140b2700004e0c5df40048082c5f70001048156458908020e03b244010401d56400160800305178ba880140800e090cdeb080160820f050002f4804808008e90c3e64803808006470032148154082b4950000b4804e0800067080013d21d141007e108e64005608251e9000208807808086cf0004d880581a6d48010a1ad19401ae33145800bc0818a430008f0800a0806d3900032480060853edb000030800e075b6c007648d2a800bc080052fb5f1508066062c14011808957cd00003c800e0808d3700e91881200809841005f9883d2082fe550003ac804e07aca8005208018d100279c800c19ba44001a08019fd036ba880281b685800c808401f9000088800c06437000040802fdb002a78803003994800b60202dc00cc,
  0x812d4c000c08003a91038ac8078b5777c00060800dcd0271d0808e2993ac003e080089f1a693880a890152800540291e0005e076f74001407f7d40042b606a8000a080022300c4d4801a0800265024d10800a08005b302ec5c807808016eb01154480e6800660004e54e47c00061934d8001c080018d00fcc080980804643015e3080220b5134002a0803605001518803c08000e304b78080128b1f4c000c0f747c00360801d71000dc880a4129290005408083d700b6688070080253d05c9e8807e0805c47004ca4813e04569002d620876400ea16b7b001e60c21fc027c3a44540044083b54002a08001fd018bf080041eb3280008455a280048356c7800300806ebd000e988006080048b01f174802a4cd03800526a1b440008082ed3b0005b4803a03b82000380739d000041440480014,
  0x800f5b04c8d482440800a31003b1c800c0825fe500054c801437192c002e080003b080023b0b119900a2340d7c00740800985001b3480600800f4f3a5c7c801208006df037958801208004eb00a0dc801c080384100195c8020097504002a022b68001c0800445027600806c0809749004f088014080037100d30080ba11ad3401904a988c015e088b20d0000708060375730002a08001e70ad9548052382968000e0800acf021f94800a01ce780018080f5030003a880da6b5d14008e0801d87001a288024080079d8b1880801a0800685d65e3c82b015009c00f845750400d608010e747e71080ea08000a302e704c02c080562300325c801c04fe8400f019698c00120800fd30b12e8804ada1e74000a0815fe9001740813e035bec003e367d68001008bb6270000a8800e08012530f4db4801c0da82c00507ade24001c080d66100125480480804ee9009a7483c8081813d0000c4800c,
  0x80084100569c80de03608800520801b7f0023c48006da884800180fd4b8007e08005bf0041c480240808baf011ff480269a4d08000a22959c005001c8ec00b408ba39b000034821a21c348011c062060000a55bd14003c08008ad007d4c803208018ad02b1f080ea4271d4000404965c001408021c1021134802ac6aca8000408038e30192908018081254b000360800c02fd18018093292801460800c6d20846c81fc0bf184014c1c0b7c000a08005512b6938800808025f9036ce88006082e30300037c801605e29000680b1340004008006a10171c08032090dac002808240d9000084800608003c711430080860eac64013c05f43c01f2080035501ec1880c808014b7034fd880d20459ec00123802c00030027460006a087d2ff00006c80240800c2500189c800e086841f0000388010082f01b00007880ea08016db0036e481ac,
  0xc31b1400180800e17004544800603677800180808c27000c688016080013908006cd00c60d001208006d30050588068090548009c08007e1014950800a0e0d3c005003868c0106100000b08000894fcef101f86a5c00031a02ecdc01a809fd03500000c812c08005b37ead1c80080809feb00b4648022080ae8b000450809e024574008a0800191946880800c2fc42800700827eef00076880740804f2d0056e08072081e4b70000f480060c87d0003408004d500f048801a0b7c50b000004800c0b7c1400400a182c00240806aa300ad348018080feb3000f6c80182269bc0020080011903a7b4805a080296901a360806602315c003002d8d40066080037300db08808a0800b9301087481900801f390c80648194081452b00090481b608000f102036080c0080017b017560834e44e634002808124450025bc808a20a5a0000c100003b869b38802002dec8006608003df084d04801c1d4c0c0038,
  0x8018d900465080141105a801680800665006e7881f8081e4e5000ea88178081806b00016880cc080064104fc8081fe1a8044015c08007730a67dc8020080092f024244803008031c305cbf48012080946700f2a8804e0f7e140016080023922ac4080361cb804003804540c00780803a150009c480a0a3d16c0084083ea370005c4806e08001d300a250803008002f90482b0800a032b2c001859b68c004a08013673c98d880b8253d8800324bc2cc00121b8e60002a05b9c400580822ced000d5c804a08023950007e8800a8d29c400740801fa5000e2484ba0803b2d001e78804a021314037808010870024c4801e964288005a2b0564000a080009502a810800c2c15880030080325d00a188806c0801273002940803c0800cbb01b3788018145638000e0806ca90046348052080003b0a78c88072080546d005664805604a8a800282dc288006e2198b40054,
  0x61558001e1f6a4400120e379800160816a59000a1480c608004cd025e00802a080021d1247c4804a268fd80036d90d740010162564008c0800ce500dccc804e0800065551788810026a10800e602356c0004097393f00002480240814f4700278480b00804285002ce480a80809b2700202c8024081be110002ec800a051930005407abc800200800b8d00371880044698c00006029c94001a249280000a4a7f54002a39c4f8006609618c00bcb45c0c013c0881113000054811c08000e30b728485f20806d31002f40801808002511c3470802408005990a3a8880061cff5c0026322150007c15f588012003919800020803e5704f3fc801217c2d0000a22ba8c003c020ae400300802267017934802a080007f022290800202212c002e034050002019163000121e47d400542f1cec003a,
  0xa293f100000c807808004a3231264802608000d3d84568802a08d9d6f00001c8030ac07fc0034080064708006790026dd0050081295b00095c802e080028100cf30802c080240b002fd8804205486c01181abe54022eb208d8001a2ad48c004c070bfc00481ec384000c01ee1c000e031ec8002e0816897000e948008080fe63001f6480b43b777c0016080058f706f3885b40806fb50009d080060806053000ba48028044994003008000bf08001991a4ffd004a08367f3000160801c09ae4800140802363006400809a0877efd00002480fe0a01ab5000010800c0735c800040762900006375b040098081de670000a480a8469b640004083c737000054800608018c1006630804e0819cdb0002f480d808002e38d33848008421a9c001c080074b0f97a480264246f00054026ed8004c080003b0a4fd08098080925700a640801c08004b1426438808464ed80059a0c5b14001a,
  0x8014e3006ff080482ffd00013abc079400cc0901f4005a08277eb000d40802208034ff007df4809c08035e701e5f4801e080927d004338800e06fc940010080119b0612848036035d60000807d0f0002a0c593c001c027dbc01560800641482c28800c080017b0925808090155fa0001a0801565107c6c8060194a7400048bd85c047408003cb009774834208016db029aa881100806f4d007eb8804ecef9e4005e05c88000200800dbd00b74080180802a83073a3080ae0871cab0000ec807e18923800040204f0009c0803b9f0006a8801e07d7cc0002087fc80036080680300040c804c08058f10022ec80d20fbc70001401d128002a0a1074001e0247d800a8080026b181348809a087bbed000054803008159950001d48008281504048611df6801900596b801860ab6eb300000c800c080014b020184800e26b598000a,
  0x803cf105416880321e9224001c08024bb0e955c800208005510404d8801e0c749c00a8080041948ea7c80180c1cea5000004801258fe2800060800fa100eb1c802e08002950454b08042080411500830480140804ea10342ec803a0800301422f1080920803c1f00266c811e08000890294f080780800b6503642080860804ab102e6548030162ee4002a06aee0004008002390cbee0802c08000bf1ab0b880240503000190243120000c1affb802a208fd68b00002c81cc654da400ce0801ae3001270803614798c01d408313b500065c8016080010d16cef0807426afe800700808f1d000c78805a08000d31eb6f4803e024418007208003df3f10f4805208002650fe790808408012531b9ee88050080004308000710c0219005808005e77f2b288044080510b006a70809a099a53100000c80e40800c61909e1c808c0800641002c248486a1d3700204c2f78800062095f400527b3ca80006080077900d1dc801e,
  0x80377f000fec814871feec032a063dc800321a770c004c080774100084c804a6efd380096080e2790005848024135f14001003bbec00780801115001a94804208000ad2ff94080c6089cf400b60800ec315d0d880b4082ed5d0000a0826e0b9ae400209a2e5c0012080305b07fde0801e327e6c002e08003a90cf13880020800a6f101c748022080273700bdc0800808002d71003708024a382c800160a0014047c07154c01c608005d1117dc8804e08f4d1100003c808624cf500064100015b1200a880240e718000020353e400304804f4000a03dba800a808004cf0dc9f8802c0800137018d60804602c4b4007a1e42a0008a0800445017524801008019fd0a28ac802a3ccdc8000e081e90d0000d4801e4f5a0000ea080134f1da26c804608003c7080061f007561007e285f2401140807a0f015fcc83422b8918028801b0d80258,
  0x80090700238881f40800241009d40835a0297a40076241260006609af5c00068f5008000c0694b0000e080012504c90c8004033bdc006e081f9fd0001108016173f0400a24704c0001e0803b5f041c048042080118d044b80803c0489d8008612781c003a5e0b7800322e08ec0012046600012c9305d802700e7628002e083a31900005480740800dcd0017cc803a2371b0001a080074b0568fc801608006416184b080682ce9600028080283f0017d080da08c6b4001608023c906d5f080625a5764000a2e4dd8002a0e75940036080098904bcd880360b073c00bcb82af400b2080900d007650805c0800355007418801208f300100005c807e03696800e2080058f00a88480b60804e1d0120688100b5daa8007808000c109c468801408017e901453080160800cb91299cc802cc9d6f400040801877026cc48074,
  0x800e7d0142d0800a08006df99a5fc80020800043974ae880160800a9301155c8030080085d34e27c801e0806157021a508008080016f08002bd06f681002808ceb000480844861000060808c0839e0f0006f8800c0800347128330803a180000bab7e548002264608002808071cb00355881440806191004c2080180c5790012c080701f0083888174080038f03d83083200800d13002690819608c8d40012080a0fd004aa0802ac7be4c00b608000b50fa520802425f29800180813b950000e8807608039bb0038048068602f2c00d008f3da30000248002393238004e08129d3002c2c803001d894004e5e2350003608ab4e50000a4800a341cd00030943950001e025a1c0002185c30024c0856b270001b88028080055d0beed8800c080d04b002d90805608002cf01501c800408001fd00b2bc804208004fd0214388074069c1000600803aeb01b170807208009a939cb5c80b2080477d002fe8802a1000017080007f3dc0150096,
  0xadd9c4000401bad400145e8e0c001601af88003806d1c800547c6480001c08051110017b880c00838baf000648805a5f9b4401ee0800af105a6f8858e11a3dc01f8200efc002245c8e8002c0ce9b0000a0800097017c4c802008050ef00074c809a08b268100004880ae058af400200982e0300001c802202a0d8001a0802ccf01ea9c801008032cf0021fc8084315564003c0810ad70001148024080006702499c803e080002b12a7f08028080001708003a11188c100480859e19000090806c46e678000c50f7c000561ac38c000408000892d4134800c0c5784001a080025f06784080900805b790004a081364c644c062c0234a4008a08027b3000ab8811e079b54000e0801ff300079080303e41d000780806253017f208034a86978001e08dae4b000024802408001c11b359480020800a130273d08090080035500a6d0803a08003c718348c8116,
  0x135aa400722308f8003e080025f02adf4801c0997cc500000c801a0800eb1005290801608041e7000a8c80da2484b000a687c834017a0288f0002608004fdb050548432aa3320001c0800d2b0c8a18800808e45d10000288030080775d01a5288034022bf00078021a20005a64a58c0032080050b4563988028080f731001f68801e08193970022748098194d8c00760807f390005a0804801bab0003208006853f698c8046074fa000120800ef900909c807a16a588003c08001ebac8670800c41b9e8005408003b938edb080bac80cd400400a4d24002008014bd000cbc80ea08004c106b48880e208006fb0db4d484fe0818451000198831a038e0401000809b9f000234800626b398001423b660003a6710f4003c5e48d400260801d39017318803c0800097017930801608031d5005d6c802a0a13d0003211fdbc008a05b0580042,
  0x6921a4007819c02400281dc4cc02d8080240b031c9c80240847f030002b481000800b1142db24800801c744001e0822fb700009880b20810d2d000b0482846385cc02220800d810312b880d008118bb0048d8801e159f0c0018038cdc00606affbc003e1473500036080060d03ab3480120800f5305a620800a0808bff00c87c8066080944f000240802408000650390a8818e4417e4002a27dfa8000a080041b078474801403b1dc001c0800e2100a64480740812619000df481ea82e2e8002619a174004611298000420830b410009b4803c0a2ded300000c801a01c510000a0800e5734eb4c801a080249b000b688048080235301aa58830c0805e390041e0805808030c703c4b0801808066cd00e280804e08026b300249c80b62e50880130747a0800900801aad1d3808807a08011f502d4648042320c8000d60801a23001c8c808c70b92c00902de2240190,
  0xf7d580024080014b080044901e7b1004a08002ab3f784480649a9bb4000608e1989000048807808029e90032b880680aa8a8001e0d892c0016080006d08003d10483010068080175d073c70801808049630004008024080298f05a748804218da440028c94c440054080046901956c801e0bca00003208133bb0009f480b40518a4011e080275501fd88828403a6d000ae23b4a4012c7db804046c4defa40068071aec004e039928002808a67800600802033011e9880020575e40016080640900e208800c080105101e7208018080006b0800175531cf10002080545f026f5c801e111e3000640800cf704be8881580801d751b7978807e1ef4c400ca0800a397e766880ec044e90006a0808663007b9c8024081dfcb000d5c805a0800c890016808012080002b080016706ee4500240801ebb0017c480742c8e2c00580800be9660a748002082bd930001b8809608013ed05c774807c2b98840014,
  0x80ec5d0005fc8010039474000608764b3000198804208000c52cea3480aa3b3a800034080263f00c58880621e21ac00183a069400180801e170010e4807eca7f7800f40e13f001640800821034c78801c08003fd22cad080480ec2800086a80134013008035dd0006fc83980800ce357754481500808861012f04814a32a0100010ab43b0003c0810a800d808002a5063ee8805a08227d50000b4804e08a3b2f000018802a080a231004524802c053b8400120992f80030085ca6b000208809a080f01f00240c802c38ad1c0082037f38003c0804021023760802008229330000a080121cfc1c000a08007eb05d1f8802408003132085608008081893d000530808430b368005e07350c034e126c30052208002830083dc8078080022d057bf4802a08008dd2acd08803c08002938a6ab08020080bdb30038f0800a9623ac001a080009701cf18800c053750001c,
  0x80085f00477c8012080bbf900030080500802b55002fe080600a3a6000060800655b9e3e480ac08028ed02f1b4813805802c02a20802ddf00a2b88090085eb8300021880122a9a54005a054bf000ea08086b300bc2c807c0806703015b7c81ee081886b000e4881740801615087d00804001a880006808006df002db080520801f390d21ec8006147300000e03928c003a0800883958410807808062ff0004808048098d300014080030510fda88028ca2e88006c03456000147d5268008408006d32b4650802208b530900009c802a080046307f00880480800355137538803c08008bf4ebc70802608007090068ec80b208000b508004810194a1015801e8300058056f4002b4077618005a01e364001c135eac055a45f538000408063ef000930800608b45170000b4803228a3c0003608eaa4005402b744001008017f50df10480120800551056628802a082fe1500009c8008,
  0x800a93205ea880ce17665c002e08017d5000960804473d618030602e834001601bba000380800f0d066670802a080658d0072f48034084ac0f00026480c60c049800240800dc9087a20802408000e5249558803008c628003008002ef00700880441890d0004c08045ad044d48809047a228003c08011590d78e080aaab324400c408188a700041480c808002bd007534809a3fc0c0016a080021d008944801e0d0f7000360809887001714807c20c01c000201aba8001e0823c1100006480a28c4ba80016234e04008a12e5c8002439b7c000662fc04c01b2210bf0027a0809241002c94815e0801c2d001d20804021b160003208007ed24af2480126032180130080038b004bd8806c080205f0075608044088dda500011882440800f670011d0815608016c30b1bc480c6507468002c08007130041808004080052703ca6880060802e9d0018fc8024,
  0x8046250032788040113e98001e08104cb00018c801e05b500002c0cc4d800a203d5a4001eafaa28002a08034d3002b7c8886080003d0ac3988006080236300137480326f9c08002a08009e30f6cc4801054bebc0018080c17b000534801a062780002217588400740800eb93be40c8078080071300eec48052080096b43cec08078081bab10000f0800e080cb7100085480040836e65000324803c0801855015f6c80aa0a77a000180800f5b00185080300800fa101ff9081240955f8000808bdffd000028807008001c102ca4880c008004eb03aba880da0800a5753f104856a3b15b0008408070f9002af8805e080060d3c9edc804e0800043080013d04257100080802897000e608112037f4400a81e5f4c00080811eed000104804e0800043096b808004081a94d0007988056081f4770000a4801808011ef31acfc80165762d0001e080139f008f04800e04cb9800700800b99002328800c0d3aa00024,
  0x809d9f002f9480e09e8ba4033cb6b5f4000c0800b6f327ba4801c0699840026c57ad8000408025e10392d08054037e78002c0803437007190801001b8d000060800fb5003c9c8006080015103cd98803608013690224f48006080030502e8608012080107b0022d480a4845c5c000a3016200032083c3c00880f5cf400c808006f108007090025b500160800175252ab08030080014b0800293030c9100420bb6740012cd5df800060804d65000ef480b60800b5d044a708052024c5400aa68e3a800a20800cbb08966c80e208007f7002c1080bc27db68000a07b50401325f8a40010208003290049bc82d004145402a8b1c47c004809d21c001ca78494003e2ae308007e0800a993c22c48004710934001e0b4498001a083399500006480400f2f64001208002f5018090800607f1c4001a053ff0007c0804d83001e188020,
  0x6c6558001808005510210188048080b1190019c8808414b080003008135370001e080268749c4005a0e81e0002a08437350001f4801e0837ceb00005080040800fa701066880721fc7c4005a0807ba9000d50805c098788001e080157f07d21c807664c77000f208297d10001048018023d64020401edfc04a46cd244021602de8000841ab018000a0347dc000609d0f8004819c938007e078864000e01bb30005808021b5001e0080140afd4800040c795000060840f6300003c801808005bf00267c80120802fdb00ca50802a080007f06948c805a64fa88001a136a3c00780802e0d0136b4809408012fd0076a4800c080006d453774c02002fca4004c080021d016bcc804a17417800100801b37000948802408994e7000090800e02027c000a08053f5000c0080201f4b4001b662971403ea0807c73002f80800a,
  0x80151100a15880381cb218019803a358007e08ef9c002208009c7721c68802002a3c8004e0804a8700088c802e0307b0006c0800617002718810e08098f5000ccc813208a76e10000488138a8ce880374051f20014a08347410005748094080340f0019748006a48f38001a8e111c00400eabc40068081244b002e94805a0804a4100baa080240800d8d001e08806602975c00280801e71000a8c80360822b110005108024021a98000c080065b003a50810a1d0644000a0ecd4800200800373c0a378800a08005ad0065048002640130002a0807357001b0480ba0801367001ce8805e2fc82c001e0800c2f00171080261ecdac04720684c00012aac7cc0036080106900d23080240800ac100dc088048053778002c118d8000880802f41000c30803222a114003c0818125000154805408023e3007354819e0be09001ae0800e9b0ede948006,
  0x80020b0793dc802a080091d187a688004067b90001208003710518f480023490e8002403e6c00040080018d01f5c0806e13d03c00100803481007404806c0804e8b0014ac80360803e65000d808098084e6a300025080940c5ef800480927d800a4080570100c1908004080682d00dc388062080021d0917bc800a67da900012b95314001838fd840044100003550d7648064032d0c00320802267021ae880700839ed700064881200c82f8011a081978300009c803e04a9c800227b0c0c041c080136d03d66c81bc0803037075cf4801e0d4068006a08068c5000a14802a08012370bde408030080002f0800035063ba1404e01ec240060bc78dc0038265bec0004086244007408017a501390c8030081dad100191c805a0d0cd000100853c57000030801808010f302cf40801a08011150639a480b808006fb11b464801acee97800044ae9e0007808000ad3b28908024,
  0x8063ef00a124803608002f548b6008046080048149125c81040807c930005bc8030080022d00a0b480160802e39007fe080061558a4004a9d19c000068b55d4001e080094f9eb7488046082ee2f000a2c802c0f5aac01060802ff90203b88080100006d1c94f8800c47b1b0007202781401c224bfd80054343ee003a80802359002ed081780800e6b00f2a080800801e25009ca08010080d6a5004f80800c1000047a33ab8808c0800049080004f0401f10046080cdc10001a480b406d95c0030080144d0045cc815006d2b4000e2f86c000160800065072d44808a04e600000208001df47c50c802808006ad0a3854803c0800dfd065004804408001190236fc801e08003d10ae890805e04d8bc00200803a03016f648004080009d0593c48036080170f15b100802008008a509ae40804cb38e18008c0800581008a708180080037303f1708486092083f00001c81b601c318000a08002ab00da3480186d026c00a4,
  0x2a518001608002d701dc04802a2f0d48002408b63bd000030800e0296fc0070080006d064e6c801a0465a0002a08300a100004c800c3cc44c00300808717004474800a080134f15b340804e08029e905526c802008006794f29c4806426726400fc9d3d94005608002b30147588054388f7000c60801dc5000d9480e40800481716e0c80960802501001270802a080337f05f76480ac080085917430c80380801c810007e481922d76f001922f1eb4003a0803ab705cef88042080138b022cd480720405f0001e08017c908339480440801ce1003c14803a0800269077ec8802a04158c006c081489900246c801829cd3c0080063f74001e320140002a1c6c9c002a080263b00726880040800281b51af0803e0404fc01ae27f498046e0819f5100009c809608020ed023250813e08002f9023ea48030080004903ee2c80147d67d400700800161026b14803c08932950000548074,
  0x8b628000c080040901e5b080a208005cb0090dc801c080098500683480960299e8003207eca4008808106750001148090059ab4002403795c0018080015106d14c80560809805001e7080a20f0a6400a003eae400440c161c01eca72d6c00820f5a7802000800e35044198830c8cfcb00138080022d0a3760800acc1674001808483dd0001d480140804bbb02450c80040aea8c002004fd5c007c02031c00140801e890ca63c800a0824b690005b88024080274d0608d08014080004708002590de0e9002808012d10012d8801e4234bc00080ff11c008e08002bd0d3bf0801808000ad3383a0805c085318007c080037108006df004b3102d6080095908f82c8044543fc4000608008ad0053f08004080036d005a488066080856f007e54806c02576400ce0800f0d00297884a2080019101f55480120802cb7009480806801af5000d2c5dc4c0024080092b14c2cc8096,
  0x17e414001e081e15d00047081da080587b0014cc80be08003130533a08080024c2000225f8bb4001a14d818007c65ac30001a0802a550024f4812608008419f02f08010080074503903080020814ced00074c80160307e00056072f740064080014b0b0e1480301ddc0c014a08540590001f8813808046e5007698800e01e2240010080082103e18480120800cbb001ea880206bd75800480800599080d08835808090c1000378802408045e3040da0829014b9000066080135d10a1a4801e2880c800240800cfb2e9bb080dc3d6038007408264a9000430806a0800e2f2909dc801415a48c00047626e400140800b230022348030084da110000ac804608004cf15e928811068e7d80010080122b0035e880140800679005a50809008f8a3500001080460800e8f0a814480ea0804ffd030ff081860806c9b013e548320c4081401ba080f3c10004b0807a08004eb00805480281d51340062,
  0x80004f09af38800e08008db03a7e48018081a5af001c94800a08007d3c560b8802c10d32000300628400184080006108001154058e9000e75269c000608003f5073130802808013ff00c9c0808c080158f00ac788234086f0c10001c0805808000c50800337035071000e08334130000a4802402aa6c0138080493d012e9c801256b50801fe080021d080023b017c3d029e0a7ee0001802c850001a01b9f4000a0802d1d03d518800208005032890cc801c0802051010554806c0801c1303c93c803e2e4ca8000c08052ab00274080160830f8f00009c802c584834004c08003a10a05e480240800e1d00279c802aa81f98020a03a92c003208016691644d0802e080003b069834800208002a1013cd080f608035ef03b294808811bb5401320800805004a10817408002e34103888024080119b056b20802008004270035208004080006108005bf031969004426eab000c60889aeb00008c801e58040800483211e8010c08003fd006ea081ca,
  0xe03180004138d20003008001a5008ac0802c3009e8003a08005b301b8f4803c3f1794001204d328004e1c5aec0014033f1c00340803b1b026e4480180abe9404fa92d488002a02dd0c01fc08335470007ec8266025570000a08001c9072e7c80120800a7b2e1e688086080307d00130c807c063ffc002a1b0c60001279c824001a02d148001e08089f500e78c8012043858001c08004190de2108002080219500077c803002e0cc005201c128001e080aac5002d548030caa184003e08007cf00f79080ba08019b50023fc811a07e38803a62dbea40014080024b0800923006fed000602ba98003a83228400540800db70ca6bc804e20f490025808005ad0a71c081c208194210006cc80120800be900751880200800067040df88102080167500c12480404a88cc003c08000c108002410d13f500560800f6b0022f0802e080055701686c807e,
  0x18fdb0000808013bb0047e0809a0806e3301b78c822408012b300227c803c080dda10011a485468ab7a000160805617002a84800e0ad648003c08009050fa4e0806008093190001a080a00c1fe000086cf3b0002e08048470040d4801808012d101b1a48030080202d001b6c803e04e398001008000675975888002087e9b300008c80b25fd8a000022800005bf5cac8040080016f07c29c805a0800b03aabf988056435b84000a08022b7000bb8801e0800d2d4a6dfc80c8080613900670c801808007518751dc806412caa4000e01a82800d62b60a4014c08003d100691c808a046a9005520cd079d00000480e4080049d9c05ec803411552401520806085000358801c04efc000300824ef9000a208006975f6c002605e168004c0800be100a6508056080201d000e448018080d493002f54800408017e10120b480420853f80020080694300a70880d208001eb00bbe480fa080033d3750f08044,
  0x890b4004c0801567005904801a92ffb0000a08002572cae04834e6842a0029c0802581020fd8803c08000b51f74b0805a080153d008414801036510c001a080ff5b0001b880ea0800b470019e4801c08014d5026d9c80a208003772da9c8805608009eb76f3548004880e9c00380f9e840018cd485400120800269189fe0806a61aebc00720800f5b01a59880600800b9b09a578803c2c70f0001e0c7be4012244cfb0003c0802d89000998803c08010b1004ac081741466f802ca0e32f4020415395c00ccb013c4000a7497f0000eac327400168fd97800120a5624003e08004fd7b27f880a008001b7102c78805ca447d00064033348007e081bea70014f480d408000170a7ecc805e0801d39120678804e06858c000c08204d900033c801e08f328000e27538c000608001f7080025703dff1009a0800359062094809013c4040096,
  0x809c6700be50803e01bd3400840800d2b05971481c6084eb5d00006081ce021e1c00260804f63000ce880487438a800360802b6907a96c80ba233ae8004067c18800080808ed3001ad880a0d3cb480024080014b01d430804a08002bd016b44801e18986000c6080010701eba482ac080235905f6b4816c126c84002c0808c5300ac7c800a0821c470002b88084d375b0001a0801b7f12ea9480282149a400080802e8503f74c80040800aed7c62fc805a10fe60001e080247900105c8002020ce0008a24436400d00800949027f2484620938d7f000018803e246334006408001cd05c64c8074080049d18bf14803a080011932b6c880d895e698005605bd9c0072628d18003008b48690000588016d4096400800800e57012d3c80d0100001d080008b1be8ed006e0803daf002f8080d0028620000e05671c011e090c7a700004880d49d21a0003408bbbeb0000a8806e,
  0x809d3d00075c801808008e10827dc81500802ce302f64c81f40232ac00ea0818f59000128821408003011217a0818c08002096fe118805008054370006b8800c0800185040fd080700cc9f0003278bc6c00360801af3000c2080ca08018d9000a1480fe08006a3015fd080400801d5d013950805c08039bb0732588082080abd70033cc805012c4c4005e46a9b800600623b8003e087421f00004c8078077674000a080025700eec8801e08007f700870c80d23e3568002417319000180802149005ee0805608004cf0045948034100004f1c274480200805b7900029c808a080f0770001b8826a080015b00c79481443bb3c401ce41fbc000b208001337ec7ec801e0adee0000808001cd0081b0801619b63c00300801a6b01d7548048080002529e41c8002085d8410000d080540800a75c0c518808208163f70020dc80140ea37401ba1504c801620f924c00424cc7a0003008000c7b167808048,
  0x8007610a49a8807e08008053ab0948078080085f1be0748058083259d0000548026a5f640001c08003b3003ca8802c0808eeb000dd0801008077e10045908006092c8150000248024080059938edac800e0804fff004de08058199b3000145411a8001c0800305131730816808061930003c0828814cc7001760c633eb000004855603a33800b608058ab0002bc800c059b04000607be780022181b9c001e8f5b18001a07892c001808072fd000314800a0800bb9872b50801e0a0f5c00020350b0002208003d71c4f3480060800f7f025200801e4e1974004a0801a7b0f97f0804808031670006e0801c0955e070000188036080138b022f2c80140800337005d44805207173000c80377200286080008306b9f48122080007117ac5080120804be9002a34804008000290cd584801a0801c990039b8802206879c001e913c38006c10cb6000a20933fb100000c801408002930078d48010,
  0x1eec8003408001a507ab80805a08067510003548042035e0800180212880032113abc001208007cd6e5670801e08039a70024d48012080184900307080647c5fd80030080509f002dd8802a022fec004a080744100eb60801e08013670053bc802408060e900049c804e01d90000484cb35000fa085624500003c80d40423ac029e080002f0e281881ce080037700447c81da08027c5016818820408002770f3240801a10000c50c04548016081449d0013e080080800067092b308030078e9000602b17d0000608134bf0021ac801c080933d00057c8032080017f1e3d488018020b78004c0823d830000c08066024b1c000206c9b0006475dc68006cb6427000200d4ed0006c080817f000ed885c8080118d09e3b8820c21dd3000ee23ff4c00440801de100689c804608002e701d6a0801e0800bcb20aef4800208004255e4c60801e5f65fc006014d1f4001e,
  0x8002ef032618803008015b529e1c880220803307000cfc800608004ff0165d880540802a8b0922808132cf251400aa2f8df80444080562f001cc0801c053e6800360800cb30019bc80f60800259080068300d051000e08007eda5ce0c82220803fcd01e110802208077b30050f4801208011d7009d088012082763d000d8c8066080006d79cdb88062080566b0022ac808eb38a58015e08054c5012e44803478f2ac00122071500002019864001e0812afd002cf08046081aa91001cbc8012080003b0af320804808000b508000f1435451003c223548006e081f10f000524805a9091180024080016100a10080ac08005ab03e058805008001c10095d881c00c53e8043a08003a118392c822e080229d024d48801657c09c001211ebd80002080134f05641480460800337341c2880b4080373f07d190804436f5a80064352560003625e87c0030083f1a500003c802c020024004c080071f038a54802a1858b00014,
  0x66d380003808006cd5b3330812608008276259cc81a4080300d01fb648022036618006026a0a80006081bb8100146480627832f800c008003df00683881d4921e8000820805399003f9c807808001b1139524800ed82c30002e08bed27000054803608020c503dfc8805a31956c00260801b73048aa8803a109b9c001a293c000136080121d26c43c802c34bdfc01300546e4003008005fb0069b4803c08004557cb47480260802a550a00d880160802da900f12c80363384600008080560b0043908016080c1db00044481bc0216e401dc01bb3c011808002571927bc827e6e1d2800b4026960004608004c001208001250f2fd0808408019db055a888008080bf890078c8802a0807d770003dc80240801709047da480100800c830012e480180817a8b0002ac80020802195006388806c08004491ba930808e0aca9400540554dc00c6080386f06fe408026080116f084b0c810e,
  0x8107f9000348800c044910008407ddd800780800cb50459d8815c03d56005586fd650009008025b10007b080563708340028080a8b500a71c800808008510b5814813c01d3f40006052f8000540cf228008c08204e90003408030127ae000060ac31c00be10000a71414f8805605ad640012080017508001b701fc1900101e6a98000208000d33db45480120800d4f0118c08078083336b0001708040080024b023c10808c08007d32bc7d880f00804ecd0017d88006080039701413480463aa4c000200803dbb003980801e08001c165d074801e080002b080020b09d28900b808007eb0039488044080031d01895083700804a03001f50823c5569b802b819ba1800405f0e680026080615b00077c807657b9d0002a0805bf10005ac801ab479880010098fe800120800b3f00678c804e0800dab58b588800e0800a310372c48006310600001c02c0e8001a058cfc000a,
  0x8016eb006ca480160ed88800a408031ed012740800a0812733000c9c80020c1a98008e0800c073dc7948032361808001008001b1024468800c08000b37217d0807a091d3d300003480a808028f705da3480580863857000024801e30dd4000062e380c0026c32188005208024d900dfec801e01c428001e0623c4005031330c06de050c9000066b40dc014a0800e2f025af0803c034a9800040800409012c9080060808ef70053c4805a301590000e080110b03f6d4807601a47800c608003b3607fbc8020080030175565c802a059548006409ca20003c0804a0f03b778801e87c90c002404c41c00025cada000660849c2b000044804e0810da50025588004080028108005b3010c51003c042ca80042080006d0632f4800c0271bc007e08062e9009ae0800608003b9007b9c80540803bc3000cb48006577b60006e080cac30005ec80100800067042d74801e,
  0x8018070949f880301fd11800660808ff900468c80020806809000688803c60e9e0000a23072400026c71d800540816e730004a080be0371640056080078b01e72881ea082d1c00f87fdd8c001208051a1022970809a82671c013e08001b1009720802a0480fc01d40da544013808000ef011ed48024080005908003f10a6a0500360800fa3010c8080300b8fe0000c043e48004a8bcba4003402ced400026a1f18001e080d21100020c80a678dc800086080dd57004bc4802a4269a000780a14f19000010804e0abcec004c22aff400140812d910001c48006080cdc10003c880ae83a4e40004080017f28d70c8026080c4330038688078080014b025d78802a08030df018a3c815c0809aff00097482c413840c048a080000d367680801e0a2fe40080080028700f0bc8022065d0000140804a890005f8803c08003f50043a0807832f210001e,
  0x8001b108002a501c135001a080a47500df108010080569b0013b0800208010850509e480280c88bc005a0812983001b18803c0902700014080220f0017f8808a01ab1c0046080096ba62048803c0807a2700663082460ef28c042031e6fc003608006fd2cf7a8802a0803afd05e08c80385ba82400181fc54400780a8704002e067db80014081466b0016308018ca2fe00006341084001655e7080012080e6f300029480540800557088fd481683e8a1c026a0800359014e08802008085b7000bc880061903340066080d8550033a0803008012b50d13808078023f5000300800f2932cd1080880d5d2000320805387002e9c802e080004f0634208026032674000a080018d009000803e0800b8996ad0c80fc69936401b6080b1dd00c26082762d9e0c003a664740001e0f3474001a08002651ffbb0801c095328007808054d1009a088006094020900000c802a,
  0x80963b0014a88012b773b4001008005bf08008dd00332500240804417000ef480080802e0d001a8480600800b230098848036080340f000ad0803c02dbf80084057b90003c032f3800ee0a3fa1f00000c8074080103d0013dc816c08005c900adf481fe29f640008c0d4998012408041590064e081a00801cf30119e081cc08001f7c55788803e25ccac002a080f941002a68803a6badbc005ca9637c005e08286030002708002da794c000a18000070800089ca78f900ae1c4c1c010408002770359d4803a080a6cd000f608044081d873000e3880301de928000408000a3080023b06417100304ccc50000e0cb8f0f000004800a08029e303df20802411f23800141c5070061808003f1046dc08252201fdc00042efe0c00060806c77000408800e080d58b0006d4809a08006b900e868800608069bb009384800e0809fa300b2d08064080084103ecb88014476ae000ee08094e7000474806e080356f04a0d880b2,
  0x81880b000098804c080008b150e108048080035544cdc0802a080374501f8fc80260800283175520801c1504f800022ad30c0070093a5c000cd9a4b4009608005e7002ac080780800b15140fd0807201df1c000c134f34004408002cfb28c148142080c25d0014288078080004708001d30514c902a80810b130021e883b8cb3988001408043f902fe30802e03a8e40056628508010c0800115079530801408000e302a21880600800053091bc88018093658003a08008833d97948066028c980020080c06d0006f88054080550d00c130810e0cfa7c000409a2ce500000c801a22b608004608019db00213c802001c6240082080153d1633988002021cac003a148890006808000c50800133065ce1029e08001370c2124852208038c50019e081b00800683004ec0808a01e0e400020803a6d010798800c0a17b000a00a0830000808004fd0b8c408016080025903923480300d104c000e,
  0x5bd50028cda6da8024e4c10e400043ef22c001e0824fd30000d8802408069970197d0802a080035506f2dc8012172398004e0800815002064801a18711800126ca234000608025b101ff288060080086902292880424f44940058080110b001ca4804a8137d0003c080096b006538809608057d1026f8c8136080c24d000300812e16f91c0054052b64011808096d300fdbc8018036234000c08006c50475448054081f609000a44804801af04008618f8c00172085cda700006c82120e7e08001008ee18000e01f6dc00060801ab1035110802abe7f54001c0deb34038c0800fd3184d8c80f608ba20003008004a9222800801e084f2730000a4801002991c001821c264001208030df0013b08018032ee000621bef6c009604427000780824b6b0001c0803c08163f10010488006080052900883480d6031cb00014,
  0x8080e700164481e03b9f34004a5e59d000d6694dc4000e08001390576088052082aa570007d480929dbf2000340800a67005358802a081a44f0000fc804a38fed000180800083113ae0802a04f07c010e1174f0006a0800f43022b3c80140861dc020816ce8401ac0800e5700151c800608008cb011cc080283d4430001801d34000028f6024001608030910046b08050d5d790006a080059f01ed2c821e161f2000220800d01001a4c80420800dd506c9a88068021a28032408040f9040f0080f410228800020903ac0028080b6b10003cc806c220b840098c43b4c00120919a97000038808e0820a29000174803c8e755c001a080016f08001cf1405f1001808069f7001960813e0803e230024648048080043f20dac4814e02e3c80018085fc4700004880a808000ef08002a104bbb9000e4354ac00a008042230332dc805631a33001480800bf57ee22080c8,
  0x8012530e1894801a57c36800540b1b90002208032f900fa2c800608f11cf000060801e080018d05a9b48006080177b00e0e88012080201100174c801211ed10002c0b5228006c9ddfe000283096900014545fc8001c21f390006c0800649007638806007be88001808071f50027488090080fc95000498807a080472900da9c83600839b5900005c8034080002508004cf0c3c6d0020080032b0800407004c0d002a0800eed00e618801c080363103a320804e08001750a3f5c80a401f82c002e08002cf00f9608018080425b04419080062138c400021f0de000f6745e4c004c263bd4001a0813c7b0020a8802a0be3f7b00000480120800d81019a5080220800773004b8480240aa49c00149a4bc4006408003b9d39bcc803e38e688000a714b1c006e080043f004408805808059ed00e9e8800c080636d019d40800c08002a51ac148800e100003b06d964805e0847555000090809208f992300004c8214,
  0x803c97002310802a03726c0086080179f004570801e9451dc002e0800d1f08f95880f0b1c9480018080033516f8d8806214746c001208052b1001ae08030080042d009d408022348a74000c080326b01f9d480260810159000568801e0719b400a008df2401b8041c2402d608001df047000834c0802a9d000f18807e08003130800463007285000c16ee6400020800c0b022430803a0801f51004bb48072033fd8008c0894200094080555b002a4880a20800f0700aa348050089659500002c802442e62c004608003b3010e00804a0807a0f0020ec80100824ffd0000b480120800371008628805c080062300299080301449b000a008012b528a790800e0858aab00023c805201cb9000263c8af4000c05500c001008008dd19e114806e060c70000a080002f08006a106e065007a0cff980294a6288004d40846ad1000098817408000e57751508004ca7dd80092219544001c,
  0x8003d701c41c800e043f1000d0044c1000fc3067c8009004afb8000e051754010e35e640001e345cd400ba228bf0006408006df01b7f880cc0800a970025b0818c4c5cd8005c2c39e000f41b91c800fe022c34016e1b0e6000066dce6400d0080325900e9dc80060805db900961880080817275000178801c08000431f80608162042a14003008528f100032481b87fa7140052b46678000e2fc05c001eaa8370003c855d2800040801085001e908014049dd8008a080040764a44c807208002a500b35080c408960d30000788020376228001c05b95002000800f4f02c110802e0839a790000fc806002a0b403f8034b5c0388156bf4005a0800161052c2080121b1d1c001401fd1400100800dab148e54803e08e5c6700002880541d66f00006961bbc0036095b880004,
  0x810f570020e8808c01b7c000765ca06c0036080002f08002e309907900b4081444f00060080860c4b88300000480340802c870995ac809608000b31a8560808c08000fb03a0e88066053fec004e0892ea30000a0801c66abd8006808157b7000128801619890c00380979d4900001480480800d0101466c80520804d8d00847880860e848c0060036c14012a1c9d88006c08005e700d6b0822a70e4ac0118080102502c1e484d617cba0001e08046390006d48010037584003e087b7df00002880161f64340012676d58002008012df0034b8800a07c4dc003c04055400aa0623780010080326f0019f88018080010702e6388044080b80f000140805a0802e0102a79c801e01a770001c080022d3494e8800e2fdcc4001689dbd00054082687500049880060817a01000b64801a080015ba1b14880f008889d300002880be080038b3449dc812611dcc0005610ae640064,
  0x93df28000408072b3005c7080380878b330000a08058da6610010e0a47e400c01bc63c004a080004f080037704c3c100600803bb9061a8080ee057054017c0801ddb0044cc80961a7280017221269400020802d1f005de8801608a4d6b0000cc803e080107b03cfd0809c08015670dfd18807808024df001b58801e09d8bfd0000148016080201b009120803c080e747004248801e0801a1112450c802a080013708003710529f900960ed204000e080486b00437080220338dc0008082207b0000dc801e08001751c3b808084080015b01bd8881560804e3701f78c81a45fce0c018c082545f0000dc8034071bd4000608018130119e8805408022730150f0807e08796c002a080074f00780080302f60a00002a220ec00760ba69000a4149f1801cc080630501119082ba0800e170020e48034080246b002d24801a080127300224080162c1dd4001e0801bd10651a8807ad21afc000a713730003c,
  0x811d0d00382c805e08008e9002700803cc4a77800380800f43001388806c08002333aea40c316080010f231ce480320800a1f08b690802e036c9c00900800b23001efc80189d781400200cbb6c0088080018508003a902268d006212a2700492145714002208029a1010de8800c08013870042f080ba68e494004e080139f31caa0800c08009850053e880180839a4b000108801204674c000208099d70013708012023ffc00487d110c001ec09a00000a0801a051f7b5c8008037e1c002a233468003c08003a9024730805a01eb7400d208024dd000a5880300801655001258805208001c1065a9c80380981d40148080d643000e04801a01f4800004080071f00c5b8800c081a6ff0001e0820a08000ad031f4483fe0801639000a90810808059e3006340804c0e293800121d25e4002a08021410f921080260822705000f74810e08008830025d881361c611c004e08003cb248c408014,
  0x800119091ba8803e32f12c008201fab801020803cdf00f59481fa0cf5f0013008028c10cecd0802a19dbec000c08011a1011754809e2bb7b80012666b2c004c080050901a9c48056080187f0015e0801e1517ec01260800b150275f881e632747c01200801b910011b480cc08005d10294bc80ba0800b2d083f00801608025bd019a64808431260c000c081fe130000e4805008127bd000304801c08004c70171e4802a07b64800740e3da000280800be100cb7080ea080bf89000324812009f95c500000c82820801c4f0aec788008052928008801d4d8000c0807969000f00807a080217d014644819c0803637000d4480326a2910003a0801e4f03774c80808da6e400ca59b4b8024e080015b45b57c8024080947b0016fc800408002a100572480a2c7dd18003808004190058488034278220008c08573800600800d1f00a4a88016080006108000891237d5002a0800ce30076088026,
  0x3b308004802651801cc080130700a3e0854804c0d0007208000e5017c84802808092c5011994805c08053f3002ecc8054066254006008074ab000974804001f7dc006008069f7000474800882e1cc001008003fb005b14800e4a7230000a085917700006c80ce084d92300008080903acd6000b80d0d1000060804f19000dec801e96955800868be7840012080005906a1a8804e080189d168fac8034080e61100506480440801d3f000aac8022080069d0b0a48806c314bb000c60800cc701932c802003af84004e92c678000c08002770144108198052be0017808ca5a1000030805a09446405300811b210000d4800c0800a93013c34802e0a7e68002a04b24c001a080b1b30001a08016087c53700003c803e031b380016080236301481480380847be5000064801e0800239080039702f9e1004e401e8400960819481000218800409ae30000803dcc0001c,
  0x83b8f10000a8820608089d10010f480b208011810028f880e008019cf002578802e02e29c00024b7378005408251650000b0801808007550049a0802e081169f00165c80120812d19000c6080300809f430003c08032410c6c0012080004f22b508802408052150008b0802808022db0043e0807808006a36e87d08030b626b0006008095270035d08002536efc001286d8d8024a10000a318ae6c83d2080033d02bef080f612f294028a0802c0904865080100800a6118e5b080561ac1ec000c0801b3114a4cc80340800653b946cc8006080296f0b6aa8801408174a90005f0803009a165f000010809c038b18004002cfe80042094d16300000c8008040ff400065b1a68002a0802bbd0011e4802a180e300012080582b00094c803a080403f05b09880020ac51c006416cfec004419b22c000a080002f5d58b080068c62740018021d7400205dbbdc004608020c30aeb288140,
  0x80020b0645e8806008499800e8050e38002c750890006008002834492108130d0389000aa1fbb14019e080993d0004008010080006b0467a08006082cc170009248014463c640076616bc000fc2689c8061a3b122c0046493ae8001e0808c6f00393c800808013070edea480360324500046080076d00572480081b3ea4006a40da60006608011ab012714807a08000a30800185016721006014c4200022080029508005a700e34d003c082779300039c804444df7c002808048ef00495c804a080518f000ff880220804ab10205d4808613ca78010201bd6400be027fd8003020c148005c01f4f00012031ae4000608002ef0efc6080461b7c7400cc01a814022808003b90099fc83c2080021d0096e88016080f42100039c80420801093030a98802a088d1270001148006b6d28800380801b2f004e28801802ec180078080298f03f3288040,
  0x84a32300024c80fcc6618c0002216b600118b9391000f808030d70318808052127464002a239928004a367e7401140803dcf00073c8256080357b04d0a080326c32e400100808e63000774820a08075250012488032080007106278c80280800fd901c14c808a082298b0000c080b6080165505ce548046080121f001428804a0822855000d3c80f40800241018d2c801422af3c00060802b3f0016d88022510dd40032080774101129080481253e00076080315d00197480d409796402c8082978300027c80fc0215940024100914002a0801c19015078804408045f70042e0801c1d1738006819ec98004e080163903014c802a191d68001e080d68700153480a604ad60037e08685f900006c806e0b4278003408001eb00efa08042080070911aabc807a080457d003f588016080156b0063548014021f64006a0800241037140803c08012b51657388014080099b32a0a08084,
  0x8d056d000070803a0805527000bdc80aad55198005a03ccec0006080037103a05880c408011e7009cc081f40800265011ab88060026db8001e0450ec005808003c705c07c81ce340710003673c9d402ac08070cf001b54811a0800e3504e8b8800c0800287009900801e025c14002a139470005a047214002612e510002401a9a80006baacf400120449c8006a080023b080028103912d01461f3a18001e0c3ab9700000480120f7598003008fb88015c080016f08008e900b6e10252080280704223c806a04d65800420804285000d4480500675ec009a085dd0000c0800137133c38802c0802a6b006460806004d120024672137c002a19ed4000c424826800900801fff004278808a080058f245fdc8012552c6000441ca938001008004550974b8804e04a28c001a55f85800d8080274d00141880fa080003d084dec8054,
  0xbe77bb0000048006092a2000240854a800a808000f10683688006081e23900010c80106439bc001497c64c000ab47da00044080090700fae8800c249c80002a0801da5000e5c80a00801c4f015714800246c6a800b491d180006008111eb00424080ee0d7ebc040a08155dd001730808a09aa6f1000014807c093a1400322c50a0002402a05800e40801021007db0804008007c9173250805008062d70004f0807808039b3003640812c31adc8003408006df145980801a0800125080015108193500a021eae400080800851c33784803449eabc020a08000c516ed8080800801ec7001b8080042ceba8001889f3b800a2080307902036480e059d0f40256080365900c708803cda652000085d6dd000dc01e8e800540840d8d0001508056080103d00206c8082665d00006e08ea1ed000014804008fe3a500002480600801d3f000ce4803c0801b6b006dec800e,
  0x8072b300a8ec8126096374500001080702261d0007e080009708000ad18207d001e0805fcf0043088030baecb8001408007eb09d13080100801ea1014b508012097d36d000024801208009c730e50880120806cf500f5ac803c080010d9ba3e4801e1b01b000d490da08003a15f8dc0032032e30002a06a784002208021dd0095e88026080700f0002b480340821c8500006c80ae0801279004ab880c20818f6d000254808a0849f370002308048082202d000c2080d008001cf025bc0806c08358070003d881620801eef046c5c803c0784a400f62cdfc004e6d879ec000c0aa6ea500000c801e08141d300042080b04d13400028021750004a0800fd300194c802409388c003008016af2d623c80c00933caf000014800c0800fd905a8ec8016080052935d1b0807e0800b0300a794802608105f50013788048081bae50001b8801e0277f400480800c5b009b84807e08002650e16b080ac08012b91a137880120678b40014,
  0x80eee100629c804e0b4550005808004b10190e080420800833c75ce4800610851000300800373018030800211290c003029fbcc004008000b5019b24800c080092500366c8024080038f012ad4805407e99c004e08010691c23a8800c024a50009208040f9001054832e7bf7b00146205c4c044e1c2fd800ba08042b5000c0c800e06db88004c0800fd900db00802a02b1c4000c3495fc00020800ceb00d3108018996be0007cb0e698009e01ad4c002a0d8fc8005a5fec3c000604e4d8004c1ef18000960800377017eec8042ac39b00050080b0fb00073080ae53042c00243e1bec00040713ac0024231c0c004eb14b60000e08075d90001fc802808003f500870c80620228d0001201a0d400041b8cc4007e08000ef00ffa880a40819729000e00812c3b75d80030555c580576,
  0x21160000a0818c2b00021c80e608074e70035c082b21ad52400589a09a400180802d7100bcf48042478fc8000c080051b3631208062d77a84004c08120b3001fbc805408001b1028f74803e351e200082047a5400860800e950deb9080101e825000684257e0003008006bb0cfc80817408001b1029668824a0800d2d0013ec816a022f9000fa08001f701161c802a1e2ec800d8080022d00b8388026a85c6c007e080712100a2508058080028308008410072c10042d78a7c0072426d38006681000c005008001190cb5dc8198080353b00724480100801079071b5c808418000111e58d48032080fdb70014f080120807825000374808458cc1c00e8065cdc00d40802d1f008e348474ce6e6c0198437d64001c0800e2102eeb480120801cb515c6788006ab618c0054080193100615c801801d7e400023affd0001c0bf6b800387cc37800ae,
  0x36c24000e08132af000fd081780800de70350a083860802905026944820a0807e91002fc0805a0805b97000494800c03a38400422db770005229571c007e08c3d63000030807a081da6d0010f48022050a180012087711d0000248038a0757c00dc09b031f00000c801802235c001e08011a5150120801e080055d041bbc805a0809809000ab0800c08000df024468802408aed00068075dc000ee0821bc500008482c40800fa10095c48002043dd8002e080df3700042c80022d24b8001c3ffb400024080792501816881f20f44f40062b90a5000520bad4400020ee0a80010819c78008c08003b9215890802a0803c5300322c800c080080f00f78480e2080496d0003c080d44a7868002a70c88c0298024d2c031a059120000c1fc5b8006c188a1000640805a2f014ec8800c080326307c9b0800608009fd006504802607d7c8000c,
  0x800727b8fcec8068081cb4300122c801808079ff001ab4800c080d7a700358c80240307b40046080006108000a30c297100440801b370a85d88004080074f0034e080080805a95000f50800a08014b10e7324837a08149db0002f8809a08017e10010748018807d8c000e08e6f9f00003880060802c87003c1c803c08838b1000034801608003f1022b78806c2e638000148528380006080b993005b9c801e080374900bc9080ae1328fc02e008004a900708c81ee1234a8004008123fb0004688006551cdc00500df67c00dc618714007e0863b800b09b96c801c00801433000fa8803e08037c900a85c80a003dfa401046d54fc001608000d307ee8880500804645005eb88046080364d0015fc80060803c010620d0802a21d3ec003e40c1e0002808005c900b49081040a39d01000008801e4eca4c001208000bf2d81388022083887f00060c80a4651e6c0006035dd00006046514010c,
  0x68ae8800066589a400140498ac002e08f6e800144937b00088080003b3b6a00803622f2fc00e008095bd0001dc801e0834e9b000388804208abbc004c08000671160ac80020d9df8001c0800ed1005dc0803c1ff6f8001e087fc5500003c803c413ebc000205ccf0005a080098905fb34802a2fc0a8001c2ca0f000e40801f8504a0888194080254b0120a080f6080076105206c8028080116f00945c805425fe3c024e0800557016e2081cc08017c91806a881e6080405d00189c800e08003f100d120803008f080000a591864006608003d7009d208008080b2f9004750808202b79400560d0d600060b7eb60003a262c1400260800f2501306080b408068c500bd38800a5a3c3c0012546e40000208001c917ad548036083d597000070802208657b900023485820800f3100b4a88066622adc005a08006a39393d88032080575f01ffcc8004,
  0x805dc700281080343a2a98000ec4cf5400d60804a7d000420801481c6b8000c08007dbb108e0800473a568003c08013eb004f2080960800d3d60731480844477bc00265819e000f004dd8000ae01b19c007e0fb6480016080082164d28c800c14f82c002a08002ab8bdd3080360800ae71536248002080a81d007c60808208002d70e9bec80b6050930036408008510eb2a8803002b8a800de080753d005154802008064f70093c4825008007ed02082c815e08004190038b0801c084fd590000d880780616c80038080089f0116388160080549d000348802c750e80003608004e11bdb5c800a0805c0b0216008038373090005808070ff0002a080502e12c0000a022af4002a080129700b6e88012083ee7900015c802a0808d5f008a60805601eab400542ce12c00820804291017a1880322c848402ec080041945ad0482420944a2500002882e60802eb70a58c4805a,
  0x8333f8003408001d3123c3080f80808ad7001400803c14dbd800d2021fd400040800029080003b7d84f50006080004303b010802a030abc00986a0394009633dc60002e2767bc001808011ef25110c8042105090001297c83c000c635f4c00020aa99000602f39f000c408030ef00a9988236a8695c044205dc7800501926980004080605f0009f080900817693000330800608006df002154804408065fb003a1c80420800e35003c8880cc08000e3012a60804c080458f02b39880360814a6d00033c803e08000f108004e102d621001c080011501135880120804f49003ffc800c26a45c0092027b9800249704c00004080055d0057788024080011b0174f0801e74cb2c000608020510028c8803e080107904726481140802c57025a2c8006a1e558017a11a3ec019c16ee1c016e080139100a7d083d4080629f0002a880a8080184300bb1880040803fad004a708050,
  0x1281c8002208463450001bc802008fcb9b00001c801e080085900e4888054080b83900aea0800a8c70b400841e1cd4006803f8bc016e2573a8004803134802b80800c5b0027c880840800a75006770808208011fb09818480120800049080040f05d499004208032cb0009e4802408002ab00747c804402c3840010080016f24054c80aa5933e00004a749a80020080011b19953880940804b65001290804841f0a0006e0803b9f001dec80d00b343c00380ef9e4006443d934001a080061f1b8c0880580803841006828818006b47805d807f118007208048e500064c801e0800ffd0429f88076813fe400200800a395abda480660907c0000605a154001605cd1800a8069348003c097a4000080800b1b715730800c0802af10b07e8805a0804c21005bcc801e0804d51000c588034080b08d000fc080440800e1d02c498805801b3d8006e196834002a,
  0x1b263c00f41197cc0170083b333000304871208002e308002f50111a9003801e418001008002cf2010d88024080015d0cbe80806c0800f6702f95880ae463fec00560800d8500436080600199a000060aa5dc009a080095f0055208042080127300b964801e080003d0dc6e0800208b10c002801f22400120abf18000802c2580028024f78004a0ef2dc000c04100c00dc055af4001e08932cf000018800e05827c002a08005170709b8807c080025f092a0080ce02d94c00a802875400e8080109d012f8480b4080e2cd00030c802a0800107036d988120cba9a800b60808231001b6481780804d0f0147b48258043ee400780e5a9400023b4fe80052b6a144003202734000700800d6901b0608060080007108001c106612100c61d5bcc000e12a19800a80f0848008a160064006608097a5002968802262e4dc02de,
  0x802203005958803603cccc003e08003970072108016097584003227d2e0005a0c6bd2100000480160801dc5000cc08014642bc80006080020b050c6c8034087343b000084806008001fd02f0c4801e0800647aaf928806808000c7039548803a0800a9f75e34c8030022dac0036651ee80032080219701148c80521f8b700006c192240066020358000608001990185ac804a13fb8800a60800fa7008e14800e08a302b00007080d008017630112b083740833c8040e01e93400109303fc0018192234006c179364005ad188f0000c114528006eae3154000c28676c001c1e9ef4003c0b472c0020050254000a26a5a000e0080048b2e9c60807e27e7bc001808012b906a2c480420828d000121d2cb4001201d768001c16f410002a080011929232c804a08008ef0a35f88040081aee70001988002,
  0xdc6540022addc18001a0800c830097f4801c3452ac00209dcf4c00120769d8000a35cbbc002c02edbc004e0f8930003482c848002a0813ee50004d48008080160f00a3f4803c08094c30001fc8006080055d15ae408024080bc330001a880be0a4fac002c0803ae10006ac80061cf71800cc08087c500188080460801655005b8c816e85639800420802327000654801404991c004008192e50024e48014373a9c00420800a93006040801c0801093002178800c080013d0a5e10802c0b7998005807c42800560808fab0002b480244fff0c001e024ef8007208006d300c58c806008001f701966c8012d015f0000c08135370000b8804c080002b06b940803c080015b02c808810e082216300012c80143a3b9400e40800d8d002354801007af3400904fc05c01dc0800e71191444847408018e50ab41c81f24c3838006c08014b70350208004,
  0x2920c0004080017b04f83c803c47d9b400f808005ab18575c8336080026b695350844a48d4a4001c0b9c940066080005916d658801a022bf400ca8bbe100020080ef0002a08010f101099480240800c5f00913c800a96f000000c080071f0ff0a8801e99beec000c75198c003c02fe14009c0c29ac0044080115f00445480c4080994900045c803208002f9070e108006080489b01dd94803c08001af39e234805804530c001e18d200000608007d30074c48008080006d05440480760ebc08001e47e9ec000c08050c9010d34801e0818e71001f0880240214e0007e08001b73034748102103260012c080134f010f9880060807a93003684800e08006410212e0801008000490800757036a81002008001d300bcc0802208003a133012c8062041a980016086024500009c814408010bb06d11c8204080629b008b2c83960809cd700435080981b2e60006c0805071003328804e,
  0x8014d500cd30803417b8d80006080013908001f70a9705000e0808065008e0080420b0e3c001ed5dcc0003a1c581c000208000670395f880ae080048b0bc80c8018b91764000608028ed07457080540e8f88000608211af000494802208010e71c4ad880921f6e5c001207957000666f78d4007804ff0c000a080017f12432080fe5360bc00160800bcf0aaa788020100058f0046a8808a01b56c0082080082304a6a080febb10ec04ae08074dd0003a883da082890300022480360805f27001b38804e08004c7532064800a080187f00d6388020080005303a2f8801608148f300150c802408d0a5d00003c800e082bd7500036880401a2e7800201a65a800165c42f40024080121d05d42c8032055b7000362360ec00dc0800eb7025194801a080157d0012b8802805fa1800c04dc088001408000f10116c0803c9468f800360807dbd00be6c802227f2e800b6,
  0x101ad0004e08003350189bc807839c9040016080fe4b003228800c08003a108df6080da02b78c006c02d34c0006080018d08003e500ecd900180991a80040081c28f00010880560805cd10040fc80064a7160006a027ccc010404e03400ae814088027c08007db00ae1080a2031e0400480804133002894808208002570939a8803008046f9001728804e08004490376a4815e06b62002e80803e110341b0801c08000b30160c8800c0803ca70411c08008171950001c0336a8001e0803e5701a5a4800c0800aab029274801208000bf0800115036601008adb2c64001a09e5eaf000008803a31eec400aa0800bcb0e9f508024107ba8001808004270a27588166445c8c0186080009708000a32a2a6102d07e630003c8061570002811b92000182a5a9000420800b29107a5480060589e0006c8670a80006080049302ab1c80ec080129712a48c80420ac1200048,
  0xd0e47400445c580400a2034e28001c45b970007e0807b19007d1c800e0ab587b00000880520807885007614806c0e3754000608000e300fed08096030f3c00600308dc0234080d8cd004ee48536082411b0003508058083a0690005a08008b48bf0001e08142b500038c800603b9a8007c081dd61001410801408079910099b8800c49bbf0002208c3f310000248038060e14000c4c68d4015c0800d012b979c80280308040062080010d02318880600fc308001c02550000120800e7d1f9bcc80122a4ff80006081d5db0004a4800608117130001e0801e080d867003e9480680800cb50064ac801e0801369000ff8801c08001fd025e6080060800727011b8c802a08005bf0c0e4080cc08003cb08007cd005c8901da06cb34040201fb9001e0a7e2f0002408027350009d8800e41e424007601b72000c808028310330b080120a990c00044576ec001a,
  0x2b1f4003808051d3000494815608253390000a081988272d0001e5ed14c0010080e6ab004764808a172800001e4718f4001e02044802180802e39005818804008030b900b5f880020800af31a2f1c807c08005c962e88481f40800a8b1c02bc8022084d04b0000308032080006508003b30e6ecd02924f7b08006208156fb00047c80060803be30006e880040800509002d90804208002ab062d248006080017f344040801408000e9010388807008020ab0558a8808c08317470004a08184080159700520883b60811baf0017d4801608058970246008020080224b02ee40803c0800c25013978805ed30d1c00060801c4b001080801808300bf000270801a01c18401aa14994802940801f750f8a208018080153712ae508018080064701454080ac08006650c64f8801208003df00ab0c801e551118003e0474dc00280800a1f00f6cc801408008db003c1480be7e4488000e1d0bac000408000d30aa31c805010c1fc0010,
  0x80430f037b1080820801459047d84839c08020c501761c80de08e308001eb9cd9c002601ffd0000c01e9c8010055b4c8008608008e904093c8010080163306f0cc8020d88a44000c0d888400540a384c000c8eda14000c08074b1017f44807809238c002408007c9006334809a08000e32bd4908098354c80000608006f10179bc8022084dfb3000030808c08024050172e880300806e29000b08802e0c37d4005c082d77500008c8028080006503519c83200b345c028e086668000604964c000408003b304311c804e08000c7066e88800c08011632bb030804a0e999c002a08003350a2008800408002f95d72c0800e0802581001684804208007bb04cbe0805e080025f7e69b4803c0800709d181c48060084617b0000fc81a405910c003c08001990130a4800e22ba9000dc080026b007578800c08000c5031b00800808005930a2250802a9d80140030080036d00d8348040,
  0x80018505b230802c0801445057298807e4d6a4c01080812e390006ac824c0820fb1000fdc824c04eddc002e1399e000300801669003a808030244aa000900cd800001401e60800100804e3d00dbd8805a17e134009608000a303a4588008befe68001e95f9ec012c02f50c007c0803c01000bc4808a10000531501f8802c09971000240802755000d48801603eba400326f602801900564a800661065540294080266900519c8072022200000c26d10801e80802309001ac8816008011832118a8802c0800101269500805a080139100226c802401c55c012a0805873002010804208a49d700005480800803cc70007dc800a031398003e0800287be35bc806c08022b7001634803c0803e8700106c805a1fde8800944f4bb000480852d6b000060801a7b3d64004214d47800820211a400ea02943002fa0802b3303f96c8026,
  0x8d61c007c0801bd9007be481fa20a87800dc06cb1000a808000c5d6b240803c0800ae705c718805c6700700046023ba4007208002f54baf208044080cbc300533880ca080043f0076bc814034921c01c20ee6000024080b2d30066f8801604e7440026037640001202f21c003c080052f040f3c80040dbb34009c27d2fc010409e54c00c4080022d244a1c801208000a30b55f080b408020a1003768804408000b30b98c0809008034f100a72080c4080038b05fc5882be08005bf3d158c81e008446270003b4800c080058f51060c801a0800b7b001630803c0800aeda084a88016080017b00d98c80fc05e50c0056a09e980018ab3818001c18c6600008168b90000404d3e8006c02e6b0018c08015c1001d28800e0a7ccc007808134270002a4800601bc40002a08001190375dc802208010c904072880320797e40136210dc80144,
  0x80189b06cf70800c080004f0b40388010081460f000888802c029c6000ba081f9070005fc80040803d2d00cfcc80141ddf04001e0289c0000c0800d2b00126880240348a000d6080276b000ccc8224080bc3b000afc8114082a5230000748054d0a7340024081732d0005bc80240805deb000284802e08000b308000c505cfd1002c024118002807dc8800060ebdac001292536800381183b8000a054b0400320809c9d000790807c7afa78007439173000303b93300006080403f00671c8048809bfc03f60802291009f98809a56678401623a1310000c0800305ad3628801220e1ac000208007b50784f0802803efa00008040bb0012417fad8019808002650101888056aeff04000404023c00ce03a108000602819c000a08c2413000048806041a9d8007a08024f5007ebc806409d603b00000c801e080413502db10809e,
  0x8a7e00032080023902e87c803c031c3c002aadf93000845f65d8003a08013f3067d04800e0e34f8001c0e05e0044408000f114dac8812207488400040748d40092099608001c08001b701a190803e0801381073114801208032b308977080120e9f84004802dd640024080016100dcf4810e080028d0b1ef88088094518004208021970039e48396247a88009003ff18002a2250e4001a256d900030446350007008009255e191080020c5a040042386a38000c0800fe9029270801ec823b4000a08000bf016620803e031bf400a808000970661fc8078080fa6d0003348022080099b3587a0811440d7d802dc0e5140002608008f521922480b2243c30002c0c5318002a0b557400363499e8004c0800b11017d60853a8e3a1c00026377f8002e080574d02781c80320873d81000028803c,
  0x81cf00006d3c5e4001217982000140251a80006048fc4004608012df0136e080a20800eb10067d481080803127060cb4801e084cacb00003082d80808843000220856e0e5c8c002608001250200a88052270edc00140800b15584be480162ed7c00008729e500010088e90001e8c39ac0002082520d00073080840836c5f0001e8802a0223ac001008003b90ea72c8014054e84001608000a3060480801a0800be1027bfc80840800cf7001edc80047a96f4005001c244004205b1080022a922f40062080027702789080a2214f54020ea16670001804488000721f16c400b40800a5700296481a4083f7b1000264845c0802ac50c7cd480d208000c56af7d080063485dc00442d4784000a083220f000138801a75787400180d03b400060c0818007e0816bcd00051480be08007bb02d0008014080021d047e28801c,
  0x814fe70004ec807208001b1090138801257d0a40008080009703442c801c08008150134c4808c03dd840138091b585000014855e0800c6102ec7880f6033b6c0082080391d0008e88008027c0800246337a00042087190f0001cc80400800a493b0784801e080015b056b208012362934002a56aac800500802753000cb880100803275087258803c081b991000870802c439718000a057fcc00327f7fe000c6b1bdbc008e0739f8004a11ddc4004009e053900000c804e0800e3b004e48803c080010f010b3080722a4ee400920800aab001d388172080007f08765485188786b400ee10e738003c050160004208042e30078e4806ecd81c0000a0be914000e0c9350006616b9ac00400829875000c9c81e60830acd0000a880260e67f4010214d4a80054c41780007e08010a300247c801c0c6f540002081c4bd000208801c,
  0x65c82c000e08cd0c7000040800608008ef1a1f1c806c080004905f5ac80820800a6f00e3e880189d85e80048080613900244880600800eed0016f8802a0248640026080230b11e0b8821c343f00015c032ea8023208ef98100003c81f81ec9b4028a08c9959000020805857e970001e080050306faec800c0bcbbc000e0801c130ca3c080360807c1b009a3c804e2ac5d8003008551f500012880160800971001dc4800c0801e25000ef4803208061c9001370805201d09400260806a4b004e40801c0605b800320255bc0106020118004e102cb4012e1071200024080055d010bb8808408013370ce9f080e8080025702be0081dc164f0800ac0815f7f00087081f2ba222c01fe05a750006808001510524c0800a024ffc00140800db7009be4804808307ed0000a48090064d8c00160800191080028100bce900080aa918001008000b508002f901d2990038080002f0788488046,
  0x800cf1006abc803208071c30008f8801008012af2de718800e080654d003eb4805474a5b4001608002870b47f8802c0d3ac0003009c1a001d886061003b47c642801d40858f9f0001e0806e0811e1b0010f48076476e080092080597b01a23c8006080025f08002f5044639001e112cf4007601f9800036080193101e33c802015c064003a8b656000605774a000d4086646f0001b88040029f28002608ee64002408044ab028534807c74c4b4001a06923800180865a010001a8802a080cf9b00013c803c06695c00761bbf100114088d280024499e6000ec695a2803ac08000490991b081400801a4d0090108034083c4370000a8801a07f33400368e5ef80318117838001c043740004206ef7c001e0802e190094808048080008906f9f0800c0800c73002e08801a0823cb9000134805e081607f001f98803e510ca40088,
  0xf5818007e65b004004608002b300e460803c080006508001330f3f19001832470800060801273002e8c808408532b100030c809eb2f378010659462400200800283035aa483f0080e4eb00024480280800b3f00e40c803609f480003606560400061036f8004208001bba19d0c802c08008bd0cc19c80300803623001814803014e75400d60c174001440801e4d00d30880c0080071300ceb881c4096620d000010803008004d51123d080300806a69011270809a31c1ac00b410000d30a25c4803c0807c07001b5480b6080e311000b30804658088400680801e8f0f07cc82aa03bc4002600838d49000080802a1c0da4001e08013ed0b79d080700203d000060a3d34011008c8fc900001480227cc560004e02d4bc0074080dfc700097c80481265ec01240815aeb0006fc8060083104300005480d40800923003df4807212d5f80028107d4800da0805a1f00041c8034,
  0x80077323c5f4803a08003c7005e8081e20802c35048a0482fe080044f06c0c08044080385700d5b880a608030d10012cc804ac4bfb8000a080668b002b74803e42a4c801801d985801b4080041b0d782080360800d85077b74802c44ed44002e094ec0001a08012fd054bb4806405687400201c8c94006c0809af3000514803a0805deb018f18801408013bb002150801e1a4c4c0004503bd400241d0994009008003e50288b4808408000ef0211d480d80461f400d408da8d500001c8184080064900fb7c8260097d6c0010a1cf1c00449d56ec001008021fb00359480480800fd3099c3c80140804b3100823c807639d2f0003608337a5000174801a0800dc7485290804802d6e000de10a67400640804b49002cdc8048090fe40056036a6000cc08013d900114882260801763000d8c80da1a5778000c1e4eb000a00801fb50090f080380800551010900800c,
  0xcc8b8001e080074bd0a40c8078080e3fb000624805608524ad000320805a081e1af0001cc8016080545f0009c0800808044510095b080300aa750003c080065500dca8800401a85000c0080a4210041d0800808001a300e44080ee080015b03f174802c0824cef0002fc8006080156b069500809a08005d5004f2c80260800071041d8080466b23a40030085ee40014b58074004608019b5133260814408000e901e3a8806c2d768000146e1c38007801b848001008511bd00010880780800eef030ac880ec080022d10df80842a07eaa40032080011508003a9010e29005a080029322720c8004021edc002410b2c400e635eb9801262b30c400302fab8c000a41cc2800da800e1c013033beec00a40e410c000415797400c8080243d000f74801608040df00478880182ab208011a08002770093e4801e080003d08001330c4429008408001a5119670800866ba200036,
  0x67d19c00c008321fb00018c801808014cb004f5c83e4045534010a1be270002201d3ac0026080017b0c30808034083a463000378804e082d9f50004d4803203b848000a2d6c6c00420a9c80003e44c8fc006c6760ac018a080023908004cd01c6c900d476edd0014e06347400025ad9d000180800b7b001760804616944c001438f9fc001c0801ab9000dbc807a0800175013940807e080acab00ce2c80c60c755805220818bef00119c8012057490001c05b3c800240800805006b10808c168d58001c08000ad08001b72a9c010002790ea40004080972b007f5c806804a824006408135b3001f4480302515d4003208003f121563880522fb98c00240620dc0048080019101110c80360801c3d0a1a30808c080028101c0b8808808010e70044e880fe0557d4005802b2e4004e08010a30fe4c0837408006a1009368832808030710014e88048,
  0x3713c002e0800fd308212880f806e588000c5593c0005408024d70506a88016080cd3d00459c80081dcbb400480800b470180ec80360800cf148752082749f24d802960803b7100239c802e0800269cd9290803e0359a4001e080031d0213c8804c0800c730052208032080004f080006d0bd3d5000c250094002a08018a7014150801c08006f14b93a8808a3d3cbc00480f1374002cbd349c001228d97800a603372c0096169b00000e08006a100c43c80c408043690087cc82001558c4004608003d7202dd08096080063d036f248044080384100b53c8090080e6110003dc83120a38bdf00000880e80800223064b1880020803127022cb4806a08019c7001530800e0296540042402eb0000ab6b4f40078080010d0106ec80aa68cc68000608014593286dc802208022ed06400880740802429096100803a080042d17382c801e34ccb0001a0826a9700012480160809a910002d0802a,
  0x8007cd00248880ee06d68c000e080240b0872208022a69d64000c0800a9770c68c809804561c008e025368006008036e90026e880a40800b03012a90801e080003d2b214c807e08003354f30a880720808d85000e8480b20801ad70024f0812c08001af0149e881ca0fe77c00363d8658005a04e7fc002808077210056ac80c66d285800320d0a9c003a080fed7004830800e021ca40004080230900689480e6080009d029b0081262c0bfc015a08001752b0800803c08d45910000188014080042703a2e08010080018508002bd02e5c100ae08a214900006c8018080010101ef9c800c0844fcb000264808608000479c89508052c7635c002c1c0a1401440801777001a24804605dd80009c080013700c1c8804e068d9c02f608f0c000400800da30018c08054096177f0000188024022890013e18267c011001a4a400180820603000b3c800c08010af1c1f24809408000a70800419035f7d0050,
  0x806c5f01d9dc8056080147500d65880304b950800b2080191b022704806e6e17e8014e094b40b00000c83bc08a91c0054080025f00770c80040bd564000257f080000408003cb1e6cd880260613f400240c7d21700000480c403ecdc007e080060d7c9f20800c08001df36aed880080800c730087c8803c080136d1115c0803608083dd0009f4808a0beac0001e080024b025dd4804608010b100a60880060a090b900000c845c08000530800259339ffd000e198f3800340823f99000a50802a0a9194003008002a108378480180864c7900005480aa08015c1001648806c081cb8b0004a0800c0800ddb0b97e880820800de502c5bc809204baa0036a0806415001494800608011c325440080de08039010008c480020c91c0001808012b91940f0801808000f1071560801208004d56e003c80460801e2b0013b080680804c79001a20800656a8740012080006b0be6d0802808001c902f6a080c80fa610006a080018d082a348152,
  0x2d208001e032834000c6f36f4001e0cd8f8001008000a3ab53288006094b35500000c8006080da0f003de08068080035f1ea210814a027b9c001e73c0c0042c096f080210216c680034097560003c080009502f748802037f648000608271310001cc80044d3d24001e08005cb00b268800e1884d400480808d0d0009c4800a08002cf28b888802c036dc00040080013dd0e840801e03eff40006080041b00df08801808036cd004f68801e036ad40096082774b00006080cc8da2a8003e0855e6b00029c81180806a750005ac80e4caab8c002a0800841035100804e08001a302b6d4803008006df0d3e3c8080080486d00064c80180802cb700200c80b4080aea7002bc4801c080599f00099c814008010c94d4f2c816c2fb73401440800829011e448002082afa900023080540805b870002d8803c27d4f000780810ae900124080040801b650040088098187388003a,
  0xbea7c0026127c6000f60ef67401060260e80188080298f00132880640786f0000608022030944f4801e9b4198038465fdc001bc080033702a22880380a1764300000880e21a535c000608015d7059bc8802008022bd043a6880300803f7d0451788028080016f02d52880680800551437c98803c0bd41000b802cee0000e04b1fc02b2080121f1206a080100801ecb0084c0802c9c05d800160ad844003812c67c000a081a099002148801405dbb0000a39f4a401d60a901004bcbbd4f8002e080425b006204801e080121d0a5e408060032580001e1580ac00060800871125a4880367a690400140800ae701513c805e0197b8002c0802405008d50802820e140003e080d96f0002ec800a0806ae10003f0800611fae400187667c400ba08000a701c20081b008015cd06ee20805c026af800402962080020,
  0x37a580002c080179502fcf8807e16146400101b64ec000e080289f0008f0800a0b0ea4001408004c10a39b48016a9a628009808789a90000e880ca084f7a500026480d208013f30fbe20803c080162514cf288032080092b0022e4805a081458d00047080182c6420002a2fbebc0048080010f035044816e080385f00722081960807a1b00027c8032086be39000070801e049a2c003a0800161769aa080500800b2d11a4c080a60815ad500291c8002034a3000ae08020fb000994802e07ac8800181e5c28003024e148004408009250029e0805408002dd014d68801208001334a79ec803408021590d98248026501520060408003b3080042d00a7e9001a080e90b0006d4800ad893f0000608264070000848012080055d7b26a0805006620000280801a2f0009908024080332500d0688056080028d08002cf025e45005a08030bf000ef88006080151721f2b48022351138003807055800b4080ef1b004f60809a,
  0x1a878003c080015b015f5080280801319086220800e08021f10016f480460800d2d023bc8814028d608021c082e8000101cf0e000240800fa7405738801e080c6b3009954801a08000650c488880307731b8000602e73c0072067978009a080283f0034d4801e08015970a5828800c080051b00e850807408008ad051838801c080f4a9005970800608002ef2f7dec807221c9c0002a08005d132e9d480120805a01002a78802a080009d35307c804e080a18d007b1880246dd610001808005cb0407a0805018cd400040080b5ed0033c0800c0809a7f00019880380802c41006d8881748858f0013c045cd800540800493004a70802a092328d0000248006080007108000b5029e510030080022d8c5d10800e5bc474009c08038470003ec806011749c00460851f1900003080b408016cf00c97880124843d404f208005cf047ee08054248b0800501cd7f8000c2c6e00000608003f5810574803a,
  0x2501800060cadb6500000480900fcbe4001c08009f71ba4f4801408c1559000014804030b694001408009fd054d6480040dd67c0002080010f03072880340800223080035900bd010020cc10c00054080245f00330880242529b00004098060b000018805608000532b8c8c80c40c1b9c002a0800a2104d4c0801402d4e8001e080136d244754800cc11adc00300369dc012408511070000fc827204efe800ee44f5a4031a045068001208044bf0107fc800408001af16e4a4800e0800fd10149e080600f3820001c081cebf00028880026b75e40018083684700068c801e0219c80060080161900a298805806f70800300801f4b0c2ad8812c0c81900084081260500190880560802abb07f9dc80460803e63034830801a08ed5400240802dc70290a4801c08008e900249c8084080002b0c2cf483203489c400dc026ebc0044089da7700001c808e1cc9380008,
  0x55e454009608000b5080018d0bce4101780800c89024930805c01b148004608011830031748012355848001808034af0008588038b32ca80036135b0c004c080095500cd7481bc080241701bcfc801208008f54330c8801443e680001808006f10dd930802402ee28004e0800a63052304802a0339c8000a087b71300003c80541ddccc0042080018d07d028808608115b1000efc83840b905402bc0800f290a5ffc802c08001a526b93c80520348f0000201b7f4002e091f26d000030805c025558006408001e7045ab0807a08014d5004f0c80d008005774b73148036080010d4442708014690928000608000fb0d802c801e73d200012a0e1b34005408000c705655c80b0085a05900002c80460826b490002e8803c6d8ae00002080008b01c4e48052081c1450000a8806ebccd2c00d0087718b00003c84142dce1c0108080110500435c8054c556a40240080365900a7dc813a,
  0x80716300045c80060811953000ac8800808004810064b88072049c0c00300800c89016684801c3bcfdc0006080166902b0508074a2af580036080921500985c80100800209373f5c804801b384001e05db70003c0800029070cc8803c022200004808005ad002bb0815204b9bc0030080067f0217dc80160801bd90bae408008027a10002208001e70081fc806208054eb002ae880520834b5b00009c811608006df0a9ca8838e08024190097ec801208007eb06ae788062378f4402027ef2d000020810823004474807ca453ec010e5b89180002081185100088480120748900064b47818000e01bc44004e6c3ef0001808023ef11e6a08204bcc0c8003608005bf05cf84800408680e30000e4802401d2140054080219508aaec801e0acba80048034b48003008010910014e880380800bc35edbd8801c0458a0008a080062f00a71c800c0801aab01cbcc84c4,
  0x8001b77ce57080de24102c006c08039af00594c81880800e570ec54c81ba027a98007e080098f0887ac8054080032b080c4c801e080384700e1a88038198b38003c0805d1900ac30805408000fb0ef6388202039f0c0020080037302ca748004080016700c9b480560253f0007208006b9014b848018080628d001f4c800408002b38bcee480060801e17014088806e081164100165480d228a55801b4081172f000ae0842c09f183d000018805c50c330003a0800871014a54808a08001610234d8807a3b3744000a5bf8000008317f900078177500000c0800db7001ac880122460bc001c0b51ac0056d97da0001005514000320806f7d00042481120802309039c78805008a6f4300008881a408027e3020410800a5ccdcc0008080155f003dfc80420199a804b408001393a8e4081a008003a183120080de080047f094d5480161000043af7c5880240800acf005df0805a0801a4d010f448024,
  0x8022910014288002ce4d6400841354dc00540801da505983c804c0fd3ec000608004d557a8f0800c1d30b8000242dcc4001203dc9000d80801bbf028900839a2bff5c001e0258f000085da5800006080ea2f00059c80f001be2400ae112bb8016c1d8ce0018e0804f8700e54c801608cad80038327a18004207aa04001208123bf000100802e08023f3080e2c8006094b1e3000018801a0cb444003c03238400288cdcb400081b84d4005e0b75100024d4c028002a080020b007e5480e4081d0ff001c14825a080079d26202883b4047b9001aa08070e500505c8102098e88001010dec8000c0805437000b40800e14432c005408002f91cdd1c80104032cc0042080018500d72880080828fb70008d880c40801d3911fac0800808196970000b080820453b4004208006d3055f68809808bb280064,
  0x1b9cc00127f3a58000e0801ad700f97c8010023f4c0020080046901e1f4800a0601f8000e8eca2c0010080568d031434804812daac005a0800b7b217e78800c7dde70003c026058002c425560000a0801fbb01f67480022b8838003c3ca7300016080d991001f7480080800ce301129c8052080153718f810801408001a5078818808edb7cbc001212a6f8002a08002e721e39480380804bcb0006f480364a7848001008014330f9588806c0808a490064208014063de800220807af90043a48078bf6574021e08007130080d88012145f0c003aaa8a70001808002d70087c080362a6f3c04c80802665000ef4802a1593900356567784000a0802c1700279080020298240016073e00003808006490b4e90804c0246d8000809c1180048080003d1dd06880121553b40048081108300296c800a772b900024,
  0xa71840026087b60d00008080045146c8003c080002b10bc00801e01baec00c60836bef000528800e080690b004fcc8024052fe40162080023b03839081c2d0126c0022697068011c08000711c3cd08058080279b014fa0808c08025810019788046080d50d0083f48054d61bd4001e08015c5004938801a0801e4d00080c80289ea00c032c0804855003d3c810e22eb20005829be9000320806a67000a3c805e080245f005010805608938c007c081e053000ccc807e080a80b00d890801808006b90048c0809c0c712800680803f67002938806013698800901ae0a800040d65f00020080280d00dcf0801c0803605009258807e24bd0c0026024bf0001c08001b1015d38801e080205f0408e4804e4a6b80005412c408001a08006f70361c480280427ec00b45d8b8c00a40805bc90013b4847402705c054c08011e706d654802e08467b90000488006,
  0x800059080015b0f7b950046b0b608010831b408000c08001330151208038703eb002e8b65160009c08006410943b880960efca4007c08002330634148042080017f363300804a0802f4b000784800408028db011a848042080a7b90007208042062b74000c0803d3f002ed4803208000ad08001a30252a1003c0801271001b88802e080419301985480b009aced300001c824c08026f50027448172084fff90003908024081bf370004988002020ef4005809282c005a0804c1b024a808036352ddc002a041ac0007244268c000e5ab5c0035808003297abe908050080088300d730804609957c00062094d8000e0b489c002e0800fa100282080a408075070008c88100088cf8000eb9441c002e048f6001280805e3101789082da08042050128f480bc039cac000a0820e55000270802008031d5002b708004080099b0207a88012080025f03b49c8050025a7400068991880016,
  0x8acbf8001c08bf249000060800c0803ba5005388805601a39c007008001bb01ce8480120800a311b9a6880480801a9302575881c40803c1103388080100801ddb0010e0801e0792fc000e3c6368002e081799f0000b4804834d69400060805a2f0133508056080774b00a27c801209fbc0000617f3fc004808001910316dc80400800af159181c804eb9a918001a083283d00007c800c137a04010608090b900105080da084f13b000064819008000473ed6548012c6733800980acf580112080028d08004d5005875012c17a42c04a03e6f44005a035ff8000c128680000c2105c8002e08ad8ff00009c800c08005810e21948068080748d00dce48058bc51dc0084077e4401d613f840000408005bf13d02880904dc778001a09ce5c005208016db008340804a080095919ef04805a040568003a08077cf0005f4803287cc2001ba5955fc002c,
  0x84e0170002808066560f6c003c0972f400960801df900fdf081c0077f10004a0803b23000e44801e080073700ff4080820245dc019e080029302658084020806fd3000984815008001852de48480500800599013f4c801c083932f00069c8018080febd004ddc8026472b88001e38705c00b409369d9000014800402361c003203fff8001c080028702eec080202e3f00001e98212c0040080a4b9001014804a08027b3011c508094024d38000208043a90006ac8082248e80006008004eb00714080ec1b97a8001e216914002410444c0034127d1c00382fcecc00d23256a80162081b0a10004e4816e0803c5300099880106bf35800183036d8001e080094d1c3e84803e08004cf0242c0802a082808d000814860ac8e9c8001e082cbf900009c801e080d5490056a08006080448f0496d480c2354b30002a08004b100dcdc80288a744c004a,
  0x2e1bdc001201f38800280e55d8001208001e711292c801a08000fb0800199016be1001808010fd00149081600800dfd006bd081920803037021bdc809e080931f000b9080040c80e80032906f34001e08038990007e88088080032bd318c880140800e7505861080300800f5b00a610801e08007eb0b40ac8048080026b027d1c802a080013704bc5080d20aafcc0070081b761000e1c801495acec000608045ad00075880220830439000534809610000b51855c8801a077fec002808002390ae81c805416596c011c0c2e9c01c6080cdd30003d8835008011631d0c6880360800ceb03a564801e19e3b0009c0fcc880028080150b005f28802608011d13da00c80480806ca9010d248046080050303a7a080fe080083300541c81004ab1f400182ad4f40038080014b13de7c805804505400321b6dd0004609534f100000c801a0800355016430800a080038b027b048050024e2c001e080026b2028408060,
  0x80121d02afc8800c08000ef08000fb09b2d1000a0805579000474803c0800067080038b06faa5029614e3e8002436e0f0002a065eb40058080239501940480d420cccc004008181f90003b4806808005c901186c802a2a5c600046081fba7000294822a413d80000408169fd0001c88002080098f33a0cc801e216d58000a080ede300030c804a080090516acf08190081cc81001b9080060895bf700003c8032143c00000a3cfec40032193fe8001c0801145038a308038080060d7c97608118080a6cf0020708180080018d54f090829408bea800a271eecc004a2fabb00012093c95100001c805a64e09800820803db50009fc80424c14f0004a27e6b4000a0800b2300a27883440800b570170e0805e080184900b3dc805608041f3000818800c0285a0003c080010708001b7024609000c0800cc73325f0800c40ed580024cf75100058080003b82fe00800608021e9004374801e06bc580026,
  0x82038000c0803f5f0008a080360581ac001a02e0c0006008004d5519c8081a80803b5f0017d0807808002a100b940805408003f10104b880d2080521f00051c802a08001bb04326080120800c5f00323480722dab780498080085d002b68803801d15800100804ab1000618801808000b33cbb38802c080026b233f90802408007511a1e78803a364b5400320454f000660c541c0072080085f00338080a008004c100c9c0805608005990042dc801c08146690007ec8020081047b00029c804c0808ad10005dc802001e3ec0060080191b000c34822817aa0c004e0836eb30003288036b9a82c009615100000160223d4002607a8580088362178007408008ad03e6b0807c921ee8023633fb0c02b6080030106fe408006180c3c0042053f7000360e6bbc00188d70a400420800f7f09e010801a081104100044c800a1023180030080134f0073988050,
  0x84f823000138807e080a00d00792c803208008bf0ee40882e8a8f998013002a25800fe06869c001e080af7f0005b0803408007db1fce78802c0800b930168708022087678f00009c80c60c8dc0003608661030000e4812808055c900d71480280800bb90705e480084dcd8c006408007090047dc803e08001eb00b8608094166c380138137bf8000c080010d080045d0369f1033608000611163648008081c14b0000bc803408202ff000a74801a0801d2300bd38802a2a5764000a081c735000ab0805008006a30656f08060081d9650000d08034080007188222881885bdfc8002a0daf2c0010083c8410005648026082bd3f000178804608003a1076b0c803e0800595003110801856ff60007208b0ac00d214f8d802760801feb00e50c80e8080128f09bfdc804803fbdc00086e24a40012069ef8005408084f1003730802a1c37bc002e21a200000e24c134005848393c001e,
  0x80413f0033f4800c0801bd7004d84801008001cf3a6f8c813819dcdc0018072d2c0018080017f02ddec8024047f4c003608615650000d880b60204a40036080089f031310805a08007ebb01c5c8036319af0006091b470004e390d0c0070019f44001e02c5c800320850aa9000034804608025e10d9b18802601d24c006c52c36c002a52e83000120804243000e7480120807a110082888078040f4800480800043080023b0844b9404020143801821cc654043cbc99dc0068bdfa0c003c0800ef95e46b4800a0800dff27e3d08018080033508003e5008f41000209569c0042dbd508001c79cc8000780611d00042080add500063c802c2843240016085841b0001688138080013d015b2880ec0801e4d001c408024057718004001ab38007a2f6cb400465d18a801ee15445c001808011c541f0bc804601d4600024,
  0x8000c79c606c80da37367800ac696db0003e05a31400167db75800120801acf0452c4800c0813ad7000144800e083a4f5000110801e0992b0b00001c8004080009510b80480080801633000d848012ba6398020a169fcc00a2080055d3ef740808205d5c40096080080f00d35080ba21f98402cc3ef6a400ba53c5f00168041b4000fa0800397203c94801e22a5b0004e0802afb01b9fc802a0800e170547e08050080b9d100028080046669d800d83a5a9800200be26800120a0bf40004080065b0be65c803208019ed00e108801c0800c070048c08038080acaf007430807c03acf800202c2238007247977c011a0800dd37760008034315d68002608023510011bc8154081ae510004ec80b60207f8000c080f01f0005e0811203c00c059a27379800481834f80092080010f00e204802817729400440812c530004e4800c,
  0x80860f000e748102080021d0698e080fc04fad8055e0800b47002be4802e08025ab042bd0804e080b04700678c80189fc5340062080025908004eb00fc81000a049b240036080018d06a50080549d9ae80072089b5610000248060082f543000054800c,
]

theorem S0 : RSFrame.seg 52065160000000 52065160997654 0x410400000110500114000114100000414410014410104104000000110004010014514000504414004504514504400414510510514504104110410504504500410514100014514114510114504410114510504510504104100410414414114400504514014510504414514514110514114414414514100504410414104510510514114514510504414510514114404114104414504504114414414414400510414114504514414114514504504414404514510504500110410510504400414014114514514504500510504114414114510510504514100510514514500114510104514114510510500504414414514504511555114414555514554555454555555555155551551514415555455555555555455555515515555511555555555555515551454455555555551555555555555554515555455551555555555555555515515555455555555555555555555551555555455555555555555555555455555555455551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065159991808 0x0 D0 7560 = true := by decide +kernel

theorem F : RSFrame.finOK 52065160000000 52065161000000 52065160997654 0x410400000110500114000114100000414410014410104104000000110004010014514000504414004504514504400414510510514504104110410504504500410514100014514114510114504410114510504510504104100410414414114400504514014510504414514514110514114414414514100504410414104510510514114514510504414510514114404114104414504504114414414414400510414114504514414114514504504414404514510504500110410510504400414014114514514504500510504114414114510510504514100510514514500114510104514114510510500504414414514504511555114414555514554555454555555555155551551514415555455555555555455555515515555511555555555555515551454455555555551555555555555554515555455551555555555555555515515555455555555555555555555551555555455555555555555555555455555555455551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065160 * 1000000 ≤ n → n < 52065161 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065160000000 52065159991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065160 <= b) (hhi : b < 52065161) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065160 52065161 RSData.cov b hb hlo hhi
