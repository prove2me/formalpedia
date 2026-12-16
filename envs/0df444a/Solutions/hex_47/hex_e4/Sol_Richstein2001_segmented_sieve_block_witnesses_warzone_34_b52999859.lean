-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999859
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:20.863189+00:00
-- url     : https://prove2.me/submissions/5f70bb15-443e-4e36-934c-63671cab137a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999859. Every even n in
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
  0x6bef3400400801a210d976480125eb8e800fc080058113c800815c06c7c80002021d6c006a0800ae5006e1080420802f6f0004d4800e0800bc3005090804c691698003808006d3047ba880786ee588007808002f501c3b8800a08005c9003e1c80020809a4b000610800c2da408001e03e77c001e0800d8d00284082887bc950040e0807e2b00049c801c08025bd03ad1c823604fb70001c3ce65800c64ba104003627c240000808065930004308094039a080026049b3400840800407094dcc80040801c2d007cbc803008054490008c4801a0b05ad7000008809a095dfc002435a4d4000c8ebad400185386140032055070004e0a705c006409b3bbf00000c801202a918004ed9923c002a08005cf3090a88014080029500df7080e4080173301cb08802a08077e90009ec800a08000670b14e0800c080a90700193880444071801604,
  0x1fe99c00206745cc001c08000df02952c8014093f9400124bae980024030aa000c666f11c0076080127912c7f880120ed084000e726d88001008a618001e0800af16d038c833e56a25000060850bcf00029c806a320cd0005c08005d500ce0881060801e71000e1c829008094e70069dc80e80eceec000c08027e301ccec800e0801c2b05ce78802a58b43400520801afb167550805c0b9b88004608011c510fd1c80920d97d8002a08004c19c1e14803a080029335bce0800e080365300064c80cc35c2840010080657d0064bc8006080115f0021c0823c0800ad97395f880e83b917800d80800c6d01ee88806e0800095169e8c803c08003f17485c480760fd1e80006080136d00479480440c983c0136080025101093880065779ec03e49af464008c08006df0109fc8010042f5400360890ebd000030808c08000670d51188010080005908000a3903be9009e,
  0x4e2780232080002f04d604c30c0800883444e4c806c9e253c006e5befc801d808027a7014f58802a0411240026065588008e08007270159e4800608006fb0567c08026080715d002194801e021b18002408006c50051b08010409a70005a080006508000bf05ae4d00321d9318007808000c71dcf68822e5da0dc0042080039700693880641dcbe00032080641500bac480180800d4f36ccec8060080206901ab7c80a8082d2f500088c8120080827b00341c822e08008dd001ca080161c8aa4000c08020c3000804804e424c80002a080d97900048c802a08000f1038958801409c730013c300228000e08002091c3e44807e0802e5b02b8e08040080115903d620801ecb7f2400061170d800120575ac001ea887180072080a7c90030cc80300803ec50043bc80c20317b000e40800fd904688881180404580366081f11d0007748044080289f027d1c80b808008330854dc8024,
  0x1f441800600c5bf8006e0205ac00040800bcf00bebc80841d1f3c00120800a7b023ce8807a08000e508001330c90a5003c0800aed1e78148022afe10800440801511017a40801e723eb4001c0800a310d14fc80540812c6b0000e48018088a2d50000248020080060d005ce4803408018d700a0a4803c074844000802c54c000c080075501a8cc8010132534001a080cdbb000bc8803c02fde000e4859838002408146290004d0817e070ddc00260805441001618808227420c0096080f87b000c7880b602202400c003c13402560792c002769b858400a808086cf00573c80920545e00090080048100a0408046080092f00368480c20ac3d0003a08000c502cc04800c0800061025cbc80440802c6900817480220800e170012d88008dcfc280084b7bbc000cc0827adf0000f8816208000d306a77480e20ad3a00002080092b011f6c801608011270467708044,
  0x8b644004208d34d5000048805614936c005a54fad8000c08002230800295027431000cd4f7b800067328b4003c0800ae706c214803a080061f01c9e080843e947800260801ea10546ac8018030524008208008e150d588808c020980003008003e50118a08054081405d0008d880245bf81000341bcb5801ca3c053c00820801d5d046b9083a4081f6b50001488052d495bc00fe8ca2c8011e2136540224080121f0030448084082bbc00180800b47048afc807c03bab4002a082385d0008408006152b74001e0804bdf0449588030112f08003e08010c102acc4800c0801c81046e5c800c08388ed0002848030080217d000d6c8076080158f00db60804ec7eccc00320800b15069b60800c0800e350e49f88022080062bc519fc8072080194511f5e08098d153d004781a844000540a17a804e20801307273ebc8036504748000c12fdf00004,
  0x78fc28000c080153d00c3a0800c0801b3b003508801c080021d34cfb0802c01f2c80024080298f01d150804e0810a4b002a8c80102287a40042080016f2609d08002080032910768c806001a1c402082db1fc0168080326b001fbc80502cc78c02620af96800ce12a2f4001c081f14500014480a80858469000294807208009eb078f60821c0800133206e6880780641e800123778d4000208011ab000e908040059550001a27e704002e0800d85001680805012f52000300825b29000880800c03e788001203c3a4000a080356f000c9080360716dc005008019ed0d732c805a2edf300174035c6801c608013f30275348108083d50700005483660818d150016e0800c080019100ff48801e080891b00612c800e5a4e10007c081f6ff0000a88288080026901d268803e0927c4000608005bf007fa080520800f4d209694800e0803a13000b60807e08002810a20bc801c,
  0x61900000c080035f08003a90156f900e408102170001608042289ce400be73b8a0022e080035b015f2480c60800de707ea6880e00800551315bd88036139d0c000a080b70d0001f8800c083de710001e0804808033cb0067b0821808a411300002082fe0800e71001c8c8018080116320742c802001e1cc002802844c0048080bef9000a2c805608053db000bf8803408003fb785dc0800808079ab0030b08018080091d9a4d80801e0800c3100337480be026d4800080800dff00372880120800fa31ad3ec8066100006d106d788154234f6000aa1e2d1401c0055c7400ea09becb7000018800c08004431094a08072081af9b001efc800e33bf20001608024af0059648008080300d019e8c800a0801105020130801a7d3bfc008292e3f8001a15ca3c003608068b1007448800c0800985001ae080160800c7700b13c8224080385300148c81d806542402e4153854000a080735701d1608066080ed8b003d5c800e,
  0x68da0003c1774e8000436fc600024080065b005e0880380808a0b00e3c8802e0801433000bf4825808001bb3440048186080011b013830800c15b1180006062c7c0032040a18001e080422f05275c801e0800f5b0527f0805402f1280082076a94007e0806ac9000828808c0802519033dd08042080317307863480100800c2f70ce8480fc0c699c0150081a3b1000a4481448d894c001a023a0800ea20e2f4002a0800b8900c7908006ce36b4001857dcdc000a080015d2251208030052a40007404b0680024227b7000064df15c00160800119080016126ea890080080469d000b68802a080b41300675481b01481e4005e0800dd50051a881ec31641001b6080006d080063d02dbad00360615480014080dfd5003850805a080191b0420d4800608034d30013908048080009708001bb0ec54100288cfeb0006e586484002a08c240003a0800223c9fcfc8026,
  0x9fa52d000008801008026290016088012042564005c059704010e0de7100552080d2a30001ac80600800607010bac80100800be102613c80cc0844e810002ac81040805197000764805a1466680084080037716a7b080a8192a00007c080079d002c28806601f4ac0014577a3c001066e43c00180804bbf00084c80909dbe0400187e7a4c00026f06b00022066414000635f2e0006c08003fb06afc88012080982f0069b4801e97b378003c080031d004fb0802a0802a1309cb7c802008006ad0045d4808a08041150006388484325d400060106b00001e080914f00438c803c45951c00240800679003084804e08ce5f700001880183a2c480026080043f0af7e4801e080032901207082f2080028d06bd248050062ecc0024080ea110003d480640d0c14000e7aab0000ee0841d9b00009c801225350000bc080060d0111f8804c08015491ac8508068,
  0x80258d06e9dc80068684a000322ca854004208006ad011918828019525801c20800dbd0029f4808a08000df01026081500800b0301ecc080260803f3d00302c805a04ffc000a208a413b0000ac802408008e106eb5480340800fa7004674801e08000ef0798f0803c0843d8007e51dd7c00780d3d0401a60800175080074f00c9e100160c273c008c080055705f38c806a0800713009f78800c01d970008008002e3964a30805ac670fc005e099240005c0813333003bf8809a080024106a314803201b250048408003c720a858801e081771100270c805a080018d343ba8800601bf6c00020802f2904e9288006080163900658c804007c4c4017c02981c00dec87ed801c049e5b8002607399c00400223ec0050d770740006278e9000a808014d5125c2080462d2c6400240a36d4006c49d5ec00660832080012080016f015d5c803e,
  0x800623071448815e167b9c01c2b1d588004603746400560da7a0003c08035e701ad88807801e3e8007006ab7800482beb88000e54763c0090082a1e70005a4801609306000600804b1f00096080140800679004df880700801163000cd880ba0824e6500096c8504388a7c001a08271130002d8803408000c748be80803cc6112800c60a48a4000c08001b70191f480140d3004000c0abb74005a0af8b0001c080006748a5a88008026e780016d15b3c00120d312800fe0228d400760800443005af0800808016eb039fa0814e08007db0305c4808a080016708001911774b1000e100007f89f00c807e2ad0780018021c9800301bd76800a20808baf00506c80060800fa3002a08815c0804bd9000380800a080042d3abce4811a08000250797e8811c080531d00040080580806b89015b7080262640bc00e80801b6b0055bc801208040f70048308012,
  0x8001bb072310808a080026908002ef00fe15048a08052c3000c78802c08044bd036490800410f2a800080800b298175b880a0062c28001226a72c0068084e04f000044801605308800302280480024196c50002c080016102ceb882bc080137b02970080200808a4f0020c0803a03630c0026080071f004600805a49ef440078082197900071c801c08002a1080035f00d795002a080001308000354c4371002a0850383000054806c0800053132cfc80aa0805639000410804e40330c00dc421a04002008018d700fcbc80ae0800aed1689e0803c08004930ea1d88042060f2c00822d1fe00020489020012408badfd00001881bea3c30c006404aa2400960800061080023b0ce1a9000c081353100057080200800071023cf080121d698400a0080071300363c8006957a20000c01e348002c01c2d00024080871f0045388136080312d0004ec81c414f57c019c097f8c0074080075132d5fc805e,
  0x80184d2262e4800c03147c002a11a8e8007224198c00420800ed5604f2080080442900094080001f08000293f8fb900122bbd8c000608001fd0b4fd8804e0805dc701509c800c08004eb00611480120800cb5033120801a080300102b65480160800c0718d44080140800a9306a3888028080bb1f00430880324ac1bc0016c5236800980800edb00ee5881660a5c9b500000c811008009a902107c800a8d55980068080100f00e75880062ea96c000a22840800b00801231016a08843808002f9697be881300800151059e38803c080c5770025b0801208005cf01d07c80200805435013414803a0807771000b88809c01b660000c10000492587f880300800ef9006a9880aa080ea19002054802e080078b2e954880680803b2304f46880040803a1f0013208044080f8a10002a8802a06b67400240802803009ee48066036dd0001c08041350060d880de26997c013421b44401320801a6900c9d08132080931f00088480ae,
  0x8001c902627c80be2000007941640800229ddf40010080079d0030848002086b6030001e8802ad29314003608029bf001c18804202ab44003a08006237106a0801a0820ec9000134808421bbdc003608009d90723288574080024b0782d08002081607f000a7c801002cd8400de080001d080014b106cb100200800bcb0049308012080052f1565bc804013179c003232690800461fc1ac00c60800283058d7080962a2bbc00080800acf716fec815c087e5400469b26b00002039b5c00c61adf8000fa0cd3bc002a031f3800aa134f84004095c124000e080006b3ec0c88010080486b001bd8802402166000720800a3109c954802c08008e902a1dc807205cfc000100800c310370e0802a5bd1b400aa0801f1b0011f88076081ba1500168c800238321801800801a2f0008a88024080008b04aec0801e70826c019e0358780594265ae00076,
  0x222b80000c03f2480016080002b7cfa04805608000a701a090800a08013490518c48032366a2800900cf2480006080094d93010c801c08000df1e61d480b0023524004c08006f70034bc83c289862800104c1bf8000e06f74c00340800bdd24690c80720802ccb01017080320d3f4c00a202f8780124082bc570000c0806e0802be701066481780802479107fdc80060801733000fd8804e09fd8c00380e6d7400785be11c0022154338001a61ac6c00d219a1d000223590f4002a0804fa502ce0880800800191080023308a9b9008a0806e8901507c806608000c50530f8802a694d0c002e083df7b0000788090081bfd1001458801a081da8f00035c80460ac698015c024750027008001518184308026ce791c001e080653f000488811808000c1074fb8808a0808a5f00135c84e808042530003ec80100422ac000c080771d01581c803008005510112748020,
  0x81a59700176880420d880c00820800115191b5080140800acf01fdc8805231e71400302a3bc4009608002ab0ddf5881b8080778100d508822803108800c6d6d3bc00040800c5b002acc800622b55800240800c91130cb08008098ba000100800e21031800826c085247d00024880e20801f1b001584807208000355d798080e032fd40000a0801b7f00159c801208003fd012a98800c87639000080800bf508e3a080be0df05c0080080e1ad002f54804009721c300000c805a1c2db00062080480103acb480701feb1c009c080018505b4ac802c080b2d3000eb4806c64fe4c0028b4a44c00f0d3e83401c2080006b1b9630816a08c2c0500004c8052216cd80036080107b002064800e5e9330002a08005991af09c8094dd2b6c0084080058f01df94809201db280076080d82b0067ec80f6091a18500003083b40810003002e9880149ab7a0000c0800641002ed88024,
  0x8012b30b5360804e080beb7000214809a3984f0006e03d094000c2447ec00940804df90035f4800808018d10db164801e08016e1089788807004a5c800e40e9ac001160cae097000004835e08001f31214e8847c08287e10004a080220aba5c0042080a3d5000e58800608588dd00009c80182e3bcc00065e497000260812a630000d4802408041ef000d9c800608004090141d0802e035214008c474cbc002a08000290c4588807808bfa01000038800c080e09f00176080240800aed09c608809ad132a400122e9bc0002405e4580114080f69700015082420c56ec01ec08001cf0f232483b405c6cc002e08001195fe2f0800c08081b3000528800806b818008e08000df0800823012c3d00660806401000ba0800c080346d0142c8802c0800445a4f450809c080046303d31880180807225000788802a072d1c0052921cf0001209405c004e0830eb30001b08002046b7c002a,
  0x813bc1002ef0804007425000020801d350009bc803a0726180026080279d02bad480047fa70c00b408000890405fc801a2afd2802fa080224f0c0574857053093c00100801ddb0019148008202324000408002874a59bc802402d9b4001810f95c0026455c18005a08003b300cb0c808208007270f5dc080300805aef000660809808044ad000410803001ba90000a0802d1d00261c801e0a8a80004a4cad1c0076080108713380080d228080c013a82b41801a20583ec0038c1b4540066100f18036008023590029c8801c645450007e28000039748ec80ba0b6a00004e0801f0f0030b4806e08006471dd8f8804808070cf0007e8804c0800bcb08b92080080800a39048410814e08001d38d855c80060800eef0018a8802a0807381003f848036080044f01a898800605dbc400620800827543638800a08014d500114c8098082acc700008c805257ddd00008,
  0x8018130b0028806e080137b2dd0cc803c0dceac017802a7d4037e0800425005d18815608007d325bb6480120385f80020cf9548001808051e30003388034080015d03b9708048064200003e043e8c001204f220001c5c7a380002080049301259c80ba0808e730003b0805a0804e350003f480d8080ac1b000ac4804c0af53c00ea08006d3012720808c0800a57001828815408eca7d000060800e28ad8c0022080035b1289408098081e9a900085080960800cf70023cc8006681898005e2c34fc008609d8b3d00001080be0804d4100357c855a08000bf039a608004791478002408073e7011eb0800e08035ef005e6c800a0800f474856a08026080bed900062c803a0804c150004e0802a0800059080021d04a2a5008482ad6c008c080065501ac2c800a08005110058688012114aa400a275a59001cab26dbc00c024fac40012080092300a2f880b4080031d2e7b1080220800623039834800e,
  0x547e78020c0d48d00096080587b002a7c81d20800be93cb040807825a2b002be082aa5100054c8024088e3df000054801e021090001a08a673500001c8042070f5800583e72e80074328a000046731034019e08063ef000408802008001cd2108188096081aa9b00193c8004080351d008ba4803c0812b57000d448006080017b020940800e08010c901049c801e08000533c6968804208029e3023cbc803a03c5d0009008002c509f2708008080336b0058c0806608380e100036480280d176c01d615017801f206ec6c01020800edb004d5082d41bc8e8004411242000720b0ad4002e0800251080033d0079e1000c08d6c4b00004880f60800b6f00861c80c208000d3d1acf88088080018d0ef5c8807a0824ca900017c8040080072700d68c801e0810ec1003be8801eb46d2c006e080006b1da340804008009430054c080c257388c00341ea284005a0831c6100036081b208090250004848022,
  0x8000ad04e8f48072c0c1680416082e2d300006480d608002f9b10360801808001ebbc8cb080242043780072080478300f234802408002e700cb1c80c208042910007288298080de4f000828807a4107a40012080a82b00067080301f3f10001809a1c670000208046080020b075e9481080825e3700086480180800a7b10347c800216cfd0004008020890070508048039e4000320800b03017a34803408012fd007c2c80e40946ec0008080930b000fa480d8080045d0733248468080759100055c8058d0e06c002a08017e12ab238808c0804679005180806a0a24bc00567af00001440caa3800a2093274001c08064c10033e4800e082368d0002208042080079f05fd94807c08043690013bc80062a00d8001e092cdf900000c807801d61c000e080bb69003c708034072918008c081d90007c4db788009003ac08004e0800bcf020f94803608062db003630800ed3acec0016,
  0x808a4f0001a48048080085f34f7f481dc422b640432084c5430000d0804c488958001e081bf370000cc802a080094f00a398803213395400520802b3d004fe08044080066500aac880120750d400ba0850d770001008064d9c4b8003808008831d36988076080fc9b002484800608000a3017eb0808a19c284000c08011a7059064812c0806d4f016194806c1bfccc00080800aa914a49c800a08013df02427080620809fb30003a48004080051503fd8c8062020e4000180803c890003b087540800b5717ea58800808058f1000ab88004080172300213080320bbdeab000004801059612400360800223267c60801a08001e702b67c80464a62e0002c09483800841de7c000c68e56f4006c0863ded00006480d20800eb946746880469f423c006c0801c99002de4801a0800b510458e080062e27dc000a0801faf000f00802c0800e090038a8802e080043fce1e7c80300806d39000bc4803e08002f5168b90800a,
  0x80d4050003d083ae080175d00e0b4800609281fb000028808a08004a300c94480483335ec00d6089a7c50001088036083afc3000054807a8603f801440825efb00011081d428d0f8008a0801ad7038f2c803404fbe400080e9e94001c0801337000fe48018080007f080052902ab1d00120801e7100b4f08018080334100342080420800e2f00128480ae1ec54000b408038b701279881a008d013f0000288022081d7710002ac8006080138b079c98802a080134f04817480200904f6500001c8022080f27700273080180be740004e0292d4000e217fe802bc01c350002608b1d3100007c8016129e58000608068e100ec7c804a080370700119880122ac56c005a0807d6300662080b2a576d4003237d09803901bc298005a081627d000d54800a0800949003db080061a3f1c009802d80c00180d5544001204cd20001c0881247000168804e0801d7b011244801e08000610800139749251002a,
  0x24c478000c0800985031400804c066a0800d408068ef003940803c081604b001d788196080036d005a0c8074200504002849d93400140830c850000948082080062f091ba8806c0cac20005c0c60680028a77d38002c080045d00548080b808174eb001c508648080004922d5808068080010108001fd0380f100124a6efc0006080015d00b4808052440afc0014b5c5d40012080012508ec30809adde74c001a01fb28002408005650369a0800a0800fe919c3bc801a58a638001805ed48004e3dfbf4009c0af3dc002a780dc000220800ec30217a4803608051a3000ab080247c2228003292245c0046080057708359880320800c6d010ec4801808111eb004c848024167464004c0223bc004a094db000280801f490d95008024076728003208014e700c65c80360800301009b98804069bb98001ed2dcd4006e0a463f10000108090,
  0x80013903a27c801c080016100c93c800c1f5354001e01edf8001408045ef00431080060e630c00280800011ce331c8066080002b4a66e8828a30abf404da08122b300158082a611b9cc005808c5c5700003c807a7091f0003aa8ed3c0012080088303fd988006080157d1cb47480063f15600036080063d97c644802c080037300c0c4800cbd2fcc000a0801d2301455080a2080276b0013a4802a01b0d800322cae7400728a6370004c15e808000e0c7bddd00000480700801e4f017fac808c97a1940120080332b0068e4806601fa1800160255cc00a2080150b0b6838805a08016e500914480320846cc30001f08004030498001806d0c8006c0dfd40001e0801c5500092483c0089900d00003c804808005bf06c6cc80420800b992a3bd0804a080240b06f104801c08745330001a480680245740006080102b0f921882a60545b4005e0805b9700c2408014,
  0x1c06000403bece0003e08016db0083e48028080028d006c9c802610cfa8001c080d90000207456c0030080f0e30006f481668042a0006808027530153d080100806a910006f0806608000894fa8bc801203d080002aa7252400140800a7510822c80d62218f8001e03aaf400080514fc0006080004f031900800c03d4c80046080669b00f8ac801e0807207006ae081c414619800ee08032f3019adc817a1555c805a221c6f400400a755c0032080d92500016080300800239007ac080100800419006de0802c034ec8002a08000c10b80b48012065d70009609be00300001c80480800de73a510c8046845268001e02fd6c0042080793f001068817a080348b000e1c80660800089080044f05bba900140a9ba000160800f0b0724ec80625214d0001e088b171000064805a080078b00398080220804d1b01adb4800e080cf6d003920803408000f1020328804a,
  0x80003d151800800e080914002e06f97800621b482c00b4089b3c000c2398e400a20801675002c008030080019923dca0800a075954001208001df01bdf880c2042854003a08025bd000c30801807d4c0005608021730bbd14816c07cb5401be08002510b20c080de081aba90021048288080025713a59c815c0ecc8c009a29e4e800061779b4005408001af026ed4808a08000c12621408008080954b002770800a087b67d0000cc804a02e858003c08024f70186b0807e0800cfb0074ec8028078abc0014080144d00f34c800a081c1ef0001f880c008011d70080e8803c080043f00fff080020805c75001924807002be54006e082e75d0003108030080099b00355080120801f7b0008fc80ac0804d8d00174c807e15199800ec4b75e004b407cb18004808006853af9088054080000d080002f328801019a081be87000094800603bec0001608324f50001ec8014080c0bb0002748006,
  0x300c3c00680e6824000408034d30073d4801a0a150db000008803c080052700572080e427561800dc0801709000ae08062080d1e30004c480180811c3b001e7c803608009d91c204080160800233080025101827d000e7ae8f8007c01fc8000360800eed5863d480061621080020056978004e0800a99246bcc806408dcb4001a0873b00040080004708000a711c731005608055e700047c800609dcd800584bc2b8005c0802a550043308018085e61b0000e0804cadfa48003608030ef04faac803815ba940256080035502664082ea07779403e8030744003008005171e5a24801a08000bf08001670beb5900640802a6d001140801a0d630c00280800e4b00113480240803acd003f848018139344002c0f5edc000a132d68003e0e782400220806f9d006df8801e0800097024474801a052a080012146f24004008001990361bc80a808003351b687c803e080015bbefa18801c,
  0x41dad400020801445008c8080340fa278000e08d302100001c803c080023b026c848048081bbef000104804e79d918004c12474000620804f25006844802a081e347000fb880b4358240004008001d300804080c22566fc0016080075100f1508018080085d010e60806005e3e000300800e3505f04081860807a2300041480660392b8040216eaa4000208000c705a8e080240b55253000008802e08097b7007ee4804a080046347d84880660805705014474809a08048e50003d88008651598002a3e95c40072080986b00fb2081bc080024b0d161880060821eb90000ac825c0ec1240002080164f000ce0801c0237d8006e08000fb080012501ae05001c085c38900003c804e08001f7026dd88006164ba4005006bf5c00180800de503b0cc807241d088001c45a740001208000e31787f48038080a1fb00037c807c9089ac02fa7218c002d008019a9009ba0808008008bf544360817e,
  0x3207c00448acfac0042082344d0010d8801e2d4fdc001e073ed0004608005bf048b1c8006080026b04a4a880381446c800160d21d4000281c898009008025b1004fb880064caee4007c1a073c00021f595000340800f43005ec880080811527000b188016418374001a3b3fd8005447317000120800da3264cc480a24b01e8001e3eafa4000c0800f6701376c80d60801a93008bc880b6081982b00008c83c4080233501634480126fc630000208006fb02432c80ae080149907b850809008008150a6010802a2b8314003604451003ba1a153c00340801fe7007d7c80060801a2d1d0ad8800805a458004602046c0020080007105026c803a0813561000fa880020800049080031d059bb500220800665cad7908018703f80003c01c12800722daddc00202992b40064083c7b100008480420800d3f00fca882a65055240264,
  0x2a8700018b416e000501c70c00018046a3000d0080004708004b1086d31003206cd54007c08002dd00789c801201f6b00006080009701d30480240a728c00723059e80128084bd2b000278805e07cf440002217118007c080030505b4d080a8889260007a4a927c01300800c2f00138c8200080b659008084809a080169700742880ce080013900d69c806401af04011c045e3c00460800d2b00513080b40807af5010878806c1cea50005a43767c003c08016ed00cffc80140801bd1022814802e0804c33017040804a06355c0024081fc0900036480ae1057a80024bdd3c000c00801021001540801c080156701ba9880200801aa7090b78805a0806faf00035c838e0bbd2800a20680940282100010f057cf080440801f510007488042095a8f70000348078080007f02117c800a8578e00056080028311afc48024080e1010005b48076362dc000f6,
  0x8923d700001c805e080204d13a910801408010c9011408814a02522c02aa08007c99cf180824c107fb8000e066854001c07883400300743040066080052940ec7880500984b8002a16e88c00280811a4009e080076d0d04a881b608083e900918480480800097080044902b7b500be08005a7002df08062082c0090000c4803408001af077d6c801808395ff00009c805002300c0042088311100005080220b99ac00180801ca507755c808408000610936fc802602bdd8000a01af64000c080fceb000c6c800e3cce2000ea021344027c1aa62c048c08001851063f4803608068e1022250806acd827c002a19a3e8008437c4a00024025068003808092a1000f98804c08024b50397b08008080a105001600800a08001a30613bc80c008038e107551c8014154d5c002208014210018008006080028d07fbfc802a0810f190013e080124cc14c00306b69640006,
  0x834967000204810a08011fb003140802a08f79b70000648064080073700d1c480780805a7f0012fc800e042d480046051bdc010e0806371002f1080540919c800140800ab5018ca08024084b6bb0001a88082080052902efbc8116081c5290001d883f00801c33053818801c08000d3024e7080863e1f1400240800a7b0025f48010250cbc006208084130008a881fc0749a000180800c410037b080082227600012081394f0002bc8012080044900e288808e82736400a408065ad010444805808003df0054b480d85fcf3401280306440022100000d0800017300001404a132fdc002e08005090d72b0805001ee300160937bf0010e37cc7400480399240192acb4e000e60800aa9001804805e0802aeb000be882d208047870127b4804808204290001c48010080116f0446f4805a0812a5b0030308036256bfc0008080049304f7cc801e080052f89bd6880340800d1f0021f080320fa5f400c0,
  0x800dff2a993c851603de48031e080a4c300882c800208148f3002c98808a0800b1100143c8058043554000610ae980014282250002e021cb4002a023f4000060800e09017db4800c1a1ef4001403f50c003c08005a7072344800408029d700096c8008266f6c00782a1db400060800f0b007b8880180b9608000c08014a1001fa08006080a1e30006a48094234834005a4b95b80110080134f3091e88030080cab5001b688090080080f0901e8812c0295c0001e033d6401fe08028bb0560c882e2080aae90005b481620809715004780802e8a6a74008439cf3c002a083bfdb000108800e1514d4007805fb34000409378c00a80800f251abb0c800c081c9c00480800a8b03633c815e08001b103fe008064d1c628006c0802d430b60a0801ea5177c00060c574800141e1d50004c08012d1003468809c080472f0049208066,
  0x3a5d800687a5f880034080067f2b494081221ff2ac00a84d28ec014402439401f6089fcfb00001882f60800373005534800a0e50f80008093f6fd0000288022084a929000084803cc39ec400060800b5d003de080624223fc002a0800427023668800a08a936900003c801e029ec800440800305133e10811808000df06bc40803cd429f800b4099d2000020804fbb000974801608001a3349e30801e080077365fa6c8062313b7000e80800c6101b360836c0801a87021d388078060528000cae60000014080021d0565b880180583e80030146048006c0802fab00d430801e0800277332b9c801602a7c8001eb149d40044090dfc500001480580800f290015fc800ea61e880006080025f724234800a01b9d8000c100000708000678cfdc1008039d2400028087990002c541ad800944dc790002c080f02b000158808a294e6c0058,
  0xcea388002a080010f03b954808a04f4c0002808039bb00447080901780b000260800d2d0017e4801e0800337164d98801c080368f0013b0803036363000f608005810f126c82b208c07bd000060828420fb78007808020b1000a8880d89de188011e08000e9721014809e04b940002e080230b013a1c807213de800020023b40009008040bd000ee0805e05e6a40002080020b4160e0804808005ab00b210802a0801dc500430c800a0d7b0800800800295052478804c1b37b0000c217c08000e0800bcf602dac802e7e9b40000c09463cf00001880ce22f174052e05f290021c08021af011888801c2bcd4000420800097059a3c800208000a7831698807c960e40001201ad5400320f6fe800100800e9b027558802c0232400012a3e364000a080014b17d6a8802a130ddc007846c3d40026056c980004081174f004410803c,
  0x8a2ef3000074800608aa57f000028805a4dbfac012a0807a270005d0806633264c008408000ad023cdc819a08001a50794a8803c080191b03227084484c2d2000200801cf9019d208034adac48001408037d5002e70800a08001cf1ac72480440800683003dcc8030080a2f7006e548070080006708f55c8078080686b0004ec81160b6b88001e09656f100001c807001fe3c005a08013bb0084a8804408001cf00c280800c0801d39003548802810000e36fb418804835bc38008c0ea07000580800fbb00f3c0803c0b2818001208007cd836afc805408187af000d7482720d3498036a08051b9028b3c805030cbfc00ac0f750c000e08019a902d830800c0801271337ef8800ccf5480004c0800a933a2978804808006bb0056b880a208009eb12cfe481a40801b230029ac8062080028d022cb880129a402c00241a1a3400042c9f94004208004a98a3030802c080067f269ca8801008029750740288038,
  0x84eb690000fc806897e40c00a60802b6901f3c8803604ad2400501d9224005430bfbc065262c4600012035ba4004a315f2800825a40bc007e080025701ec18805c088047900005080ca7322f400a8080017f00a974800e21cc1000540493e8002a066f4400161a80080008485e180030080f18d001a98801e9919c40064030d5c001e08010390d5e88801e08018c7000ef4803208000a70f8de8802808000ef080040f012259002a08004cf03797480620803bb9029c30807c08034130021a882c408002d7080035900b4f1014c08006a1646c2880e2093534041a0800469171000801e0800ab500186c805603a9d80012031f0400240814155002324806a0803d75055818801a021afc004662a318003c0800989b86aa0802a0802a250223a4803801af44004208007cd20c758807e08dd2eb000014801206def800724878640016081a5690001988032,
  0x80074503d384804202c5d8001214b544004008004bd008d3c801415149c001c026214007a0801849010760803006ba8000460bebcc0032080082300e150813802d6a0000a08007c347f73c801e08002ef29ff1080de08020110ea0e4803608015b501681880d8bfd258011408000fb23cfd080120b181c00180801145031a64801408002950a874c807008005cb04dfac80360800e3b0010c88078a493880002080015115a00480d60432a80078126408001a080173300ca1c8280081213f000b04815c080015100c39c807a080002f08002e30c951900360806fe30003c480300803a2b004d3c800601f4c000106b0820000820219000060800b23072ee4802e0803d2100f8588044d8a0a0000c07b66800a6080658f0056048050109a8c005e0800737c36d208036080175d00c87c8020080022d014d5c80302e0bec00160800a6100f078800801e60800660813fbd0005b4807c,
  0x1320e400120c0f78002a08003df09ed0c804208004070479a0807ad78d44002a080380500e7988012080371b02b6e481b0080f9a300056c800a080005304cc808050080e8e10004a0836408a4f2100001880620808a5b00049c8094c182c400c208474800de08017d5032324803a0801b9d05abe8810a0d7ccc017e080d9b5000258801808370450003a88054027390002004d17000222519040092080cf37001f18808e0952c3b00000c80d20218e800c80800209d6adb8801208083cb0010f4801e080064d1227f8800a18aa4c000208001df0165e080600808da7003ee0800c0800f251fd30880a036c6a8004e086bd7100015c811a0804e85039cd8808c10ee6000121404440066705a3000d608008c3056f1c83d405d9a402940806d3900092c8012090561d000010800a0800fe93975e480300b6274004e053b800048080013900e5b0800e0d51fc00220800d8744e0b0801a,
  0x812ac70026fc8036080219503587080600800f6720d9b08040083e36b000210804a08aa01700001c804238d338007602067c0008080094300abf480223a8d980008084a6cf00005880460800065035d6c80d4080120d06310c80c608023e3036c888214080100f0a7d60801a0d960c005a0802485026db8802a080143b122b3c80481b7864000a080546b01c8008074033388000a12654c001e23b60800300386b800d4080002f0a6040802208487810000cc80aa0837493000088806008181b10000c8801c0802dd30068d080b008003050b9770809a080164512aa9481fe025ce002be0809c2b0003fc80140800277b3e444806607bf500066080f60b002f9c801c02424c001408013690199dc801c146d240032080048b009a8881380b6e3ff000008822622f44c015208092d50066f880120801a5102074480340800cb50014dc801208002e701e9788038517708004008002bd00ab488002099cdc0004,
  0xf24780098080551b00039880120809b2f0001fc80163243a8000814da88000c811370005e0f1c74004a080026b026060838e081579900015c805c2d260c017416f83400a6b90c2800180ce118007e7be934000c0802e6f006d74800e0800133155d08806a08001150182f48174256bcc010408007e10070048106080310900aea880320d743400725053a000100cfb40001a08b77bd000014805a080122b001a18806408005cf007350804a6beb640064081444f00017481b2080218500193081a80802581006d8082a00853d250000c0801a0800053080046909e14d005e1ea350000851ac400024280768002831009800f013add8000c084e0670002d0800808011631635e0802a0800d013595e48070080027708003350096e5000c1cad84005408008ef00206482820830b8004a0800241048b2c8040080068301074c802c08002c500d724802807d6340008,
  0x8000b308002d7064cb100960805083008514808c08378310001ac80ba0801a8700df4880ae253acc01e00fcd84039c08069f700617c80220800265aa1ba080027cdbdc001c0805e8b00063c80260802635087a28802a0802e93015164801208001610924a08028080224b002c10806608018a700dca4800208002390083c08064d7ad68001217cebc001e10ad78004808015410094f880380a90d800a0080721700061880360805beb007aac804e0801a9304deb0807e08007c3068a5480aa0800c6131fc008028080102b008fd0802a0800b65022704800e08001850199c081540801b550630188042080103d004434815208e3700022080c7c01b00802113000ffc810208001a5080051b00a2d902d00800377089a78827e080032903587c802a0834b23000298801e67b724000cb664d4003c0800599022aa480060800137080018d05b40100040800355017928804a218494001e0a0262700000880040e68e00008a2fe90000c1beca80010,
  0x75aa3400382e3f4c00180856e33000124806408040a3007974800831834c005808033cb0005dc80680bceff9000004800a080631701a2c88006339d5c000812f0bc008444f3a400640823125000294819a0801ab9000fc881020803eb900791c80541f051400120801f0100b7e8807008030a30038e880080807f43001b58802a080026531dc2c81aa0804b49029f50814a08010692a95bc80040800dc70035c480600808249002c9480600800e2f0062c4800610ccc8000c01b6f0008c164f9801720813bc10002dc81a6781f5800c411c6a000020803b9b027884800a08003ad61d568804209e2c5900000c80420800fa70366c0800e08005936f545c802a08003f108005bf009bf1010635d2c4002a4ae95000ba01b7ec01222dd31800b8080079f8f746881ca08003734f9a54800602b26800106930a800264ec2140088080189d021b94804a094a08002e09489b500000c8006,
  0x9b0c5500000c80120800a31021ac8802a080091d104cc4806008001bb02ab34802c08002f500ef6c803a08ff28025e37436400de0800cbb004380803608002332a19a4802608285350003088030080146b005a2880540800445009440803008119a70003e0801e0800047080017f0857e504a40800fa700d44480400802d40042080319f077f88801208000c5080013902d9fd003608415db000048801a08008ad03f40c80220a43100096865194014067ca5c002a2f9b70003619f144001e2cd8380036080098f006b2c802a0807663000c38800608005db039ea4801608021fb0006f0800609fec400320800c5b00c4c08064266208002c08044db0026e080789b7f1000420801bd701e4cc80a6080187f0083a0807e131e74014408058df00dc5c812c083490d0001ec830217fe0000f40801c73001638805486d510000208007d3001d8480ae3a00100024080bd1d0006388018c202d800400470e8020a,
  0x66a180001647403c000e63a7a8002e02ff1c006230a44802320a7b5c023c0a7fcc015419b924020a024a80017a08002e3037ac4810a3dcdd8002a0806bbf0038cc805a080067f0241d0800a080157d13419c803208423a9000118801801e71800060816ff900024480b40801b8300132480281b3f3c00020802329007700800a083f1c0062080007f080011902e0b9000402fbe00038080020b0108b08004143268005a08011ef00630c80260801e2f0009f880b4080115f001c40802806573000744cd96800160800d8b07254c83ec0d5ea40004080033d266a3c80960612f0003e116b9c002a0802b69051800800a0816ba10001d4800808005cb0086248274082b3eb0000848086db38a8002e0474fc000e046ed0001208030e5023a14800a0800ab54601b8802c08094630031a08042080014b026ffc80c00889bcd0000bc806c0800d81001a548004,
  0xbe5fa800a20eb4040170085fc810000c4801249ae30000a1e90240018080a2130006fc8018047e740020080060d0ca9cc801e083c88700014080160211d4006008007270032c480980800d131ac2648162089c64700002084960800685385044804208033670091b0801808002bd00c900810a2f3984002e0eca90007a0806fd701e0a4805a081698000c1b5db00036aa19c4007c080085300555c81200801ef70bfbbc811608035510049008004526fc8003c080045d10d2808026080003b47c1ec8034cf1344009e080166906f1d0807008857470000908032080041b049f5480280948fc0032080e75500434880300800727033ec880586c8ad803720800fb3005f6481b60801c2b05ab288098086273d000208808e0986457000024800808101f900143c803608172030006108028080109300bee0803c6d3a28008c0801979008b9080b20800e351e0dec8026275060000c9788480024,
  0x818d450000f4809c3e6edc01865a0cc801500802ba9027c68819c0802a83009e40800c089178001210c95c000c07d004000e080023b0412f0801e0806b9f00f1e4804008007db353d54805a080cc4300066080425c17bc002008becc9000014800c080594b00fdf480a20802e1901b5c0832e08026f502c3c4802c49f664006608000a302fb40811208009f5040944800e08003d100700080100b96a00048080049d02d2d0801e0800305112524806e080338302a698802a08043c7002084808e2572f800242e2480001e0800a39008cdc80200802f810225048042a54480008e080385701d6648068bc5d8c002e0a99980062084adc002a0825349000460805a8c0cbc0058113a6c009c08008831e3bf480e60801ee300140884e0080a4c3005ab88142552324001a080044908006a1004c41001e0808e5100e09c80580800fa10031d480380844b13000044803c08004cd0c0fc4802e08012b301bd50800c,
  0x4566c00620835a6d0000508018030580005a0801d5d00799c8018b2de6c00420680c8001202915c00340803c0100243c805a05eed800a403185001240a408800de080bc99002c9480b608047dd003a6081660805e2701ec0c82900802f5700586c8028080033703561c80200811bc70018c4806c0801ebb10ad048006a6c240002e0800af107dd8480021638a000703da2800128080049370945081080800df3025e20805a17bd84003a08023530623e88014081146100281081d2439df4003608001b103234080620803749015b44806c06b95c000a09c690006601a874004e0800cf10027188048080264b0096788090049cf8000609c75c00660801091019ce080442a6ef80144080a0b7003770807c07a8f8020c08018551f160080b208003a10239c4806c080004f0800167197e7500f608102170009a880b0080143331148880305dfbc8001670e48c0008,
  0x80013700d6f081ba0d581c007e080003d080004f0bcac1004806c4b000fc08024af0075188036080042d003f54855e080078d006ff08032080d289001c9480160d6080001a0873099000064801e081468d00109080300a3c7000420800cf701083480be0ab87000060805cd7020cc4800e592558001208058c1006b3c803a080f8ff0000f0801e03e72400a808002e3102fe4802c0801733001d3c804612a080007402a808004202129c0054080146b04e47c80f0086b1530001e4802402cb0c00a801a3a4003c08012712759148094b61534004e3cec28005c080002b080076d07a30100be0768cc01ca0806a4b000a30839a084c9c00f008004cf136104802033758c0096081058500457080780bee800010097260003609be98100000c80a80800b8d004efc800808c93c0060095f4f300002c800421342c00b60281e0009a28c2fc00c20800ae70045f8809a,
  0x8000470ea7e0808408015670019688044080a475000230800c08211b70002c8801208002a100b914805e0807a9b007ed880240b04f00008080007f08001673758010004080e84b001818803e0228ec001e023cc00028080006108002410357910086080468d003b5c802204aca0009c08018670c0d9880de19ca940030181b9c0272033238000408001334ecea0869e0899a7b000074801266800000b408688010000c880344f41f0001a091b15d00004c804857a9040036085611f000100801021c960000e08061cd00794c80543c281c00100800c5f00162c801209a2a8005c081de150009a0801c0803c710190f8801e0805e73002a9c800c0811c23000594804205d9300020ccbf90001c254fb8001201b054001e0800c73001b78802a1e14dc0008148f3c0010080682d00069c803c3d51ec000808023ef0165c4800a080417b001548802619e8e4011808016a9000a8c80b6,
  0x377e4000c08015cd00171480ca0800cb900d758800608001c9201c3c804808010af0016a480fc0800503655d1c804a04fc1000188ebb20024a080662900053481a408001852a5f3480200e6e9c04964c85b80014075970000a2a42b4001a0f0b180012080af27004ec4802208001c9008d00806208008e913405c801208006d900590880664b0e9c000c080602300ca0c8012080247f00faf0808a0803ed7000b1480284fdbec00b6184fc0003c08184df0006b88040080013d08002390b4049000608001a303a14c802a080011b014148803c08029ab02edd080a208000c10315e4802c01ab040018383ec40024080052700c62c80ae1d950000a20816a5f0000ac800401d4e40038080264b00c41c804208002a5080045501054100a8056870000a0802acd0018cc807a0803b7100728880120804d8d00654486120803d37016e20829271dedc00a201fde80042aa15ac00200844f4000a,
  0x80ed4100672080e6be57e4019202d9d00070084d00f000090803679dea40024427344002c08013af003e3c804c24db2400180807b3700bdb4802048e28400220e5a28008c08002dd004ee08046080011902ae4c8054080476f020dcc8006c1ab200024080822500304880720252e40018080001d16b39cc018080818900027c804214b23000182a7e60003c4c63f80120080302309157880a202744400260801e2b1a9668800c085acd700004080300808885007c608016080032b072e948002359db0002e082dc310007bc8054306564003802f24c006c080b9f900016c808289da2002e40803c9700086884f8b472880034080015bc2f0408026c3f51400041228ec00080202f4004e5350c000120829995000784801654c81000080c2d200040080013708003ad00e221000808095e3000190805808000670283e0803c9644b80002,
  0x2b20c001a027dc0000c6ee3580004114c60001a08033fd005884801208130e1001b98801e0534ec005e074bb001dc53e04800880458880254543b20001e0800ce3104dd4803004858c00d248092000240803259000d8882b2080e7d70001248058080008b01c3d4803c06f18c0002080018505bfe88030080017500c928805279ca9400680810c33000404800a11dae0001e3b312400600647c4016408004d541bdec803a1efe58002a62c1cc004e08336bb0000a88002080628d0081ec8154081813d00030c83a4caf91c006c08000b50800175101c75005808001d32bbbf480f27412d8000a03d6bc00b4083be1f00030c801e08000530800059064e61000216a1f400124cde48001c0ab3c0005001bc20002e080314300087c801808002dd08002f5038425003c081ca3b00015c800604de500086081a681000e5c800a9acd700048,
  0x8003f1009760803a32607c000c0800377236d0c80d20800e7518dc508044080033708003df007059002826a138001e0800d5500e4fc805c080122b12cb74801c0804963048d14805091821400460804c0102670080620808341004fe4801623faf0000e7860ac005408006a3015b14805e080637f00033081200a2d50032a028c4400020800f4303857884ea02e3740020c828d400160803e8700076880320810f3f001f1c805e08001df02c418804a439a8c00300800a13005b7c80220337e0004e08006bb004d6480020514c0007603fe4c008c08000c5122f6c8006081cb230000b0809c156a28001e0af8dc003601ee90001008007790514b080bc080151108fdf8804e084953b00008c80044c236c0008083674002a03a6700006230e240064100002f38ba948098080f13700031c802a17dd28000a080166f006024802c08022870252f4800c86d2ec0070,
  0xc8c64009c08007e116394480e6074140005808002e7019ad080600315300006085c0db0000e4801a53f2f0002a0800337091234803a2006e8001808000d308001eb0466c9001ac10d2c004e3c251800a0081fff7000138802008086750011088004046d40000608009eb14feec80629271f0010e080095513903c802848edfc007a0581b00004080127d00f378801408069bb01c120800608001331853bc8012045cb0003667241c001c080038b006aa48656090d2f7000020804c0748c8032a080037100ba6c8042075270002c081ac69000188800c0800565008480804e09772c000402028c002a02b008005607fc4c002a522fc8001e080060708203480580801a3f06318c8032080026b080031301a6a9003c080006b080008b3a0fc1000a08003d708005f3008305001e080480b0020d080a4725c780082080b89300063c80125f010000140800ed100113880128d3ca4002a,
  0x806caf00030c802616ea60000c0800cf11e2af884000858c1f000318803251857c0004080006b08004c1071c1d002008008f50046b4801608010bb054210800608028ed0d3884803608050fb0054488038339da80004a04d0000ba0802bfd001614809c0462b40030a9b62400600d1ea4000c022f7400680bd84030000048024150c5c02940802ec1002fbc80ac080040f003bac8030081234100021c80f0080044300396c80262950d80042af1984001c07181400920805149026c18805408001150182f085a00801a7d000f708012080496d008a5c8058080d4b10025a4800285c7f800040801b6b01b57080120461dc003c029ea4000208002510375b0800a83db04000e16ec8001061b3a1400360ea1f8004208000df08002f503de3d004e080012501b318802008005b3ae1d48803a08006490ebcd48054032f0400b0080383302864c80fc08000a309ffec80fabd6b4004fe,
  0x45844009a0807183001728805008058d3005af880540802b1301b41080721319bc001c08034010005648026080a289000188804608002ab015e1c814c0804603004ed481bc08010af005c74800a268878007e448af4000c0800445b62cbc80566f17f800dc0624c00144080d9f10005e88002aea56400b808037490006fc800208003fb00c44080be08001df03dd4c80ae0800e5d152ce880060805f270007bc8020080069d0422448012061d7800180806faf0105388010080043f287508802c08017b30024d0801802516000100830b3f000300808608009e300601480ac084e7c000e0802e0102bd80813e39895401480800ffd000f3c80ae088d7bd000048800e0802291005d7480b80800185080024b01f5e501400801de1004cdc84b6131ce00016080003b080028106bb5d0026080062b1f6928803408034a5000b40802a026b5c006008434c30000e4802c4816ac00120800cb3022c90803c2480d80004080039703d8908042,
  0x811f39002108807c08004eb00a1a0801e080315d08fc7c80502ee3dc0006080116f0016488028528a9800140804b1f0342808012080045d1e41cc80120a1888003672dc3c01320837b9b0000c8814a0ab0f402d4080030137fcd4829c8b834c016e0804e6701e50880a2602674001c47742c00060816145000750803008017b9004b30805a08265330000e4807a082b0ab000068800a0804e85013adc807201ce90001802a2a0003e0854625000304800a08066eb0051f0804e03bf7c003072ae0c000e18ce08000408001eb00c090804a0802333024c1480a008035e702f43c802008047050030bc81ae08108f5002340806e08000c70800167066ff50012046840001c0802a8b01df8880260802077006094806608126ef0007d080704b2bb0017a080243d00092485127de19800640802351000b70803608000c10908f4800c03afa400902091b4000208415930000c8800c17eaf00012,
  0x805c0b012e68800a0802b4b00b4cc805001c3ac0006730028005408015410028908004019ff8005c021c50000c0818125001418801202cf74004608001011190b8800207382c031204ac80042409f1380038080f3d7000158804272ce8c001e44243800b445e7a0001c0a37b80002080157f005fb4803c0b309c00220806d5d0016688024080009d44b1a08044040d4800ea08ded8500002c807608003d1005b68804e0800175048b4c8002080006708004c1036e49001808015830430e8805409ac36f000020802e080000d080051712a7350014081a995000bd4801c03eb2c002a14e4d0005a341e1400d8080044900b1e4819208017330233b882762f130c004854c594019a037e68004c0809ef90003c0819e0809b1d0002dc801ac3e510004e08010a3060f94805a0801391002200800649160c000ac470a000420803067000744804e08c7c00074,
  0x817e250004208054080d9eb00079880200cad68000408013af0643b0802c1571a8000c0800a3d00c8c080ba080002b9ecadc801208117ad003ff8804c080010f080035b0240f100140824c3d0000688060da04f803000513f80498085b3fd0002c8804e080b947000634804e0802e6f02d640801206b3ec0034080194902f79c80180801091280194804e080800b0001c8800808172bb000c58801612ff3c000c080147109231c804e08dd6800201c985800cc0802273080aa0803c220ac80028080038f02383880360800a7f05e8cc80240f7b540054080092f2a7f1480080ecfcc003c080283d00a42480964d64580004080183b005ac0802401ee88028808000974eb8c885400800869002fe88096080037111a87c80260264d0004e080089f00430c8004a8fabc00060861c0002008000c50b9f0080360802e570032cc808a0858175000080801c081e63d00007880b608081a700028c80166f24f0008c,
  0x8003c7016110802c0d541800d00e29c80212554e0c004008024cb013d3480180800905005f4c800208006d9005d208022028f5c001804f9ec002a0ae588005408006110086708008080771d0025a0800608003d70146148016085818002c080110b0d53b0801e08587cb0000bc813608006a3013d2880304703b802c4054d8001ce16f3740008049a84007208008050ebb5080600df4300022409b540038ccaaec000cca35a400600802527001094803608001b70e01f880340800d3d2b0bf0800808013191213c0802a0bd2b59000004800a01d14800266804bc003c0bdf34001c080316100083480f208006ad22ce68820e0996efb00002482c008006a3011f3c80fa080a4230005e88020b0b1380036080c55f00034c80240fedf4016c0802a1d0a69d4809608811000660801a0305ee0c8008076e64005e08062ff019cc8806c507a800030,
  0x894951000018801e058b0c0014080124102662c801e088124d0000388004085b799000090802a080033532664c801aaa48a8005e080577d0004148060080366b0010a480aa1891d8005a272c5c001e6692480034080962f000ba080ba6fc86400540802291002f4c809208146e90036208370080253101668081a0080082342f4c0824a08052c9000654801808002230800745009745001e080006b1a72408096524ebc00620a05b00028080015d40e60080203c6c400012080625f003f04808e0ffd8000902103600072860e8c000208041f90005088010080199700a488802008047b10005a8802a0805ed9014a04803053adfc001e813d48006408011d10127e080da146194003001a8040016080098fba59a080a404bb480006572d44001603fba00098080043f019d9081bcdd1c6803a80793b8001c0612900060080070901e09081b80800f430d23408028,
  0xacbb8000a080031303e9c480020f94f0002e0800067227ff4804a351a40002408c81a30000288094080263f0bfaf080b00801b2f05bff0811e080038b195924802c192d24078427438c00427d4390007e021b4c00020ef7d0006c020788001208009d9854d44808403b59c0046081ecbf0003c080260804f0901303480060800ad9113f6880100800065392718801209cfb2f00000c802c0830d5100004c80340372b400240b5a0400a2080028735a888803805bb3800780801069286318802475e4d000880800209080094d007da100261cfccc00520800f07006db0801e0806901000a14800c08004491d0a0c80080a0bbef0000148054080144504b274804212c820001c3d5768010a081ec3b0009f483780800fd10010fc80fc524fd403ca08009ad1a3328800e06bb4c0048127c6c00e8080013908002330140f500440804ce1000514803a080011504aee08014080047f00c84880a0,
  0x80028d00c198802608002a500b3e48018080051b00a7fc80243bfe5400340801e6d03ca8c812608003a108280082cc0800841098e1880f4032b80001e0801c730074dc8068bfa64c014e08010e7002a4880420803127047d54800e0829a530000e8804c09666000020891ff700008c80122dc2a80042080f4db0057d480045e2a14002c0804c570012c4801208058f100a1908082080002b08002590a599d00203816bc0010807ccc006801b08c0078080060d006ca4804e0806b0f000af0801cb9fce8000c01a9a005f404b13801f8080008b0985988006048b94002609adf4f00001080640800427134b988026080027708002e7025865003c0936ac00b84cdd0c005407503c0060081d8cf00116480c808110b100227c800608003df6ecb70801808001f305e000802e6c80f40020069de4002a51e3b0002e24dc2c0008080056521bb54805a09217d5000010800c0800a850015b88048,
  0x4c46140022080188f015d68801208023bf0174e4802a080014b05d3308012019f8c0050840ea4003c0c2e8400ac0800295092ebc80aa08491d50003888006029b64002a3700780022b89a7c014a1b35d0008a080064109839480082833f400460800239019140804a085995d0000c480640801a2f00ec3483960977fa9000018800225fde400c4084c1ff00003c80323291c8004670146c00a8080138b00351c8138385be4003e91f180001e0800b1515083c80967bb3c8002a081cbc50005cc8012181e20009c02c1b8006a083813d0002f4818e080143b00a2b8803008021b3020288800c082063b00020080120801cb7000c94800a2445780062753694000a032bb000a21800007d47a74800e08000c50d39d080300641300030079f9000720800083023e54807e080024b0b63f080a80803c1700a8e0804c080009d16f818806c0801b4f01dd90815c,
  0x50afbc0010294bac006008006c501ec6c8032080652f004df8809408ef50001a08029690008e480820a4ec8007408c5a61000050803602fdc4031e0ab328007e0bfaac048c0bc22400520aeff000320838cd700007480040f984c002a0800b8960ecd0801e0805029026f34803202edb0009608005990d32d4802808004bd02315480180812af9001a9480300800095080023b01d55d002457bd24001e081bc5f0000c080a408011630073a8806a290c940032080a9370001c0804607866c001e0802113002f28805008714f700006880160804e91001a7c803006c7bc00362cb0200006080467f0006b48212031af00034080543b003a98802a2cb98c002a60b2e0003c66b9e80014080022d080035b01e70100420bc23c01a21348f804824d5d0c00764ae278004808022730290e880ec19a92000ae0802f2900127480840817d230001948018,
  0x676ec008a3c2a18005c080003d152b608052080044500c80481b808204eb00089c80100800e091133648002080009d0850e88078080160f118118800a0b430c005004757c007c0224c4002c2246b400a6091a33d00001881fa080021d00a4748228bbcd5c000c080539f00031c80a801eecc0010034cbc006e0294800084025148000a08097930100a4801259e740002c01fb68001604d0ac005a08000d30800119083089001e08280450007a48090080006d2e6a3480021319d800fad7fc9401d620e0180336080130d0018d4802e080040f01e0c08056080458f0058948004d77564002a0d1718009002d28800a40503b0010056d5d000ba080033b175854805008003d100a6cc808e08012530ba1e0800c04ff08004a080042d00c284805208001a5012b10808008002cf012f108022081e5bd000b4c8024191934000208002abae2a408012,
  0x8000fb6efe44805abbdb3800360d21ec004e08006ad01c2f08036080ade7000d2c801e080332f01db0880240ce5e00030ac380000062330dc00b00ba554004607b138004e0800dab001a4c803608008e1018300800605cb140182038b70007e08878f50000dc805408050450080548064aac99400bc0800f4d01522c8042080b46b0002d883ae0800823001cac80182b48e400c4080003d080015105f76d003c08008ad0276b48032080139100bd8880760edbdc000c2ec9bc000c31cb54003008037d500855c80a8080273706a50c819a1fa63800dc0545a00006080c02900053480b40586d4007e0ac71000140801c8d01dc6880900804b3100843880f40801f1b0129c08056409dfc000a041880003c4a164800680970a80022081844500072c80d4080158f0151dc8196080114505cb20802008036af0026e08016083dce1000204801ebc6c580006,
  0x18126c00120807771008730802a082bbaf000b7c805a0a59d800180b9d18000802d8f8003c0838dd700007080100801d1b003ab0801a03f16c0006080116941e5b0805a08204a1000cbc802a071c4800781160d801840801f9100de3084f40801b4f012698801013a928001e08035bf0055a480f8593384005a080022d036a488048101fd8000a08040b704b48c80263d4f080016029cdc00060800851671880801402037801e0080e23d000488802a0800c91015574800c0806e81001f3c805e2450700048082db650005a080a20804e350025d48002027368002204494c008c0804eb50006d481aa080363100173880060c469400041039a40026029218002e080279d0008f480840816cdf001e3c80540837f8100011480081b0c94002e08009070034b0809204fd5404680fa934005a0d352800126da09c000abb0ad00012,
  0x1cec0000664686c0054080f535000114805682b6a000ca025b8400203bbf6c00164ea6e0000e08001cd8cc63c805e080113901a4a8817a060b1c04285baeac0202080007108002b3058a41005a0a1ed40024080031d046b2480740808b91000a64803c929bf4000c0802635000e84809425a724003e080006b08000950343a9003ccf4c3000b2080521f0003fc81200814ae9000354800608005032f5200801a084584b0002bc805209f8e8001202d7bc00020800bcb0457008010080179f000ea080203beca0000a0e6b2c00b60816bf1000760800676a5dc001639dc08006808067cd0004b8803c02cfe0004608c70c019480053c0006129860087413966800720800a756c4254800805bacc000a080babf003930804e027d8c002a08000ef013b00803e087026d00004c80064a38b8000c08010910055a0800a08013ed029e14803c,
  0x803ec9045210800208000a7138a0c801879be9c000408000df0800119041905004808a84a50000cc81583422e400340802ff500e844815603666004fe41a5dc024c08028f70d5a2c800c2800005356b44803ed99c880042082b9370004f4802a13e7a000181dda70003a0800a63040404804408ead87000014802a1b7d20000c0806ebd00581880ea0801c09006f8c80060800883a72478802e08038ff03daf4806e2f84b0001c08001e70db258803e0815c95000884802a5b4f38004e1a5acc002208013670280f88024204cc0002a08000e508000ef0dcd9500140801e4d0666f480422c7940002a39a7ec0496499a4002ba08031c3000cdc804c697a4c002ab53560005a08008bf003bc480200801df50410ec80120f02f8004e652ff40016080004303cf00802008001910991c08030030520013e08011a10014bc803c357d1c0010080e1bf0003e4802c0817acd000274809a,
  0x924dc8000208003b9008a5c80360800abd0fa2688090048988003c0c0bb00078082c7190001c0800c0800d8b00c8c8800c626d7000641b6f1800080801feb002738804e08015d700fcc480de080243d0e5ba08070080006108580080320803e09038774802e04cbc000202cfb00002202adec0096381e70002402a648001e080118d0017ac803252d52800400819df90000a8823008007d30181a880e42da6000426bda7b4001c08006a1008de4803c08000e90139ec80320800617108860800a0cf744001e35edd000124fc6bc0044053414002801cfbc011a08004bd129c60802a08033c1075dbc80c601d4c000f23c406c000c359f5c000a08006bb0e7150807408b9e5500002880d0080112d0639d880383423c800b41ed790000a02049c00080a6b6400420804e950085a8800c08086d10005f08064080bc41005898800c,
  0x8019fd01b14081980455b002341f7f68001887ff6800223f549c002004be6c0004080028700d7f4802a1319880012074e7400320800607018530801608149e90000b4801e0800119080030104d5090018081d647000c188038765098012c080114703a3908142adba0402c608030df02c260801008000bf080028d0dc801006008032b304ddc084520807a7d0155a4809418a5b400186bbcd40002084b0fb0000408018683ff00004080b105000678801a26c024000a080016f026f40806007ec00006232464c0088023004000c08025270939cc80260809f2300065880180805dc10025b8806a0807f7900020480d2a10be000e6bb9bd400160800083080013d01f33900140800599cc8300805e406464003c080129703222c8014080b939009224806001a02c00b8080059505ad74809c0800101020d3c816a080017b027fc88024080050900f62082980887e6b000090842c0302280030,
  0x80004306c000804e041fdc000c08b62c00200801ec50073cc807c05961c001e04c758023408043c7002d3080ce08028bd08298480880800dff114e94803c08007ed548664801a0800655063718800a080033ba4dd14800e08028f7017648803008003a12dd348802408004b11253c0801008000ad08000e31451a1001208000d3016a4c8038080037349f88c80900803b21000694801666ccc0006208c1207000034800c6f144400a608102ad0009d88266080649f009dfc830006aa74017e08001754b2a90804208027d1000b0480180807d3f0037d4801aae74c8000c0801c99012fd08034083111b0004c8801a08068ed009efc803a08227ff0000c0807852eff000180454e0009e0f314c000a08016e507b93080a4223888006a39c36c00960800167080024b0542b901a6080364d00041c80840803d1f00118c804e08007ed03a5088030032f780004080134f2f6df080180803fd3008a0080320b65fc00220800e1d18bcb8844c,
  0x81263b0007f48060d72f0c00100809bdd0007bc8174080040f095154824e69b07800640800eb105acf0803e0430840046230c8800180813fdb0010c884140807079003510800208004cf00cefc8022028d8801280611f8006a080046302ac24803c08a5bcb00003c802c05649400421d4070003408011c3205428802402dde000320349dc0004052b3c004408020c3131c6c803c02c68c00180803be30261f480e202580000020802f4100e4dc807808013f30020b482a6081c339000640801c4ac5c8000608620b90000848092064ac8001c0811557000660800208004198d6ae4803608018d900f7f0806a08018851f485c802a4b62b800b40815edb00072080bc8045f8046e0800cc74e33dc80101773fc000e08065a101f5b080280800f171c0bc08036cb373c0056080229f002fc88018080035f01bc588022080fda90001d48006081cf5d0001c880420362640012,
  0x8004e1005ac8801e08002ef00832c803c08038e1010b9480040358d4002cc27d34007e93ab0800d00804c07004b18803c0800599965a6080260800cfb0dc1cc80820817f09000690800226de54005266d188002c08113db00485080d20ebb1c02580566d40022059d18001208049970013ec8002080399b0017b08016129a8c001a08011c500feb0801e080240b00896c8034080b215001224807808046270042e4809e080483d0064a080b208009c70638ac802025213c0066080d873000df080a80805a0d023e60801605640c001208630f50000f0808a08514e70000fc8050257da40018dc5f94000a0ca66800f00800c07005cb8800c2d31e000120800ae509f504803c080ba650017dc830210000e90310c082e203f23c000a0801a510868f88036080009d084174805408040f900d10480020807a4b000730805e080014bd3b5dc805409932d300000c804a039f88005808603170000788026,
  0x8004fd02e794801a080007f0800125835181001e08018ad041924803a3de930006808016332fec008016080d013005964802405add4001204f2d800020801369002a44808442a024001659757000ea06e25c019208016a903c9d88120080238f001968800207c2a400be08011a501dbc8806208065fb000284802aac3fa0001e080065b0065a4814a08001a508327081540800029182fb881b80800293032348802803d24800483aa238013208007572204f480780822b8900009c800208000df1421c08012085201900002c801808013d50fdf64802a038ff8001241c12c000a3f31e00044053278000c080563f027d40801e1313cc00160818af30004c8806e0b5bc4023e03cc0000a20800b8d005244802c08285c50000c480b4032b1c0040055a1c001a8d7df80042086f9c01300800c410036fc844c08001cd0106048030080086900367c801008057230156848002,
  0x8005a701fd5080ee2acad402f608021f5044c78802a6a92f400100807a1b01077c80569eb558003c09bfb000941940b8006c0298b0002608001070233ec80540802831001bd480600e5d5c000c0d4abc00b40800e6b00fc1c805e081181300018080120801541001944804805a1bc00960800c6d0164a0823427a4b8002c0802807006ee0801c08000e5099138805408000df0369008096080102101d82c80540800a859524f480920a9f280040080004f08000ad0de6d90006d28db4000e0750e0000c0937e9d000028800c0805d7900533080160800455006ccc8024080094f00ab548044080417700160c8066100002f3b175880fa24c5ac0110041674029aa48220032a080125f0046e480be0923d00084082358b00007880440800061076040801e06ce540028051aec003e6555b8008208006fb5e0e8480c802c43400520800f0700c4808012080015155cecc8054,
  0x802359018b40802a2907fc001e0800097080024b02b2f1002ab6b83c001208013430688088014080170914d7f0800c080062f00fe68801202614c004015725400300cede4000662ac4800141633400024080183b000e98804c047d60014a0802bcd0012fc80860f0a40000a08077a700246c8018896d9c0032a8a9d8004c1eab0000e40800773044c88806c42f360002a080294700186c805c01dbfc00b8078a7403808a1f9400ba0809b2700041081ec0800d2b002f18802e0800fd90be2548060080038b00a464802c080f0f7000a4c801e01c2b8006a0802f5709f1bc801a08aece30000a0801e08669dd0001cc802a0800a9f00295080c6080001d13478c80b408058d3004984800c08003a1007aa480a0080019108001b103738d0024095f449000024805c1fe26c004094bc6c0014080268f0183ac800a04d1180030080da8d0024d880fc08000e302769080cc153e580344,
  0x803e1d00b1e880600800d81028fd8805208a534000e080015b08002a101304900103bbfc8004e12f5c40020082a197000dac800c1293a4001604b498004e24c83400260802f050060e080dc641b08008606cd24026a08690b300006880e20801999004044815e0810127001448848a080b21f00c5948008d6dd340004080115f00129c80a80800b8903b75480180800b7b17bb84808c08089cf000c2c801c080036d2be4bc800c0804bbb00051c80140294a400180806e17011744802a0804f87001ec880220800cb305381480441027c40042080015107395880220800577080062300753d004e08dc0390000788002029954000a0801d63037380809e01ba6c061208001610216a081264d078c001027af440128081510f00017c802acc8050007e9b8f3c003608409b700015880520800a7500f324800608000f10340088012a499c4002408016e5011514809c08010b10c3b04805c0ace34002e,
  0x80b8f700045080d8a88b8000123d1fdc00b608055ed002030801c08009ad203f58801e0214d40128ce608c001c08732290001448020080a7d1001d3c80060800b510034a880044c7460008a15669c0024080120d005904802a083310003c0802be7017b388138080546b009e58807e26862c0036080002508000892fd121001413aba8003aa29d74001e03586800020800b23001444803a0801b2f0d6bf0805410a808001808cf8800387de8280006080018d08005570137cd01ba03c408014002f948000c03fad00018104cc000340815515000438800834d2d800e808000b3080022d065bf900020800209080038f010ab5019c1a5bfc008608011d7002ff080dc080002f08003fb1c7389012e3288f400a003bc04001e080052705a1e0802614afd4019c0800fd11b0b348026d8cc70000c09f7b80028363dc8000810d07800160804faf03224480f2,
  0x98a9c0264084c2ad000294801e08002ef1a0ec8802c99821000368c3a4c001828109c001e08000b5080017f01f94901380b9e48016c0800859053a9080200800b9319aa50802808000ad0ecd60803e08005f30135148106105be80014b4635000f60803581047c84817a057e30023e080bb6d0001d48024081333d000ad4801838b86c00120800c91062a48801e44712c00446f745400520800b23003ed0812c1b2cb8005c03b84000d0080010f419a60805a9e5c8c00daa475d800220870cc0044b9855c009ab36ce80068080c1e7000fb8800a6c240c002408000c539f00c803208055d900411880760b436c00662462d00038080002b19c58080960805c4d00033480c66667180534080003b09362081621a25bc0030080109d039df4801206eac800340800061080028707e871006c03b268000c13fbc00006135c9c0042,
  0xc8de4001e6e9bb00060080351d00057080566efe4c007c080e9ef0003cc82a29d5938025808aba070000b880821bcffc00380800aa90263148010080160700fdd480020267e000a2080061f09899c8082026268003608000a704d2bc809c082a025000b1c8128080127d00b82480520803af3000480801e137e2c00020d84c0002e0812b7b00029480141fa6bc002808023f301a8ec80d4074f2400e205f10001be2f794c0094080004705856c81b808017ff0edd5480a808037f10095ec816808039cd000d0c801c084d7bb0000cc802c0809a75007d74800a080195b122868807408001fd01f9c0807c08005d10f0a6880121c3914006e08088190007a88082081e79700173480a222110000b00815e1b0002e0804002c22000380800035079ed080060c79c65000004813c2d0564022e05f9d00156054bdc0008b4d79c0072081192300229080dc08002810074e88006,
  0x80033d00e8b0801a08b87530000148036533b1000040800f07013bd8807a05f21c0004083bca500018c82c420a99c0312507d80010a08001bb01abcc82260800623116b20813e970a640042a3b8a0001405e108002a081f325000b54802a09f595300001080423b9ddc00060866cd70000408024129b48000c08000e55c8760801e080217d0091948010028c740002dcaf00002808032b7000e10803608015490045e4805408525d900005480020840a270001b880521e3ec40212049d3002920806601006504802a080f44b0001c8808009b6180294251e30003ab982fc000e080015d0189a0801c0800f530163c8800e0ffca400a60800035080007f16ad01011cd4930800b4053ea000302a2f000006080224f004cb480c41f5474004a0800c070052d8800408001250319b080a814028000ae082b6db00006c802455e7a4006608000490800089b654710042,
  0x82eee900039c801a080007f0a03d0807c0802f0b01915880420801e89003f3c819abe3ba0006c080a757001738802a085f095000074802208001b7080028d0120f100060800aed00398480440343e4000cc2cbac0010057c9c0050081f7590008d4803a424e90000c045c18011c08036d1021800817808148ff000690854e08003b3004964802a3035e000460801feb00e7548084080a03f00309c805001b70c00420833a8000c0ad5700076556224003621e2f800420800955001a348018080177b002b148012081a1310014a080502d6b80001208035c3005eac80cc349d14002a080154309aed0803602ff5c006a08000d302025080560814e9d0001cc808e1c8ca8000c0810d2d0001b080380813faf0029e080a80866b810000b0804808000890ee70080340800d81001b18814a2bc55400500800f5b00f82c80120801885045ec0801806d2100030080005308001fd0f4bb1004e080018d7e8f9c8022,
  0x1b594002a080008b036fc08038784250001608000e302925c800e2d4fe8001204594c00e80800fd9001c4480a8080010d3de114803801fb4c006a08095b9000300806808008bd001f70802e38946c003c0800049080023b054aa500080800cbb00173c806a3c06d8022a088082d0000c4822ca6c86c02be080b8bd0002d0812625bdd4000608028d90b263880022bacfc008208003f1008310800202eb7c0012d35278002a0c0be5f000004801808008ad00a1e4802a1330d0004808039dd0009a080c42ea088006e2fdde4002208ae280008062db800120802a5f04c24c80602a67cc00a8b9fccc00483ee36400640801d7504878c8054080143b008eec825a30dcc003400fb94001040a56aad000008802a0819ad5000164801c080e87900081c801e08002833573f08030065310002a080d2b300033c805a0255180014407620002e,
  0x8010791780d4804808027c501db14802c08012fd0034dc8036080061f0296c880725b663c000a054a80000606fd8c019208002f50276f084d008003f53c0830823803804000aa08006bb17555c801c08035ef027324800c4f70f4001208155b10000a8809299c46c0076166ff80014080539f0091c0801608000c5022944803c08085b700a32c802c080800f0084ec804208004cd05d4c0809a7cf494002c087703900007c802ad91e600096023fbc001e0808e73000428801e0801c73003d0c80940345fc00f608fc557000018801e08074b7003fe4803238de08005a01fb0400663c1b58006406edc006440810fb50003288030080340f057d4880fa0801b65004824807e0803e410198a880060a9a04000886889400160800bc301b360801a08006a115872c805808002230091ec8014087489d00005c804808000470800209048f950030080042d088eec805407bf94025e0800cb90043c08016,
  0x974b7d000010801633387c000e0811ef3001b28805e08001bb01f85480e64fd0e0033a0530f401261e1f2000f2081268f003ae482b812d414003008016d30d250c8066080012509722080b80c7c50007e18e82c0018cd8b1c002c0801ae3003ea4802a08091610029188028080010108001c90386590030080348b001578800e2671dc000a08017bf002e0880500803acd001ee88084080132d002d70803666efbc009a02865000422dec94000c47c4e4003e244a08017826e548007208713ab00018c81a40327240552080037300850880120800779003744800802632c003a197310009208004c7009ff4807253cfa8000408024cb0368a0802405590801581aac38000c0801777044d1080180813d57000b60802a01ae6400340844cc50000848006120dc8009c24c1e000081e5bf0008e0803653007d0480500805fcf0064fc8004,
  0x802fa500136480484ddb540058081355300027c801880c64c00020973d0003010471000520800dc7017064810208008216346c8808c08024df02d5b0813801a32000b8081112b002250800c543288003c0ed4e001ca1d746c05a6028100002808001bb09ab90806c08012fd00c1388080cb75780022451134007402c34400540b8f0c0004094a9400d44066f4000408007b5075324804e77ef500012080017b196a7c8014080008b01a3ec80720800be101288080120803ff10031b480b2052b4800aa07c4fc002208089fb0004e0801a080030102e87480340800065031dacc02608007ed00480880160800c73012bf480b0572d2c002a3637d8005803cfa8004208053f3001efc800808016bd175b0480120800a851d8c1080160800e4b009c248042819180002a0800647027e34813414a20c0004a6c17c00de080002908000d30693010008,
  0x80d2e3004cb8803a080137b02ae1c81da249ed00008080aa6b00064080ca30660c001209f2b800440800b65455f00806401f8180056585e8c0036080089f16b0a080ac08016f91b1278806e08007e100edbc80ae13b670004008001f3080023302f37102a85c05c000a0096a8001640804dc9000388810206bb9c0012714710000a0811cdb000dd4804847c4540048080141b01ff44801208005b300f888800206e204007211bcd0002a08000b50800199048a1d00b20802e07013a2884440800c6d80f430801e08034c901a70c8008080384b06a9e4801808f104000a08019ab003d8080060802bf30b9cf4805c6660d4001608003fd4ddb70815c08000b525a8c884941ec29000060800eed1f0cb48018084fddd00022480160800607003ca880300802bcd006648807a080013901383480060cdf28001c04a250001e6a9224001414539400720b9918002a084da110003648018,
  0x4af34000608071db0025f880200516e8006004caf800f4080008b0209a080380e13d00040093930008c080032b30dda8801009fa0800540801051223bf080420c9954004808011050c8ab481ca51b0d800f40824415000180801a302ad4007e0801b8300a4f0805e08006a3012a8c80747a95c40022080f8a10003788140107c48011e0804eaf00500480920837a950001b8803c08016c302a17080be08222cd000ec480bc08079f700028c81ba080022d166ae880180d08d8001408002ef0ff890809c08001c908001cf0972e900de02d5e4005808f6c4002699bb60000c03d748001c08005d148a7708006080005908004690b3ba5002448c54c000c082310100129c80663ae0d801ca6c556c0268080080f0071c4816e080002f08d8b88044080056511e030802837cec000320b0aac000a3ee3c8003c429b10001e08027770a7de480620293b0012c,
  0x81d82700032c802808027730008c4812c08009ad011574807a490cf00018080151700b7e0805a0803e050083bc80540800445058e4c800c07cb8c0082063588001e08000a308003770a8625001204db38003e14c5e401e008006f7214d8c80ac080a8d700768c818c080caed0045e483840800115023c7c800e1af818004602517c00562b18400034049ae8009034987800180800e4b001a58806008009d90260588038939bf80028080676f001158802c108ef000428cea24000a08003c70252d8804408143fb002e30809c1e46e8001808014b10fb398811a8b6e7400180800a8b026f548010105d74003608011c33a92a8800e148aa4001e080d5fb0007a0805416e5c8011a02f98c00a60800097073578801e08053fb003b4c80360805c47004170808a080048b003a14816a029b880538082dc19000258804408004cd00b4d0800a10e78c0020082464d0004c48004,
  0x800a390018a8801436aa20016008000e901a82080e6059194001cc118740014080119b00f764802e080051500979881fe03647404d405fe5c004e02d46800020800851004804803643d6780006096e8c003057d264002e0800eb70088208054491388006c0f852000d203285c009e0803bad0004c080400800287c693c080f202ccb4003608259f10000d0801e08693310000bc800c220d6c00d208002bdab4e38805203a6d4001e02a6d800b005c978004caea3e0000856a610006c380e28008408023ef00bdd08024080b8cd001648800408cc5d10000608006088b9e500009c801802b56c00020800fa758bbe0805e521fc400423e24a0030c3857880194033920009008002092f180081a20801da500d0d4801e080a837000780800c08001b103d368803c080bdbb0008d08026081570300024480d20802fcf000a00808a,
  0x8008411737608090507000002c0805dd7018158828208001d3008cec81180f2fac0014080118d06c3448012628e5800a601b894003e263720003a1b6894001a0809cfd0019b8803a06e9ac003c0825d35000a7480660802195000c008014080b40d001c188010080100f0b5158802a0800a930c86c4803cc97614008008337790001f480346410ac00080806ee9006a5480120800259080041b00619101500801f7b081950868e71fed4001a080485b0057e080160800595003e94801408006f1003b74801c081df1b00011480c8080da5f0007c4804c08008bd039354801208007553d67e880a2080017b0122ac802c085cced00004c80045299740042080296f010560805c080fbb7000578808e08006fd66020480260800059080011b1df74100169f36cc0008080001d3e033c8030080135700410c80240800ddb0a9c1c8012081b1c3000608804c0c4ce000240ca338000e214b8c0016027e70006e083cd40016,
  0x80622700b88c80060803c350004f8800e01d2ac000609927b70000108004080501d00217880140802c090005e080062cdfa4002808020b1000a74814a5072d001b80611800316080055d00471c8366493a8800060833fb50007bc80f008002775380a480122ec8a8002c08e6e67000020804e080015110f52c805a0ebff0003408001cd2ac4388038108f98003c08011e71f2c808010080058160096080324b6cf40036062a50000c080477d00da48801c11994000380801247020bf08040188cd0004808000f101734081e008005093c870080d45ba6d8008a59126c002a080045d009af08042023b8400425e2d48010808005570633e880600852e800e205607c00ea06f78003ce085d595000044800c16786c00166b67600020080014b0de1608004080ce8f0002b880684b2b18001008053ab0008b8800204ff24001c5a88740006,
  0xb327ac024821bc140004080044f00a50c801a1346780040089765500001880140977b87000010803c0b095f9000008814210cee4002a0802861036360808008000c5025b20800acd611c002637cd80002a08d9e89000014805a4ae2c8005e07fb9c0072b636e800c2c70f84002a0800833001d00801008000df3751e08018641430007208000b301ffec801a054a5800220850287000174802a035700005c088558012008006c5016738848c080184d15d4f081f846210000880804b0b02439080a80802fdd0008a0802408005291672f880540804cfd0186908014a7e2b80034083c58f000060800602d8ac005008023ad11239480640864fc001e152250005a01aff400d408009ad1331cc800608125c900015880181325f80082079b3c0002080073700bab0804618d14c003608ab5800fc0809b1d0005a080261442740028,
  0x800445009d10809a08490ab00005480c00800c3100171c836608003fd003bd082de4f8214002a0800a67078fa08018128c3000b25bd814003c300144007e3d108800ba8605a4002c5d33f400340800e27030ffc815e214f580046044b74004a073b58004e04409c0010082575d000114800c080002f0c5634804a0800649006260802208033a300071480206926d40048080018d009c74800c0b8a54001c149fdc0026958a3000cc0f43d800e25b67c402b414b4e4019c08007bb003b94801808001eb05e11c80140cf2a4017e080b46b002ee08012083db91000444802a0800a75002418802c08004551ea250802e0eb9ec0156135e8801fe1929e4000202be38002e1000017dce72c800e09f5b4d000010804201d9fc00841a9aa4001e0803383001f4880100a59a800740280c0005e0808329009e0481b0,
  0x8001155c01fc80480323f4003e08408fb0003f8802e0ec8ec000e086d5c7000070804c444be800120800c5b0043a480d8080fe7b00018c80181da594005c56728c0016080022d00a6b0809e08118b5000334800a180000727a92080540801c731bbaa8800e08024b50cbccc801808008ad1abbbc80160800f0d00f9c08050081c24f0000e08004566ce807dc0809031000460801c78e2c8003e0801f390059ec800a226fc8001208057c50070a4802a08009050067208026041134001608008e1011c88804e08005d100c11481941e34fc000a08006cd02b2308044080169f019d98801808067190156e8802208031db03344480200800d3f0016e48018080071306455c80760653e8001a080127304483c80402054dc005c08047cb00070c805408002c50459a4800c080dfa300058c806608274d50005808016080007108002230c8ff501083d2f240024347d3c00060800ec300fa5080140801da7028a7880360800f0712df1c8036,
  0x3c36ec003a08122710001f8801a02677c0030080e003001ad4807e0802b8d007528805201a07c002c087976500004c804652f1d0004e0817e4500036c809c080051102b40480d4122e9c003a086a63300012086e00d5560000c3f7898005a130dbc002206c6f00008032b0000281a05b0000c0800329007ea8800622c9140018dcef6c001a172d98006c0e2ab00004043cc8006c080048101f77080a403ad08004c0800e4b01ce30811608023090574e4800a0720f00032045bbc000c08006830067fc801e0800685016a08805802f1a800140e1ec0000408007ed00b9b88038080dd3500677884a8080034708004c700cbe9001201b2ac00060801acf0b42b880080804a1d0023d88028d2ca98002602998c00520803ea1010cf8815208002a50079f484969d8c4800741a20c000180800869005e308006080158f1a13648028,
  0x2fb5400180806fd3004e4c8010053f9400060800257607ea880304bf5b8003e0b88440004a9c2e400065179f8002a0a7b2c003808dbb4001e08002d713ac48803499b97000480448800060046a400110088abe10000a080e80866100096080206317832c81a019f7fc008e063c1800080802821000e98804c080263f0040e081760806601002bdc80720817b6700053080101532d00006080150b003474803c9a37040006377ee0000801beb0000c08007c90020a88028080514700c64880a208003f102fa5480626805600130080146b00f6c081760806a3d00877482a001a7ac0390031dfc001008002810fb91c8096061c68005402ac0000240a31b800360800ac10d9b6c802a083f6530004f880180800b65005f88802c890570002a080022d06e1ecc0460804429000e7080120813caf00023480060800a99002a608002,
  0x3ab3c8001c080001f086c408032080175d03118c801c080b3f900014480187de3a400267bc1b8008e080204d0816cc80a8080403f009bdc802a0804f670015a8807e60a254003634f200012e0744bc005a0800265033850803c0807bfd001d4881963b453402a2080510d00d738800a08000c71f42a480300403140038080c27d000764803608210b9000368806008039230006288234529930006c17c348002876e828011c8c55b0004e081099300084480105525ac003c073194001408e3b8d00002c802e08007559b1138803c859200001e080025104c0bc807e0805047008a488044080002f8788c08046080032b0b07e4800c576da40018080187702ccc4800e1e7790004807c240000c0d8e38032a0826a9700041c805808005d11f23cc85781c00fc005821798c00ae08006c5025ae8808c0804c8d008fb08016041b5c002c0a591c0024,
  0x80013d05874c8006080045d00460880240800373006ae08138029eb0015e14a2b400e204de5003300260d00036044f64005cb1cbb4003c03c08c001869c5cc011808004bd9aa25c801a08053830040608022082e42700086480240812b3f002454801e080060d0614b880680801ce1040e588006080016f00f4c4803c02bebc00580a3fa3d00000c80ec8968ac00a60800107011a308002026f2401140801c2b01af7480642883b40006080bb1f001dd080060801efd017bec801e080008302311880b608000a708000c7abf9f5005a0800e090054b880d808052eb0002c8803608031730579d485a6080006d08002410733a10018037150004e080098902948c8018080944b004dfc8058080205f0007ec801e0801223042ac8806c7fc560009e08028bb008fbc801608000a7033108800c1e9d20004e037dac003640b82800780802f090031088092081b6a300010482020800517005400803602f214000e,
  0x800e8f004b3c80120804253026e20805408007c302d3d88060171168004a081d92300028c802e0801091006ca881b20dd32c029ad5fa10042008008bf07fe5080600810e8b0016d080f402815800300655f8004808598db00004880380557f8003a17f274003202bff000103df4d0004408052450017d8801c02be30000e082c1530000c480181af7bc0016b443f80014080028d00979080040b96e8001e0800e57009bc4803c080430f0262748006080161b0124f8804e0a3a24100000c8020080f269000154805a0392d8017a4a8cac05be08018771f203881bc3b63f00006c6ee1c004641d16800320800cb589d89c802e11a6a8001a16a9cc002808041f301377c801e08002e3014b68801e03d5540066235e90001408021b50f5c3880a208d1cc00d6080f3050002888018d3927800620971739000014804008006850618e48018,
  0x800c6d030bc480261df9500072891b540028124df40014d574d4000623a65800b824a7b80206080015132ebdc80ac0ddc4c026a08009f74d1fc080e007928000d6080103d006c3c82ae400d38000a082f87f0001448050ddc38c00c6081eb23000128804208003970118fc80100b5fec004a08000e3012100801608016a912f3548026059cc8000a080017501c38c800c080143300f744804e082d4930006c08020080a3090002808036081831100124480180c0754004254b6200028080009d04ce30805a03e57401a00b40dc041a08000490c1e5883dc0813ba30018f080063682bc00d8080064706b79c802c0803f5f02c4a480180800d0f1275d480340810439000474803e04d9a8003a02673c00202ef264000ca0219c001808003474c2274800412cd2c002608010730011a8800c126b2000586d06500012080040902223c8084,
  0xb6f87c0028080018d0800277024565008004405c001604897800bc48bb60013608121cd000744852208007cd003c90802c05c2b800dc08012af0dd8e080b60932a03000014800c27d054007008000c1042a14806e0c02e000220802f2707aab480360802c770243f0804e02c7cc001429ec1c000c0800b51008474800608025270016d8800c0a79900048113fe0012a08011ef0383c4800e08000b304421080300800aed31e830800a080392501965c8044080034700b98c80160811b81000198800c02f8b0000808097a50008e0802a4def24001c0818b4d00023480aa08b3611000080802e081f69d0000cc8716080bd4f000ad8813e4b314c0018090674003c0802849000a24801c080007f05583c80080431840046080002f080017b083401005a049d7c0084080146b026394802a0a8990000e0807a4b003244801601bfa8004e20fa5400f0076bb4002008008c3007bd48028,
  0x80187f00ad208004bf9f88000808006232b9528800638c194000a0ecb6800d808003f102191880066a7cdc00901ac04c00ec0c943c00360800a3103b3c883c60ea3940126080353b00187080220808413004a1c801808067ab0006fc804e0800d2d049b6081947ec788001c080246b000840830203980c004602655000020bc95c004008000e901fee4800c0804e3501e92480205f9914001608018b9000978804e0813b6100126c800c0803fad02c154802c0801d41005644800c0babbc000a2f391000e401ed08000c0800d2b115ad08062019f4c003408031990007bc80180800af3009324805a190b0000545e0248001e080134f002d9c804a08064f1006788804c166fb000421a4894006804c5440004031adc013803ca2c009e08ccdaf00006880fc0259f00004117708001808033d3018d38803008015cd01e7f88002,
  0x1b658008208001cd2b6f4480f2080570b009830801208001eb185dc48022028698008408002770249c0806e02d41c007208032ed001a00848418c5e80006780384005a01f7e8003011f3e8007e08002410130bc80920801acf003fe880ac080749b00a62080f20a3dec00300805ed9000acc80280811d350000fc802a08035090845b8800663e91c000806ff7400820800577002b6881f80801c1300208880f8509df801080d394800120783c40034096768f00000c803c4c1dfc006e08001bb0260c880067ad244001807345c009a0802329019bd880600801669013ba8805a0809805003dec804e082496b0001f8807a0801a2f18d28c801e15c5780274080058f07437080e60807807000be4807e0ed98800100804d6b0005588068080b377000728801008d00e50000188014053ff0005e7a7f3c006608057b5011b98806e080545f02e234808208007570139988014,
  0x64a64001498f83c004810ddac001c08001010400748002d180400042298f540642125e580052020c040042d499d00006080024b35c69480960800581586ae88092080115901ddbc800a471c60001217418c002a08008c322963880360800883002f34801a08016cf08d2988004080276d0382808006080092f003f84804e0f6d08003e080872b005974802a1b51280012080006508001cd1f52d500180809bbd00165480122910b00076174684004a9c887000121b5ee4003c0800ac10018448550100139d001b54823a0802f0b0008a08138080bd8b0007b08032025eec000a080016f06130880240800e2f1385d0800808000a7019ba08006080a5530001ac80460482b800ce08028670e1c1c80de0813c99002c90800c080130d069e98804c0800239011580806208008f520a2fc80360627700006149f8c0004080121d0064a48024081c41d0002c4806839bd940006,
  0x804d59002000800a0d9dac00021a01c80004080080519ce60805c08000353d5fb88030165fc8002a08002bd04e05c800408005d500471c80a4081681d0025cc800a0800f4f113a3081c4067688025808001c10492c8804e0873cb1000124803c0800b5701ca14802e0951480024080006508002331f3921000231fea400a613e09000540802e33007428806602ab6400381aae14004e2e40900178080cca700012081d0081304b0002c0804803bbf0006c080035b009cc880e23a2bdc003808533dd0000dc80465255580066d5ba3c001e08024a10032d08240338a300180027450005c13c508004c08196d50003c0806e02e52c001237b4c000280800a490062d0803e02c59c0016071208001a080d891000a9481420800185217b9081ee080179b0b1ac4801c08009d900212480120802fc306ee38800e0800aa95a71bc80060f05f0006c08024430024288052,
  0x80095917bc24801e82fc48005e08001eb080050900a195001e08076f1006fc080240338b8000e0808a4f003a1c8070080003d138e048078087baa500003c803c137964000808004ff1e19ac802a08022a301c1b0801e0804a6b02c3e480040803d0d00213c807e0800c83003cf08020080dd690019d08508080b735000d20802625d3cc0034084a44100003c800e0803daf0058f08042027e5c03040800da3245ea48110080154300138480585ac234012802e30400040f7dac002008008cb0243ac801e0805f2700056080240800bdd020ff8801c0800f430393608032080078b01a3e4803408001a32f1bc4801202871000740cd8c8001c1b84f000060883ce9000084809c1485cc002c0246dc002808003730073bc80d870fefc01020851b810000308084080e351001218824095e54800cc2b227000320851b1b00004c80060806f65000320810e08028210005b48048080161518febc8010dc9104040a,
  0x71880001a0801b7308bfb480100802fcf0384b4801e67c5f00050889a50001c5c65c8000208be85f00008c802808001a5011724802c08a79c0010080072702621480720830a990001c880b4035a000036080138b04ef9c806e334d780138083eddf0000c880d016cc08008c080fe5f00077080d20832be700013483f401fbe4020c084516100007c801c080062f01ec548056082e043000058801e0812d25001d6c806613c400001c23ab8800180800b29002958802a082e807000054801e08724b7000048800e8d8944003c080e61500485c80d608003df1343288030b768580002080092f0023ec801e01fd68002e0803059006834807a08002ab0092188066080444b025de4808e8c53500024b5f24800b6080ca7500244481e00800a75001e94822608028030264f08128b146a000d61bb15403263c63b8004603e5d4005a0235680014080102500e4808006,
  0x8019db00098480140801cf900149c803c08012af0227b48066d9508000300969e000d218499c00ea19dac8011a08007db012a6c81a408185b70023e480360800761080094f0022c100d60803d1f00b4e480200bd85c006a080f7b1001e008018204b700012080602f01d334806008003ad1b41f480c804aec400281644e404760803599000fa0801e0e09840046080019900d548809608003051e828c8018aa30dc0012080357b00ce288012d83c54002072ebb4005a080373f001b408010080384b03672080ec0800a1f0067a8800403234000380800bb7006430800a0809e8f0003e480740816f2d0010f4800ac024c00020706900001e02486c0034032f3400c6080028102331080b4064ea801f298cc7c011c19316c0256180360013808149c50015f080bc08002230afc1880961662c400d208000c1018788812c0806ef900e9f0804e0800e59005f3c803a,
  0x812aaf0001cc8034083e6990003b480bc080464504a074810c1253ac008c080292300ea14800a080bc6f0043e080020802a2f0045ec801608003351150b0807e0804b0b005a0c803c032c64062402b14c00080800595c1727c80d808001e7008c6c80240800515106774808e08121f7001530801e080d2a7000d44807a036be0000a0800b5d056d54804aaf0f8800281735f8000283ca5c001ec62e88002a080024b317584801e0817c030009088006080d91b000ed4802207cd2800020375bc006a029a9000a8820f2000b418f4c8003c08001670cc6c081860806217001c1484c80801c4f00f0cc806c08178df001be4803c080019108002e3043bfd0050be8dcc00460800a310e08f88020080037301b928806c79d33000180800281080040900dae100c40804e3d000438801e081052500198c800e08240a1000d00808ac5bacc002e08001eb01e990801a1ae0c4003601a690005a9741c40028,
  0x10ba08001808000fb00f1388042129e7c0078a0b93c001408010850035fc803608030a9004d2080cc04e80800b80c25f801dc080035fc0712085520cbb4c00181bc65c002e08001b171e17080181aed4000120e0fac005c0441d40102026ea000a20b75a400400f942c000c2427b40030081023b00278480061c2f480024025350006c084ac8000e09e39c005a2d45680066081146100115c800a080004f08000f114fb390024080215b003c008086081a66b0012ec805808075910067bc8002ad59c0006a5c547c000e0a9c70002e01c5840030080004f05886c8092504c1005f40809851000188801818291800e40315b0005e08090af001a34801e04ce48001208007eb00444c810471e60400e882ba8c0032083105d000098806a080065300344480120803d85003540801810fe300026,
  0x80019103bdfc800c0800283dd4114800e081d393000b8080700ebe60006c9c1ba80272089d2710000ac81a8080015b017f94803694c9c805a604f9bc000208002590dd8888046080a4930003fc80021bb6f8000a0806e3b0002c4801e0800f6b0fea7880502a4ef8000c08003cb05a4408028080110b004c5080320d7314004e5faa30000c08006c5002d988006080092f09ec14800a08009713122e8805a08017b31a4f3c805a080051540cef0801408004a900d228803c12593000540823f150008d8802408002510071c080d008000d319932081dc028df8001c0800337009570800c0803481000fa882ca08017a500165c8200032f8c00fc080010127dda4800c0800c070f13cc805408009590f644c8078082aea500037480180d82cc00be0804ea1000e708030c2e2f001340800139080014b18bdc9002e1c4484003c0800ac1008cc4803c0a76bfb00000c800e238300001608057610048e4800808006fd0185cc8016,
  0xda93c0046084155d00048080984c4e900010080163908fbb08098055300003c08211a50013e885880800cb902f4988042073c4c00be080312d02d1f8803608013bb2a6b34802c0802e2500883c8052086c81b0000908024080457f00b838808c7382f000360836f4100004c801e246548001e51feec000608004d5ca1fc08016080035900fda48012d1e2f0006c08005090fe0288018028d5800e408006bb1753e0801232a36c0072080cb09002cb8805c3647e000b80800b2904707080f21c959401bc0804a1d0008ec863c0800595002b84802a08089b300351880162b9104000608001990181508002080062f004334800a1370580006080392f046be480180800df306ad1c801208006ad01c728801808000b523707880440802a5f0093e0806601b71c0036dceb480016b7a6ec00c00800071080011b0251dd000c2789640068091e04009c14a3f40058080009d080011937a215003c,
  0x801d3900e5ec802008404c01420800dbd72c570803c0be908003c0800c0b0bdd20810a1311f4022e0246b000040801d2100262880560b668c0006080085f76cd5080300ae61001ce0800115084e84804e2ee448023a02c5fc001c024c0c002a08002e7021f7880060432cc009002aa74002a0cf1c8006e0825e370006ac801c100004f12bcdc821808120170001b4800624fcf8004c7d9f10007a083ff4700005c803a16d3e8001e080b4950006548012080015b1fa44880b4080895100048081fa5fe73c000a5f2578007e04ead4000c080013302e49480a80801e49007e5480de990ee8001a082d2ef00010c80160800d0f0453a8800e03e18c002204cae80014026fb0007e0f38d401662973a8007e42347400a208007db003a98807808006830066a88008080002f118e58803c255d30001e0803055009ab48054,
  0x803ffd000514800a267bb8001452bf7000180800a8505ef008022024a8c003e0808df5001f4080160800cb5005814800808003fb005e9c8018080079f0e1b24808808001eb00bbbc814008004bd00323c802203ae00012201b46c0274080194501967480bc0804c070006a4800a3131e8001408007e14e8860801c033ee8007e0800b650021b4800e02b3d0007281728c0088081027d0002ac81a61c5430029208149b70017c480060803c890037e080d21000017d57fbc80504f90cc0072044b28001e0817ae500218c8022231dc80002080f0f1000664809045403c00244e7cb400040903a1100005480540800083080026b14a0850042080017b01ae08801808000df08002570285a9009201e644002e0754c80062080063d00babc80280803833004f1481860801d350e51b8825a08104cb0000ec80120802b4b003d30805808007d302184080140802d9d0031888046644de4001e08000c708001c9101fd1001e,
  0x6d87ec006e0800fd3011e40802808003551b34b080f00822433000a508048853800004208002090d775480244b20ac00680800199080033d00c0f5003411cb8c000e08088d30018a080420803c8502894c800c088092d00001c808e6faf0800720569c4002a0800233013bf0804408e858016e09fa8403dc0900840014d3c7840096524a8000a00800095bd06c08062aa74f4000c0fab3401360804645035b688060082fce9000138824007e6480062868d9c000c1e65fc00280ec8a4004255cd28001208004a300fffc800e0800377c1ece8808208553c0020085d6a70000f480060802d490158d8801c25d4c0001a0e4ff4000a2de6b8005408005d50039f0800e196dcc0046080e1610068b881e20b6794037008024790069fc811c089a22b000094807c080276b02e2b4806c08008bd0847ec80121168f80086092c740030,
  0x3d3a4000c08002c5025d64808a0805cbf000408800c032280020a0800017122694813408016d31130b4825c0803661007e6c80f80800d1f03bbac805808003b30413ac807a080939700468880482da1080076170c34000c0806f790049a480061ce648001e08012fd00585c803e0800b2313fb20801c0821301000078800e01b82c001c080c18b000534804402137c00a202ab18007e1251dc042a080002f3cae48802c080141b001b20800a08006fd0044c48018080032b052cbc8098207764001e080047f008e70800a1ca7240012af639800b00800355226948818001b188018602ddf401c80800ddb01afd4800c352a8c005e080078b0878288024080045536e8e0802a02fb8c0026080e621000dc0800a080eac7001464808a08001b1080028308c9e900a2765da4000e01f77800ba0803dbb017aac820a1ae270014817502001400801381004f60801608066730018e4806c,
  0x800f0d13d950800a081d7f7000864851208019a9000bd8820a080e4a90001648036083443500056880160801849000a14806e01fe50001e036d6c0072379bd0001808001d301e1c080d6295314005608159ad0001d8802e0845f130000848078084c6090002f480a408010b10017cc80482be88c0028080011900f4ec801201a0100054080179b0f63788006042f3c002a080005912ff48809e080091d4ef8748046080009503810080d8080063d078c9081f8080061f00e0a080480815e590000f080180805d5b005160803c33343800320391cc0022040c8005784c3b100016291d8c0014156f940096080017b3f4f30801808377690002e0805408289190006f8806a08059f500c8ac80060a642800623790cc00720800623004d5080580801bd102a300800208008590027a480604dfc44002408003370086fc805e06ba48001815d9c8014608058a302780c80cc080061fa84cac8010,
  0x80045d00b4d4802408905d500001c801c05829c00140802c770027ac805a0811eab000538803a080001f08000c10d2ec5012c08024cd0038f4800c124dac0026080067f00c3c8800a0b99c4002610d888001643e66c002a08098dd00c2e88164080abfd007ed0800c08143950004888036d0b38c000a0802a5f003888801a0800f4f01569480460800d8711bea8802628682c003608007cd4fb1a0802828f3b00050606b9001ec08000fb11793880ba024e8c04320802203142540801008006df006720803c0801c330ac968804408008690411a08040080337f06f2a0803008086a50003c0800cad47f802e2080139105ab7c80a85fe53c002c3a3ad4001208005c9006ba8800c13cf000046080031302604c805608009050434988010143c88001a08004810075bc800a03066000120800bdd8e700480140f4fcc0024080110b02951c800a04c2a8005408073030038708140080af750047b08060,
  0xf765000c00460b0008a080187700a95c801417d814008e52756801fa08010c135177c807c0804f8700054c8006026e80006e03136c009a726ed000500805441000590802201e60c007a058408001c08014cb128ca080ba6cf18c0018082268b0004448002080059f18de6880121271bc0018199e7c03d6094f0f300001882cc080005908000710bf721001c0800c0b001e18804a02b79c008201a2b00074087f7810000e88078080083300e4b8801096c018001408fabd3000010804208001b701f70c801c080024b0092dc80a40b5f9c005a0800e2f00365880e20806cb3001e0c8038082d187000814806009d6c410000148036bcc498002e080109d02f904802a080080f007248800601b4ec003c0801b0500108c8036349ae8006e080005963f82c806a68cb6800d87a4ee8001e080029302e14c8828080cf3b000144801208c2f800140800bfb08ee40804e,
  0x809feb0032388516027d940028081f6ff00012c805c095f54003408c8ec00300804c57001344800c4d657400120800fd3004590805a08006410212f4801a058288004219b80c001cdd99340002080003b04f658801208004270c62bc801c08019ed004f74805402ee24002408000b30bb224802c08145c9000274808a0800d010845f08010080040f097e308036123c3c008a1b495001e00802ce900087080022182cc005a0800a8b25a51881747531d002b80a3ca000e40805a5b0003c880160807a27004ac48032080f79f00020880360267a4000ac4d4d800300800971001d288012081250500030c8020082088500119c800a0805381005b5080480804555000de0815c030918025445b48000ae080413f00092c8012080003d845800800403b77801020b844c0030119a54002608223d90000f8801e08003ad4f006c801008004270bd624801e08066f500bf108030,
  0x803e650003a8808408001e70150c080560801c8b0efc5480b20800fe9080a308096080819b0007ec808c08002330c445480ac7c1fdc019208004fd044cd0802a40ae44032608000fb112ab080042517a8004208000c5019884802c06eecc00a8089a4c003a03f318000e0815349000fd4803616fca0007219c66c00a002418c00129e761801100369280012c860a400ee081da6d000f48807a08001d3080020b01e06500fc080eea3004724837610d22001620800551502f2c8092080044f00a62880340800d69278fd0804e03e58c003e0802a8b08f6d8800c037ba0001008010c900174080243b33580008080040f019e68801c0808b9100267080c6138ec4003c08008dd0e0db48054124a340078027e04000808056d500193c801608021fb0a6008806c080017500a500802c08922800180818247001bc882aa0678cc00e0080a04f00415c816e080021d080ea88030,
  0x24e100003277a004036408035b7013fec81f808000c7080038f021685001a32d250004608020fb00164480300800c1137851c80500803835024b3c809a0825987000bd08132087cc0d00002482ca033c78002032ac3800240842bcf000050803008149170001f0802a5f173400180823fdb00038c8004025104002c08012bf3470bc800c080108700434c802808005b39f93e48030d74294009e08041ef00d04883ae0802197000efc801e945a30002e939d44007a08009050ae4c0801c080169f002e08802008006fd018bc8804e077f6c008208396970000d88002059164001c1ae4340024034af4001e2cc328001a08034ff00b84c803a08000593b1240801a0800985018154811401c0340106080006b080015b06bad90192d5f2ac002608016d30011c8807e1764c4002808013ed01dd2480500800f0704e9148006080018d01f3708012084dab90002a4800a08004930591d8807447c5900004,
  0x577654007e7ab34803a208d8cc01bc08026f50008ec81d813938c003877eebc0052082e1ab0001f88020be0d78001808465e30000388004080340f00435080420800d2b001c8c808c2f57140004047de40030080006707bda4801ea8dd1000cc05bf980006a0fc44004abfd3b8009001b838003c0800427115060801837f2b000ba03265c0004080004f039da4808c0eb22c00345df4ec01020801ad70008d0836e080007f08000e963ed05001ea584f8001c1291e0002c0821f470006e8800c664e100118080158f001f808054084086d0000a88048080c2d5000528809803eee8013e081c735000154820a0804a23001e688010cb70d80050025778006401ce00003e08014a114a80c803008064c70058dc801008002b3b84394801a059bf0001c097aef90000188036080155f003a2c803c08009c70d2f6c801208058c10002d08048,
  0xb2cc14011405622c05880818f6d001a7c804e15f6f000b40800269032e088020137608000c04adb0000c01ed580012084e44f0000c4800a080033500a26080024b9f5c0024080153701318c803491239c001e437af000440356d8001e1f40b40064080931f0112ec809008003fb004794800e081832f0003588082080335b0141e48122082271100022080f618466c005a0fe98000f624e3d401c213583002dc080043f6170188034216d5000060804459009114803608002cf108f1880140804c730436f08096315e3c0058093c52500000c808a0800cf1331da0800c0692b80002119b040058080079f1f2b7c802408016bd0c7d64807208079b1000498800601fb0c003662ffd000b008004a316e0b0802808004552300408150080013303c12081bc1a52780024026e20006e5193ec0024080042d03992c800a0809b2f000e888002,
  0x80059f050580809c080011512931880962f76cc000e08000e505f600800a77e29c003208093a7002428807c08005cf009db08050080a9eb0002f0801c081e313000078805c08000c50e9900808a18b564046008003370210fc847608007eb001e40801605f094001409974c001c098c040044da8b4400540f53e40010080146f1f28f48008021d6c00062b677800040811ccf0006c0803ca7b8a8006008009c7116268802408005274275c08036105d44000e08036cd009cf8801608029a7002454804804b0fc001a08018d1002d38800a2cd81c000c08001190c240c808003f5cc00065712d00004860a7800429c3f540038076bc4002208001751ec9f0800e080d4e10003c480041e71c40032080330704c738802408001390bb0008016080006b07146c804408002abc53a7c83122946c8004c0803d9d00cf3080363316a40032080ca930023c0805e,
  0x8b82f1000044802208005cb009900802033f7c0000c08013270012c880ca6e3f7c00180804f3f004044808601d378033a05f22c011008004c7006a0481a20804111033600801805e410001e08027d10455048074d8ac2400600851e59000034825206dbf800180a709a9000008812a06e94c00480518ac001e0802581002d48809604047c000208001cf196ef8804008004930075d8801a14ca34001002ff9400540801acf1ffb5480240805a110004ec802a08107c3000150803008001b1430cb080260e31a4026808008ef00287481e008006fd01542c81701b36ac001208005118d991080340801051001f9880120800fbb44ab4c80020800ad900fda0802a72ce5c0046084766b00030080365c3994001e080062f00790880f208e7a6700001480de05beb800a808036f70005c8803a0801159028404808c4d9264011408008db01361c802808001252dd6bc801437d6a4005e,
  0x6d1654001e080f1fd0023f0803a080035f080038f00bc4d0014080283f004324801e0200180022376404003e08313c30009f8803c0806cb3003380803608007cf00e7c480467d6ef8019a0808261002d34857a08000e30b18a080325a5a1400183a2164000604e5c0000a0431ac003e074e100078a0b640001008000c1080020b017221001e142c8c000c0800067060b1c80309c19d400065f90a00092080497300224c818a055f3800ae080fd9f00327c802c165bec000c03d0e4004e08002090872c080240844d800108dd60800080800923004c888006080279d00144480ea11f078006a045b9401380853a400c00e3d6c0146081683d000388802e0803ed700039c800e08003a101af60805e080ec5d00042c803203fb8001560801f670aab2481f0273954000208044530005908016355e54008c19f364009006b7140024,
  0x31058800220803bd10035c480300801bd90100bc8032653de0001c933ca8003001af88001e4763340074523214005e08000e908005770225a903180800e4b03004881940d41d000960801273004cac803a01a5b0001e0a158c00442daab400660801a3516fd20809408062dd01a748809e5f8d3c00b46721e400f625f318012002f2a801020800f670b8ed4805a082dabb00019080640800fa115529880180bb7b8001a08004c10516bc801205ab6000047199e800060cd5cc00360d3f20006635eb3c00300803263009f0c8006080037103ac088060656478004a080374501619c81420800f4d5ac5d0809808000c7079c60826e0806601012f6c80a808002090135848264082a7430002f480143be27c00040294fc00ba08000f100f76882b808021f5000d988026081da0d0008e4800a4b1b18008608026050c92bc802a0800f5b1376d88006,
  0x80a1c500106c8114090f2c00160800d8503af208014052aa800160c4d6400c803290c01ea08016f91c62a8819a08008bd013e7480161bfd6800301647d80042081cab300039c80180b94fc00a8080017f06005484b808001a308002a502bcc501180870531000054806895ea9c00300801a05015e3c801601f3080026080044900ec54802a3f9928000c0806737001d50801e11c354000a080fbb70008a08030080363b01c500807808007270080d08032067f4c002a0800a931308b8801c0801ea109dc20806c08ab55f000078807208021e90018e480500c14240018080268f003b8c802abb60c000401df040003208005db00aafc80ba0801025013ad881620211fc060c0800305004d8c808814f27401260800095080028301ad91005c0dd52800b4080eab90001f08004629da8003c08124b10006308002080084151755c80700800827008094803e0808e69001d908010081fcaf000c308014,
  0x800d1f20ac9c80c25475a00058080283f094b90827208020650048a48168336574020e08055070002a080ae0801df900084c800e57ba88000a492e04003c0802eb70037ec80501ab8f4001008007c3ae3174800c08000a703ad0480180a61f4000808225d7000be4804e080015d00e498805898d498009c779b80000e0b95fc00c4080065305dfb4804a080017f080072700a559007808015651049a8802210374c00660dbcd8003008020fb02d94880380802501000e98807e039cac003c080175d004f0480040800139289e9c800208984fb000028801608002e700a2fc80120ccdf8011a02abc40192081ca0300063081620ad2c9f00000c809c01aa2400fe90375800a0044e68011a2729dc014038acac0144c100f40046080017b0cc2d080260837a6b000344801c0434f4002608003a90144808066778db40018789f1c004e08003f57fb3f8805a,
  0x3b67400fc083111b00006482340825a40078080312d00052c801c0f17c4007a0802c93009610803a02c97c006e080065b120880819808005c900311081420ccfe40060080006d08002ef0f2ff5000c04356c005a0804c7902bd40800e080d5b50005fc801008003df0079a4800c22494c0030312a2c005a0801087003228809e2ad3e4002808092f30013bc807808b6f95000024800e0802ce30064c0803ab65bfc00c82a14440028080980b003f0c8152131eb8024608067bd000bcc812ab2d088014608338110001e480240a6e64009a0f3f6000d808143c90000f08020029690001c080602300070880d41fc8b0001e080024102c044803a0299a00018080a80b006150801e2f7cb400540800b3f1c496480e032d7f400ca080007f01d058801401ead00076080010f08003470137ad00020801b41000e20800a081087d00248480a408b99930000a4800608011c5016268806a,
  0x863a9f0002008094080160f00124880080801faf003ad8804c9ca2900102080aa8100072c80927117a800fc08000e90800125012a71031e19d374028e080e8eb006d288192028e14005a03406000e4082a79900006880122deb64003a080002f10000b30eb681001e08000f101d8d480060ea558001208005cf04e7ec808408003470209ac805405423400ba127dd0001208078e50076ec802006136c002e080120d060f90800c080a7150004688012086bb0d00003c801208008ef0680d0800608017c9040b0c81046187c40190080064100255c8024080095f01d84480842ed82c00380cadca300000482080aca3400680923c1d0000448322082b2d9000798803208c0d5b000034803a0800359017d60800c020958006208001af31b2a4803a0801e2f008070800808008dbc14c80801608000b302dd5c801e080006503739880da02c87c0040080238f00789c80142a92a400f0080035f905b7c80820308880146,
  0x8002d70055ec8048081cc7b0003cc8008080d8370005d4802a2f57c001320a83a4022808014210111f480460803e3300660080440802353069c088084082d94d00047081cc8f51e8000c086f400044080de6d0002688058026fe800544b0060006008217130009608032082b66100006481420803121001b48821c0800ac105df00804292358c0038080969d00502c80900803be1000ee48024080055d012104801c0802135000cb4801204be88008a20226c000208003a9006590802a08029e902d3448060023ccc00820801433071e38855a2713b40036036b38001045f01800787794780018511a28004408350f500005080520850fad00009c800208526af0000f8801c765d50000608007790020648068bc05f400240b7d5010000048022033e88002a0805b49014d3c802654d3b8003a15e2bc00540275ac003801b72400184c45fc00c6,
  0x80018d055de0803408001f3019bd8827008007db1f5408831218ad4c00e44192bc00d2080098f004ea8805c08009a900ef50806008124cf00091080642aab48002608020291577e4802a08009491c3ce880f00800407c2a9e8800c080094f1ac830801e10475c000ca1743c00180447a400281aff640084084f3f10000b4801264bab000140e19e80034080012533ebe080200805d950224e081320801537001f94804608018850c89d0809829194001ce3b5d9c013608000df080022309b329017401fa700170aff0d0008a01ecbc007016d82c01020803cb5017868815cc39840000c08b381f000078802c01e8f000060876a40012790fa0000c0802203000898801613704c003c029a0c03b47efe6400620801795033c38802e08111a300057c8032045ae8004e60220c00f007de9400061293d0002e0f1fbc0030,
  0x81b9730005d08104ab372800ee08002931c2d2c80060804bdd032ac08032080055d06a634800c081390d00044c802a08033fd006ad081d208040610013a4836c080136701029c8072080074b0036f0804808000e3255300801408a27db0000288076053dfc009cd12674009ed72e580046044b2c00240d1d9c00aa08002570449b0802a080058101f694800a08b038001206e79c000608029a1001128809e4d5c7c001e0dc0c000060801b59000a4c8018866fd400121374a000540803e6300e5b88088080e4a900034880f2080dcdf004384807808016c3000b6c8244247fec03f82e8aac0006081c4930000d080063367c400120800d2d71a86080720c654df0000048046080025f00c57080120801b230257c480c0080149f0088748008053944000a075be800322218ac003a0800e9b2ad590800208002ab00628480464c3b0000e0036bc0001004f1a00020,
  0x80f87b000674801208000e52c41e8800c28d6900040080006d032c1080020800593004a24803a08014e72bea38800e080016102551480300800f31008a348028080325d01200c802c080d169000544804c6ca2b4007233bd1800e662a24400b20f97c800f2064114004c3d7afc02ba14d2a8002408069df00043080f426fcb800020943d17000014800cc4a4c4006c0bef3c00a808000d3055b6480040801997003b1c8096083d1a7000210801a0be814700000481300800779479c0482ba7ec638002209a5db300000c802408001cd0e577c80025f51c8004c08004271074008032a78bbc003c0801fe700559c805244e080018808110e30007908124080315d0069a8818c144e70007a0801f0f0070fc8064080266501da548066082030900010880680800d2102d2c880de080058f1c4cec805802192400020801d2303a778821008094c30034e8805402bd8000520843d8f00036c8096,
  0x817deb0001bc8056ddf63800540bdb8000ba08004270067048010402c5402720802e9300336880fa5210ac019e082a83f000b8880300800a393f6558804408001850cb2f080182a664000cc08006b9016d18803608012d111870c801e01ca80000c11df8800ba01fbbc014e08021af01048880a80802fe701b1c880b4433ce0001e0800f4f03b34c8038028144004808006f7007ea480180885fe10000ac819e1d6c1800400800035229428800226342c0012080033d00eff0800a080103900d4c480322992e800340807d4d00d59080269a705c002808003fd1009d4806001b9e4002004a72c0052662a3000140801c9908bfa880340a26600038080ded700037080dc2412d8036808e4c8013c0800119070890807208892910000cc805a08002d731c54880380807ca3005218800c08006a1bfe370800cba1178007608023c50010a4846e0800fbb2006d08032,
  0x802e37020f88807429a4600054080c487000d18805e08015f703e31c806c0b1bac000208890c300002080420b035c00c0080014b07de4c801c037efc00ae0801e8f000b5880aa01b9dc008a080005908000ef3a5b6100521c385400600800329009a5c82f4a19184001a0804c2d033d60807208036f7000724803008016f90053b4800609890ad0000108004085fb970000a880620ea07400c005beec0366cc621800a0082d7ab0004088078080023b01e0d8800818c388000a082dd670006cc800e2a57e8001e08162c7000394800a080ab05000c788056080ad810008d4804e080be5d0007f08034169e78003c080083f0744f080e608025f900a67c80dc3c95c400120800137012e2880de08042190004ec83de1f365000080ec8a00022300a2c003c167afc00500807f6d00a25c808208055790015008002080150521d2948018a3a09c00220803215000d6880262143640034,
  0x8003b9037938800e0800b1125c1cc804208088030013d8809a0800971001ac48014697f64001c0800a93001c448062080004f0d589083b402c978011a0801eef0054c4802817064c000c079d04004208002bd07831880243877e0024e508c5400121395e0002e72c8f4002a080994900b6d0801808000df9504008018080d9d3000450802a0801af30af79480180801933001a6480440800503102d1c801657100800c20801d89019624816807a39c00d20800f07099460804c08011051be268805a2500ec008c4efd4c01200807a6500046c8028058d4c006c085c79b00021c807871b86c001421a73c002a7a166801c00cc8580104221e60005808e02f3000030827832744000907a1aa0005e093c6c0006080c9970005588006087fabf00003c803e0813af5001d90802a0802ea30091ac802e08002a519b360820a2e4c6400200b8a8c0022,
  0x81adeb0006348010082af4d00006c80d82cc00400de0801e0b0020708014032038008291d7fc003080ad2c0008081c8bb001994802424aae4001e08037450035b0814e0801c730306b482ea080e2750007a0826814307001e81000053080007f073181006a1b468c005008011d10012a48006080022305d700803608148e70001c4800630e46800be08020ab03d11c8014cb68940016080050904393880201bb3a8006c083210d00052080120671ec00287dccc4003c080097701442480a208002e301b750803c08000bf1226e88014021bf000521b94a4018609726003600800115080062f0151210162080184901958483ea02fc2800560800a97003494800c080a4f3000ecc8046082f380008061378001c055a700068079420001e08027b9001c3c802a034eb00010080015111c3d0800e080240b001f9c803c0935a40036080b6ef00b650801e081affb0007dc8106,
  0x9d225f00000c802a2d8580001808e470001808003fd082560801e039aa4007803957c005601dc380136100013d46494c80de029d6000aa03d2d402b016fb3c00680261a40046abd95000029814b40028080183b1ab26c8006080055710c110803208009e33626e480f4094adc02a20800e9507dea0818608056ff00089c80180801bc50bb30c800c0800a930b0e04801008005cb0b6a6c803cab57fc015e06cdb80018080e995000c388010564618007201aea4001a1600d0002a05383c002e086ff2f00012080420814a2b000444807e292b600066081f49f000a74804208039bb073e90803808005510a5c2082800802c8100072081bc08025f9002ad8807405ac4000580e103000600846273000090802a080045502f364803c0909840036089fb510000a8801a02a8b4016c08127fd0022d4802c080564d0025f4801808001cd121a448024,
  0x800065080008b16c5f10014052df800ba228794004c080047f051f548018024354000e924790000c08026d50cec988018081f9b1000e78801008006ad233fe8800e04a62c00c408018d920286c80542fe7940014080013900ca0c802808012fd00a0ec8080080195104069c85102f1c7c01ba0af05001a42a361800ae080021d1f518c801a08073e7004b2880160842fe300006c80080803c0d01a6e4800c0816513000314805808000972dbd24806608002870e61a880bc0ef8d0001c057948002408009eb0db3f08014b7ce0800460d698c006808002a10800455011735000a08013070024d8811a080001129f1e4804a295c9000c650546c00d80800e5d10e84483d89fd8440168100001d77857c802408012310014a4804204cd48008a080bce10053e480d00dc53c003c1016ac0012081f2fb000138803602b3ec003e02d7f000880992a0000808000c5360250805e,
  0x1db00004e1a18d4004c080df3d00450c804e354510003c080401b04d7a8806002b1e8000e089eab3000074805216efd8004e09cd44000c0979bc002c0809f89000e1480289b217c014408105f5002cdc80b6476d080474080020b00e90082162832ec003605b0e8000a081afbf000204801408004c1121da4802ea61070000c080007103f5e8805408004430124b08038080017508002f500a1e1000402d0480054025bf0000608010a3235d04806201eb20002e0806557008cc48018086a6c003e08011c31c99e8806a0812c7100012c802003b96c005208002098a43e08044d943c8001c08010f30cd6e08012080011906a2b4838008021dd021a3c823e080210d00fc00828e080664d01671c807404d0fc000401d3dc00560879a9b000058805a08050ed001204800608865870000b880be081c54f00008480060800101ab6300800208082f100631c806a0c7b48003c,
  0x9d11c002c080e83d0032fc80160804eb5000300801805f610008c0471c8011e025d0400b00800e9500a334800a080006d054a388050080425500d4088066080127924de2c80100817d2b00084c80500801349004b5c802208074dd0002e88096081bcf500081c81f23b2c98002c1c00f003760800a61001b6c80860ff7780154709530005a431694001808003cb0083dc8020080115907d654801c08004430048fc803c080771b00321c8020435094002a095db8002a01dbe400220808a85003810805a42d65c001e080ebfd0002a080060806ff1001aac80145a5fa4002208097330004f8809802fe18002ac4f01c00582b014c00320802965009fb080b404ab28031808007ed001d9882b8138fe801d80806ca10036d880445675f00004080cf61006858802a0802773000c24803c01b98401400536bc00127ec4e8001c08000c108003370bcca10050,
  0x80003d7a4d088006080037300750c8020808e1400541ab2dc000a0b91300030d4c7f000060832a79000174800e080648d000908804cb00f10007e09e01c00300706bc01a4063b94007e028590058e79ba4400620801223002110803408104890034f8803604631400720346f800b601a39c00162ad7400026080953900035c801202c1b0002a4c9ec400540836aff00055c8018c1ff3c001608000890212288018080011b080033700d3f9008a3e8fec00140804de1001894806c08000fb012d54800c03035c00786b6edc003406e4cc01f417f19400400800d4f02eefc814c08009490075bc80b808002952190b4821208e3fa500001081986c4d80001e850ea400700812739000354808a08003f502061080300808cdd002850803e4d24ec000a127c20007e498da4005c080470f016f1c808402251c0010,
  0x1f989c003e080f7b100221880220448d4002008006650262648018b999cc002225c3500048080477d01860080e608689400360a5b1550000088018081c4ab000088803c091660001609f63c00620806aa3000430801089d6f000080a3a0000480515b0007803488001c8023d7001cc08003b3027ee8800e085dbc003c080526d015a84806c080061700ae4482142b7db4002408003711523f4802608004bd008b708154080491f02bc98800e5b32440042080215b004dc88016080026902bc8c80840800d0f0bf81480500514c400f629aff8020237b7a4004e107ef800120803bd70262bc80240802f0502ebfc80320800f294ead7883840805bd500241080e4043d380012080ffa9001f04800a0800dff394b3080442ee5f80010acce7800182e4e68005671e82c001e61d7500006d4d17c000a23a2d0000c,
  0x290f400540802a01020b4480260842e3b0003b8801c080b05100069084b00801ecb004290826a09eb82d00000c8068080099b0286fc804208004b10043288082020844001aaa5330000a08001df01b27c8032080030101eef8804e01fc7c0048080019908002bd00df1d00a8038e4c001e0800bf50014e0804e0800b5715421c8012080079d011920802a1456f400520800eed060048803008010a30045d88044a71b00007802bdb000100868647000150800e0801ab100127c80484324ac000c08001e700c0d4801c08132cb0001a480a4b921ec001e2480f000780aee80004c08006d300a398800208003e502195c802a080010701c150812608004d501e274802e080365300178886545309400102085d73900006c8026083649900005080369014a4003c085f28d00013c804219a1680034080071f13a160800807a2100046080092f057594804e08018f5003af8803e0805c890018c48028108b64000c,
  0x24708002a08165b9000294806e64b6f80046080132d002f94800e08032b302b2d0801c08003d100910880f0080033701a7d8801a080166f020ce48036024b1800600c8d0800187656280006080f02f003ac4801e3f9140000c08052ab00a618800c080a7ab00593080060810795003cf480664c8ad800340800a67185730813208098c900039c801a08000610683d8804c0800335006ae080021da44c00760800aa908151080443277e8000a086a07f0000248068105cdc0048099ddb500001c805aa56100045c0800757002fa8828e2cbccc00641468bc008c080a53b00040c801c397584008a08001f70b5e00801282b3cc0024500dcc0006080157f002058801e0800d2b02afe4801408049030006f48016666828001a34b16c001eb53598005403ab200102080041900440c807297a1e80040040a28007808006cd024768802a080059f00b61c803c,
  0x949aec020408007c34f1d34822e086114100008080ac08004eb00d54880140800b8d00be00804608fe71100003c800e080025708005db00a559000a03bafc002cabe584000a02b6f8000c083075b0003c0800e379a0c003a0fbeb00048035e2000ea08079f3000b34806808047ed00109c815003374c000a080042d034368803c351b100018068820003001a040003c080037701876880300800107ddaca88018081c48008c18d8e002d608208c90000d480ea08056b101ea6082a00958ecd000020800a1429d400e00ba2c650000048004588dbc00300a99d4001e053778011017aa88000c305050005a020374005a04b478002808124690033d880120a1afc001a09a39db00002080820973bc00b451b664009808072a3006f2c8034080240500d56c803e22e9a0005e085ea5d0000fc8150080002508002dd381a5d02d6080119b4829e88288,
  0x60000028eb5dec270080025101ae6080a0080020b01452080420ec004002c082f9e90000c4805810050c001ec78e58001a035144009608006476ad5a880060c13c40022472488003e08041f30348dc800a02e8d80018081352b0003a880240800d870010e080aa08f93b50000148090080226701a0848384,
]

theorem S0 : RSFrame.seg 52999859000000 52999859998724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500100510504114100514100010414410514551144114111054515445111514555451555115455414511455545455451551414555454555514555555555555555555555515554555515555555555511554515555555555555555555555555555555555555555555555555555555555554455555555515555555555555555554555555555455515555555515555555555555555555555555555555555555555555555555555555555555455555555555554555555555555555555555555555555554555555555555555555555555551555555555555555545555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999858991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52999859000000 52999860000000 52999859998724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500100510504114100514100010414410514551144114111054515445111514555451555115455414511455545455451551414555454555514555555555555555555555515554555515555555555511554515555555555555555555555555555555555555555555555555555555555554455555555515555555555555555554555555555455515555555515555555555555555555555555555555555555555555555555555555555555455555555555554555555555555555555555555555555554555555555555555555555555551555555555555555545555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999859 * 1000000 ≤ n → n < 52999860 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999859000000 52999858991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999859 <= b) (hhi : b < 52999860) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999859 52999860 RSData.cov b hb hlo hhi
