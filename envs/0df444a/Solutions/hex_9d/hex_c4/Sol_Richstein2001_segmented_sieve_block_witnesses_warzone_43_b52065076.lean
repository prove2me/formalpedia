-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065076
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:15.227+00:00
-- url     : https://prove2.me/submissions/b4252ef5-8bc4-496b-9e5d-36530b78aa12

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065076. Every even n in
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
  0x80043f62adc8818e08002ef05eccc802a03f1e8009635c084000a0801e3d005e9880320861f9d0001b4800618ad98000c08000fb08001752522e1003002054000a6080013304593c80140ac474001006093c001e0cb0700020220f300010080060716da30803205e774004c882aec001a0e13200028080146f000ff0802c26297804ba01bccc001218162004c2484be4008021605c0028080e08f0006e480060807a9b00ef4080087de630000c08007090044c88006097cca1000014800ccaabdc000a080b875004b608056080b6b300484c8006379fb8002e5b7b74008c2a173c0030679b940018939184000c05324c001c225f6c002604bc0800181bea2800466fcbdc008608055e701d0c080480be19000460820eb500012c8032025e400046ceeb54003007c98c162e,
  0x2febfc004220b41000c8850a0000300800a49231a60808209f189700000c8006080431f00615080061522ec007e08008692cc748803e0804f6d003a94808e02151000120808c5d00144c8012080477d004308806208001390912a480ba33145000040800d3d43c7e880fe080048100ab4c800c080020900890c807e0818ba100011880d60800f3109ed0c80d80e6c9400da08046f900173880ea083c88700013480527c5e1002d80540a00082081e41b0000cc8066080010d026730803608694c002a0800281024270819282926c01a00801e4f000994805e0801169036db08026080d481000c448012080137b1a650080180802c2305e190804e2aa6fc00182908ac00280ab553f00000c81c8080016f012da480084fbdb400ba0809787002ce0800abb57440030080003508001010c72b500240809d2d000a44821c99ff3c00fe03a870025608019c7098a6c8002082b847000700801250f4740142,
  0xbad14c0068081f4210002ec802a08013673ab4d880880800a7f0c0a0880084521680028042af8001808012731e2cb8803e0803b530006dc80460800d2d1ddd8080500800515d59fe08018096ef0002808638a500012080382235b00022080025f7175ac806608001c1026ca080442e7078026287fa4405fc080033532fcbc804008000532b7394801a0ad728003002e70800ba0801b4f03701c800421c68400024733a8004edb96bc002403760c0022080077900ff608066451d3400200801039003d9480060e702800040c0840001e080013d0566f4801e0800e5d03f0a8805608000e902be7480041c57bc0020080ad5d00088c80060800a13002b488040b6bc0800785e00c8004e08031c700acd4803269aa48002e0818695001efc808609443e5000010861e0803455025b7c80720808ddf00853080761a55cc003c08419ef0004ec80480800e7d00141c8024,
  0x5533cc005e08003711c7a4881020ec514008a080002b052440869008002e30c62a0803e091ff1500003480125f398000287309b0006e08002c502a0bc803c080cdd90002bc80844de9c400c40b1da40032080775d0010d88010080017bcb6748800e08013df00172c800c04755400b246b690003c05d258006e7be00c000459673c000801a234001808036b9000ae48036213ed800220dc59c006c02c2a4001208003cb005d1880140800125080035f072a410024a12b9800240830a9100055080180800679a30d00809c087f92d000028801c08084af003f30800c0800c91085ea8806c0d91a000140800bf5278f9880c001e208058603225c027e0807b55002e70807e235694000c59c464000a165dc8004a080642100041c800a08024d70007e080060801181002634806c0800829a9a9f4801e0806d93003600800c080155f02497880480215280006,
  0xdb1958002e14b674001a08017b3032f38812c081708f00043080a008013ed0462f080320222d4000a0c169800120817e150003cc8008057c74002a080fd6d0013f0800601b944000a04d1f00036038c64000c3f6a8c002c0800239677f248018080010f23104c808a098f3000b408344c30000c88082882da402420800bfb00a5e084b6053d6400046e7fcc0014076a54002828956c0072081234100099080c008017cb048330805408018b3001d28801e01c3d4001a0802e6f016a68805808028bd033708800c2154900018080094d00ae008038080cdd30002f080a8080003d080004f0fa7c1002e03dca4004803f9e40020023b4c005a08002ab0142a0802a0c364f5000004803c1c4d440040097661100000c80cc080062303cf0c8024338b7400060801b47011c58803008082d5000a98800605817c002409e43c00420e8ad0006e,
  0x8ee1f000400282f0001e0219cc005408000650446f4802a1393c8007e0dcf8c000e9fbb6000048a6d98007e2d321c003608044bf0316b081ee087fc2100007c80d0082ca8f00012c8036080098940a56883c6088ff7100003c813e080b9890002408002025e7c00820802ec1001608817408021e5083850802a0803d2d02a81c8056230230002a1467dc002805664c001a0d9f480078ccbd88000c0800191052f30801e02e4140018080f5b100016c807e08699800c008010c10010788016080eee10007d4815814ece400480800ef91c541c80040801247014de4801a080004708003f1035b61001608003593f8d848014080091d010a6c80820800af10038288050030ad800246a02a002da08013bb0035f48312080004340f0c880060801b9d02f90480a2120b58000208000b50dfc6c809c080206507c75480de08022090b92008154080119b1db7b880204dacb80030,
  0x22710000e03c3f4012a3265e0003e059a9401000802ba501e5ac807208094970006008092113594012648e4700426082484002e080007104d328803202722c000c08006a101ada4802e080014b275cd08002051c5c00280806a8d0057e4800c9da12400d2028b0000920800a7b005464803622973000520803eff02afcc8036080ec29003720802044f660003a87a07400b6080c59f000dc080d608257d5000b1c803c2b86cc0060082a4ed00012c8008277ab40084080df1f002314805808dec4002a0803be101dc408104098be804620803e5700582482c4057bfc000408004fd8e05548072062400000e7ebee4003c08055630093ac80b2080014b0156a8808081db3800820807b8b0052a4801e2943180006080e81b00075c804a08009350f2a8880160a3854001e080002f0a7940803e040c64000609c5c80024,
  0x80653f004a5880f605738403000804067001f1482b4054944003a044d00003808001cd6207b080340b8b780044716260002a03ff340018750ab4001807a1940060147af400b80800ad9015354803e08002650283c080301d3b6000886991b000360800ef963d0a48002086ce0003a56121c000e0800fad1d0e3080420800371b627bc804608001df010440811a0800a8b120da4809e080062300a510808e23bd4c005c5d1994013625ec3000440caaf8006c080042d0f15b0804c08008bf01039880c609dbcc05f64890a0002808b42db000090801a179adc00060b54f000340c3048004e094674001e0800469034cb0804a1f27cc00b80802983038034803809a6c400100801d390882fc8098080413b001b34804e08003550117b08004314b680024180001708000470e0a61003e01f46c004205a8600028,
  0x53e43400243a9b84001202dcc00036080f043004a3480204fb4fc002e120b8800545719b0005a01a04c00240803605002724801845d2b4000e2468a800284445b8001867cae8005aca4d54005c51cb140022516b880042080067f1c8eac8072541a100048080010116062080de080050b4ad4d483860802185000c28831208005291512c4801e080035f34a1e8803a01d49c0032080227f09aea080702b6740001e08007f70a9efc81a608052a5001688800c08006fd1f10608004661a2800501286c8001608020ff10136480c808010c9007f1c803a09168ff000018800e05095c0046056fa00002a2a25c004c080144d01c50c800e04d618002870312800245e6050002a0800b3f028d64801a08007b51e7c28805e04be7c001208012310226c8800e047e94007e08ca500112023c4c0072,
  0x80686b00234c801208001d3007b78806003be08009205372c001e08008051636a8809a08743b10000848020080039700503c800404d9ac003c080114500126c801402e8a4007c040c8c002c25421c0136335430003e08009077e50e4800408013ed00194480a46d547c000a080fabb003450803e080095f005f6c8036082a1370001a88046080023b00f594814c08ee789000014824608017091116c8808a0322e4004e09bd687000008800408006a1007200801293cdbc000e02cbc0008209704a700000c801e080152b020e80803608043390092648054356ab401e2080022d0442d88414080366d01318080c0030200005e080017b27f1ec803c02f9940018080017f080020b0833f50006028350004208000df2074d4801408001a3019b2c8076080040f5bc9688050080563f01b298803606bbcc006408001a540f2e48026198bd8005408017a5097af0806a04923c00123fef880006,
  0x8020690142c0801c0c2da80020881d6800d808d364f000088800c080003d3f458080400800101036000800601cee400120800287026cd08002083d0d9000154808a10ac78002e080038b0373ec81020800283080035f005ad900500800bb74c9868813c3c5ac00366080064125980c802a08036d10018608026080044300d7e48010080007f08003fb04e7bd001403a15400b4080030100505c80240800e4b66a24c80cc08138c700037480540833dff00007c800c0803f0d053f8480280801511017a848002080b5690002f080420800d1f0e3e3c8006087b445000020811808032cb05c430804a0837bc0004024084006e31d998004608606410000cc80080cb5340066081297d000f7080a808149530001408136080060d0071ac864a080819b000dc08048080203300d97080280c77a00012034ddc006c080189d000d1480900804f190022bc802008016af002e24800a0800f4f02e230803c080122b002c588018080116927bd188066be5a8c0018,
  0x7c8274000c0805e2d0253248028080955f00084c80320815f0002a01f5c40088080003d08001b103f00d000e034310002ebe6c5c008c034864040608f4300008080013d025b4081f684de2400f227c190022c6e73a8000629e59c001a9c0478002a091dc6d00001c802a02863000b431a2d80064080001d1bba0080180800611518af08068080229f001300800a49d90400440804c0f0018c4801c0830bb30006b48018031f2c005c02d3f4000a0800b0312b85080421282d400201d008400820805363005b3880d80806421000a0881ee080046901117c813c080051700333c802c08003d79c470c800cba72bc00b4080341900289c803637fd60000ad125b4000e0801d41000bb080300803df3000410806c4ed4d80232080267b07a88c81ec0805aa9006abc8008a8bf9c00400805f4700084c801e01d310005a08023c5011cf4809e,
  0x806079020dd8805408003131c1850805608013370041bc80600951453000014803002236400420810fb50000e0807e080b3f9004114806608045130005d88046c3a8e4017cd360ac01f00801231017e1480b60501b8001e0800da368518c800c0d82bc00781f64bc000c0e186c013e08000b36a2ad08136080f911000c9c816a1fb79000b2080085d0cc7d4801208054a9001068801408002cf07f30080041258980042080137b05f1cc806c16d1e4000e081b9b900008080940800805d99518804801e46800320819fab0004fc8070169764000608005171c978880da0ac1540054044b84028c08001a5d65414804a027550000608005a7007a5c819e591b3801963635dc02c454bd6c00328ea6f00006be71ec002a080003d03f250805a08012c1000e74802209c74eb0000188042991e0c00180801bef0009cc801a05f050005808012bf0e71e08002,
  0x1d1fec00040484d4000250df88001e08fe0c00180c51c4001e080f9770039408006080a0ab0003f4803c279e7400060d77d000be0800061073f8c80260a31265000008802a14c404011a08000d3061ea0834801c2d000f64b7f64004c0808ddf0003e4801e0804b25005010809c0439680012044cf401e208005bf05b270819e08017e1000df4801208005273f4730805808027c5035520800c080195b002b38800c7ecf90000e0800b8d1a257c8016080077907af5880140800b650058c0801c03c138004a080041b02fe6480580800c9500792c812c0802597056c34804a0411e80004080013908004bd0132310006080015b6a526480ae4b661801ce084a57500003c8194043114008a0231b000280805c050009c0807408e8e8013603153c00ea08011f5001db880020800c070db04480300ef41c014808105d9000294803c0857cc500003c80e408005c9011c948006,
  0xa76380034080040f005d3080540803d91000c78803808013af00114886120298e40022080a7950002108042080099b00a68c80320244d8000408000bf0800101733141000c08012fd2138b8802408002775d02a0800c0801ab903637880300256980048080051b03139880480801471256f38806005fd48002a080501d0248dc805a0add00001e0368340008080173326efe4801c080031d115734802a0800209031d588212abb8b400040801ae3009564800803bd4c000a08043c70013c88014080425500fa1080300360b000480802501014840800c080085900a3288088280000538734880800800c95195fb881ea08003fb07b29481da0800869b85c3080060f6ccc00980804dfb011b34814e0800a7500883882b2080e951005bd4804a080006708000ad090d410006085c8f300010c80100801e2f0b88e4806c080008b080029312831d01a4a690d400140800a3d06a24c80460810dcb0048c0800e080050312ae5c804208021410023208070100000d8e1ac08026,
  0x83a54900007c801008004fd4011248018083dfd3000414809e4cdee8001c8bb8a0003e104ec4001201a980001008111710035a08030081b619000300803208016cf2151bc804e08000432af8008246080bd0d00063481a20800059080019117589100620a37a400460801e8910ff2080240800c5b001e48802421a4d000661f293c00060800581566b38805c0806139003ac080761fecfc006e023dc800340801cb500087081560b27f402d6080010d0108788006080078b11b4dc8014080006b08000b50579c5000409f5ac006e077d200022080015b00ad6481100803a63040d9c801206d4d800de0800101039e84803691eb900048081082f0015e0801e082c5670000dc801c080351d0015b480900801e07007944813208052c30005b8810a08539ff00003480a808007cd00c70480420801343016c0080540800239018c98805208039dd0095048032d8085000780801069000ee0803608020ed0191fc805279d5b0005c,
  0x801541003dd88004023070000e080227f00a0ac804c03065400a218fb2800140807967001130803c080320900935880401af44801080800269075f4881ee472f1c00300ef984001e2d5d70001e95bab400040802d89007be4801208000c50204a8802a0800dab001fbc801406567400360326c0004c080098f005a188024036f600020080470f0005e0806a0801a87003ef4807e0fa3b000d2080183502b64480145b0424001c0800293027b04801e0800755d4361081460800a8104efdc84e61c1888009c02f000002408004fd015818803a08000b528d16c801a080016707fab08072992d1c002e0803307031c5080ea08121570000e4800202bfd8004001be580002080006d0306ec80040802e57001314805a05ed88007e7be5bc00304a03ac00420813b89000108801a12230c004040b6240024019d3401b208034d3000788844a,
  0x80062b205500801a08000610c2da4806a08cc973000078803e08006df0acd84801008020ab15159c812c0808e010005ac801e01f1e8008c01ce10005a2a260c00f0080608500098c834c17610c00149f099400102f775c008408732ef00003c80020c4e10002408002f9a1ddb884c001a14800604d3898004e3c291c004a5f6038002e0a9a1c000c47c304004a08089950007908024559da800520806fd300feac804408013ff00337c808432e84c006435b20c0062033158018674f8c4009008000df032f848018080df3700019480180d057c006408004a98d2184801e08008bd004a588012117dbc004e046818002008008e100647880280801025014a7880081d8868000408000e30353d080060827b7b000da4805a080078b189db0809037d01004104b71b0004c0801279025758824e07ff9c001008004690051848032,
  0xd7637c001a0800f470adfc080764803cc0036248988004206db84001839c8c400082b811c003c08020690028b480220800ef9001d58801807db3800600c8238005a595e9c00140800b2300174480040537e4005c080094d00c454810c080887b0013bc801a1d7a7000a602c5ec0116048ae8003c080ef9b000b60813808001f706ae50800a080cca7000ec4800c89e83c0062022c40002a075dcc0028b397fc007408978c700001c81ce08015cd099bd8804808b50d90000888124080015b0266408006042b1c0078080004f06d344800c08029c30073a480240800509d7d6fc800608002ef141a988006080ed5b001914801e08005810159f080320800e8f13ff4c80ca08142270003a8838c01ce8000220867843000084800e0817cb70005e08016080015d080026b01fd4d0002031370008a08001b70d9274805e0804b3b002ca080300807dd50014408012557724004e,
  0x58ff40000c2496b800ae0809271001c6480420800e35007738810801eba8012c16fba00046080035f004fd4859407aeec00381d10bc0018080018d56bd6c8070099c9c003808bc23300008c809a08009f7031ff880620800fd307daa48006066e780022080485900033c808c080184d0014cc80283eea3400300807b01000ce480320840e9b0003e88022080038b5fb8fc80424029000014d5e878001606045c001e080129715cb7080600800427003e1080540824cfb00028880600f05b80020031268006408217ed0003c0802608005ad00e42c807c080026b00eba481920802bf9000a68803c08002e702e26087760ce3fc008a6701e0002a08009238dbaa4800a08164800324ed3e40006080c5090001b88058080002f194b3880020ba02c004808007f70cea94800c0393a4003608044f9003640803408054530008e8803c100002b080003b881ee100120fecdc0024,
  0x800f0d01069480820800071080018507d28100300577e0000c080024100a0c8809618a614005004a18c00583037ec007837f4dc00180800a3d028ca480021208a8003c2211b000780800035080040906c101002e08aa21300003c803604dd48005008002f90132388012080142f001a3c801208aadd7000050802a1c2db400d09510b4006c08000df0337ec8006080051100310880ec19df20000c0802e2d007ac8802e080023b0074ac801a0a040802fe9c084c01569a05f0019209500400320825741000388800a08001a509fec48032424a30007c08058a300cc78805c08001cd04682081c00803a87054de081940800dfd034d68806a0800eb900c99c800208040eb03cfa08018291250004ebecdd4005235409000380800d2b0044c080161637dc001e0709c8003206a8dc002e272898009008514bb0001f88098080247d001348810c0800685010a708038,
  0x80ca7300305c8030084ad0500009480e208000b53b28c0811408007bb02fc8881c2080094f9c8de4802c08002e303781c800a080c02f000498800e051574003403780c002a0802d430846308066080013d013224809e182858002a0fd8740166080649f00d5788020d21268006008007730021e884801e2d0800422a3004003c05e1a4001e0804f2d000490804605b0ec00b608127d30002f8803486073000240800c5f40edc8801e01dd0c000608013df246f00806801b3d000cc111b680264080006d03c2f08012081ff1b000c8c807064ad9c0042080065b002aa880c602e9a400420801597000e28803005deb8005a0800fbb008c3480120801de119d700800c080035b00acc880de01a5bc002c1643b4002e449598006e38b5740022082395d000558807a080319f00bfa481d80805917006f84835030f7b4006c080166f2eaddc82a0a15a54003c,
  0x80024150005880607e53b8005c047cc0001c032fe8000c58f8900026157474003c4f6994009a080877f004ff8801a08f0e4004c0800c07006e4c8030473c1c0044197ecc003001df6c0028080026b54f714807e54ee38007201c2240060028bfc00c2060df0003608050450343ac8012091be0000a109c4400b6b0bbe00148b3d030021208017d5030d7c84240806b9f00bb44802c06e16400c608001c19db10080a60800581004a1c801a48fc8000040800139779aa88020080052f00e3a880467206b400364f1ac0005601e4c400403108fc003218c5f0008a0be094001e04b8e0000c44af08002895f32800122b691400782e0d34000c0806d7f00033c80e60800ceb187000802408044db0281688064080051bc648f08014027128028c08002e74c9a108026,
  0x81da6d0000ac800c991b14003627fec80058080094308884880084bda4800460422ac003c0e97b40002080412100b7a08048080e449000130805a1558dc005808036d1047ebc8006087ced7000060800e1096ac039ac6ed90012801f040001c01c2a8003c080033d009db0807202438400140801de1001ad4801608111df000858807208000bf031dac806008141d900122480aa0800359012c20832a138f640046080025908004ff011e810080024f8000a60804f63003d44800e080185506f598800605f69c00640eceec000608019510078488068080078b0f473880340f9600009608069e500030c8008080bd950038d4801e08111e90005f880040cf48000020800d013a7bfc8022d730b80096086396d000054800e3573b00010038b50009608488e70001ec80860802eb7000908834e080442301669c833008015170051c4801008003f108003f500459d00540815ee90011f4804e,
  0xe36c400180801d530912cc8006048ab0004e0fadf4001e0800f4302adf880444b9d30006408000d3c177a8817c0801a3500ac308360158d5002d40806efb00277880141894a000180e9a50003a080003d03e09480300f5cdc00365e1a300008080539f0074e0807002e74000660e17ec016e080020b5c8938801808215470001f8800e6b156c002a08139db000c08801c08004e10231c0801a080055d00dedc800608023ad017480805279c554003c08003b90b0334801401f21c00600801835000db4802203235800560219f400180800071cab194803a084a42900016881ce0805dad00c75c853403c2f40284242d44001eaa8d60001804cf70003c01f418000a64193400420800833020460801e08007f700b37c803c23532c0042080052f61a3e880180323880050cfa1c80028080150b064a58800e0346b40060,
  0x8019c700cb04801e4b3c18008a0c8e8c009607c90800608b420802a20f35a4046208506cb0002f0809605acf401200835f8300013c802408020b101118c803c0816933000aac8006081b00b001178800a08023090020c4801208b26000322b678c000a0800a8b086688807e08678400420801d7105bbd880f6080076d01352480c201f438001c080006d034500802a4c12d40090080018507df7c80320c6d48001001aaa80012087ee1700006c806c080aa17000654807801c3a400500806d39000d3481920800be1001e988276080358f000ff4816e080047f01b1f0809a08010af2ee534800c08005ab0026f4802c080bd4f0004f48246080071f3ec7e08144085e6570002688010623dd8000e08002e725fc0c809c0800511007864801e9cec08000cb1b090000a0800b6f016164805a080534700f97880120802c0f0009248072081088b002040803004c020000c08039eb00a428801e,
  0xd32b0005e080cc2b00327c800608001b112eef880ea0802513010434800c113ab40140080269f0008d481a8080154304dfdc813e08784ed00009080c8061660003c66d598009c08038d7018890803c08019150046e88016135bdc00480800239024b4c8024082cec700005481e609a86b5000018808603c13c0018080aaef00a57c800c03413c0040119f4c00180802cb704b0848062caf760004e02f644000a86973000840806f61000ac88072c69804011c08075a70002ec85be1423d0003408064150016f880140804603007580801c0a7898000e7190240052028bd80014037b2000d80800083030110c0640800dc9002e6880a408004cdca5aa08022080042d08004eb0048b50020080116f0111d4801608000ef06def08006080d9450078e4802a088f5a50000f0801e08000c70a053c802c0806d3100c41c80b4082119d00007c80125fe8b0001e080cd3d000124805a080026b1962808016,
  0x2198c800045c25000008494110002a0844a7700004c81c60800a6701f9b0839208009850b3384805808060650008ac80181b6f3c0012494f88002408005b305016080020670ac000a1ea488002a8bcca400560523a803a644742c009608000e9134fd08026021214000408009a3012234803257b5d80018192218005a08016e5000c2c80180397e4002a02d5b0000a08008ef0029dc801a414e48009a080463901c014802608006d3074b28802e02a96c002444754c002608024190bada8801c04ec0003b617a6ec00640800653002f948098084c16500007c802a8d212800b40802f6f00caa0802e08004490077c4800224bd8000240800119023af8800a080011501509c802a0825a750000f083d4080032902780880d0056628009208032cf02f93c801208003f500de4080063ed9f400221af0d0001a0803eff009d0c8006,
  0x3178f800c285e77c004c080bc5d0001d480800802afb000e4480820989e3b0000188146080009d080031305077503d608c1900090080092501e21080300808e510003308038080003b0971e0828c0874c41000168800e3bb05400060809ba1000be08022a1ebe4001a97cd18000408008bf061920800e080a4cb000a0c802a792c5000042b34b80042080136d004bb480660804e7900316880b617198c00220726d800380808281013288802e080041b014b2c806eb97f80011aa5efb4008208000ad121518802615b7c400908b02dc0292080078d1263788350080031304bed8807c080017f295ce08036352a4c014008006a3006c1c81ce0a8f98005a0803833006914807610b70800480800ce5004128800808004251b12f8802a080b15b004c7c80360ad60c10000088088037fc8006e01d81c001c0801f490dc14c80720ea09000120aa49c002608819a30000e0800c,
  0x8004d570360082820823fc01ce080118102cc60803a527ed4012c174e7c000208018d1002630807e080158300c794802a68ca400004080014b5beb588024080001d080013935d811000c8340d8001e8be2c400302ca114005c0878923000034801c080016106ac5c8044cfef7400043aedec003c080020b118e3c81920800049043860810e08003fb017454829a9de630002c30ff8800ae080109d019fcc802a081c9870001b8805808002ef00ae48815009168ed00001882fc08006d901b2808066080bed900166c800c0672c40046080908b00453080028c94a4004270be08003a09773ef0000248092080b4c1000bf0804e0847c6500007c801008023590dcd94802c0a1a3400120800f070a2058800a148b9c00c8091eddb000014801608000c708001990d4569006e1d42a4001c080994003201a270005a0800eed0032b4802a080b2d3000f68804c08001af008fd080ec080058f0112b88028,
  0x8024af0487448096080421f013458806240045c001e0807ca3000938826e080643900287480060800139029520800e08004e10c823480300803b81001e648012080004908000619aa50100040fc7f8000208c61400b80800e87001b3c808c080083f07e67480f4a7bc4400920803463044ce0802e0811d830049a4815e08a959b00008881c0025638021029cd18006e08000c11cdfccc034080b215008bd480080801a3f001cfc80468fab880036080060d19b774802c0809f9500763c80360800c83185348801c48b8e001380800115077910832ca69af8004e0305b4004e720920000aa73c1c00181c2ffc003c4106c40012123a80001a044cec0028095f94003873886c005a0655880076161184004e080002508e71080a4080d8a1001168815c080116f0d31f0800c320fa8006408003b3207570801808012290483c0802c0801da5006a5882a4a0fda00050,
  0x7cf634001e3862a80082094186b0000248116103da8002808144770010688044041b00007eca4b0c00301d49a40016113b08013a42169c00e2080038b0213c0823ad3784400ec059dbc00120346d00258080194902f9208108080033b080033d019f31007004359000300804ecd001050801408003b91623b8806a61f80c00ea0800af117c40080b408006df0b20c88038168c280060080710500b8488046d9f44c00060801931071250805002855000de080099b066e0c80e209cc3000e60217e400a00800d2b0049bc802a275d300086080068300401c82bc08001d30126cc80ae0404d0015809032e9000040806c369778000412cea0000623c184001409d04b500001480220802be701fa28802408002831e01e08044080008308000df044f69006a453aec001e1311a8008008010bb0017d88012019b040018022bf401c0,
  0x51e1c00b0080015d00c094818408005ab00fcfc802a01c818002008034af008cd880243b618000720803ebf000d0480a6bdc3f002002bd9f0006c080283d000b3881920800059d5d054814208001f306f8708084045798002408023290007808048078810005008f5957000010805808007db00762080301035c0001a04369c00f4080b3cb000d448066080050302c17881700efab8001e080100301d1f4809a080002908000ef06c799002401c8c0004808000e90d48508008093ac93000020801e02437c015681c6f8003008014d500a108827a083b8c00620807a590064a0803a0800335017db48024080082701545c807e5098f8005c08033fd08a590806008283c9000b50802e874644004a25de00005a080616f0115648040081717700015c81203850a400fca0a0ac00bc080b79100625c805808019cf002d9c80e008014e7065f8c804208113cf004748805e08339a90001d48014,
  0x81077d002ff48036adf4d800a8037b18006c081ac950016b080680dbaa001ec080486d000428840e1b9dfc025e0f8f90001639c63c00120801835090ea0800c080599f001338801208198f50008c4800608018a70520988036080181d1138748032080012503a5f8801607577400689993ac00420802ce90005788034080ef930026a0800208d614003a080f6dd000c78804208003d7045774807208000a708000b3a7acc1001a155a940046080015b08004b1012001003c08084e30069a8802a0b7da400e6033658004608028bd01089c816a08006113255388046080564d00042c80c0080902300f90c800e080006b0c39e0803c080017f018d18800608010c100554c80be23e3e00096263e4402b805157c01920801fff005ee080ba08006a30026948032201a280088080009d02c6b880e01b15b800280800815b4fe58802c0806b270014908060080055d006f50802a0802c23003fac802ac8a4a80052,
  0x5a536400240800a85005004800208001f350b108802a078f940024081439500101c802208010390012788002080037708003d70078350006080103d002288805208012b300bd0c8002089e5b500002080d22f1ca4002e08049b5001fe08030023400001e090038b000024807e08041ef002b0880ea15059400420822cd3000210806243107400640807b3500971480ba081732d000cf0807208014bd15a44c800c08002ab00f1bc80420802881004dd08012080046395ed9480ce081293b00151080780801997002b4082a6d3438c006a0803f65005ca0809808004d50088908156c95dac02be080279b0021b8807c3ac71000660b322c0002700000270e5b4c00a0a8d8c00020803469000ea880d25c95e4003608001f700e378800c088438300014080340802a8b008f88800c080040f02154080560800abd011b848004052194001e0800dcd1fef30802408001d36a7778807808000b508000c7c0a1e900300f802800060800043080008b24cb1d0054,
  0x2a384013a5d3f2000c6080529d00489480b2080ea890042f0809008002650076b0815208002f50cde4c80fc0800c0701507480460801f670a0638801a01d0fc00a60800ec3002a4883260811bc900015480660800a85008d50800c01efb8007205ed24003c0800257ad056c800a080878f0126a880020238fc00280801ef701a25c801e080030500d8188066080603700090c8012068718004e08027e300573c802c080e4310014fc826e08017b9022b18835c080572300e080802408035a101380880480800089080008b033f09002e23934c000cd36b8400480800425080068300678d001e08017c90e752880320c398c000a080108701d6108020b7841000ea0805e07001de48070081db61000474800221a3480024080063d005450803606795403b805967c0018020cac007a027bf0001c080040903f528807e3cfeac0056080676f003430803c08000bf08003b904b0c90052080098502cd9c80264da5a80412,
  0xcebd4001801e6b4005c0801421012f5c80b4423efc00460808f8d0008708012714ce400c008006bba5f2948032080335b00804880c008042c50063b8839608000610844f481560304f000840800c5f566588802408000a308001190170c1019008000e902d1e08026080041b1cd1dc8004048894000c0800d13012dbc8074080035902374480462c84400008080e017000970804008135cd001cb0809c080b0e9000408802a08652090000b480981c6324006a08004690175e08090080033bb82780816e0a05bbf00000c803208001e7c7c1c0801e08009490037ac80a608036d1050418817004b6e803000801dd7037708829e01f5cc002a0bf8c8001a2a74a400400b83ec002a08742e70000c080080802d3b000a30804e02c95c000a0800047056b8080440802807000b98808e12eae4000e0800a1300584080780800f95221990800a05f39400f608000957dbd108012092bfc500002480d40c538c0058,
  0x2dedc003008c7a7100006c805008000c50133ac800a11ed7000060427bc00540742ec002a080c839000858803c08001c1080028300a351045608388c00da08019790091d0820802ade00006080424301b984801408018490015648042080222b0008f8801c08008bd07dc108038bc3500004808000250ecbd0c09008011d70b3b30811208015c50518f4800e081fae9000070802808006d9013a40800240b724003c0200b4007e080204705c0a8801c022ad0007e08002a100665480420800257066210808a0803f5901baec80a208008dd0073c8815808009c7354dd8813e06988c00f644c62002d67ef62c0118080353b01478480e437a5ec0026080013900f550801e8e2cf4000aa4baa0000e0808911000c5c809a037890000208028d5000e9c80460800f590d3e008078080013306f9f0800e3bda0c004e741ab800880800097080009d0290e900200808bd500255880402d5f58001e,
  0x2d5040060081e7e1000264802c01b1cc00060806949017f50804030c9f0001408016970040b88378409e08000ca3474000acad0388009e09adcc00102c21340006091f8000361b0c3c002441982c000e841a90000a01cac4001a08023830018688042080022d016ef48046605fb8003e93a00c00120800d8b4e6f3880400800de5007758808a2568b4003c09c924007805b3d400260800b510019f081720802573007fbc802a0801d7d06007880b00732c801ce76599403d8142c94001c08010a500174c805a080013308001b7013261000c08151330002e880420817df10004ec803008009c704fdf4809008004a300df4480f6057ee800a40801d99012d7080300800f5b319cf0800a08d08f100003c801e0e7720000e02185c00b408eb4c004e041a8000165d6b3400080802bbd04157c803a3d30b00036,
  0x80c1c30025e0800eb6d2b400109adb2c00320802a1300428080960817cad0014ec814a0800b110dec4080f408019b110177880b6080098f0b140481023bb2b8000c103e700054080125f00225880580800b8d261708805007f0d8006402c0700044080001d08001fd6a42a9000a23625c001e0800d3d007878801e6246fc0048043c2c023c0807beb0001dc800a08267e5000060804a08123df00406c803608009f7004ca0836494d658004e080010701349480e008d1dc00060ed1f00090100003d6fc0d0806c080065393de8882380801073001d58800631c044004a080d5910004488016084fc3300003c806804b0ec002808009252c9a6c8036082c77d000b708002083a04003001ea7c007c051804005a204de0003e080c42d0004e48010084ae0f00003c805c032cd4002e47c4f0004853a66002300673400378080134f2d3770801eca03c40040,
  0x800f670084c08042401f34009008001cf2aff54807a79a6f800400802e9d000ee880320802e3300077c80b808025cd000dec800e09f3ca50000088030080079d010c48801c080179b0127e080240800a57020fe8801a02d17c00480801a7b19ecbc804c080357705a32480060801727069ed080600800053107f70806679be94000c080145900144c8008d2ff3400581523f4004e08fb0e7000030805a080019900db6c803608063f5005d30800608055b700a3a480960804d8d026178803612a53c00480737f4001e0800239080036d0076e1007208014d50786fc80f2080035f051fb880ca08002b3016fec842c080cbd50007bc80da01bcb80022114834038008018ad000d24800603861800040801021003f608032080296f0b63fc8018080074508589480301ad5ec003a08013f304180880200803c11020b4880220d61c4001e080024b006ca8801a02f594007009a798900000c80200802ba902363c8012083e5810004008070,
  0x801d3900430880500447c80016153ffc000251b158008a08007ed8528248012080253d02ef90805e18d76400bc08700a500005c807003449402c6080025108002cf009c1100400800c31009f30803803f500009a069894015e16da10009a9358bc01ec8402dc006808d0d400340801ecb0177b480e417a30c000608008ad003b2880cc08016e10a9aa0802c06c478004e080146f33c12480c64ff660001816acf0001008002230632d08054081ec9b0000a880140397c0005a08009eb19dcd482280424fc00182702b400720800665004e68802e080055105a8c4807e08b4d002fc080a7950013e882fa08fa3c3000014805266d7400026080afa30003d4801c080298f003774807408298d5000a1c80240a8f5c0028080161300765c805a0800e592f45b880182e7d48006e0803dc10108ac801c15563400120f6ea00018085503d0000308018,
  0x83823300012c8054d96b3c027e3508f000c408006ad032fb8839e1b34cc0190051d1400129d1f880012080121d00dee480a4080314b00f4ac80101e7a94002c0800fa324409c8006185858001e080074f008b4c808a08008a502c318801e04e5cc00f4080018d080031d00a43500802593c4004e216028002e0ab606900000c800612e3a0000208067790078ec802a093ed800240800dc7002a80802808028070112b080a808462d900006080420262a4009608002b31e70b0809e3c6754003c08000b5080016701ac25008808005d148099c86560802e2d029a4080ac0e9088006020872800720831a9900015c8024ccc684004a082e62d0008f88060c77eb8000602e09c000a08051890005e8802c2293d0007c08110f5000738810e043194003e02eca0002408023c5001e28800a080199901881c800e084b349000038801eb0812c002408041ab00634c8046,
  0x803cdf0045fc802c089aac00d23444d0040c08002bd08005d100c1c9006e080037100fbb48096237130000451f558002a03b75400c608ee48001a1adbec002e721668003c08031ed088a40803209d29ab000014804608005b3017070806602e32c002a1a07f0004a3606ec00ae2356c0010c080052748bd18802008026dd0019b8806c050870026e22af7c001241aff000120807ea7006564804a08271a30005488070081ec59000588840a080016f08001c1031f1d00be080629f0018a88066080017f08008710098950080042a640052080010d6b93888020080cb09003238808805c68800200e0fd8003a080b4670048fc80420800d4f012b70809c62d4c800081e03f8003618a39c001e140600005a08a8bc000c1000053562844801808135230013e4801e0802335000b9880220f5ae40024080328d016b3c8050817ab400180c40e4001c,
  0x1fc7400d8080007f0240cc82600802dd300c8cc832e21a24800260800f1708b04c802808585ef0001a4803e080f48500259080281d8980000208015c50047fc801c12b034000601e948001a041bc400060291f8003c08001b1cee280800a08000973febd480327f41080004080006d0b52008060081f7db0003c0801208152bf001524804a0a7080500000881f6054d5c01be1e1720039c080c2530004b8810e190054002e08006d9011c10804e50310c001e080074501b16880200800515089ff880044f32300006ce016c006608664150000488026c26e24008a04a25800220801c1301734c80080805ddd00139c8040080491f00360c804ea26cd800380a0a98004c057360007e7144a4004808039cd00063c8038080025903124c8088080a3a50037d48006080016f08001af09be39002685f67c00285f9c940054b1e0640012080ded1000d2080ea,
  0x80035f00a0c8802608075a10003a4808808118a300348c80a808023350761f4807a030268009c08328450007d08220037a1000d21402d40150080023b03573c80020803e33002fc88006080060d003434801630c0f0000231cfc400a0337eb4006e0991cbd00001080840a56bfd0000088024080044963f74080ae0803857000f44805408021a10010ac800a0813c870003d880560bc59c00d07d0a54033003603c01267c66b0001208081df0005dc80081578dc0042629438004e11084c002a080545300e3c8805e07683c00385bdf3c00180800955726a0c8034080266906302480260801f51088aa88018080044500c9c880120800679083b6c803632bee80004089f797000030800c8837b80032333cf40174080dc9d00320c80a808000a308001e702bbed008a038b780040b1bdd80170081d7bf00011880a8080115f0301588268080030145790880142ba2c00046,
  0x800ae72986ec804808001c90891fc804a0b3cc00234061798062208002a5015174800e08036e9018578802837d148007808029ed0994c8801e0814f1500042c805c08009d901222c80060687b80058085463b0000d8800e129de4009c166de4002402698400ba08011ef004448805405f3b0000ac40aac00540801e0111580c80180c282c002a080025f028dd080080850bdf000080801008006f7025f208032080c6eb00106c8022ae8898001e8335d400c80801633000ae4800a08005ad0d42c88038080637d0064d883b80d29d802a2082dd91000314828e0831e8002e08064c7002c0480a808046d50034ec806008008a523ced4802c021964001e0802275064c288016080eaf50048fc8038325eec0028080b885000fb4811a6ea3d80012080044f01809c804a08002bd6151408006499ae4003c08204890007e480040801d2100da1c801419dc540030108cd400b2,
  0x800a1301a59c803c12353c009a080d661004e18815608004b10880a482e25063b800ba01cbfc01620275a00192196e3c000e088d8e100002080303518c0005890f51000208ad15000d80818c4900056080400293a00150081c48900018080200800527238ac0804808064030014308058080003506db008044080018d024ed880040800089080025101f9b1000808007c303fca0801e01c444013608000e90c7a88802a03cccc002008039eb0139048006080059f170bd8801e08000710965b4807608025730077d080540801b37114eb883f0080048108086881f40827a37000280804e08adb4b00002c80ba0800067080008304ec7100ee080123101452c803e0227a800e42e75d0001228558c00040802a6d0051e4800e0800269007f28806408029e907b5408006080033d013d3480060800107080019901d80900d4026180012a08001f70087b480120d8ee800565c5ffc004208b27a10000288022080245f0006fc8018,
  0x8b67c012cd3e4b4043e080010d343370807208101f500072480183917a4001608001670107708030199d10014a18c68400060801505003a5080720821b5d0002f4800208008e900912880120809e1700023c80340376a4008c080895100026c80a8080bfcf0061c4800aa5288000740807d330017388010080041903eaa8804e155b74007e08023950232e08194080020b05a818804c6049e00012b294340030080122b0043bc800c080cfa900156c8038080392302974480700807af9000744807a0867a6f000040804e059fec00ac0824f9b000ffc81280863d0900020c80c4026574009009003c00a40aae1c000c080244d09d0cc83dc08008f50020dc810405ae8400ba2131c000a21324640106081522d00015080481bb46000a82fd09000120809f23005244802a080e545000b58805c0800337012fa080120800a8528eb448024050c74000c02051c0054,
  0x8002d7c226a480320800b1506659880823c090c0282081b9fb0000f084bc08016090557b8808a08041f9000b04801408df04004608a05c10000f0802a222c6c00060800aa900dcb08036080033702841c80ce198ed8005a0fe924002a01f7c0007c080064d95f4a8801a08002830095248052080568302dbd0804208000bf0f114c8032137f38009c080cf9b0002f080601272d0001c080a2830005e8802c080220f03dd8080a8071a70006c6688d8000c080017f01cac080901577e00004080057715b838800201b79c0054081297f00045482707c0384004208554db0001e881c809b438002211e2e4007814f70c0018080175d03204c81c408071ef000884813006438c008c24e0ec000a0824ab50006008038080afab0011308160080015d08002e7050d31003c080a1fb0080288042080025105763c806608003b35737f8800cc24bd0000678b184001487fe3c009c,
  0x8756a1000134802a08002a10080d880880e04480030213c1800540845101000180800265a40c006c049154004615ff48007a08e2f40004a63e2400482508b400208c4c5c0052080004703b1d882400255a80120771df8016406a5a0001812307001ce080049302eacc823e3b3bc8004a01a0240022080035f01ad00807e3135cc000c0dc3d4000e47b31000f008015d700607080720863a9900013480180800119080064701bfed003a0800f1709fd08801e0800095d11f3c806c08000830514ec801408031db00547c824608003fd7d2b2080841ff94801b0080075708e6b880420831f610000dc8040470b2c00060800f5b00f9d88012080156700dc2c803609899250000188012080058f22106480080355240004080240510c6d4800ccc282c00367a98c80086081d71f00029c80a21eb90800240800d3d2989c080a008000054f1a008012,
  0x8723e500017c80ae2f01b0004e37d564003a668280000c080015b080016f02b7b9006e0800d2d1a85bc802a0805b2b000dd8806a45c66c00547f1244001208152e1002bf88084019770006e04e374003608004b100c178867c2901f000142ca0b8007c0ab87000c01fa790000636fa74003c080003504c89c80180819229001884802607511000240809413001e5880905161a8003c0800851658d90801c0801727018d08802c01cb40003c1203f80018080468d000f0880160344040020027ff4007008025bd01770c8012080058f0121f8814a0ecfdc006e569be802e208025f7001234800c080156b00527c85d40806f9b00230480140622c40046080fad9004c808032080c8cf0078048010080002f0628a480120803c530036a88006023cc400260800185080042d00aa8100300857d330000a0803c173ba80028081702d000348803c0806467002ee0807a,
  0x80092300add480720804bbb002ed880640800c31008d60842e2a90140028080c3d300159c80780800a63061d9480080509e4006402eb24004808009e308669480a801e72c003806da8400245dc16c003a0834057000060803208004690800551004a6d002408131e70006ac808808146cf0001d480140eb93c008808002d71a322c802c08cbb400885aa8fc035c08016f900a99c803c0364340004774bac0012080098f002958800c09417790000308014089d680060076c280118027b280138083e8810000488314080058f0199608022080012508001850367ed00c801afbc001c08006b90074ac806e08017ff002068802a0cf9bc0072080004f08000ad416c810016080011b297f0c8012080235300d8f0802a08003713de5dc800c94f98c00200c78553000004814a08001cd072d108198080131935e7c081c20808e2500d7ec80166016500024080031300c288800e0802ed300fe0c803c7bb84c0024,
  0x9033400120809509000820801c080040901888880fc08000efac6c5080129f705c0020080028707484c8036b364e000642d2298001a080006b02b0ac8012275000000c08257d5000c08805819b4680002080266f001e8c800c080099b15b9e4801c0804d050305348086080269f001e9880a0081374d000d0880e00b0e79100000880e8080018d149ad880d4081c1710000e0800a0dc68c00022729a8005845397800504f30e8004c08001390382e0817608004e113ec44821a08004bd9a164080a40b7248001c47afc0005c08030fb0042f881983440080046080012507a994803e092e597000010823a583f84006c0800511006c1c801e08429ef000178801c0804555001770801e0800b7ba37ab4802a0800827013080800c059e080036dacf94001846373400600c2e8c011013318400762bdd00002a01e21c00620800359009e0880520800151010824817c,
  0x800aab006d008240080616f00398080f408006d3027b58803208390050000bc805e0800dfd005c88801e2cdf0c0056d84a900018127ea000460815d1b00078c800c080138700693c808608e11b5000010822008220a5000cf080063b109c0006080004f3710b8807a08000c702465c804608022870de408804eab68dc0020080631700184481de0800151063240800c03f8e8001208000470428c4806c080007108000c70c0b1d0192c6d338000e3b8e4c01bc18c65c019e08011ab0066e880760a71fc000c0870a15000054801a08023f30d0a0080040b00e8002a08004b128de8c80620800da305bca08012080378d000f8c807878a6f400660803661008b00800a08940670000fc80300821d430002948012025b780072080078b022b54801208000a704ae2080b408000830800593021d6900260ccdaf5000004807e08013490015b080d608119ed0000fc8042088380003c0800fbb1b3b58801208001bb00e00482f40a5d2c04dc,
  0x74c10002002c1d0034e08019ab086ca4801c0219fc000e2b92a0021c0a57b75000008813e544ffc001201b4780018080399b02a6b88012080006b0a06f480b20387f000740d9408002e0805bfd00189c80662de700000812629000040800eed14fce8804e0805e7500e91c801208009050265988048054cd8001e5bf2e4004816bccc0060086a98d00003c802a080121f00136880060801c2d01bfcc801e0751b0008410c9080054080074f3669c0815816a1b002e89802c00028936210003008002f5a27830806e08002cf013f4c803a069240001870a2500020093787b000010804c100001f396e5880900808d790001f8805a080065b0026f4813e2bf30800f604008c0020033a5400300801b0500118481fe0805b0f0004a0805a08160a90000ac816c080083f0047c4808008be561000014808208046cf00177080200951b00048,
  0x823b8d0000cc800605d37800441246600034083ce4d000138804e080001108004c10e34250032624a28006045e37800a609999c0008055d2c005a080e6d50020d8802a01dd7c00220cb730012608006ad0196748096d2ca38007408005bf005b10800c080023b00917880de08013d50b473c82c827bd240062097028000a080076d0058a480980802bf3001dd48006819ea800f0080025900f7a88016432d74000c08005a70694148030080188500816c80322487b0006019189001901fd250001e080444b000954803e0800773002788805a1408fc012c01c12401367c4e8001080801bc502e6b080ba10269c003e08000f108e780800c03675800042863e0000279299400361075900028aa70600014080726700258880421a4c94038e08006f742d12880200a3149f000008800a08000b508000e90ae2c5002a0802cef030a508030,
  0x3d4c40036035178003808025810c35f880040801bef037ef0801208004cf00e484801834a0c4003208016f9030128803a08063b300159c80440800af10051a480120801741005eb8804c0800017114000816408194e9000a2881080800bcb005b7881680800a6f2f4698837e080178d002374804008308a700006c800608075d90017d08024080063d2294b88014081be170014e0803a64433400300800359008dcc8066057540000c382f08005401ce00000608038d7006e7c804a0801d7103ede0800408000e50140e8802a0800c0b00f86480061af83800a20853d290000548020354b24006458d724007e08039cd007e90802663a0dc000a080039701d190802c07590800280802417001f08808c080aea7003dd080c6080010d012d5481fe081d3dd000fc8809a081f8c700014480e0080620900775c80dc52653c04523271580012080a6ab00457c8042633cd000ac30cf78004a08027ef00099480b8,
  0x26fdac01da080bfd5000908838408077f9007f108372080328d0007e4807208002f5080051700ba59000a3a33d400061d3e68001408003c7017de080581fda30003c0800565ac0158803608fc8ed000024802a5726e8008c040ca0003a081b72d0012e480320e1298000a1c224c001eb95b48006005ea280006085ac4003c0800d4f1c290c8024086a2a90001a4801208034e1001278807a0800b9300143c801ea133a800f00801ce10009888016080031300f96c805a0943b4f0000188042080091d21cf9c805a5aa56000184f60b000e40807957000708800c08064210003308050083a303000070812a08002c503000c84740800e950079a48008086447b00003480184c8e2400822bc8f000600c6a5000b642106c002a46903000c0024f500030081bc91000290800c09e8ae9000008806a080b6b300030c817056adac00de08029a10006b8802a73937c0010,
  0x800c91028b84814008053150046248030080ce8f00062c801808ab5c00240219940012694c60004209472a500001c82580800d7900347c810e0800b5102d7f081c801c34000409312c00018083765b0003f0805a08007c90029c4803c0d326c000607d9e8002408106d90000f080480800aa903618080b408003a90234a8813816d538011408075d1002580808c42bdc8011211e044000e01e0f8005a0802d650025dc807008741f700003c80260b6a44b000008800a108e94008c080786100034480720800f0d03812880a8080c6550011f881660802b990005f48426c090900014085bdf3000028804e030cec00341c391400320800e1d131b4080040d0ff8001e01bcfc000e0259a00018c4e2f0001c08001f308003970106f9000e080eacb0003c480e2048eb800020800d69002c2c80160d9038005408006cd0024c0801e08006bb2ba94c809c08402c50001148050,
  0x8003a9057ab4819cc4413c00da0801a000ee0898abf00003c800c0801f97006294801a99bd980060080026b2150d880dc0f9e400006080008308003550534e500367e26b80068030bc800a00805ad30008b8817c080028300bb408006080025700b23c805a080835d00298080040800ef9009348807a3f62a4004eb23988005e0829f9300006c81b00801db301e15c806208020e7003058808408000b3080015b2ec40102769db95c004208a2c9500005080fa080006d04464c802608149e900029080345e2a6800181f8228003c08006c500c3c0809008575cf000120805c0800b15002c3880368f07ac00ba080210d0179a88016085e0a900024c801a08010a5042f9881500766a8014e01d904002a0262c800f208019cf020f84808e08001510170b880ba0806d2500e6dc800c080064734f4ac808485554c00ae0e72b800180803b59069e28809e7a4dc400960800af30bb670807808002f51de6608142,
  0x2730e8017808007cd0ffee882d602583c000c080014b03caec801a3806500022034194002469408c006e0341c801720800d1f0039fc81c4023bcc0036072a30001ccba79800261b470c009008776150000ac801cb5b30c00420800e9b006510802008004c1245b3080361b9764001201d44000304f9de00012080f01d001c94800c0801541004574810208006bb8d6a608004080038f03049880300871ab3000078802c733ee00370032e8001580de31000064a05dc0088080079d004ca480360800409005418806807a27800be080a42300027c80ea08000b3013ed8801a080e837000b1480240802405006ee480d208040a3033f5881da0ac84400720b48300016d9715400120804787003120801e0563ac00140802cb700335c803401a064001a080058106de2080ca08193db0003e4803e08008e90297d0809c1fcb380246,
  0x801855071fe4805a080142f0022e880eaa4839c003c0814e73001a74800a08004ff0ce988802a08003fb90c414800c0811381000774801a08002b30144e8802e48000034cceac805408038330295d4813a03a3f0016808001d33e6e0080d0080204702346082be51900c011a08090c1001a1080b08c5ff00012084fb9500007480340800137d7ab7c80320801337005e608030080152b24620080040800a7f082308803c07ae8000120d24740014080affd0036ec80044183d4001a08099fb000a2880165263ec003006f84c00080811d7700098c80061149d00028057000022a5d2d74002a0800fd10087c8833650d194000a5d18d8001a081b79f00013480420800a93064a2080a00e886000780812f9b000270805a0a1ea4006e028160001c08009ad001c3880748a2540008e1b98c4011c080052f8ec39c8010080353b000b04804e10e930003e08016db033af4804e,
  0x843d830002288032080f13700032c800a081bbb7000180805c08001c101d698803606f46c00b40a55e40178080811d0091bc809e08001df2cdce8837026ee78006008018d901e318805c050e100076c95f1c001a024a70000a080c49d00027c80300819c45000e348012482448000c08000bf5152e082ae13a56400060803f0b00b998804e3f04b4001004f674001e08002ef35f940801a0a3bf40024080041b00d64c80ae0da678005e08000bf015cb4800e082956f000490804c02ad98003e10282c001c08005ad0e324480ea080246b013d7080b00800029080050908afd1005a08ed6c00880a009ab00000c803c0802ab90017c4804e08057d300088881b01f663803002a86e801740800e4b0047108026061c6400600804c2d007a8c8060080022d0096448012080002f48290080d86bccf00018090723f000020802e087a58b00009c805a080462701461080c211d5d40048,
  0x80139f0029b08024a80ce8001e0802ce90011a4805403aec400cc080029505c89481f03ebcec0066080022d12f2a080a42450780036095a1c004c333dec0030424b24001a01a60001bc08017bf0029a8822e05af8c003ac77e38003608001af008574814c080855d001c1c80600806ff10009c48028080366d00648c806608000df03421881dc08002c5363820802a080016708007b501007d005401f81c003a38373000080806d270082a0800a0805cc300030c806c03e394004208005cf021db08008080112700256080c0088abd700002082b6080092b00606c813807047c024c109a34015e02aa1000182c3a400094079d88000c080e76b000c0080120800043048abc801808101f9001b8480863f1d6000481ab2b0010206a3640036cd9be0001cb3cec800082ef5280054080015134bf10804608006a1007ac480508d596c0046,
  0x8025bd00adf0800a289b54000614e0b000860802b99066bcc808808006d31783ec814c0801e2f0028c4802a274b2800ea040744000a080013d01dd0081d60cc6d40202163350002ac8a09c003c080c4570056dc80ce08000ad080050901ea79003a08007b57ae4c4802ab42b2000320807091010bbc800c0bfbc402940912f400060593b0007266737c000a08a5c250000188008080055d00d1388040080197902035880060800fad02100c801811a1bc00261c08a000480374f0015a61056c0050b6c63c036007e8b4001839430400240800d8100925c81ea08004e1073cb0800e0803d1b001ec480340800d0f00495c800c06a29c004e08001eb1f588880482add28002a0801b6500510c80c202b210004c080164f000e2881f8080621d01117880420800e2108e62c8018b9a7d400960802629000af880180801f910740e8806e08009e3003c7c8006,
  0x2e045c000c0807d390001c480300805ea50013548096080334705bc10803a0801cf3001be4800c082089f0001ec80f035ee84000608045ef007ed8806e019ebc00541f9fcc004208637af000070801808020110081e080c013da20007602cc3400e60804445004828837008080c9005c28806c0852f6d0000f0802c08000671080b8c0220807c1b00153c80320803f7d0005b0849e08000ef08000f1027b3d006c080fb2f0005bc806a080615b0007c8800808000c70fb168801c0d9080007a100027700b7a4801c0260ac000e7fb238004c080015b013920803c416b080048d6069800120800e4b692b5c80c80330f40018080f8dd0028ac8040261b4c00963a1928005a6c56f4004808011c3003cb4800c199bcc00444d8a8c023a080064dac4db0804008051110385b080300801349001230804e057abc006c085b5bb00006c803884b2fc0078080062f08272480dc080052f005f7c819a,
  0xc05c8000a153d5c000c080c0b500327c803224fed802800800dfd00eaa882e446d1200004044838000208a7b40040aab2b4001e08002e3080051100874900120807c4900114c8102332bb0003e082e7710008bc805a080132d117500804c08137f50027a8800e86c714001e0804d65000c50806c07145800120800acf729824801608004191e3b88808408002a1106320801a080d8e900351480420817b0f000148806a08017232845ec805c0800eb119663c80d00806d7300030c81345db764002834e1d40078085654300009c802a080003d08000b3216601004408118a3000148855c080016f29b4408020081402f000e8082140854e8001a1df36c001c08001df016b54807808002870b9634801a13ece8007208003970c3cec80460801127008418800e0f8b6c001e08003590085008010080089f0f25e0802406bfb8006208051a300041c8012080021d0e91b08030080189b166870807e0800a970d2b9c8030,
  0x8009efcef5d8802a08000490800097041105003008248f500007c801eb6cb880016087474000c08002570196d4801a026bd0002a080028d0be384801c08010bb00746480380804459031b4c801e47f1e801020806f3d009034802e08011ef0719288006080406700071480320804c990081b88012072db4000c3a597c0028080092b0043ec80540800be100decc8018037df400060ac068001a083f0c007cbbddb4003804b2fc004c080184d01118480300800593cdb33c81dc08382ff00005c843e08004e1afc850806c0a2538002e080016f02031c80560e4110014a0803ba704aaec800c080122b0015948006080b165001898808e7450a400660801231073ef080120800335a09efc803e080a0570069b0802807cc2001e6080577d0322ec800e0801edd0062a8801e08002510766f48034080327b0306848024080dcd30071ac8032080074f0e6078805220550c00060db9d80054034590008c,
  0x80260b0302dc80685ae49400dc0804dcf0002dc800e080043f02032080180800fd100e570800a6d94dc003c09d0f6900000c800c85f6a4001404805c002208006fd117ea080060801e4901fb0c806008007552638ec807a0806439007ae0806a0801aff0807fc805c037d0c002208255190010b0803c0d49880024080051b008250812e0804ffd03a7cc802ad8bea0016c0812f830035b8825a08002a5005ce484d208008bf0203d0801808001f719608080320806c670002fc800a08024c5010f08806e958f540046080136d006060802c080848b0108088058021a98002a08000b50800269017ae50030177834000e080068300a0488006080044f0041b4807008c1e40062190988004608009fd009984804402fc6c002a7af3f000180800d2b02f480809608010af0ea6d48030023da4004c285b64008608000a7050f30801c08051070038b8850a0800647033fcc803608037a3001908839e0800c4101e5148012,
  0x8174eb0013888028080044f9d3ed8806e0c4d9c00042b72d4005008001b10162bc806a080003d0c6cf08020088612b00007080c406bd4800a443978000420278d40084029be4000c6baf8c013608001150ce730801e087ccb10000548012081a8b70004b0805008028db0171b08012080b2d3002be4802a0806ac90111e880b802f1d800960848f65000174806008012c104671c82ca0801345003a68812c16299001942bddc8000a08000c1080037301d245007408008331b34fc80ee0807a5900321080e602d13c0172273900007408002e70c2ae880660481ac002a083a6a90001d880420801085163f048004190fa400200804a7d0007fc801808033a30011b4802e080008b093d2080181bde9000020f0dfc011217eb1800140adfe0001008000710fff00802c04a28800100c9d3800860805a130173d48288023d2c00fc188bcc019e080285101950881ba,
  0x80092f1817e082d608047510015348028080471700384c808c08009f501a9e4801015d9ec0158080143b03001c80840806f79001aa4807c0801ac90773f4803c9bf9dc0042080018d080042d01608100021bb84c00160800c6d0e6e508032928a6c000a1271e8006c080103f02e200801a081646b0002748040080025101bad4801a2132d800403980e80044019af0006661d6d400de8bc64800100f1e7800300b2fc801dc080234511a7f080220800dbd17d444839008005ad0303cc80840449f4009209dc400072bc06b40046080017f01299080ce08010730125bc81ba01a04000087574b000720e88bc007e079b70002a080127300baa48054085153300007480400e24340036080580f006c78800c08049030147f080323ffb5c00280269c400320dc498001c080010108001df0aa40101100c66e000a8081663f0021d08424080dc31002e388008,
  0x12f92401b68647c800265617dc00060807075003620807c0806d0d012e28810e080003b09b64c800e080d1c300319080304208b00030088a50000c087c021000028805408006fb049b70807864c340003c08003cb2cfcf88022082425d0000cc806e050d280064080be9f0065a0812ebb3f3c000c03971c0010081fdf300024c800608103bb00024080120800283007d4c80300803703004bb480503a2c94000c0c00627000004823a0800e87002330817a080276b0114a480ee3dd340009008005cb09066080d48b44e8002258a844002408008290691ec802408054df00056480de0821109000f4880da08000a701688c835e08f1609000018802690cc5c00160804b1f0163808020080f2bd0001c080040800551013ab8801a020bb400182eaeac001e0800aed8b448880c4ac749000120800bf50e697c801a6a8b18002a0a290f3000014806408001070267b4802a3fc01801f4,
  0x80003518acbc800c08035090266c4802008010f301efd480b409a683f00001c802824630c0198bfe1f400022fa208000c0802bfd000770809c02ad78004e080025f007edc804208001b700a8088030080259f0688d88006080340100ca7c80360800b6f0f94a0800a09654c00020c2d68007c0801bd70181b0808c0800f2901e7e8806a02c7fc00380800dbd0065a4806c096eb400168d49b000960c4b6c0260080017f08001cd04819d00a208000e90cb5c080d008020890022e080420800f311700dc80e00aa15c01860801b4f00293080f008000352358d080c008003d72d7d5080401115100056080006b08001850b8b1500164dbf68001201e6cc002a080003508005150523e1000208011a1082f6c805a302e48000608083330001cc80a00231cc006608015c505d6f0809832a920016e05bd74005e080038b05dee881e03785b80054080022d1055a081b008000430891c08108080020b03105080c6,
  0x803055000c84800808221b700023c803a08006a338f388801e17316c000208020270308a880280bc388003c054570006001fd7001320e4a440212080125316c868802e08006833c972c80480800a7f005e4480260807f870036b0814808007b509a6e0803203babc03ae080023300686081a208008f9034e6c810a08003c7056398803a1120d4000814297c00660836b1b0001e8801c08000e349c140801e72423c00140fbd4c009a080061f00d8d88086a7638c01b00800e710ad9e48012080129703ff28809a08246970001d48006080f3190005b880fc0423600012261d14007802bb0c0006080184d005040801a547b44005a08009856bd208801c08002a57361a0800c0800b9b287508801408002a101112080c634495c00d608183b30000d8803208008db0c2d5c80641d7564002a090669700001880800801b910030c880340802e010aac408056080079f004a748004083de40450,
  0x5e10801500800869cd65c8834e0801bd70037fc801c1294ec003c082f19b000054803c0808245003dd480600925a8300002480500800f3127a79c809c0800ce31182148010271d3400120276d800060342840024080113908963480320ca7b001a86ffde00006080059f0ee7dc80141be4dc013863f03400fc0302e4004c7cebc4000c080015b080023b073b2500fc080b43d000e94800608000df07f35080483d9d40003803a33000c044b5b000ca01ef9c0120058b24013808008bf39456c81c80803437004224803e080121f012e80803008007510c722080060813af5000d54804e4cd668003008001259649e8800a0715d4003e0f39b8015608024790122fc82b808190c1000c44805248bcb800060800209018d74801e28cc80004a0801ca3006c04803c28e9f4008a2b9b200054080a10b000298817a0800b290040b4811a2bb110000a,
  0x80075122bcbc805e080493d02619080b008057d3006c70804693bdcc000c080014bb02374807a8f6b8800120cc0e0d000004801c8f4c24003602721000d20800b9b0115ec805a084720900022880b40807d3f00423080ea06de6c00380800557052fb480300bf68d70000048066297a4000f00807e670007608498072bf00064080548f001068812c0800463162330806c0800a7b1e1728800c080007f08002f906d1a100501ab58000a0044340005c0ae7b5d0000088010516c48001408039bf0719c080fa039354002c04de64008a08010c10019a080280800a49066f30800e031a2c00f405808c001a083729d0000b880420b854c001c053e5c00c20802f0b0071d8810e08014cb139db480fa080017b02de58804208003d10dcd04808601f5e8005a2992dc000a08017d50009f0807e08003f1015804804a019ae0002ab2e6f400a019bc24006e124a9000e4,
  0x8003a1629298801a0bd67c00223b75700060c1f29000180ce4c0002a080177b03db6c80188661b400325dcf08003638c3d4004608001e70077a08032087a0450000bc8036481df0004c08002f9017358803c08000953fa800802c0807ebb0015088064bb7d60030e093bcc00460800065160248864419a89000400800727076770801e06abb400420820b5b000510809008068b100acb0801a0d003c000cb316a4000c028a7400120813d2f001658801626823c000204998800123084ac000a08002cf04eea08006060b04000c0822ae1000a14801808008416927b48012082634d000798809248249400820d83c0000c080305b033c4880a80cdc38000e083b9410002cc8010080003d3f6f3c8036080279b00e730803c080058f1c03c880ec086aadd0000e08496cbbb0c01402ec2ec008201afd0003e2fbf240024,
  0x8016f70ba7ac805208169e10004208104081e691000088806408000df01c230c00612fe04003847538400402cfae4000cb8da6c0080080051704231480644c5ad40158244c240030374eac0016080056502a018802a03f92400243cd85400a408011d1016324809c0ac2ec022e080023b007700802e0241a40036081c4330001c8800c080045d0162608018081578700033080680907a00004cf43f8000608000590ba474801a08008c300201880460800f95028824803c019dc4006076ae44000e08380ab00059880e2080042719970480480d88dc0026340328000407d850007e080109d01575c801e08100a3001ab8803608000a308007cf019b0d00720802f8303589880563875ec004210c9a804d208e7040008080392f003fa480460c62b8006608002f5562ac4804e080158300ca50803e1fd92c02b808017d517c4c480de08506110001288010,
  0x234ec00700800fb300cf0c804208224a5000cf0805a08075fb000a448036075e10000c0840a230003d880680800b4753ae18800c08da02d00005080b4080ae05000e38803408002516ca8c0801206e6f40044d97e4c00100de7d401d41b1164003c0314c404e0025b840002080708700c47080301c6c9000180800089080062b02050140122ffc8c002a0800d3f03dcb88022028584003c4f6a9400207032bc000c080429700091c80240800295080064d0066dd004c081ab6f00009c80862fd058007c0802ecd000990805c11f2e80006080804100abf4804e08024af00593080b408052970279888142080184908028c804a0800649165cd0800a0461ac001a08016f91480e88012080d38700097c800a080244d055110805a045624009801e71c005e044a90010a0800d87003854800acc1b18004a080191503ce6c809608022850014388436081282d0007a481820a5b031000008811a,
  0x80006d1a58c0808a080003b080007114c88d00e6075b20006c0872247000088809c0800c0b00a5708022040764002c08309c5000094800c0810640018080f6050022fc800c062da400160e8c68003e0826ee1000ed4806a08009fd0a0ed880bc0800d0100a360804c5038c801aa042e64045e035a28000474409000bc08002b302cd0880640800d0f00c5d0803208054eb010b448108aa9d64007608ae77b00003080bc0803367007558806c0803d9d0137c0804008014e302d8408026080193110438480360800fa1027c588004080cb29003a8080564eae8c007808003b3005374800402cb74000208002a102aaa88016080016f28a3dc8020d11634003a080314503a2188024083111d0003f081fab8182400d008029ab03ca4481340804555017354817263de90014a01da24007a030328010204919c004805eb7400880800af100174c800c7808ac00b40877bc00c8,
  0x116dd00046089c6400080800d213f6574804e08005152c031880289b90e80018291318002a02a1a400420800cf7028c8080a203491400440282bc0016085c9e900004880200da4c80006754edc001c25b4d400a20801b4f1d6dc0801808056f3029df081c208046450225fc8612081da67000a3880fc042bd00098080065b07e4c0804808001d3269f50801c01ffc80008206278001630000036e964c8026066cb0005e311cac0044080052f9ec7c4800601cc6000ca0529a4004a080004f08000df02f4990042080005906d4d48036081dc5f0003b8807208003d701fc9c80be5ef368003c080008902c370800208039a10009ec80e80556140012080020902fc8880f008000490a3bd88186080060d00396c828412d40c018c0aafb4005a08021f500df488030b6fba8000c080004705e100800a23b5cc001808018df00150c806e081715f0007a080d0,
  0xe7c980004081cb490003608014083cb33000058800a081ba3900009c800859acac00e409f0f4b00001480460800fd9000f0080840800cb3001638802008013ed26f8588088068178005c7fcfd000ee29c37c01520800aa900215080b808000fb09840080060805dc10171b48060080188f045a8c800608191b9000258805408036f7079f808102080124700186c8282065ad8030008000e52bb4f88008080227309a3a8801808005fb006b3880360806631014a34802e050b5000140afb85b0000088024067c00001c080138b01942880185121a8001a3ff6d4000c08f979900001480760865e25000120805067cc4000161f57d400122a5cd0002aca9cd4000e080004308002e704c3010024198688004863735800a0138e28011a080824300897c80444c8f2c009c1e58cc043208016b500dd50801e3afc7c01866eaba8007e0800dfd692af4819208002770079b8800c,
  0x1fca000183dd810006c4730d800ac08001f709000080f80907c1b000050800408004691d7498804433c58000060804333000e5c8004a4cc04000608000b5080025f08d5a1001a080016f64d9d48096b06c00002204d0f40156240db0007208001990605dc842c08be9c021c0d53fc00202d278c005e08006d30025208060080c5c3009de0802608035dd01234c807e7e0cc800040800dff3392108002109444003008011d700614c804c01cb8400ba126d200014080c1e700198880400801ad51a9748804a080927d0001ac807608014331ba3c880260ba224000618fe600024080325d0023788090037868004210000496a72b48076bf8b18000ebee65c009c08000fb00ed04866455c494001eb9c130004402dcc8000609434c000c03a804002808001d30149c4801e080038b0ee09880663ffd74003c0681cc0026,
  0x80adf900529c8004080bc4500060c80560a55d800280800bb998b698801ac61dbc006cbf4644010608013912c32b0800c080048115ac08802a0800e87006c6c80440801cb5027e14802a082a0bb00006883ac0824ddf000210806e0972f4900002c84180803cf10005948074081bd3f00106c8006323c90007e080240b001cac804e08021a10281d8800a08010c901a79c80740419b4001808009719f49f480462928c0002c024b48004603ab540012080396b066af880260801bd9006ed4808208043eb006be8804a033b9c003a0806b3900fd20800c06d5780008080085300eee8805208005f3062094804408008cb11f134805a08170350002f8802a0800db700176c801208007eb07b7a080641920a801040803f0d052490807c0428b802f4275b50020090ac30001608005090527dc808c084cffd00007480760800f3101ff8080080235f000ae0801d53000c748178056bbc00020803dc10054208060,
  0x82f580042080f6eb0007c48006180b48002408000b321f2f0803408bcca700001880ba080e58b0008dc805a0803ebd02da2081a00800359004ea08060080074502aee0824c08005db60e60880060800a9f005d2c80780804d650012ec809a08001750e8998802a08032ad000ec480de08006bb5822e880840800043080010d10d581002652ce14000a08033a1002460801e080de41001074804e080114717bb788014080351d02d0a0801c34cc98003201eb8c00dc08031610041ac800c08079a3001f2c803e0825fe500032880880199f800c208004cfbce5dc8064080047f1dae1c804e08001c1106bc0805c05b76800d805358802020809c23003aec818c40611c022a0387580190080010d748ab8807408010a300c92080c40802f4d03df3880500800c950025e8804012f5b800240800905074bb0801405c348001c01e8d0004208033cb008ed480de080003508001a50cff31004a0801cf30020a4805e97cc80000e2a6db4000c,
  0x800ce5078b6c801c080138b168b7c8008154634002a080d1bd003908800a08000a308000f124defd003c08009ad16e32480540a7549b00000c80060800fd104774881340801b9106a9c0800c0800829aa6c9880dc38dab000f8080023308003f1022b8100a27bd4b40208080227f1232ac80500dd0cc0028080059350a4ec801208000b305a468801e0828ae300084c80e00c4d5c000a0802335057df8805a02c8d40006081d71f0004f8801e0800bb731fa34802406836400240800283012c3c826008016d300217c80f6080269b03db7082100826b4900035080824ef81c002608015410042e0800a080722f003da480140809bf90074a4801608016f9055cc8807a080535d0047fc83c01adae40040081da5f0018cc806e080569b0143c88048080028717126880163caddc002486f5bc00a2080018d02ec20801e0800a2100201c802a08000710800233032bb100da080181d00184c8030080fda9000c4c8040027f0c00620800e3557eb5881360d4bd401e2,
  0xd89c00038226190006408009a37ca628808c0800043080032b04853101f6080295d00be4480142442ac00a00948b40014b69d8c002a0800a7b560a20802402b77801384c5598000608024f70ff1ac801825a2fc001c080d727003084802050e544002e11c2c800480803307002508800808013d90031b8805e06da04006e051a6001ae10d25c03f20f9820000608013ed000fbc801627d87800080800d2b0033e88024089d091000070804c0800805363198800e04e25c002e08018550012c0806c0f187800200801bd102a1e880a0257448001e080034706a0a48018035c04024c0805b87001c8c8122a2f820004e31d5e400220801dd7095640807224df4400380824f2b00087481805f5fcc001008006bb00d08c80e6080006b05218080223f25a4001a087744100005880d60816e4100014482720a82f43000008814a0804d950033448030,
  0x800527c47b2080180804325000b708020ca9ed0000a0864d0f00002480080dd9bc00940800b6502c31c802a08000b30965d0800c0801fb50072188054c447f000020800313005b54800408040a9020bbc80060806ebf00d188806c0807be900dda0802408025b10005e8801238e2fc012e42e648016c01f14001b808030bf000530825c08029030a645880120658ec003c19628400181eeb74004208005d523b9c8800e16232c006a080227500313881ecb43000004e084d9e300003c8002080072702ff20805a8a2ecc00c60800139033fe0803c0800bdd35b2b8806c5b019000226ef8a4003807a14c00405603ac002408000831e38dc8018b508cc00140e088401c0080683f001b6c810e06216000a401a2a8003c080f731001ba080240800ceb004fd8805e0800269064f748068080060700be54806408076df00045c83a803b70c008a0802e8507fce081b0,
  0x3cce4003e348328001210a48c001e518d080012053ca4003408005b300c3b48630080125f0014048036080ad530007b08002115a44000a08000e906d6c8802c080007f07c1c080b853f970001801c560001408028db05cd58801c0477c000083660100004080035f0094f880621fa2ac0054080033d004edc803008029bf00094480663a2070003c0800761032228805a27f634000408009e3b149a4801e080116f01d9a08020080279b001720803abadf5c01dc0bad6c007c080269b00d73480a4582b0c0462b9107001da032894004c08001a501f68c801a0255d0004083475000060233ac000c080036d047f6480120800b2d011328801408000b301a2c080302dd3600258b5dd7000645318e800180467b8003008067bd008b38801e08546bf00012c80980800295006e54800c13afa400040808b0d00fc248096,
  0x8c217900002884722866d4018808001010bbd148028a3b9fc01e21dbca000940800de70d54f8800814f768002a08003050062848070080438d000f9c804e080064d16fb488018081edbd000228805a080080f005f94805043309c00040803277003204802003657400220b08980008026c0800520800e3b00273c80300809f2f002ab4802008018eb09673c801808ab2c001602b548004edaf25c00602277b4000612f9300002084c1c3000094801c03c21c00c601c30802e4080ab1100bc60823e1ab9740098024154000408006d900e6f4802a08001f75d42d8809e160dbc00d26c6ff80042296984006008061e10035d4801608047830029288038202228009a054084001a0a82b0015a0800607003b0480b008000ad1fa194800a080017f080028700fe8900140800ad92f666081a202210400420825379000318809e0e047c001c,
  0x809f6d001ca480200800dd500d3348042080001d08fc00802a0929c4900002c802a02c34800060800c61009de480040800977033594803607efd800920802e85068dd480040757d40018b12ba4000208000c511f30881121d574c0020081d4cb000104802221375000a80835b3700018080d22f3ebc0032288508025e092bf403ba2c66980024080017500c5008016080d4c5007cec801e0875e1500007880360819c1f0000e4803038dad4003808018fd04a474800605441000b405529800100800035384bb8801e07be1c001e0800d8b03129080183622e0003616b2c4003e08036f700827880343db33000502538b0006a1a8b8400cea339c0000a0800ffb002604803809590290000148040080164f14af0c8006080042d132f90801e1d5524000e086a42f00003880101f4e38008a0800445d1324480d2032880001a08089b90009348132,
  0x56bcb000fc0800dd500e0b88002166ab4009608343800040a7a600176177f4c02080c453c008c0278fc0070080092f0441cc81be0801bef000af080120872bb300005c807801bd040136080006b344790825808002dd0dc20080667facc4007808010e7138774800802bd8400420815f79000d908010080133708c910802cccdbf80010080264b049098803c08009a900186080260800137080050b00fc7500060810399001f88806a08003c718aa4c802acb1a20003e0803661012cbc80220804d2f01566080a20801b5500d584806205a18800660806df7009f74800a5a8b3800984f85d8035e1efffc001803a0ec0074080520900074c80364d1d280004080037371f40080320804255000efc803c05516c022e080023924e0c883ca081034500030c8012cc063000240497b8002c080af570005308018076c40008e0800cb3002304802c0800d8701334c8004,
  0x8004cd0050b880183979f8001408000e956cb40810c0280c803d20801c19002f3480c8081165f00061c8082080263f0a33b0805608087170002b4801207dc200034136428002c0810993002e6080420494fc0004a1f4e400020de5300108d092400060080043f01ae008012065ec4002e0800be1001c8080261d3d1c001e13eaa8000a0800167080050901a065007e08038c902e63880360907c8f000024808001a374009a4d3ec8004a22f65405223a4cf00016925df40042080a69300294080440800b2906e0f88024080906d0003d0803a0815edd0021cc8020083acfd00005c80221a60e80032735394029e0801a2d1b5a1881143e3fd000126d3d94002013820c000666724000660800cf7001c7c8024084834f0001c480840779fc00340806539002d0c801430f404001c080078b0364d4806e080006125d00080d62b3f5c0042,
  0x15e374010c1f917c01a662f18000460800115034f8c803008011630012848014080014b20b9e4801202a0e800b408009d9022820805e08004930592ec801e0f5a18002a08032e900315c8006363a08005403d1a0003010000a30d0c8080480817e1500039080f004a130034e046cbc005008d273d000014800c47b41400b4166114005811907c0018042f0c004e0235f800080800cc700b6a88036080fbc30026cc812614b550000408001190551e8801208038a701d2a4808a08023f90007b0800c0a6068007a0bfaba700000480060800301015c88801e080b053001d0c80ca081babd000438806e080005379bc7480820802593002aa8804405f48001a40bf668030408009350fb6d0800e08000b30800617028145005a08005db5878a080280800dbd0094b080601387b0006c071088005408007790058b0800846a8c00022080047f007434800803e72c006a,
  0x442064001c63dd340048068754006608006ad0390c0801a0800a9f0034dc8028203c64001e08001e73c6f008036084b62500006c80f208004e13d23d080180800869006980808e080048b3f99cc80a808036f70005c4809802e6e4002a04c1b001ba0816025000174820c080eec9001e7c809066f67c00820256e0001e0a26fab00000c80a8051d74001e08002950272b8800e1e33640012081d5eb00080880340800107065250808c08000f101b77881de0800ac1005814806c7fa90400720800bcf010e608038052b70005a080e8a5000c44800c08002ab025c0480100812f9100036c80420800a9357c000803c080079d007908800808011c502ba088048080e275000c6883704d8998000608006fb24e3ac80b61246f0003c08001cd29eef8800a069cb4003208001c9018fe080421c42fc003403960c008c249514008a05ed1800420800a1307946c80faa8ba300116,
  0x8004b17b60bc804c0a34e7b00000c800c75f0e40020080285b001e94803c08003b90071ec802a088a869000058803008000e302220880f00801319001eb8806408038dd00ba3080660df6bc00ba0803c010013b0807a38678c00c608024f70009b0803c08018eb036088801c08176ad0009c080380826a130004908064080036d05821880da0d0aec0046080032b9cffa883000811ec900016880cc08016b50009f0800602826c004e074b38001e02b11c002a08061ff0017e880660822a890000cc80240800409094dac802a0197d0000c098fb8d00001880a80217c8012e02d4ac004e0803d97036b508018033a00007219471c005482eb5401ae08010f1000d6881a6081251d00365c80040801609002dfc8032035f60007255c4ec008a871e2801a486b960006408000535025a88266135cbc002202368800143db020000408018ad003918805a08d598b0000248008,
  0x8262bb0000bc802408012d101cad4801e254ef0003a08001af086c3480021765d8003c660760006c08006a306711880e80801c5516c03880665256b4005a0802ccf0a042881b8910388058201d564002a09c23ef000010801c08a737b000018803e0d4b4c006a03d9c8000e080521f010d8480040804c93013b2480720802b3f0536a080322b3864002a080016101610880123b8e9400a20800fa31d14c0800a02ec44005a0805e8b0016c8800e04057c009c08014b71fe28c804c0800bcb01002c802058c9ac001008006df01599c805608000c513b380802e080026b095f4c800e080858700024880180824ed50005088034cbd090000e0806703002f0c8046080007f0d336881020533ac011603ca2801f80319d80010080010d0ba97882420802f83000ea48372032320001c08054f7008b0880360808209005664808402bac4005a12d14000180a4a90000e,
  0x8007f70842608102081b60b00172480220800b7b0bf62880ce080436900edac80280806179001494809012aaf4000c01d19c001801d4540048066e7c0054050f94001a23f8e8008278cf6c02960a4908033c01ddd001920c52f4002a08013d50bdfb880040800469006330807e03570c00082e1824003a84b430004a0803e870013048046080175d00d650800608008a5080ebc80cc080103f0045fc801a0809f430061a88018080008903b368804637bdd4006008383ef00029480860803899004a9080180901c0000a08003fb007b9c80060ebfe001da07404c010424b12c032408032cf002254802eb720400060080421905508080600800d810021c08062081fe8500013c814e080002b0542a080440794c8004008001b11aa288802608019b1001c04805808000c51a6a6c80080801acf001b048052080016708001c104e319003c0800bdd08ba10819208001a5196074805c,
  0x3f83040014a76fb4001608018771426f880360253d40066080166902e770807808000d3016f80802008033f10118c0805a080443b003eb4806c1ff5f40004080f9fd000f2480060801bd71762e080080800d6901def0808e08001e70312cc80f278c1d00318080007117ea20841a20e09c0010157764002a08005b36f8058805a0630b4002a0805c05000450809c2315b80020589358000a0876fc00620844c15000320800a1157c40066030a8000060805cbd000e048002039490004608005d1002f948012081982b0000c08006080991f0002dc80a40801ec70015bc80820802c93000af880480800923065dd88002c8647c000611105800880800af341ebd880380800f07000f28806c1986500016080102b00198c832c08b488700002c80880802e85007fd480c0095ed40014ac268c037e0803637001328804e080d2110058dc80be0800805033960807a080217302332c8006,
  0x802665013d288014080099b014c508010080006708000c106951100f608002f9009f248098133dbc02ec08000ef00fd5c840a0823b250001788040080e0f9000108801408000fb080010101f0a100360840a7b00021480c408012b900e4b4801e0801e3d00b7f0801a080114700334c800408007db116364800e09fcbd7000008804616d8ec0042080016700de78800e08038ff03d9cc800c0b16dc00ae2a6578001e08020ef03edc480a60807e2b001a7080421c3af4000e080129720cb30801c080008b08008c30238f9005a2af62400420251a0009008008a506d8008008330e500052cb55b4003808002dd087a9c8006253390006408003d10047e881220802d9d0ae76c8028116e2c000608004ff002f58801208023330284648002080003508006fd062d41001e2ee9ec005a08000e508001af03a4310078080364f0780a083d8080314b0010f08108b1e960036cabdc280094080008903d6208050080125f120500802e06f864001e03bb380036,
  0x800a8b005c7c80780b568c003837435c002e08082310128b881a608015f718e4dc821c1db21400fa01fdd0003e70b664003c0800b6500182c80100800fd9043cec805401fbfc001a080028d066d00801808001a500fbf0807808f060001002db400012019d4c001806d3a40008080004708001391e00dd001c081393f000444801e8084e8004a083c13900064c800a0800d21003540803c0800e21053e68802013e128002e7e839400aa025be8048608940f100009482cac11d3800300805e070002f8801c2621a0000608004432645ac801426694400c40803fcd0509c4801e818e68000c08005950033f0803c084839d000048802a080346d0096cc80440e98b4008a088fd6b000028809001ac6800ee0514ec00320800b479669e8800a047b2c00300800653152c64804e0816bcb000138807208011d10084fc801a0804d8d0039a08042080491f004b2c8022,
  0x81794d00279c805002c72c007008000e908001011209cd010a0937c0007c14cce80492080307900888c807e08005f312f618800e84487c0028d828140030517d7c000e1ba5400024b63258005801cd5800560a111402100836233000614802e665a60001e0800d870968dc80020800ec30f0aa0801214787400180920bc00581a985c0002080408701f898807008090e90005b880b40251100146080138b009434803a080141b0141f080b0d134700090737a50005e080025f00d92c801e08021f5039318847a56628c00240801607035d9c801a560068000a0bb9a40072cb5ef0001476b4d800400817fa50001f8800e0800ed13027c4800c0619b400040b504400185fa8dc001e0801931003c6080561148e40066a342d80040080149909889880440f376000ba044c0c0402080177b0062c88022,
  0x800dfd07bd448356081f2fb0000b083e409bf37f0000088096080be5d001f0c8040067074002a0800de500514880081c61680010080013d00d788802408004c703d710801e08001d314b83c80323f6ef0000a08022e5002e14811c45d8ec009c0301fc007649abe0001e08008e90661ec802a060e70004208000a30688bc801e0437100014080044305da488018080078d0022488004b3cb50002c080ae710001e88010034608007e081027d000984802604f21000ac0801253004a2884ec08011fb0078c080ae080be0700026480ea08023c5078e7080502494d0004c021378006e6a6c840024080118d0063bc806a08001010800577013921005c1e6088000c08002950b0e7080b2080856300066c801a08012cd0035c8813620a2f4010e08264970009908002080111500984480160823a890000c0803208010c90022e4803a08004eb08006410043f900024478b4000608002097239c880eaa7f7a40058,
  0x801003002f34809618c55800260fb524001e0199c0002408036d1002bd88006a8f4b40036065980006a081124f00026480260884aaf0000e08178c7aaf000666d90d4000215ab20000608010a330cfd480c00800b5704df44823e0800b8d00be98804a0817b7f000454802a080195b016b708016d50fb4005c0809b510003bc8046082571b0000c0806203445c01d40800fbb0bd844825c0903fc000e085b391000100800479bc48001408005d1005cf080240801ab102060880402aa8180006038484003807d34400045408dc009001fb5403362c9a18016e080045d04d27480120c8778003c080002905fe808056d671ec00060257380048431ed800060928e090000348078080023902dfa480ca59b66800fe080074f00200c8030d201b4005839420c003202fa0800281f132800800825ea70005d88046,
  0x84e41b0000b8803c5ccf9001740806ef900fec880101fdad8001402ba20001c0800233038028809c080169711c5508030bf6010065005deb0016c0881c73000048800208014cb000ac4802227cb700060d82a9000a4053b58002e35def400180800a1f35af3c80200bef3c00483107b4003c069a54000a0801d950019e080120800e8700ecf4803c1863fc0018094453f00000c80080800aed0019c4801676b8880006080006508000a72237c5005a0853c0b0000788012052b9c00a282eab00068025d2000240c41f80066058684000c08000f107fe5c812a08067030006608302222c8c00162026b00006080074f00ffb4802608065a1019fe8803605635400280804c57000bac829406f804022e08c6b8021c066120000819f61000040802231098c28800c082441500009080080800049033ee08006246cd40010,
  0x9855e40044044dac000408005cf0029ac803c093adf100000c80500801b5903ab34801c080037732085c800e08001af0800251011091001c0800029080006509e5c9005071f84800d8255c08000c080022301c930808207ac4c0032080a3730004d880548cd5e000240832a890002a881020acafc008408023dd0bad4c81da0813e7d0002188042837764001e0800709008ae880182240c800f4080276b0a3b00832608019c7002854802e0b3da800ae080032b006c6c80060808b13009c9080361e82d40056046708002a081a340010082a7e1000c24805a03b55000b4142f38001e4cc1f400a208006a3c9ae78803c080215f0179d080e0131dd00040b1dfb0002008bc9570000508036069c5c00122cb1c000460804561000b64802a08006550077a0804408008ef012418800c0bfbc00076069fe400240807af9000e1c800c0800a5700486c802a214fe0008c,
  0x8013f9004534812a0fc3c001523fcd0c0016679d100008080737f00c9e0801608528400423b1750004a0eec9400122a5468007c080571f015600804a55a7ec002a0801877006608804008000a340cea8807e080009508001df02360500020804fff0009088052080408701100480120801d7d03ddd0804802334000860811ca5000d0482800892a410000e483bca0795c0096080014b06a190802e1613f4004408015bb007004802401b82c0040082b4b90006e4802a080083f0bd150800217091400480abd840046452b5000d2624bdc0060ceb7c40002965d88003a083b73d0002948018749c4c001a01a63000761fefcc003205216000ae080a44d00145480e8080635f019fbc80c608009eb04bc48820008001cd080040f0254c90012282b54008a08047bf00041080222efc8c00c2118378010630977402a6080337301779080a2,
  0x89a1c001290b0300042080215f03991c80221900f8002c0805639000fd0800a0830a790002ac804808000b54863b48036019f20002408003a100e388809c08073bd017520803c0ee72800120800a85001df4800e08009d93bdc2880300d4c3800040801db704a580801a080043f01ce1c800403189c00320803c430372a0806412490800a4261110029808122d1001b608128080017b0182f083120847aa700007c81da080954b0007e880160800971d53aa480120d822800c2080c00500307480280a61c3700000c81160802f83021ea8804e080c17300077c801e08027b900a9d0801608023ef09f09c804808033eb030d74800c0803263000a2c80120306a8003e080047f00f7dc805e0d88a0000c08000f1054768804e0800ce3892d7c800c0816cbb00021c8032048fd0001c1efc78006008fb07d000018824e08001b700a45c802208089db00022880420802383000f9c8054080032908005c9004f45019a042fe80312,
  0x8003a100d8e8801203a444002a05149000241442f800240804e0001c3df908004408072670051e0803c03ae58000c0a600090000108052ca553400380800ae7c3b37480340e3964003e0803be10010e880420875f9500008c804605a07800141ade20002203543c000608011150c9bd0804404c258013608005f366c66c802c08008bf008a4c8222080180712748080a2039634039c08018ad000bb4806408005110039fc82480802afb000d24807c042534007a080009508000c108024100460802ac5002964805a08000610d6c80804408000c515a85880a8080107b002ff8800a0814cfb0025448026080060d097048800a08332870000cc802a3fc9600012080986b00018c80361565100012080038f1678448068022054003a371088001a08004a318e4ac80640457140032080762d004f1880f603b11c040e08008f915a280837008000c103b8e080b408004e1038d488062,
  0x800c950152408048082048500027080140800acf54165880460803c01001254802408026ad0030fc807808038d704446c80540f786c001e08000d308001c90128a1008c0661d8004c08f610019421d3b8025c980bb0006648105c0068233c5c0018081ed3f0000a4802208160550015c0805608007737a7974805433b75c000a08008270e7ca880ce23a68c000c3bd364004e0803a67004b58800a08022630d0d4c80c29e9d10004e08001b728191480760801997001098802a8073fc002a474240000203c14c001070704c00480ebac4003008106930003fc805a1d8788000c080001f199fe08080080b629007b208094038fe8091e0800377012384807e08042c503f900800660a77c0008080268f0479d48034080009d050a0c807407ebbc000c080071f004b1c806c080079f0076ac80040332dc000e080061f007d8080220806c5b000e6480124488d80098,
  0x80018d0216d883f00800eed003a68801a09fea40012080118118661080167fbfcc004e08007790d89188014022de00012080023b51feb4800c7130ec0006080044908004930051f9001608000a7080011503e01d0014080c3d100017c8084080087100d51c80785f7b14005a1eeb480646082a5e30001bc80065bb780004a13b37c000c05b054000a08002390065408048100004f08000950590d10048080013708002930152a1005613b26c000408001251760dc800e08038650224908060107b30001887bce00072083a7810006dc80a60800013d28c70800c08003d1441b28801e0800c5b004d1c809e91d86000700800a850a79408062861674000c081842b0000dc82643bf1740060080266900b4bc805a064da8005208000b3030804801e080247d007d28807808001d302aaf8806c08000475efc8080327d01ec01cc16656c003c05997c0002080029301d128801c0800a8137c2908048080e419000b4080c0,
  0x82304001801a92c00600800c9d519e148004760b54005a081d081000318814a080013301b4bc84ac0800151282f4c80781cb0a4002a0804e050095d8803008080650002388052076b24000220cf80001c0800cf70043088032956c440028120bc40044732adc001816931c00340800d793bb284800816b554004607ba08001208008bf098454801408003a12d30d48096080161b0137e0800aab6abc010408654c02560a50d80042082e2470006fc808a080002b396000825e0800167d59da481620832d850001808258070b9000080800989003ac0801e08003f104b9ec803002eebc001608023b1007f0880080affa19000008803408007096b50808020080052f01ba40801c093fa8000e080d50d0009d48028080015d0852cc802c080011bdb22dc80ea083d0030000d08060040d50005204bb0400d2a080480020081e0c5000ae8809c08001191007b08034,
  0x80121f0fe9e4801808048790076f480040803f3d0058448030cb901c0014c5105c01cc080894500288c803c0802581000ec48014b4ee84004e08000592ac400806001b4c000903fc4a000642af348001a0801c8d0c3004801c054fe400c06ed2f4001e0802ab90163b080140800a49005248805a06145c002408010f107d5dc800c0293d400be0807c37000c18800801b9b8007608011c500dbcc8006080044f11163081b839b800018c08f13800ee74c094000603c90004e81a7610001e4b1004001608b39e70000488006080e2750004d480148f710c00480817f8300017c80642147c4002c08004e10b428c801208000df348a40802e080098f03bc64803c032b74000608001eb0102608030ac308000a202ea34002405463c004402bba40022080086912f8588026369994002808016ed0017ac82e849c3ec002c,
  0x80170f285640802a57681400e8080011b00d4dc8392082da9300047880722481d4004e08077410002a8804e93a7fc01ba0803d1f0009d8801804f6380030080011b30bc88804209deb0700000c8086077ba80006044f9c00062e06900072080210d0019c480426c5c98002408031d50055008190116ca000142093380094080403f0018908038d9e9e0007c080032b00a428809c089a343000090818e267f2c02f80898509000054820408062210014f480540800a9f009684805a08002dd0b7d80801a08145130003148018b7218c006019023400ae4075000094727ab801e20801a69000ed4800a093600001abe188400060801fb5004f40807e42c41c00280800089043fbc80440885e2f00004480520803119001c9880aa0800ac1bd4ad4801e061f580022082e15100081c8030081bf8b00077480a20817929000cf083bc0807cf7000de8815408b0b0000e,
  0x8294840048080dc6f0001ac802808001910b98bc801a67cda8018a08010bb0e733c807808246bf00057c81b808008db0482b4804208026f5021010802e08016690c1d6480ea080028337ff20808c08002e30514e880700801b41196428804a10caec005454712c00f05398540024ac3c04003a0d32f0001e1000061ba2f7c808a08088a50012c0808653200400a010e42c00ea080911300d560800606333c00a80cdcd40002080671f0014c08036683fb40022080368f002190810a080025904e9f484d208a2163000018811a0800f9503990c8042045420001402a148004e0800313006e54804820ce8400780800e9503686c80462762d0005a08001b1008bec80b667cd90000cd47278004208025310637cc80ac32dc0c00120ccdf800fc0a2ea00012080079d0a9efc80140dc29400124dcb7000a606429c005a01c5300038,
  0xbc90401140966cc000c080015b028f5c80920a4068001008ee7b100001880360800f0d0015b480920862e37000068807208030df000af480e20800595007b6080c80c0070004c6946c800f8080d259000638828013cb180018270a68004ec0acec00a208064c7001998804414591000840835045000458800cc541f0003a0838465000264805cb6146404140bdb78b000004803c08000ef0d0eac80101eae3c0054117b1c00200840abd00006480ac081fba70007a480240426cc004208042230003a8800808006537ba65880de08012cd00770c802e08003590e30d080901285b002a808003ad281200807e08e9119000064810c14fd6c00180aa423b00000c804408003c702236c804808016191aee948010423e6400240804043030474803608000710a6bf080486615c0005a080025905508c813a080006508002b3036c09011e0800b235f4894825a41f45800b209027ab00003c8014,
  0x23f3c0030089b70100002c802a9c9be0004022512000540806ffd012cd8806e89aefc047e0801da5003ea08150080bf890075c08018080072700bd30803808df2c500002080d2097024005e5b62c000200f14000058086f0c1000030800c020418001e0a0a64015c080014b08002cf03a98d00061623d800080801709003f088034081abcf000540813a1c967c00404e26c400202d23fc00d003c36c00a2080a2bb0005588026431c74003c08011691b7ad4801c08002b3011e2c80123d93c8004a08008e9051d64800a080036d11baa080e41074a8008c08005e75e97008126da836400c42eb6fc04400809373000284802a0806d61000c08803a0f4be400e00922640012069a0000d0174a20005408b5483000048804808014bd04036880140800fa1030500801e04831c001c0803c5b000444803002333400867ba8a00082,
  0x8004fd01d69880164c25340008045a34007c552d440006080062b4ff87880181d1918002a96705c001a0801f6702986080b808001f73cdf508128080080502ab20811208072710008948024080017b33b4548002083dfb70004f08042080028d01083480f04f717c03c608012410226c081c6080067f0214d4807a081056b000640809a0806109003f3c800608035bd007f80804a607dfc005808009eb7b42e481220b15f6b000008805208003010d614c8026023b58000a88f8fc000676d6b800240c59a0003208148af0000c480420422980090080d8e9005588810c080029513e780802a08011830329048012029268009237d0b400720800dc900e00085f2080107b01925480424700b800182a0978001a080193301e85c8004240c540102810e28001e01b3fc001208001f7056748802c06d3f0009c0804a5d0011a8809608001cf080026b00805d002a080029308003350094d90012,
  0x813b8b00086c8042d5187000400801471002d9080986649a00036123184002eac807800080ade88009a08174550020c480200801855060a6c8024074eb40082075828007208000df3e10e48026045f28002e08007b500273c80180801c730ca464802a08011e70e7ee880d20523bc0044083936500014c805a08017e101a75886101605d8006c08003a908007550047a10006c4df6400184b054c00080d224400160800a6f004248815007bbe80236080009d08001c1280905003c056fb40006080384b01155880463beb9c00180801bd71b1e54803846418c000408268d3000da48060080004f565b6c8026a15e6800040802fdd0094508044080378d001658801c0805a1300711080023c5adc001e04f1f00036080025f009f5c804208018f51c76e080960f9cf4010808069b5003ba48088080b4dd002c4c840a0806d2b007400801c08a949b00004880300802c230661988008,
  0x807b5f00bd40801e024ea40054080037104bf74807012fbc40012080103d072408802408017d5000b708014081e5bf0007488010080c3cb0091c8800c0803ec500b490803208186130000ac801e08029030093108010080006508000a78e8391000207d384000c0802a1d0314b4801026469c00740557cc002408003a108005cb00977d0028080004f03f714801e073de80012a1c96400d476a5ac0492021278005408017c901dea080900889c8100004080960802fdb005764803c08007273ed9bc804608000fb071af08006080016108006fd011fad001e034f98001408a753100002080180710300022080214f0029648020557b7c000a0802cb700c528809629259c0032080011901c558801008000c508007cd01a479000c080013d0e0fd0800608004932bb71480600c519c007e0800f0d30ec88802c08055c90042b08028028da0008a0ac23c00c6080064703e58080f00800773003de083b608483df00008c81920881557000110825e,
  0x8003c701f2d8800808000e50a7258800cc13a2000060802e5b00058c80043c1f7400140800737a9714c80120800599024640809c1b37b8001e082a2810005748028086d25b0001d481be080d261004e80801c08012410021a8806620c814000e082588f000220802a0801d69001414805a204a18005224270c002608007ed03fd188066063a7c003c073bd4003421de54006c08003fd2ee75c801a02d31000060800c7301ec2c80883a4d3c0096080b047000618806230ac24000a266850003833a2e000d00806731000d8080080801afb0412d0871408040430038c880640b628000a2082bb710009cc8044081cb07001c3c803a080016f407040804e0835d1f0000fc801edbdf9800740f0580004e99859c001c08000130cfa4480300803bb903246c80741187cc00124a84c000520aa211700000c80243683dc000c019f2c001e0800515919e008020,
  0x165e9c004838defc00340806f53000ccc80b608030c700305880ba04ccfc02280800e6b002cfc806a08006cd0071a0804208018fd001ddc80140803dbb00c7e48088080029501d844804e0284b8000206af7c006423ff64003e0800fd90015808066080068300f2cc801802aee4008205ad8000b6034d14003408004eb03f0b4803003b9ac01d0d92e440312095d6ed00002881b607ce9400220800dab028ae8805a43d5bc001a080899b0017b0814a0802ccf0027f4802447a58c000a0e1c0000aa266e4c006c330764001e0ea6e8000a0815c0d0011f4804e19d0e800146679c00112096da77000024804e376200002a0800ec300147c802401e99c003666b058007e0800871c06d2c802ca7d19c005805dc54006c121bb40120b89104009008004810ef5a4863602fbb0002008106390002f08064,
  0x800e6b006ae0800e080150b1f559c80cc080013708001eb00febd001008005db456234809608006c5200fa0808608001f711992c81ce08017270a5fc8813e08019a9003374816208000c50800223014229001237b5cc0096080014b011dc880040800a3d088b6080120835531000054803e0872c000ee1a772c0024080179b013bfc800c080051ba7fb5c80080259dc005208000f101527083c2037f0400060d454000060802b3d00101c80360800aed07a5d88004032340006c0802a2f0c3618804808002090079c88056080991f001ebc80060800b570195e0800a0aafc4006008014e70d17cc80ae08004cd007b908186049f2c015c08004430a0f2c828808001a30437c48032cc8918001207b3bc0036055bf800289311b8004804a50800740847600018165110001c3869e800620800dc700409c802a080014b08005170174a1006c0455d800284783f8011c0800b9900a100802216d6640050,
  0x80d70b000114800208327d70005f08018032300002808008690042f0809c0877419000078803c08002f5080038b00e10100440ad758001608000f1080045d040fed004808011c30300cc800208011450ff72880040ea0f0000e04e34400120801b4f0052d0800402bd880018080f4bd000108805a080094d019b6c80b4080109123ee5480420800cf70bf50880120a1d3c00840f4a7c008a080059f376ed88008080160702c5888004083316900024080900800115060d2082040802e37000648820c0836f2b000100800609505ff00002c800a08004450070208008a39c30001c3ad29801b004cb48007a91e11c00a82c7f4c00b2080010d029e5082d026d450004e05f55c000e0ae2980078080052f0800859002c1900421d4f04009a076b3000420801f7b000bc4810e0efc70002c0807f790015e88058087345f000078806809c2180012089917f00003480162e423800420800305005dfc80d2,
  0x800025066fa8c00201c57400281ab4640006082dc550003a8807e0800a6314a444802602fbf0001e0801e170021948048080214f00c3c4803a080398b00b01080c00845f9100015080aa0808ce3005894810c0801247010f448084080296900b84484860297f001460801cb50271ac81603e439c00c60803a4b0490c8801801f4880050080425304aac8800c0ba5b000180806065002840802a08002a5262f6480180c4b64001e080033b42eb008006947e4c000a080065b00f960803e15fcbc00300800b150097cc801611e638003c081c00300132080b008001c901b40080520802ec3010f2c8002080263b001c5880d00807861000438804405a97000040808f69000c18815ca4ff10009808004cf050d4085282ae8d0008e4df0dc004ad4e6400006080139f01882c80b208025430245d080b008016b500193081da08050ef0007dc8016080028d0156f0801e08002ef146b5c806c0802921000f248024,
  0x1d377400be137d600360080056502f520800805ea90001e080d6c300376c8064080690b000f6c804803db3c001a080033b04ddc880840da68003ca0d8f8400560806d990056c0805412b398002408019db00cf708004080085f97a778805c204e3000101347f0002a3f4adc001a5e8bc8005a0b0bfc002e082d0a900049880364cac6403620800a61004ca880a808012531b948880e4080045d0108b08048080474b0053008060070fc00022125c34001a2f66f8001003dd28000608018b30174e4804a08000a708004c1023a09001c08006470050708060325a10000210bfbc000a08147d10017e88030123828008408011470159f0827e07baf4011e86de28006c081bd0d00108080444ab16805d65b4d1c006c01dd8c00160528a80030080112d0408788014080002b08000470c5241003c410768004e266dbc000a,
  0x80067fc5c5ec800ccd4db40026080022d009808803c0800be900ca3080ee080037700e304803e1411a8001608018d90565ec80920807063000748804005e00800960804ea10002f4807e08000e305f7c0803e49d57c007008059db00c4d4800c1e306c00140f8ac4001e1bd5f800121af87c001601acb800300cbad80002083ecef00004c80300ae43c013e08001b106605880a80800c5b261ae8834808073f3017d98843e081b4d900013480460502500018024fc000180800419084b108078080021d513de0806c0800067058278801e08038cf0618b4800c0803a1f003c84803003170400a20800d3f0adb508032080855d0047ec80480809d27001034805a084538003a23c5a4001a080166d07a1808004080037108005ab009fa9001a080002b0b6ccc805427fd9c00d08381640072080fccd002808800e080cd250007c480520829f99000168804e6e3f64009208068ff0003c8807e,
  0x2979c00080804f09001ea4810ea40d980084889c60011208001f309dee482180801ca30025b4804c100006b0d4ea4805a080003b199ec0805c080150b000a8880b208010514a7c0c80bc080014b840c04800608003a9080062300412100a8394610016815cb0000ca08001eb0222b48062080156711a038802408593950000e08006a6307c00220863b290001b0802008002ef00b1d080de229b44001c3cd67400180804e4f001974803c0800095080009d023755058808019971d6c94803c0800335043bfc80441193840040080016100afbc800608026dd06c1f880320851fc50000348036081019f000248802a080dc0d00059c80e4582004004c023e2c014c08001a308001a502b80500dc0cc98400020197c0002808004270b03d0800208010a3004ce4801024d86c0020482fbc002e0834961000210800e1b4844010c0d89b401a6080003b04a4b08168037ee000ee0801ae309cb9482d808000df0800427059e550034,
  0x240a04003a0801fe1000738802a0803af30004ec8014082d553000514800a08007f760c40880aa080be8b0043e4806c03c5e4026e02cf1001400801d750014f082d0180000551d990801c1a84880006080065b08ccc4802408016eb003444806608001250277f880020800647003b14800a166680008a17ace4004208002690164e8800c01a13000ded3161c017069ef740016080181d0b1b888048022ea800240804d9500807080020800761001e04801e0887e45000070802a0840fed000284803c4faaac002401d1dc00b809546c022452663c01cc0800c77038214806c5ebf3c002a080067f00552083264a8f8400160800ce305575880862d263c00c44fde2c0036080031d080041900a639001406a4c00030111ce0002e080162500105c80920800c31005c20807208013570c383c805e10d0400020144a000018080539900cd908040080119b03351080de,
  0x80a31f003d5c810a7e5ac8001208003a100e8fc800a054a800042ae6dbc001e029640004a08099530007ac803a758a78001e0804307000a148030080010f07ac64814a039d68003608002c500c69c805c08023f9005b0c831c0f87b400c608001df7fdca0803c0278880002033ff4016c0800bb7004b9c80aa07557800400805c29000f188014080f93b002050801820966000241859f8003408000c1080014b28f9b1005c6c78c8015a04a27400ea080029508002e701839100e6080026bbaab3481240915aa100002480064a6190000c3fe658002008067df005a9880f60800fe91068dc80a00805b87002e2c80f80215a4015003b50c03d80807b9b00e5f4800c08b5faf0000648058019ac4002a0801b590708f0802009d646100001080424f585400540809d9700f4b480ac080d3430010748012320e98001e080a76f001e9c80da771208001cd02de00002,
  0x6f75c0048020acc009608055ed00cc788038087e07f000058803c0813b1d000130804008009f5001cb0802415df680002031eac000a081cf690000f0804a02f28400060804fbb002d5080400c31b0004aa1d16c0336080062b0238708492052ae401b004b3dc000c0639040004183f2400660803f910010e08030d8ffc00042c7d43c0050080019901369c80100800d790e838c8018367d94005419724400060804291018f1880322c83e4003a0800607393e4080020808fd50085e4801c08013ed0042e4803008003b3068ed4805414cfdc001e74d6c0000608000f108001910b8165001e080538101a658804e080137b1728e480186224ac00089a9ffc0018193ff4001c0800359011dcc80200546f40064081de85001344806e0803e1103bcb0800a083561b000054809c021da4000211548000100804043000420800e3f1414013c,
  0x8044ab002aec8070080033500696c806208084a9006110804208001a50942ec80040800f5b00885c801e08169b1000fa88006080cdd900015c8066080004908000df03efd1006e08002a108f8548052bc1c30016e08013f9041cf4819401b1540262813ca800b008007f7028588806009ef18024c0add70004665819400302da26c001e137298000c03a5f000260806ebf00215c800c0efa1c004e080035500b63080120f5c74000a08004b10094c8800e080166d01d91480880800611791f34801a0803c4f000968806c054580002e02ceec0018080365306923480501c084c00881d358c003c080004f498cb480060800bfb002c408014253fb800b41850f0008205f13c02fc0d3c5403c6761698008a080013901c84c801604ed98005a08000e901dba48054080c1450049bc80480800eb102466c810808030d1020e5c8012080035500b8c8805c085dd93000290802e,
  0x8002b304ba74806208004ff00fe30801e08014451061ec80960802077001d488190080045d861b5880ce0802135000b6c81120933a8005002f368016608000d308003470384b5014008000bf2d20e4832a8027f8004057ca08005a08246cd00015c801808001f300f15c80361272480002cd060c002e080bafd003a98803e080770500700480a208002ab0135b880d803cde8003471178000203c16c0001e080122921a10c80fa0800f9516f2308060080001f080030143cdd100500208f001f8189040004008d8400024080283d01306880720802e3908fb2c801e08260cb000228800c08000531988408072ba47dc004a0804c21005338800a09d3a4000c080006518f63c800c0805fa1000ef48066b876b802b8080dc6f000e8881a6080021d0172048010080109d00126c80500d4d7c006408bd7c0092080016192eb1081725039f40006080625f001c2080140b64b8003023c7280072,
  0x80118106a71c802a08001bb11ae4080300801e070022e0800e348e44001eca9648003408006d30022208054080020994183880180907a9500001880120807159000834806e4a2108003c9a7ef000ac080005944dfa881a0037538001804d8e8008a0800abd00a0b48058080004708000df1884b5020c08007ed0575fc80a2080090508be0880180370d80034b63910000c080024b0e8098803e03151401c008019c700dbfc807e080a511002340817405d2280102081580500050480840eaf9c000e080115f018e308036276bec000c0207c400827eb23801ce02424c01208d37a4000208079570041088006025da4000c47845c01903a4c4c01800ca1f4006e17f198005a0800fbb029e7c80180800209080029501c2a500040802e7f00216c8008080374900c56c8036080889100e0c080900807685016a20803408063eb000f7880441062d0002408009ef001aa8800a,
  0x4fce8001602bd04004e08004270800871004cb1001e0c98f40050080521f030c34805e591b88001e02a2f400c6080017f80c910804808280850000608050080316104e880807e080303701027480ac0800aab04bec4838606efe0004c320f880138586f3803ea30828c006208000e30800199056681001208039a100207480a0053a9c00560742d00004080f70f0023b880422530ec005608000673aaea88018091cd80046051a5c00260801297040190804e08010c10641cc800c080046900cfdc8010080040703f63c800e08027af061ac0801e0476740024080420705489c800408003f100a3bc80200674cc00420806dcf003250803049297000660800151080017f046925005e0802627000c4880a8097458022802344801dc080b2ff00b2708072080ab4d000e5480181ca564000620f89000180811e73000ca080ac08380110002588072080094f938c04817609dec80352,
  0x78ea540014080258100befc814a01eb500030271270006c080017b066e68801802fd88014a080161900115c80180809cfd00192480180801ee300218c80c60805e750019288022081021700273c80b43807e4007808016150020f4800608000c5080014b0972c1018e1c303400b8081b4f700081c833e070fb8000ccc38600010985080005c0867b430000888010080002b05d018803608049450005c48020080043f022fac8022194b68000e61e2bc0042031238001e080577d0016cc802ab1f148003a0800665002de4815e045568019e0287d400a0083d6c00b46b9afc001a023a4000660800175080034701778d003418d3ec006c03168c00a8471d7404c40973b4000636b390006a0804fa900675c804a0813e1f0016e880240806b050029e0800c01d7f8000a032c4c00380613fc00660800cb5009f38800a3cefc40026,
  0x164d940024019b440028080085d02f0c4801808038e1005a5480d808001a500c99c800e56f93003960684d401c208008155ac3a081fe21d5a400820802f09015ae0801408000ef028e8880640801e01000ff08002080048b2634bc8006087d60001605427c00180801bd10653ac804e0800e5d002ec8808c1b9890001c0801337000f78802009897800761cc884003e08000c701b1108094457e78003c0802875020c1080123c83c4002c7dc204002e0806f65010908803c0800527012cc080240800a57030dc880a4024b900172082b7b700036c81760e30e0001e08017c9000e4480b2080078b3609c0807208f57400380835707000154800c08716230000c4803a08009352f21a0803608000c50286bc801208001a310d670816408002830c46d8800610d00c009a08021a101642884800d86a8000808000df08001a3036519007c1ebc4000e45022d8000e0800bfb0138c48028,
  0x8036d1009678801e0807663014e748014126d6c00b412677c00dc080008b9c336c80120a011004dc08000b30851f88256080007f03276c8014080475100035c8034080028100dd948056080098903edd08004365b98000206fee40004080771d00f9cc803e38234000b41c478800a808001510800397017109003408464b10001e0801408066c50032c8801c064d4000aa0808c170021f480165afb400048028710007a4bb8e4001c08089b300b15480380800b23009874803c710b3400dc581b2c0084080438b0076d4804a08000ef834388807e042734044e0800239025e308060080158f057b10803ca6a3b801c803727800f6080056500dee480120682f8004a08005ab02cd6480064cbbd8005a080ae4d0022b48048412c9c009a0800035080004f15984100742336d800280ce0b8000c08000e941a3f080a80800c07009060802c08214750003c881a2081c36900039c8050,
  0x8007bb038188802e044f9400500379fc00640800137077e14802092179c0018045d3c00180ea71c005401c2ac00480800d3d0bab5c805a44133800ae08008e100a10c807e0800685067b208030086fbe1000040801008002417f6920805c04b898014285b5ac0114357114017c080129706d23481609967a4000208014d5002480801208163f10017d4804612c69002761464b40032600b80001204c27400180800af301e19480282d4be40032610138044e08005cf05b254803808006b914d05c800c024f64000a0800e7500e640807a081843100014c80cc08002e3018af4806409c28d700000c804a22ad68002808007db00f018800605c154005c127c6c004e08045a300056880fa080421f01f3448056da45780006083e1c70000dc80180700540006080315d014b40805e031fd4002c2d1e0400a282c0a80028,
  0xa6f290001e0308ac001208000df080015d2c4931004e09a9eed00000c807409e98c00040803c3504193480361a85a8001408005c93913708006021874000497d0dc000c08072b3001524807e080860f0027d880aa039314003002455c005208001d3094890801208046f90014ac808408000b50800371063d45013808019cf00c75c809270aab00088195de001a408007c3167388833c352560025a08175d5000524803c796b140018d013b4001808008f913bafc803c0802ea30017bc800a0804c2d002298805a08001c90800233010495002a17be0000240800097276ac8801208022bd01038c800cb51cc40014080156500feec800c3cd32400b40801f5100315480fa205aa0008a0802ea5015cfc8032088208d00002880ae06312401b40254f400a2080029329e920807408038b7004658808208417cd000054800e2fb268001c01ffe0021008004072f0400811a0800f5b52acc48002,
  0x80011501c358825203f7f4002a08000e9797d4080720801b3b0013dc80a8080562300772c801029d9b400980800e1d247fac80a0080be8d0015cc803c02504400360801093008ec880088dbe28004660a3140102080605f000ca88012087354f0000248074080571f00217c80a6080044f05a960801808000655c54d080362926a4002c75e3140010080125f0116f4803c2e5cb4000c0807901001914804e08549490000608006080163d0174848006080968f000ac8803209a27c003a0290100020b906900004080006705d79880d208028c100fcfc801e0acdb8016855e6d80054404cd0003633ee2c0012080097184fe4081108702e000160800e2f526cbc817c14343405fa0801bf701103880d8462e68007098edb800020800dc900c4fc800a0801ea1001da0804acdbd6c004208004450133b880460add9c00a8bd35c40008027b3c0016,
  0x71418006c340f500044794c08009a0800fb500302480380800b7b0049fc822e080048100dd78800405baa0007a081c1b300149c80047b12fc003808701c900009480060850b930002088036089c29f000044806a3dd62800482bbcd800060804c330033fc810a0825e43000b08804c0801393008520859a0800d2d08d00c809008000fb24d74c803e080006d0522108018088520001c0800d811c01b880a8080044501ccc8804808000c10586988002ad3c3c001208028d5006460802a01a71c00580801b6b02f8ec807e08000a7080031d0779a1001a08014990befe480040e2014006008004b1003a14803808001bb24a5a480820f4650001e081ad070000b480181b047400ce0bd448000c08017a5002ab0806c09698bb00002880827c5d44002610edd8002409ce60000a080c3d10001bc800ed576f0007808000d31fb140805e08021f5016b3c814627a1180036080944500462483ea,
  0x29f9c800040801999169410800e1b8a04008e04a358002a3aea14003e154d7800460b0fc400140804f9100a214800a080008308002a501c4a1003003468000208371c00058c7db50002408002bd161838802c0804be3006bb08048039aa0007e4ae034000a080028708002dd0062710084080059909b1d8800c081f55f000510809208174370003ac801e1a4b90004608007c900d9bc80b61509e801541b83d0007820b140002a080203304e57c8014aef42400880800463008f34801408007610606948036177d60030c9a8fc800d80801025060ec880460cd6a4006e93fc10001e0874d1d00017c8016933c180002186224001208036110057a080a64dabf40018080800300456c80300f5154006c08177010008dc82040800eed00794482d80802c1707eea4806008855310000bc80e208023dd0ea3f080800800eb908b270802e0a10940006,
  0x8001af080020b016c09001a080d5230011bc801208013870492d08006024fdc00240460b400400812a5b0002f48276080109d015e70800e08003a10230548006051178009408199130002a0803e080022d8b4ec4813c080003508c604800208002570e2588805808000a3080016f02785900320800c83507db4801c08017bf000e1c8002081be5d0001b88096d94f5400160805957001980810acd4e0400902a6c1c00120800935248f3881f608008ef040bfc839e080116f02a70080540800eed0010d88052196ca4009e336f980010077928000e63d0dc0024080119b136e648016080931100025880440800649004fc0802a08000a7017c3c800a080019908001a303f5e900361346640006080010f0857a0804e0251f4000208000950580c0800a085eb4700003c8018085356300009c801808002f9009bac80a43f611c02400800a930063dc8010080cc1900057c8032080864d000b0080940801a6b0094c883202b145803b808000bf080018d060d090038,
  0x8000470800115054f29000a0839e750006e4807a3b0d10001287983c002a08000670a15e8801208a01c010c0800a99863bd4812608016eb005c7083c008004a32d9ff082d80800cfb0aabc0802e180a44003e08002870e3a08804608002bd148674805c0801feb08cfe4810239c1a000b2080170f0741fc802a080c0b30043f88014081c400036171dac00103193a4003e08799b5000058802808008dd00f288801a080024b0f173c805a080378d018d008090080052900632080dc08023b10175c88096b5f6d4001e3027c0021e5da0c401da05443000ac3e16d800b4080001708000e30aff510050080046303c41080640800c6100bdd8805a08516250000b48002051b9000280805d7900e520802a080051b004f44801a0bbbe8002a21ec3c002e08002837720c8801808c0c1700001880c0080207d0a726882d809ae28021a07029c01082c71d400080802ff500c94480100b7f3c0006,
  0x8225ad00023c80a20807fb5008bd88082026dcc0020082aba500005c81ec080a6c9004144805808122ad00264c8024099474006008002b300c45c8008b797b4001008014450598d4802a0814ebb0001e080540d3f98002c18f9a00034081f435000078801409b0f0005808002a11132e08024080405d025b188038080156b00b8d880220801c190135548042080022d02b3e081220857c19000104801e03e9e00036080b8a500038c806423ddec069e080003b17369081d832fdc0000202b9fc0016080327502a270800eb4610c0070080b2bd00102c800c24b31c0050080006d0d327c800c080010f080023b03658d0046080501d007a28800608059170028148002080032b0b9fd8801c46c170000c08022ed002778807808032b305b638802408002ef0206a0803809c6a450000108022024a44001e028c50004a033214005a67edd800300807c6900ad9880180a64aab00000880280800f7f0098b88008,
  0x801bd7048bf8801e08005c907b79c80244d5ec400420800989004b80802818ecd0006808082d5001460816e088634003c0d25d4003c3d23c40030080121f0d7fbc8046080263f022668804e080114516a2ec807a0807ca301127880160249840006080052f1591e080363164f40150080051b00a8fc8212080082725873081ec080b4c70049b882a608008150217dc800a33f4c8000c080329907b8a080060800f5b00978c802006fbe400040802cb3008a248018080cb63001764800601dd90003c076e48004e50e2fc006c02dfb4003e080009508000d33198c9001c1821300012080044302d48c8038028d2400120f1048001c08005814a40c08048903e10000c954eb8007e080003dba8fc480540921fc003055326c00660801d9500874880440800dd5669c4080060800bdd414ecc802a080568d00032080180800c6104e970804c08001cf00a1b88476080e879002fd482b8,
  0x1a8134000808012df0464548034080a5a900197480424617480036318aec0056b01490006608007c907bbb48028095c4c009c057444000e2bf7c0000a14cc6400780800647002d6c800808059ff004f4c803608002bd00a04082b61ad68400a20801697014eb080506ea23000587a6940028e0800af33333b4806c0800935001dc48014433b04002a081a747000290805a083bdb3000494801e080661d000b2081180a5390003206af64010203e968000c0ad870001608004eb00851480080d8e2c00d002ae0400a2030bd0017a0800ae500558c8080080045d0473cc802e08001bb00bac0800808069e30010f080160807183004014800e0804f8500ea28800608000590d3d8c8006578d70002a08001b103ac6c802803e9dc01341d87ec00122cf720000c08000b5058b88805a080036d23bacc800408428c5000444802c08073c90008448036,
  0xc96fe80114080b3270001a0801c08000c103aed8803c3f5fd0007e080139f031d0480b627bcf803725159540012234380002229f42400543c8e8c01aa08000f108004cf02ff41001a080012501ecbc8022083c7bb000198800608004fd091d34803e663740004e0db13c0052080128f003600802a080b2ff000bdc80080804601001eec806a080904100c618803608692b10000e4803083697c00320624f800341fe6f00006046824005a080021d0085b080e008014a107feb08016644c94006e6ea298003a08556fd0001148012063c90003cd24d5800fc080006d8276a0802608008db0136dc80280800167013fec8012159ba00032a31e7c0082080164f010c08807e08017d500153c803c87471c001a051310026e0800bc3a594148470080110b0031f48138080163d28a1a480187ac11c00821ea3500026085864b0000f4806a080092573e2108006,
  0x8000df1709b8804408000e901c5208028957bd000480d3740007e1900a4000c08000e50800557025b8500a827dbcc00020b1b4801ce080163300b72c83660800649322910801c0800c31002418801801c8a8003c08000e9017df0805408009f700a9f8805408007ed00a2c08080c664c0013808001cd4ab0308222082895d0001248022080129701ed08803008005030dff9880080ae4da1000008806a0805b3d001adc803c081091b00035480121411c8003c0813c0f003c90800608001d300c6b48020080102b01aa04801c07a73c005002035c0016080013906216081e808006f108203080720816f370005ec80420818bf30004288034099480001e08107770003fc803604d298000808012790019188010080089b020ec880840807211001860804e0804f0703ac4480d8285f0c001e8a29e800ce093904004008005950042e48032dac4c80010080038b17e0f88030080796700a0f8803208001cd03a2ac8276,
  0xbdb7b0003c3a0c58008208000c708001b703b28d0002907bd000121bb80c00a203f958002808010bb0e2068803c08008ad5e1820800e0b41ac000408018d9004ddc804a390b18001c042090010e0800841046adc80440a5b840028080014b0930548018080265301aeec80321db1d8001608140110001bc806e135d60009c0808b57009e488012143dec006008d79f900001c80dc0811a3d00014481340b143c03a208011e70018a0831e080263f01794480520800a85057f00806e5f822c008a185150003a080489700591c800264890800640801273036e70800e067484000403bae4000c64530c0018083096d00063c803c1a2f8c00680800f6b2af53c8082080041b13f24880020801537018a9c80585dc7d400661503d8000808819b5000098800a0801dd700357c8072c429f000080800313006b80800408001391fb678806c63c660003c,
  0x806c5b004c48802408228e30001d080340800065080007f0f16f9008a0800c9d01bbdc8006241d8800a80dc518002433b61000360b9e2c004e08026590815888008027de80018333c0800480803ea10008a8801207729c00c00802443003dfc801c3c537c002608116ab003bb08066085ed150000ac8210056edc064c085b07b00005480620800ac10014c8801c0800b5100b3d08054080001d184b48801212474c00180803d85005ae4802c080bff300142c8004081921300026480448b72ac005e0801327055650800e098267500001c80520800397012b108002397c84002e0800fe94cafd0808608045bb004c1c80a6080d9250002b880720817513000dec8002080eec90058d08042080ff4d0049fc800408017ff002e4480623da9e0000628e82c00540429940016080004708002a109dd41001808000a709a3b08086290c9c012c082571b00041c85d40e849400a8b3141400560800335011618803c,
  0x80018d302400806c5e6fc800440801ce1000da0801008d480000617bf7400201e6764002e250038004248dd1c002c0803f3d001724806ad46bf8001a0806d730197e48072391210002e10a0f4006c080047f018654801a06bcf8002e080008b08002650e946d0018095179300000c803c02321400420299a000d2030c3c0062019828002208008f570fc1481f20800347d79f1080e6043d3c0094080263503a3748348041ff4010eb7f87000140811ca70045f8804c0806bbf000270801e0345b400060e242800180809cbb00139880320203fc00ba0dd360001801c330005e02cd240068081e6e300013c805a08028d90087d08096080137b003f8c800c0800313343b74807801c75c00940801edd0008dc815c87803402f60800d5517df708114080022d01cbb8819008001f361531880f6080006d08000df022b3d00d4090822d00001c801e,
  0x1cf3fc04e0089605300008c801edabc90001c082792b000108801803d18800b0052a480004,
]

theorem S0 : RSFrame.seg 52065076000000 52065076998122 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410400414510501555415155555504555410454514555555545155150555554415555440514555514554515554515555555554555545555555551554555555555555555555514551555555555555555555555555555555555555555555555555554555555555555555555555555555555455555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065075991808 0x0 D0 7553 = true := by decide +kernel

theorem F : RSFrame.finOK 52065076000000 52065077000000 52065076998122 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410400414510501555415155555504555410454514555555545155150555554415555440514555514554515554515555555554555545555555551554555555555555555555514551555555555555555555555555555555555555555555555555554555555555555555555555555555555455555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065076 * 1000000 ≤ n → n < 52065077 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065076000000 52065075991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065076 <= b) (hhi : b < 52065077) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065076 52065077 RSData.cov b hb hlo hhi
