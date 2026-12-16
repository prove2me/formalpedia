-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999624
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:58.471249+00:00
-- url     : https://prove2.me/submissions/e6e00266-1282-4ba7-b79b-b5e330861c16

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999624. Every even n in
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
  0x84070f00016880500802c2f005618801808017e10010e880040801b3b018390806053abd000240800611017c288030084d7d70000d8801408000b3080019905288100ba08a6ae300001c807602c16000080800617031e7080222a5d0c004a080009583d5c880540803fad00191080b20800c8305616c801208000530e5e788006080016f39fedc80420804db3003c7881b80800b5d49c5288540080064d027068829a42cee40022da79f000061ceabc001208001bb08002330080a1003803169000183aa24000ae08139eb001ccc800a080d8290015f0802422057800180bc4480060080d50d000888802a080020b0db54c80621b3f80001802ae30002e8fecd4002c59cadc006aa2e988008687407c00640bec2c002a0206a000080800eb9049870800a1f96ec003c0800f5b00492c806009f601300000c800e0253d800246915a00004080055d116268803e04d3fc1632,
  0x15f7a0008e20706c002402691c001408162230001cc806408177110003fc80b6023ce000b4022d18006c0914600028080151f00af50800e08032ed0010b48094247fbc006c722874000e08491b7000038801808009ad006ae88042080083f009adc80280f86ac0006081a2a300124880260807b170016c480400800e17194ae480267c06f0001c08007e101b4f880740800b9b047e3080c408005a79bbe78824225d56c012408343c015e08000d308001613c7d010078080013d28429081360417e4001e08004a9015888802c080217d005c908112284964001e6abbd0001a0802ac501b5b4802ed034a002a6053ff4001a098ea1d000020802801a85000260206bc004802a28400540803eef010c4c80366d8b60008208049df00ab84800c08005d1124a04801a027a10004e08021e50d985c817808029d704a10c82ba53fe10000c08002f90183688088,
  0x278a58023804591803fe080006d02a56c837008001df08004d501fa0500327b54f80058d12c08001a0fa6fc001c061d4c003201eb980028030768003204403c003a08000131eaf50806208227a70000c48042646ac80004080030500e7008014ab5048006a0800b1520660480623680c0001c08097b100d548800c08003290f0270808008032e90043d0800a08025d902001c80da08006f73d9d08804271425403100801f6700285c805411fe8c001a7d96f800c4080033500912082f659677c010c0805d19000a8c80f008f590900003c807a08064f10013e8802a0438f4005a068fc0001211a28c003408002bd0ce58c8012033750001212cf3c001e08000fb1e5550800e06af84000aa9da0000306ce2200056144d7c002ab92120006c08044a500753881e4441000030caebd7800bc151f300048,
  0x801021004bd880300800b1b01a8c88012a1df9c000e080037713d52882161ccf24031c080013300d3148036098358003c080047f004e60801808238eb000150804408c1af90000288016082b43b0000e480780800c9102649c8012bc6538000e1b229401f003215400680550540202082c31b000798801a0800529002c3c800a08014d500dad0804a02fd94000a04a2c800500802029001628800c07f030003a61b05400f20800281034be8846c0204c000626ce8dc001803ea34000413869c000208003f10085c080960982a2500001480120800815041b10801607220400de0cc4080002080410900affc818406117c003008509d700003c803c96d58400269e2928000cab464000c0082329f0012408024080855100b128804008001190b2668802a0802eb101f0148006710d18008665b4740036cb5fa00022080020b0178bc80da,
  0x9119e3000014803c08000e3012b9c801602e2d80006081a9c90003b48072a8ca08012c08000ef06132080121190f400120808a19000408805401e570000c08000c5080017b0961c9007208011632cdb4c802a1b9ae0001857e97000180e7e40000e03efd4004c080139306ed2481e61a57400132080044526ca3c8026ced5f000240800f2500168880762866740032262148003a0839f07000294808a081f901000150800e01db040178080011b02e1dc80de08011690aedf88294080044f020580803e092f84b00003480060804fdb001498802404e050000608055a90044d4801801bb2400301efcc4002e0385380114880d700062087bba70000d480c60813cbb0008c08046337494003e080ff6500563880160803c170400bc8036252a20013a0828f1f0000ac812c0800355011204805a05822000124cb5e4005e038340001a4904bc0022,
  0x80023b016670803c2272e8001808062170004188030080008902cea8800c09ec9000ae0800137080017f0111f50040030bf4000608076f101528880de46e89401680802b6f02f10c82e269e208029609e49401f6049da0003e1fe2d4023e4f66c80014080d72100274080340cfdc80012080ba07001fec80480e937c00840800fa300336c800208093dd00134880424ab3fc000a02ee00000e9b96bc00460810c690003d8800e462fdc003c7375ac000c08002a108003f500aa150052124f3800d408002510105a08064095c88001e080062f018084802c080b639001114806a045a50001a080900d00026c82a6080ae4d000250801e0ac49c003479d6dc00542a047400420c53a0008a082220b0001bc8066080045d654f008018b072d000140800a81245668802e0800b5d004fec80320d27a8009603c71c042c06a90c000c,
  0x1df100062080cf37000214800408019510013d4800c1017cc00382ce96c00700a095c006c083bcdd0000b481b6080268f0014e88048080030500b0b880801b74d8003c026470001e080215b0079dc804cb1f6e400a43d597c006011b4ec009c08000c1027f4c80b8081c8e900069c819a01b6b80196086a10500003c805015708401a265f7a800600800a31008898801a856bdc001e910ac8001208000e9052b948070080152b08e224800e0802ee7003d2880a608010a50c284482b40810ae900013c800c080062b0151f4800614500000700828fd300072080420787d4000608dd4a3000030802c3ec91800640c171000480d0020051c0800d557aad38800e7a6344000a0804be301e318808c0b0d20001c08000df08001cd016b49000877b088010007372800320809f43004ba480640816baf000444806803cd940054067ce40012,
  0x8001a38664cc809c0d76dc002454b8bc003c08018a7001e0c801412156400a02d861c007e0453300020634a9000c0122e30038208003f56afe54824e08829bb0000d0801c0802f51028b18802a025fd40012080363702b20080120811f8700024c800e0800259080033d01a241001ec72bb400a861268c008e203f8802a80801e6d000a88802807e94800120800007536d6c80140c407c00f408005e7031adc8078322ee4000e08834d3000058800a08021a1030fcc807a08001cdc4ad1081c2080b7470083cc81d40802507000f44805a04bfb000280803eb9003900801e6960fc00542d63fc001208002a5013f38801e0801f91002184804404059400d2085fc09000170803407ea6800e00800a1f02cc9880a008026ef00247881760c49f4024a0806ccb0080588014080454103338080103f1920001808006a1023d3080420800c95022e0c8002081e205000658801c,
  0x800061028800801a08004eb01b75482aa080006b0f0ac88390080022d538a88802608098f500597480040800239daf1fc8018080193302a84c803808019b5000904800608006533ed3e8801808e5a03000058800608003b900c044800c08001cd08002a504b96500280801c4f011b2c80aa1000065314960803cda88b8000c081bf730001f08010110490008408052610215b8803e080733d0013e4804e0802077000df080820c7c140038080a0b7002d748042080110b013018803c08e896f00002080400afda000020806305026df4804608001d35338b080b68b5e2c00a60801b370c6f18804a0273ec00f009eb0400420841a0b00026080c4088a05f00013882c00800bf50051c881ea08030cb0011f4803867e0340004080065304ebdc800c08111d3000564802c0be37b9000004805e0800abd70902080020800a6f01c174812c131adc0054066f3401c20801f9901d518801e1307e40004054384001e08107c30005888014080078d03aab08022,
  0x835ff500037080040921e2300001880327b6f1400102ff904002608097d9000ef8801608000bf14feec80aa1fd2b8003c03d220001808003fd17b630803008021f5001750801e08ce7c00123c0af0024408089cf00985881e82ea2b80034080f20f00267080180801ecb0c9fc080060810aa5001a048012027f90000c080062f8eb8b8801ebb71b40002080074500e018800c080f9250004a082340813987000db8807e081208b0001ac83240804e5f001c24817210000294929f0800608073f300033c801422aa1c008a353788002808033d3000828800c062be000a802487000200803fe90065f080220bf82c002002542c004608003a1995ac0802008193bd000380800a080042523955c80020362c80030080e9a10017c88024080048b3ccec0802249278c004e0822577000960805c0b52880078452d5800a009c67801b00800923007fc8809cd1af6001b0,
  0x8199e5000304802e080144d000f60800e02689c0078080243d000cac80160807e610004388030080007f08000dfc9cd9901102a5be8006c086aea30001308084088f06f0000c88046080065b004434802a05d9d8000608008ef001e24805a02779800f00d93f80638080035f1f3178803602a2a4001c09099a300002480300800c41008afc80ae17788800500800e590167c880420800eb906ac84800a64a2800020080dc0d007dc080481bb9b000306362b0003c08000c1015818804c02dfc0000c0250f800e619515400c60801159108e9080726a9a4400480801021007dbc8018080008b04f49c8040082ed5d000a74805a718188015c08001cd080026903a5c1002a08005e76a0e84845c081237300020482ca952560000c1cab9800e0080b30900044880363ccb6c001616f3b0000e03c5240022035550002001b950003c075da800e4080521302ebb08030,
  0x807e73004d1081b80808bd50003e080180809aff00b4d080060800a93001dd4801003ba6c004a08098fb00dcd0803436e4a8005c0800a1f5ae0f0800cbdfdb801b4080004f0375f0802605542c0018080065b0338b481aa08003d1150d0080fa08006470b268c824e08001b10ceab08016080050b079f2c8084082c85100054c803c08021e500c4d480f01a0274021e03e85800181285580004139710002008047e10357b0801c081ef3d000d3880060a4cf5b00000c809213eb18006008029650b4668805e080cf7d00014481443afc2c0252081451500036080060f7a7c002008013df02b0848046080008908001e702a739001e055974002613634000062f008c000628b74801bc4c14d0022c034ff8001208004a901623c80b60296a8000c3c9a70006c0800d01046e38803a081187f002a9c80aa0db250008408011a50020f880a247dcd40016081a7d7000e58800e,
  0x82652b000654806c131d540020135b14000c69bbac000c098276500001c800608010a551a6308004061458004e0844b130001d4800608002ab745440801e66f534000208000c10800107121d81008255bb94018e63e560014404dc68021a080dbb9000744810208000e3023d608018456330009208170ef000964804008015170021b4800c0f450c00143e2ab402f80812407003b64802c0800655002e84800a0804465003c9080900800829003ab0803809450e70000208048299b90000c023d0800780800dc957954880302294a8000a13db5c00080be4601000004805e5cc238029c08003b31cdbd0806404c7e80020213cc8006a1fec0c004850418c028e080003b0f22088008080a82b004dc8804601ba8c00260801fbb004a6081060fc27c00300800257022ca480c622f278000208285bf0006a480360afa0800c659759c002e,
  0x801b7304e8ac80d808002cfa007ac801e081342d0000d8805008005cb0030c8801e087712f000184804299e78800225df8ac007809a5df500000c80dac12d100024080694f001228800a419ea4001e03a0c8000208c73f900008c803401b47400200802c3509c0ec81020805e2d015b3880300826293000898804808017f503a79880521ab9d401447c3c2c00ec080033b080038f00737d004c07a2ec000213b27800340800751003990800e080380b02cc8c837e0800851277df8800cb5cdc000102459a00014080199710a5b880280800115a9fb7880a40800c310054e080180801a4d005e7080ac08002d700b47880a40806ebf0003b080cc7854b80252080a3010003a4800a0800cb5001bc0805a08004a90233f4807803f2c4006008001d3104c64809660c2d000e0465710004608001510546e4801219a64000aa04aca4010604596000980800a3901db9082087e1aa0016e,
  0x6f850000c4f7b28000a08009a901419c806208059ff0048408006083aa810003a4801e0d6c58002208025cd004e2480920560b00070050910020c0801c2702568880400800c6d002928800e08183a90009ac8010307a0400b46c7404001e080089fb10fd88002cd2904001e080970f00093880cc080139f0ca6a0855008270710005408018080c0d700039080200401f0003404588800080801d41003a4880a208000c503fb14803a08006cd0475e0810843c950005408001610107b880ae28f4dc00020ce5d80030b0eef80012080156b32853480280800f43002c4c8080041da4003c01b2bc005e629b8000020801c8100b134802808010c105322c806e0801279001490809a080a64900098480660800137080015d043cb101b0692eb0000c08001f350c5c88668184b28002e080185500a4c4805c080115f2614b4800c080eaad00632c801c03b874002ad8f9900036,
  0x80087129a00080800800665b45500801c08000b51fc788803c080eb000067b7c74001e08000b30800407046db9004e08005f37520ac809608002a501c14081a6080092b00ba648178512e4401c2a79b80003001ae2000420802dd3003ec480e60800ae7002750801e080025f0828bc80880817ff900012c800e081a64b000178800416ffe0000c08000493cd908808c034490009408037df0031c88042082bad700009c808005649400300801cb501471c801808012df01d02c80b402eb2c013008116fb000d7481080521c400923c8b48006a080739f00672c800808095890001e4807880829400120aff000028079b3000900222f000920a16b5d000014801e080028308003350322d100640801c4f049ea8802003dd78000608233b3000fc4803c0801faf00364481000858a990001ec82ae1288d802260801ca3000fb480480801e3d0095dc807e2fab10000c0c8208005c08169e10002e08078,
  0x802d89038b08844c080006b08000710550f10246082141f000214800a0800ed100321080025fbb34002201cf380042080819b0010148128080032b0418fc8004080015b08001a50beaf500240800fd10056f480e608051470125488054201cb0008a8589bc00960800151c507d08034366eb800a80834717000318803e082db4002e0800907030de080de0f2e44002607217800b82754a8002408005db0f14a0804e81adc40038a05fd4004e087db390000688136082fd49000984828811117400020800dbd21845880de08015d7000fd48022080051b0067c88006083e44007e0676b000320865471000064825208010f320277880b8d2dcf800a4080010f5fffb0806c0800445018a8880a202ab8c00280800a490c138c806e538d9800ac088d517000030800e08005c9002e9c805a0808f4500e80080d2051fc4002a04a67801563bad7c018608028d900b4b0801c08000470800067519529000c,
  0x21c0d8001e1fe0fc0026251a700052080096b006a8c80020802b31001988800608bd0e900001480360805ed9000e30801e08016e1008744806a2dcc60001e08014450bf07c80f008006a1068394801208cf56500006080ce4c2e3c001009c75c006c9d91640110080020b26391480fa08003a108006f7005c59003013c3c80054b882d0001e02958c006e1073f800300f5528003649ed7c036007e67c01ea096af80230080b387000d18801008218c5000fa8808a0ab6b400200eef6c00220800b471f4220800c0801d09001ba88018368c5800140281b000120ae5b4003008000c102b7b4801c5228640042080071f096810800608136c7001644800e5fb1c8001008000b508002830511f900320807255007c2481a208008db1af700800c08005092e7ef880200f1288001c0800025080037318d711003e1b60bc00121040f000160a368c004e,
  0x8011ef0ae8548048b29cc40036550198023802af780014027a7000160804273006cb4801a0800f310081b08022295bb4000615cde00002080085354f72480c60800ec3001630804008003d700c3908026080329900c7f481b407392c000208075b5002cd880480800d1300171880100800685063be8805c0805d3d0003708136dc599c016801cb2403f20842a5d00041081f60801d63007f8c801402ab5400340805cc300084c800e088dead0000b8800608000c7015814800601b3a00004040c3800620801c8b00182c802a08005bf028940801c13fcc8001e0801607000cb4802408014750581ac80ae080036d10bf78800c085a1000060807d63003f0c800e01b29800cc080fc370005b0801820522000480800445057dd08040548bb0003803fe6000b4080094948d858809c0255800108080164500161083ee0823cb100128480b608043cf0114c880249d44200004,
  0x80033d0628a480540801cb50b3dfc8146080210d04ccc080181c069000b80800665004da0809002c280001a2174cc000608011fb006dc08006033914005408035090069ec82560813fb7000a2081465b2ff4009c2c57e4045a084589f000108801a081ace10004f48004080047f5ada7c800c083ed470003848002080009701b5f0801014aed0000c08031a9007968804ab63aa4002230bd00014a0801cb714f4fc800608000fb221760804a080383500349c8004080094300750c80260809ba10007a8814e080d397000f8481a4034f2c000807eddc000c02a3ac00640ad17d100000c8026c6df88003a1496dc000e4312d8004e023024003a0800d8b55b5b88050080085955cd7880be08000fb6162b4806206f3b8004205ab84003a080c457000420843a08007eb001e7c81d228dc28000e0800a1f0026548012826268006408192b3002040806608017d517946c8068,
  0x152e38000c08003e50ac80080800809413008b00804001a58000480800065baef108006081ffc10008ac811c4e7bbc0030080045d1e7ad4813c0806be102198482c00c2df404cc0803eef000bf48068080219705572480240808d230001cc80220807bfd0116a080080802e7f0131908030080b2ff00307080040807807000288801408002dd007640807609317f500000c8024080079dc43bcc802a083a95500043880360b52b4009008001e705261480840800a1f1dc004803208000170b1bc080541edbb8002834ff3800740244a0004e16fbbc00241ec98c00940800125902dfc805a0800751009ea0806c2800003a3c8e88084080044f006b40836c080253d0140e882f008089d1006568801e0805d4702bc3c805808014211d3e8c80360800a990331b0800c080055d50e428808a08307ab00009c815008002f905ffac803208019cf001d808028080059f03cf90800e0805e75000ecc8096081f76f000568800c08019db01fc10801e1f99940010,
  0x80057706fa1880ee080a1c500024c800c107dcc0020a8b41c002e12322800de606c9c003e080066503b0f0809c0800b8900312880fa64b45c00a20800655047b8081b0080013d0a8f60802408001f700f46880320b9d7c002403697c0040019fec0038081ab330000ec80a60a221000b4082fc8008c08002a5385bd0803c2d2878024608005033d5ddc8076080006d080028d227b81012209ff4c0112080036d02d3188042080016f080018d029965006e08018a7004cb8800c19afe0002a08250f700052c819e0706d0002e7b123c004206e3700068080d58b0031a0824c0809557005af8801008011e70474d8800c18cbd000664504bc002078e76400820801b37000a808014081a6ff000778803c08001df0800371012da1000a0801c090138cc800608000a30f6cc08080080008908000c58f0741004c1afa780006080148d018aec80cc082625d000b1c80060802405000d98802a06411c0006,
  0x11a69000184c01a0004a03827c002a0801db300875880100800de718076883540812c6b0001b082881744e0003e08002810391dc8010080894d008e148050888c8c002a0c5ad00064080060d01c5488030019f98022808000fb08001510d49b9004e0823075000c9c8168080008937d184803e6399d0005a037064001202eb3800420800d0f00791c801037431c000e080058f008d88801c08000e301872080140699e8000c08003a90446e0807208000430a1da4806630a750013e08024cb1200748022081f3bb000090801e08016db0f126c80200800d2100df948036034498000a088f27b000024803e9022e80096750bd4018a01c7b801763e3cec00e208002e30cb658822488a00000646ad47800620828ac00541e93ec00c608031390010c0813266539c000a110e08002a080003d1dbe2480140800dc9025f1c81240212c40026,
  0x8097c3006c8080d0080006b075de08254080205f000bc8802e0810ec100050480540800ef9011f04805008034e101665480900cb81c006a0800cf100a1a080360801105023cac800c08080bd0008dc80600800f4755da84806e190780008408002510e75d88046866afc001a0813dbf00279880602a993800c601c4b401a20806c8f0027d880c80804c21029428815456e5f001340386780066398884001c37f50c00247fccd400562e83d0000c0801e2502b8e8826a9c6bfc01a4080011b08005ad00eead001c0e56d400180ce01c000c08005fb03d41c8012080ac090032b8802a08043cf01d85c806008003b927987c806c0800da3009234804808006fb69227480020a5305d000008804612f03c005c080cdd3003cf4800418dd4c000208018d9015bf8803a08559eb00018c807e080371b05035880361424940042080cf370006d8800629ebcc0014085f91d000064801208655010000708010,
  0x800fb300e6e880389ba938008a12766c007208002930092c0801008000a308000b3144c6100680388f000ac0262f803a801ebb80072a8c9cc002608005ad015028800626120c016e0800aa902da7080240803be1018c68801c08000256c3570800e08050030036a4800c01a4d4004e080080f0359c0804e197fbc001e0810ca3000118801c20fb5000020803c97000974804008009774001c4804a080e789001228802208006650ba87c801a080006b09c26080360c34b4005202f7f0006208008dd55181c800c219e14009c071084002808002ef06237c809e07d1d0009c65a328004e151dec00d8082009500046c800a045af8000ed02cdc000a08adf800d21fc52400ce0ae4580426236f2c00dc08001333fc5dc8012080037708003cb0060c1001a0802f5706aa84805817db4c001a0806b27000728801608063c500486c8084080534b01143c807a,
  0x944f95000028800a080065b00cabc8032080321507594080041729680018080076100217880020801ff30019dc80040800ad901c25480300805b0100528c801e080009d21b9a0806214515400ac08030fd00395481dc2e3a8c008e08011fb010b30806c022788007e08039290011048032065708003a0800151080044f00ddc500780800ce3044e8c80d2316d1002d808022670df700801242455c0042080064908da8880040823209000210802059c810001c041568005a1681d4004208001b71574a0801208287c9000b4c80062a7d10005ad70bbc0018080032b01d0f482101c42ec007a080004906a5c8804c01f1a0001aafa2cc018a2eeeb800140805fc501a8908006d95b14003c258ed401321557e8004808056150008f8801e08022210d943c800a546e58005c2c9ef0007c48e028011a08000a301caac80300803983015294818c0826fb30000cc80d2,
  0x8064f90031bc809e12a108002e0807af90002ac801a080179f005248806008011a1044b888052080290509ca8c803c08009eb001cec801a08117df00062880fa0fe46c00d809431400d20802ce3019680806e04e934003008000fb0119b480ba04979000482272c001600800e09002e8082e4046ef801c00340f8000c1a5ce0003030da400008031d90000a1809b4000e029f80004827d1b00010081e3a9000690800c080092302cfb88074080030508003b301baf1004008010c10014d0803c08010a312c858803e080823f00926c835a0801567015538801c206610002a76919400140803c01007514800a0800067080092f022aa1004e0983640030080005903c714804820ef2c00260814539000dd88024080204d0d3b40803a0809b450003548218bb297c01fe08006df002f60805208003d1010eb48014be076c00305ffc240054032d4c001620e5600074,
  0x8008e90553cc803c13b994017a08054f7003db88174080006d025fc0803a0800b1b01c674801208165c7000a9880e602e094004008014450de3cc8014080235104bb3c8034061c44008c0e410c00d0094b840026080013303d2e8800c061610006a080732b0005ac802a08000e903c8e8802008042070015c8806408006cd027780800609dfd400560809b9f000a888076080315d0009fc800c1087bc004224e6400108080116f18b9d080a8080004f43536081ca080016f080042d03661504f608019790104a0800e080092310c864803a05b41000c608017f5031efc806cc63c3c003e2eb350002808007bb2387a0801208001b103e604800622f770000e081979b00056c80dc5af33c0068080012500fc4c800608146b9000740800c0800dab001388803c601a30000a10881c00122e18f8011c041440002a15e54c00060800469021520802808010210c549080020803e0f004abc8034,
  0x8104a100314c809a08004d502f10081b80a909003fc47f818018c0802ee700848080168825c4003008001f3022074804a94efa000123db8a40010080042d3443dc805c08001b7008d2c8030070784001e08011fb01d39880fa0801949017ea4807246e810000808000f10272e0801e0801ef7030fac8004b0298c0054cbbcec010808017e9100f7480240800a3936cbc48048080048101be7c80d273d1d8002a0800f7f001c44800608001d301f93880180cc378007e080083300545481b80de16400e808040a302187c832002de24009ad40748003c2cfc7000ea99ca44001e0813241000360801e080006d35c664807a08014cb005690802a331514001c080041b0059c480cc11913c002c0b2204007e0803b9f0038c8803c98ee8000240594e800340803d790012f081100aab7000600499d000a013e39002ba2cd3bc0054,
  0x8002f90465fc806808061c7001264800a0803ee104c3088014080142f001c408024080424300ef988030dbac28009c0611600052035fac01f2028e78019e08002830602dc85780800f0d07ba6480300800757007b5c800c14b3f400160800107851e08800608000a3026994811a080074b00763881040805c0f004ac08006080014b0262548048b5a66c00127b8f00002208001f300c39c80305d89dc00e0080088360100c80100ef1b40050081ec4700008c803a190f68016e080026bb4771c81c808069b501fcd485de0882d9f000040800c080b54b0003b8800636abdc00a8a923ac002e081bab1000b70803205695c003a08015c101e978803c0849cd900012080502c7c80000a08009c70016ec800811ab84003007e4540040080052f003bac80021e8a08001008c7a800bc0801b6500146080880916500012080030510659c80600805ba30088448018080bd5f001d348044,
  0x339a800441e1630000408576a3000108802602275c007e0db3e000340803c01017b3880540800fb5298ef0802c276f6800840852223000050801e08001cd0db68c82ee08011630525f880640392100066245cc4005c021a04000402469c0006186a080008154dc800340800923035d00805a08004fd003e7c803608021c7083ca08054084f2730001088002080068541c26480120807b17004070805a0807721011a64810c08000e503447c807802efa4004a08003f5039ec081b42da398019215e16c006c2c388c00aa2a8a28003a2bb60c000e01cb98002a223acc01320800fa1200e4083a008111bf003180801a08b724005e01fa70003c080013328acb88002253b2c0004080032916fb6c800e08307c700017080ca2a4824001e08000a719afa0806808004934a97b0802408001c10c7448803a0816897000f54801e080011908001eb02afd90006,
  0xbcfbfc0018034144004e08014b700127080124b3adc0006067ba0001802cf9000480800c9500bae0802a0856cb900012480302d92a400120801e950326f88084046a00001291315c003c0804177000a9c800406e70c005c083ed7900061c803c083163300061484aa2320b801d20801a9305e98c806c08021970d788c803e0916f4100002080400800dd3019860802a086916100012c80320a9df8003a09d3d400480388740002080010f05ed20804e08058550027ec800a08198bf0011d08018080011b0800167065c41006808004a90d94b0802a023384002a151088007615acd4003ec750e0004827bad0001e08007bb002fcc80109f8e2c003c08002cf08d1bc80b6080049d01cff080dc080089f1d53c88044b94790001c458628000c080002b124f80807808000d302571081160804025003eb484420331e000361800007080009d6ed4a5000206cd30001c,
  0x80274d06cddc804c0809b35002454800208003c7009548800c080353b00049080ea088ed4004c113a84001e3342d8002408000b5022740800c084bc590001c8809e0804b3b00080c807c08024f500cc6c8018082fa3700009c801e0800455005328800c080099b00ef10801e137acc00b40d131c001e058e30005c08002c508736880e80800edb2368c881262bfaf4016e080006d08000a309306103c008008714ecf608026081430b0007ac804e3cc69800540801b59004670801203d7bc00100807e7100048c803c10b144003c0843e230000fc820a08000b314737880020820c93000274802a04fc70004e0d397c00660a76d800060537dc0018061a5c004e0253700060576f50001e0801369031fdc8006080cbc3000218801c2e6a70003201fabc0028080019908004cf00ea3d0020196a5c003607b590002e257cc400180800409004dc4800208011ef0ffdc08012,
  0x278f4003808008e14199fc8030080055d003ba4806a268cb0002c080144d1fa6988018157148003008008710fcd7880400806c830068288008151138005808001cf0174a880860813d0b00068c80e208016e5007d2880e408003a1145530807a46b11c0036097f100006080102101fb44801208009ef0519808054080005308000b5135a790100080c1810003d880fe080099b003134c43008002330d7b8c8230dc6ae4002e92d24000300847f650000608002080114700baf4803a0802fdd005c88802a080008b08000e905742d002a080130d0dcd408014080154300245880060c86d40016160260004a06d24c0024080052906a2ac800c08007ed01d92480420800565028fe88022080808f00020480060800209038e688050081772b000158807c03078001e8086bf3b0000508234c1a848011e53d054005a08021dd05fd48806c0800eb9343680800e3aa1dc000c08daf2300002c80360801e070b8be080165b5cfc0068,
  0xa22f400006755e4400b08dbd8c003c0c94dc001c080095904dc1c80d40800e092c29dc806c0808423003f1c80049e3cdc003208012d100252880a202c134005e080013d08002230162a900240820281001170801835c940005004e920030c083034d000278803cb49230002808095b100984080ce852094001c0800925002d848078b27ea4002a3e0088002408001f70b496080200801d9f02fce080b20e525402e408ea5cb00001480660801f0117636880100864780096046e3c00745dea8c00280d3b3c001411a86c002208259ab0000d8800c080006d087d2080900823911000a80801808006fd91e450802c0858c39000308800c09710050000208088029130004a0800d1f003c4c801e080071310600080cc0c74180132094790b00002c815a08000170cff3082880802fcf01dac0801a0800655071c5c80600803e230033f4808e08010af15f7b08042082634d000624809c,
  0x21f600054080a4690033d880800802cb30024b8800408005d1003e70801208091c100ae84802675a940001608392cf000054806603172800082772880082085939f000174806e0808867000508801c30a7a0007a05ba14001008000f14409f4803c8bd69400200c727c001c080ddc5001e0c803e0801337013e2080701b6cc003000800b99031ec0801408e0e51000028803a084e3e30000e48056080327500c2f88288ddb6b802ce3b3c4c0014080c15b001414800c081695b002d7c8010d5d3a4007e080013d023c7080327dc81c000a74a4980012046efc005a081824d000c608020080160f02a56080060809f890006f4803408003b35d5334804e028b90003e0ef58400c60aaf7803700cf738003008001f35ee3a88038a29a8800280800f17122bf8824e8f236c01a40800ad90038b4804208006491403208028080592102a7b0807218426c0036,
  0x803cf7001954801208018d7147da080f002120000460801c8b065a54802a0896a0000208010f301d4dc80b408025970163ac814e08298f30001f880980831b6b0005c880ac080204d00117080120800b8d5ddeb48014828bec00220804b59001200806e080782b005a5c804e032098008408150b9000580800a1e78fc002401c7dc004423e48c008406b65c050808062db027e4c8174075ef40002109ec8000601af3c00a00829e9700006c8036124fe00062081eb5100175c80360800e4b20fed0802e081c6f700146480364c7fb8001808001af0093d8808c032020011e458eec00800800eb74c246480120802a6d003ac080b8058b90002c080210d11d3c880541519d0003a2f4cfc001808001d30a8fcc802c0800b8900ffd4801875626c0010724a1c02540da29400cc04a06c04ec0803ebd0005248006178e20002e080044314742c8012,
  0x80002b08ea6082080800053031110825408001011099e8803c993370002a080101f00157c8018817c1c00a009621bd00000c808c083ed65000224800a0246c0000608009ad0788348036080021d0481c8801401f660005a0806641000304801e1d42b0005408004bd03b5e88048080191b01583880408f74680030019e48006c08006d30783c080cc08005ad003b2880f6087ea010000b4855e08043e1001c808012548cac005648fd90003c112eb80024077e30004e0e6fec00281c515c0026025238001c080ddab004f808110080238f03dae081360800151045a74804e08000430800329070429004a078d4c00420801feb0016c0800c080a3af000fc88012155d7c000407947c00600800115025494802c4129ac002a05a8f0005a6dab9c003c08003370a5784808a0807525006eb0800a0aa287500000c85fa08003970800581004f6900e408004eb73cf80800824b3300036,
  0x800d2d0bd790800a0809d5500a08c8018b2d0ac000808023c5000ed4808e08058d3000660802c317c780004080091d0018c080320812e230000d4800c04e29c016608057a10028f8804432e3d0011a08033f1012ae4817408004e1349e1c806a08016d300ac80805a26cb2c002a79e0d800986952480054080015b8ad1e084000801df5161fa0803c080040f011b3880080807a23009ad880402dd6980042080003d080006b6015e500f0098b5c0002080089f00de1080700805d05004350802c08055f3000328802a0805c3300b02c801c01c8fc00ba085a87d0000d880ba08002cf152e44800c025734004408be98b000014801e081dff50002088004080275300af208008080062f1639d080a00ab510009608041f30016d4811608032d1002c38803c08000bf832e80800c064a180006087732700002c807e0815d630018e0803608015b50085dc806609666800f4083ffdf0000c080cc08012c10044288018a41108008c,
  0x1bb610000e080163300147480880e2dc40030a2c51c002a080010d0c25b08050073370000c0da19800420804465000acc803601ff48019c01e15001700efe30004c08001df0f8808800c082f6d70001e0803e0f730c00100800529030ce480560800935006628805808002dd15103883fe08204e90001ac803a792678008c0802d070008e0806648a844002239da10001a036a3c00420fdc78001831203800dc0802cef00b550808a080bd59006fe4809ebb5da000f4080035500b3e8802c022c60000c0800425038e28806402454000024212f400101b7d64011a0800407113898822e3b2bfc04b008000e50800107038bd5002c0800d55047e4c801e0804bb500038880ac62ff40006810ab7000b401e92800400bce6800140801b37000ca0800a4391f4001a08025f7070258800a080112702c46c8036789d680044,
  0x366c200160081f3030009608068080335b000490804e08006df027f4480b20804c61024db08098083c78b000620801e08009fd00359c815c0a5bcc009608010f3002a80804006840000180800c31007a10800e0800a8b1265cc80103a5bac000cb8d88c00500252ec02440869b990000b481a40800fbb0426e48134081ad4f001ba4807c01aae400d80df70400b008002d70153d480642848d4008a068ac00132c056f4003e0899e1b0000a0808e377a9c001a047830000604dd5c001208005170165e0801e080963100172c8064cb7024012e0802329001100803c10b4e8000a05be6c03261d20b8026e4ff7ac018e0f6950000c080298f001c1880460800dc93c482480269a22c00016080288102f31c800c081ed0f0001bc804208002770930a880188d88c8007e08f3c8b00003c803e08ffb0b000010803c01b9280006395e64008e,
  0x80232704e5d4800408006a30106ec80300bb3ec000266590000a60800e87126114805c08004fd1537dc808a0802ab9008db8800a080102b281ff48048090c8fb000024804208002f50800397012cc100fe4ab4fc012a577a10027e080834d006ed481ec080061113881481c0494d2400500800e2f00348480100803c530011348012117408002a0a3cfcf00000c80ea0801c0903b5508020089077b000050800c080024b02931880300803347002d28800a0806f17004c2c803c32510400b4080142f003c3c804e09ef58001402546000400804f6700fa20802009c7a000180a4b4a300001080de0ccfec009a06aec0000e080762100045480d8166a8c008861a09403186c4d7c008a081ba090001e081201c5ae000e00803b45005b608010264480003e080036d3033c48082080023908004690096010048237c30023c08008410b1a28804008001a5032658801a4d09d400540820dc1001534801e,
  0x2ea82c00320f33200088022c5000aa08072b3000c04806034772c00844aeb5c01ea080a2bb0055e082d8080016f08001c1097271000a0800d130093e4800c079bcc00a208007e10edf008014043538000609df47d000014801e08002510083908052088fbdf000084802497dff4036c127b6c001e0800acf043d1080360800611ce316c801a0805fe301051080c40800cf101e438804401b4a000b4080bee500095880060811cbd001bc4804c08003710078b48008193d5c0070053d5400082a472c0028ab0b64008608007ed001cb8800c0ed32001000802db5005820811c080109d03d1d8809c080042d022c90823e0a18eed00000c802c0805c0b00801482e816b95c0010080486b0007ec801e08008f5005970812c08078d30006488014092fa3d000010804c6f8b98003003a5a8001e0261cc00f6080160f008e50802016a210001e0802b3f001004804608196b1000528806e,
  0x104388002c031e80003a2aa224000c1cc7c4002608017b3183aa880b201a5bc008c1869dc04f20800f6b2dc7e8802e0ddd2400302aac8c001416030c000c0800cbb00260c800cdbd6940012a51e50007cdaa70800562a01ac001c0801d2100c504807e0295c8008aa79afc009e080065b00525881b0106358019008e630b000018800c0903ee9000030809008002650094508006081c77100008480060846b07000168808006a0d8002808000d345ef58800c081d6bf0002d0800e26a4040004083d3390002f480aa080071f10e148801022672803e408001d300af50800e0800a1f07e6148018080061f01820c80243e1814003c0b5a6c001e081f349001468800a082c0bd0003548036082ba770003d880c808006b9343fe88282080296f00d6c480a2080457d000790806a08001f700e16c8042047028003801be18000a0800edb00990c80a8,
  0x843254003c08005dbc4ca3c80461a6370001a0800df300309482e8080ca93001a5c847a0849b670003f88052089854b00003c804825a93400b6080014b011668807e6fac8400540637fc01a404d64400120800551080218800c0646f0001008005db02c5b0802ccda228001001bbe8000c1061a00030080048100924080080da05000220800b6f00405c805a039e58002468e590000e7a1ab4005805184c00120808621000d8081680800c6d1d5cb080560800565002a34802e080019901060885b83c69d800e40800b23001a10808a05724c006e0801db7005780810e2690e4004e10aee8000408946750000c080500802185000ce0801208003b903a78c80186e4b74005a0805761005c4880960800ed1001c1c803008022750075dc803074c9e400a804625c002e0800805078a80801a080006706cdcc801c080215f0008dc801a027ee00004,
  0x27be0c0022741f0000020825ea3000cbc806427036c006c2962a400180800a63003114805a1fd928001e080bc3b005bec80126bc8f8007213140c00300800259d930ec81500800e5917f9ac802c096164000c72bca4004008000c7031d7c814403282c01408dd0e4001c623e8c00bc080b7c100103c800c0800b8d1efa6480de08003df0073488412085719900009c80d208016971044f08030924cf0001a10bc440066c3f5f0001808042730004a0809009e44000100a94a0007408002830c8d98800c08033c1000f20808e0803c01000edc800e49d78800182f18f8007e09157c00040df26c0032044b700006080aa710010b4803404f1dc010e1e3840006605739c0006221e9800180800d3d00e2f88098081a5610008c8807814f97800100800233276438806e0802b4b021f34805a0800313162cb8802a,
  0x8000e30a904c803c08066950014148016074f7000480800067080010f0a65c100140800053033f88800a080665b001f44804208002bd15ae00805c02ac28007608000ad8fd75c80128032c800fc08013432e02c083ec0804801003e78801c080545f02c2b0804408016d9027538804e0811aaf000824800c0920db500001482740801b55005f7c81b202ae38007ec79b0400701ffc5c004a080079f0fc92880060801655001964802a0800b2906e5d8803a06adc40030080709100687c803e0805747000a78805e26e674002608acb8b000080803a080062f051144800e043870000605a97400401bc924001408b7ae700002c80b208001c1026a1881882425d8014a080c4a5001b04800a080649f00066080741b9ce800309b34c800660803feb00c97c805e02cd9000bc13065800661a0e24019e15d07002460bdcf40142083ca510000c08006080092f038424800208c91550000508036,
  0x80023900a820821048c680046e0800c73012ff48066080286709ca4880063fde64000a69acf8004e0801aa71aac9c80020800f25007cd8807c08004a9217fe0803c0802263006948801a08019a30519dc800408000c501a37c802608007e1002d2080a60801ae312288c800e0800f0d0196a8800601afd4004c02ce14000611b45800c00366d8004208005d5018bac80020800419018b00801c0800e7d005d18800cd4de10001e01e21c003c08001c101343487e205b95801aa080009d0800805025b6500060874da70000c8801e0800a930027c4800c080c4c900296c801c0806e77002094801e288570000808000a72ec000804c0802615000b888078022728001e550e0c002c0804d650009a480660c46a800280877fed000078807208018ad00b8a48006944aa8002a023634002a01c3b0000808012df1a7e60801c0800dbd1213f880a2080009508001370533dd003c0802405000edc827805c62c0024,
  0x69e2440012080043f00b0b880080811489000a88803608002ef00a96480420a1db77000008804608005db0470dc801a32a968005408004bd020ba08016080406d01b594800c0800e87002874802a245238002408005270f4ec080c80bd5b0006408003d105b8d881ac09bf3fd000010801638796c003208000711b9680803c081f89100156880340800061080016f3d7b21006608cb54900002480500ba94f5000004821a0800c9100f900832a706ca4017a0345a800f20464e4000c080026920aa5480401b2814000208263b1000118803c08000c708000d301a2c1002a8556dc0064084861f0001bc800698cb98000208001e70406dc807c080187f052a7c8006080166900249080140eda58001209d59c100001c803c0801619003c4c808e0801dd71880d080440ad3e51000008805413508000340807b9b001c38801409ef5e900001080b20802659004224802408007db00417c800e02d8f801ae02670c00380809725001aec80de,
  0x4789c018008070bb000614824a0802077009ab080180800be101faa080302526c00008080094350e970805802a60000604d91c000080599300070080281f03759080060800905008fac800216cf400042081a7af001394803609bbf000100800935057870803c08004d51398d8808608001bb080044f026be50012092584b000028809411f6a0002a0800bc30c9f54812e08008699edbb08106a87c5c01460809d6100fb6881420634ec02060800d3d04bfc88022117b7c000e080076128757880040805383009ae0803e0803a1f034ccc801241698000c62b370c02ec1fd8a4003203f32800400557b800060a9b6c00380805c29022c6c801e0803a67002d80804663eeec001e080027702a2e880243cdc5000300207f0007808003b98bb2a080500800e9505ae8081a402ff780408080017f0269a880de09a55c001c080038b0635c4805a2c0880002a,
  0x804bdd00079c807008000a30176c48020072cbc000c0859969000184807c081e91100150c807a08002c5080032b021ea9010208087bb0098fc806008018c108a42480180821781000394802808012d114d75c800c080f9fd000384808a0801e4903c408819203e01c00320800aed413ed080362faf640042080112d0228808030080795d0017e0800a080064d4356b48098080082900233c80283163d400e408165290000fc802042de3404d208006d3008e2080140809e53001058802453345000400307b000540800aab4f3578816e080014b3d521c801805cfdc0002350ae8005408043cf007d908012ad6f5400460803d2102c5e0803e57c51400060b786800c69f11ec000a082cd8b000b28801456651001000a88d0001e0803413000a5c802cad876c000c3d5fa40052077f40003807919000341e052800260803cb5000b848192080024b0421588460189b8800aa,
  0x80032903d4b88050080469d012de880520800c0b3c60cc811a0891ec100003080200801d3f010690800609663ff0000148048085e1fb000044802415b024000c0801f0f0645dc80220807e050032d0803808035dd0669e0803a0c0ec4002a0314e804400ecd68003608008db0053ec801008019a3000c2480026ed4a8003a09793b300000c8024085fd530000848276022da000bc084818001c0800641051810802c081f037000098803c2b07e0005e19892401be080023b05f18880a6044ebc002a050e980032080a5c1004c848006067fd8002e59712c00380819e23001004809634cba000580802c590041d080960b7564010e370e7800680e072800a208b34c00d208011690d2d30804e0452fc003a08002a504e2a08008082fa5b0000d0803408001070642a880a408026810249e080103e3280044a08018d100105c811a0800de5004f3881020800b573860048014,
  0x456a4000c08010fd0a8cdc802a08018d1061150806433c348001a09a8ac007c0801b65008a24809c0ed204007a0800137b84c50801c349818006e08278db000fc4823e1b2e8002280508500012082b54900027c80387d3b640018063d4c006008010f30144bc807e0a06d000ba080185500e16480300804c0700a7ec8010089ebf3000024801e0d0080001a3c76ac001608098150069608026654f14006618e2880046082241d0011dc800c02dc9c0056073f7800120800ce5033dcc801e328f880064d8f510000e01b05c0064897d2c00f608016e1067440800e080220f0287cc8160080015b8a927c80725bf500000c0800f0b006978817a2fb254065a3bb2c0005016ab60001e0821899000194800608002332f1278801e0244dc000c096933f00002c801e080177b1437b8808208006d30559d4801e6b38680060,
  0x801fd31331d08062c6f67400820e413800200c8a58004608391310001bc80840803a51006294806c042e9400082c647401da0593d804ea030bdc00620802acd00244080640805c5100e08880320803f0b008b4c801c035d9c002453610c0008080f0d9000d3c80460801025001ae880120810e4d0021848036084e58007e168834003208084250130d880e4080365900bec0807c080ee210032b8803e080010103661c81300800d55016f2c81380264e4005c08e6a31000034817e04b948000e0a243400161374000048080c1730010b080480224a0001a6aad740012084575b000058807210f86401b430567c005a4bf9780002024e14006428b48c000e080d51f000ce08024489568000a09ac2c0050b7136c00b4083f27500008c80ac05b25401ec9f099c0314080199900433c8016332d78000e,
  0x827c83000068800a0661ec001802b77c000c18cdec003e815d50002e44c27400180805fa1020a54802008d588d000074801c2858dc00080508fc0012080034700b2d880520822955000744808c08006a101219c80b80807edf00264c811408018df06183c8036234fa800080c4e08001608057ef000f6c801a0801949032d98802203039c001e083e5f10005b88042080014b08c76c801208011ef018a80800c08043f100070880180800c730c39a88056080102b55e75486040803c7101368c8044080405d003f8c801e05b34000700e98e0002608023bf0034dc80160407b8005c080023900f1f080a808006adcd9ba08064087d23900007880200803ff1000b78807621492c00028f292800ba0800d03055034802ab39de0018a080873500fe348006080006d0f8e80802c26d5f8002808138650018a8801445d510004008009a914c07080320ec6a4002e08001a50420308030,
  0x9d6a2c0046a3d6a0002c08078e501794880102f9f28001805b99800140a0506100001080280803235034d4080261bb9440078021bec00160801393000d08803808006d96c8908805a027644000a080177b25212080503fcd0000c008079b7002a80805808005db30c27080180802fdd00f4e080e408001c9019668801e08016d90169a48216027f30014401fcf801080800ae7004cc882e21d1294007a0802b4b001160815406dba80026682b9400161c8c00004202744400060f28b000743d76d8004e080189b005ca48004081066100060c80240800e4b126564809808002a11ba24c802233e62800080808d29002b588042080040f005054800c08002e38310bc801845c3140054090942d00001c80a0082b11100057c80500800fef01dd4c807c46f164001a080f863003da8801e080042d0800503005f45000cc2d724003c0800269006c3484e608000bf08001af01e101030c,
  0x1073d8007e0df6640082080004f08001bb0c7cc90012b715b4009e0804789017d68807808c708001c08006839df200807e080006b08a1bc80360811eab0015788054672330001408e4ad3000058803c47381000060805f990011b4801e081181b0036e881000800115012a0880da0395740460080199300f36c801a08029230363a0804010f560003802129000a2ccf1dc00b89927fc017c082155900050c80cc07057c004c08004b1013584803608141ad0001f8803e33eadc00dc0810fd9002b5c80200596cc001c6afcd4000c0360e4000208105f10004a08004854f28000e0800f67023c3c801208002f508003b3017099001e0802c6900a99c80040f588c02ea0b680002b208c8e4500008c82e608001751391d0800608006df02e26c805c0806343006bbc8058080008b0941ac8006029550000e3470e40006afad38009a0801615019efc803803850c00cc,
  0x26aa40017a0985495000014836608001cf01b08081ce1a99b4007e502ef8000a2338440056170648000a036f0c005008009a303395c802e080510b0031388026053e64000a080083300988880140b1910004c0800185298428801e112c4400ae20802000d808001af16ae50808a0800c7308df3c804801bc3c00d808222c100021c803e080045d528f20806a048ce40078080015d01bc84800c04068c000855958c004608004250055388246080041b00927c821c0800a3141f8d4804e1a32c800c80800e1d005018802a08001e7080055700a245002a080a72d0004f08024be6cd800246e7dc000120ba86c001c3b5f74005c0800a930036a4804c080275506cc54805608023ad001fe8820e2f0db402ca682488002c0803c1f0077e080900524c0000c08389ef000088801c08964490000308032080035919cdbc8024cba64400180ca4bc0006,
  0x1b6400042080110500ced48034125e440086083ead30000f880060801dc50680ec80306bac44049608000173d13d0803c080016f948b28815e281e54003a05962800681e08a8008a45a37c0058561684003e0800f530832b8810e0800133080015b00cfa500580801d99001554803608617b30000c080360a410ab00000c803c080028300e364802c38a59c001c080178d17a264809008000a708002a106f9cd003801b4540066080103d00f6d080300800239009dd0803c080c4f70002088040053f58012208bb56b00002c830c68039c02b664c7d0001e08006cd0077ac800c080f605000b7c8036081b34f000270801408004b1016f1880100800265166098803608020690126b480ce080007f024a40807c448938012c57009000260822f8b000524803a092c700098080574d003800808208016c30052a48002218648007c08002d704e6008002d3c37c000c08018c70de15480880800617004fbc804a,
  0x93a2ac00ac3716ac001e0836905000648819e5ef92c00f60803ee1000d80832608002332634dc83a6500c88004208001070337d48020047fec001e08010691d4218804c0801f8518ce10800608017b9005574804e0812d550003788050180fc800060346f40040080061f2ac53480ce080287500a420804c08feaa900001880561cf0ac001c02004c0014080eb39000b748016080010d03ac50808a05d5dc000e171220001c0802333002148802008008e90ea7d88030c19b9800f408009d90346e082240802d4906260880f65117b4029e01d55002d2080074f006914801c25464c002a08002830ca08080207e8d400066086191b0000c4803a080042700390080780848eed0000908008080020b06fe00804e1d87d4002e08031ff004ed880801dd8f8000a1967c400f208019990022308028070740003c080158f0029e8801a1deb7400280800577045dbc8002,
  0x66b82802440802aeb007d70815e03441401740801625002f2480ba36ea98000c080103f007780802e09d121d00000c80660800eb1015978802657ef9c00040800d3d2a72fc80da5bd29000b4060248004608000290f209480120685980006c15b940062b8f6a8002a08002f900b54c8010080014b00ede48012b84e50002a0800823002544800c0800c950a0f2c80e4100006d042dec806c135d14032a18d47000a4080c7ff0019d883a0545358003c08022210874b080860409e400902229a40034080f52100012c80c61e8550001a0804c73002b64804eb20d80004208096d10042ec80608d99d400064811b0002201a124001a02a14800cc0800a6f05c860802208011c500183c804208000e504b9a8801408018d70035f0801c028d2800741ff0d000100231f000425ad494003c08007132befe480020800b7b003650805a,
  0xc094980078096410100001880c60801639190adc8032080017b08004d500dd69005e080b141000204803c08009070b5d64801402b9f4002402d9740036084d7f70003388022085ef2100006c803c5f32d4001e5548500002080016108006a300c1fd0048080a80500221c8012080051b59cc4880181ae79800060805fcf000d848012080035f00a868800c0804603002300801e08127070007e48048080a93100c46480420801e8901753080fa08357fd00036c81c80804e3701113c8326080011b08001bb026021000c272fd8002402758000240800869002798806008022e100683880b8d68e28008c080277f026330803078793002822ee9d40022049518000208001f70081c480840938ea100002c801e2b3300000a020ebc009c08040a9009ce4801808014b12c24f480500398a4001008027b30941f4801e13912800360793bc0030080006108000832f8c450086122b70012c0802b27002f3880fa0805a0d001bcc8116,
  0x8092990019908010080014b04eab0804202232c001e080c1bd003c90800832804000a61005fc006001e57c00503a68ac001005bfa40014128b940036615a60000620e23401180801b6b0120fc801ed28b38002a385974005607d468004222cfe400040800ce5014e5c809608000ad021a5080541a9808000608061090139bc801e080018500a5c0801e087abf10000e480ce2a5f680360081c5df00024882fa6ead840048226054001c5b59b400123738a80020080048107afa8800a08015c503c56480a206d3b00024080017b10dc588014083bf11000040801008030b9002520803c080002908006c50a03c900e60800f5300638c802e0800059080085102b2010012186fcc000e0801fa503cc40801c0800013080014b0d5a99006808003711de62880941d61300020082966f000070804c08000a32993e8804a06f3d403dc0810f33000e7c81d40311640156,
  0x2afcc001208001253141d8800c03bd0000560804b4300cf7c801e125918001823a3b8001e08002ab61de3480340800fd9021a2c800e080384700387880162800003ce61fc801e08066470030c08032080fd6d0010f4807c49bd8c01a41bf54c006e08000e5053440871808001a501f590805c0800503089948802a080021d74027c800697ea28000401f3500062080059f00c44c805a08793c30001a880241f8610000a08024c51079dc804a0801cb50091b8801608000e511fe748042180ee8000c080794b000e40800608bc4400aa1806e00004081e5bd000fa8800214b9f400120800053080007f25531100660803c65000b6c802408018b9000c94801e18a420000408016e1050ce8808608061e100b45c804807c204002803a8cc000227d618001c0801b83001770800258380400c608006850209e080300800905004e4081c208009c7002b6c811a0953f8056e04bb7c003e,
  0x80003d072958826e08004bd0265d4803e08002392aa9a085ec3a4f28003802a4780064165f90000e0296140042041d100006054e0c000408023dd00552c8006080295d0485d08066080132d027dd480140381d4001e052160002808c86dd000030800c217a88007e01a3c4002a026e3800141924c0002401ac7800240800ceb46337080220800d034c001480ae20b83000327ff90c004c081136b0002ac80362000007d1ec68c002080064755763c80244690240082353b08004408047170389b081502daab00006081ff3900010480163e923800082b44b8000cd7e75000300802d430005f082ca080334100a28c804c08003df00be8c86720800071036f60801eb48afc002a085084b0000308062080115900123480040801f39048b4c801208021fb000f608080080c181000aa0800443606800081d277800340804efb029b208012,
  0xa3bfcc009c066264002609d4a150000108070081742f002a9080f82a6c2000dc080eeab0004f8800208821c001808001850109ac80180802be700770c80100803bff0004d4804808c2bc002a349500003c0800095080026b0613090122080013ddbab7c81960800e7100e50880504d6d58007e0385c40030080240b04141c804602253000120803f79003174802008004fd646f348468085cb4034202d2d8001074ad38004808000890d9728807e080167509d68c801a40d6f8000408009fd3df29080180492c00042080024b023b14807203cb58005a0800853045da4800c2ea844009cb422ec00a808007090035dc800c1bd3d4000e0bfe10000a08003fd575f64803c080022d03f74480240805a4d0043bc80180807e47016a04801a6d5038000a05b284000e0801bbf032ae8806008000e91ee3a8802a1d27ec0024080010164af2480a00807a05002d6c80aa,
  0x6273c009e07b088000606e314004e080020b09d9c0802a115aec001e080013304cf708058631b0000960803ec3005214801e0802773010ed88006084ea1300027c8042080058f03ade8818c080076d42423080307490d0005c0802443018f88804e08167f90002d482ca0aafa802d0020de80120080f0cb0002088034124320006037b7e00006080276d00144c801ea2445800b03d5068001e08002ab02132c801c080029300c66c80329e7b60000a4cdc9400360849745000060807e057e3400140dce1c0046090509700003080420804fd90391a48036080326f08ee00807a029aa402560810e1f004da08006043bb40050064264003a3df440003005316000b6080683b0005bc80b210001190d395081b066b01003aa16db0400e408003fb03aed480360802eb100ff0880160aac3bf00000c800e5285e000f03ba5000046,
  0x800bcb29c2b8802856a70801b20816dbd00043c808e05bc6800d2080002b72bc04800e026b18000602e84400360800ce50397c08018a2e510000672a07c00160805dc700061880080802033002a2880240800823003b8081080a9e50007008002e30656d08228375e4000a837ccb000de0807735000ffc8294080023b01434c805c0809f37002e34802408048f702669c801233ec38002e0ac68c00564c0ea0004e0830b0500005c800412ffcc00624d63180106187164007a05e748002e08011ef004e84803c080b82b00468c805051cee4000a08009e32035508026080076d0036bc800c085374f0002bc80ae191e90006c08d12800b4dd44700354522f58001008008ad009a3880c00825c9100067880380459c8031808301fd0002f880462441f400b614fa700034080003b08000672b65a9001208023c511f694800c3d96ec0024,
  0x245280054080016f011a9080120806b05003cb4800c080038b04404c80660811aaf000b58800e0800337a33714803c0b021c007826e334005e0e9718001e080723b010a4c8056080064707b6e08034080003b080006194333900da05a97c00543e72ec006a0802ab905e8788036080010d08679c8006051990001826f5e000f60803c3500126c80ec087b08300002c81c2048038013c0817a8b000d2080c87da19001f806632000963de69401b4090331300003c8048534cfc00380caa1c700000480520800685002e68802008148310011d8806c08533dd000050808e7e67d4003008001c100db248002349f3000a608017b319e15c8020043d8c001c080483100579c800c1b7434005a08000e3080025101c5c1028e06477c038401f164004e4ca700005c080b46b00761880244000002818620c082068ed4003207ae18001c0805a7f021d208054095307d0000188038,
  0x8049e101541880340829bdb0000908036080399b071a24801a08011d100b5f0837008006a100bcd08206be52fc01d205efe000660801a1705283c800c08037750005ac803208014210054b8801208000b51118a4803a08006b9067680802008003371c00c08096093f94014a08004271d1c80810e08009550968fc80520813099000840802408005db0518e880500800ce300198880160aa064003c066a4400660800e5900109880062c9ab400020804cfd00e12880040801d7b0007b0801208011c30028bc80920a71f8000c080094d18c8b080120845be900013480103d5b4c00188b425c01b07ad0b400320802681005c0882ac08000fb08004b1019ae1007265942c01aa3e3638000aa4079c000e08002d75cdda8807c080011b01c500801e56934c002a0802da1013d10801208093ef004f5c824e05c4100294082649700026880288851980006d6e0e4001a3620c800100800fef0be7588030,
  0x80035f10b984800c37c9a4002a0800f4713ad6081b820e79001ba0800e9501ebdc804208003710b4bb8806664bda4011601d74004001491c0000608017c9050c94804e0802f29003d08800c0802f830052808008a841900016080068302745c8054080637f0002f48012080022d0456a88006151adc004a924bf8007e080398300055c802a0755f8000a0800cb540a5ec804e056e08008c080015102b1c08016081f49300047480320804c0701c610805ac9d0c4012c0803f8b004a748352080119b0034808026080591b0003f4805e106b78004e0802821003ffc806202120801cc043380000665820c00aa0d802001a2d8b6f400260280f0006c0801d41008c68807208002ab055484801011496c00480cebbc002a0806467001350804209a744500000c80d26a1fe800a208034c9031704800e080fe7b000728800401bb400020080025904c9008084,
  0x395c8800320804633002c9c80280717b4002c0867f8d00003480783a749400300808465008d4c85102f941c000a080ac1b004f08800608117ef0005f480ea03ca380074081c24f000130806421d9680086080062f0030a4803c0825eeb0002d4803408000c5080010f0862a5003c08005fb024c0c804e026028002a42104400505469ec024c95d04c00160800c07553c5080440804c1b00a9b88004080b63300030080020463e4005e0815127000540803cc11b0800325c792c002808a19bf0000248054080cc9100015c8002523b98000408008f900efa0805ca5b1f8031682f71c015202c7c8024008009f700c818812c0802db504a20080542bf1f8002a045844001609c078000c08000e91065c0805608325c70001f4802208007ed0533708014bbc8c8003008079af00036880340280e0002426ab8800180803fad017b6880124edc8c009c,
  0x1f4e0800c808026d509047880ba371014016e08d1765000028802209864d500000c8006026d18007208c8bc00bc080217d00340c812c098174001c19baa4001e080015d011d00806c085d6890002b8802408024050ba120805a080980b00095480245ce20c0008080085d11560480c4080503f016adc82480769fc01da0801c090a064880160829ef30002dc800608059b10002d0802c08002bd00ec78803c40fa0000641a6cb800366c1374002462586c0012080293f0a5a2080240802e7f00310880248ffb50001ea1c0dc001a0800edb1857e080520808777000264800c080015d080029507baed001e6f6228006c0800c73012db0800c080149f005808804e4d33c4003014786400c025ec24003e172e80010806af30002e095c4c00300800a3905abac800c080a27d002964810404d11c004e0219c800e80a1b98005a082ce6f00042c8006,
  0x80f937004e2c828208002dd006838823808024fb001578803808006650764c8800654b62c000a08dc9210000788018080681100388880620802a5f00101c800c021b8c001e01c580001c942c18003233b05c002a0801387019270802e080029306d344806e06fce800f0d446f800dc080ff710003c0800e63625400040800a1f2e3e6c805a0800455079e1880860803401010e4480de0805227009f2081ea09cec4005407e54c00f608004070c4548804e0c6bdc009808013ed0618bc81de07bf30003c01a95802e41ab3d00052037a34004a04fa9800409ad8380014255f10006002a1d0002a5c4464003c02434c001629d558001208007eb32b7ac80020a43d63000010801c02ed8800961ce51c008036b4a401c22a4af8019e048b6c008e0801ab90376b080080801ead0256a0803a08000f1067d7c808a,
  0xbcb2e40060080337901d904809201bed800a6080089b818274810409140d700001481ae0800c25001e788066080949f000d1480560801ebb004190801008009550ae270801410005930032988042081a3f50005b4801c08002ef0156fc800e084636d000130804e0802f45003f3480180b65040288080043f212e8481aa08f680020a0802b6f010b448030325bdc0040842274006008006790131f4801e08113b70034b08006080028d01590c80aa6354d0004c0af488003c1748a0005008152210002808034ddcb98004208001670f6f3c80aa0807a7d0032c080f4038148001ac12584009a3a04100026080099b0334dc809a0f30f0001a07d3fc00462b4850003211e84c00a00801cb700425480e6080be7f00064081c0024fc002b80b7ff0005a082b4950000cc803008004930154a48012080690d00ab18800245ca34000a08004eb0c0f0080140800e17004d488006,
  0x801343012fbc80b21e5dc0000e080170f03cd3c8004080017f9e10b4801a08008050031188006145eec0028653574001217320800861734ec001208011c50408f8803a081a53f000864804a0800949003910805a04fb2c00c6080386f04e4d0801c24eb3801a00247d8038418d9100030080023921347082e201c62400525f0ef800480d5168005a08001eb00750c807e427188001e0800239534b3480b634c7c0000a68481c00320800e7500d378805a036b2c0010081f59d00009c8002080130d001810802808004251c6920800c19ccf800d41d0aa00012080580d00c59c801c82259400080f967c00221309b0002a02756400420aaa780012080365900a914802a0800b89002b20801e080025f00e5748078026b74003c063eac000c2476d400140801a690335b4804c080d1170002dc80680801583002c8c80dc,
  0x80010d0f3d8080380831f370000b0818008001df07d110805e0801b9d0d095c80060d4e38001a0803feb0119248030107cec006608006ad3ad4b8805e1c4f64001e080109d018d5080020800e2712e51c8076080003504f800803e08000a7033dc480460800977043d2880540808c3b009b10804e14fcac00306d44e4003c1accdc00504ff204011208001990313688060080028d00598880c60823dcb000b948132080c325000468803236f47c002408021c700085c800a080e837000168826408000292fd12084a4080032b05c0588012397194003c08016cf0707f480320808f59001528810e587e54001608003d100c3f0808c333cb8001876a1e800060803e050020e4802a080b3450099288030ad5958000c083a50002e09459c000e0800493004f288006299edc003c05935400100800a670372cc801a033fe000400800047246ba08062080696b000c648024cfda440018,
  0x50dbc00f60a6d38000a08451c01b0cc01bc003208003c700899080100803623000930801e081c40f001d7c80540802acd0041ac802a0800fa100c8e88026080b9030002fc802e080003535bad0802a0800e9b011a6c806e080001d3fa480809065fda00024453c8800124b2b9c014e08001371c336880800801eef0146188154080394d0040b081080514e0018208023e30157ac817e0808eab0004e08008a86a10001c099ddd700001880b00c53d80088080129713c068800e080089f0061ac8018080521f0009dc800a080036d0eee18807808000ef0e5f98800c08009f524018080c2439a3c003a08004c70781f880320861e8500002c82040802395014234804c06459c001408141f50004cc80c4080064913a66480f20813069002650815608024fb03b4c481c8080010d0a846c800401e48c0006793ce000901c2a8000084da9500082087b8f5000114801e0828529000510800605f1e400d2,
  0x47f4a800420800223055674803608103e1000af88020047d88001c08007bb07f650800c0800683004218801208027ef006dd4800e0800e2f0261c8802e041cc4006869c31c002808817b70000e4801e0800287679200800804d8f000120b6ffc000a140388001a02172401bc28d77c06100803ebf03ed3c802a0800a9300316880062a9abc00060a788000180805ed901c47080240804be30008888006080026500729c8018721e3c0270080075100996c802c321044005a024a6000300800493a01180803a23979c0006080127d0d0e0080560911aff0000148036080031d004d98800609fe97d000014800497758c0044080076d04ae3c803c041e6400100800f31020cf4803e080fca70002f88072080334700089c812c0800fef0022fc809406738c00d40805597002d2c83789c1ce40094080033500dd7c80bc030a7c00040e583c001e08097eb00400880f2,
  0x805d6d005b2c81bc1dfe8c0096087c1cb00006080362038bc00360804de1003b28801a08059b1000c7c80040800d1f398934802608000e31de0c080780a7b7000166a074c000808006073f594480b408012cd000c448018080795d008b3c807e080017b080019100c08100520807b1700291c8350249d0c00c05840cc02220a3a33b000008807c233b800030080003d6550e081880824a9900011080ac4c1b3800181546c800b6081a98f00017c801c31fb24002a08009430130b0801408034130103d8805a12979c001805ab140012080329901a020801611586c00360771a800680803cc70011d8801c08099850003c08018360990005a0802ba505d2c4802408029e300ff3c806211507000060edaac01f0d6c89c03860800b57002d6880de0498c401f008001fd01cc1480b60804c2d001930815c454b38000a41dcb4001208024df000f60800e08b6a1900003480a6,
  0x54f8000360800dff145f9c80c60823833000668801808004b120e0d8801e080fd970018dc801e0801a7d028520805a521dec021608000b340300082b62d64a4001a1971a000100800ffd1dcdc080600800871373980803e082c2390000ac8010086acfd00009c805acb53b0007825d94000380809f0500a210807859bba00078b829700018080683f0005c08072080207d001e04801c05508c005a0800bcf4bd110805c1cd188003a44c8d4003c080042502c4fc805a080268f042798805c080152500286081ce08011a711b7bc80400ada54003c02cb7400200816fa90008fc80285cbc8c000e5f45e0000a08096cb000984806e02e970006408631e50000a8809e080307905bd5c8358082dff1000114811408009ef048924801a0800d8704a1a08034084a645000108803008003b300886880265606b40040080bc830002c4803e04b77000100802395003b10802a0a212c006c,
  0xd53f800dc6026a000ba08176030002048336080001108000431c32c1003e06988c002474957c00280805c7d000e34808c1303b4008e0814dc700034881ce01c86c00481019ac00445a0ca4002a080422f0116b080600870367000050807801c0c0004e08054370017bc800c01e17c00040645fc000808154ed00056c8076080134f09d78880780b77c8002c0801b65016cc0804e027b7400a094c8240188048a4c0010029bbc003c080044f02aabc80269343d000fa085b63100006c816e080004908000bf2fe02103d20802581020de48006080c7570001b0801408042b5003538804008035a1006e58803008004a308007f70046c9000e02f914006c8fc8e400600806faf012e3c80542a339400c0894ed4002e0806a8d001590800e0803f59000acc80785a84ac00060801247003188807009ec42500001880d8083372b0001088050080294700fea880540cb6c00060,
  0x800af1004ac4803247790800120801ec700079c807228dea0024c1e6ba802580805a7f00ba688058080a40f007ea8805408074b7001500802a094a9400140b8d24006a9538500018080d943005580800659577c000864565c000a08a4e79000030803ca61388001e08068b10009cc801a084dd790000b880300e4628007804c418000a14f1b4004407ea04026210f9c8009ea666f401420800851d1b0c88528082c0110007f8800872c4180054080068502b1f0802e0802c9f003b34801408450c0004086342100005480142599ac003008141ad0023b480400800e1700237c8086080511100a330807c028cc800140800d0f2e22b08042b54d64000c9877cc00221181d000440816b490002c880a808027d1062a98809a190c1400c80804165000c7480220808ba9000ab0800608020b9003d148050486bd40154147dd40062,
  0x5dda60007609cf540012c558300042080202702fbbc80120805539006cd880080c71c800222d4e6c0018080c56b000abc8020086c9a900006480520800d81019980801a084ff43000034800408a15d500008480420b6040016e0800cb91f88348042025da000024820fc002e080006d0800071066f010018068670005c4d4cb80058048228000210c3dc00360800a850099088168080089f00c02882463309640076625f5000980800c310c6e8080b2044ed400d410474400f0060acc018491d3c4004a0a09101000008800c081c4950003e0808262c40c002404d6ac00120802fd10759308068080fc9500016080a008b6e0003812a19000040838c8f000108808a1ca4e4000203001000a0080146f0010508024080016700c40880425419140026049118001e065e0400640800aed0d8ad4837a73f180003a,
  0x154e9c0002032f60008a08006650030d480941a8014004a16b230000a02a75c005a08001071187e8803808007610aa0a8801608001d305d174800e080042506c47080a80f8a8002ec080bfcf002b98836e08050b7001c1c80220800b15004ed88012080043f18a9d48012195e400002080520901057c80366d6930001214f35400c07c03f400460800dd35ce9208072d9db5c0174084371b00012c804803b46c005c03514400040807973000324800208000df093580801c12c4f8000c08001eb022fb0800e0800d2b02c494804c29a6e4011a7f8e2800e60ebf6c001208002e70ff75880280800d8b03b178800c77f190000803f3e0001c2a232800600803cb5011388805008006c508880881da2b221400d808057010024bc854002306c006a73ca1000180496e0003e08028df00dc3c80640dfd7c00181164840026,
  0x9aa91f000010801c213dc8003238623c001c086fbef00003c8012346668004293702c001e080d94f00505880080808e7f00b758800626b60c00160800aed0593d080e40733f800a2080094915d344802c08022f70044e4801208003050140a8802e0802635007c5c80421479a8000e0811221000fbc8042080152b0cd3b88330b03f380048049648002a08237730001b481e00802c17030e2c82b257d8e0015408006530268c880241a4ff0000c0802e6f0011e8801a030c2c001e530c9800520801b3b006aa4802c05d334001c03b964001a080091d006ac0804608027c1004e6c806650f2f80018080050b2df88880680819e770007d8803408005575de5808002ad791c0010080856d00cfcc8068080219708b06c810087b1cc010e08003d7c6e31081d6080004908000b303ffdd00340809521000a1480c80800305218504802a0607b80058080007f07f968806e08004fd00530c8064,
  0x808fe10029708030080008b08002ab030571006e080e17f000974807235f7b00040081f0b5000510832aa259dc00322c633800040800cb900201080320806f530036448070080d687002304815e909d700022a1682c00380420ec0010279da4006e8002a000e4265bb801500800083080035b03e4e9025282d3b4000c08017b900dbec800408005a7015c24804a08078dd000260801008190000063a60ec00141000035ae1d848034081a5330000fc80421b216000ba0ab774017c08003730057ac80940800295496adc817008435cd0003d480900894dc00222ef3680032608d2c002a08022630153b0800c08014e7017678803a080ebc005a08000531ce0308090491d90001e0800a7f085e3c80900daa3c00ce080029505bac880c60801025013cc4805a1189280010021768010e1f2b9402480807fcd00db44812a08041cb026a48827e0803be301b1b48006,
  0x808ad7001770802c08088190014988060080336b049ef88052080a2c500177c803c08063430002c48098bd717400285714dc001205c17800b402eb90000808056f3017b6080ae08027e3000f7482ee5bcad8001c0808413001890800602b2fc000601ebe8004a0848197000214800c484dec004003fd8c0012418ab8001219d55c00143161cc0040069c2401aa17b7b8044c6c11500028099fc0008a080244304614c8068063dc4001010a6640006080e4550005708030072090003808c739300002080783c6cd000220800679cb508c803c080d51300087c82ea080970f0042a0800408004452b0f0880b608007db01ef94801208231cd0004e8803093f96800182fd2680036080d397001514800607574000400da1c0002c080051500bd68804c059bb0001a080078b13787c80ee03f9c0015604a0640012,
  0x8005655044b080140800e710071a8800c080243d00f730803c080867d003ae8806403363000a8080031300e34080cc326e6800a80800679008d18824e080009d08000b5024a5501e405f7fc026a2a1c20000603cfcc001a091d03d0000208012a426fc004e080021d1f64e0805808018c1001ad080180800139088d4080421e83c4000e080028d38aa608006087ebc000a08027d100570080f0046b6000560ae8a40040080113900462c803e080062f033ab88036453f64001c0803af30043ec810a0461c000060802cad0016cc80400801cb70cacd4800eaf2338001e15221c0042086bf2d0000588028055cc801380804e9b00241880d473bd7000be0679a4010208002d7005cd0815e1d045c00120802a9700125084ba0822c850001148032080189d077e78803c0619c0001804283000063eeef40052231720000e77814400100804f75003804805a,
  0x131844003207a060004c08ee12f0000488020088886d000118807031c3c8006c08000e30202b0801403752800f00a2c88006c08001e76d765080d808009e392f0c0822c080bea9003b88814a0800b2301889480a203dad00024080bc45007d888054ba58e0002403db48000655f2cc003834ccf400d234f558002a0806d9901774c800c080031d07b004804008014cb0021e480140800a7f29aa64804c39b25c03380804aed0009f48006080112705303080367809a4000c0800e59035ee48004060ce4005a081028f0008d080740d9468037c2cc670016a080060d003b14808808220850003848084080025f00a824802a0808bdb000270806e080443f0038bc80cc5367c40016301470004a01c004005817a6cc00120800e1d1731a8803c080002f080006d0f825100120d6b8400b608002ef0c83208040527be000680801aab001430808e08007510989f48012,
  0x8c040d0000a0804008012af339ea0804e0834af900077480921ebde0058c0476b8001e0254c40032617d68007c08018d9005c708030080002f080003b0df6b1021208000bf01bcec8066111320007064a10000060804bb3000564803c55a9c4000c080017b2f184c800205f920002e12618c000c082c395000c84804e08023f30022b08030a33170001a080006d0b91bc8012081b3ad000748806608006f73e8c4c808808051170016bc803202c3a8014808000ad0800137091cc9003808002f500d748800608010b100251c80280f495c002021f42401063db0f000180803f3b007980808608000d331c09c80de0f8dc800d2080e48f0019fc838208002e308005290074d101fa04f32400100824ab500009c8060315894002a4a52d80066080019900cf84803208099fb00081880423f34dc00960803b7b000ed8804e083021b00013481240813f0d0023dc8104080026905ccec80124ba918009a,
  0x80bbc9009d3c80282b476c003c080013701413c8108080015100caa4810e080023b0190808002323e34004c0805597029ff480185fc3f4012644797801043ea7a0011408001b1409118803ac01a1c00600801c8100d0ec80180b397c00424967d000247f6f68001e08073ab016ee4800608004434572c080500800f31022ba0807c1a833806483321180006761d84005c0800ae72a1ffc801601ab6800063ac31400560b46d0001c2484a800800802467000e38802a089884002a53f0b000060800cb5002404803003548c005a03013000403e61900134080075702d1b880d00618d8007a9698bc0040378bf4001208004cd0056708038080045d0063e0805403aaf80060224768001e06bb7c00360800a9f9f59f0802e0802605084324810e9fdf380050c3bfc8000633dc4c0006,
  0x248f0002804ee40002418fd98001a11d7fc000608007c300525880dc080027701ab8080c80809557009650803c097b080552080388f00328481980950de500001480e407b56c0046a24a1000484fa4c0000c080135d00bc2880a20800c41002a9c802401dc040008109d3c00a00523ec00540804d6b005cf4803c28c77c000c08733870000fc80141f15c4002e0801c330031b08068080603700af40800493aab8000c0824bf5000960800c05cd48001a04b844000c0801a03032ce4805201f6c80080082d45500066884e00803d43007ce881800dd00801e60899e4000a3b0478000608045ad02379c807808016a909eeec805a04c3c800300800b890015d8803008005ab6112c8801206537c001401f54c0010080594b0030e480140805315016c34809424fe0400060803c6b0018c080981067b000400818c2b000090800e,
  0x800d8700c36c805a0802947034638816e080ad450001bc8428080033703d2ec8028030fb403f00c59f4008c0800f170f72c48028080076da6359c80300817140014081afdd000d948010078324000e0805b0f0058d08054080c4d30085a8800c0802a01006170801e0700c40012080db550074b0801e080f14003027ee940030081af8d000f948018067fb400b2080010f0450608066080050b08547c80e602121800340817b91000360806008005fb0041a0800e081f8ad000214807e0800b652d2a08808e0802665012bf4800c08e584005618e40801bc080bb910002f081d2080058104ad6c82c01ba8740280284b5c00e40800233808b9c802a46cd1000ba084a52d00021c8002719228001633b3f400380803d7b0388c480160886927000150802608184150001cc801e11b4a800ac080095501c710800c06c91800260c1dfd3000004801c282a4400e604ea48000c,
  0xc709fc002a08296c30000e08012093d749000014802a08d48800280804a0f0012d880ba08080db000edc84520b42c000a008001cf790c80800608affc003e0805f35005c98802a0800f250011148180080141b000c7c80b4080170902bf9c8022080aa3b002ef880b006d168002e73857c001a090e0f70000288058080160f0013c880421ca85c005462c1fc0098080098f00592480307a0464005e0800c891a83e08078080340101af7080060800377060e7c804a81f590002833870000c0080a309008880808a0806f17000264842e440590026e0812ea5000144809c080138703000c8044081723d0003dc803c06657400340802519047bbc8014723ecc001e080244d04dad081ba08011e712bbbc8062080004f27cab88004088c4410000308008050620002487911800248cb6f000600805e9f004ab08070080077312b9d08030058a70000808003473b9bc080109386a0008a,
  0x2f53a800d62b2e6400060801bd1098100800ea0b67c00460808425002208801e08012d1000d7480420e5ea8005008138b3000ec8804008b008003c15d800002c080153d00104880de0829e3300007481360800f0702598080a40800eb700c2c8839a0800265498a2c80f00800bdd02a4a4800808110410054948042080135d0064108058080a5fb00cea0809608063d9017f04802015ba14000a0284a0004e75f8f40014080033b00f184804608003b911e9b08008371900003c08006f708007ed0033b90016046d7c001457aa9c00ee089653300007880de550a9400d4080122907d194801c2f1ccc005a080080f176ef880500803a6d000b088024374e600018080024108002d7025eb10006084fc7500004c800a08001f300a4d08038080076100466080585bf530008c08002e70230d8801c1b26a001040800a810084f8801208010693106e4809aaecf00017a080f7630032dc80440c91640048,
  0x83577100011480328501c0000408011830454088024080031d0060f080541195f8000c028830000608035ef0012fc806203b5a000167586f40030080c02f003d14801e08000bf169878800664437c000803feb40034083787d00024c802c080010d908f8c802e082b46900006080bc05ff3800160800cbb00521480e00c6f7c007c0800a7506501c800208520ed0000808022c3d83c003809888400640800d3f6dacac80149a38d4000a0800d4f391f08802c0800bcb105550820403f4b8016e0804109003e6c804008003770800425006a75000e041cb00022080a351003dec804208003fb004638800c5f8110007808001cd4d7ba080780801bbf04e570805a06f1bc00180807d8f0008c4801e0a92f0000620c6dc00a80800a6f06c06c809c129bc400fe049b800180082503900008081480800af3004fb080681e8ba00036080299b0851cc801008556c006e,
  0x16b848001608072a30014dc81ac08009f705116480362ea7c8000aa5b724002a080085f365d608008082df9d0000b080280830bc500018080e60800d0f009184803c080015bad2454802861c32c0002031f1800040800d8500b3a0802a08008bf0572c4806e0800c11002cb0813e0e491400ac03c2940086084cdb70000d084985280a0004e030e8400162954280140071b8800cc08005fb0050c0800a52995c003613d640000c06ec580012081bee700116480f2080560b002da0803a299cdc000c1df664008a0805387001980802a42e6040012080269b08f088800c081cb490000f08026211424002a0800409008e30801c67b5e80056cd5094001208024cd00f8f88016023364006c02064c00ce3d6cb800be0800977005c3480ae08002ab0094b0837a08013690012ec83b4080247d001694801c080015db0277c82ea03d5880022,
  0x1b500000608032d100053c80ae03e81801e408098b10002708092080033b00a45c800602eae0002a0839d4300004480420800b1503c3388010080157f02f208809c080856f000ff0802a5acaec002008007c900259c805ead0d6000b608236230003ac808208006fb4119f0808c0800259080041b00a0290018080124702c668800a080427d00041480da3858a000601bdc60010808618df0000d080f004325000285300a000120800c41002bd4804a080107b003718803c0802ce3000a10802e081834100056481860b93e80062080130700362c8010307b0c000821e8ac0016080021d00ed78803c2e21500030080356f046a70811408259490001c88554931e40001008721ab000060801828b4b00066083304300015c800e080003b09f9b88004080e287000600803c0803d7b006d98800c08000dfcec0108008158720006624e0740040327714001e582be800201128080030,
  0x81e8b9001004800c487d8c002e08002a5005f70800c04cab80008080ac4f0003f8807e1e60dc007e5c84b000b80415200006747e94004e083e75f000408803e08023ef003c64801c080fe5f00032480c0057e040054a0e924003855c01c0012080ceb700012880642625c0003e065d4c00b4081d27b000104803a0ee6f80032917144015a08001d301ad90805408016e500148881443362a0012c09a7880020080862f0055188046080431f0265ec805408004eb60f6fc8090034764000c11becc009e080901700be608016d6a81400060ca3c8008c05d070001608007b509435c812c080609d01329c8032081c70b000ab880060828c13000404804209c9c310000088046642aec005005cfec0072089e11d00003880d8171ae8005405e2b0000c08003a112b1c8802a70d234006008005fb8da244803608138eb0002d8800c,
  0x8006df002d00801ed3898400440829123000784813c15d5b4000e08018df005b88807c090607f000030810e0800aa9c4d67c8026c1829800461d3814009e08215cb000380802a8778140012082ee2f0001788024120740002408061c7000a78805208186cb00036c801e08083e900f6a8801a08040db002c6c801e05fc380084080044f01cde0822e0de5b401622ac400001c1550b8017a0800bb71fc29c811002312c01180812f4018608005f3014a78800c07f1a000320390a4000a0805bc900eb68807e0e825400380820c53000b84803c08a15a50000948004080a943005ed48018080518902bcbc805a08d975d000048804244b17c004a549d00002ab9a1c4019619de80026a0800e7d01aebc801a080906d000b388012080ea1100014c800a03b7c000440809b6300c5f8802a0952ac01cc064ddc00143aa86400420803d3700f26082be,
  0x1432f40012080a6c10091f0801c39e2680072080082100423c800c080279b0037bc804e085d2530002408024080dfc70003a8803608007373ef0f4803057fd140054bec704003813c48c004008001b72f472c8054afd4b4002a080018d00aa28820a08003770ba99c808408013071ae4ac80e00801675000cf4801846475c0034193c2c003c080085300284480fe01aff001e40802a8b00826881380a14180036628b3c004a35cff80052031f8c0018080038f00bebc803808011c30072a4802e0826753000ac8805c6fbb60003c48071801380ac01e5000008803008cfedd000088814808a9a8002608116dd000344802a08000ef040e98800c11c5d0007e08002ef032b1c80646aa4240072083cd810001f8807e08000c508000ef0c0625001e080065508006fd004c51019466810800280805c29003af8804801bc480014080232f052480811273c14c006008002e700690c834e,
  0x8004b10036c080562f1c04016e080036d046e88801c080013905b200800c03c16800a80800e1d007818813a08009070b3bf481140bfc8c044e080016100e6a081e2046684006a0802b6d014fe8800c75e8b0001e0800ac100eb8c800208001390b2330804c53fd7800360212f400061ffe60000e0bd0f4001208058a3000460800c0809025003ff880103239e800180b7dc80024080010d1e66f0800208003f10800409009615007c0738e40030179ba4002408451ab00006c80d80800e21028af4801213bdc8003c0800107013980803e419f6c0024c4f84c0028080065b09450c808c13ef5c00660a85d802b80801d21005b48847a080081508bf04805a0a0860d0000108018118940005e891dec00240807fc300d95c80323818480090080019101da6880c40800d5507cd70801838ee00002003274000600800607c9b30080643cb1a80002,
  0x823b1b00033c8024062c3400a4080010701b41c805e08022030609d8801e0806c7700da6480420800151018288801e080aee90004d4815008001a510521c812621eaf00176080157d0f48c480a608b2af5000018814a081317100027c801a080114700aab080182e6cc0001008003e55330a08026029654002e0800049080016704c6990014405d10005ac8dd84000489d1ec003c0800239017ae480a80800dcd59c87482ac08019fd05682c818e0800db704aa68803c0800047a5c820801c0800f0736cb5880a40802063005ba0804e080959b00196c80fc03da84040c08001fdcedd44800e026b2800181aa778000608003472d4c948012361ee8008202490c001e0802db3026478804e08000c108000df01e6cd007808026c300a08c8050080008b05d8cc80b8367764001208015bb0012d8800808450cb00011880180820ba50000f880100800101014988802a01c22400480800f5b1e9c9c816e08002e3437da8800c080037110db808060,
  0x822ac300007880980c69c8003ccde9a0001609a17c0036a6a35800960800e8712dd94807a037118009a080038f004aac802c08030e501e7c4801e084e643000160807c088ea8004e0bc03400200b9b72f00000480520800fe92210e8800e0803bc304903c805a4332980018080c2cf000bc8803c080096b029e10802e07e09c00421285b0007e08003d7072b64806e081014b00219880dc080004703e58082b228cb8402de028b20034e08dd31700001480c0088f50900004480104af3c4003c080178d00420c800c44f0ac000e080013908ad28803c08003b9093200808a0801cf900082c803009b4df30000148004080025700636c802608250370000e8801c08000171af4008030081331f000ba08018089c8bd00003080062965ec000c080025f005fdc803201c40800340800a93065e808038096fd0010808009d902b00081980809085008890820a08019ab019a74803a2785f80012,
  0x8794e70001a480260800a975ab650800608009c748ecec801008aa6a50000b480ae0801aff091d2880ae6f25bc030608013d90015c08020081eb5f00010080300800071080017b354461000c2ba82800220800b5703ae24801a08099d7000a7080185a66e00006080013915ccbc80040800b6500390c80060800f534902c0801a080cca700071c803aa8a0680078080038f0041e8844408000a704f1a080180800185016950811c8f8ca8008e2bd9640008a7447c002426c68c005808019330050c4800209a0f0004e5ee8e4000a080048109bca08066080009d14da44801446a6d4005e02f61003c20804cf3000514800c03018400060800be1001a98801e12d3dc002408003e5016f7c809a08016930032108074448958001cbfba10002a0811b670004bc806c080e3770011c48014080013324a3648460095719f00000c80020c6268002e294b04000e04a0e000420800c9d0029cc800a,
  0x18c5100042299ea40350080539500bfec82c44bff1401fc029e4400600823cf900075c8012081a9c900013880060800095018b94804a083235300035880240897a00006080025f00b5b4809405b9a4002a08025b1000af88056080017b00f49c8036080049d511e8080400800335c6db008032080bd0d00513480640800d81002514801e0b9238004a080621d0014d480a00a5a74009e5dc3980028023e3800bc091b013000040821408050d502d25880bc14f8a000d8081dda70000b082620802b99005f4c8008153ff401aa08253c70009b88028862c380050080139332a5a88006035eb400829b185800e405cb8000120801b73000dd48012019e180092080170902162c802e0801d751193888152081548d0006dc8010080124714c0ac802641a008017a080018d015ff482ee0800509207f8881241548f0002a0800dc70029648032080fe93000238801c0802e370388e08012,
  0x2d7f4000408007ed15ac44800c08001fd0d2654801e0802b310013b08020081c4fb0002508052b8b69c002417ad2c00144f36fc000a66a3c800840800161080022d04992100080801d7b012250805831fda0007e05e2fc0038de191c00669a3658000624f3dc003c0785a4004603ebc8003683925c003e6c32300040080a17d0081f0805a10031401da4bfb58008c080055701007080840801eef02475880dc08011c500969080d80800139152ac0804e09e1fc003208006d33eadc0807254a2ac007068d20401460db79001060805261007254822e0801e0b021d688014082fc4b0000a0803601f72c001808000d308002d701150d008408006538f4fbc803c08479c001804264c00220800c0b019290803e08065b9000244801c080028368ff64801e0809e870061e0805404e9d8003208012cd051ab4809615fde8003c88cf300010,
  0x10c188000e086d54900010c800608001b7c940a0801603aa64003e0883280006081136b0003ac800a080017f08002cf0110590044080458f0047b0805a0803745023b94803408003cb14d264806c01c2fc00063b2f50000e0803a1303e82480de4b1018010e0800d810116d480226bc838001808024af000d68807e080ae9d0026dc803808000bf080028302298500400801b5901b36c80ae080bbed0022e0802a080062b0466a4802a08001bb231af886b40806a930003f080a4080094f05a2c880060815edb00056c8034081a16d000294800802ce940024d04bb4001c080b11f0069fc802608012710020a880120801d5d038ccc8004080096b256ac48032080004303cf58802e0800bfb01196480a40800a9700cefc80066b30680088c520f8003013e0d80038a645880042b1fd9c00460802db5066df8804403d9400028164d90008095f4700090023b1000ea19bbfc0114c5ea440834,
  0x800751105c3c80681113740034441114001201d658002408000bf02d0608086080cc19002704805401b16c03b203a5d80056087b1400040809640032190ab000c0c12370005e08153b9000a448038080089b00463c8076050e68008401db50002607468c0018084449b00037c802a02b100000a1dc10c0024acd604001237db80004808126490033908062200000d2ade8c8234080933d00020c8136080035f079bd8812008008a5018fd880440805a950002908040087bab7000030838496190800020502cc00460a7fb8003846a6680096080195b25f79c803608001c90172d0807ec2da6c00840823b8d0003f4800603b8a0002408e2b8004c54d080003c08047710016f8800208000b30601dc808808986c900006c8048043fbc01ce35c23804d008015cd010cd8805e62562c0122080314b006e988070,
  0x8254f300007c800495b674002406af740068157f1c000ac8c29800b4081b9dd0006f0803e01abac0006080040f0a9f88806408004fd02bf20806207793c004809212a7000014803c11fa94004656ba58002a3420e40032a2a9f0003008071330090108048036b2000160805df1000b4c8042080016700c030830203c24403349acc5c000e198b68002e080032b017124808c080113903a69c803408171bb001884808408d074d00006c801e08001f701afe8802cb3d910022c08110810010988026b4c37c004c7be604000204c9f0007008b27ed000030803254fbe4004608000ad08003b309ab6100140801471003038801c080138b01fa408032070f6c0034dbb25c00020fd55000a80800e75006560812401e67800500429080076246fb400920801d89000a18822202f78c016631456800060800fa30013448024,
  0x47ad10000c7f8cc8000c5ee8800018080156b0053f08054080e0e3007b38804e08229c900076c800a0800071080e08800c027360008a08068d10017348098147574001c0801c13005c1c80120800047080006704bcc1000208008bf001f548012d62a58000c08003ad02f300803408010e7000f1880120800a3901a16c834808005775dc5dc826408001c152c74c820608003130322d0805e1f3b0c007e0800359391098802c067100001c160e7800080b6cd8002a4c43e4002e0ec6b8001414c1a0000c08006230067e880040800d0f3b3dc0801a0800a85019b7c805871940c012c0a443c004a08002939eaef0807e080dc7500037c801802712400a214b880000602860400d60804ac300103880501cc2380198515078038a08206950004f4808801d52c018608fe14d000048801a08087c50130c4801608002a53144d8802476f320004808022ed032af08062,
  0x800a6f02f3a480460807f5b009408800e08005b3d8d0f4804c08045af00e19c8054037fa400626137f80012079cf40036a98b1800240545e0000c0ca19800180800751002db8801c080020b28b2a080b408b3a4100004880a80801d3f083fb88156035ed406c2273578002834576800080818c65000848801c080ca750043e0803204dd9400060a50b7d000010804e561494001e08121570030588030080154902a7d880340426f0012208378ef0003dc806a0de1f8000e5319a4001608189bf0001508012452a2400020803983028aa880280806280038080689f001ec880161bc474003008008dd03d19480021d21480088133428003208007f7026914803c086e3530000c48082049ed801fa0865a4d00002c849c080c367001a34818203c578003a06bc3400fc157c8c00d208004cd0043f8800cbc2830004207e0fc003e,
  0x8002b301490080180311b0001298f92c003a08001c9112d28803276fa24004c081b33100087c804e2356200102080eea3000a1480020e9fd8000c08078e5000880800a04da0c005aa600f8003203b1f4003c0220b406b4699d1c010208016390bf9b0805e08003e5009e948014080095913903c8016080cd57000120800e080e3ff007394808208002a1085740809808023dd10171080a88ee440000408046e5021c4880302e91b8003008185ef002118800e0767e4002802c274007a0447f800a00804df900be68801e080ac1b0080dc80060800593052cb080320800be102ad6481300809c97004e6c818608345a70000c08006080160700288c803045e004000e080dd15001c78803c0ac0c0002e0cb874049228fbc0032c12cc080030032498004c334710002c08647b90000888004459e100008037f0000220922af7000024802c,
  0x3e76d8013831ab6800300801ba70113b880148ca440001c0805e73001248802008063c100069880a008001af00d4288006080363100222c800e080085d0168208030080013929a400800a08b05f10000b4803e082b171000470813808078fb00ad00801219e7fc00dc0801b2f00096c8026288d18002245156c013e03b5980362080028d147fa4829808000e501e63c80080804b5900baa480ee046638000c08010790010e0802008e5a0007008009491a55008108088362f000030803608002bd0edeac809278e360001801ff1000600707f0004c080496d000e28803c0800bcf006f608032080014b033124801e0322c0001e08095e3001ec480a001d8ec004a0800d2d01caf0802218851403c6080076100756080b6469de4000a0800329080032b019e610086cd2ca4001008001eb07137c80d20800a7b20eb30800e08007375e994c8076c514c802c4080040f005a00804430ef38003c,
  0x8006ad008670807e01ee94014a08c9a0000e0803fe901329481a23ac50002d204ad0400460804255002bb080060800c41037fd480480809fe5005a3c8050401474001e080009737bec880040800c6d1857f080500820ed30004f08060080317f000eb080180801ab9009440806a08001010800829015d75004a08003f500cb188094080896300039080983b860000420811fab00256c81680e796400a81057e40150088ba930000348024339b2c007201ac900028080064d011040803008011e716362080480800c5b0012f0800601e03c006683044801021c0764005a08007b50021c081026b6ae4000c0824a4300021c800e0747380064985d4001f43799d8047e133dac00260800df300df3080120a15ab9000014800c0808be1001d6c800a13824000024576cc009008095cf00106c804211904801a802ba8800aa0e5354005a080011909e2c08004,
  0x801dd7078fc481180a2624028e4e8eb0002a01b2f4002c0823a1d0009bc801e035eb80016086125300003c80301e761400b008068450095cc801e0933b97000040801c0812497003018800c084fbe900021080420ef9ac00140822e17000dfc8064080013d08001611c659d000e08007d3740960801c08658870000a880fc2eb0f0005601fe64004e080653901e8d881c83c36c8023e0800727018c3c808c04b40401fe080067f0050a8802e0802777002514801a01b05800d00800f6713da18802c080019910b7c081b008587e900016080d804b050000a0dd0f40002080019132a0b880600805f6502282880fa0600fc001808071d1013f148012080e80f001ef080840c9288002a72671400180807a59002394805c08007bb01a2ac803608015c5002ce0804630ae540086080033b0084688048080e94b00011880d20378ac00b2486a50032015dc300006085c0410000d4803a,
  0x508d440294644d0400de070148000cd95d300088082702b00060080721350fc005a08001a504dd4880022708740004080075513bda480066168f00042c8742c00660804e19009f00804e433794003008012fd001ac4800c18450c000c161a9c0002080033b13acf0807c0b7be8003204a9140006049c1800f00800dc9578428801c089130006c0804603010428805a10001cf0543e48374080b11d0040e480d20802b4b04d8a8832e5651ac003c0800955003024801e0800d0f08aa388048d024380002080040f015cc4803a08000477a38208050067e80000415832800421214340018080800b00033c80300bd5f4003c069ef400380804ea10055fc8066029770006c0813561000328802a37524400662a6248000a080d259000bc4804208038cf01ede080a403c7e80136351a8c00b6027d000072,
  0x8013f3000bbc8060080844100030480160816a770008708030921690001a1426c400043200c400360800fd1002598801a088866f000124801e0d5c08001608037ab01773c803e10345000460800251472a1c8048c18d5c000808004ff1b19c4803c11d8a4000695d320006408022db00493880de0800ddb07eb1c804e080062f13ad0081ce0805945010374803608912110000d88050084d579000358807c080014b026b2081d066d9c0000c0800af308ada8806c080273504caf082bc080020903943881b6192684000e0801c3d059d708058a1fb20006e529b4c001620911800380959a1b000028802a01cbac001c0801b4116cf748020080c9eb003ac4806c08067ab00718480540826e570002fc8004080041b024ce4802a080217d035700805408005092d3c48800601ded4003c08038dd0218f48026080d3870003f8802e3223d400f60801e4f00834080c20c3723f00000480ae08008710027a0832a,
  0x27d58008408022a30007108012080096b01ce448040081f0f1000ad4803008015670338ac8026054560001c0b17f800aa1068d40088020574002c0ac82c01068f7d2000f208000df01da3480b2080003b0800059061b49004402bf30006a08000a309855c805a1127880042080900d000654803c080229f06057c80c6080224b11e800805408324b90003a880740802d4d006c508250080047f09033082d860e120003608001b1030394800a1e47a000420803611002d6c8006080042d006f30804e0802ae302b08c80740715c4000c09f59c00720803457024110809003b39000465a246c00149f6724002a080060d028d4880121147e4001040bc54008a0804c0702331080260800e3500a474803408014b700600c80082a41bc00d00802e25001dac80020800185024d88803c560090010801c5a001c8080001f37159083b808004a9ad4de080bc080017500c6e88066,
  0x4c41640004088d5410000cc80381be03c004e08038c5011fc0804c080011502d798803c20883000a404c8e8007e08015c1001354806608000c11077a08070080bd95002dc0801439d1d800120800151016954809a16e0c0003215396400120800551015c08803c08000df010dc080160801d530cfa1480144c3ff401b40c590401880804d5100e02c8264080871700064c800a331938001a080052701375481de08013f312e4a88006080092f006e4c806c0889b030000548006123678006608001a3090a74807205ed8800ba08004ff0065f4808008003970055cc814a08002a513b10080cc57e6c80118080477d0004f880122d2094008c095aec002208033a102d3a880620bcbb1300000480fa29c1000014be7ba800285d6e2800600800527144168800e0800871001d54829a08017bf01b2488192055c6c007c0800a13034d0480240800a21046e24803009dec8500000c803e,
  0xb8cee40074149aa4043206bef0043808016c315a6608016039c6c001205ad50001a0800a2100afc48022080c4cf000138803c9ff720001205bfa40036081afa7001dd08008080038f0cd540800c0a933a7000008801808079cf00042880340800c5f003930801808006852d48608042829b3c00480800925023274801e11e230001262cab4002a08000df06fa9880200801583021dd8803a0a177c900000c801208000f144d54080080800fd302bab08052088114500003c802a1e2a78001447c410002aae7e4c006c07b53c015601e788006a01c9bc0030dbc6b4061ac474d00058080229100cd208054080009d08001cd01c1b9000c0283e000ba151cec000c0800a8107fdc4803008004c1008afc80180895201000084800808001c10833e480a0081199b00045c803e02d78800460800133023b74802c0840a2300032c800a0806f17002e80802c08013d90662f8802a,
  0x80020b01c7c4803815facc00300815a210000ec80180843ab100005c80665187e800400800713a443d880420809b510001d4803c080003512c414805608006cd00bcc0800a310c2c026009ecd402f208015b5006ca880260c2eac007070fbcc00060be83000240814899001bd8800802f8a8013c83c880002c02367802860804445004f8c80241edfa4000e0800bf5001628800c080bc23000fa0801e126c2c001e021908000c08015490ebb5080280800359004a4080805e09c001fe080002908000650e2edd008e0800565003e8882103401e80020080040900ea688012084a90b00026c801c084268b00018c80540800617010a4c806c083cbed00003c80a4080159b000bd480120801c5500f200801208167d7000bcc8058083ae40018080046900c1a4809e03b9c0009050176000d8080033d00e510800408003f5003d08800e08d453300001c800408031030240b48060094880500000c8054,
  0x801ec10b243c8052080001308000952df00100020551ec009601e35000248d64d8006009f2d800d80827c0d0002a882020800e350a3fbc82360c578801b6080060d0e89dc8162080023301c1c8829a0489740004080228700132c805671dd7000406b72100006080c6a1000d14804215df80001204566c000c0807a05001e9c80180804f2d000444803c0387cc0038100ef4004e0800fa3006010801656514c000e63f698001605c2ec006c0a70e4100000c802a0829b0001208001b708c16c8096085ec0d000060800e08007b50e21848006055dc8000c0aa5a0008202529c011a080086908f478838027b9f8000ac68d3c00020838fbf0000508052080107b02507480ce046210004810d9c0003a080015b06f8dc824e0812a4f000530823a085054002e08318c5000060800608001015ab61c805442f7a40038080041b010d248004,
  0x8006cd083a30803e0800067080041904db050012080027759d290808a9bf0b4003002ac2c0054052f3402b819e20c01780832cc300017480380807d8d011c74809442a83c001a334918010c7a0d300030080201b037f508188754420012408006b9002b38805008000bf014638801c01e4800020080a553006ec0802e08181c003605f38800080800959083dc880280800c890384a88014084049b0001d0801c227a18005034bfe800d62f442c00aa08003130092d8866c08026c3035a408006080ba0d0001ac8018080051b27290c8016080918500c1988018091a26900001880380800bfb004b28803a1db29c002c08297d70000c4804687ab60007e080095f8ecf5c801804332c0006080064700244880200804db300b5b880162c0dfc005a0803d3f0307f8802a080154915630c8006080ae8f00061880660819cc30003e4802408163d9000174812c08001b100caa4801808002a14f965c8074,
  0x80044fa2f31480c0080392900065c801608002a500cb2880b00d919800760806c2b004d7c805408894e300009c806208000a3070a3080300b83f00022080163900186c80508f141c008a1363e800400809215007128806e02b204012a061b78003808408fb0001788394082f4dd0001b08090080025711bf50829a08009ad00683480ba02104800c608043a50013bc801a0800d3d005ba880060247fc000c0c63d40028080008b09813c80021012300018036080007ed6a6fc006408002c500504c80080800f590e9b54804808006bb0b9554807202f588003625cf0c000c136ccc004602ad080026082b2f700087480300ca3640048080048b0993dc8028080037300ff54804e080000d2184008030080380b05ca6080720d8d4403360801b650e0a30803c0800233016d88805008002bd080040700bee900300851b1b0001288012a07b34003c081bd2b000d0c800a67c488000c,
  0x80f1370012e8803c08115b1000140800a3e57c4009008005a7002c6480300801d7500c204800c098a3c004a026180008e0800161037c4480180813fff00093c807e0997c802765e421400200800c6d34e4ac8030080335b0538f4800c8e97ec004e080032b080057700c2d9002205b3bc048e080045d00cc8880360801ebb028964804e0d3b5000060293cc0016d06e48009e1de4740010080067f01a49c801204d89800f0090a08000607010400660801633000d208030121440002a080025f2e58c480862300e000421c528c002a0801b3b0e541880485a5df8002201b2dc00143f308c01502c005400e208003ad06fb58807208c9f4004a080215b0977308040080033d12c9f082cc0800f17019ef881960800cf13488dc801e86e47000ea08000e3289a94801e080038b34392080200800313006220802a186184001001eccc005c,
  0x852871000048809604ece4065606e020006408001750613088050072158001c0222c0002a0abdd4004a33483800520802f83001194801e0505c8001402d050008408001f7017c3880160505a400b0080224f07330c8166162210001a080098900d6cc80600262b4005a0801f4b0024b8802a6ca9c400c6099958011a12571c0028485c64006c3177fc00180804ec100360c80cc080229d000cfc8192080010703d860802008066cd000520808ece25cc003c0802e39001104802608020ab00218080062cf38c002e0815db7000678806c080015b0141c082780801a3f0f4cf0806408032cb00a278801a0285dc0130080ab05000f9c80e6084345d0001588058190c98028a080441700102480240803541000cc480340800047080006d12b575002a469020004808032d1026910808a08371f30000e4802008008f55986948178080322907db2c800e08f9fcd000010809c,
  0xe8038001206a6440002080614b0004a0802408007cf1b8878803408000c708001f30883b1004a0803ca701cea48036a150300060080699700a850818a0801d410054b48036080018d02d390804e20000050800083341f9540180804eb5005d3c80240ab57c008a080adf500037880b00838525000098831e08605400160802fab00ccc08036654fe4004808004fd2fd0b4801e0800dc70205f8801e066d14007a08026cb01596880480aff45b000008805401be60006408132cd00019880920804d59003a9481c80801d950008d4804e0801855052b58802283667c00c60a3368009068c4d8009008150fd002568800c080661d003a20800208002a10548a4803a082476700016880a281cabc0008080090713453480348a972c0048080cd25009234804a6e3558000cc087d000161f77840008413e6c000c081331f004234805208000a30169f8801808008ef00c108800c06eeb000321d680c00ca,
  0x80800f007fd4801e080ae6b0003d8803815e63800360c0efd100000480402cb224001208002a100d548800c080018500d6e080383938300052080110500db2480d4030f8c001e08132970002688042081b9e3000e4480240824adf000e6c800a56c80800181da1f800860802c93007ffc80a806089c0220a8846c021c847644013e080a931007f988150031c3801e28369cc00720800095739340801c43e378000c0802065003f30801a08172070000dc80301a6d34003c080214f01b62c801608022750009d88044080019100a030802a080277700d534805a0803f0b0012e8801c08000351abef080140800a57021e98800a2ea1fc00500b31a4000a9c3180003c5148a8000e03778c00700800eed067134804ebae6d0026c0b3a280006084863700013c801602ec20006e35b18c03000e6f2c00224731c0000c0800d813781c88030,
  0x940c5c002476ffd400120818b15000d0880660800e3503186c804a033638028e645f5c008248e3e80042080affd00318c802c0806e930013b4805e0816a750006c080480800653087990800605ae4c004e080263b0afea8805a080a58b00015c8006080563f004c3880241b8280005a0806bef000a8c80fe08008bf0026f0811e080587300065480140801e4f0074a48040028eb4005a02128800120943f8d00000c80322de030004226425c002a0884c8001601d244007e0370b000360bdfcc002a080022d037290800824b72000a6bc5cd4002ca08c74018c0805ddd00128c81c60800fb34664e8817a06309c0002082c8f7000260800a05631c00960800d03022e6080aa02dd6c00ca1c5378044008011e70023a8800a08000e38c559c8002b410a0004008013272e14608014139148001608001af017994805c080cb630006748010,
  0x8aaf44008a13c1100098089241d000040807208005f33fc79c80baaa100800dc080061f9644108230080368b05c2d0805402d1a8004608fc78b0000548002080061701673880580cbbc8000e0800dbd080e3c80423e5a18003c106cf0000a188ff40050b9e904000407acdc0096134f58008c0800a31046a3080c6080003b10fe6480460800985503958804871b06800ba393e7c010808004cd009a5c80442ddfac041402000c00c608005bf0226e88076039d140032089180d0000288078080103f001478802262ace4004aa97c500010080142131d07080060883c8700003c80660815dbd0005e88140084bfa3000148806a0803d79000c9c800c0809ba700369c8036325200009c080058f00acf8802c20045001200800cfb10ddb080460822b4f00024c80aa02c6900028080004308002bd07e00100480af0b0002c2a15680040083d33f000048802a,
  0x803e77002cc4858ea8e358009c0800dbd179ac080140812707000598800408011ab011eb0809e1a359c005a0809d01001d60800c0abbd800060427c4003c02e30c006008010bb2ae1148036a65b48003408013ed005cd08018a52dc0008604e6440004080049d444d74802a0800e6b00130880680307d8002808000ad080011b060169003e75821c001c037d0400720297600014080160901949880060802fab0022dc801e080ef9b0004f0807e080183b06da2c805a45fe8001122a57cc013a10005805501bb5f80006080850900cc84801a088238001208009a90023fc802e8ab23800064d54dc00060807b3700735080021f112c00b208000e908001190244c900b40800551005460800e03e5040046080015b080017b01486900304e8aa80050080013301f52880060801655003794807e080d973006b508040083c1cf00015080208d3b50004e08003f5124c648448,
  0x80062f1851d8805408018b300cf60806208001df81c964801868161c001c02517c001208001fd09d170800c04702800080803ec9001e28803c0800b930014508048ae82a000100800a6f006e4080068756ac004a08032f9001d2080183d6db00558080275f011440819253b1fc00ac82bc24000e091d7800dc080009d033690803e0805261024e8c801e01c9a8005226298c0002081c8830003d080d608045f5003f3c8024080792500edfc800e0800233080050300bc810010080eb810003608096681aec002c08223e70003ec802805547c001e4aab100060080b4170027f0804e0376bc00480556ec00a80985ef300000c8012080078d38121080a80ccd20000e08001eb0fa804800c14f64400fa0802e0d0010c88006080032900b52c8026080003d08001cd10ad21001e0802a73007b9481181162a4010a081bee7001120804608022730071f4803c08050c9030ce4805a7056a801aa,
  0x90ddc40018401ff400c0087fb0d00006c83f20cfef800122de50c0084089e22b000034800a02bf6800300e36b8002a08010c11d8164801e0800115080011b036eb90060089b98003208402a30000dc80125b15100024398188010c08001c10304b081b0146d3000600807e55003570834a023aac00a211b3580060080380b0011a8804648b304003e257d500028040260000c0800737002c588044085a00001008006fd046ce0805a2c9a9c00140f377c00340801609001194800e0888800004aff1e800ba0809c67001ddc8056025a080066080037100ce14819008007ed016d3481c409ef540256ab64380006021e7c00060826f35000360801e080052718d17c805402856c00ba08001cf080032b04e3a9015e08002dd07750480281b3f8400f60d2c300026080686b014f24802e09baa8005638ef3c003a,
  0x80098f00fc04803c2cc684000a480348013e082550500053486a2041f28000c01e840000202a37c00240800751090b8c804801ba040010080006508001a302f30500921399600028080064100ec1080382265a0006c093268002a43b41c014e0dc098001e08001e700ed3c801401cff4000408adb5d00009c803215e01800480800d010183588034080032b0076b080380807121000ca0802a4b80fc0028066a44002608453d1000290807e08097b100494c8022080032908004490060f1002cb4302803cc047d4001622e342400b8080ff71000bac81ca08078ad000208814201e48c0132082c6110002108068080d459001c40802e0ab0d1100000c800c02d12c00360d7d60000e0def14003c047fb40016052da000182c60d0006208008cb056ad4801c0800e8f04428c8026283e6800240807967000ee08006b4cb0c001c,
  0x87134d000134812608019a9000a48800a02e44c00a805c364000853e2ac003407b5ac00c80821b8100035c80362cf960003a1f28c400028afe3800882b6f38000c080a6c90024c0801a0802afb00403c8006051380006a080356f022164804805fff40038080051b004b94800c1dd13400780800fa70011448058080011908241c805cb54dac01f69ea0f00012782544000e08023f3038e9080a816534001cc2c3958037a08052c300127480d001a9dc0122080151f00659080be08052a5003624802a8b7e80007a047f14000a125f2800180800d8b001bd8802c080224f000bb0811e08009eb0fb664802402868c007811bbcc002c2029dc001808009f7778fb480580801d23001f2c802c024614003c02ff54000608009c700f2a880841282a00030cdbe00001c0801bd112655880180800d8d009e88807a,
  0x21738002408000ef2d6930800c2b2528006604faac00501d7e9c002404d95c002e081228d000498807e091e9c001e08001f70138308050080371b004510808208004190039e4803608001eb080029501500100180800de5013a7080d42ca3f8003a0541a4006e0800cf1004c2883d80f9e68002a08020c30155d4809602d0380022080249b0013bc80425fe260000608002330221dc805408003f1030edc803c309a74000e0800577466c2880be08116ab0005f4805a08017e906ee98803291653400520221a0003208006f7002314801608008710145b0801e0800c11389034800c45dd7c002c25f12c00400c41dc007e01dfb8001e080010763740480021e5e8800301948180016586344005a0d4148001201db74004801b33c017c22ea34008e08007d315b6a08006058e3c020408008e110b00c8416067520004e,
  0x587d40004c08048010003a880180806781002e988026090efc00b2080051b040578800c07adf000189eb08000420877bc00e07f9e2c017a0801cf9000e7880780801069041158806a080009d0281ac80780800d7954353480600802c0901e66c80800b9414006a08005d51e060081a43953b800724fc8b400020308f0001811dda0000692f30c001203a490003a02277c002c084987f00021480760894f8b000018803008046c901d268810e0807151002094813e080119b08e2c080200839f01000280807008221ef000120805c0802c17000b7880540826941000340801e0800dbd00209c80040800805026b1480b40849069000054800c08052430002c480b0081d87300024481085bcc0c03460800067054480805602d10c002a08034e100758080180801f010b279080224b5754007e0873c1f000030806c080023300652880320804fdb000734825e08bed3f0000388006085f3030000ec812a,
  0x8005bf01e96c80327e6c98001c0800d5500c60081aa080baa300932480ec0806ca900b29c80305a437c004202f270000c054268003a082347100033c804a08003b303eab081fc080160703838881ca08001cd0102ec807c0aa3f4014a08000e302512880d846d6b80122080d06f0022048034025a94000e0804d51017240800a080034710d09480cc0801085002cf4800e0801367042ad88030026ae8002808003a100e1788032080fc7300233c81020349a000cc11bd480138721fb8003c0803209002560806a0809af7000834801801e6e402c0080878f0006ac81e60853611000110801c0804adb03aa58800608008ef003ef480b60849f5d0000a0800a251b74005c0802a13001eac80a01470fc000608004930250688032080037701420480be0801cf30008b8802408002390066608218084fc3300005081fe086f7510000dc8084274c04001c081d23f0000b480124e513000661a7b4c0002,
  0x8024df000a8c805065c5ac0058145c74001a08110c90011c880720800d1f76dd348042084a1310000e0800a08112550008648008d66b7400300800b4700d78c801e0801ff30017208036080f3590004ac8004080048100de24800c08002e30168b4800208000a325c450809c0800ffb0392c8804008589af000108801e0802a2504980c8080080070900b0a48072983e5801140859c4700005080841fb29800f61a9c5c009c080348b00151c803c08529a300005c816c037b6c002c5d6964000a0800ab50af7288008083068007001e1f8000608039eb036bac803c0a3367d00000c802a08008337801e080b40831f2b00007880ea0b544c0590080357100061c80160e9868009601d6dc0018a97ab40026080363501aab0805208000d308000f10615cd002608006bb04f300805802ed100014299ac800cc7068d0002401f2e80072080074f05c27c80060557a8001c080097100ac208042,
  0x6b73c011472dd6400e0741fa400a80801a930e5e4481b0025dd40028a0445400ba080a91300ac808140080a9bb002300803c080067f045308803408000e30821a0800c3b545800127117bc003c01d7e4002604e8e0005208001f3016f2c806e0237a0010c2ab868006e0c450402be11f2300178023940002c08002870213c880f0085be350000f880282dac68005a080760300033c800620254800380296c80010080087132002880020805a7700038c80fa80cdf0005a0801357001434802a38cf58004e2f56a401aa085b981000228802008024f700255880122f248c00600803c0100098c804c0d2fb400540c2e8c002c080e37700028c84f00800da30f602481980801fa501a52c8002022468004c029d30007408004d50061b8810e087c1d500016c803089210c0096080163309458080164d4bc40024,
  0x26250000208002bd3e914c803c0d0eac0046024eb8003e77e21c018a0800137016ed8807a024d9c016c0983f1900000c807808001912b2d1480440806efb000db480280807b1d000a2c806c0b868c000e0396b0003a0c393c007408693c0090de197c021c08028df00938c81369c447002a008feb0000e9a2e540004491514002a0317e80012083182f000084800201cff0009408088cf0007988024028da00218080124702baf0801e0981bc000a10d8200012068d84006e634ae000480857ee3000170801c0801b7f000d6880ce080d8fb0001ac800a1e4e78000208003b9009434803c083a7470002e4807608000df08000ef0a1e810104052688000a0932f400de09607802de8c24440006cc736000348fbba8003e307714004e114260003408008599e0ad880b0790928005e,
  0x6e2c800300887f130000788008109e9800342e12b0003c08135070028c8804a041bdc0036acbde80022dc038c001e080010f0800371053509001408009890045508046634194005a081982b00021080300801223214e90803069f33000c008018710011d080ae08018e5152ed484f42e48f402140801b25001044821208037a9002ce0800608bffa1000064802a08082250007c08048109fd0003a08052c902339480120846345000078809e08004c10033bc800a1dfe68003e080c3b500440c80041a442c00121aca60003c45f5b80074080157f0063408016834654008c0382ac001c08000df080028d0f4735003c299e44002c08005930749bc800a0800af113002080260684d4001608057c500af988060328e48000e418dec003a080187d1c897882c610c354003405e02c00420997e0006e1aff8c0028445e240056a3f148022c,
  0x8003cb0c37bc800c080157f0aa0f48050194e3c00065427b0002a2aef2c0018081802b0015c4803008000ef0945ec876208002a500a8c881ba0805b0f0058ec800e0814b79000188805ed0e714002403bff4000e6361e8005208008a52e75ec80506970ac00940803f9100456c8012080017f023b688020d520d8000a08026d500906c8026039968007608010911365cc801a0800ffd05187880221197cc004808208210000b4804e8b0ff800840800265080031d028d7100143a5778000a0aef9c0012080101f034dd080b0083eaaf000250800a082c431000054802c6092ec003c03e8540052dce58800e608008f5004f9c870808013670a2f4481d40219340064c7ec24002c0801f39002f5c801c080085f02952c80982b8ab400100376440014110e0c000a0805bc90156c080200802d1d013d808030036b60002808000e906ce10804a0800c91007bec800a,
  0x8036ad0012f081b80950d7300002081980803a150024b081b68dfcd4003a0832f210006308054096c5eb0000188030cd4da8003209debcd000014803a3f4590004a080179f00460c81c0080091dd54044800801a8040016080000b20a12080546ba4c800240719d0001208011c54a16e4801808008bd03147c8006279e1000060ead7400120800493008d60804808004a3007dd081d608016cf0025b4801e0e73b8003acab4d4004e080008b02aa0880320801ddb00678480e80803ad500822c805608009c700c51884b4029430000257dedc005808004e10e034c8008118834009a08017b90bd888808a080085300984c800208000c55432c0800445c61800020801fff00175c803c39aa440096083c22d00037080de0801e4f01289c808a08002b30a0dc080400805dc1003b40801203648c003013950c0008088609b00001c800408000ad08001a3029cf5009608024fb001ed880060800139028464800c,
  0x8100a30004a4805c6399bc0004080146f1f05b48078080149f008e2c80720800a4909e0a08138080125f0069f081d00854b00060080164f018fb0844e08041e703a86c802a0802e93000ae080b4080061f0d05d8801e6097a40062083546500056880281a0238006208001c900995c80945237640002080b3270021e8801c08000b59435c080500803ff100d46080961bca1c000408034c907e80480300800e8718612c800230723800280800b03029808803814ada8007e080357d006854806008016bd01ce1c800c07343c00a20801433338e30800a577f14001e08021dd06cf608018080cd1f0028b0806608202fd0006cc803e13e6680064080065b0c88e0801a083936500014c802a2096a8005808005b3c11958807e0802cb304869c803c080903100240c800e08000b303975880100808fb3009ca8806808057ef01a1c880fc0a415000de0803c3500668c80a816a9a401680993a5300001480120804d330005908010,
  0x800481080058100378500400811501000a7480300a37dc00680842e4025c080106902a80481da04b2a000fc597558003c0800e09125c70800e01c144006a08003d7016a4080a81f719000b62bd08401806631c400401a5e8400e60801d630009088016080059900357c807ead36d0000c08002c5005658802a02c10c0056723968000c08216000600eabe0002a0800d5500d73c802a080be93001028801c0800b1b1935c0802608a47e900002c8052080193304cd10802c3c80780288d03c8802c401c66001600800139671ee082ea08000b3080020b1428ed001042aecc000608070c30010e0803e0805da3003fbc8010732d5c004a08003d100d09080ac1acad8006e080002f080085104e1050024080d98b0001cc803c08063ef0005b4808e08053ab008760805a088ca010000cc802008013c300a2a480102590a4001848d91400060801d4b001770803e08013270014ec8010,
  0x80020904e480814c065cf800dc5c16f00048080044300c060800e01dd5c000c08b389d0000148136079e0002fc0eaa78000627ef84005201a508000c0800cb306fe40800601ece4009808181810000f4807801a60c003a08000c5045ba0801404cbf80040099ee800f84745a800ee08000e905a924805c68a7240016080775d000df8801e0802a830333fc803c080139d03414c802c08052ab006e548022372d08018e0800f4303490480b221f2b801ce244adc005002d35c007606abf0000c3cf258002c6e9aa000b83b69d0003e4e93140058394e240150080028d00c72c80440800c8304f0dc80660931900258087ca00072d42c6c003608000ad08007bb014dd1006608dbb0900005c802208001335886c08048322350008c080e6c5001ce880fa080023308007f7007405000e0800751007e58807e080062b005f1480a8,
  0x57ac80004e09bf64002a080021d0800281052471001408005937ec4d8802407e4600042aad13c0078080e8e100014c805a01b08801d2080146b006dec813a0800b57008320803c49f62800e4084e4bb0000e082820800dc74e7bec801c08007c90032f480140811e910013b4806a080da9f002e0880cc0a26f0004e08002a56e07e4806e037348001e08003b3014564801c080100f02490c8054080089b32f5ec80262c44d0003a0800b9302915480b408010af004b6c80ea5b8cc001be6a5a84011201e660018c093360900001880a40875c00052080003b2e47848008836a0400a60837e7d0000c0801a08047b100572c80042d6a5c0056bd9c3800400815ea70026b8807ac6aa84000a08019791e5af0804e08004bd01d244805a507780000c0800557010428805c08005e706f67081967e15b4005c0a4b3c00301f51c400ae081d18b0004908006080098502140c8142,
  0x1ee04004e080025947f0b8806e2ed18c06d00802f830008648068a5fe6c00460821085000360804808a5700008080b0ed0065808018081c4ab0014b0800a0953f8f00000c802408007b500786c8020080127d0547f480220800dd306ad70801408004939fd89880a63b183400180932dc000e788810006606802400ea6d031001020cfacc00a6080357d0044408018080183709129080120800125080038f04ac0500442841ec0046085833f0001c88032707b540034080004703933c83e6080042d111dc080664830dc007610000bf0a0e488020082c77d0000c880180800aed007ee880642e09b002f414692801d608000df048ecc8016080283f008550805a0802d49019764801a0ade3d700000880460801d1b000b34800e0cfc80007e0800191009a84803408000950800175051145000c0800b1b13986c800203440000244365e80054285110008a0820c950009a480462803b00078,
  0x81e0cb0006488038168898004e080017b075b54804201dd280018080944f00023880363377e400a2084ad4f00006880403ec5f80024080143b00f6c0801a080061f002a44807c0801ec708919c812c08063f5000624827e1964c0035807e330002c214888001208011d100440c802addcbc0002a081b5930001ac8006d7d520000a0801273001a7c805a0800c5f021408807208027e302cba48062080004308003551b659101608256f0003c3e7f18001254f2c40020179a3400120465d0000c11eeb801000800acf0017e880440cb450000c080010d019618801622caac00260801db3030700804607478400662b546800ba62f97c00068190180054128880007801e6f000e609bd2c002e0800bcb2e6398804a10148c007203b1b000700801c99008190802cb9c2e80048851498004e08020ab00d1e4807c,
  0x80c0d700129c822408012530c3e24803c28ecf40070080011b00c9e4801eb268f0020ab9666400f608001fd08003ad00f4b101920868f5700005480560800071045620804608fbb4b000024814a0800409052c808024d327380008139fd8000c0ebdb0003c08010bb0bb4a880300809feb000f38804e0804bdf003a8480d6100006b0c0e1080b4062f580018080201d0bcfb8802c08000d3071500801008003012ad260801a0803023001864804208000a708000f10217790078362ab802c40805c0b000fd080067f6d74007e03ac2802440801981005460801808013df1cb030813e26efec007408125090001ac800608000a71c5580801e195d7c007208001d301012080460800b9b002ab4801805b77c0030103ca40030263154019e081900700157883fe0803d7b003b84814e5b7e5000741d3b7800185d27b800040b74b00096298374005c0242cc00040989940006,
  0x167b78010204b59c001e08008dd003428813c0804bdd011ac0804e386fac001a0803cd101f550802408081a7000608807e0d393c00d071a4ec03c25592b8010808010910023d8804c139020004807d4f0001a080356f0005d4800aa0e978001808e387f00001880200e15a8000a244c5c0014080246b000a0480dc33720c003003a47c000608010a5002f28802c0800773038c6080f6079d0c02e630f6d801080f85680018d60ed8002c080d4a50003d0800c0800611004e88804c0800db7001c2080120804e1d014544809611f25002364bd1e401260e37e800d808119a500095881201be7580058080003d1e29b880081b378800100803b5f0130f880060802f6f00e6dc803e07f900001208000890e572c809a080157d09277880301579380044100001308000b36d4d4100281ab8f0005c0a0a380088106bd800ae,
  0xf1dd000c2c9463400840670840046024108000e08003d10048ec802208041ef0072a880603b04d800301fff08003008002a1b54208803c08000c708001610785a1000c2e81080066080033d02ba6480781b113400b0080475d0030d4818430b15401b2dca6c0023a185cd4001e08019b101beb0805215a6a400c2080c8ed0057e8802e0c8ff4000602ee000012c210e401b80b3ec40124080011508001e70735b500263afd0800642f145000360802267002f04805a094dd0001a080041b0d5b2c802a051b080082122604005a080009d0fc7b080c00806f9d000210802608006bb019f3c837c08007b540d1e481fa08001af3e90a8807c080011b90ea00802a080143300881480320800ef9001508805a08055ed0007b4802801a544001208003370df9e0808c0800455152c68807005f088009e11503c00165457c0008a080227501d30480da,
  0x8006f7a804d881f204a70400a8c24be4002408001850d6b44808a038a5800881ec2e8000c08003fb41046080a8080f7870019b080060870c6d00011480128c18a000da0802da902202480180800c9502447c800a2be978000608006b90276b480200806fe900fd3c80b40802fab0008a4813808004e1080f54815a080008308001b704cb3101340818c2b000268803c09e59d50000108010,
]

theorem S0 : RSFrame.seg 52999624000000 52999624997552 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100104414014510414504500410514500510414514104114414404514414504504514514510510514514510514114504514514514100414514555155554515555155515515415514555555555555455555455555155451515555511554555555555555555555555554555515555515554515555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555514555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555515551555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999623991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999624000000 52999625000000 52999624997552 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100104414014510414504500410514500510414514104114414404514414504504514514510510514514510514114504514514514100414514555155554515555155515515415514555555555555455555455555155451515555511554555555555555555555555554555515555515554515555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555514555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555515551555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999624 * 1000000 ≤ n → n < 52999625 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999624000000 52999623991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999624 <= b) (hhi : b < 52999625) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999624 52999625 RSData.cov b hb hlo hhi
