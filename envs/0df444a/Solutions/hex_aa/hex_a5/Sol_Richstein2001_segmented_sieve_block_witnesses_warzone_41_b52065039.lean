-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065039
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:51.221483+00:00
-- url     : https://prove2.me/submissions/825bc6c0-e79c-4762-8199-a6534b5bf5d8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065039. Every even n in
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
  0x28485800e8082743d0003a880784e886800745f2d30003408002a504b25880c808000e3054e9883a608001df02dccc80ec080b569004d448144082c83d000184800a0800fd90df57880906f676800de08088fd001cd4800c08000b503129c800807176400120823fc9000070805e06bdfc003205165000960801085036f7c800a7591b00006080157d004fa4803c0806c8f01b5dc8060080f0cb00060c800608003df0dd9a0804a01eafc001208068d100531880421341dc0252315440004c0800c312b84388614a35680003a0800aab05790c800c080056514ed4c80180803e33043674800208009430bf540803a02ab7c006608178df001680801451b37800960816a750018c480820851a33000078802a08010af07b0e48020084d7c001c080230300174c801e0802c770034e0800cb836c8004a2cfc14000c1ee1dc000408259610002c4802609f5a8001041d1c81638,
  0x1c360027c08010210ffe48819605163c000808002a100f7dc80a6048f60001e0813c75000804804a0800eef1913f081fc45eb38002a3dec0c003012465c00120800b7b0f900080200800d8b180740801208054df0022348078080900d0042ec802408071fb0016c48100066594029c936bfc006a080092f032538805408001f302091081e208015f7006194805e081180d00153080440808ab500afa880121684240048075074002e0800bcb1c0398813a01ceac003a5d36300044113d5800cc98ec1000ba0890dab00001c80ba080332f003cb8816c08dd1bb000030803e2df7940022080433302bfb08008080005908000a30d4c01011e080041922001480540807d63000f9c80b4080017b12c2c4818e2325f801b00be838026208d9fa900006c801213b87000261679b40006023df8001e0800cb9021e74802208213e3000678804808005a70d92d880980894f4b0000588030,
  0x2b335c0030080954b00084c8024dc1ae4005cd5de64000c082f10d00005c803008025e100a06480b2080010702f160810e16cd6400ce0942a0f00003880a6082f36300065480620801de107a248806a07ba140024080008308000fb04ccd5000c074de4007408038b702cbcc804808084f700b2348252080123103bd2880040800151025140809848ed100058080da5f000c60802408001c96921a8828a080445100802c803a1655100290167930004808003370ba4a0801e08e4e2700001480760efec8000e08002bd0855c48070b16edc00060800059c7551080840800db7001a88807a08051a70032cc80040800aed00333c80a20806869003228805a024a2c00ea5bb42000140802aeb003898802e080034701f02c80b408e04400f802a3ec01e6096698009a15980400320800527005f608018048f70001208009f7087cbc805e08009490513f080060503ac0098080049d081e74805a,
  0x8070570002888054083ef810000c081040801b2302265880945dc2d000300808ac10026d080b009da74b00001080280806845000d8080da0290e402aa081f6330001f8807e08001b13bb26c802a080085900bda8801a0801f9d000a1c8006080878f00032880300800bcf0016b8814a088bac017405988400243fb09c02e60802047001128800635e7940072431808006e0809037001f3c8046080775f000f60801a404cfc005a03e40800100802443001908803008125a1001188800208002e31afccc802e080302309184880b408001c90141908302c593ec01560542c0004c1240c8000c080006b09867080300801b910341d0808608813c0148083b94b0003fc8002084974d0002508030083c8bf000050803a08031ff02f57480323382a8003c0800dff1a2c608006b6e49c000408f3c40024098c34001e08015f700ad2881860800161200e1480a4080023900e3ec81140effb40118,
  0x82e5d9000084802c080103d0015d48034080022d00b6dc80380800ae502bf84809408000b3022914801e7f6758000601b4ec001a080259f0077d880340800371333270801e089cc950000fc805023b0ac008808001991ef4a4801ac61cd00030080156701a5f080580800047b06b20803c0800883164dd880327a5c4c005808000ad08001370267cd03ce080946700594880be13e99c00020800115080018d097ca90028080b07d00c018804208355ff0001a4806e08333c10000c8837e209f74010e13c57000280936600006080001fb57dcc800cbf1e34001a3e67f80022037a040006080743f017d78805a047664008c08954e9000074800c080019908f534800c083bfc010085dfc4005ac3b53800660800065080025f0594fd008c0804c07008a5c80b8080058f00b40c80f811a61c0282080025f008740803a0804b31001dac800c1932fc0068220c64002a08025070045108004b3c1d80090,
  0x113564004002d57c000608199930001e0800e8980c4002e0dcc08001e1d6a3c00442a33a4002208002d7006f60801e082603300015c82f6a8c6b800dc02f1c000540804e9b0009a8800e045a5400343e4f54001208037c9000ed080200801c2d000d70810808001d302ee20805e02928c000c08d168900003c806214181800e83b6e380284080011b3c6c108036080015d012484804208095b7002140808a01aa4c047a080073703fba88004080003b5e93b0800608029690013a48024087fcc0068080dd7d0044bc81ea0800e2f0060d8801808031d50104e88012db37740054805254001a08c879b0000288016080037700c66c800608023bf007050800e15608c004e810808007632378400540800305bd267c8008080300d002bac80580b268c001808108df00123c81100804e1d00130482940346c401e601bf80000a08128cb00012c8030,
  0x76ab340042080c0b50003d0804c092efc300001880aa0800f4d49648c81d40b5f94000c08023630c7fac804008110870009e4803604d1a8002acda2ec00420591000012080254b0e3cf4801408a07ab00004c801803bf3c00285a801c01ac563344020808006f10fef4c8032080013708001d303d2e901f6080016f080028700aaad0030139fd4000e080016700b800801e0285c4008208000950566408114081c85b00151880843c6c90005a08068e1002f7c802a0800ec303dbd88026080aceb000bb4802e080733d0013e0800e0b35b4004630f798003e08018a700154c80c4b7611400180803f67004eb48014200b6c004c058b9c0080a592d4046c743b8c0158120484002202080800c2081e7510000a4800a08696b500006080140c347800060ca8a4001008195bb00054c800608003471669808080080006d08001b1027681001605ed9400025033300012,
  0x8036f7008730801803ff60006c082c6ab000078800802e2b8000403a17000300800fd9004bf0801408043a900246880900679280012338ef4006a08427d500009080960802fdb022ecc802a0800397104730806802c6c001120800095027d8c81887a8ec4010e05d6b002e2080007f08000e517e37d009c08959cb000034802e08004ff00bfb8806808016eb067f58815c01e710003a51fa2c00080837b6700046c8078080166900461c800a08394e70001988018080020b06bf288006080008901d6c480060800dab02d8408042080010d15767480980584b4003a0823e990009d8801e62442c00a808037df00de54802a08034970008e8802609a64c0078080b7c005208002cf00a57880ea08002650af524863208736850000a080220800511002c34800808011a7062b548024081230b0021c4800408001eb031cd4801a08460010003b88010966df8000e9d57fc0024080635f00111480406ec6940068,
  0x81a20d00134c8004080875b0010bc80265147d8001c1ff3b0001235c7cc000608006110025208030084347b0000c0803808001c10b881080ae05cfcc0048080078b016f8480b2080364f00108080f2080024b0ddd64805e08005a72f1ae0801a0804f810228ac80365216c0009a087b311000024808a1bcc1800260252a4002808013bb01068c803203bca800fa58fa640128081392d00112482ac0803c65003a64804c08022b7005e44803608002ef00b86880361700c4000c08003f1514044801208002c58e7130801205eb3c021e0800b8d03e0b0803c08011ef0ea9b880480800397044248806a66957c004a08001376a00a08018080202902b81080220a77b6b00000c837a084fc800060803d9100073c80160800d1f01f2c0803e02704400284de5b4001e085025b00004880064c2684007e082f0450005d08518080004905b0008096080ca8d0004048018460abc005a080c55f001c908010,
  0x8000e902674480180800907db2b9c800a4844100002080931100d024801c080ac9300059480c008093f700b2ec80c69686b80006814e84002a04b7f800fc08056e700075082e409056800ee08013d9000e4c8026106ca000642d793800a409d130016e080006502e3f4808e567408007215fa14004a08598c30001a0800c0804e67000898805208036bb000b1c807e080824900f7388024081d0230001208056080141b0086ec801e0800c250049488048080bd8b005c98840e080025902c3e481080801dd7000cac8004080009508001e70a37c500420800eb96780f0807208000e9080038f04416d00361a2920000c1797780042080118325cc2c80300800cfb0012248066140a7800360801ebb0023ac801a04bb1800280800cbb0037c8800e0548a4002e1a0a90002a08004cf080058100884500081ed78c001c0b93640002252dd0000a0cc8940018d8ed3c00e603eec00132,
  0x8000bf13cb5c801c0801021074e4480aa06f190009c87f8c8000426a030004408005db0b9ca880c008039830132e88010a3e0d80050080169f003c58800408006490377a0801e0800a49001bcc8044080027701474480b8019e5400186ee85400660801a05003390801407cf88001eb5a5f400761e5160001a01e10c006c080033d0cf8a480460804357000e28800c9975900024084568500016882d208101f5002bcc8198080128f00445c8082132090006208059ed013d3c84c8082546900106c8010535884009c080112d02244c803cc1cbe40014058564002e08000df0a93088018080ef9b0006d88012080553d001014801e5e6428004e72e99400024143b8002a08b989900005c8036838f4800727f234c0376089d187000018801a08002ab48458c806408111fd000b4c801e55edb000069c7aac00265ab30800847855f0004e,
  0x802b4b00b358806c0800233080033500d6b100440777e802bc205d10001402ed68000a43eaec0098026c8c002a0699d00028791fa00020033f20005808004270073b08006080092302361c802409dc2ff00000c800602d2d00044701a08002a0ebab40028264d8c013a14e7b000c602369c02a408000c7030bdc814a151518000c309f30001e04374c000e08001c1080022300b1b900240802a1d00b3b0801e080662900ae74810c1c6eb400de15a2c001ee3de5a4004c08bf59300003c80200b36fc00520800bcf002118809c080011b08002bd027c91001e08699ad00021c804a08da795000020800609d8dad000014801e080075701637880960800b8d00277480b81a055c00b008017ff00777480ae88da400028545370009e08031ff00778c803008c12bb0000148016080045d00a368807e61653c01dc0802b1300dbbc80640373440398,
  0xd0a87400382e57cc0042080222b0e6de88064080021d060db080f2080045d0096ec801208023b101dee8804e080136900108480060823fdb000160800a01aa0c00420800647291fa8817c193bb000460af71c004a08003011e51d080880802b9900276080480802327047c108002240df401a2080118d36d1b883b60800043080064d04b6bd402a08c22c10000388022363c84003601a808008c768a000024080043f010e68802e080092f0280ec802c0800557005674800a080016f013c50810801dd60007e080a3a5000204802406c83400325be508002826e038002c08018a715aa30805a080591b00d18480161bea90004a0800329080092b00578d00dc02649c0194036b44000408312400080873f1f000064801208002f91d960080280800c5f005790802c239f7800c6082676700051480fa31cba802ba080038f00842c81080800359012ae4800a02a0c00008808a900034,
  0x801aff172098804a2572640070080a7b900083480120cf810000e05d84400be4777f8003e02119400640275f40008030644005a027af00028080013725a400801e08023bf001974808c080aac90036a4806608e97c50000208102054e2405340800c6d3eeec481fe02e258001807c508000408007370b4e40800608001eb4fea8c80c2d5e8900006081a9510000ac8004080242900075c80380800305068bfc801008142e1000684800601b30000440800f470053f88040039258003c08015290f8b80801404217800300c177800d60809bcb00eea480ba0800e87009df88096080019907b96c80120800c25254fe880060800c77004a1c803c07f494001e080027700e9b8800e08103e10003bc814e08000c70567f080f844a8e000eeaff92c018c080107312b72482c4bef68c00080a90c4004e0f800800540804e910188908078081831f000920806a,
  0x8f9cfc0028377acc003608103f90004e08072080302300999c800608004090172b0800e0528bc0010068f64003608059f30013c88104466c400058675ed000120808d91001adc80742277ec003a08043a5002730804803db0000561c6c7c02501fde8c00c80cd0c402640c460c00ba080007f209f1881d403224000480825e49000370803a080152501cfec807403d2f4005ed18a28000c08011630d9080802a080008b0c31d480020807faf009e18812c192c70006009f1f0001c221568002c59de8000a20811f33000124801c1048ec00065104080006080c50900033c803008913c001403247c001610000b501e138803008009d905ebd8805c0800fb504d72082ec080b6ed0007c880c0050b38027c1e4bf0022a0801d630aff0c800685b0b0004013ee700038030e80005a0807a0f010f548022,
  0xb7f9000600776100008c39440001208000ef08001bb033a05003acbd6d8003e080430700067c804808000df054ddc83c664c69000d60805d05007d4c8032388700002a7df69c0072080608002408000a308000b301c8810094080431f039ca88030080157d007c388012028b24000ed2cb780012312a5401087f21fc00586e60640116080006b08003fb040769022808034d302fa9880843c9c7000280255000014d11218002e080285d02e2fc800c0800b6f0fe2d480085100040004ac40dc006c0802e01005d6c804e01e708000c0801b37001140806e08000c7074674802a73ca9000100800515002c1080a8080074500cba08014bc82b8001608000f1080030500fa15005001a7d403ae0826b3f0001d081c20801bd100351480460afec0000c0805f0900bfe88024b283600044087117f00009881000807159003288801408026c906dfd08148080064d817e608002,
  0x800d1352b0a48096023ad0000c0814aef000c588070080114500da588024054a50001e1bfc54006624bb98000e080da8d0027bc803a1ed78801b60800f5911dd5c817089feac004008e1d97000054808a0800af30190c88048ca3c3800500361180010aa8e78000608052ab006b7c800e6110e00022046a04003e180b2000cc0802f450814a8803c46abf0005a083ad8300031c800c08008a501bb5c8046088185f000168800201ed1c0066bf32a80006032e9c005408009552d4bec80100803c1f00056481bc0809463000f6c81860800f7f00117080080dbd00067c080059978e028801a080ecd7003ea4801e04673800360e575c002e057510001a0801f67000d0480761a4cf0000808000bf080032b02aee1001802e2d000900705b0000c08000830e8eb880520a3b38100000c8002021e5000220814e2d0002048014080254f0090d4800a,
  0x8003f101a85c807e083e4430004b0802a0a446c00b0081d6ed00032c80ca0a6338003273d41c005a0868d0002808001391220a0809608008bf0191f4837208000e35ec83082780800d85003be08018420730002a1aaf7c008a080037301fcd8802e080044f014874801801f2e4003c080009502cd9c8002080004f080020b105b81003c08016192fdb688022252e04006e099f3800060800d87011e7c801208000e903308880460809cfd006dbc80420aa3b800b0080663b002dc8811a1a290401980800191080031d027345012a08005db2cfc10807e0806b410002ac806c2086d40020083591100007480400801bbf1293e4800c0b340c0018438e94018c08162b3000294802095401400060811641001fd08042080258d0016fc80780802fdd07cef48082080acd9004cc88014c277f0006c292768001e080038f03efec86a00805e9f0005c4800c0820f270014dc800266d040002a0800265084cdc8018,
  0x82ad8b000208805e080a65100b81480e00802fcf01b3a4841a08005570064d880040800095162960800808044510455b0801c08006d306d908803c08007eb00ab6080780821ee10001b08002080021d05c38c808a84a70800f0a9d368018c04382000646275b80044a12330003a080293f00074480720800d871468c8801808052ff0066d8801e0800b8d02112c801839cd74004408024df003b24803a01c6200038081000f0027d08006080010104eee480d6081d2430006a8809208c8851000014807008025190b4b6480502f843c00fa08b309b0000608102080112d0e822480201232ec047a0800d0304b44880400277c8001e080158f15207c803805fc740010080416500ba24806c092dc6d00000c801e3faf3800146c81e000160800083045c9c810a080305b027a6081ce080020b0087bc802e080086938e30880320892f4000cbd3fbc002a080f8590001288034080121f05e530804e03caec0084,
  0x1b357c00320805435013bb0801c08002ef2b9608802696418c00300d658c003c02870c001805eab4006008536030000d4802208000df1d3640800208216c100011c80040893bf900006c80ea02ee60002a08221e900048c8024086a5a300003c8062167f00000a0816c4f0000e4802001b01c0036080210d0299c080280800e950c8c108024022d580084080107b0d026080262f11c4026a0fd880026408005156a484880343c94b0008a4ca7fc00544e648c0032189a10000408a6015000018804802113801bc0804c3301d0a0801208001510280448008080017f19ae4c803608029a7000680802204fcd4007e080008b02de40800e135eb40010bfdf0c005a0800061080006d0fccf10218081f7b700046080340985915000018800208005b328b2a4808218b8b000540802441006828809c08007c3005670800806764000a80c611000ac17abb80080,
  0x13467c008009734c00f429be9c0026085593900009880585fc5080048397ff800140820add00020080ca081e9ef000234802c0847dd10000448016c6cbb8004e08d32d3000054800205c78800b44f61e0003605d83c059208001c94dfdf080724cdae400320800f9500173881a84c8a08006603d6bc000c08018eb00d11c800808c74f9000014801206ec60009642221c000a080026b00bee0807808001eb00867080326409340046080009d08000a744a181001a02576c0024083285b0000dc805808000f1080020901bbf501282999cc00400800d215af714803e085664b00020880400801387011b3880120a0a340038c9d4a4001008047830477b4801a230d20008e04e38400320a9ee000f6080c2bd0012dc8042254b9000221d05d4067837b3e40086091b4a700001080160801ef700567c80a80807b350002348020080032b00544c8040,
  0x800233007fa4800e080be25001dc0800615bee4000a086b903000060802c056d5800e802ae58000808007d31364c881b6270c2c00220801de1026628859602705c00100803f79012ffc803008001b10378cc802a08084610008e8803ec0eefc00520863fb3000228806036b7a80072080d081003a74802427a614001408012b50025948018092fb8900002c8006759ab800940805227000420801e080006508002a10872ad0050a1ee04007e01a37800be0802209073f448018080557900bea4801e08058f100fae080c8372bb0002229ba4c008c0b585c00ee080009508001fd03040900b607b38c0204cb57e4006a31e63001f82fd2a0001e08023270007d4800e0a74ed1000008806a71682c002008083e9003a34805e0804c1b008fb8803601fbcc0110080224b019eec80d00801087008c94810418f724004801f87400045a4a940018a746540090,
  0x8007bb9d362c807a9fb018008eba498c0060080558500459c80260541d000165551a4032c080021d0b9234812a080004708000ad9c6af90062089e099000094807808020ab005d1c80062b560800760806c5500057c8002afde28001e07060400421328d801b62883ec005236f49800660800595cff29480f6685e0001680805381001ad0801808001610a3b00806e087274007e08004a91950e8800c0888fcf000050800c080143b0fc358804c08349370008a08042058e54000e0801597002ec0807c080096b00e148802630e47c0016080327b01eed0809601d2d403320800827b4cbc08090213760005e080279d01b294807208001c911e80080de03789c019ad2dff002560800af101373480120826095000b408032080388f00a7e4800a2f5d28002a22ad5400ba08003cb08dc00801808008150530d0801e08005cb00a4f4801a27aae000720800edb229cac8010,
  0x8002ab08006f7006f61002408004bd017a48805c276ee0008805be900002080bbed0001f4803c0801e89002e048004035874000808178d50000c4801c036dbc008c1ce134003496aa7c006c1bdd3400080368b400060296f00022116ff401440804eaf0023c48006080045d003b58801408007cd0178f080280a9c800054080014b022398801e0c4a1c0038084483f0002548028080020b400d4c80660f40b0000c080082700b77881040800cb35ba510876c2bd44801e6097133100000c800e080183b0030b0800c01ff58001209087ff00001c802e08005bf6a88b8800c08007d31b5580809e081503d00070c804c5343cc0036081160300024080200c94000012081b92b0008ec80160803775004bf0800c0801ab9015858800208092ad0002d4804e08003df02cd28801608004430176648056032e6000160ca8840012080059f0220b0805002a670002a0815f9b0004548058,
  0x80015b012ba8804062e758003008007cd002d78800808205390002c8804605451c00020800d3f049c2880d008088d3001c08803e080031d02fe5480280800509007404803608000c15d93c08054080007108003a10db8e9000208041350042f4800a0800f53431700803e0808143010da48064080048101311c80320abb4800060801a8702f21c801805ceac0058081abeb001914804e080510b0003f0806804a90001c008000e901338081880710900034080031d01a8c880600801f7500b47880aa08003c70b532482b008000e900f3e483124be0d00030105a50001408002770516e8802a0d02f4001c0800e7101eb64801e0b7ae000da0800281a9658c80121ff328000608164ed000b14806408218b1000324806e080cbe900060880460800d81002b1480300806dcf0035048026080052900d52080400835a65000060804a080ac7f00ca7c80100217bc01b20805e2b0097d88678080c4eb0023688042062aac008e291858000c,
  0x32ca800b408001cf13d6c080cc08005b3022198808a042d3c01180800d6900291c8062037fa001800803c110193a0828e082ad2100031483729b10e0003c1792d80018070928002204ea2c00060801237003df8801860ca08000c0c2e2000300800047414000800c0800f3104c6f8801e080004f0625d4804808011d1000c9c803c0915e400c6daaf48007808000f10800191082cf900360800d030073ec806e773ae000243e424800120801acf0064f4800a080124100156080a208042e301c8548044358654000401ab5c00d2059bf800e408000e3054f60804e0801669005544801874baac00963961c8002008009f5001ca880c4080417705136080020e588c001c080041b107afc800e054698001008000ef25df288014082e8fd0001408022080826f000bc48078086f8210000248006080028103228080180802e790a7310819408001339485c883e80819927000fa88320,
  0x8017cb008b04801208003f117bd0080a223f02c0076080079d06015080b410378800660239dc016408b569d00001482b60800fb50079c88068080207704830880a008024c5010218806e0800dd3004f048100080009533905480620b3045d00000880ac3fdda001c801e870006e01ab9400120817321000170803c02a39800060800a75238b14800a18aab8004e5e78d40020083e39f0000d480180800d3d0bf5e480040806d9900054c807a08006a1b86b7080120800dff00217c80e2080454100e3e881380811c802a0080da5d007248831206306c012e025d78000c08009eb002000800608063ef0020d480540801ddb000cdc80240802ff9008d9480160877f71000078806c08000252886008068060070000c080028704b83880100800955053ef8802a08008dd1ec78c805a08227d5000db0801e09b19c00303f5ebc00c2099865f000010807e027cf4000a080031d004ec080360e55540056,
  0x801c5501060080480800c5f8101908090081ade3001bb08040080078d0f21f0801ea8d794001a081a8090001a0800c080025f00d048807808006fb00f98880520806403009654807e0804e8b000a68808c23416000040800edb0341588096083af3d0000cc81dc08003b313a26c8054080e5850003a480de080052f03751080900297d000168e4d9c0002026f0000fc08d41b3000038802e08016eb129c9c80080bed059000004809a0805b2b0003d8800c08048a10005708042a8c3840012080020900d8d883980806d7b00036881bc2e64000124080002b08002653149b9002608017e90478e48034028824003c02d98400d20284e8000e67cf84000608226f1000a408010361e60014408496d50000d88092080035b004b1480580cae0c00660edcd8003601e57c000e358c1000f45fab88001486cc60001008028c106f840801e0a085f700000c80181502c4006e0884f1f000038802a,
  0x8002650800481016e55001e08000e508001512e79d1000c080b9a10039d880800421a8005208000c708002a10aea15001e08049450033d88026021bec00720df118002e8eb26400540801a87012eac8036081de21000498800c629d00000eae884c01de483b2803aa0802987001e14800a031ec000a8afc230001828b0c0004e05e704000c0803cb504b4a4806e546e90007e03ceb4009a0804751001080803c0800773004638808a02682c005cc6d2f400424dc3d8018a08035a1050b5c803208000710800469021f41000604573c0010080158f01c02c8062080045d0404f081b066ad9000100800fd304f6508018021ba0007244f63401f43e581c00887314fc0092080229d0006e081d8080041b0e733080381ad58000280805cd701dd9080d8080044301878081044a604800c408004550098d08174081af5f0012d88008375a2800ca08556870000cc8032,
  0xb18b4000c121dcc00be08cd18005c130220007c0349c80002080471700eb64807808000a70800139065af501fc080012520ada480ea08015b5008bc880620800f7f0227cc805e2e33c80008100001f3afbe8800608022750027a4803462c334003e3cd46800300431980280080011b00f618809e12ebcc0286080008b08002a1025c8100ba771dd40002080668b0085d880d23e657c00280800335007eb4801426fe0c000c080580d000e54801e067468005401f750002e080575f0303fc805a080051707b7e080444b0478007608011e70012fc802a16ae08007a583a8c0040080139d02d93c80780802f27038d3c83560c1b0801d4205ee000700800acf27b5808030080007f08001912021a1001209066c005617e370003a080a061007824804208004a3095fb88056033224001c319554003e0902ea700005880f60c2a4c011a0800e211f40188076,
  0x101b2000540fa458000608000b5106a948036080021d006e40806c087d2c90000488006080079f0032f4804a17a5d800c40806c0501ca4080a4080004f04bab8801c028140003208016450395e480124f0ef800340800101080044f011851002a08076b500c504802608003d700f41080121ad6340004080032908004c10068ad005002834c0012080545f027ec080cacb7cfc007a049e3800400800b1b0019f8807a65020c01d8080124712b0ac807e0360780176080c10100046480064023e000066faffc00820800f5b00c8d080900809ba70025b0807227507c00b0085cd8b0001348118080004f046c5c82580bd96c003e0801273004ab08018080187705e8e080ee0c8814003808016150129d48036297ce80064080080502b26080301bc2400020080056500ca00819608083d5005d6c81ce0801f390d699881440809d5b002190809008000fb080046301bb11001a0802ce30011d4803a080045500bc28809e,
  0x8006f700789c80180809a2500023480d40801c8b008714801c08007130108cc801a79534001da0801d69011fcc8480038a2c000408002810162cc80180800b1106ec348020210944001e080188f1558d8801c08560cf000060803c08095270002b880240c5fa000ce080028312479c802a0eb3d0001c08029ed06583880540800859006cf0801804eae00074080269b04c1c8801808000b50abd1880340802821090ba08018080dd350001b0803607a5ec002c0808640024080d3fd0003a480040800dfd00194480201a8ba400f60734b0003a126ad4000c026a0c002c0800175052294802e06f9f0001808000e90bbb00801217c724001e08002230262e0810202664c013a080d82f002528807e0802b8d027c2c80943b5c14007e0c5b38035c02291001aa08012c10055b48034204eac00060f52c802e4083e21b000040801801d750003c08007510800755003419001c,
  0x1a57a8007cb18f7000080aaf00003a080038b5b6aac8020053764008e08008230023d0803c3d82580024080091d0b2590802004ee30001c21cf4800140801183004a30802208002bd60fbf4801e080015b08001cd05175100c808006fd00c040822c0d0518000e1388bc00880b280c003ec1b4c000340800dd5004008803008028bb001c9880322465bc001c124524002c08028bd0006ac801c0a323c007a082237f0000b883ac08026d500198082cc0f596800280800b8d001818800c08009a9008e80803c081e229001068801408000a7036920801214c4ec000a0d72980024080df010002a0805408000c1080030105fda9000c080164f16f9e0808602a5d400ee080016f00b7d8806e089f98b00004c8256080092f1fb5d0804a05090c0072080103d01e658802808d75f9000018802a0800a570058d480a27cf350001208040310018248020157c7c00124ff0880022,
  0x800305ca2234804e080009d062fe880180779880018080021d13f57880601ea5a8012233adbc00240800b29011314807008007551cb1bc80c82719f4003a080042500afc88036087ad40062080006b080015b049ce900fa53a11402307b006400480b6a8c00547042dc001e08503ad000040806a080bf71003b64808c0801b73015dac80fa0b8860016204d5ec019e0800e952e21208114080081544ce98811032f398001e0812b6b0024a48048083ab3500022c804e0873dd700005080640868f8004a1b50ec00466c5f58002487b4000086049c9c00f408005650031a4817608c484d000020809411929800e00812eef0028e88010048be800080801843082688803c06cbf000640818b8005408005091477e080200840d5f0002e08108045f5003b8080c8950001e080c208118db00011c802e080013345df808014c5523800a220081c0006,
  0xa3535400440f2714000408000f103513c800805260c000a08000c708000df0bdc1900840a74c004b2080181d2876ec80069c2750004608013c311295c801e01d4480014080005308000ef0b4461000420308800565178f400280803aeb0614f48096c5661000320263a400dc080009d08001910463d5001405f5dc02d40800e75001a4c805408002f90054b4801a08016db22949880108ccb98001e0800f2500477c800e0831e9b000110800a0802d49004dc48096b04150000e41c4d4003c080d9810039dc801e9918e0004657ae24027805d764040e0807771000d888034046320001806fb10002c080289f0024f8800a01e59400245cabdc00bc08664f3000034803408003a1004d6480260803d030080908208080026b00eac0809c440508008c7a4650002a080078b002864803c080179507871c80160801241001d28808c0800065080008b037f61007e024a0c0040,
  0x714c30014a5f5d04024e31e940007c98ddf8000808027c100be28803039998800420804d2702260c800aa26b40001208000a303855c8002b565e800c408016ed0f177080120802b4f055b0c81620807853000a68801402c000006608055c9000bfc805a0802acd0c1a80804c0800859019c08810209f19f300000c81620800c836c9ea08134080195106281880b408075b900073080120800407072ddc801015e6dc0014132cf4000a080035f08103080501c0370012a05b56c022802c1540134080019100f70c804e0816f61000398804e0196c40034080b69b001fa480080807e4100569c8036080042502f308808a08007c90867f4804608002ab039378800eaa85a4002eafc8f0000e0801a211354548006a1fa68001e0d035400660398c000600801f39027d00800c080312700cb9880780926b47000028801c2c49c00078080da23004590801808012d105f6a08012,
  0x3fa7f800300800fe900e338801c08086170002d081e2848ad40006028700007c08017b3060d68808a08022ed13b8ac80c8a7860400360802cb7001df8822e0803bb900077c80e401d63c001c02bf4400600801087153384806c3a1b5c005c0256cc00be100001320b3b0800608003b905213480181a5d34001208008dd0030308092080808d0002748016080004708001df24306101b80800125227bd08016318114003008003552bc1f480f208000438bc9c080a008580001d634bfc4015402dcfc0056080023b49c70080160801ea1044cdc8044216e14002e0802aeb030690810e27bafc01c867e774002c0710cc0064c4fd7c000e0234b8001e0c7b5c0006080329f0199c080a808720cb00011080240800dcd005888802408000c5080013d0b8ca100040c4b1800ea046bb400440804eaf0010cc805808001330800283083035024809eaa4001208003ad0043588094,
  0x801a1100223880b608088eb00a36c8058d2c8640014356894007008098b100066c80320b40b0002408585e9000038805a2323840022144f90001e0801139006b4c800208012fd027e90801e0802881000c0480b208004cf1f9e30803e0803a030009dc808208011ab034a7080960800bb7004404806e1f05f800420801d71008c8c80a00800a31030444805a057f300098d07180001c08000970cab4880543514e000a8080bd6b00153083ea0800685080069d002cdd01c80800a81012bc4800208006c50058288030092338002a080224b00e53c8088abc2c40002445de000780f96500012021a1c00480a7b0c004068a8ac009c08000a708001f31179fd000e080068303023880180800871010df88190aa8f680248081cb230004288010aa14f8002008011fb4a3ff8801858f74800c402175000084f99a0002a0d64d40004b9f01c001e064a880050,
  0x590e08001e080033b036a8c804208002e70185288038080017f08001cf00de0900300805083002938805e05c16c00ce0801511022360804003a860002672bdac000a33d740000c13606800200813a5700081880120803dbb0004fc8048085ef0f00013c800a08035810737a080f64523c4007802e6440572323ae002b00800b89007380801208dd1af00003c8014452a040046080da29000ac880140800095074680801811c8700058a19a60000c468df800269e92cc004c04b96c0002080d459006fe0802a080863900030480b202587800300475c8001a08004810160cc802408830d7000104803c652e44005e080f7d3000978809008042b5008ad8801e18d434003e0800295169900801e080274d000eec80300800de5029c14801e0800e4b01d1688022022d34013403e134054409909c00560800d2105a1488102bbe8d4002a080189b003190804c,
  0x1d0f5800660813ceb0038c4806841c14c00241114b4007e084273300057881360800653003da480180800ad9122e8c88943871ec001e0c48d8003c080082900ae60805408244d3000228802602e3cc001219ad980066080024b0233bc801c531a7400140803b2d02b3548048080036ddbf3ac802e080012508001af105c91001a080969d00083c800a05dd3800140800355c31c408006513d6c0022080006708005e7036091000e080099bb91794806a081437d000180801208007c3b7de848026080160703e0308054080021d017d08807808092a100b7688028232428001a04c75c003c0800b9b010c0c803a273ac800e04e2ea802e207c7cc03f0080018d11011480041f4994001408025e100061480a6080050b06e53880481c1cb8000c08000ef08002ab02c28100208c5cc0001c08383f30000a880b60811a950004b480b40c3cd5f0000048072082463d00007080280809fa3000900800c08346f30000788030,
  0x803c85001568833c0802ce3004a00802205f88c0066080011b015e70826c08002c5b33d88810204853c001608007ed007278800608002bd038f04802a0802f2702d7388012080006d0277a4801808001df0329948024080006b08000710b74bd0008024c04011e08054610008a0800e07213400340dfa34000e6f9e00004c336648000e0804c0700128c80b2080107300aa88800210c33400601bd94c00360e6008003a08131dd001aac80f27be0e00058084d68f000030803c08013ff125388800c08001eb08003590151e100720e91cc010a08000e312ff0881fc080044305a090846a0800529003c7c801e2e96600082027a8c00060808e6300b3708020054830003a049e84000c0800133032e7480020838011000040800c0c4258003c0858c090000b0802826946000b008002590b7700803a080147500a074807e0800e5d0099908018080055777016080020800b47001964804e0805bd50003408004,
  0x8024af002e3c8234080f67f00018481623d33c000480402700028024420004a0ccbf4100000480dc080480b000d74800e03c088001e08004450047b48052512d78005a080207d11d6e4800e0801f0d10f028802282f65c00060809d31000378803608096fd008ae4801208bb393000078801808004cd07cd28815c080011903090081460803e570070cc84b408046cf02f7b4804201de6800023720bc009410000350f714c80185387c4000c080e71700345c80420800a1f288750817a08000c716e9e48072357198002008006fb1120a880121aee2c001208e990000c0c9628001c8bd760005c080305b002588803408038d7001740801a08010f10026d4802808000b5080014b05643d00cc08c034003203fc4000040c6e88000608098bf00036c80260800097020aa08016a433c4002c06306400161ce5d000324c01bc0096209fe000820800aa9006b948212,
  0x1e89a0002a14a65400021283a8002a0803ee70005cc80100800eb7002a6c80d208009350022b0804413df78003c05045003d608001fd1f66d480a2064680002a08058f100063c80540288b401140800d7900108c8432087558002004ba28004808bcf2d000058803a60129c002c0808b0d008bf4800a2ae3280008081b98000a080314b005bd4809808a4b6d00001c800a08009890322208068080033d080083f00667100ac136a28000809072b7000038802a080091d00e63c803c0800c5b00364c8040080552700180c805608000890a0a50800c1ecba8003c08227b1000520801e5a690400e8c6c774000808099af0090a4804e08024050990e880640800ac12c826080800b72e00006029354003c21181400ae08003f1004fc0819c080215f000708801408001250923608052d445ac004408025bd00a7e48004061704017c99937c00fa0306c000aa,
  0x800b0300168c801853349c004865994c00a80d97ac00a2100010f295e008054080035f1acb68803808000894eccf8802a0819d9b0000bc80c6080006b1b9ab8801c0801f91004ad0806e02c0fc0046048708006e0802af10010648016041fa000480800fa10018908024884ad80018080568f00adb8804208052a5006924805a1d7a20001e0805d550002f4800c080163d0105cc803612e9a0000606a9140080063dfc060616a55800a808000971abca880be37a394001e01c2c0001a08003f1005a74800418585c0036080332502adf8807e0a5a5c0032080157d01e3c8804c054de00086080556f004b1c80040855c3d000054805a1e5298000c08043e701e9c08030055da000140830341000068806a778674000e0a04c7900000880ac080018d011cd0804223d9e4004e2a1dd0001e103cbc002408002ef00df74800e0802527000a108028,
  0x80038b3bf9ac80a20803c0d01c380803008003e500fd20800c0804d81001ff880562995fc00360800a7b03587080602a0f10013c0bfd780030086aae7000048885a080017f13e55c800c0801d4b00fe8c80160806e930046208018080151f08d030801e080035b103adc800c1906a4001e8e89600020920f200006080690b00e5b4805a08ebaed0000208084a689e8001c081cb3b000120800608003b30320ac8018654aec004a01b9d0002e0a3d62500000c808c08002bd00f27480a66c67500006080e5a5000474800ea5f6c8002201b114001a084aa9d00031080227d778c00f208003b93e4e78809a08005d500458480140892b0900003480dc4945d400ba154c8000aa01e6f4005e1bfa5000260e6b9400d2081b9c1000580824c08001eb06fec882d008015b52a1a988166019e540050081257d00209c8066131b90000a0b5a0400080804609035edc804c,
  0x93f8800004080010d0bf59880fe080a9b100019c806a025728002c08000d3080024104e97100480800eed272140827c0c104803ca080018d078e4c80d2080003b08000592c5291006e0a2ad5b0000148090080b495004294801cd6dd240026080138b0230f080480800065080033d07f18100e20802267041304801a08054d1002e28800408ec800054090cbe9000018800204bb84007e0803e11000f2880ee08000df08001cd0162e500060e86b00062080491900491c801c1de8540036086c64f0000488080082eebf000058801008003f1022938803c0801d21002790801e08045a300366c8074080377f0013e48010084905b00003c800810eb0c00240803fbf022e9480183035e4009a0326d000bc0801639003d18850409e29003a8080057737db60800a080153706d1dc80085ccc5c000c02770400360831a4d0001788010080040705c05880080810327004348800a0c255c009c080018d029574801e04adc0003863ffb00046,
  0x8d857100002c84ce6fa3c0001008163c7002be0808c059f48003016aa88002808028c1006e58800608004a92a951c802408053fb000b648032080ee670008e08022080c7fd000234804208e856b00001880442d5ef0002abf693c003a0811227000228804e67cd340068080008908000bf02041d000643ff30003008002b39a061080b80800c8900264080300808d010001e0800c08002592e7088800275ed44004008003a1080050900f87d002a0816025001b30805a080946d00c06c805c080cb05005ecc806a080033700abf08192080016f0766748008261df4000608103390052708010080101f0eec50802c080058f02d5988352458d840014cbeb04016c0839697000234823a030720019e081cf010003cc80300801bc5001a7c800208009ad3d5dc0801e0845a63000374807e0801d5303da3880340817e310001e0803242179c0054080050b00a6c48030080128f001294804c9fad64002a0801a51000f78805a0796bc004a,
  0x80005302e950800c08002ef2643d88060190f98004807ce48008c08009a90138d080120a4ef4046608009770035a0803296358c003a087c48000c6bd390001a056dec000c02776c0028081201d0025a48002124010001208021a11515ec801004497c000c03780c00260801393033c68801e044524000427501c0032378580007e167d2c002208000f102acc08008080115f2dac30800a0802a6b075e04804e08002dd08e98080b01ecaa000b80e0310002a080005308001fd066d8d042808002dd2ae9bc83cadc0d58008a080bbb1006f8480260c168800700802ccb00a7288006736ac4002c08231670000bc804208011450023b08016075fe4001e08039bb037ed88062080038b005584806ac00b10006e08020b1002b9c805a14a7400018098bcf9000010800c2d0a2800223ff24c007e0837de9000168802c080033b0cfe608342,
  0x3bde000f408035d500064880420809e5f00114c80440800b3f0b3794801608001e718cd8080140ba8a800040804603005010804a03ae740070080349100062480860808095000c5080540b6278008e08000fb2e203c80180803c6b01ca4c81ec089446900003c804e01d5080050080569b019238802a08423e500017c80280d9e54002a08008f93753308062071c8c001201c468000a080772d0051b48042080856f00cc9080b009c4f0006c080041b07ff48801802f7e80208081f72d0001c880a205cafc039209e2ecf000010802a080586f0003ac800a76ac28005c04a750000a080039700fe1c8008081f7330010cc814e03de900018080006d080022d024f61005c0807c930003e88022080be0700081c800e01f1d800720803a6d041c1480e409c34c00dc08005a71c4ea4807a06e650001208004e11fab6c831608004c70e592080842b30980002080141b24903480b20828c070006f08030,
  0x8004690038b080240800359023e48805e0801273390c84806c0d299c00180824f7f0001ec80388b24dc00369edc68009605c5c4001808004a307cba4800698b4e000901a15c00024080ede50025d8805408010a5003bf0800c05af2800d008008dd1b0c78802ca6b7c0001e1248ec0034080047fc6a7948018080485503ad3480c808001c9080036d01099d000608360e30003d0801c045618001a0800281063ebc800c516bfc003008003a10061b4807849e49c00220806899007368804208001bb022e2480961f79e8018008002e3035658812e0801bef000b3c81260f6620001e0800a810040b480160800e350045d880120800959012e0480420804771028a10803c080152b213d68804208000f110269c805a080026502fb20803208004b12cbdfc800c0802cad019454808e05bb18000e08702c0006027020003608ca84700005c80700800f9501fdc480080818053000484817808028ed0073a4837a,
  0x8016090763a4806e039800004093f480000e0802ae300131c8016026c28005a08011c30061bc803618ef880018040458009208069c1009dc4804202bfc000be0ad91c0002035240000c081dd5b001ad880dc04e3300050adfa500766086cbf900009c801a084bbab0000d080643a3398003001d328000608002870081fc800c080087100bbbc801208016a9008ee08060527be0003008144770006c0802a51dddc00807e26e400820802afb03aa5880440800049080004f1b30a100180755900004d19268000608122ab000114800e080bd9d001d80802a082834b0000dc809a083c2fb000318801a0803ed7003d7c80160ac60800381342b800100805e1b01a5f8801a0801edd00d37c800406daf4004a080eadf000c88800c080112704eca080300800f47003c40801007f4a0008c1e6998001004fc6800fc78a71004260355a402ba,
  0x8001a550b7ac804a2f9378000acd92fc00120800295344a0080080802b690bab308054c9ac88006aa07cc4005c080022d925eac8012080067f00c148800a08003050084e48012b60fa000aa038e4c0016080010d0596a080d20803b81039bac803e080018d08001b100c34103d20a7594000a08ad68000c08775190000308024080358f086c28803c0283500110569ff00124861918025e2217fc0042080041903046880c80808249000c98803a6fdaac002a02379000440809d97002818803a0807a1500783c80260827575000098800c49d6300012241ab40010080007f08000c110977d0068081023b00037c80a0266f0401320800d3d031b48838a0b3d6c00023bfe00007e083a18f00047c80060d75e8001c0800713002340808a0210fc002c22643c001808000b30519bc802a02f530002802aa80003c7ba278007a080002f2b8fc4801c,
  0x1b37800080803cf7018838805208008ad00803480027abe2000700800065074d008056a0300c0012080391d0152b0803c080a001005498800608c8fdd000074801c0aa80cb00000c80320806785000490801208001d302236c80fa0800a75003318820c025d6000100801511007440823008052e5003f20826e080172300687c8006056f88008c08026c9000d60805a08071cb009cac80420cb94800280800b1b00ba78803008005270bf9b88062081466500332c803a0800097a632c080aa0804b310035ec803c0dc97c002881be2c001a045c10000632173400ae0705380028080dc61003b58806229ca7c016008021c712e70c8024034b0c0036080296500090080060801a212372c4808c43178c01de080033500ace0813208047350023ac80140801b2f08a57480546bb81c009608003fb051dc0802e127854042208c7a000c608011f5003c8c801e080147514aed8803408012bf09d7d08012,
  0x8012c11a6b48808a152504002a08000112d97908004197298003c075ed000180292e0002a080004704bfb4801e081b1670000f0802684b404043c030aec008a03be98004408000c1080010f076c11002818e5e00020115c6000dc0313f800de080cb030010748050320f6c010e03f8f000760802b3304769481da0801297454fb080260800e75009e14801e256f88006a08005770046bc800644e278001a080094f002bfc805a3c3e80006c0801e3d00cc2880403413280060062d4800fe080ff4d000164802e082474b000330800e21db8c004e0809881000208813008031d50459a8803808009850039f886a279cbac005e080098f012d38800c08011d70e60d0801408019ab021ff8801c080121f0205b0803041e290009e0806c29009824800c581d1c005802c1fc001e0aa790007824648000fc652cc800142260a00064,
  0x80015d00d020802a6ff87c000818ef8403e8080385f03d89c8206080263b00092080488c7e90002a08000610800071559f6d002e080005305d96080020802ba5008e6c808408114710000f48012bab71000040800287080031d007129000855acd800d8be784800600b4b839000008801c061fb0000c080158f01423880920803599005794801c0800b9b0e414480240a641c00b41d85fc001a0804be9001388802219c86c0096024948005a080243d027a14801e080064d00532880780349f8000e4fbb3c000a072408001407a77001b00800d0f004c90825018369000300bd330004e2fc2d4000608000bf0deb288080184808001008008c3097788809c921bd0047c082c0930000588010c942180048083b45b000528805a0272f4000e080038f02c1f880a8653558000693960400180800bb900dd0c803caceafc004c0656c40002,
  0x80332b0007088026262b8c00365554d0003a081b97d00012c800c0aad9c00060d1a48001a0800655012dac803008000e3557f3c801e08de180012243fc4008e08004090086b88014080018503b200801e08107b70000f4801c798bdc00780812c71001cd480543e7c9c00607e5cac008c089cbdd00006481300801acf169494833e0961c004b60f71fc005a0800679c1fde0802208117df000234802c06745c00220800a810084c0801280217c000208013d50014d88048083f2930004b8801808913e5000088803605d19400580b3394003010bdd400240802b6902aa748068080202d0020cc802208000b3635280801a080be7f000214808e9ffe70003c0800509008a48801408016e5067ed0807067077000488492a0006808002f9080051b00ff710006081c58300014c807c29f85c004a517a08004cb1456001b008000f1080024b05c1c10140080cdd30001408190,
  0x80a7230004788124493a70028a01de3c006a080794b001d888036084bcef0003cc800604ecf00050080180704fb5080480883c3f000020801203776c0166080035b0349508038080166f08d880800a0801223006e34800806f01c0088585c9c032c080121d04c0cc808202fdf00048080040f024de080060813b1f00084c80206e3944003a2da9e00002086e8c700006480303a004c0006090e3000c408001eb824538801803c55800360801b2f006a8c800e08142db0000b080c402ae88005c04ef700004aa91d80086ada08c0016cc0c900002080044f00522480a6080a22900042081740800371007a588360080038b68023883f21afadc002208003d100f2708002080609d0019dc801c0807dad000bdc800e0800239009788802408001a301a4b0802a08003e502a56c800a507a08007a080115900208c80d81cf3c40042080006709832080300810c4b003040801c,
  0xc90be8007e0804787000f0c801a2ed588000c0800bfb001dc0800a08f2d400aa0853f150001e880b401eb30020a08000590667dc80ee0806f1f000a8080443e3488002a311114001208005fb9ef480805e12ddf400bc4ab874001c0800b8d02b6ec80260800aa90a3178801e0804fdb00978480820b0f880060080358d005418819e4456bc008608001fd05018082803439800038032f3000d60211bc000808002f9081d94805e08281cb000d6880541a8350001e0880be5000024800e080db91001d98801e080025708003f5020a7d002e071100000c6567d8000c080024b007f5081140978589000018804a08008bf2222bc80125801b000722ad16c027c30b90c001608013eb004d88803040675800a233692400060800e3b272ef88006081991900045c801a080178d001c48805406877000900805e730193f080a008007eb002910801e07f55400fe,
  0x800aab003a08800e0c1ba4d00000480c0080157d0e9f5c80d20801247078848805208176d500114c801a0803775000d3081140a8e805000008815a0ee3a400120804577003d508014080127d00245880061bb7ac00a80800b1b00f494803a0839280030033d0800848ff43005a24f7da40076086c40003c08001bb00a758800e6997b400280820a01001614801417c2c4000a0800da30118e0801e08109f70028d48054086830500006c802401995c004e063348009608172e50014048014019b8c001666acc800a83ffb5800560221d40034086fbbd0000b48020080235103b3fc8048080782b00034480420803ff1003020806c0809497003c088010080036daa0148810205e2fc00c03414b40092080001f4510008004035f58009ed74134006c080706300097482d408016551779b481140813c970000b4804808377930002ac80060a3848003e0271dc003a,
  0x80267b0158a480e40800a3d01fd14804c0805ca700041480020872e33000028803003b7e8000a080094d002afc8002083767900005080160803ba5010b84805a08001252079f08074c3338800246ce66000220800a8501373480060801b83016050801a080067f04e1248004032634001a29bc60018608000351073cc80a208018df176750811a02b2ac019e080006d931ea080720803c97002264801c0830f4000c0800e8f0027b480260b21600202314874000608016d9026bb0802c082b5b5000a48805408d78c100007080460825a9b000444800609b379300001880120db21c009608020b9012708821805db4802341d2bb000c604cacc000a0803b59000c30804808000b5049fe080600818a75000360802a0810a030005dc804e040e90006e02561c00401e048c003c09cb33100000c801209436800308f38f8000c08000652e6800802a43af04000813676c009a,
  0xa87c4000614fb10001601f464002a3ee47000020806629003a54800a0801bef0021d88006a3832400c20803c5300f65880040e0040006e081d1c1000a9480be02ea880174080006108002230ddb81010208000b5124a4c80240802e5b0016d484f2dba0b0004a08002bd01198480240800295472cb48016084949f00013880800e02b8012608006f78c9fe4804e081d23f0000e0805a0261dc00240800dd309c124801e080fbf3003248801e12ef5c0054023e84003408069e500ae3c80300813991001a6480263195700004081d4ad00067880385ec6580078084583b000118801c0860c0d000150800c082bd7d000708802c080358f02b42080421dc8c400040395c403d86eaa2c00427444e00014082ff4d000058806a08002570c948c801e080d21f0008e8839c025bf0003201bfa4000608001bb029680808a0580dc007c278604001a0c7dc000ba,
  0x8008f9005b68804e080013902b74c80022652c8007808001f30e9408801c019950002c32ed18001e382a8c001e0801b4f05c8c0808a080038f0179e48084080064705c78c81f005c0c400de973218005c08006790597708034081efc1001458802c08006df03031081004d0f7005d00804e2b0007b0800202ae4400040801d5d17403c8038080f76900010c80280800fad0761ac804ab206900084dbbe8800040800685d8cf00800e3cd7540004532404001a01eb08002475cd60002207b1d4000c080413f0470f4802c04e8ec001c01a76c00200fc34400ae0443f800be08efd1d0000248096086eb0010a801c6400b20800e5d005d18808008026cb00192880220809ca30001d48008080136700509c804c080b735000174830e08002f90fcdf083de65ad9c00340800301012bf4802008016e50015c4803604c960000cdc1b580066,
  0x6dc7c00ac105cb4049e080003b9c2df0833008001bb0d5cf0801808008dd1f104080240803b110057a8800231c51c005a0848fb9000040802a08002a100c04c80940805e9f000504800c098c4c100002480321226c8001801cdc8000a0bec2c003801e89c001e080258d001198802e0800755003bc480660800a8b03201080389f8cc0009a01f404003808070790031e4804208001510455688040080077921dd2880203c6658002808014e706f3d8804a08042f10005e4801008018d700099c8050080097704d59480280800d7901caac8002080028102d8e0803026b600004620a4a4005c0342340012065d880028083b0800e01199f8038408099cb00058081ea08d5cfd00006c82ea08000df018088806498c970001e16a4540012080153d005b50800627ac5c000e02dcc8009096d898003a1445c4006c024b6400200800f9500503c8082,
  0xb166c4008e022008003808bc97d00003880640800ab574f100802c08001b105975882080800b5100db788060032ad801b2080222500653c830a0809c01008520817c04ed18001e08001cd0a4164803a17ac48000208010790197e4800a08023a70b7de0802608010f33f0f6480060d6468005a4e3d6c004c080819d00099c800e080004929a560800a080a9df00084c801e02d5d000fe0806011000e3c81000809e9500053480127beeb0011a08005bf06420c826c67f7e401a20800133011e2080b60800b2d00223c80d20802a7304a4b08088080c293001e0080c00811da1000180803e01db8400068211580078080047f005258802808283df000ca880aa08475df00044c801c0803127001f1480840d758c0018535cec003856749400dc0b7d2c0026078e80005e20274c0008080275f0b4974802a080055d023c60804208418db000484803c0f7fb400183bd97400a8,
  0x8002f5a9259080fc082dc8b000428806c0807357006b80852c08404c90000488024080350903e3a0800208000a30800125081dcd000a18d0c80006045abc001a080134f00ae58801208003c712abd4804c080359b00a9d4800e034bd0002a024cbc00240837067000064800a08007eb055500802c08086ef000338804608000b5096354836024306c00ba0800aa90129d88018080b663002898807222ab74001206d0b000440804307001af8800c08002a10345d0800c08003e5bb3498801e51d2bc00fa1d01a80038083b00f00041880040800c77004950817cca41c800d27882c401f613c7280182080c541003c14807206656000ba0443a40016d125c00020081236500070080100807f43005820801e4932fc00084c6d740006081165f00014880280993a80024080089f07b39080480803e1d001320805c080157d068f6880d62abde4004a0802d3b04172880480801afb1de9188042,
  0x804e050058b080360804bbf02b1f4802008090c100178480120801c190038c080420800fbb050b9c800408034e1003b7c80320800b2d04d5f0800401be58001e080d3fd001a3480320941780082417384001a08004c1007d9080ae0820c930001e480d80805fe3002f7480ae984f28039012da78000608024f501115c802209d5480044080e8e1000fb084387d486000f6080ae4d00b8fc8016081d85700016880140805e1b0019a080161f8cfc0024080f2db0023c4800c2cdc240032080701901121080160800bcf1f43f4806c08009eb0279848048023d540084c2376c0030d93c8c005c0807925003d3c816e080010d1a3560801c09f73800240800943336720806e04b85400220800269028a40803614811c00123a9170003602a00c0024084bbcf0000b4804e08cff830000608014097af800b40809bcf000650807004a970033608070ab00d92c80303db95400aa,
  0x8002c5c0d81c800c7c3454000a0ad9d000080b0c00000c080135d0031d8804012ac38008a08092cb002784812e080035b02aa18811e0800bc3060edc8068087f1ad000034838e080027700f15080540330a800ba3d2684000e0800b1b012a2880480298d800f0022f8802c4083620001e08008a502c8cc80640bf2ec000e0800175012680801e15b624000a093bd00096100001357125480960804c0f000468804208bb04500002480180808d850007d4800c08006c50033e480380801b41000e24803c080051101a7d4802208001fd15c96080ae1b7b9c00b01716ec020234182002ca080005303039c817408001610800295059d25009008004810f612c8014080d60f0054a4808201dd48002c088c00003c01e54800460800a7b005a0c80261993d0001e080009508000e90d1c2d00480800dbd6b14dc81660800a1f0035e88030085668100004880b025a398001c0800f070031208048,
  0x10e098009c154420000408029f30c2a18800c08016e10024c080360800e59001f44805a0802ae300fde080965360dc002c08086c3001ed480e208003fb0244688108aef10800b00803631007f48801e080412100045480281147ec004208089db0004088024080014b014190808c08006d90067e8804841de980136939eac01ca080023b3d0a688064733b60000e0805a1700b23c805853e44c0186080e4710068e880440824a8700064080820801273001e3c80ae09702001c80ecc70003e097f34003c9a6d3c0052080006d080079d02c5690038081b6230001188048083398008a062ad4006c0802f270091fc8070193ee402d81084b40004080015b0341c480149afe2c00c00802821000a4c816c08293d10009b4801a0504800136084fd47000324804208000c70800481028d71015602becc0222080026b055f20801a080281f00136c8004159cb4000e08075070063e88006,
  0x92c1d50000108024231a78003408002390302a0801208006f700cbc480540804adb001ddc801e0805551004ed8814a08007db00206482b208107d10046e0801a567db400d634e30000600802ccb023c4080380804e9b0004d08042043bac000a0463980050241cd8003c0e88a00036032194009c080230b007fe4805430b33c011e053958002c2ef840003a0800ddb0a89b480385e666c001e0806241004160801e188464013c10404c005408010bb00135c832c241f1c023e2f4e7000600800b99002c10802008082610010708042080035f022d2480280852f730000cc80060d4e5000440bcee8009c2a851000d20573c400160803e2900ca80812008001990dd34080180911d00026080075547368c80400816e41000b1c80420802bcd01f2c08068080739301cfd08036258b840042db5300000a0598140050092a28300002c835a,
  0x8006479b25008104080021d5f6a38809432dbd000200823f1b0002b0801e0809af70001c480d8080004708001bb06188d000409dc4400140800b51009d04800a08000d3016b608044080024b112f488046080125f042cb4803cc624fc02ae0675c80048051ec800360805c510037c48046080dccf0054f080425f9934006e08008ef003bb0805a0801b3b00cd6480c6080183b0dce70803425546800180803c29008c5881b861fc1801ea4e8064000808020630018dc801c0841b9900003c805a0802c4100b1a880300e9e3800181547b800249ab8a000f002034001220a732c02580806f11000df480068801c000360804bd900032c801006579c0096081485d000948805a0800617009b1c80ce080032b01b8c880fc776740001e5c13ac000a1f959000240804a41003708802a081e8d50000b480143ab844009a07f7b800c2051544034008004491428b480f2,
  0x408480026080013d01183c800a08243bb000168800e08031430006648030a0e974007e080924100496080164cb1d4014a08001a31825e08090033c0000440800f1700128880340800d0f007830817c080130d004a9881fc024120035c0801835044878803c0800e750846d08046082ac19000ccc80e4080187d002d3c800e0ccc80005e080017b01d24480200817d0d000154801666c048004408b7ec9000050800a46602c00206a249c004e0721a000342646780006080cde70076148078080141b0045e48038080043f00509c802e080001f2809b0802a04961400060801319000db080200809eb30073f0806c072658022627587401100808d9b000974803c42ad74008408480550001b4800c0807f5b000f34800408001b1013cbc800c6228fc00360809e530087d880540803af3001500803e3aa1ec017208000950a28a080de01dae400920839e2300004081ce081809b0002e48112,
  0x31840002a4d7e240042080021d0faca880040415e0003c0800a9901864880300800407067398800c081e4f9000090801e0801c730028748060080023b0b3b148050080163907c9ac803c081068b00240480220e22a8006c08004e12624408008058ed00444086cd850001a8832a08001371f979c81980800eb9008e6c80167ca238002a0810b55003a148054080be8d00039c800208005cb0192088004080162507fef08018094740002a0803d0d00d14c800c0801ec5020f4c80060807f61002ec8803c12c33000185efc20000c08002e30c0b588054b722e0001e080dcdf004104803208006fb1888c08064081e413000198801a080b2f90040dc80b41e9bfc0022080051100b5f880140805e75009a3080720811ecd000c7c8250082d0790003248018080044f25f20c803c04b594034a01b530004e08015d71f32dc816e274208003a08001b108003ad00a045004e0412080104080ec5100082080220b6ab40012,
  0x825f0700016880360800a7f002bbc801ec09120003c0805d41011fb8801e02fc6400140535dc0036080baa3000f688370171d68038601a194001c080061f7b28ec8006112788003c08082310006308018084aac5000300800208002ab0055dc801208005d50800617005a69007008277d90002588008093a780004080076d35af60801a08085090007fc800607ad20000603965c00522155b00008d3ac2000521a7414003858212400340801e89003354800e08119cb0000f88082080c211003dbc8018080009d0cb1e4801e3629e8001408010930256d08108080052f27a22080060af36c002408108af000164813c3530f400c20800955004d508634066c4800da0800773cbaa34804811453c010c081624f001be48054c00f3c000e03f8f8001803bf18007008036050066d8800812c9080010368358003e0a2737500001480400800a310ced548026,
  0x80364f00044482a003243c02720800f5303476081b6080011b080024b01996500280800a9303180c802c37645c003a08002ab034a58800c08001eb1038c0802a0800239019e6c801439db940022080010d0800175010981003201e56c00424386e8004e08100610006bc8042343358000c1000061085a2080eeb2548c00023996800070080002508001c9097da10030043bc001a40534a800a80808759005f5880060800cf7037cec807846b834000808002230516a48024076094004862b13c00522aba60033c844248042c080100f01dcd0803208126c004804d2c400340e1e7c00080800265039f9480840c62fb900000480248ddab40018c3383c00122bafc0000414b3c8005a09c87c100000c809681262800140803991000670805404d708002410000c105a4408010080017ba885e080b4080244306bf58804a046e64000a07b0300024,
  0x802a2f0877988074080015b00eb008022080079f0022a4803208003fd027f08823a21853c01da080007f161c9080040e0b68001e080025f0200048042080016106f708802c024a70001c0801acf002f5880d408002e30168d0804208037a900e5948018081165d000e448102080030106d44882ee8f80f401660cb79000540ae018001e1bf114000c0803a4b00a3a480540800047080006b17b735000c5c2f74000c020a0c000c0800481054b3480440800e951ba30c80e212fd0802903095c8001208032b70031fc808e08009711dd408800e91ca74000a080059f03c198801a211afc01440801d3500101c803c0802b7b03db4c8004080ea6d0002ac8012080258d0007088012080005911af24801412a54c00a60802cad0097b080060bac0c003208ae40f0000a080220b2fbc003098de64005008063ef003ca4812c8063a400fa08000df025ef0803c080eacb0004f8800c080c349000d80813e,
  0x800d2150f6a88028080017f052e48800202edd40036090de81000038800a78a6ec005408000f1937f1480140800b3f2ace3c803408012d100126c8014d7c30c007e0800f0d0020a88072085409500004c80120882fbd00016080300916400028031a10002008248e30001108024080468d01b47880be11e8b4006608245390001e080020dc3cc02d00801d7b00117480a006a86c008053a1c4000c0804c0d007b0481140e3284001608005bfbd77708036a48c8c0030080904f00131480300a0b54002612b0f8009605926c01a4089b4e500003482940803fcd00a84c80a603987000380800f0718ce008064026d18002a07cf2c00063b96b800a2080005908000e509a345000e0806f1f000b08805e2d09fc0048081333900297c82c60800059080006507ada10072080c70d001a2480040c65c4003e080f667000208801c080020b21270080721d7f3c00d4080f35b0009bc8046,
  0x80188f00180c8024088104007e10001cd040128800208033a3002df480a80306c4004e080173320ef88808408002cf08002dd015b81002a080141b01a9fc80160800241019800801a080065544942c800a0800305004b7880d408003fd0267d0801e080215f040f1c80a64c5f7800de0804d2f004d1c803e0a5eda3000010817808065ad00eb2081e601eb3401501effb4004ac2a6e000420803e05002d64800a080017b098d788066030414018c427eb40128081577b00266c800a09fa80002603bd74003c08123410037f480a6086ee85000150808477bcf8002008015d7019a48805a92b13c001e080580f001dc88006275d04002a03eb480030080010f080017f141db900420807d770039ec801e08105e3000d588028add43800060883ec001e080425b001c20808c082ef330006b8804e0948bbb00001c809a1f834802d6951fe401801754ac013202887803fccb0310002c,
  0xb206d401ac0244b404c8082fd17000094801c080031301752c8030064014001e0d5228000e0800443008dd4803a08000290605888060080415902be78801a080095f04cd2c80100801a510d12a4800c18a674002608001012b8220800c08001cd2905e880100802ea302ec68800c08039a1006bd0800c0f1128006c02c2e0003c02b90800720802dd30129b4801a092d10002808002ef0882c0808c08000c703fea8812c080bae3001db080b41764980180081d9ef001058801008000471c4238807222a19c00440cc65130000048028083a48700009c802a080480101f848805008001fdd2f658808808001a508003ad02b5490066722304002a0806f17001cf8808c1bfd90034ed70014005808090e9003fe4802a0801b41000870800c0816f7f0000a88020583e980010080203300331880905be048001808005b31c3cc880060800f0d0014f4805a0821b450000d8800808034010028d8802a5e33e40004,
  0x809f2f0063d080a008235bd000090801e17031c029461f494001402276c0006080f679005368801e0830a4f0003f480700802d7103447c803e6696e00120082caad0006e08018080486d0007f082620803c97001b84802c081e9bb0016b480160bb788005a0438b4000208002596b227080d809e3000016080035f00954c803002d894000698e878000e080c2930027dc806a16b88801b86fc878012c75379002760804f6700a9fc8036bebc58008ebb7c0400fc0671f4005628715800249eb0f000180fbb6000060bffaaf000004808208051a1000390801808010e7018d20802ab583e400180372cc000e3467c0003c0803e29005ff8801e080263f079ffc8016080002b08000bf0f10e100f218e914026a522c680064bcfca0001808000433190b0801e0800db70187ec8024080052f033e64803c08217c000e1000067041fd8803a,
  0x8019c70020a8801c080c0d90016e0800210a05400ee05b380000c814bd8002065a20800de08002e707bab4802e08008e1002fd080da036884007008000e301692c801e0675c0000e0811aa10001dc80640ab4440056080138706ef5082a60654ec00be08000c1080017b0e3029000c7a7150004e02e314009008002cf0792e48030080161900918c803208000a70c7330802208063d90051e48014092d2c0024082aaed00062c801c08001330405e4805a09414430000308056080040f033664803cb1514c0036080046366172082161e17b4024a080052f01416081e0080098900a860805401c3f8000682e5dc000c0496ec00da080336b0017e08006442a9c000a0803551021300803208008ad05cd34801008069c5013c2c800802534c002a080f599000c58800a08894f10000b4822e08006cd51aea881260819d870000e4802608013f30bda10800c087ec8007608019db107c64803e,
  0x80e1bf0014d0802402cf2801ac01bd30001e0810be5000284801c266ed4002607e29001000810015001e30815c097cf802420803631012ebc80c0057cdc01a4081d5ff00074c800c08ca5c7000074802e0800871697968800c0801931015120806e08066eb01469c80a20586c0000a0855e5500005480380addf4004608000c1a70fd08026086dc3700004c800408009432c84c480d8030c8400061579e00060d990e004c80800a1f003a50803c08011ab01acb8801455d710007c841a28014c08033eb000aa0800a084fcd300003c803c01c854004a1c538001de080da0b0001ec808c53ca34000608003f1013720800ac32e8c005425848c00140800305102434800c9c107c006038bbd4001672f5e8005c0806d7b000b0082b80801b73000f5080220800a8b00a38c804e8e9dd0001408001b12d01a882f89a3188007e02643c0002,
  0x7ee6d4001c0807835001bb480083c88f400e408020ff0097ac821605da5801fe080329900e80480109d77fc0060078ad4001a243da8000c1fb640003a080142f09d56c800c08008230054fc804808001c9014c34801a0800dab5839f0808a08224a10004f4806a086706d00013880780e8ae8000608014bd02801480da080074b002c68806430c39000560871e1300011c8094080023b008fdc80aa0806bff00248880603e255800a60a22f4009005069406ce274ca000a00f6ae00030b18880001a0800283014714804006b2d400840804bb50003fc80fc0801ab100ea5480660801ddb0fba00800e0800371080062300493d00064e60c8004e08002bd0bf13480120566a8003c0800cc771bba08004ac75f8005a080cfc500027c80680b792c004208017c90032308072080008902c6d4802808002570800329008bbd000e02c54000120800727014ec4802a080034706eea8813c,
  0x80df130010a48206d869a0038e1c1a8400184008fc000c0800f6b40a0648038080b8cd008fd480282dfe4c006e080006b05ef6081480800b5d008010808cada51800240801d210008b0802e08006d39b051480aa197a800046080099b0143ac8002080092300d9f08024048188007e3b43ac00941a3064001a0fffb0009a0800dd5002e5c800808001fd0a684c80280802e5b00074480682042ec00280803f7900039c83da1c9dc8000c6c31900024080ed59000aa880ac0f5190001e0800281008214802a08004c10067e0800c0807f870012d8801a0804c7900350c8034065214004808006f7009a14801203a51801380314b801d635461400360808d2300593080a20808233006a5480660800095030c20804c8730d800240d02c0004205f6f400321041b80022080006d02112c81206a8e040050b077c4002a1713e0001e,
  0x2ce30009a5d4cd4007a0800f6b013858807808000b507a648801801ceb80082080051b01425c82de080616f006cc883f426c4600090080074f3f2e8080e00801df50050c081540800e8f002178800e08034f1000a9c807e08008bdc17c00804237dfe4006a080098500bec880145e628000045285580030080d2170005b8800c01e600007208005e73084e4801a08012fd14c498800a0315cc003608024bb000978803808099c70001a88004080387d02c7f080421df64c00300fe5d4003208085e1000638801e0804a8702f6bc82ec08002ab03ad7c81b008000a302201482720800de700ecb08072080193300146c80ba30174800600800679053b18803009feff10000088030080297500692880b20800b3f059f94803c081227500441c801e371ee0000c0800593bd6528800e080006b0592e4801c1a4954003221b210001208024b507c84480460ab72000180820489000510801208010c10633cc8030,
  0x8dcfa00024080df55005ed8800c0802dc502d880804e019a1400722bab00007235a3dc00600805c8901000c804c0351240008080022300d024803608004eb01bb3880160809401001d0480420787f8003608000d308000df1fd3ad401e084b49f000030801e0829321000354801a0e5d80003408053230143588002082cac000406b0f40006080009508000ad0fa201004208007e102592c80a20bb278001e0e3c34003c0803bb9047e2c8066080665b005aa88158064da80072080125f0226ac82580456f40084080114500b35480cc08245b90003dc830446fadc000c09123c00560828d5d000298804c068d900012d26ce400fc08024670dd60480c63acb48005c0800ffd001190806408344470000a8802c0df8500046080486b035b2c809808005d101237c80220853d7f000090804e082df79000054810e08013572450e8807808535af000048803227f10c00166f4db80014,
  0x7214c00010080195b0277e0803e081f1630013e480de080b03f00a978813c0800761da6b5085cc0809f3b000338811208000e9059ff480861acb78000cbb03d00006080443b01ef8c806c0800ec330ff9480220816ef5001a2880240800407005220802408be049000048808604cc64000a2ce158003c062c4000200dfc00002880ccd0008063c730000a0800097070c5c810e0d5780002c080ecf50003c88016080004710c38c806c0800287258984803e0800d4f0255b8804208021730580ac804e074d28000a0802a6d000f84806e04c46802140800209095b5084dc08097430022e8824a08009430038f4803013317c00aa081b9790000b0800602ab9c00460803a5b016488803c19176000380800cfb00ee70800a08001b1787134801408000a304252c80180811449000434802e080006103220880180800373867a08802c382760000c8fa908001c49ee100032080215b00439c8006,
  0x8003d100a2a8804e0800043080058f035cad0006080076d08694080500802be703a1e0803a0ee73400ce179b30007e08035b700e444810e0800a1316187881360833ded000354801a08026b3009cb8806c080007f02f7808034080016100e35880509e06d802984b913800e6ad1b54001c05a00c00f6080013908007cf00c7f900744f915000580800f6b0143408258b8a7300014071d0800060bf9440010080071f00d8fc80420fc738003e0cc591d000004800601dad00108080022301276080161b88bc007e0801a87001608807255ce84008a080597b00eb8083780829fe9000a50802008002ab01fa308118026e2000201aa760007e6ffc5c001814159c00a01c6a64006c08003d100b85c803808031a90056b4801808004cf1639e480120800355007648801804c8b800064f6dd4001ec7e3e0001208033fd0017cc80340340bc00440800dcd014e6c8006,
  0x8000a308008c3018ee900500840ec10002a8801e0800f4d00607c80220800905002f288026080015b04d614801c0802c3902ecd48066024648001203465c00260800191093358802e08001fd008f648042080005304990880120800649004dc480b40805707000f54805a080050b853668808c0800655003ef0805e0800f3100c1ec800c08115f100027c805a33dc0800420800191015a2c802abce1d0001a080380b023084802e088003b0000c0802c075cb800101bc7f80006a4e23c009e08154ab001100806a08149b100014482b2080b855002bf8866608129af001d34803e08007db00448080060800f4f09a90c800c080510d00398c801004ce84001e0800305b39100803680e9140048080016f4422cc806208006b95845c0804c0810f070016c880060858e9b00009c805a7cb678002c0801567297230806607cf9c0012080fbc50000e08006333c640006080cf370001b8802a022e2c005a080008308000ef0ef9810030083fe000dc,
  0x800557003648802a055f5c004a08001375c33b080663f109c000483a36c00ae08106010014408014080a80500036880160802a1305436c802a02d2e8003020c8f8002c1aec600028097fb00080082543f00031080a0080148d31bb108098046ba0003609c47c0066080074b85ca78819e085bf210000c4801008046c904034480f807735c043e08005a72a3c208088080e61d0011d0815846c9a0000608004eb006d9c801c5c5be4001e08000df020be080484aae70002a08002b3015f9c804e080013921fde08098080476f000c108010080038b004050801e081a19b000804804208001a308001cd035eb100a804140000626b428400700809ded0001ec805603b5d0006608e6ac00be08001fd28eee8804408030230123208088132990013a0800a491ef93483a85e8a0403c608099f1000280801e219b8400040811539000f0c80380a29a510000148072200a680010,
  0x4edfdc00ea08396ad00008081f60801669000dbc800617ef08004a051d340006080341b0008988094080b609007a408020083d3d9000280802a037d2400340809c65006e4c8008080118d00484c802a01c7e000b2379e3c004e152520002610e9d4007c080017b02baf4801a8103b800880800df3006378801408001b716a87081541db9080342080147125ad0c835604a108003a0a3aac002a082a74300009080620457540028080775f000294803c080065b0049d48026080163306c6988016080010702bb24807206c19800440803bc3002a208024029c08000c0816ecd000140803c080017f0228588004c13bc000183000003aa2890800208103210000dc803601b2e000e4b91f08010617ad740014080fb1700014c815c080187f00ee3c820408007519c32fc84d802b5e400020839dc10001908058080015b051f00803c08009556dfc98800c2553f0000c,
  0x80303700210080925a2a940190080014b040434835698a110000a267e7c001a100fb8004019e4680290081370f0031d880120e0b7c000a08000c5080018d037111001e08001b708003730188dd004a0800f0b002aa080120807d3300274c806c0800acf02ebec800a0803b110020108092573e5400a86c1dfc00a6080085d08d690802c0319b80010323d48007408424450000b080e20295a4005a0801bbf17b6c88036080016f1d36948036cc3a20005404df8800140821d3f000bb08094041d4800021aa31c00660849ef1000368802202640c0002b22b9000840808e79003898806a08018f50012b480fc0800f5900189c823445986402ac0beefc016208001d30bd28880380aaf70f000008805a732ee400168f7e880044080122b0974208006ac7f0c001208008710263308058080e800008409090003c4c0c580018080241901e7d880ba,
  0x800f6709c8e8803e08062410012ac80cc080071f4c351c807202cd70008e0a6644001818f594001a08000e3080010121953100700827f7100057080aa089262700001c808e0721e000da080b65f00028c81ba21a6c8007808001d300bfe8827e07315c00060801a2105aec0809a7d013c008a15bd7800840aa010004e03b4840198024444000e0800ae7014638805808003e56cdd88807808003fd19a2f8802c69da90000609d6e67000014804e03d138004008008230ab348805c171c50005a0800239948ecc809608000e502f590822008028bb00f570802c08aa8c700005882942a2230020411f728002a0a8df4001c080049d0404f4806608006ad01d3d0800c0267d80030080003508000c7141f1900480ba7c80056b83a2c0192019898002a3a3e2c00060863a990000f88010080022d0957a8801806fd9800d20800c771931f48018bb0824002a,
  0x80006508000d302d57d0006061f380014618ee0002e3c56ac001a080085301e7d0801c0368280090137a48003e0807d5901270481eaaf555800560bdc7c0028080003b080006d1abc7500020813b2f00173880462c442c000c8101bc0090243684020a08038dd003930803608014e30a4b448032c47180004c342498002c080061f22a4b080ae08010c901d504808e1ec55800a80802e01043d888054085e109000060804480c398013e01c79c021c999604000c0539440004020e7400a408010b1023f5c801008782f90000548042080692f007008804e0c94a4000c028e24005c3c5b24010204fad8019008000e908004b10217c9002c75fe3002b20800083080036d0342d5001c04dc3400420801f9d005070803608028030007748056081ca0b0006988064190110001e3419dc0054149ff4004e080c9190002d080e008001990704b08004,
  0x32b68000fe0834a0b000074800401b08400862f0570006a0800c410364bc80e0091d8c01d40bc9e400ee3ea7c8013a080b07b000e3c807008120d7001ecc803009eacc0080bcb4fc00ea0b1d1000b83000003cf0160806605ed1c00b408001f7a81614804406347c01180acb6c005c08025e100bc84800a08000df0c6c7880ea09465c009608075a701003880320831cf30000d48012080013303e0e0806408012b30181f8826a0687cc006808007e100c4dc8030082a8d10002fc800c0800e2100a15c804c08033a3015edc83fe08004fd32f76880781693a800160217440006080095500f7808002c18ae40046080267b02d99080da080296f01d63c80120800059057ce8824608038cf016db4808a1aad18000a086c4c000c089668f00003c80480800ffd032b1480240801e17146fdc8006080024102bab8804a11d01c002e08011a7008388809208026150075bc8160,
  0x1f7fc01f201a6f00022055a1c0012081bc350009d8800e0800ffb05d1cc8076302a600188080224b0008f0807808027e30c2860833a0802291005a3c80969dfbc0001208000fb04ecfc8050080c71b00025c8004037a3400480800ce301488c801a0f2ad00004080115f0051a8801a08807c000c34354c0088b8f1340006080006d03654080264f963c002a042ee000460802b330008648074080013d05b61c8016080538f004e0080840804a5d00e1a880622bcea400f008005cf045f1c817a09b6e002c808001af12c450800c046968001a08004fd012bec80160802c690011888026152b4c00782b7adc00540800b5d0059e4803c0801edd047a5c816e080702700082082a00905f490000208016080013301db2c80180801a11001f74801411612c00ac2e863c000c319eb4002608008410d66a080347ec85800d808001670111d8802c0804cf10015708058,
  0x200000745510cc05a1e6990000e080360707552481740809c970009148226080008324d80080da07937c0058085523b0000b4803c0ac404006801c4cc004c08006a11adf9c80320804643007be8800c08004550af7c0802aa1b3cc0076080b213000600806208003710206d480940b8464003208011a700263080f4027318014c0a1b7b900001080d8426f8000520802d6501c0ec808404a6f4004e163b78000808005c910218880340800c951842c0800c08012c112c678801e01a844000608120b30001e0813401d00801f008000c7080016f058d2900c239e8fc02d402a8c400440da444001808002dd080035901658d005e26071800020800233009de4807008007c380ff0480240802fcf002c7c806608004451f248080321d027c0022080217d009a68801475c35000640808bfd001938801e080139d002c34806c862f5c00240354b40056023660008a0800943005024824c,
  0x40845800101a335800620800f3109ea9481a402398c007c080003508001c9079135001e100008b078d08806204e21401380d354c05aa08351e50004508006080452b0003e48050080119b001c3c800c082c1a70001f4800c080828500f644804224c3d0000605d554000a0804681000bd0800e7c99cc00c40803a15016014800e0801945019750803608011d100230c80120800c25095740817a08040450138348034032154004e0800527491778802008a538f000028800a4ed5cc001202865000020df9940012080c133004e28802e2a23f40078570dec005408005ad043bcc830208023dd09059084a853bce0001e03825c00300811129001e9c802a08002330800419011fd1002a046254004e08008dd0ac080800292d8d4004e08003012c7c20800a2d4e8400140800e17015be480402f8e0c0018135384001a021ec0000603889c001e080013d01cb88803a,
  0x801337065a88827036465800c408000250b2aa08042022a4c00320801df50096c880160ba984000c0801357048b94801e037ea8002c0c47e00018080e4230065b0801608005990efa6c80420800047368d0081e05a2940006c5c9328002a08000c52f439c800c0b55e40008cb929c0040083b01700005480266e85a0004602cf1c000206325000223cdd4c001a07a6d80184cd761001be982c0c008403d9dc004e0801b0500f7108534081c4410003988004083121f00048081160800f43210f8c800a73fd40002a07a0f4001805ba34006008001a5030dbc80ae080d991000420802c0816e410025788016080016f044394800801e5bc006404344c0012080028103426080260825caf00011c800a08049df035040805a16d8bc000e08007eb04fc7080240e6a38008404c9a00016080642b00075c80300801f0f017dcc800e,
  0x815eef0002a0808c0803cf1005eb8803408077ef0001e080261a7a9c006a0804bb501d3408044081b5d70016288102100001f35850481f26a327001ba0eb9ec002610bb3000be3db69c00f23ddfb000528cc0dc001408011c50027148006080016101aca880340802717015270806c03f2b8000c0800d3f2c1780805408000b308003130a18f9001808003711b64c880740b5ac000d80253f000ca0800b9b60ddf4824e05c42003e8080f9cd002190811008044ab00679080100836a25000690806608007b58682fc8008080863f00049c804e2b50b800280801fe1001098812603bff40182029b48004608041b7001d7c800208003a90a6748808e19fddc0044080808d00aa1480462597e8000208042530025dc801608001c108002570139f9004a0cd54c008808009eb02a69c8026413fd800840800e750bebd0804c633648003e34238c007e080004703a9c083c60803d1b00100c8096,
  0x800a3d9fd35c802416340400602445e4009c11180400a83ec0940092023b48005408061130002b0808e3d845c00a40853a7700004c807e08031db028370803a080010d04308c807408003df01e634803a08001a50800301008d6100b6080541100085480d078b39400e408003c7044f3482f008c4a4005201b1c8000e0800ac102c4a480063ba9e000120b461c0012b602d8019808018d7006f8880240831a0004601e234004208002dda8f75080c0146850004208000df0256a4801a080063d002c7880460942e7300000c810a080d6800040f62d0000e080a65d00032c8022022590006008004eb005790802a08006bb004e8480a802f9c4012c0295bc014a02a9c001c8080f5d1000810819a080238f0df5dc8010081499900102c80680805a0d0002d480040800923852bdc80020c7d80001e08069d300080c800c0800e2f0021a48052be54980054,
  0x21f4800025e4b640064080490d00d434800813b44c00660812500034080130d01be588102082644d00051c802414298c00388c9dec006408010f33be74c801a1b46d000220800e3b001c148074080049300727480ac080010d08003f104afdd01341c226c047e08008e10408a8808414928000380801877015f10805e08007bb00f51c80140806c77002f9c81184d8044000807de24001218a4c8000a080006d080055d072b35001e08041bd002358801a080cf9b00349c80067e25e8005e4b89f4000802c06c00760800c111a2980802c08a1e8000a0800e17003384805408001cf55edd480140802e030a2e6c8060026414005a2346b00096080079d76a62c8028078e0402cc081fae90000dc83a00801279009ce4809c08005770d977c8054082cc2100081c800e0bc380004e068f9c002a40f550002408070cf005c18806009f8d800ae129ab40040,
  0x801d1b03c914813c08759fb0000b480125a2130003253ec5400160d7dc000182f271000d808003cb01ad60803c1a66e80012080061f535d94800608003b301a7d8803c75aa40002420df780048047da8005c2968300028394b600036080eac500075c809075062400060804dc9000d38806e08062d7000b9c80b808041110011ac800c0820a890005c4806e02c0c8003608001015817ec81da0801d750207988154080059308005ab004d41001e081bd93000144801a080161b00371080280800287205200800c06a2480066091a4c00668897700006082033b00038482ba0328d0004808024d7007e40803a0802eb10012b4802a0800e9b0165a8800c08007792cdae0801e3786b40002080204700092080640802419010b488062835184033a08002939a7ca080540800427016818801a55cffc002a0801d890045b0808a08033670475c480040802fdd0056c4804208000b306f510800c,
  0x800119a17310800c080aa47005968801008001b1080064700dbd9000e081816d00032c80760d59f0001208000e527674480326f5ab8002a04340c0094086574003e0fd87002bc132d0800b0023eb80160080132d035ef882480816fc9000aa8801e0204ac00240801f011124d4802a0802cad0925d08028d34e20004e08015c50020948008524d4400220789f0009c08001e708002d7008a79002003ee18005e080004308001eb0f3dbd00140801f4b00096480940801c2d007efc826408035090099b4801e0823e55001218800e3f247c0040089ffe9000024803208004d501c658804604a2d4000201a0c800120345d400240800cc701d9ec800a080146f00ae78800244b2a4007608021e9051af8816408000c701f0a082880b3050005a0800f4d00199c812cae7c1c024c08022a300715c801201b8f8004008bb103000018809e02f224000a0812f770001688050142be80036,
  0x8001f304fc208050080011b00f10081420810b8300407481bc04ed1401c808000b50e5e8483fe080023b00bd58800a0a9b0c001a080045d02cd10802808091f9008fa0800203940400540808491012cac801e7ea318002e926bd4004e080002531f500803c080080f067c6880500db33800485eefe80166083719300035480500abcbc0040083cf67000054805002613400060842f3d00004080280800773068c10806e0800b293ac52c800c080025101129c801608001f7033e70800c08000e9032568807e081391500030c8002121198008808004812c94d8811a0800be94bb61c825805984400440c84ae900000481b40806221004bcc8126080474b00049882f4080024b15ba60801808d627100003080c80800ec306dde0802e08017cb0394448030080041902ec44803208011c3001240800c0c4168002404eb60000a0800a7f00bd2480140807f6d000974802a080006b08001c106655100060644140006080062b00266880e4,
  0x4a2b000ec0cc53803fa085533f0000cc8018020d6c0006037128003e081f7e9000a3c801608001df2d0c00802a080013908004090322d5000615a0e0007ad41f44007629e8c0006201d1ec000a1b5fb8003c12f5d00006080027705edf4806e068408000608090af0001cc80beb09a00006c26f478010a0800fa1111ea4808a08002570f0200800a78b91c0006080035b011460802008001af0800515008de1009a05091c00a813823400d408065a5000304818a0f98a0000c08008f90081d8803c0800251080035500c7b100261212dc006a080550d01dd90803c0800b290014e8805001b518015c0800d4f03f26081fe0804025000df4821061e07c00040806c8f001d6480a8080011b2c72948030080c473004f74800c03629400024917100054080018d5ad6b8806413fc800002367fcc0018080236b004334802e05cfd0008c766588001c,
  0xce27d0002a080028300de6c80020802ac5023428803008025b10453588046080f5950014dc801208165950006a880180271f8000608013af006b0480b408000df043ee480cc08000c102d5ac80440343b4000a08000670881d0802038e3d000d008008e986d0308596050dd400820801c450500a080260653a4002804f6d4003c085da2d000234805025ca54000a092d5410000188038118178001803ff68002a0801159001aa48036d37d5800220804a03012a8c81040612bc00de08004cf51469081ae359d3c003c01e1a4000c0802d1d000e1c800208001f3007a008004080014b08002770bd4c90014080010101861080408af5d0001a08005c900367c80968823b0025e082a2690006d48022080375d00075080020a31ec0058080f9a3000dec801e055200000c0838a4d0002588018080221b00feb880300802ce10124988050b83c7802b80801dc5000e6880063ce98c0046,
  0x80163300de9080180800761cfbd00802a08023c9000c548054080049300ec1c802a052ad0003010b3900002081b09d0001cc80a8087a4f1000094803c08005270b4b5c800abbaf7000b40996a1b000018802a2b508400a40b5c9c00220225a8003215df3c00b808008710298d4801e080823f001398805c0814363000ca082bc08006c5051258802c0805917005b70805208011a116c344801e080035f0889508050080667d0129d0805876716000180800c89059bb081041bbe78003408000df08cc40805408003a9167fe88018080059f40def880b0031e280052022d1c0188080529d002e4c80120808cf3008c50859a33a18c0010080045d469ac4808a01f668000c0801bd1001ef08012081f0b50000fc80180324fc003c080016f04035c802610295800a803b5180162140534010283f900001208476d10001c4805a08048ef00c568804064d4780066ce013c0036,
  0xfbe6800860838b4300004480be080bfad009a5081e20c907c004e080047f00673080460a311e700000c803808001bb0bb5ac80c6adcdf800460800107061cd4800608008bf5a117080fc851ad800084067d8001016ace80056080091d0b6ef4801608021fb00a110801a31df840096080194900dab080340c2ad803a402d62000067b9f7c000c0803413045e5c80760800655b75130818c0b4df800900800d8b03421882f406453000300800a99c1bc308008100001708000496232c100040801645001818802c09ae5970000208024087e07f000038807e030c6400360803925000ef0807e0802467000b2c80160800053136998801402ace000760802807004f74804e080044f0065e880144aa410001609281eb00003c800e0803a0303f6e8847a0800a630029cc8264082ec2b00018480a816df8c017e08006231ea7a080500800f170236c08046080fbc5000774802a08020511351e080080b78f00010,
  0x804bbb001fc48006081e353000190808e08031ed03099c809c08002a562d954803c091404000608242e1000108800885d138000a04a0dc016e414e58000c080052f07e54080661be91c00f608017cb01a508800601cfbc0014080015d03f79c80420800c2f0dc370803c095498003a080b819000864841408182210028d48074023d7c0082080016f02163080562f4a3400100874fd50000b48048046374001a0807f15005fc080160801efd0070bc80c208002d70267708018080ae7100bc60801808082810037d08034564e28016e0dc26c00260800fa10044e0804217a76c001201ddc8001e6fc224006a08001c10511c8800c08018d9001b30802c086227b000088803c080433300ec00817a79a224004c3d0bb4001a0d33400006029554000a04f560003c080b2b70001688032d3372c02da08000b501bd50806c5b1268000c72c3600054,
  0x7c0be400240f8cc40008082c9810002148042424d6000d60806c6700140480026c2ef0000a1d8c5c00620802f4b03e75880482562f800b20d062c0006080003d1a1978800e0800bb900802c802e448aa0008cc0656800180817249000158802a08003010056fc80120800115010fa0805a29dcec0166080008b0800097079861009e70a7bc00664872b800729c36a400b201d7f001c8089fccd0000c082f008005c97d06e0807c080082702da6880ec0e1d70014e082374003808008e9015eb4801c0a7edd700000c802008006a310956480349555e4001e0816d75000198801a08001b10de1dc80100aa88c00140800cf101a854803608021f5007280801608001af009984808652830801800800a750d55f8808e08000e30800119360895003e080368b000c50838208001b111dce4801408fe6c01a2080177700174080e6080179b004f7c8024080116936340c802408052ab001b1c8054,
  0x802593035360802208d2dc0024080165500381c803c189c0c009c068cf400120800107080032b08b14100062dc69c0062080a1750070908088080095500696080fc47443800fe0734d4010c08027b30d9764808a65d24001260804b3b00bab48294080c547000414803608000652e2c6080f003438000480802531000ff0802608016f9001ef4800406339c001a05dff800660800b5d00d87c80360aaab000180828c4b0007008252080060d0c217480c008021fb008c5c805e0ce16001dc0801b0503e3d880123c63f40024b6e62400641b0d5c000e0809ebd0001d880463063540006083ead100048080020b3024004008004cf1f0794800e0555e0000a08000b308002ef02ff6500020264f80346080b8930007a4802408002bd006ccc80244b963c001e45a650004a034e5c004c094f5c04c808004555dde9c8128080157d00be648048906f74004c,
  0x1266a4002417784400820808b00266080014b011d04817208002c59bc4c0831a0b8744003c08052e500d10c800a6f9a80000c0919d6b0000188024080011b01f8608012088352b00011480022793b8002208685c10000e4801a080136700898080340800bdd0076f8803c080366d0028e080f85a1c7000a00467d000303bab700014080013908001b709b159002a043594005e0803491032508808c17c740005a080f93b00020c800a08153e30000a8804a080553900121c82be0800cc7001478834808059d1005348823a11d2e4000a3817b0004817d9c00048080857b002af0803277f2c4000a08062a50004c88044098ab00010080217d0006f0800c0800e3b04cab8806208029f306b26c80be08bba4d000018803e080758b00d69c812c08038410006f48004080003508007d306c81d4018686f340006b52720004e3c420c00140800b23642e9c808208015d7010b7880146047500048,
  0x8000650800125048901000e0c775dd00000480160800bfb005e38804820dd080014080046902ba00801002b860008c080c7570005a8801685d52c00840800df353ffdc805a080067916d76080561936fc003c04b46c000c080694f0018ec801c080d04b002d0c805c08012b33b5de480040800617010cbc8026430ba0005808007e10775b08050080894d014690810c08005090077e8870808327eb0001088174100000784e400807a08044230006948006045500001008005ab0c70e08024080006503d4288002607eac00422ebcd000a0815eb00072080150b000bac801a0e03c8000ac569640002c36c200036462e840028044f64003808008f52eaf2c80166dbe280026080763301516c80184e19040018080032b0319b48004080295d0014c4801208000df0390308050021610009498fa78003e4518d4004008287150004d4803808030ef00161c80c60815aa5000e30823a,
  0x8151ed00018c80080800eb905176c8048179dd4000a08001af1a1690800e05898400102b0194003c7b38dc0092080067f3c98f8801208047fb01f2dc80464b38580018379488006c08000bf080037107800140200807af90101c0801008000e3344160805408009430090a8809221a01c001099e3940014080a3e700aa7480a6080008301cd40800e06e4dc00420800e7d0012208030080025732b4c08022080005907b12c80b042422c010808000470be574806c08c29400841a6e1c05e80803341000734812c476234002859037c001e2366e800240e85300048080089b5dff60802a08002830d8f3c801206e778004e080006d03a944800e597670002204f944009c0812d8700105c80320802597020050811e03726c002a08da80005a080b6d700534c800c0800985001fec8006080017f0589f8801e08000d32e485c800830310c00060800e712070508028,
  0x50534001808afad50000bc809408058ab00af8c80020676180010080083f0184c8802c05d800005808005659fa4708008892cc000220835e1b00015c80380801669016c848004080031d053724801208018df04a6a0800808015c50506308054267e98004e073ba4006608090fd00a34080c4080a535000d08804208453130000e4801a0800a6f01220080fc05a47800d808014b1000da882520801d4b002b9480160808f3f001b4880860800bb700398c81aa2b6568030a0801915032a0c80d8080f7b100027c80240a1b05700000c8006032550007a326f3c006a083750b0004988018080ea7d0001388014080b2f9000170801008007c9197f7080541efbe8000c0800337080050300edf10038080a135004060801808019ab00a990806a0803a79001dc4807809c93c03aa196498000c04bdc000122ccd1c007008810310000b48012080854f009dc88006080254b0cd9448038080481d00f8fc84c6080052f27a4d08066,
  0x80707900746c803026e24c00040800e210aad5480320801459008068800401b36000ea08012b30a5114801a08077c5001e3882e008001f701d2f880901903f8007e0513e40024080065300a35c803e08006cd06459880c408003e500aad0800ead1064002e066fd8001a5bd914002208002391a5b00800c08000f1019ed8800c4848f000141d3d5803c0080159702a188825e080124709b524803605fe00004895a610001c0288a80008080041b01ec58802a0cf52400100637bc001a01ac800046036ffc006e080c6dd0069b8800a080062b6a565480a844f0f40012080006b0476d08068080098f02e940802e08003fd00a1f480122dc9c000385632700058080011938e620802a0806faf0002f480aa07887802d40802f0b0058b08500094690000a225624009208035bd0087f880d60d635c003c08017272424cc802a0800eb107d8208026,
  0x800d2b180d44835608083b90007708028312480001e0803173003b6480720801445002a60802421f6180018033738007e3996b4003002d09c005608003f50c71e0807021a200004a7ef01c00220801931007cc8805c023870003a0861c8b00006c80540bee5400060800cb536f618801e08b4d55000054800c080349d051cfc802c08161a1000284805e0801a2f0a0860802a08001d302f3648030080013308002b3011fdd001a038dc8000a07b4d4006208f34370000208316b205cc000c08023dd02109c800e382f40000c08003710836f8804e08995350000d48040080006d230d3c81860804c5700048080480802159054690801e08001eb00c21c81da080019110fb0081b20800ad901292c807e13bee000480847dfd000370800409fdc8001a080308500bc84800a30174000180813e8b000d508008080149f059f8080fa0800251860814812e08009c71e011080cc70292800de080116f0025948174,
  0x8053230004ac804e0800355145e3880a80800fef00311880242281a000040800199019368801e30fe04000c0800aa9020634800e0999b8002e08022f70606e4801808017f30ba15c808a076d2800060800125080015d0435b5007e080842300e280806c08005090206b880200817e43000458805e426ce401ce080008b03c2d080a24140e400f6080043f003ba08522381dd4002008aada900007c80040c903c000608002090800293012739001e0800065894d5c80141321fc003011fe34007e0806c05000358801608012410cf1d4800e36c740002408009a919a438802a45b7dc00520800a8501ad008008080283100ec30809c55fe9800840800281080028d054791004e089f3e500002c802a4930400012329e54002a0584a800181abe28006401ad30002c03b6f80034080095f060f90804a080c0b30004fc830001fb2c007e080020908002a1016c0100d83720b0003008013af000d30803a,
  0x211a6c0012071cc80046080c37100030c801e0800a5700fa5080020801051101dc4804e080649f01577080520802b4f008d0c80660b9ac0009c034698001408298c300032080580818103000150843a081069f0000dc80cc52144c014e05d618002a01ae1400129f8130007a080370100e02480660803fe901de30802e11319c01e2233ed0001208017771a096c8006025b80001c08012290933d8803803bf780016080004307ea2c8020063d54001c08016b51fa1e4804808012470e2a9480c8084f0270000f480b208007cd1077f0800c08001dfba481880060808153002bbc801408017cb00595480f00802f4102e90c85d408003c7036d4480aa22e27800a8080008303ae28800a09c8fe300000c800208006d308fde080a008014b101c3e08018031770006e0462c401da9822a000489c86f0002808008291fcd40803008000670523e08054080041917c3b88002103bac0030,
  0x802ff5002bec80660824ecb000960800e1edd74008808007733f9684803c284cf40078c38a0c00980801ea1171514800c08001a5020a7c8046080063d4c3ed88014081836d000350801c113fb800b40808dc500a1d0803002b6b0001e0849cc700003c801e073de8003c0807aa50001e0804e080046301b0b4801e08016bd2654e8800608000c501439480680808cc50004ac806a2d3c180012082e11d0004d48008080003b04a9fc80b81219a40006080010d08001af07ca89001211ca3c002c0908ee100004c801641a6c0007e08140d100029480080803509000484803c080025f00be8480480823b3f0000648082080de5b0008e880660faa3401460827dab000a70831008003fb00567081e608008ad0a0a04800c08000ad0340bc80500800b99a65acc800c1be8dc004878480402f408000652eaedc802208039910308e88018080042d00361880b0080179f000c98800aa52b44005a03ac80000806e810005a,
  0x80079f222c908024058db800084a072800100b18b80062a0ac14000c06f934005e080b4b5001500807a03760400300352e400102c7894005608003fb19c3a0807c08063b300127881ac0801615010b10821c08124090001a880ca5184cc04e2678100002408102590022d880180c79b8002208073c10003b480240801297002a2480240f2814001408015c509bdac80220800f9531d56880240800fa7147300800c0800281008c5880920802849000cac801012033c00120802173003a808008080357705c2108040af37700072080274d004f4480660800bcb0021c0802a080863f00284480020800dfd003dd88010230118000c2797b00044080098f3439d88004257fa0000608003474854548036082149f000408801a08002e7080061100c5450054080250105d20c83e40808803000424800a08006a106f270801808001b70669c0801e70611c0038080321d0045ec80460801a6b0029b8804e,
  0x800c8904babc800c0837bb900072c804ad54060000a019c8c008608002b3051380805a080004f032f848046080221b0006c0812e088fac011e330e2800b60822d7700038c802e08001eb63bee08084155298025a0c0ebc004e08000d308000e90795b9005208444401521048c001483e6af0000e1f940c00280800337008ba480121c746000440800233007e2880be07d1b40164080797301693c804e2d23180042080a7b900cc2c802a0801fff00f6e0804e080010d080021d017c550046080033526f748804208005f3c97134800e094828005208001c908001d3092e15006c0808be10040a480aa08039830272a88010075ca80006080018500e57481d603f7f0004e1380d40064090a57b00005484dc0801ae300115c807608005b338a108802a02f40c0026080009712180880360d202c011e01b4e000480800ad9601d10800602517c001a096a47f00001080780807d3300dbe08028,
  0x814db500099c80362b9db8001e058eb40006080023b0b289080320f7abc009a37a7780024080017b05901080fc8e954800ce0809917003be4800608b850006c2499c8004c01ca4006360802ccb047f94825e204468002c0c794000220802f05009da480300886bc00089a8934004208009a3004a08803c32ebb00030097e031000010800a0848b7d000174800203db3800109b15b800083ee258000408032e90056a0801408008a50ef158800a2b07ac001208008e1012c00800e0802a6b0024ac80180805df1001a448112751dd0009208003d77de054814405e00c00f008054f700085482b81f1ca4039a08002cfc44fa0800c01b9d80008080006b0a016880580339d8003205d7f4004c0acb9c0030080041b05d7d4802402da44003c6b967c005077f884000a571218002a02ff94000c,
  0x12160c007c03b1cc001e08000c5a9c0c8800c01b69000540800251006048800c08000e50800425012cf10008080b8f70004c0801008039cd051660800608001671c26cc804848fbf4003c080016f00ab6c803c164fac00020805a2f0006108054323cd800fa08001a5080055700df75000c084a2df00003c804e080c8ef00414080180802033004a70800808000c501dd808070080de97000a208030078b40020062b94000ee08038e3000ce4802ac8fe50004e080100f063024808c04469c0040098331100000c801e0800bf517a7e0800e047404005208006ad2daaa080300802f4d09a680802c2c7c88000a1debfc002a0800df30b91c0807819d1f001f40a86d3b0000088460080116306f5288006081143d001824802001b734000a969a68001a02287c006a24a8c0004e04efe4000808000e356efdc806c0878d37000184801e1a4d00002208014e30ce79c8032080c70d000278803a,
  0x80316d021648805a092e8b700000c81fa212b4000f4025248005008020ab00884880120804c670005748076025008002c08005d1717bf0803a08004e123016c80b408040310012548080080ad5d0002bc80ae0fb348001208011c3029b6480060581c802640801e1701d5608030080010701b5c0801608000b50800223137ff5011a0806e890002a0803008096a9002d00808408001eb080079f007fc90530715b38001c051f600006080008b16d364801a7fada0000c080006508001f7071f69001c01eff000320801edd003034802a0801349086cf88016080425b0006e48006080dd870045608012080099b0a230c8068d5787c001608005db025740800610d484005408000fb08004fd01437d0008080af9f003b44804208012b90cfb38811408009ef0c44b080d008016b501c770817c36615801ec0801b9d000fe0803008000a7080038f03488100100807e79001b60805441e00800147c00d00096023c240276056f08010208001f798bdcc824c,
  0xc9dd4001a080021d080080f006c8100a65383ec020c089ad400fa080a0bd0051d8800e08490030003a4800a0803dc10010f880148116700088080f4000180801093002070807a04892c001c0aa645500000c8014298eec0048919dbc000c3814dc007608014210606a880f0082108500007880de080250700c414807a08029d5000ea8802e08001510bedac801e5c508002ac0359e8005a04638c042208038b702327080c071a2b00060080184d0241d080300ab11000540295780028080020b00850880c80801b41007ef880820804cf1022d648006100004f046068800c1040a0001409be88001629733c000608004ff0800641003181000e025534000a088e447000030804408001af018ad88030d55768000608b33c006032c0e400300a314400041006ec036c08287930000fc803e08001d308aca0800a10b954004e36db900024,
  0x8024dd0235f88006080247900111c803608021c10270c0801e08036f700cf84804a080830b000890800409a86b1000018803e08000ad0800277024f8d001805fc5400520804ad5038298801e08083e90033cc804e1905c0003608188c30003cc80b033383c008426472400220803b1b05263883ba0800347037224805a08004430090008002067c64000c08001c1008ce4800a04f530003c0c2b080014087617d0000b0800608085d5009dc48052024180008008002f9043e80800c0800ef90149388028039558006e08002b30d34b480ea080149f00266881540800ed5096840809c82165800020808f3f00119c8066084c93d000068806408013690024f08038080b37d002080818066fc80007208c455300001c802e280000385964080620806139003eec801c08003b3187dc4805c08082450005a484b60800259402fa0802808344710003308006080e15900066c8018291bf400060800f47005718808a33cd14004208496eb000150801e,
  0x3ab7800322a11bc000a0800c6d00a6b08018083240d000120809632529c00600817f83001b54806807c8f40078105544007e0808d5f000778803608011470195d480deb1f2b000760802a25001adc80b034b31400600d40bc01f6080207d033a0880660800f29010c1480060801073069780800808008dd06683080540865713000038812a080d70b001dc481944cdd74014402c6440022080026540bd80803c27f4f8006008bd449000018815608374f900012c80c6080004f080014b0e2ad1013208027170042e48014080631d0026cc804c0800f6b0057e480320800761004ee8801e08001b700995c801208036e30020c8804208056c000608005cb002b48805a08000e3080014b258f8d0160081e67d000dec817c08002f9096f1c804c04929c03264786e800360dfa2c001e08007c90025a08042080356f001bdc801c08128d5000534802a0803af300f510802633e4f4017a080055151f77083169002040036,
  0x65f40000c9fcdf8004208003a908005c90041c5005a080084105dc90808c7a8e28002808668800900814f5d0017b8802a08008050066fc8018081044500207c80b4080195b001bb480840802abb0006cc8030080bf3900045c804a2c7d00000aa0644c000601e4e00024080011b0232c880120802659075b1c800286d97000100801d69002490802a081390d00027c805a2b3d5800a24c8cfc004e4364e8000c080028305f5b080cc0805d3d0007c8800602d3cc000e11c2d000cc0a84f5300000882402170d8002e080955f0009e48018719de40006080166f000f6080800803c850074608030080024b00f28082b26d0fc40016080f94100039084921c2624008c0c200c002a08b8bef00002080220800ab50016748036080245f00e9d0800c2447e8003608005d101722c805c159dac000a08014e30097e0804408058a30049b8801e08021b3000d4c805207ce480018,
  0x25578002c77620000520801c2d00272480c8081a80900105480040de8340074080035f01b0bc803c03028c01bcb1c19c00c608003e502b720808408007ed1dc198800a02799c00960801eef001f98807e08000b513572c8062028b9801d808267bb000078800e70987c0012080434f0351f8803408000950711008140086e53d000080814e051e0400c2080134f005da080460802cff00381c802a0801d21000a8080f80809b0004610383c0012080000db1a62080540801fe102a5e8803808005fb79b5a88036080165500f91c8078090344700004481b62cef0000303d766000e8b80350003c0800223006ee8800632a96c007e080008904c650802408243730009d88090030ac80086bc0af4034e95804000429086d4005227127800c60800107080010f026a8500c2394bc80204602c000034080067900673880440803e41004b50801e0807e9d001b1c800a,
  0xa9529c0064a75a64000e080049363d61080160803745001b6c85ca080057714eb30832627920c0022080004f080015b0bb5010032080aa3500a2f4801608351d90000908012077fac001a02396800640801223143790801a01984c005e084f82300006080ba0aa3c400120803437003378803201e2d4003099d4b400540808003002e64801c02f04c00329934c000300830c970000a0801e080085100521c80702fea94000c080062b157cbc801e0806cfd00027080320800a976069ac809608060df000520801e023f2c007e0802e1902546880580d35780032139bd401720803551000ed081920537b40266080d603000440804c2e82b803844af2e0008c0803c71045b7880540c9ca0000408011d70581b88002061b5c002878576c0002080062b163180801e089c3c004c08000e305567480240f627c01520803e23000ac0802a0b389c000a,
  0x2e52002ec080011908003c7031f39000e03184c000608005a700cee08004023b08004208343d90006cc805a08004810488a08098075250002a08001c905c9bc818a080079f004f9880b008003b31961c881a85fddf800740837b0100025080d00401d001fa368ec400ae6b59c00006080075502d1e4802a080049d0d2fa08028442050001e022704000c0800f954e4d34803c4e2b8c0026082650f0000c880dc08002ab04f740808602f50c000a06aaa0004e083504500020480120805ad3000d20809629070c01ee023ea80006287a94007c09dd20f00000c800e08029bf057e988160a660f802842dc61000d00bd870008015dab0001c0801183086f58808c080a6c10002008054080061f15d568802a0879640012930820002e08016c3021c6c80480816a150007bc809808000a70364c4801e0829afd00051880103475f80018080005968e5188002,
  0x80013912fa8080e608009f506c754803c0803c53000bec801e0800425007900803a09ee1f100000c805c0800c6d004c9480ae0809bbd003008809c080207d0caf40801c0804bf1007f9880062cf2d4002a08002d70d8a68802001f898001e080037700433c801e023b1000ac080a5c50019f880d2080eb81000354804a0812a51000620812408012bf007f0881e214c6b4000a03e040006202685400ca0499c801fe1292f400d20806d4f000cd8802408000ef02dc00802a0800b9b0068c481b00b4f9c01020c2cb8000e04fc0c000601f5e00018038d7000900793f0003c286078000637f9b40012af4618006c080564d0023f080780828dab0000a08226080254b02fcc4810e5f9ad800aa0800ad900d12480160aff68007408001996a745080345c54b80054080036d952080801808008a50d185080540530b800b60f6d54003010b844001e,
  0xbd324004e69e3b8008a047ff4002c08009a30063348036503e90003c080d2bf000bc880105c2188002608670b50002148064080016f68052c807a35ecd000e25fb374009608072cd002940844c080132d055d48803a42e18400900801a3f138c6c821e08c12c100006880222512ec0002080d951000230803c08009f7009b78802a09d174001c08052eb00774c80a808002d701035c800e0d5260005a423e3c003a02cad8004a04eb8400dc296d84000843a324001208009073889488030080e3c90034d880100de228000604770c003e080041b012e90801e02f1c4003034d2e402a00802573000764828866146c0118080609d023fdc8002080260b012b90836c080004f03be18c0160801543007f44801e0c5850000e08030fd006d54802208a0e230000308006080073725815c809608004b11c726880300804897028d8880065232b40006,
  0x803d9d0007f8802c0802f5101f3a0801801ac3000f4080438b0056588044080006b686b408022080c1bd0005ac8014080c5a10005fc80060800137080014b036cb90018080201d04a408802e28ab2c001410000290f562c800a0804831001e0080360804c5700050480180800095081a148018107724005621459800241ea0c0003008002590540a0858c0346c80038051a8802fe080095903caec811c0d51340028080150500291c805c0812475002c9c804063bae4008608014cb00d850800cc636f8000408ab70001808000f10168c080180836c3d0001b0800607ca64001e049b480014080029305e3608022584d9c000208004c700f308801e0808eab00545c8012d57e9800d00800de700c73880b408375ef0000f082960801837000a8482c42bb7cc0298080025f009f3c806e080121f0f4fd0807608004eb01b7bc801208000430c7560803608004a98f78dc8062064db000100380700006,
  0x3aa7c00ce0803161004420801c6c4428000e0802683067e34801e0ae350003c247718000c0bc680000a080f00100171c800608001cf18b82080bc08005f3003478805a08ac84700002c80cc080084153d25480f6074a70008e080146b02d5dc800c0df0ec001a0800199015db8800a669dbc002408009c700737481ee11755003e40838e6f00027883b28d8ed4000c08004d502e1dc800808036f7000f64802a080175d0035c880460949d7d00000c80080b237c000403156c005408015650116048006026d300032080085d2424ac8010100003d5e688480440809f610003dc802e08000a308000c501eb89001203c93c000803d96400660800b2d0057c880de093489100001c803a08006831d7498804e08020c502475c808c080ac090002e48058080004328416c82de080d6610037d88334178710000c31ab9800081aab98003c1476100010035190000c74a1f800f0,
  0x2870ac00060811bd5000a38803e080143312d43c811207f90802de598ec4000c0a1d183000014800a04bf00005c08002bd080048b01400900763cfc6c004e08001a31a4540804830a8900090083cd0021c139a58000e08040b10028248036232330000608014210147748042080050ba9b04081a220dd2c028a080011b047788801c0f9e70008c080af6d001018805a084660100035c800a0800df300c7b080080806779002840801e0800af31ff0e481a4a992ec01a80800017206fc480da02e6a8000a080490d013d94801ed2a39800780802027001518803e089c647000034808a08000c50236688004080059f04806080180800c0b00c81080320805fd50099dc802404120c008208001c101aa0080ba080da77001cd481560800821002be0849a080095f002e7c800a08012b91524a8800208019b517158c802a3045400030080094dcf2de0801602e70400060803f0b006d38800808003d7008708802e,
  0x800cb5002e5c852a0824791000a88809a138bf4001a0802231006bb080120831c510005d48060024974000c0e06140028558624007208291230009c08062080123103268c8016b417d00050080a4c30009d081f01880d000f001aa90002c9e9a980012080043f003bfc8016080003d08001fd08fec900b4080387d005520805608009fd060374802a9586a000342d41e8001808176930001388020080066500458880040805d5b004980801808001613cd3b080f60a7ba4006e0800c250bc6c881da0803bf5050b64818c04594c02162c459000040801d9501b3a8801208008bd0184d480445a421c007c0710c40012080006d328d4080148604e8001c0801979022c2080d802b830000e082da250001fc811e0895b850000d881342681b000640800fd90028f8803008009d93e2998800835a9e800060f0f7c003ab32f38003c080010f065dc0806c10000b51aede8802a,
  0x80005306563c801039833400aa0800bcb09da308004080259d05ecf880aa0800a8b0458d4801c08d7f09000084801a0801e710025b880369a87ac001e08003b910f0c080e29e9d9c000c0800b03104424805a298bf0000208010f100bd948016100000d52f3808036077f1c01b821b14c00c0080563f001e8c801608640270000a881e20807d39006d848060080afab000244805201c830000c0801c331284188006080010702063480260801c4b01582080640802e9d00fee880a4159b5000b4080c5c30008a8836608005d50a7414801250d868002208e1137000024807808001b70abb4c8024c6762c00900996faf00000c81ca9f77d8001608344c50004bc80300805215000f9c807e080089f1473c0801a081f7c90008bc803a080107b001398802008001f30cf7e88004024c30000c080023903abd88078081c46f000ca88008075068000a081378d001b24802a0bc250007808000e90b18a080fe02dbfc001c,
  0x80052f00ec048012089e5b500003080500801511009fd0802e0800af3001f8c80181fb5c4005c09b01c70000148096080023900d8e0804e080062300354480964358f800100804e1901a3b8801291776c002a0804031041ac080240f5208004a9b1fc401080810007005c1481500802cef00b9cc806005c7ec002208005ab0779d08060bf42d0009008001f30ed570805414b128001a4e10fc00a60801357182298818808009590192b884660804135004dac803e080463900041080160800b65075f848092087c8cd000080802a01c5ac00820d0bd8003205378c016c08002650c3b94804e08002e30bd5d0802409b26800540801183346c20801a0801e2f00287c80040405fc0074080a2790001b481303a5bdc000c40c164001a71e2b000180801d7b0016a0807e080e1010009c480129623c0002a07bf5c0072080a111007fb880cc08029a703673083ca490d1c01dc,
  0x805fb3001878807808c56800140800199513d90803c0884f8000a081a8f700017480800801505265a5c8432080587b00b0c0842c087d9ef000068809408074b1015cc080660818bd50003248024051c54000608012c10019e080440210b8001c14dde0000e0834e47000524800a116730001e044f94003207bb3000180d136000700800b11318a8080180800043064ef080240804d95006f188054082c749000060800e09dc04006a08001250d311080d2080f99d00303c80bc31ab2400a22a3f70001815ede0007808002f904e710801601b6fc01b271e6a0000608007bb0025e4802808004c100576c804edaa678014c332750022e0ccaac038a08001850800377017e61000a080013902f0c4804e220350000c106128001e37de14001e14b0200050021b800058080ba070009f0802a0567e400cc0801b650027b4803e080020b04c6a8800a,
  0x736d0009421982802767314b400ae08161210009008030c895e00030080040f104640802c0800577004bf88058080280d0030788104bf03500006040d2400c00800089020b0c8082080974900186080686c689000ea2cff6c006a08001df01030880440800a1f08d32080842a9818005808000490800053060199001e082ce450001bc800208025bd03479880d008005a70034c88140064e28024c08009770522b0802a2bc444004608019ed173d90801208000470843b4808c0a05cb700001480d2ba865000b42ee02802880811f390041f880341cb8d0002a0804d9b000eac809e3523c0002208248f5000954800811ad4c00240ecbc4002e01c9c8001808015252206688054080034700fd50802614d1c4000a0800b15048f30809608016d906f1bc801e08000c50711d8806c0802773000bd080680802ce100178080ac0800cb500385880240800959051720800810add00004,
  0x8004430068ec8036080187d0c416080280800cfb00387080540800ffd0fe56880200782f8004808002930a2938804e1ea1a4000c09ec54012a4c4550009010f6b0005acc468c003021b88c003ead7260008208887fb000054808aa25358003201fd840006637628000c082d6a700014080645d42d8002c051fa001a4080051100e81881a2133bcc000802c3bc0016080c731000888802a080009507ad248180080023b034be48266195d18017202d3e400305e3134004802d24c003e019e28002e0800b3f036a74802007cafc003008001253fd69480ac081ff8d00024c803c0800d2b00204c80080d145c004e08004cd0035b0805a08032ed00083c800c18739c004808000a301613c803a0d9620006e0256ac012a08002f504f350821e08040f900044c8012080156b003dd080664653340028080079d0d5f848002,
  0x800185019260804a180000708000c76165f5003008028210046dc801c4283c400320803aa5007070800c0d248800720cc58c001801b1540004080955d001a9480066c3750000e20590c000a060960007808003d703fff080e606920c008877684403c60d096800da08278770008e48196082d580032038d04004208c56cb00004080b8080062b02d39080727965b4001208075bb015e2880442e244000880800f0b071910809210e6a400220682c8000e04364c01380c01fc000a1f0518004a080064181351480180291a400060234680042080a421002cec801c0802dd300609c8090228b7c009c080024b0201e480560800e87085e98802805afd8000608003ad01b4a482ee03af20044a01aeec001860decc005c088fc4003c0801a6b000f74811408000830688e4801e08062a5001658800a4e20640014,
  0x8067bd0037508018080042d2bf6808038048fd0000a09746400b4080006708000ef5fe7f50026409f580112080052f00411c80240807baf00045c8060080c5d70057b480bc088f713000034804e61efb8001c1a18700024080064d0086588054119160000c0800d4f01fe78800808004ff03f628805a287c2c02be04139801ae081f471000834804808025bd00093c8026080872b000910802a38ad34006401c524020608004cd65c638814804c278001401f9100004080664700e988806047be780038047ed8000a0800a3d005db480260800463007748804617fde40012080002b171a3881260800419041ed48012080026b33d3688044258d700036080031378df54809008051250007fc805a1154500100080050909ef1083ec0d1608015a40a9f400540bc8bc01bc08039bb000d4480784e1fd4001a0279e000360824a190000bc8048080a3af008b7c8022,
  0x82b74001074069400a8080529700069c804808128a10004ec80140260d4004e086e8f90000388048080541900066881901696f8010e0806a37000834802c0800119080026901d7c50120323edc00be08118cf00040883f20851d1b0000bc804c08001df4a68ec80060804513002af08030188730010e02519400027bb8700012081357f001274807608000650800295041821010408001f300f5c8804008019c70398b8802cd39f400004081f867000a38800c0805f95028020808c0801a8705e148801808010e7110858801007e318002c094f995000020804802adf00318989da00012a6d86c000a0815adf0009d8804438aee000648839c80006080016f08008f5009cfd00448c6e7c004c0808ab50004bc841611264002627cfdc400120281e800600801a6b0020e880204407280082080063d06fedc80480801ab118bacc8002657040005401e2c8001e08175130015ac8016,
  0xc35ee00110675200039a275bec01b801a0bc00b2087ce5f000078802a08017a50039fc803803056c00102c3e8c00300f7c44001a1043800048080010f08001a501757100d61e3c0c001808016bd001224814608157c30021f8800a08057c5000504800e270ea8002e083b13d0005c480086a2bbc00780800a7f01130c8006c2a230006a08be4d5000084800e08005810377008006080a6f10012dc805e08014d500b08880420303b40012080580f02a6908014029a28005808009715041c8832c08001f3080026905fae1007602970c005c08012af0255a480060824b0f0000d08048080175d0514a0802208090e900f2f480080800be1004aa4803a08ac78000c1d5bc000240807d77003c1881b8080040f026be8829808001c9080064900d21900a20801af3002ed4808016714400c415696c005c15facc005a080c6eb000320800c08005b3234778801608008cb010a34808a08034690732d880b6,
  0x80017b0800233073565001c95424c001a0804b0d0005988042104bf40012080406101409080ac0814a1d001518847c08003290ff220800a04b51c00960810453000720805a033dbc00fc2a5b5c004e42e088002c080c7070001c0804c08014b1002d18803809e4f7500000880ba3572bc001e143b8800482646080028080025782ebb88044413f20013608042f1000bf4801e083cf4d000348800c082c8f70000608014080089b00356880065b6f2400660800c83004a60807c03c3a80030080058100ec88805c08007cf03dcd0806a08000e301be7c81c4080bb6d000814810e498ea8025609f81c000e08045d9001850813658a6ac003208002a1d9894080cc20c15800100800ae70213a88026019dec006a57d45800060817d1900015c8054483324000e74ad58002a0805b0100041c802208003d11ff2008056080029308003e5005625000608022670279e8802226d8640072,
  0x81546d000d7c80780844deb00004c804808002ef30181c8012080074500666880fc0a406000400800e6b169020803cb664d800422bda54005010d77c03289c684c00a208446050002d0800e080051101622c80060673b80004080035f00b4c0800e080031d0c3b9c800cba0914000cbcf56c0010465cb4000c08000d358742480800e20c4002a2dec68003607ad74009a3b194800c208003a1051fbc80282f6424016415da140088080d9f70029ac81d40ca2b40318080030105ce1480921de2a000184641d0000a080003b080016733a0bd008609c0e950000108006c8dbe400240800b4701b184813e7a1400000a15f6cc002c0800107024a94801e04028800644ad75000480ac200006e1a151400460678d8006c080116f3576c0806052d1000002080079d0105f4800c0836cc100070c80106e40fc0020,
  0x655480028080dfb5000a6880440f37f00046330edc002a08000ad05acf0815e0917c7f00001c80babd3a0000181a9ef006e808005a700780080144bf0c8000a021b4c0026080279b000638802e04c01400300f7074009e08001eb014780803408002b303f3a8805c06bb600006080306700ad8480360815fc5001318801037cd28003e263e6c00e2211e78001808e6bc1000018801e0802aeb0033fc801a076478026239e04c00140801ce10d07ec8010083285b0003e480a8029afc0032080366b0010a8803a08001330b5cd480680802531000814802e8016780032a2d384005a0451f0004e3c0bfc02f20800d21009ff080085f0320008e18093c0048085b94900024c80a808000e96ec6dc80e4810b64000e080089f002c00804608054f701cac481860800713004608814008029c3003ad881c0081da6d0000a880420292a40014,
  0x180000742126080d2080016121582c809e066880057a080017500a2e480120805c510004f8805c08d5900040080b1dd0027f0800808018c701a3e08024c02c380006092cfa1000034803008000c5072df48010080006d08000bf2a246d000e080012545f5f0800a01d7fc009c080230301ed448032080224f0014808016019bcc002c126fd4004e5247a0001601e84c006e18399800820a2fcc019e080085d748f0881860871bc0572080006d040888800c0a5d30000a08043c701149c800e0d6de000840804261041e88804008224090000a8800e0863a85000134805a083befd000518802a080008308004cd06c3a540780995d4005804b24c0006080444b00037880388c07580078080efc3001a68803608030bf00697c80100800cb50035ac801e080065503eee080080c14b00004081b0250012188024080399b06600080aa0805bd50215a480fc37c1fc003408265b50004a48008050d34002a,
  0x82c52100018480040801d09052f2c802a080016708003130441d900de2186dc005a0800493152508809c08002c5068bb081d608121d500068c80225e99e0000298a644003c080092f4a57748018025c8400f0b4c19400460826033000318801a0803bb70015c480282dd71c0024a603ec003e08006fb04bd00801008034550017a08018080b71d000f9080020800313161b0c806a08000a308001b11e769900d208014d5043b8482fc08003590800493005a75001e080059347740080a81ed37001b078ed100046080223103021c810808001fd04821c800c0801a6b00cfe48002080010f1dfdc880120800a9300283c800ac42a20003c0801b23000e88803629676c000e0f13a0004c0f8dd8003242cab4005e130698004225cdc40042150720000208098870002a48096c3071000880802795000ea08054080138701e0d880780e6478030c01f6b000386dedc0001860c9b00058,
  0x8dd4bb000078813e5194bc00980800049a30c3c810619ee40005004d32000463c24b4015e080118d01f35882fe08054530024e4800208001c115f1a8807c08002690161a0803275d73c0018500cec002206d66800207bdfe8010805fbe8017e0800e75154e9c8008092370d00002c8028287f4c00144370d4000a080afab00246080780827fbb0007b080a204950c0054117fe4001208063410022e080480800fd101449080ce02849c016c040af40062080011b08006a301580900583e00580020080051752f588802a01cdfc001008002bd00a1048090080922f0063fc81a006429403782c066c006408001f74054bc806608007b55e0bf080080800bc305bd008024c64dd800640817803000150801e0800427059ab48054d9fdc40042d1df480006080b903000a8c805008002b3013ed4803a0804c73040338801a0800c250a390480b4d83c4c003c,
  0x8006cd005c7080a208002e701a19c801e057f90002608021d709a58c80120801241008d40803c3de6b8002208279e5000c5480267a3918003c059140001e67b4c40060082deff0003dc802479b62c002e08000471b1f2080120a364a100000c805c0826d8f0008848028080421900ecf481ac0814b330015dc80d8080d5c1006b24825e080016f021c50846ea99b940030033e9c002808001fd009a2c806e198238001032800800a208087c700e8448012080094900cb4080180800e210247b080560816b8300016c802e080067f03c858800e080d7110013dc800a08028750427c8800c08000a30d6740803c08002c5022d58800e813c64002e0438f0006608050770034a4801405f9b4001e85e820008808052eb02d330800e06b62c004c080154300195c803e2de0600040080147105556080c203e71400a008001bb00912c802a293ad800780800d5501b0a8800c618cc000e4,
  0x804e1d002aac8016b2d838000e085857300004c80100800dd300918c8012141b28002408000c106e880821808003df05c8f082c80801c4f0b604082f607510c00128f9c30001e071a7c002e080240b0670c880061294a4000e059d100036023ccc00220800b470213c0804ebaaa7c003e08003a9080042500488900960809c2f00087480580800c6d0035ac8086080024b7b0dc0801c0590b800500801a2d007c28806a080d4c5003aec800c0800b1515992480360827b7b000150803c0800257006a0881160482d400960800059067dc080a6082619b0002ac80021bc3d0001e080098f00931c80306365ec00665dc2f800840805135033f80814a08565c900010c811830a0a40012080a58b000348807a080169701cbdc801008005e701cf14800e08082f9003f58822601ba7402c408000710c3ec480a8a0cc2c0002080028d0a5dc0801e27d9f4003c01a20c007c0801ea1016e0c81f2,
  0x112694026a3410000028085710002a0804261002ed4801e42e2e00050080006b0800175099281002e52793400360579a8003804a85800580896b800480800d210246a8800214502401d408002a144681c80520802c5700c7c88006080d181001e0c80020809cfd0002f88022080013d018b7c80140801cc9027544806a0b45280018b3767800420872a6d00003c8098069b4400c40e2f5c04e8080123116319c80249b22ec003a08001bb01c3b08036080430703e064808a08008db5c8050800c0800503004a28806c08080f5009600807808006ad3acf5080440800a3d3aadf880102f5b78007e14baf40068080076d003514821008017b902539480820803fd3033b28800826121800460464c4000cc49d7c0038,
]

theorem S0 : RSFrame.seg 52065039000000 52065039997550 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500105455004504545544451051554411555555554151551455415555554555555555555514511555510455555555455515555555555555515555555551455555545555555555555555555555555555555555555555455455554555555515555555555555554555551555555555555554555514555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065038991808 0x0 D0 7636 = true := by decide +kernel

theorem F : RSFrame.finOK 52065039000000 52065040000000 52065039997550 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410514500105455004504545544451051554411555555554151551455415555554555555555555514511555510455555555455515555555555555515555555551455555545555555555555555555555555555555555555555455455554555555515555555555555554555551555555555555554555514555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065039 * 1000000 ≤ n → n < 52065040 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065039000000 52065038991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065039 <= b) (hhi : b < 52065040) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065039 52065040 RSData.cov b hb hlo hhi
