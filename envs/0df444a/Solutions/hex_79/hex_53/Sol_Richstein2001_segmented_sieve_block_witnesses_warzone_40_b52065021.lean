-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065021
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:16.977908+00:00
-- url     : https://prove2.me/submissions/b9a46d70-fd8b-4fce-8259-59ce72bb0723

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065021. Every even n in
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
  0x340bc0030129a5c008629a320010262eb3400dc08000a705d9e481eea745c80028117a6800244490d0000208368150003f4803008027c50d15c4809a042ca8003008000970789188038894ef800042a00000014a81e88008408006c523213080040800ac10792a88042098784100000c8006080001f08000df3757f900ae09182400f80f6434009408006410056f4800e080c95f00026880540809a4b000700808e0800139171b6482a00b123403f20800e35006dc082320800f0d00336c80180803bc300d74c80180801c990099548074026ccc000438ee3c0020080173300c58c80125c0b18001c0800265258e10806c5ee018002008380cf0007a8804608001513f3c0c80300801b37001cec80360804c9300060080501e14e00066633adc001818139c001008019db0013448008081af8d0000ac8066080e7f10008f8801e3831f40024080044301d4d49636,
  0x4ee0c00401baee4001808b10a9000024807e676b300042080094d071e7480c6bbaf400030178fe0000205627c00160804ee9001fb0807e0802267008afc80140228bc001e0802b13005e10807607b684003819fabc00f4acf5fc002a14fa7800a2080955f006abc8006481158003c06951000480230a00008080201b000a70801e80729c00520802d7101ce30800808a4a0005a080103f001c24814408015172b83f481f6025a8801c803fe58000e0485540004080f68900033c802a080109d5299508002080025194bfdc801204f8f80004080139f021a808014023d8800c408001bb008250800c03b868022207095c020a0800b8d6febe081b20807a7d002eb480220805aa1012978805c0800d8d0046008012a19aac002a080017f30059880220801d230053f480380800cf70033048030085f8cd0000bc8018080ed2f004924801c,
  0x800d1f002bd4802a080088300c7e0803e080b99300043480061aac98001c03a260002a08005ad0800757003da5003608001c10d4a6080240800e210207d8800e5409ec000408019fd000d74808c080044f1aaecc807e08000b30276e080103834c0002c08003c7003fc8800657fae403be02b1a000aa08334c100061480160816c390001e0800c08006f129bed8801ebe593c00124d23f80078080144d01ccc8805a080128f38e2e4804a08033a3000950802457785800f4080cfb50003008054019e480074080434f0016908018080042d34c6c08016080002522e5348002073bb0003a080166d14fe74800c22c2e4006e080018d08001fd088e59002e6181bc02c60815dbd0016c08060080232701d900808a080512302723c8016080683f005040801404052800e208009050112ec802c080161b2926ac8058585b7c00624ec4880016034e6c0032080245f0216c8801c0800139080018d0fce4106180801c3d0548d0804a,
  0x83898d0004bc80122b0ae80020080026908002a100d259000686788401920800281011f0880be080cbd700198c81ee9021100004a91ec80002080064d4ed2d48034080011500f8c48060080064109000c80060d0350001208015b52b46c480060838273000360803c08028c1020dd8800c066210013a080083f01edcc83dc0800035057b6481320807621001c8080021d3f44001c081c6930000fc802c0800347027d0480badb1cb800520800ac11ad72c8050499ef4002a08197e10000e0801208df76500006480360802b27028070801c080082154739880240800d550017d0801e08007c9ca30ec800c08099950017348008080035500799c801e5fda30004021b070000c7fb618008608005db00d30c80785a9fa400048df72c047444c61c004e080020b080037100dc51005c0b6d45f000008801e080438b00c3ac800c0199cc003c080033ba287f480e4d6a00c00b4080340f00fc64838a0c4b2800ca,
  0xcdb5940044080645d009664803a0b7b70000c080013d04102880027209f4002873fc5c001e03eef80012080dd0f000dd4809e080b0050012f880340804291001680803201aa04001e0a1ea000b83cbcd000a813d520027c553f38001e26646c002c08108d90007fc81560a3f72f000008807c0800de700921081b208010f300146c80a202a4d801000801999051108809673592400aa07d708001c0805147005a9080141bc478002a08000bf080013d05e8bd004e08023ad005128800408002330311d080140801f490018f8807e080c5750002a48004a42a940002080040f01ba40802e0388ec0068039e0c00f008001a5008b0480e2d955d0000228939c000a0275580020255b68006c01e4c003840eaa78000608ab1400cc080016f07ed0c802a01f84000b208003b32e1ba4809e0811de500082080406a54200012,
  0x825c3900007480280809b4500078c802a086dc000440821d330002788024080b11f0002b08028080052f388fe0805c0b5bf8010e080e9e700206c85bc080008b9902948084080014b01550480860817c2f002140808a024884000c081064000a02b380000e03321400041df124001e0298e00066081794d0020dc801e0812e6b001c08800808039a70005d8804c4d24d000360801b410009b482000a735c004c2bb89400200800649079754803408018d900b5bc803c021774004e0346b0000c0479e800361618d40032080036d01b4e8809a03198c00066086b801223b7404002408036ad001d6c805a98e5f800a0080010138c29883740800af10651e0800608005a701708c800a01c800000e024d04001002fa54001a10de700052080033b0cb364807499b20c011a0800e2701c61081fc08010c10114a883ec080263b015800800a,
  0x80763f002d60801465d8d8005a9a6f3401900e97e4030208003fd003ce0802808155fb00231080360522cc0036080006b080008b08b519021250f5e400821e4e30000208ab6c005403272c01a89a38cc004e080a4b9007ff8801208dadc1000024809209272b90000108018080b2f900a4c080660199c40046080dbad002e68801408097330042408034080014b08004cd015eb9000803ebe800940807ef70002a080960801ddb0069e48024080bcb700498c8006080364f02c2e0805483170800543f861000b009c2f0004c08005ab2edbc880200802e390006c8815aa1622c03bc0806a6700406c8030080793f00076480160c11a00026bb412c00f6345998038a082e6a9000914802e0858c2b000258802a426fcc001e058de8000808002410b1aa88022095fcef00000c801808002691ce66c802a7e8010002c0802fc3000ef8806408039bb00b2b080125debbc0014,
  0x8238b500038080ba4e26bc007e0800ce50028f081360272f400140806b57000dfc8066046c90037c17206801282efe2801722855dc002032e4ec00480800e4b05c4ec821a0800a1f00378080060506ac001e0282d8004a080010750bc04805208012b30bd00080903350a000140e51f800668cbcac0004080014b8b500c806209b2f0f000020806408d064300004880980555e8002403bba00030ab87800028b51f10001e0885e89000024805409780c00500951940426080090501dc2080f60801b550034e4800408005f30062dc805617444000125b6114000a08001bb802c68800c5554b0005c1442980070aa65f8002c081600f000680800a095181300000c800c08026650435e4802008000c5080028709bf25001c08003d781d1ac80e6080007108001510275b1000a08ccaeb00003c805a0920b8002a0524ac001e0800257009e28800c,
  0x320b800143021d000541fe128004c1310d001981bee2002d808000b33397d080a00803865053250804aac5cd4003654c170000c0833b690000c8806c080380b0022408040127a400092080078b0b80948046080098900ab30801403e768011a0324740022020730010208c5ca5000084801a08001eb243c988084080739f0034d0800a080004708002ab03bd6d000275c068000a19ffd40006080107b071088802c01b46000ee407e8c061842093c000e65429800301114d80046083680f00009c827208145390002188004080028703de608020a8e920001208a54730000a480160800167021ab0806c080325d01534880140b75500012137aa4001c083125b00018c801e080137b002e38804a06673c000a08099cd000d50806e0818a9d0001fc8012080006d3bdfd0805401a278000a0cd0bc00260808d410003c880121408ac0012,
  0x8003c708e47880cc08038ff001010800a08004a91e26f4802a0854efb00004880b011889800d21ef88400820dbd8000c2133e74001e080eabb0001c0803c0802a6504770880240804c4b01a900802226c6ac007206d84803a4adf750026e01c77c00600800af1154af4802402d66c000802869c001608079d50003f08030cd2b10004212c1d4016808005d1043b54800608053f300a0b0802c08409bd0000988046080917b00045c804208032ad02f8f88038080002f08000ad2385e9001e08009050280b4802a08003731524e88060080269f05a1288066080010d08002d703d0f5002203862801640800a6164f69080480805897000da0800c2954a800242257400016148fec003e080e72f00045880124264240178080470f000c2480540800dab1a11bc806e080006b3bca8080fa026ea4001208000530323e8820c081f5410000b080302f953000d008019fd0458d08078037aa00054,
  0x8031a9074e5080962abb74000e20f2e80058141858001415205000586118e000f050c940003c0800fbb15bd78800c0829aad000150801e1cfdc4001e039078004408005650311f080ea080747b019abc809c08001af0b0554806608030b90007b8802406e1b0004c50c028000804e2f80010021eb800900252a8001e171bf40024349b3c004808024f5002814800e0c3098000a08022310007ec80240801aab113154800c10c0a4003008bdbf900003c802cc9374c00820800097044c5881c808000c508001cf01a659051c081a7d3000c0080740800047080074b0391890028080083300dc388018026d78004a1e755c00e2080711500dec0801a1e043c000a08009d901f9f8807208059bd00e64c8032313810005a0803eb900379c80400803a6d0373bc80d4078c2c0078080038f02526480301cb6ac004e08ddd8001602a4ec001a,
  0x1d076c006208909af00005080640801cf300dae882f60525340034022074002621aac800241d6ce0009a51b64c00200811be700152c80967a170000b408b34c100002880520803b7b00393c80300803d03001dc4806c080a4c300147c80ec080049d03de5c8172080028104ef0080381e4970001208004a918391480ae1604f0001061d670006046f89000080801fbb0b84e0804e0820f4d000dac8018080121f00a7ec80186b818c00520830a0d000780800c0da8c80002080571300694c80600801645007b34808e19b528011a2b1124005431be1c0096080048b032580800208023d50010cc821c0808021000ab480220801d95002400802608005c9008a948066073b8800784751680204054790043c08018b9000a388062081d8f90013e4800a0868423000060805a0ca1c4001408000c51dbb4480840c67fc000a0801ec7000768803008006fb082e78806c,
  0x841309000120802a08032990050f48006080002f0ab540808604e9ac0024a0fd0c000446833c006802f8840096234ff80040080b07b0001f8803c0800e5d18fcf0801e080953500041480201fa8ac004e0804eb5017498803404c8900042080044959cff480ae08034450027308012088d6d300009c808c1fa6fc003c020a8c0312080110b04d24880e211c96400c62d89e8000c1f1070000e064e7c00180807b0100025c801608004076cebc880ae04076401bc04b984023ab78af0003212cb8c009408013d91d400c80782c3e2c001208208310006f0804808003970c936080620ad024007e080003b08001c90566e10010288c00000c08da701000018803819f2e8000ca916e0003c5bbb48001c08000a708000df2d88b1000e5bc30c038a4b838000ac0801ec502faa880de7862640008086ccc011804ee1c000c,
  0x17a6b400a20631080176087f18d000134800603ef60016cc97c680032080338301922c81ea0801efd004ad080d40816a510001b88034080016f50c700802a077b74002c0800617002d2c802817b134000c9cdca4008608d385f000020807e0802543001dec812408002dd03d8cc8074080163d0045f4802a08003df016ee08040080602f009ae0831408022bd03dcb8800a08008a500e6048044021ee400160800517006f30806608001cf034d348006020b9800500801877003458800c0800503005ea0802a07ec7c031217748801860808f9f0018c480a8cc80a400462e3e00005612bb04007c08042e300152480066980100060494a3000540a9068000603ee2c004419547c00b40821b5d000344809a16bf7800660800e0900e1fc827608001e700a2008026659e7c004606ba18003c0800f4706705080080810795000460832ece95440012,
  0x80026506f67c80a0d7675400ec1a0a74003608000c10503b080400723f0003008010f1005cd08018072ea000fe08001f7033eec8072084b8000580802c410031b0806c0800511005f8880240823b250004508144083839300019883b0086e11700005880100abaf80024080162511a06080180800a9700d590820a08007c9ba23f4828a318878005a4ff48400120805d17007d30807c682d58003c08001eb050f40801a0789d40078080149f1c19bc80040813fdb0000fc80120802ab906e91080680801867006e6080180bd590000608092cb00054480900830ffb00004c801e08032b302bbf880161839cc0054080321d009dec807e08000fb069e88819e080fe2700018c80ec0276dc00160801ab903d00880380800ce5001528801e080300100055c803618046000be0aee7c012e1bf548001008088eb005c588050886dc8001c17cbb0001a080141b2bee5c81a40845ea1000374801c,
  0x85e1090000c080060800e71342d44803609ca3800e634049c000a550458001808003a1056ef8807e081b86500054c80440c8d7c0156080307906cbf8861604b3540008090c04002809072f900003c8030c4f044003660b3d0002a080004f080010712c69d0080147c8c00c6080d081002350800a08137e1001eb480188dcce40036bcbaa00020080a291004a60800c0800a7b4196f880700e014800920ad8f40028bcaf0c00080867ee500005c802a080340f026750801608003e50134dc805a16e870001e08002a100552c800c10ff5c00ba01e8e8000c0813e01000630808008047c3000f50800408025ab01cf08801463bb60004e0812193001844803408004cfa08f3c80960b7210010a080081500454c841a08c899f000028828e08c7775000094802e338f10003008018d1003ab0801e27b01c001a080018d08001af012fe1001c1468080012086984700003c8008,
  0x8161210009a0801c0800269761cb880544c6980001e07fdc4002c02a3f40028019b3c01dc080546d01393c805e0801c5500433880aa068a3401d808018b9001eb4804a080de4d000cb0806c019fe802aa03b6ac00f6304f08000c081fde30001208080611660000a083c40300003c809e080396b04375080480345800016c3ecc40002064d500004080038f08ad08800c080132d062d908026177a540010080032911d06c8038592a2c004608012b33c9a3880de08fa84f00002485c043e9a4007e08001f3080033b02873100660800557090f0480120800a63005e60804e080f29300032c802a0801fff00c2b0807008001a5017370802a5b89b4008c203494007e08219a700057880960ddf2c001e0b2c000084080625301e5088030b12128005408004630235d0802e0800647c1e86480120806fe30009f0800603af7400247b087c003608017f50014d08078,
  0x816669000980801c1e8fe8002a080033708003f5005d3d00081a791c001c02b56c000c5dd554003c08006070063248084c5739c0014080ebdf000c6480e82ffe14013a1a978801060808fb30001a48116080010108001150ab9b1005208103270013ec800e104330004e0235c4000a217800001a206fcc0028065e2c00240802e0d04da54802408003b900b874800e083596f0006b0801c22e3a8004408123df0007d080f40802a250060d880c61cc47c01e63d8f300264080010d09fee880c80850daf00011880120285bc004c01f2b400145b1aa4004208fcc31000050805274d684000233e3d8008208184450001bc80380909949000014805e512088007e1ef6cc01860800c076e6e50809608d6e40020080006702fd44801e4937a8002a0803835022b7480baa67fc0005408008f5006c88809a5e902c000284d5a000c0,
  0x5ca7000067f0f3c002e0807033000438801482e7400108047f50006c0a09180088cb4ca80048080215b056ce8801e083962b0000b480300801b4100095480ae080274d09c240800c08001751a71688060022a880096494b5c002c082db510002548058036a8c002a949b60001e0800c9d004cec80360803b9f004de8800e0c5052100000480340e56a400740810a4b00391c80902fca340096080042d00f70080544ee1b8005e0801597007a4c80060807b710014708084080032b0968e880020800419011374824c0425a40324080009d3372448010ae6c6c0018037ca400720803dcf00b370802c329cf800784265180046082e75d0002f4805a08045bb0004c880060807f3d008ab48054080061f00563480780711cc001420cbc4005a0827ded000098816847390801e608f72c700003480222b23780044080a459004600807c32ec080044,
  0x1b1d4012e081909f00014881860806e9500ef5c80643eee6c025a570aa000d80eef700004c565c8004e087b12700006c80746574f4003408d23400080358ac005a0800db70057988006095a5c001c0807e6b000cb480ce0801fb5000fe880460801d9f00141c80740d757c00400803f670009b480420803a4b000de0829a2905a400a4024d3c0112080010f08007eb01098102fc7cedd80012063b8c000a51cb10003e02e78c0052087710b0001b08038080022d008fc080286bf2b0000c08062dd00028880062ec374001a84b4b8001816db48005a137ca4007808005cb04247c80ba02f69000121f68c40046080b74700036080060821b9f00011480360803d75034d888030080008908001cf10114900da08049e10100ac80f00800d87001f34802a08094c300abe0803a08008ef02301c807e01d490006c04c72800420857a4300009c84e2,
  0x801381017674803c08068d100959c801207525000900803307090050806cbee308005808821800c8b9e9d8000a2737a400c0022b3c009e08008ad13ddb880180818b270012f880060832a790001948052080668b0003488020036658002801e318005c35452000460a2442f00000c82ee0374e803740436d00024080009d080059902aea90042080092f783124800a0eb7d00014080131900b4c880b40801247003ca081a406b2880078080060747aa18803408001e708003c702ba41000259981c009408000896f9c5480200812713000bec80d069c1a4000208004eb3a4b90805e2161d400660804bbb0016f8802cc11e30007808001070180a0802e10000131b65ac802a3984f0001208055630007448048061824002a0808465000cd880061b8a3c000c088a3550000cc802a128670007e081c5d10000b480907cff1401c226aa5001d009b1d00016,
  0x8000ad032af080860857cd900011c872a081f29b00009080682574a000160826eab00006c800804ea94007e108898002ed0da9c0032080d7cb0015f880d8080112d025af8800a2c408400124849800024080125f000d0880128969ac001208078e5001d10801808146e90027c0800e3580940040d1808c0020094087900001c8018080013902319480d6080047f00b718806225e964002808002bd00684c80aa08045310343a0801808001b10182f08022080134f006dbc802c3c685c00520800a3d001ad0806007d190001e086debf00003c8018083345b0000e4808a299b5000140800f95010228803a080062b009a7480500800611286d9c8004b9ae1c0026626120000c05837802f8049b7800ba10980c0084a0023c0006b29fb0001801db2000140802267017398807e0810bb300010c809a0805d470200e880060802ce100f0cc802451312c0344,
  0x8012af0b605080a80805f5d01e320806408027ef0091c8801808360770000a8801837b828001e19389c0006042c300014ae4e88001c080078b035c70809c08006f140c2a8800208001b108002950085fd00340814347000dbc803027bab4000804657c000a0801607008628804a08016d900122c803c0bd5cc007608001f3008430801808001df018b40804410001a3108ba8800601e0c4008808031ed00a5cc80121d8cc80084c1d1f000f040e6f0006008000530e23b08278369860011e0801c3d00933c8414080044f00f714801a163888007c0800a49450990807e0800a8100b36480140803c970644fc800c080061f01d7f48046080001308000e9187e790018080179f24e62880620819d21001bc4806c080021d080038f010c0d006c080098f7bfcec800401be34002a080181d05ad6880080800a9f0759e8800a0800859001f44805a3d07100002aa3fec013e08007eb027ad0806008013d500187080047948f8006c,
  0x73bcc00d20805a0d000ca8800e3cf16c001c0aacdc0042080011b2c1cc0800ea97e7c0006084fb4300008880540800fad00d330817e080252705fbd481a41258140078080d27f000b64800e2815a00036a8a84c0048080083f0382cc8022080179b04386080c808023950019d0802204aebc0122081ab6f00045884de080010d080010f2c640d00a401a254008a048170000496e4d8000e08003d7248774803c0800a7b237b14802408008150146fc800402baf4001a080003508006fb04a4b100040800305006df8800c08002b300a9b0808a080094f94bb4c803e08022e1007c60801c0801c8d000fa88042080268100072c801e089cc4100001880509ced38038401ec400046444ffc006c08002090a7c64803e08024fb02f060800a18762c007e080425b00951080d25c7e3400900c969c0024080082902a8dc80120800ffb0025e0809608010a309e8bc803c08b4b4b00009c80d4056aa40192,
  0x780314000a0806c19002370800c0806949017e08812c08023270423608030080016f049f8080320b5f94000c08077e900512c803c08000b308003fb01f50500de06f4d0011e0a1e2c005608024410b59b880b4524f8001a8081dcb7000150806e01fa74039c1b260c010286dd7800700801a21012648803008000bf3a84c880300802e030a41d880de080014b0666fc80ae08008f50067e0800647304c00020805eb70021b080480801d4b007ac0803a081afa500108c80560801e2500d4e0814e080a897001524804208000e30d1580803e080074f73d7148012080008b094c608004079f080048080065b05c95880080802f570015f88066080118101ca9c837e1ff03001321ba93c046801c47400100819f5b00015c802408058df00e2bc803008726b50001d4800601b978001a08009ad00511c80460a45c80042080079f7048ec800c94f0a400240801139149514800205fb40006408000c741be78801e,
  0x81895f001f708004be14a8000c0462300012080970d00f2dc807e080084101a9d0803002bef00002b807740004154d04000e1a8708002e080159b25d7fc80060801e070c078080560881fc100008c805424bd44001208008f5002fd883d67be3340032035a28004c080008908001337978e10018aae8f000420801933000a14800e0b8fd000f6080004f080052f04f39500fa080006508000e50278d1408666f60400464e87180038be65b8002a0805243002a648138080f9e90026e480880800b2312edb480320845d39000190810636756c016a080023b05dd108022422754003c081000f005184801e080044f0037f8803c0b87a0005c02ad28003a0800fa30224c4809802dfdc036a1e0ab0033008008bd009ab080121c21d4002401de440026a53a2800429330ec00061fb6680012080222101a4d4800a26e47000201a7c700036,
  0x80050b046d3c8064062934006c0819eeb00009c8030d61c1c00b4b80614000e08008ef004f00802808913000920271b400180731d4002808007f700530480140817fcb0000d480580801da502dc548002126e500108131da0009a05180402dc0801e2500b4cc800e080ce0b000818845003bab8007008015bb040fc8807203de9c002014b41400180228040006056a6800a008000e901a5688030094bd4d0000188048080253d002f58802602ab3c0010080fb9300015c81280802f4d00053c80120806c7d01517880105f077800bc080010d02baf0800a08038dd0238a480489c91bc00329ecdb8004e525a4c000a0a5a9800260801ba7003c6482880845c4d0000c4801e08002330b6140816008000fb0b9280820c08004b11bd0b8806a080c1db00585c802a080018d01d640803024342000140804e8b00ce68800c0814db50000e084a41b6b380054,
  0x943f8d00000c8024080103907776c80e0080289700077c807c311ed40230472bdc0114081d587000f448054085597b0001248058080163d01020c80720801139007a70804e45819c0092080044311665081aa0876ec00b2080058f0405788146038a440040080982f003864814008007d3004bc480100800dc90010ec806e0a4dee900001080e808000470800233233521003c64efd8003c4ba050006e5e748c016c080260b000ef4808a38ad0800fc08b5f00056080491f002ddc80160801279003af88008593be800543f59200046080472f007f5c803206aaf0022202fcec02a008027370acfcc800c0805b190017448054080175d00136c802e08010fd0074d08042080013d01386c80840876fc00da0800455038810800a080007f01cb9c80300800c73003edc80660800cf745fab0800e090464000a0b62e0004408001b1021ad8810207f72400180c371e3000004809a6057f00056,
  0x667ec0084219f9c008c01e67400fa0800595005748804808477e5000138804e1676ac0002090188007e01e5b4001e0802fc302e7c08004689418001a4391e4000408001e7011fac805a08017b3005508803c01ce90000808008151de3c0802a041fe40196044340023a080472302844c81163df66001360aac6400f608005f3068388801e081943b0000cc80a4904d0c0064080346901842c8056069010001201d15c00fa080494500067882220805cbf0006fc80566ece480004082283b0000c0800608079d9002d54801e080065300ec28800801bc280012083634d00062c808a2cf7100060081a639000430804c0ebfc80026080384b03274c80880802861002cac817c0801813002d9480ba568f1000cc0bc068015004a3f800b80a6e1800da163c3c00427f277000340801a4d01d71880840800065baffc08006,
  0x800565007f94806c08012fd0024348052790ab80014239ab0007062d570004e1ea97400080800d55016d74802a4524500012029c6c000437947c009e3c57f800640800043080010d2eab81006c081091b004b18801e0801ff3111c84802c0802ff90009a4801619eb58000608006532844fc808c0772040124080009d0275f4801a08044d70070e8810805a238003c080349d010ac085640243b800820811c230001d4804808e2d2d00002480ec0802ecd017444802808006d31f23cc800e08a3e970000e08006463c3c0070677034000c08020e7006ccc801809c9e4005608007eb00c340805e1eb76c005a080486b000390803e06c494001208038cf03a0d080844d451800dc08000a3080039702f0d100c208029050032a4801e0a035fd000010809443a358003008000c108001d3031219011a0800b2db56eb480b61397d803c4027300006e71d74c000608016af01dc78802e,
  0x40218000e08001eb997274806a080d12d0017e880540801181002b8080080805d6d00a390800c73afa800040800d03088170801808029e9021360801208003fb0077c48072080422f02e4b8811c0815aed002f208022080107318ec7c801a8973c8034201d144001608000b50800301033c19001a08091f100fa6480580ff18c0054080045576ac1c804808008e101293c816853724c04522681a80036035974004208197c9001bf88052080134f38b3bc803808268d3000b7480420563e00010080067900bb80806e02029c000a3525f00066100001f98424c802608005f3089968801c08217c1000e40803c0a9ed80018082e25b0002b8803c080007f0800175049fe100480800593227670808c080648d000fb8809a0b565c00660834a6b0002588120d03d28002c080177b002960802a1340b40036080296500356080181e823000300214d0001e07790c01660817e390024488252083187d00014482d8,
  0x1f66c003402496c003244b468003c15fc40000a278ab4003208010a3108cf8800636be7c002808009f57eb8a48042492378002c12d010001820a4a0001c19d868006e0800e5954d68480ac186e64002a08055070007e08042bdb7e400500da1ec003c16f51c010e55c508003a01b834000e79be78009611f6140124080534b019ddc80e6105358001c083ff5500006080960814c9b003654800608340d9000048806e063e8c00520800737024b5880682979b8013c080000b169c20804a080a3970032d480eea0c0b00140080040f009e5080be904e2402be08003a959de58800808035a1039b78802e081da050002dc800290edb8001208091d900146c8028d88724001a0800d691aa02080100800eed015540801e08009d955c31480500800779008df482d00801d4b0260fc82c45bbc44001e08007518b8c808034,
  0xf58800080080169f035080806a13d664006608279dd0001e0808408085a90024d880380807f3300e2e8803c0670f000360cd9fc00061b29c8000c65b760005808006ad00783080200800101080024102035100cc1b83d8006a1eb7fc002a0996f000123853ec00a402516c02922d9660059608c586700001c80120802d3b05a370804808a4585000040800aa4700c007e0800647004110800c080a2af0009d880660800821013d7c802608013930181008030ad4860000a08b908f00006c801a0800133235b38804208005170034e4803a08006851ba8608068080708700cb30801608002f91c6224801a03ad90000a0418d400ae1c80c000720393cc01089e052c00020800107050288805a7f0b44000410a8d4003e08003cb07d2d0800408062090002888230080729b00b12880061dd01c00121bc66800a23c2b0c001c05c46c05fc,
  0x49c2c000c08025cd00e634802629e6d8005a0802f0b00398c80160803059001ae8801807a20800e601c49c0046068a3000fe05e30c04de030f7801d6080139d062af4800483604c00320f2aa0001e067d24002408006d35dde94811e5d762000380802a4f012c5080e87717e000260801d0903ae94801e0803b89010a1880165a2e74003208008cb233df8800a0801d9f0139ec80080803d3f0007e48048080026b0174d4803a08000350b05e0800c0803c65068028800c08009d90025508090080003b080010103fe71009c080c109001a88809e0800a630cae8c806a08000c1080017f0201d90006080546b00048c804a0802beb003788804c0800fad00c27085fa080009d042e34826c0c0756900000480220d1d0000200d9e40001208008ef01396c8024121054003a080065b054960809852e010001008001fd0112b08084082bae90002b8800c9d4d90005608002590560a4801608bd449000018800c,
  0x80253d001b54812e080d0a3000d788006080486b0309bc80040804b3b0391148024080078b004164804ebf7990000e10d044002a7ed8a0008808895000120828e610007748144087245b00002483aa08001cf00a4b0801608263d700098480028dc4a0004e2e37bc00961d7ef8000a1a418c004e1087680032186884001803139c01000800281005b2c81b808002a10247fc81ec0801279110e648094147ef40054178a34004e01f560005608073810011fc802a0803afd0074e080180809bf9000ef0804003f4b000665ebfb4004e02cf58002a06354c015e5394b8010808dd327000058810e080028101207c816c08127df000b1c8006080060d08006d3003af900a80c5c28003051d308002a8b4fdc00080809f370001cc802a034e80011a02e4240046069540006008002e3261600803e08036b900ac24805a080baf1000b30800a,
  0x8017e900e3648042040740002c0801b65054d78803a080017f05ddd4801ad7864000c41baa88001a0738d4009a11a750001808000a32e42e08036080033d1c6cec80a809e91c0008080025f083b84802a0808215000c80804808001af359bf0808e0b9484001a0a45600066080745d013e0480460804c7f03805880602131380090080d12f001188802408078d90002a08020080136d0802a0807017d30000b0081fb6d0001a080781febb00192b23f540360085c4c02ac129214005a08000ef08001cd00fac1000aa781dc001a2e782800a002fcb80036019e6c000e095ed000640db168004e0d6e84002a16a83800660802047015e1c807207cff800240800fb35abd0080068104d400720801253002e5080180811bfd0046e0800e08001cf08003a103a93d003c514e5c005208024a1009be88116080337f00052481c008000df012c3c800c,
  0x3fa380054d71b1000027a0c9c00120800821227f488010296d180044080032b01a440800a23040c0002038d08003606da0c0034c2fde401d007c5f4000458d274002a0800e8720dca88018080038f011628802408008710097e08018080078b64ffb080780813997000240809008015c508a4e084dc0b1898006608002e703d13c802e080097118c540807a08017ff00126480160802afb02c9a080e008001cf0c9fa080d6165b7c0038080119b0500e4802a43fdf0005808005bf0033c0800250adac00cc671d8c0042055be0005a082b37b0007e48036083eeff000380804204c234008208016e101a748800e080953500040c801c084b80b00024c8042989760001808bea11000030800c1cb82803aab682c403725d3f200030083021b00094080580c05d0000e08dd3d500001c80600808d0b00dcb4800c0eed4400700b11a4003c,
  0x80115f0021a4801008000d306b79c808c927f34005413681c00120801459009e78811a080010d0192c482760800745094ce8833408007c3008e208026d9967c00fa64362000a8bab2b0001e3ea0e400082f13bc001608024dd079068803245bb7c00486b5d2c003410bf0c001423f5cc002401c64c00224805280062740264000c443564000a08c6280006201084007208000e90fcca88006047f7c004e08034c9062640800c0803121002f58803c08006d306b2b080140802a8b05a7a88066081244b000b6c802a08055d9005ab880460281c40078080033d019c14800e0a49ce500001080040bffe80096082ad670000e480960d4cd0001a083704002a0808c99002c38805e08000ad65496c82060800655037d6081a208019db15e064806e019f0002e2081f5c025021fa5c00140800233011224802a05dfe00034,
  0x800fd102cbec800208819a90000c880520800fb5032e2c8008185e0c00cca35a3c005808005151bf78c80080980e4010c080b0e10001ec8002023000002203360c00da08001672be7288010024a38000c080055708bdd080300800409041250802a08006fd0074f4805a080009d080028d0c9c49000210f9cc0010698a3c0056023318007276dbfc002202241000785c8380000c4d953801b20ce8cc00c4924f6c0396b5dcd0024609310cf000024818c08000e90b74bc8050080083301354c80160800359009ae0801408006230054e8801261fd14003a61c620003808000c52455308010080008908001eb12129100626a65c400482d54c4001e34ee00009608005098b144c8018080bb69009f448030021efc00f65e2bd80070c262080020b227d8001c0800611654f00800201ebbc000a171f480006080011b080023b01fddd4038,
  0x81f3730000cc80389c0334012627c808001059581800aa037db4007208085f90099808010080166d02e620801a07f874001c0804789000684801a131ec000a608121d900042c80080801795004864800a08004258866b0811409059ad000018802a08387400020812fc100149080ac0802ee7007cc880262b55cc0114083cb8300034c825002673c026408e68c037a08004d50121a8801602c3640006080007106081080320801ec1000b2c800407d6dc002c4f2344001608000670800955027d81002c08038c9000ff8802208032e900138c80ea0800f0b080910802a0a2cc8b00000c80800c6f7c006c606a1c002a080011900e930802e0800dcd010ca4803e0804db1000f28802a03818c00b2159f0000086100f000b419bd28002e080031d25334480e41717ec00f208d7fbd00008080ae08033d3000afc83900800e7123574482ac080050b03ce0c801008000c503fa5c8030,
  0x801945001ff4806602af8800c01d6518004c38a6300008061a00005a0800c6d056b3c8082102a68003601b62400d408000c501ab4c8028104e4400562817e80036081466900174480100801e250026ac803c270ccc002a07b4e000380800b4701ccd0808e080e69500012c805c69925c0226089b08d00003080f808013d5010d6081c6080137b00483c80e4088c8d3000024831e03fb1000260899c71000094802a08000f103f610805464e29800762ad4ac001a03f4b80036021fec00125ccb78000a08017ff00227480c6038e68001e1ab26c001e08435d10000c0803e080801500e90c80480946340006080081500357880ba0801f670017cc802e080026503586880aa04c6940028082b987000834835c034fe4001206413800645fe77000b401cfc800200c41f801ea97c05c0080080020b5686e48040,
  0x8004559b13008002080247f0182a4802808136c0002080006b052dd8802a080fb4d00016c808a08002dd057a4080161aaeac003601a7a80018080409100742880300810fb5001e78816a3de40400dc19a8bc00d208075b9002fe880aa143dec025e0aee38010801abd803720446b4004212bf6000220221340086213970002202a8f400060e52c0002008013f900938080185e7e30002e0800ddb00495c800c169f14001208001190cece88048081e8ff00031880120800a3900b784802a0808df500189080480801d990098a0801e08003471f24748038082f4fd00008c805e04ca58002408aed00008080074b42ce60804c08045ad000558800e08002ef0e5dec8046087b0a100006080781186500204080cd2500028880060aa94c01760813e0d00011083881b1ce001143c51a8003c0800035053880800862a4f000120804f7b001234812c,
  0x802d6100b10c8038081c38d0005e480222243a001ce0805bf101209c801e296ef8005a5f3f040008d5f40c002e076608007e08017a5001d7c82220800359048fa8826a66d404004208039ef0045f080081578800006078614005e0800ce505ddc88002080246b0269a48042080015d0334f0801e0f9d6c0028080026900e57480c82b4954003008000c12f9894820a08003b9005960801601f29c0032080264b00d4f0803a04151400800803dcf000ebc80c016d974008e08091f300fc00805a08005110158f4814c080024b00a5f48054080a0e500425c801012cf240026085c1a90000e0804c080febd004c0881be081557d002fd4843804759c002e08005770b6940806c08039a70286c88018b0eba800a2080007108000ad090fe500261f8f58002408001b11336608034080065b151f088026587644024a13aa480036080823100f9cc807ea1e95000080802011001ca08010,
  0x9293800100802897008d48809c53c9400024367f680032037ce4000a0801541022b0080123fcabc002409d1c40044088aabd00002c80300802beb0007e4807c805cec000e635af8003408000530595b080fe08062a5003934808208dfe2f00003080442bb2080016cf5c94001e60d2c0001e08000df8760e4801e94f7b80026082069b0009d4802e4aac6000f20800a6700c134804008000ef01c914810e080319f01ec6080c20c9d34009608027c1000c10811808001eb0aa04080e0080ecd7001600824a08007130085bc812e0807fc3000d7080fa2ec0d4000c01debc006202d640001e0520e40028080377f04af4c800c2cdda4005608082b500103080060807c1b0049e480601e27c400300813f2b0000ec800408008f500c87c80440800b2d0076848082080022d0771f080200807d1b0016f083342146c8000c09b790000e02f7ac0040,
  0xd692780026088ea390000c4806408003e508004cf008b1542820800191352aa080ae080071f00a16483480802ab900b85c828408ed26b00005c802a080079f011198800c083ef2d00020080482b843000121f94d4000620a4c0006001a0800022064a7c0036087210008008096c1000190803c0c7f88000a1ddb340008ce4d940006080a7bf0020c880280cc7f80042080018d0d7064800208175e1000110804202ecc4003c560d34000c080e7df005924805808019c70091a481aa0805b2500037881ca08056f3000d9c802408009770608b4800c0833623000064802a01ca3000a208009251a05948042080096b03dec880163296ac002a0805dd70003188018319608002a0800e2709b7e48020080348100640c800a080022308002f90260110042026cc4000c08699350001a480680c1e5c004e08002a504aa2881ea0802329004494815e08ead5700003880de08005bf00811482d01b781402e2,
  0x828115000138802c53db50002e08001eb030eac802aa87c800002080040f0127c4802a01b8d8001208001af04034c807e0801ba70086c8803c09687bb000010805416cb68003c087937f0000b0801208001d308003cb0082b500360905c6500002080360814491000c64802e0695e8009c3931e000440801c33126ea880de1472ec007c080004f037224800e081c32b0000e8801608006fb20f094802a0800dff027708807a08006a35d280486a80a6dcc005a0800493094990814420ee38003aa6e99c006e03d4c8002201e6b4004a0800f29001420800c08007e100390880546e386000400800b8d122760802a3efc4c002acafab800060801f67007a3480360291000006081028f00117c803634c638003009ea4800843a42e000800806cc70004608052080166d0359ac801a0a3678003c08000e902d170802a080374f002b34803a301518001e3fc54c002a,
  0x8001f31a3db4802a08005ab0ee4d0802038b1b000d80801fd3004660805e15168c000c093a55700000c80540aebc4001a0879d0006a080019108005f30134350012852a38002c0800af11308a0803a0802b3f07371c8002081de15000158800c0826b93000670802808051d3002400805608009d905a60481923708d00102080db8f000334808208001190624a8817404224000980aa630046801ce4000161fda84000e08055f3004d9880640815be10001b0800c080080fc7ff3880020dca2c002e24a968000642957c003613f44000b408019a9003438800c094d40003269bdec000a130f38001208152ef001314805c080089b0419ec80840807dbd00268c8042029f20000c08135590002a88076080014b08002dd00ebd500ea08001150b4c1880c8028fb800ee0811cb3002d3c80480820f27000c0c818e080e8bd00037082985406c0015c08003051fa898815c080006d08001b10b26b100e4,
  0x801d350198e08016096384000ebea128008808004270611e8802608018f500397480400c018c004208004ff018828802008001670274e880c6cf2b6c002e0800b7b00bcd0803c113778003c0835ac70002a080120800d4f2a375c801a0800f31001ad8809a0800ae705e4048038156fc400de080015100b8d8815c3599b002cada5fc402582f2fe403a20801feb001bb88046096e1db00000c802a08001f30269e8801227993c004408e709b0000148022082cc2f0001c8800e08972c001626ccd0002608041bd00cf7c80040f39fc00240800013080063d0c04bd00020829e610002308018080071302b780802e0801ead00189c802a080004f07b21080205b87f0001008005fb0af9b08078080003b0ade80806c0493380296081b1cd000c94821a73ff9801c8081427f000738803c080009d09414080189ef8b0005009559000a008015650340b080ec0802c35000ab88036082ec2b00004c8064,
  0xac00400400282b40026029ea0003608099ad00025480180801fe700509c804c03212400127d06880042195e64003814365c000a0800035080035f082b0100080805a6700b8d080a20800db701a1d480cc1f7cec02469208d80186080a26b0046dc80540800f4f0d969c81120800d3d1cd250800638b35c008008003c70c4bc48016080910300088880121712dc001a081d3b9000220802802f550004a27268c003a080d18003c080af75008430803e0800a810050a480a808188c30001f4800448717c000608003b900d110802009a73000520804d9b00bab4809e0804ce10247d0800c05aea802620747240096084d1fb000138803023ea5801b607ee64050a0802f51036948801408016f70ad0c0801e0800191013b14804819b8b40006080025901103880160b4294003008136c700053480f2141f68002a08dee53000044802a08006fd03b7d08018,
  0x1b28a000d017b140004408002331bf238803408001c913221081f21ab1ac00023f55d8004c2ab2b0004a06eb3400de0811a2300070081f80800d790024508034081c7fb000ac8812e1783dc01840800017080001f2c336500120800c9108c22080b603b86c001e736838004e038524002a22adf8000a0805f770023dc801408005bf3a505c80360fc9a00022080189b0063fc805a0800059080017b248b3900b6080be6f00035c801e0800b11096640808e08000bf02d7a4817a241ad00144154458000e0800dbd05cee48084080f4090032b48016080253108917880f066502800203b0a6801961496dc013e5a6e70005003bbd0004211962c009c080017f7d0924801e0806443000488804e08105f10002cc8010077304004e08004195269e080b0c7a140004808009eb2c0150835208c36f100003c8116a0f16000100800071096840802c0cc848001e,
  0x2cb8c000e0080328d023300818606e134007208baf00018085940100026080a6045fe400980807a5f00571c81fe08010af002378830ccdc990000a0800e4b078c6c80720800b8d0a46b8801e081f9a9000444806851d004006a0800b6507edc8801e106a34011c488984006a5dc990013e23505c001e08000350800043054c4900e408012df3e1750800c08019b1016848800208b8f4b000074802401e7e4002204a0e8002c08438650000b0801608018ad022a4c802003166c003402cc94000e131bc00052080b1b3001dc480620513e8003c04ac200022bdfbc4018c0800737066924841620ef5800ea08003f101eb8480040e4f9c001406ce0c002e116178004a55adec003453e554009c2f6b7400860b35b8000615feb400280201fc002607f250001e08001df132ae480700827a570004ec804a,
  0x3c0720025a08123d30024f4801c0805f47000864802a0800e7d1f22a080720801669001a6480140800083080026b10058d0010080015d0931d4c0120f42f0014a08043390053dc802c0e96b4004e080422f054da8807808000c1080027702285901620800257008b5481200803d4300dff480520e4810000ea1d9dc001608001df4d230880480b6808007414911000ae0824acf0005d4811408319e10001ac809a08006f7080076d003829000c01ede0005a3f801c00080283c40016082332d00081080680803f5f013ea083f408001a308653880c609e20b900000c81b024444c000c080028d0d5ce48030080db23005ab48026d6b3c8005a0800fd1030b0c808808007eb0345cc8072080159b001e60807804c4d0000e0689140078023684002446151c000608000d30bf8f0802408000ad0163788022081afe300066c80a80800af1007aac806e08000df05d838805222416c000e080018d2242a8803c3ee9600070,
  0x8009e301df3080460801faf000d44803c4e78cc0012093df8045c0800b2d0294308020081cbcd001450800c0802755004b8880480800557003d48801e4bd184009467e4d400380800511007754805204d0d0007208009fd0ba99c829c1e841402680821a3f0000cc804207e5a0000e0800503139e34802a08001a308003370295910004080020b00cb88802408005950376e0800e080a111005cec80187a8b44001e085fce7000068801e0ef8cc00be03672000cc088cc8018e0802ff900ef748118229fd400320808b570060b880120259dc00402e148400560806b8700689880040800cb3371e80815e080374901d33c8006080c3ef000368805e09771f100000c81820223e80088082c06b0004f8811408002a5026ac0801e0809d970001a4801203b8200032080141b0cdcb4803c0801ec70014ec80b40801e130bd3d4800c0802ec100bd7480785414240022080013908002cf011311017c0801387014a88825c,
  0x8002ab008bbc80185f6244000206b4b800183ffed800ae0807e0100131c802838c5ec005008059b101253c80b8041d6c004208005936b620880c8124498003c08005ab00cf50800a06d55400e0ad2f9c0094c446f40020080158f0072f48622080c655003ff0801a091c50d00001c800c01dac4001e1a4118007008231710000a880300800e2f0036d880e64d88ac009a080044f01ab68800608005d1004c2c800c0951e8300000c80a2589320000807e7f0003a082be430007bc809e04fd2000f61658d4003650528800403869e800260f68ec010223db980078080116300db0881e420ab4001220802c41004bec80e408208310003d480520800313078cf082243acd48003a033e1c000e24d888003a7d47a400360800199058ff880507d2988004c08000b501f0e08018180a50002c0801625091cd88024,
  0x8001e701aeb486e4074c240036080018508003b9019859006a0800815012c0c806cd34db400260ada70000408010250277f88006087ae7500003c803c2b562401221dd1c0001208182cf00043c801008141ad0013a4803003372c001e1bf1e000240801a3f006858800c0800025164400800208f2da300001c803c8fecfc00706e385c000e0801fe1000958805a08fe9c009c08010af000ddc802808248ff0001d48014069004041804893c007a080078d1bcd008004081886b0000a8801a0800af10017448076080122900a158840808002bd0114488054080137b0bece0800c080003bae3468803e0803bff000934801e90a1900012080013d50c044801e0801981001310801c0edd38001e080049300771c801e08022250027c0801e08075a700087c802a023370002605e73c00dc081907b00045c81e24a3eb8000a0807a1b0004748032118cd0007008099d70012308014081413d0005d88016,
  0x8058b501250480c2081636100043080605c5910002e1627a400300803b5f00057c807a241a80010c0801e95000d68802a08000490ac0bc806e066148002a0805aef00aaec80120f3ac0003008001b7648a60801e0800277007ec48046394bd8004a0802b4f000634811e56f8f8014408258290000c080080807e67001bd08004081961f000108802c08003fb7f271080520f2db4022a68b2b802440800ae70041108050080146b010bb081e60800409080050b00dcdd0016026dd8002a42a92c00080b4734008808002ab08009f5005845000e0800305157498800c080438d01a650807e081068d0001f4801c08051c1022f2c802c08013ed1f847c80280826cbd0001d4806008056ff00cf9c8048080139d00d2b4808c61da8c000c27dd6c006a0805a4d0049e0801808007cd062af08044100007fd78fe88070080023908e6f880240801b73069c0080868e6384001e080fd19000518806c0dc820002808021c10bc07080aa,
  0x113d48000ca9c41000980809b270052c08010080065b01c02080300800f6b5055c080540823e2100028880600803aa9029358805408000c70787b0804e9a239c02a827ca5401c208000fb05bcc08004127a8800064d772c0096080041902fd0080300f2460006008002ef0b4360803c0fb1d80026080faab000a6c813c2a8d3c01822d2de000360817b99000614809a080067f006c0081ce040f8c000e16cbe8002a46a83400120a6c90000c0800c0b002d28801c1ae08000240804613001cf880320835c110000bc80d80865240154080010701cc14815e0800b2db6ddc081840805a5b000be880600515e800720875ac002a08000b34a04c080d496a178000a0eedc4032c5ef4bc001008013490396fc801201b168000e0802fdb00622c80240c481c003c08005a7054fa4801005ef2c004a05984800a6440e14030c,
  0x330da0004c0800107080065301b0d9003c0bb290001208006c50201cc80800803c4f0176ec8190080215b014a3c8078c385d400ae080033b12a8c08210080fe9f000420832a0aa07c002055669c00240801ef700616c80480800c4100190c802823ed3400620800a310c8320804808023a700ef50802e080993d006f6c8096027a9800c20d08c4004e034be8005e3c1fd400080800425013c84807805446400461163a000241c6608002c080004722d60080525000c400381d0c54016c0800a3d03b8ec812809ade400dc05454c002c7c46fc003c066b8c00960801d5301165080220e037c000c1e06cc0002080091d001b70809432d9a8005408024bb0347a080803d6ca002040433480216080071f0167bc80a808011a700bedc801208032f300b618808e0a8084003c0800ab500911480e408001cf00dc2c80140c6dc1b0000048016,
  0x88d8b300009c80482b2654003021f2c400062f218800561000013b3950c800c080d9a900019c80101f7db400d208004cd013860807a0831ced00010480040800bfb00b37c8050447164007e08002c5053ae880ca047c7c004e08000f1080010f0a6d8900260c284eb000004807ebc3c50003608009c704015c81b008601ff00006480040440f40030020cdc003c03d92c0008709b1c000408008330134c4802608bbbd700004080580807fb50020d080a8080030500f6c081dc08001c9169da885f4042b2000280dc0b0005c1aa518001c0803373009720800608021e901353c804203dd10005008009d9003110803a0827e170000848006080004f3befb08018080004708aa80802008003c7029cc0800a36540c009e08035770007f0804608084f10005c480f29ecc8000b4080030502456880360801a11074f5c806a08002837b5fe8802a080031d00df44801a14ba500036138b240042,
  0x80166f00af74806202d2b0002e0800dbd0017f4804808030e5070f4480187094f400d8080064128a6f4802608001e703c86881180804eaf000b28805a02e8b4000c0447b401760800cc71d14f0804c0802f0b00fac880da080233500783485ce0b31a8001a5b41f400340807187000234800808005030186648070081a2db000144801e0800337121a408138021c900032080766300025c802208003ad0b27e8801ed7d45c004a08001331e6998802a20e73c00720801cc9072260804208007cd00927480041a60f4006808001c108003b3015fd5001e0801ad7008e18801008003730d25e88014084ac0f0002c0804c080538f0013c880ba083706700021c809806ef44002e8c41380048080001f080003520f9b9005008810800ccac58e000c669313c00be08080e7001728813446235002f8087f00004a0800557002974801e0802d71007b1080463789b4008a3db150018825fe80014e,
  0x82bd750008b8803c2989e0002a99dd1c00060c0a80004a01f19c0006080002908000670c68e100403a87e00024180b28000c0c1e00000203422c002208158050005b880540ffb70003008012b3000e10800c080007102182880842798d00014080088300b64880040804adb0016208054086b9930000d880423c633c00240857fe50000e480321d645803a20831f0d0000948558cd6c940048080503500039480ea08013f9000cb0800a08004bd0145ec804208c979f000018804222acf4000e080cb09006a5880042bfcb0000608005150eb6bc8036399288002c080cdfd0008e0801e08e06bf00001c800a0801139008d30803c080028d3d00c8803008005ab006f188012080016f01fe0c80480f7e54000c100007f376fec806608000f10dab208006355674002037bd840010085cd4000c2155d400200836d4300028480060807c8b00a7b080220801837014a54800c,
  0x201c9c0012080438b03fc00802a0836ccd00006c80204bac2400040b93f400420800de57a9e20805608008dd03037c8078080050907501c80580806f5300435c81440807993000da480bc0800557058ad48460085737900003c80840802e2d029514817a08000c58639b8800e0c3877f0000048004357bac0020081a005001a2c8054061264005a0801de1000868803c39092000420838f7100044c80300801b230d544c800408004550088ec807a08005d10092c0801c0816f2d001548809c0dfbf0000208244390001048012080585d0031b8802e080b269003a148072275d48004a0afbd4030009cb805000014803a0801bf7005e2085d8cb18b00006083c5c0034081bd99000084805c0803d0d017b3480360800b03019b2880480829e79000118805208001519908c4803c097ee4003802a3c4001658f4d00020080006508009f5024b9100100569d0000e08061b5018f2c80880800eb1003114801e0802b3d0469688018,
  0x806dcd00031083ca370ecc00a40809947004264800a0f8280003004f1a0002a0839ccd000174808008007c3010144800a07ce48000e0802d4d00e9bc801e0800b6f002d20802877d270001a0f55dc005208062ad0009a8803202b3e400700541d400360f44580018080064900e898806e479efc0118080021d080055701080d00560806c5b0045e0802a0819033001414817427b4040006997018007e0801c13002e848046b0b65000780805f11000f60810e0800c6d00324c82a608523bb000048825830fc48000c0801bd70054f08008088cbd9000020802e0f593400d8080018d02094c802c6100540144080bd95001904802e080448001e0b70b4001a08003d7022b888018080018508001b103782900460ccb340200080009d04c4148030b256bc006008e97110000448010092b51b00003c803e0800f6b0088d0803c2df788003c0fce800042020b6c016c,
  0x8b08df000030800e338354007208018ad00275080940806a93001158814a080783d01674c84f808005270cffcc801a06395000220800e95032bd48050080166f00136c8006043160000a119cc40060080b07d009ce4800608000533305408050080012508001370c382100b2083c5d1000204805c081ea430003348016050958001e085205500005480024054180024110990002a08031ff00106c802a01a8b8000418b8e0002c117058001205963c00d208004fd0bba8080180d90f002ce1e929400740c8391700000480c43491f40054cb658c03360801b9100b8b0819a04372400a2460478006a0811167001854802c069d04002e0800655017730801a102dfc000a0801ba70020e8808c082603b000110801008000b5105450806e023e9c000c039de40034081d86d000e6481760802467000638804806b55800fa08001c90af794822a0a95d00090,
  0x10be40002c7439a8007685004400140800b7b1ccc4c80ee08001f702686885a208106450002d4801055d13c001817e68c002a080035f63fdb080180800071b90e2080020817711000e7480220809343000a088042080015d04b5dc8014080e95f003df480b40c86a400544ab9540010080346d0086c4800e95c8a0009a08004cd00582c8006080084101d4608024080b4430049988044019d30004c0803c5b00efb88104084cd0000a080042729d06c811608032d1001510801008007ed008c70803808003cb01696080120bff3cd0000048006083f30037635f5140122048c4000124ecf34001c0349a400840751bc005a066618018e182a2c010c038ea4014c038d4c005eb7a4a000560286f4002a0722200046b185a400560802e7903d7f8801e0be620100000480785e8d1c001603cc30002a32cd0c0066,
  0x892377000118803006df48001608000350fbf0480fc08643c10000fc8038094d6c004825114c02a009922c04c21b1fc0001e0801615011ef4802a03a330004610830c000c08000ef13d87480540802911000eac80cc05ecd400320800aa91448d880642a9f60000619f3bc003603664800261e6c5c000a0800e350015188098061e08001039115800780583080084070f8000180800e7d04a610803206c7fc0018124894006447982c0002808450009608420ad00017c80361505080082086964056c0801835003f648156080421f028330801e08020290037e4802277fc100066080130d003714805a0821a790000f080080801951008ec08078188870002401da28015c03e830002e080018d0800557019b2500060800647060d08801a080070974fdc480340800101080028700f325005a100c380066a492a40006,
  0x45bd14002a08003fb5ff00080a208016e105eff482e6080a29100c6908090ad0f10002c08001bb01d2a8804e1facd4008208001a302c088802004964800fc0800f5b00e12080b2080008b02382c800c4dfebc00aa40db1000a82cc48000420f0e5c001e0800755042640802a43ad8c0034282654001e08088190019f8801e08000e308001eb0576cd0026080006d06af408064291a0801c434b6d004480844d41000060825a0a157c004e40a6300010122bb0002641b3340010080006d0b1d2c80022064800034081188d0012a880620807361003214803a0f49e0002a0332ac000c4b6654004408069490172dc800a08030cb00a578808a0823cfb00018c8006cd4b68000e083683300050c80161668900054080df4b000288801a080179b01679c8018027b6c004c0331bc002c0891dc004e08016972b2718805208010f3002c7c8056,
  0x81cbe3000e0481760a1710039c0217a8025e10cc1c000a0800a57001b18801e0802e570015fc802a15e7a8001803ef280008030c38003a0802eb1002b5c800808280990001dc804c0777240054cd401c0032022f90005206adc4004808005cb08031c800c08002e302f394803608270a70000d880500eaa58016c259f8000200800af1004ac0804c9618d8000c0684300062080668900e2f4800c08363590000ec80700802a250c492c801eaaab2800120800cb30025ec8026080062b03a4f8801e08119e7003034801c272fdc01500800b230040bc80f0084144001a080016100eb00800c08650e3000038800a0800a970060b4801eb48ce8003e021a7c0040032c64001a08016331bb4e882c2080283f03ab9c82c4082ae8f000b1c80180803347006d2c8006081cbf70004e080024043a400460801b250048308020087521b0000d0803023b4f0004e,
  0x80002f077a74801c08006b90101ac803654e268002a0802f810064bc805610d76800180801051025e88800408016e11f9d4080e008053ab0008808198080003b08000ad16445100dc08002ab078ca8800c0800101018780801a0808af1000df480909981ac006608014bd1c29a0810208007b532a55c807e080e5750004a080040822bd90000a880d203c114006202fb70003a08002330800295031c1500d20800959003f7880481cdec8005a082157d00012c80200800dc7002434850a08001e708002ab01c3c10012080465d000ab480460802395004bf080180812c49000420801e080045d02ff648006123798004e0a173d300000c804808011810014dc808c080bb9d004d44806c0803b2301dd8c801e3494c0009a080e02d000324801e0800257007d10802449e708004203c8c40038080c3e9000d0c80460236b800e48f1fc000840fbfb80036080033d006cb480300801bd102046c8020051ab4009c08000e5080015101480d00f008bad7b000064807c,
  0xdb1cc400100c15b400140801433006c7480100806d3f000f3c804847288400660805e8b01d988802c8aa9f000880800d01071e20807888b1b000260306a4000608011a70285988082085966500027c800c0801ba7000b7c808a080388f000948807272a674006e08029750009c8801008292970000a8805a7dab6400a2080f60b000690803e08002cf00cbbc82680d119c00243c6b7c000e02426000100800427005700800e41bf0c005408001910454dc802e081a69b001620800c0800779234c188246080a34900132c800208016450496e882b00806dcf002dd88170080035903da68800427951000260310940016203ef800ba076aac003ec8d448002e08001f70252e480927efd48002470d3c000342be7f80020056728003c0800241bcb3a0807e0800aab002c74808e080086905f5688074080489b00092081420364d402640802ba909e4b4829c,
  0xac644c005c0807f190019cc80362ccc80001608003d70783848008245f9c000ccddd0401c009f84ab00000c801ec942f00032080115f026b54801862b334006cd9a38c00d026a56401a608071590017988118080005308002e703df6900080808bbb0016b8800a08ec14f000024816805430c01c8118044017a0801bef01d2b080a808152c90001e08014053d680004055bf0004a080077300796c805a058e3800540810a83000100802a1b82cc00240801df5001dec807008004450cf5648032080a5e9002ae08010080026bdb6900801a020dc40030d9f834003c04028c001e0777280028080413f0003788030349608019467286001e00ec9e0009a345bdc00140a6fc400a2081165f00028085701415200016080017f0a518c81082e5d2c000e0325e8002e081bbd5000354800c0804409000654800c0800481062a248038,
  0x44ed0004608331db00021c808a337cb000841c9ff8004a1ba5c40004543c3c000c080001f0b8ca4807a68cfc00028080030100acb080560801d7b0b285c809a09cf30002a0746340308080a4b9004b8c8168080009502f8b4800c08092a10005a480281b8ff400300815503000e4c804e080061f1c10588218080eec10006c8808a0800f670030a4819c080015108001af029635001a08583c1000028800408020e3003b40802408054a9009a388194081d7a1001850800607871c000a080289f0cd7d0807208046d500249c80260c9880000c0800959004828806c0809103005db080ac08040a300f8888042080bc0300029481f402bbec021408009c7001f44804403442c001208114f5000a58802808021c100400880180801525034db880481f3728007401ae0000ea0801f7502a71c834608001b730006080f208004a36e8b648004088afe9000114800c0882d8300003c80180807bf100d8e4801e2c86b000c6,
  0xbc4a80012082e6c00020812253000140803a098e7400566f33a0000a0800ec300dac48054053b2c003243f28000041a3f580066081fdd100023480240c3ce4008a080020b01977080d40e3378026a0800fd92ec094827c08019fd020a74815aa010b8000808120370000f880ea5c152c0034080955f002e74804a0802cff00e16880160809cd90001a480623d41f800223150e40006402cd800740ff76000880539d000d4ad7368015c080c9530019f08004065e080012164e740062080071f03fac08054031148000408587e9000090803c8fe3f8000c080013d082c80801e08009557abb9c802a0803419005a90802a090326b00005480360800b29007650800c080052f907c988072550a3403c8080394d0121f4834e19a158004602beb4006e0808777003a60801e01fea4000608023ad0395c880047788300020,
  0x83ae4d00004880860807d4500e7c48066080009d02e100806a08000b502522480da03ff28007c761280015e02901400ee08842801bc4be25001260cf8f402e815f264005c0803a51003f44800a1094b80008080032900749880120806c3501ef6480b4028a1400f018577c0016ad5860004e0805e39001464803c0806a6700030c80a4031b4c002408001f708004e10079f5006c02feac0022080229f0013e08038080051b30ac10807c35ccb80014beec1000e806c9c000a40ef4880408080010108b9e880c00df298001c0802881040dd08020080217d00da30804e0800125080035906629d003c08001e7026da4800a08176930009d88036207e6400244450d400082a517c0028b4063c0024080006b080015b48e725004408083cb0001c480c40800cc70074648188609334012608c17d10000808010081b97f0018608012080e83d0025a48014080083306b0848016,
  0x388fb0003c0800c5f0bb4b880c008013d50f15a8802aca3c5c00240802b310b967c800e13cd2000900763c001323478b403be78cf600024081ef250012d8802c0811d310001c080280802e07022cb08048080013d06a7a0805435737800502f94980144040eb0007e081a50f000844802808002691e30e4803c543d5c007e080fc9b001110801208004cf08ccc4800808039410035d4803a5ccce8001e02df6c004a0801319020d68801ca1892001340a4978006008026290ed81883c6a2dc6c02aa0807d3f00463880660802443015744802c080229d004fb48016073758002c08013eb30fcd0801003db3000260800e3b052dbc80100815c8b000c3c8060080122310ece48012080bc41000c008024081c62d00058880540833cf1000090802a1ee484005a81c1f8006208011051e1b3480404b23c40032080b8b70014e080b295c61c0008620d1c000a,
  0x80947b0010ac8036122cb000420800de700724480602beaf400dc0800a7b00579c80c20802897014d50816c27e50804b804ce28002a0801a4d001afc801008058ff007944804808004eb080bec806e0803085039418814e080820700045c8018111414002caaca8c002a080beb5000a108088699ba000021626940010080618b00d104803e29f2c0001c080c24d000378805a08011d1002754801e02923800680a1dbf70000088084078c400046025014003610f7880014080064100bf2080360800b47003e3c801056a7ec00727daf300026080018509c70c81480800f6b097e2482301342ac012601acc802e25682a4001c08001df00a9bc801e08005dbc616b080140aa9899000008803c08076c300689080a6095fdc000608006d9016788803e08016eb0c23fc801203914800180800185024fe880047dce200006080356f080db4801808000df2d75cc802a,
  0x53058005acb832c001e059e3800422a3c6c000808018350ae56c80c408000b5080013909cd8d003c11d87c00061f66980030026a78006608000a301a16c800c08006f1699a8c8006080422303607880180855aa7000048803c468090001a2590fc00180a3f2400660811117000f4080640800095349ff8802608a704000a18178800a209fe1c000e1a714802649d96d0019002fa30048c082adf100010880b479e4500024239088002c1facb00028080b9930089a080320801381384b0c804c0802507004d94817c0e56b40054022d14000608d85e3000028802a73b7240064080103d4d537480023ea1d8001e46f2dc000aac4c880012081193f0003e4800608013f90013f88078080026b0dcd28803208040a900095c80f40c86ac0030080042578102c801408015bb0020e48004080c28900033c801a89ad78004e,
  0x140c4800160800e2700210c808c08043eb0020bc800a060cc00048088f50006e7fecbc0088782e140020080036dd2bdc4802208015bb1bd7408024080014b0416b8801208047c300087c802404d8ec004e0802db5000630803208101a5000524805a035578037c6f066000aa0800223006c4c847a085cd290002a880584c42380018093ede700001880200826b750007888012040fcc0058046dac000c231a140062080610f00f118802208019b5046734800e08098b10016d8800c025f30000aab309c0030c8e53c00486347dc0032080009d08000d301bd2900360819c3900041c8040082473d001134800c084a0b7000384806c080033702264480060800175012f00806e081ae99000934806c04c2c4010c102534015e08001cd08002ab01281900f01c347801ba080ec69000c0c806e080d8bf00015880340c696001ac0800883001bc881d40e696000ea1b2bcc000a,
  0x1f609c000a01f278006608150910000fc80ce080264b04e8e0801c0806ff5004188801e0801511024e94808c2240540052944df0003e2ff8540034080080f63438c8008036a1c002e080040f0d4be0802a05f58c003c033fcc005003f50c01420802eb1044910802a080055d0064a4814a08068b1001e1882945261a001b60800511017a6c813803041400140800c31055f3480240800bcb1b5e04800c041704002a8226c800940615c0001a01c39400240807d33002834801e0800fd300fd888076885d44006e5195c000060443fc002a0800eed006c20805e0d6824002407c614010e02bd40002c095c48000408003710aa1608072083454f000174800808002413abe5c80e8acf2e40486b732700014a2b048009a100003509d6ec81943b8e1c01861237000036080018d2dbb34802408002dd100364805a,
  0x811a400020801387008cf080303f2090004632808c003e28000055ddc8882eea0936c00040800577003b348008b90bfc00060700480024093aa0008808018ad071250808a080013308001a306a32d005459c0c400f0109434002a5f90a001040859aad000188810208054f70007cc800a0800115202500800808041e702afd080040816ef5000b28800e058f4c0052021c7801b2132ecc0180080162500d2f480ae725978000a2633ac000c0c927c003608003590712b0807e0804b6d01b5c48060080732101a8ec809803496400bea96e4804920800d012650a480600800cb90014c4802c02570c0034529a340014032824002e08023c501a7c08008c767f00028225660003c0801aff0014b88048080010f034878802a08706c003e0800c5f8a7a48803a0800a7f00252c806008003d10359ac8050089c75500005c80a60387d80026,
  0x8000a70800883018a91000a06482400e417bf1400f80800061080059f063e850052420d2004e0080009d0268e0803e080028308007bb006a8500060803dbb000e18801e49e59c0064049c2c009008024f500399c8188028e7c0004081e4e5000114800e04e9400024104788001e0f748c00a002b95c0006080011508b3b0804204d3640062294338004602c46c019a0a3bc8002a0800ad900ca6c804054f41400ae0f8a78003e53537c001e0c4900016c1f9368010e3063cc0036080024b0095a08222080571300e8a4808a0803e33000558801a08381c003c02b7bc000408033a300072c80b0642c5c002408009431f7ef4823eb7c7b001ee02fc4400345d621c002423e524001203c9c000ce08016cf000b0c80060822133000d48804e3fc8440010d9458c00382deca400a207ec88006a,
  0x8008150106ec8024c0189c00ec0803d3701949c804e0800b8d0056c081ba135a74001208006d90029288024081bd7b001f20803808ec10000a083e623000384800e09372c1000040806a030174003008494750001bc800641a480001a08004630190648018080384b002264802e080001308002513a7dc100120800e87001a94842e1c04c002c80800971cb9670810408053450057f88054080006d08000df09c501003c0404f800540800ec30051208034080149f009c18800e091211b00002c801c083672b00081c8002083b2990000e08010080700002c0816c0f000308802233bcf40038080015d01c5c4800a45ada0008a03495c00020844bd5000058801c0805e49000810801208614ad00012c8014080122b05f71c80360807c490002d88004080017b083cd080366fe21400600802f7d01ff8c80360800e95026c58805a08d4417000084808a0800b150a8ed0808c933cf8002808000ad08001d313b9d900623cb1ec009cb3f84c001e,
  0x801da5003ad4805a07fda0004802b050006e080912700527c804c080039767d58c80740803bff0057dc80ee7e0ac800260604640174080221b0281148024080a729001664800a0800623008148839257f4ac01cc26b29c002a04dfb800129816e400980288c400cc02f3d4006a7e81a800680e07c80010080006108000ef069889003c080017f02f1308024080048b3be72880622368f4014408c803300001c8030080043f05869c80340801727000fe4800c08006a3788fc4804a082731d000e6880342fbb60003c0800761006f1880d20800af1004ac48002080433301114080160531e4007e0812e27001d88812608013eb0038c4817c0804f2d0031b480d00800aed03db5480e60806a6700023880ac083c100182080010f326aa4833633d1e0003a5a58d4004e08010a3231b1080a208005090106448044a3ce04003c0305a400040da7e4001e1144f80006,
  0x805c8900513c80b018bbcc005404dc2c0102899ce0000a0800259080055d007d0500aa0833c8300080883ae0803b81003f14805a080025901b95880640800a310157e0801808046cf0007b080066c0ec4001208008dd0c4bc0802486aac8000603f51c010208042c501a3288032083a20d0001b48042080ce99002e00801e4c701401780fd1ac02225154f0000208020a100f934805a18e288006c082094b0005008034080061f16306880420285fc00aa08002877675c08004c55cf8005608010bb0014a48022080143b0259988084080028316734085f0144fe0001e0828c870004b4801203748000100800455003ae0802a080cf7d0006cc804e0ea090001405a148003c08109f700025080100800059140790807208001cd04035c8074080055d05c05c81c8080285d00229c80402624dc001808003b9012e04800208010034a9660800c0c29d8000a080468d00bd0c8002054850002e,
  0x57a3100034043968003c08266770000f080540f139800180808369005718800e0800e35009a848078099780100001c80d808600c500027480ae08003d1008c20810008034a5016aa081460801c3d00980c8018080396b0053cc80ba080015102663080ee082577d0000848008080440b02a1348034080736101c4f480260801edd009830804e03b7ac005209e070002a082751d0000e480080800ce5052e04800475f444005a10001df06b430810a084fb95000064804874b8bc03827f6638036e8697ec00d6080d96d00018080921c048c002a08033410011f88022081c8a700051c800608003ad185448802044c0d80046080042d06f564813808022210059048036080029312e610808608729050000ac802e0800029080006d1fb529003c08cde7700003080360800eef052e24807a062830001217a2ec000a09118a7000018805c0940b550000208058b74b9000262af134001604edf80012d566b40054,
  0x1b0bc001c1472040056072fe000460324840056080101f003908800408002333e8c2080180800a6f33e0708024029e08005408000710342c0808405bc980014080028700ccb080643106c800b608000c508001392e433d000a080163d0a843880b60e7934001001c8cc0012080fdeb00019880b60809c67004c54805802e434003c08007bb00fe1c8020082329f00008c8162089d8000ea1211cc002e08006df0be29082240b3f78d00000880e4275ec001f2ce677c0034035034002c05138c028008009c700237c80e492e644001e08009eb2f3bc88006042684000641a18000320d6fdc000a112ba8001a16c5c4003ab21520007406d2380024886df000400815799001230805a0800419004f44801e0801b2306da40801a15584c00b8633114004408202750000f480be0801393017fb8841c0800fb3002e608018,
  0x8209b70005ac801a24c3a00030080238f005a40801e049f3c00820801cb7007680816a08011ab008b04802e080309500ab90805402152800361017cc0078055eb402e803a89c02c40813d0b00038480180800a7521606c80261825d8001e08ecd4300001c8070086520900005480140869fbb00004480900c32b8f000004805a0800061080023b1428e1004208015bb002cfc800608003fd170e30801c080183509646880ae080dc850004bc803e08002f51783c0801251da44005a081cf5b001678806a080042700d5e4800608010c902a9a8806201b34c001e0d8628004622298400140803167007154802808189b300267c804437dda4006613825000340801bd9018d688146080161b0158748108080aaef00054480300802069005bdc80c60800cb90058c080f40825cf70000d8819408008ef02d5b0816e2f692c02bc080413f01335c80180805f270012b4802008004bd024f04800a080060d02e8d8801e52029c008c,
  0x54c14003a03acc8004804fed800d203917400500800305006ddc80420933877000010801608008db14ed1c804a259d50001002eef0000c080285b003b28800201c9040046080c8b70004f88012cea174002608013d505cdc8807285a234001e357e18002408000a31ed75080e81efc0000600800fef544bc0817421b80800d2081960f0018248026083af670005d88006d2520c0004034efc00201948e400360803037005378806452caa00006083e8c00fc0800dd3002d54824c0805d47000c6c8158163204010222f630001c02e158002c155b0001fe02c91400360e37b800882efdb800720800de7319104807e034ed80062a9ed2400d0080963b0004ec803608000c708000d301bf79001408b53070000b080602a599000e8092ca000b002aac0004208013ff06c5ec80b808072d700f7ec803c,
  0x805aa9000364802808007eb01590c801403eeac001e08007b5d5ab708018274d80000ab70aec003801f04c001c080063d028fa4801e65149800300811f7d000438800c0801a030122708092080061f005da4803c08ca33d00001c81000801777005b7480b0042be4018a080093505a900810e0800bcf54bbd480ea080abc50003f0803e0800d2d0036ec81800815e9f000d6c801c07005c037a0f299800b20804831002b5c80080334e400041519ec0084080228700962480300803701004f44805c36c23c005a0800ad9026a5880cc080000d080030121cb81400408009a306ee688032031bbc0030040c7c004608005d121fe5880961f6a9400900a2deeb00000c80540811aa1000bdc815ebd08480156d48d5c003a080092b365f58800c035340000c080095575871880126ad22c002609285800640800e7100ecd0800c080024b167178803608070bb00836481ee01e13002ca,
  0x884e170000c88058099708001a294cd4002e0800067080007f4f5679002006f9680028081c0490000d8813e0800a57bd897c83f6210c900008d81820002a080999100a34c8054080186700e08c80180808a35000764801212dbd000ae080d82b0001c4807e0806ff7002468800451dc500012080b1bf001164803c1d526c00241a42dc008c030acc01da58a300010e0acdfc00a8132d4c000a080050baac580800e0832c4500052c801e0574780064080051156d7208036040f1400023d04f000ac8207b800440801f0f0147d0804608006070130ec8026ca40a800401f453800c808054d10009f8801c41145000125025fc004207b768004e0f5d9c015c088e8610000b48596307708001e083639d0003ac804e081a7e50012d0800a08687e300006c802c43da0400061535180064080e1c10005d0800c08011ef00b568831a,
  0x8499bd000054809c15543c005c08010a300126480ca080424300207081ee1acd8c032458f12c00de0a5dd00018084606f000440800a02f7cc001a0752780028b0d7980056087dec100008c800411c0ac008005151400160801faf00199880300818b350003d8809e081ed6700125c80461066200078080110b1d3c10800201ec34001c6b1c3c00a808017f3009da4805aca1010026c081b6a3001c8881363b8d3400ae5f517002ee8ffc3401e60734b8019a080930b00928480600827d8b00028c801c02a5c4003201f508001c08004932c3b208014081271300200880360491fc001c02427c003c08001e702d45c803807834c0006508820004c0804bad0040388026082d19700007c80a008013ed0023f4800c08042d3039d1480863f39080088c09a6801d408000710b9a6081aa01fb840080036b2c0012,
  0x8001192e9884824e081dbbd0000a080ae0848c4100004c852e0815841000118800a080260501e654804e0800551512568805a51aadc000206ec800046090894005aaf35c000300800bb709bca0802c080044f0091d8804608f184002001ecd4001c03756c0002041f8000460801003002a8480380802911001aa48030081317b000c748016080051104b70880960e739c0188080a207000efc81cc0801ddb01acc480f0080160f001b3c800c0a782c006e28e7f000d60804c070090b483de08015b50245e88020080655f00057880120801d69001534802808001a3a6e63c805402bf740062087be45000028802a104494000c080f079000284804205acf8000a3309b400620800065029800803c507a780006080096b0019e4801e0801b2f002ec080103feb20010208037f3002ebc802ab1514801b00800859182c88816408835870000208090281d80000c0e3768000a,
  0x801c5500b7508058318ba000500802a9d00d90080480499f0006c08403b10002988006c98ffc0016080ded70001e0801e080c203000b7c80303295bc003c08001df1211f4809c023a84000e96ba58001608000971b62dc801401ce9400be02e9c8003e08041ab02951c801628b780001a0804f6300080c81ce4d64b00142100008301cb3c80546de42c05e801ff2c001805d894001a10f8b0001208006c501e03480a620000075a0c6080ec7008c80004080332b000600801a0d271c002808b704004803ed0c00560463400018267950003a080cdf10008348030080164529aa8c801a0800095d95fe880b4084fc2500026080100801bc50b388080020800f5b0533bc809408001850b949c8018080052998e44c80ba1f0b300068030b2000060800bcf002fe480360800af30354c8805e080078b00252c801a578858007e15e62c00a0,
  0x800b0300246081200812371000de0809208008cb001f1c83ba0883819000088801e39c364001c08001bb0f4c2c800e802388003a080008b02ed048062084b1430001408016080775f006264802a082aa6f0000c08018080059fa197f08014b2ed1800ca26073c000c506bec004808104f90001d480180a382400b6076cf0003472280800a21e053400b04e28fc00b408625400c68b9d3000460801c1318453c8032082187d000c20803c6338f8004008000e50a06c880440801f750130608016080668b006bac8042b4ca50004205e1ac005608001611967c0806c391d0800220803f37006a14800c04320c00361fc560005c080109d0488c880760dd7e4002a509ad80078080121d053688803c080024101be40802a06308401dc9efe0c0018079a5c00168f80c800ea080013d04c83c846a080def500065082b8080008b08000f12881410078,
  0x2f2b0000e080727f001714805e0811ca7000198801e101334008c01c45c002a08005a7aa375080901fb61001326d0d6c00700aca7c005026a3ac0048080e63f00022c801e4a53c000e408017630018c880100a2348000c0825087000b408018080085f092190808001bf1000940801e2f0340f8800823a3b80040080307d00076880240debd0002a0802fb303b31c84880ce1bc01ba02abb8003201ed4c001206fe5000700800985553d108030c9f270007809ba00006203563c006a0ef20800bc08029f30006b08246080098f0048d4801c097069b000024806c080003d122154801e329178001210e75c001417c41c004c0800455049f148014063a8400ae0a8cd0001e08000172af98cc07c0804bdf0018fc80248651ac011c08053f501a76482a401f404016412da74001e08005e72e4a108028,
  0x2da6400120809c7f000920801608013c332e0ec802c09c10c0046080051b05697080f67733640050080562300035c800c08734c01ec1e86cc00885bb68400620802e7f0008008072b2fc0c006c44a6ec000a09dad0003001b33000540802d89043c0880440802f11028be0813e9e5a14043c019be4005c22f654002208059e3000510801808000e504ae80800c0809e2300220880427ea9140012051e400002081027d00017c810c39b724002c01ff640100080052700ac74807e18acb000e60800d0100ce3c8028080017b00cb94804a0801d090fd5e0803c7f428800222bfc7400f2080229f027d00805e080220f0481ec8020080026b1d0434806672bd58001c13fb0003420a3b0c0380080959f001b948046080b4e5005af08002082c05d0000c48028083d9750000cc8020061fc4001c0800c1155926c80781299840012,
  0x80363705edd0804808000df0157e0805668bef4000426b80c03021f6c2800dc08002e303e070801201d9ac001401d0ec005a083e60f000190804008004494aeb3080060802d6500df5c800e0802803000a58806a08032c90029f481560807597009918833c0800b99062610803c08004c7004f38802008002bd018d78802e0800bdd08b47c801a0286580024080040f0f85c0804824719000100801307000e70805408042b50419588002080833f00074c8010081cbc7000a8c801e0800f17363dc8812208006ad1652ec80665f166800309b48f800725b6d44003a0800fd90015c0808008001b1388240801c068ce80002080010d6449d48076080024b14026880780805047001a58829605a5b40078080124100d6c48018081828900190c805e0800b2397d0a0839c0804adb0042a881e6080013d13fc14800e94e4000034080013706b7a880380804a45009ad8801805e958003a080501b00a7ac80020805e9f014680807e,
  0x8000df080018502e869014420cea0011a08c5c40022038aa800420f642c003003126c009c0807d77000c24800608000e3080014b01ad01001215e4fc000608021490576f080543550f8002a08007610268ec801850b7c40020082be6b000ba4800a08065a10022b0803018e31000180801f9107dac08012c06624001e080015b00ea6081d6080452b01237c800407bec40038034d14021c0800b8900472c80d2088f0330000a0834c0859b9f0001c880080802467014b58803c01f640004cb236c8000c080038b029a90800c6ea6d8001e63b4cc00300800b1154810c804a24b31800540803fd302de20809a08005f3013aac808008000a708000b304ab65003a03bb380042080046320c28c804ad1abe0002408007e126b748801c080097700a9e0810a0834b83000764804c085cdd900006c835008bc51f00002c80be0805b79000eb880120800581141f548050699f740108080101f0def04806a,
  0x8d760007cbed74800120800175011db48026313408001608024d705baf4803c08004eb0abf54800c04a12400122c3d78001e367f2c000c0a63140116080175d0042b8810c03ccc001bc09a1b800a22604cc003204c120001c1f1118009c0802c4100fdb0801ea2d4dc00c0099b4c001408128d70000dc803425e9240044080010740adbc80480b8a3c0034353eec00329ad600015a080685700f6cc807a0b176a100000880600800dfd0024c8804806e578012a3da30404be080030500a4a881b005b35800220f0b4c00420232b00024039468000e0c07195000004806c0800dd301d93c800a0800233080079d0096c1001a0ae194002e7dc4f000a8080410b00126080060801c73001e6c803e16d4380064082c72b00069080de0800e7102627480380801949014be4800403b1cc00123ca5780008,
  0x10b2700120089cb2300009082d60800c2516b684802008016f903898c830a08002a508002d700d351000e0911ac900001c803a080002fb69400800c08006fd0054a88014028340000608025cf0440a4801e0803e330045c88018080531d007f4880a00818c0100058880da080089f0306c481fe190028003a67b744001a1ea5d000720801039001a6c8028080358f016bcc806008000d3088b9c80360801f39003c90800c0d0ea8001208022ed0014ac80540801af3007674809208a538015408000f10b9760805a07971c00e002a02c02c441ae74004008034af06e46c800e6748d8007c94a31000320800d5500110c8010258edc00240800dd50082bc800808000ad1b1a6c801c1aa75c005a08006ad03cac8805a0800dc9186384802027659c004208009ad1e28d0839c08004690d3b28817a11ed9c001608a2cbb000018804e04bc6c000c0800b23005c7c8030080cc4100021c801819e51c004a,
  0x802a890381e4800801c1bc001008040db0242dc801a0db6c8001e3c83a401a2345d9800a208008bf049c1481700800d2d2773048024d75e5c002408007f709859480640805411002a6c813a0217d80046728dcc004e08026050012f0808a0803ffd02090480080805d130036dc802a1e02a800120206e4006a90bd6000124b5394000c79e534001a080d77b003610812a08012b50152f480c20e4ed8000c2e294000240801df906ebb8815c04c9400414088fadd0000e881b608359ff00071c803c0836f0d00076c804008007134a454c803601c3c80042080507101d6f4804e0801e4f032bc880060809dc300162c802a5afbb8007808002571a6418805a0800eb72d909c804a0800259080035b022f3100822b0e0c01940861e070000ac802263c420003803f9700046082347f00027c800c080002b0ebc4480020212680042080046929b354805a080955d004e108100,
  0xa8ba00024082396b000d68801a081e3590005148004085484b00005480360bdc300002180c2c001e0800b110205d0805808002413f168080660802f4500099c80c0082d5e70000e4805a080023b080040f007c81005c080445302a15880047a46c0000e081b4e7000274802e08073ab0001f8802021b99800640cabc0000c0801bd70043388096080be93007c5c8056054bb000c408001d308004450229c900f01fa778028a0e4ae400240c466c0018080060726a4dc80283080c400441d1d7c007e020d08002a0805c2f001504812a080b6e10002a0830208005d13afdbc800a080028d0a0e48802a06de0c0086055598004e0803d9104ddbc8012080af2b00557880580810d1b0004c8802a080067f383ed4806e080050320b77880840275c00034080058f0eb968812c3e6400030008012470012008002080268300070c802e0695a0002c080051700d94880540801645004c60809c030518002e,
  0x2010580036080aa710002cc8030080002f1e6acc803c038914001c080004903a6d4809c0821ea500054c802481ef34003c080febd001be48030080443b0006fc80061e9a98009c08002cf8f3f4080120800e3506432c807214275800da0e82ec0036081d52100009882e8516a4800040a4dc0000802f8f000400805e750089708006087ea4900003c802a08001370b47508062080751f003aac8016080266f00dce08012083c8bf00012c803c080020b080022d049855003e0861c57000158802e08011f52e2a448002080a10f00c32880120dd254005e530ce8004405e88000341a4df8000608032ed012054804808004c70acfbc800c08f71270000248024091a5d7000024807a08512ad0000c88058186e5800b60801d0900cfbc800408003ad024d148006080b8bd0007f88044165770003c206fd803f608010af0062448034080051b00324c809008561400f608063710009188158021c080244,
  0x80048b081b28800e18f1e40010080503f00111c80140bc53400640801cf90a21d4802a01e4f8005008010790027e8801c2a9180001e0800eb902b8cc804404b2b4005a03ea2800720808da700082c84f60802a130033d8800208021730baf1c8046168588001e08000df04f02c80780995961000024801a1fbb9800640800125469380803608015bb00ab6c83f80b58c4000a08012fd0013b0802608304cd0000948048877b34001c63948c000e080004f039aa0801e08381d10001dc80600287fc002a08007b5804c1080160837fbd00006c804e08079cd0037c8802c7672900004080869900163880060f9ad4003c0802c690b222480320800151063e808006080024b5907f4803608018eb001bc88010d5a368006c0801b4f04431080f20801bd11a2ad482ac0e40dc00a608001af3f1b7884b20c3f7c00fc5548dc002409fa9c00640800f5908e1ac801808001bb28f32c804a,
  0x5f8a400de08000fb72aa10803015a35000500809e17000250800408003b30d0f08836c0800463098550830e0da87c0162196a50001c080184300d4b8803c080094f06b160802a080045503b4b4803c080de4d0009cc80240671c400440a57f4000a04b7b0006e080d9d3000664801608d12b700007880260800a3d169654809c073cfc001221880000660804c79005d7480720803feb00685080cc019eb8004c08ad20002a01e474002ab0f11800120800095025ddc803c066d14014a0803541001d8880c808460cf0002088034080857b003330839e091031d000044827a08020470c5220800c5a10c801081a125800367f265400120a22880008080102b00810880720800e09036764800609e2e8002e0806e7501c0a4803831c07c005a5d4af8003408549b300018080021698f400a608286a50008708078a99d40005a08000a3035fac805a,
  0x80b747000588806c042990000608b8a950000248098080152b001dec80ac0801b3100cedc81e20802b2704eff8807e0802bfd024b448082080beb500016880aa08005110df3cc802802961c000e08083a70037d8800404c710005444faa80060080033d267228800e080f971002884810c06c1ec000e080007f08393880603bf2b800340c35100042103764010408664910000f48010b9379c01d608040eb012f68833c0d222001381bccb000400800dff49d2b0802a844eb4010e17bec0004808002d7021990802008001c901cf10800431153800743244000018081e63d0005b0800606f95c00041f8a44008408024b5009dbc801808004e100afd4803608294dd000228801e0d3b0c010808008bf35649c803008017b9002bd48020051bd4008a081641b000d4880c60800f1760fc1480de0800a85002210807814ee2000700800a9702550080020f591400b8,
  0x8000d302b7a8805208038dd050ab4802c084d06500004c804608000ad029c4081f25af18c01160801b8304df30804008098b90004508080043130008a08000a708007db0173a5008e080010105d300806e029674004e1d96d800dc8a1650001e0802d890070bc80a8080055d1f31f480aa0815ac30008f0803408002ab041e38805008000b32820f8806608006419ccefc80160800ed1020f70804a890c54009608020a1007f70818a665c7c008a08030df00052880aa24c584008a08185b100176080840806f650065688052024864007e3ba8e8000e026f8c01b60800f0d0063b083341a45280054080011592fe2080060800481004a4c802c0285c4013e08029d5043880803a08032cb020724800c0826d2f0009cc80260803d3f000ed8800c0800d8100797080160a2ce8b00000c8026087808006c06a540001608004d500a8b480800816723001f7c814808005d13d27a48212059ae0002e085a8b90002f4801e,
  0x8001010b8794812208d3c87000038808e080058f009dec828422597c001601afb8000e63ee8400300a66dc008e4c6d100108080003d08000fb1cb9010020080121d001cc080041bacf8000e08017e900145480101afd840056204ef0001c080007108001992b22b900540210f0000c48bf5800aa0800c2510bc1c80100803d33013434808a080ae1300015080140802395000748813c178470007408009c729c40880be0881ac70000b48458066f64032802466c000e079ed0001e08101ff002674803c080ddab0060bc8012080045d01df988016080aba7000b94801e08033730025508018068f40007808034ff015b70800208215050001cc804e596cf0000c01e3e8004608127a30002948036080002f0800067146ee100720954b0b00000c802403c594002c05da1c0028082a6af00009c800c164cac003032af8400180804f2d02c4e4804e080269f0007f8805402d360020c,
  0x800e7d0637b8804e1f9e5c003c0362d4007008001af01dc7cc02c022184004c040fec000208007616b7020808e061e24005608029750006b883ae456b3c0070c3acec004e063c00007a947f44004c718fa400020923a69000010807603d2fc00960837657000078802a08016750011048044080074b0049848064080119b007b8481ac7889a4005a03a7f800461837bc005a08fbbcf000048803c085bc5b00003080500801381001c90819e080d48d00122c803408219400f0084ee4d00006c806c080007f276ad4806030cc3c002c080288101483c80ca080125f000c18801408000c7591d608078076690038808022210503a0806e058564004836e1c40028080017f09432c8030080305500192c805403a4f4003e44c9e001540805d13002178800608002330b9d0c803e1cb55001020801085031934812405f25c021e08000897285288076,
  0x800fbb0034a8800c61f4f0006c08008710ea3f8808a0857595000254800a0470d0001a43061c000a0800101018fa8807e08028c1050e7480c01a3694026c13bfa4044a080016f043e4080542d49b800f401a070000602bd6400186958ec0098080134f1606fc8012080013906292080100800fa10f6d80801a0800c8902434c80120b18f8004001d3e80012080314b0152ac800c080be6f00018c809e080028703f6b0803c0800eb90f4e9880826581dc003e0273e8003c080259300a040823a088db3900010c840608007eb159840802a080010f399f84801e08001072f21108008080136d00dbe0804e09a72c00a208092990004c081f0225ae000a40daed8004608c4b4002a080021d0dc36880600800e9b02afa8803e03c25c003090b26c00300199fc001008003d700a05c800608018d1025cb08012080006507c76480141b190c004c0cf7440092,
  0x19a88000608016070010a480780802a1d0a20e4806e083788b000050801640e99c0014080acbd000404801c0800265080037700cbad001402533c004030b36400547c184400cc05f364005c08096d300130c85b2052a200076107f34009004e984000e107eb800641a7990006609f1140026020f38006604d4f400901ad604009459d69c00420897000020182a4000d208008cb0019b4800c072ecc003c084764008208000c11252688104080ca5500038080100800b51635760801e080014b00c66c803e0800db70110a880b8897978009c034800009650de940072651270056408011fb0139c8801408004ff009500810c08056e7000888800208149cf0003f4801208015d70487c080160b78640054080044900492c800208002771267b8801c08002bda52b50801e081474100033c8056181c480054080031d0b9360800c,
  0x8001910096e4802c080045553b3c4800a263f70002c0801c4b008d98802e0a5f6c0024084ed2b00014480cc6bd39c017408055d9002db482fc162d040082080585500097880509d3ef8004e080425b0050d48052080018d0aa868803c07a16000189a197000d407b868002208146c50001bc80ec988744003664de00004208664a5000104803a08091db000738804a2c3254007e073c48007e0822e19000094800a31321801080b050800de08001670743c48078080220f002094800808046cf003b3c800404bcfc003808119cb000314801e08052a50004b8800c080387d007a30802a0804be5041594803c0800cc724d5f4800606098800a032a3d8010a0800c73002d448132080052907ae40832e08002d708004a3008485007e0800a214a116880620801a2f004e4c80460804aed003d98805a04bf24000ea9dd0800120800125079d9c80d20800aa9345d00807232b0fc000a,
  0x8075a100138480960801a3f0718488010049db800480800335c720a8802a01bce400060804bb30004388018cdb3a80024080179b000d2080200978e000280803d0302a9f0804202ac6c00ae080074b032250805a12a70400500817cb70002cc80461d9850003c130248009c0801ead1408e080ae4e23040026072808000a0800e170022ec805c082664001e954a90002824a1a00006080a41d0092348024080040702b3ec804208027c10016f880143a246000160803ff100d4f4803008007cd1012ec804e0801bd9006d9880840804297008f70805c0943e800ee080a493002f94805008017e1001c3482d01362bc017a8745c803420835b4b0000d480a83316ac0012156dd000e25412cc006009287400660801f6701aee0803808083dd001cd0803427dff8000cb5b810000c0821fa10004f8801208e824000614bde80006,
  0x801ec5003a50801a0801b4f0bd17c807e083de290002c080060800bb92680cc800a0802c930036608008080135704df50802e09946c500000c82a60800167010908803e08027a70069f4810c063ce401ce14233801bc7437c002d00800407004fe0803c18e3e8005c080033702bed0803a080048b054fe480ae088c3590000608008bd0650001c080025f31f6988060075888006008001c1080023b034ff9000208008ef0dc1b480340280d400440800f9500472480a2066be00024080032b109b68800a080ae9d0003fc81260922ca700001880740802665029270801e080af5d003f34802a0801e4d00fe00801e43040c002a080dc9d004eb080064f363400480801b830025cc80b437a83c016e0801e490013708010078030002608330430006d4817a0800c110190f0824c1078e802fa0803c710006f481620804a8f0005e08022084c2eb00011480060815dbd002bb08042080006d0b4c6c800c0244a4000612b418010a,
  0x8221c900084c800c01bc24002602ebb80016080035f0ae6b480180f2eec00242d30fc00360800f4f64add8811c080011501da80810608009590043bc8018080a4c5002a0c802408022bd069f3c805c05b36402080811f33000b1c80120e7810004e0803b2300bf4c81d00ec7f4008a081be650008c081fc087e0410000d88144080013d080030104b841007e080d28b00069c801a0c4b1000720806b89000854800c080038f080058100add5005e48fac8000e01d1d4001e081aaad00110080242251b800223b6c64007a0f2a80006411299800fe1c304c00280805f99007284801a08001c9080021d067c2900280800853ba13c882ee08071db00210c807208027af001de8854c6a473000c208004cf0094cc80240800737002ddc80120855e770000e0800c08020ff00084880900801a93037478804003b2980096084854d0001d48074080069d048854802e0805ddd016c388012288c8400060e04d8006c,
  0x80033d0b9104801604f1d00008080085908e94080300b34e0000c08799c7000028801208001c1009884804208004bd081160815c02f128002801e978009804b6080018314f0800040800287c1fef080aa08263030000a481025ff708043c08007d30559e0818c481278000e0cc82c000a06a218000805cba8000612dcc4009008003ad477a54802a6e8c5800f008003f500d52880e413f960006acb4b94007208023e301b5e88050080760f00d678802e0362ac00020817275002788808e08001670ec39480840292a4001e0800c2f002958804a3792c4004608009a3125bf880140800209080028d020e01008208018e504bf0c80380b0b0400900f4f6c004605df600230085a5c900008081440836c6b00036881200803e7705bf1880ca3f74f40014036134004c0801951007f8c800e07f11801740317600024100003b0ffd488076,
  0x800d038bc2c080120808509012e4c823a5c557800980808baf0050788028080ceb7000168803c100002b15a95080b6080d66100016c80820800067071f40834a0bd100f0000048054080c22f0005bc8024080259f0dbc4c8198093dfc018601a780002a0800d79032164800408012cd1960748048abbc4c00360800097a45d88800e07cf84002208002abaf5948806c6b6d9001400801517121c90807608002d70800355019525001808006d30b4bdc8030068fc4004e08002ef00c67880381eb3680018080877f0061e880181adf980048175d480054080062301beb080821e1e5402640818d6d002274810e01bdc8040e0bd93c001a02213800888d21d800140815cf1000aa0801608521470000fc8020153064006c0209d4000c037a0c002e080018d1b0dc8802a11253c01200800d2b02736c801e080062b0c8a78802c0814141000700801e080694901cba480120800551004be08012,
  0x89a61f0000d880300800d1f0038e880240806ddb0012f0801404d518003608007e1004a84806414442c0042095df0003808038e30054e08090080091d1049c0801008008ad006f60800e4ff42c000c08014711e71fc802208003a9096948810e081a81b00039c8012309ca8003008004e1004d5880080a1de800520800a6f06b2ec81a4093fe400fe0831301000650801c080025100d578801a01edb4002e080244d09b718800e0aad4c005e55b210006e04831c046c5e625401b8081816700022480720f76a80028080032b00ce28800208003ad00b2fc8022aaccd0001e08446bd000054815008045ef000b7c80020814425000d1081241b1d28002c08189b30005308070080134f00d4d080120805da9002f048018080392f005c7c8020080283d0d2f448006035ed00054080677901679880b80ff678004816dd48002a0256ec007808011e70dbdec80060221e8000c,
  0x267ec011e0800d0106522081c4747928002808001f70c1a8880840800419361800800e0ac58c00601ea22c00040800af3011c0480d88ea91c001e244350004208000c5018a74801e0802fcf0004b0801404cd38003a01d3dc003e08008f50c5648803608001fd0192dc8006080adf3000fa08610080003508002d7269341000218771400042063dc00780800119030aa480148cd374004c02387400720800ed514aea0800c277338002c0806e4501de30805aa044ec004008024af09c4a4802008036370008d48078080045d0e3a94800408001b700a34480da0e5c7000a0041490001a24df64019c0800c0b02f364804a0e6d500022111bdc02965d002000700801a9300cc008026080480101bb0c80124c30d0002e080830b00026480140ebf0c00106dcfa4010202074800a2080217d0040ec80bc08fbbcd00002c84020916ec90000388028,
  0x81ada3000238802401dcf00016812784004a1e5cf0000a08004ff0045e4808a07c4880044080003b0a6900801e0bb2c40030065dac00ae029e5805b6081063100017481fa04b398003a521e2c0006080707500bad8800810ece8004e2cf3e40018080d04f000e3c801e08047a50481f080120787ac002e0ccf30003674f8bc000207b5e0005808313690009f08002b4239c0010080065301082480140800cf11aa914807808004071484bc800408008f5009a5c800801dc74003a080028766244880362ac0540288491bbc0114080166d00710482ac131db4000201ceb8002e0808fd5005f64800208011630bda288088080009d03ee088084080029503471080a2cab0b4016e9f19500020083e4a1000050808a081c7e300023c80060800f2507447080180afb80004201caa4008a080c51b0002d8805a0801d69005864800c,
  0x1093580204080019102c3008082025284005a0950aff0000188024080038b88f50080240800af10092b8858a0b126c0016088e6b7000078803208ed55900001480180d565c00d004e06c0030080055703942c800c080008b3a062c8024080080f00e15480b63365a80012024b3c0010080142100144c80c6058008006e20e63c0046040b6000088669b000a2041f9c005a04748800060801c73058c4c809608000d308001cd019ba10016080085f059b1480ae080616f000468800601f3ec001420aa9400840853b5500002c801009318c000c0803fcd00ba54800208001f700aa60803a0800fb5004ac48714022fd402220825bd30000c08002182cfc000a901a28008408004e10d78e08044069c0800300872e0b00005880340836d750000f080a4082c28000408003770a7100802c180000b564f88800601bc94004c234324001a080013909b2d0800c,
  0x82982500014c800a08085d5012348801e080048b0805bc80260803ee70006b080dc12118801320e279400ec0802e0700068c830c0800683016ab480720801f9d004360803437a898001e08033c1000d5c801e04b7800050080006723c1208046080092f0ee7dc800203d510003003fa70009408000a314cf288002080004f07970c800a0802077002670803c0801db314e1288050080094308a63880a008f95800b60807af9000e6c81060800305200a60813404e5d801780a6d58001808003e5033e5880660806737000264804208023ef0c8898821e08188cf00064480e4052ea400820800175033900801821cbd0000808009c70e1a40801c041d4800180801e890286f88012032cc4007408001bb00b51c80341ea71c003c0801a4d19c56c80622db198008e08007d316c3448086080144d0026808060aea24000de088ff7100010c816008009353633e48014094e7400362bd2f00054,
  0x800d85034b088006480304001206e8d8001208a8ffd000064805e0800eed2a934880cc042300028a078ff4000a0837dbf000558802c09488000763982bc003e08024430019a8801030f858000e080e5750067cc801e044fe000786ab1f000dc5ea7d800780a1e3805340800e17053b20801208054d100075c80380da08c003c0c475a7000004804c080161900165c801aa70eb8000cb348f0000c08002abb95288801008001cd09d1e8802a08029d5008844805a0f9810006e0f93f40048695134003a0806a69004b90800c08001eb0186188024112bf000e017eab00078080017f011380815001aea0015c08000fb3129b8806a08021fb002dfc804454b18c000a2058a8000829c36800365468ec00f41894a4012e069cf8026e080016708002dd016ac50024080236b062904801a0801ddb039560803a0a2b67300000c8020,
  0x80040700fbac800c02643c0012081a53d000180801a0983e4001e080a4f300e050800a090c00f00002480de08000a704e8408012080070901b1748002080060d080099b002699000402a0900014220b58002808007bb007398803001b6d800260828bbf000dfc806408014b1094fd480a47a6b9403fa75e808006e02451400161626600036080049d0233dc80060e32680074182680005808004c1029f1080c00800283080033701365100da14d0a4009a080004304c3f880c808002230ec3188106080026503167480e00800443292604806401c344000e0801795014728806c2febd00022092d93300000c801a081700b0001b8804808328b5000068800a5bfc8c001402c264004e479d7000462fda8c006e0a02f80028080032b007b4881d4269e5004083fed00008c095c42700002880220800199009684804ea6a3e8000203545c004c0d51740062,
  0x4acbbc0054080149f00b424806001b6fc00b42e06bc003208000f108004bd024401000a04151400260800c9d00a1208022098c42500000c8008055d5c00762dafe0003c0819eeb0000d8804a1fe61c003c08031f7000e8c802a08048190003b8802e6d12bc00323e74e80036774d84004c0801997002364809e0a37f80126083975500007c800604891001da6000d4003a0800bcf01ebb8848c08001b702e050810e01edbc010406d7fc00d808002e708d98c805a0800c8903a1d88016400734000608000c108006df01deb1001e022464001e385e48001e081e887000144803810411c00040807f15000504805a052650000c080016f0614b8800e08016bd08c02c806a080038f03e058809802129800c00802b330033988004080002b15ba9081580807b17000560838ea690a400140806439007eec80480c296fd00000482bc060e7c00500299fc001c,
  0x6bf268002407edb0001e0816d8d0007bc807208000c1029eb080440274d80142080683f0028ec801a08606eb00005080160778d4002652e6080082080043f0492b4802a0800c25001980803011f3a0006208035d5000dc480ca02f418002a94c23c003c114da4004408030df006284800c08021f5000a34808a0800565ab7e08800a08018b302414480081c68a400466d219800145ee2b0005406c628010c061e90009008038710241b0801a08018430178cc803a0801a030578b880546b9c40010a05633c00883609e400b008051e30367048058080013d01f8848038589d54005a08000350a623880820800aa9688c4485d80809dc300832c8016045a98001e08b694d000054800c0802813002a24804402c3cc0046080002f0ca020801e083233300051c800c496e2400420802ba500aa288068080f69b002a6880300803d37025c18807808000b308002ab01b129003a,
  0x9f24c000e045b2000121311f4000c1d8744000c9eeaec00060800049031240800408074410060a8806e0800773011fa4804c08008e905e9d4802a0802f0b003810802008016130026f081f0080141b004a10809e08028070014fc8340080bc3b000564830c4b3e1c003e08010393cf38080304edd60000a0800f6b21d644806861d584001c080015b0decfc80020bb4000004080079f0202c8805c080329f0125c0801e0800f1764d6248036020668009a0b7fe400720a368000801961800034033d6800242ed49000180800b11610ce08116080210d02092c81080807b1d0002cc8078021964000608001a3095d58801c080012500e730805c88a7e8001608006a305e5b4802a081d8b50000a8808c080026903da2085a60801b6b1c7884800a0801b55079680803c0805d0501e9d88030071118005408055e7025200802a08254150000cc80060800971da53e0804e0800e9519803c8006,
  0x58616400081b2cec008214f23800ae2f16cc0218080048b0aa594801e081af650009e0809c21aaf8000a08083d700186c814a0800c5f0fa740845c08089fb0144d8801208026ef06aac48002080033d26f020805e727bfc001a0800b7b0050f0800a0b1d14004eb4d740000e088237300002c80300c164c006c08005f310f0dc80184abdcc001203d568005a33011c002a06ee70013829cea0000408c163700001880060ef8ec00244d0f1c00da7dee1001060bc99400c8080e8af0002bc801c08000f103cd8c80fc080108701361480260da1c8006a73472400ec1a07d400d00800335006bf4841c0800257073b04800a08083530001e080020801c2700a4d4802a08020b9005c188010080035f0269588032080946d00107c80c608031610007d880640806f9d00ae908020082cc65000410802a0815e510001848070305ab4001e0800f9500c9008162,
  0x800a99001d3480660800d8731b9d881bc0800e710c2e8085405ae400003c01bca8000291a9ec005e7e298800568575dc00a214256800600a9208004808732c50000288012057064000a0800151bc0b5080020de10c000439b58c0030086dc0d00006c803e080e9a1000368801c0fd170002608586e5000064805a090834d00005080a87119a0000608011ab3e248c800a1e0240002604dd7c0028148254006e75bfd8003009adf8002a08005bf00954480641a2eb4007e400ef0006e080040f407954813221b1b004cc0800eb9061ba8822e08093b50102848018082822300006c800e080962f003eb08006085600f00016480220805c0f00a200801e08002f9842bd48006c8c2c8005a08013670de99c80260800161080016f0a3649006c3fff20001e02e0cc0090080c8d5000ebc8072080259d0032608024080378d00d378802208005fb0aa01c800c,
  0x5a612c002011dfec000608003c71bff808004d7c71800240881d0002601a80c004c080260f009234830c08002ef00b2bc80801aa6c40030087ddbf0000648054ad5d4401c0080931f00104481986b5ddc011a080568300130881680871503000108800204c55c00301775540010022734006608004cd008598801e0800107604e9c80863752600006080015b05f9248012082384f0008b0801033ff300026084216d00052480120800f0b0040608054082f2df000358807c0800f5303d980812e0800713002314831008236870000cc824e0802fdd00545880c40800a49003de08020024ee00016080749b0002ac804eab68b8000202168c002409e7dc0066080003508000975258c100240786080052085464900003c800e0802ab900437880960800371004e648024029aa4003a08086b3007fb0800e02a19c00340822b4008c0801231005584801c083b66500006c809c,
  0x806fe300080c80520817e7f0005e8802009b1c800d2080025908002cf040dd5002408181990010048090d38f040088666c3c0054080046900adc4819e027fa8030c08005db074c1080f008c8a43000030800c0802cdb08a9a880080735880042081208b0009048022080067f0192c080a208130690007bc802008053fb001b5c802408008410071bc80700f120c0014022114006496d50c00545dc18c001a1265d8001204dc5c0034086c41b00003c8020082adf10000c480a84820240106080094907626081e2080d73f000394806c0803103001de4807008051f7000c0c80a8080c5db0020dc8488081dd05000c0480120c7e20000aa3c8fc0020121afc001c08000b308002a103186d00268b1a98002a2bfa5c000a08004250140a0805c51474800063d7954001608001852c79f0800208269c00340ba3540012080c4570097208096080c1e70002ac805a08000fb091f80805a,
  0xd2cca00010068100000c08009d9022d888012a6d9ac005a082452f0000f0800c2cb24800264c26740046414420000e080004908000fb5d57ed40280806b5901a0dc803c02877c001e03ea0000540804339003ac8801a0800b5760355c800a0800d010041d080a808019a90042c080983f797001d408000efc3c1d882940248c0007608414af00021c804e080076103931880061aec14000e08008dd033bf0806608001fd5ff0b48058b54cdc000208002c5006a908016080d4f90027b4802a08001f7008c70800608021f5134b7480e608eed5d00002880ca080d6c30002ac806c626b14000c0827ebd0001ec807e01a3b8003c038640000c0dc758001e2b2b7c001e08000df0bb8f08030378c30000208005030037b48022045eb80018083012b0001f880480802b6d00d728803201c7b4005408120d300046480420804a81032c088052099c0c0030080c4cf0005648014,
  0x8005570bb5c480460800419011bc8800c0a497000181e4f200006084b2a100003c802a188f40014c080021d08003b90158f9007208011a700536c807e080094f011b78806c9b56d002500952500578080035500706080641f6e78004e251acc000608008cb03a230800605b59c002602664800120801253006be4800a0801391303360809e083ed7700009480880804e35001a348006080083f2ebdc880902859780036080075105e8fc80a4080c6550008b48042080427300175080400801021001e3080300801e2b06b670800c0801da5021b58809644202c0042080015b1617d8802008000d302b8b880180c93f800ae08017cb0081048016d69a70000e19205c00120800f9500421080e4909908026a12d864001604c7e8002a080cca30002f481dc08028f70189dc80ba11de6800a80804b0b00164880160805b1f00356481b8986e9c0150080028103c4c480401bd044006e,
  0xd4b94002408009ad6b246c80be4ba2480036080051b00689480e608149db0005c08028080023b05a270805a08026b3009d74802608031270005508064080a223002b98815c42d5f00312080102b010b9c8014024afc00123fab80006c08004250106a8808e0801843000a44801e6a3710003eb02f0400420fd250000c086068001e3838b400b201e7f8011a0800b292689bc81d4080eb3900047480da264de8002e08015650018cc802608012cd1a9860806c1b47480096080bdeb00058c802a08074b1000358800c9205f000360800283006de48016080fe63000168801e080019916cac4803e080768b0020e0819008047ed006480800808016ed000cd083340809f9100868881e208092f30001fc802e0714780002267c940012083eddf000040809c0800d79088dc880d0080605f002dd880b4029580002a020ff4001a8d64180054080044300b690807e08002a50056cc8030,
  0x80146b0046a48006080060d005df080360e27c400060398e8000e0826ad300079c801808001bb2f3ad480780802e2d0732f4802a0800a7f0015288028080329f047ef8803815a5b8006408003f100a50080120b334c0038080018d59c35480f408019ed0009b4802407e3cc00ae08001eb4e852080481fe2d00036b5ac4c00b00800d8704135c806608004eb0e130884da1cbc4c00780800dc9014cfc80780802e93007124802405ca44001c08017bf0065ac80180bc39400c608000e9034f0880842c66a000ba08002ef47532c80180de8040056080afcf0016108004080259d003ca8803c08033f101f230801216de7400121b058800fc08000130ba9f0805008002d71560d080220827b330002ac8096345cc0004e2cf1fc005a08066eb0045f080380bf80000ac082c5ff000078804e0802753002b1480846355ec00200800cb505662481c802e22c01b42042dc0008,
  0x986de40050080082719c8c4803c08008cbb0f3d4802e08007cf3fa230803808036cd00a78080220801e9501c74c801209d308003854c5c8004001de6800600800713010188800c0800139064b9082460808119001a1c80d4080438d00c1dc8126c8bcf000360800c6102dfa4801602be780012080033b0296dc801a6635200070920400023408005990057d8802c080035b0397c0806a0800125136824809608555c50000c0828e0800acf00329480329d6940003412d7e8000e8463ac003c01eac4004c091dfe300003c803c08d1bc004a21f1a0002e080d7450018248008c284e40066249a78001e08032b70005148036340840005409c718006a0825add00045c80d812eea400800801b7f001f4c82ca080028d544a8082080cfed0009208467870001ac800408c7bdf000024808c0817fd1000224802401aa9402fa0800abd425630810680d7a40024,
  0x3868cc002e080147505e170806c08132b50010f880240807baf00a650800e08061c90005e4801008000a70e4e64802a1b3000004e7f4db4000e0800db700830880100800647019128800208068b101601c80dc08028d506c96c811c880c94000a06b22001862c834400240829b070000b4800c08008a500a0a48006085e793000288803e024874007203d538007e0801b3b00be3c81360259e001948d0ae80046108dec0042080008367a0e880d40802f5701750080101321e00014107668001864f3a800520800fd10209ac80180820d2b0000fc80960e794801746091e0017634f98401f824badc00040801ebb067bcc805002b66c00061f83b0001808242ef000160804280bc8404500803d7b0025cc803a08238c1000ac8800c3b6bb0001208057c500189c8030028a94003e14951000b40889e2b000028801c7813500096,
  0x804adb00148c819e080ae4f001e20804008006f1005220802a08001cd00b0f4801e019d70009608082df000474805c080057700290c800c0800313016b8c803a08963e9000060804e080014b0725c480020800fe90018808064cf1038005006168800e468e43000120948bc000a08004eb96a7888024d6c7d0002668e1bc005834b44400e0c8d48404249914dc03fc3050f400783a11840036020cb8003c0dc800000e35981c0010081d60b000684800c080002f08001390b91550002080a585007bb88088080189b20fa48802008021c7000938809691b8ec0022020d180050080136d0157a8803c08038cf003310804234b73c003a08000d304b738801a08001df09eb948004080033b01a6ac801408013570026bc800a0843e37000120803609251e3000024800201f2d00036087880b0000348078088076d000044808e0800e211c63f88428c2f0f801da08858f500002c80b4,
  0xcd2150001e419ba4002a080004f5a2be080600804db3012660852a08f530f000034820e0888c2b00009080fc08002230a6e78800e0a6a9c0006080276d033c708028072d80002008085a90040408024186e080040080065b023cb880080800185d4ed38801c020e50003c0800dff018e8880386ee828003008007510d59c8806a70905c01ce0804327002c8880680d070800583a0e180006080020b029f1c80e6080622700362080280820063000210810408000d35dbe58801e084a3bf00003480460e9400002408000b308001a317e24901b608026cb000bc4810a0819777000aa88048080013303b58880120801039002a04818a0800067080046302e8910008080089b924460803c01f1080022080a9d9004a64801a080ef95000230802a04ef2c001e0672e000f64a9f44021c0df50400460804bcb00063080786b22c0020c0802be70006f8803a08039a70620ac803c08059bd002a6c80e4080011508961c814c,
  0x198fcc001214d2a000a40800755144338802837f278002408005a727df8080368872a4002c0802c770007f4802e04896000260200b400dc080995300018c800217a898001069c288002a8fc3dc00200800c2f0d8eec80ba080021d1a1ad081260801591000d3c805ad9fd90006a080026504fe0c800c0804c1502bc5c8060080045508b20c804a100006583e3308028081df45000c60802a0805d1700a524803608001df01fce0809c080422300cfd880f0082b7c50000a88044232cc000d20827f4d00023c841a1f0fd8003a08009eb0511bc800c063a8c00980802dc5015e0c80128ec0280064252fc000480831b470001b080383e92c00018ca525000ee08001754abbfc803005bbe4008c7da53c016c257f6400b4080063d0915e4801a08003c70202888054080d8ad002ce0818408002d700a09880380803be101c0d8801e08062170006ac801e08008c30058308040,
  0x8005270555f0804a08071c30006bc8012083c2830005d8802a099d3c00f6031b28002208031ed0504fc80ec09c26e300001480281e549c00260804c21000ac08016080170f01a87480121126b000020833d49000064803a08d0d80038305758003a024e7c00204362d400280800eef0c64ec83b60802c23021e98838a0800b2900ad0c802213cd40001a08002f50685c4803c0817573001e648022080704f002430800e08003b307ca2c8082cf8d9000fe7448e400340ffb640060ab516c0002100002f5e8e38805a081405700160c806c0802a13000e74803a10336800600800649035418803cb77830000808011590a5ec0801008000df01d220801808010c1077f70803c02c238004408003cb00b590800a0800977005334802039b254003a0426a8000c2b7b50006c080092b0028c880900808f15012168808009144801200805e27000a7885fa08011d708a9948070,
  0x46959c009e08005030829708018092a2000b4080120d1a526880120801517025c4c801c08095b900728480064dceb000a808db40006e08015c500370c828c21bb2c001e08003a1006cf080264dae9c005a0800aa909bdb081960800b3f004c5c8024080157f27ff0c809e1ec3e00048c7b35000880800139080036d0111c1014a030534010208eee29000048816208006fd46fd4c801e08000ad08002c50258a9000c075ab000780ac4a000323e34a4008a079a48000c1e9eb00028184440001a741e2c009608000e308001cd035b6101a80800e2f30c7508050080fa970003d08006080f50300026c8004031cd400380800125808fcc80780bf02c00127ee81805f2080179b123324808c01ff04000a08011f51bd848802a0801e25026b5c803208008e10026f0801cbea898000e0800a991b2914800a081779d001758803208a7d4900002c80460925369000018801a0800aed074f54800a,
  0x150f9c00020800a9f0d7618801809b068008208225d700008480680800e9b00f9d4801e084b78007c425a0001920803e2300a58481e001f5fc02c60802077038b9080120811d6500046c804c0800397005544800e8076e80010049518006808431330000b8807e0bc1201000004803cbb765c0054824bfc002a3a23f8022c080046300e100800809f0a390000108040080179502d750802408001910e7468803677b914005008005bf253444801e0808f59002720800a080016708001b705dbad000c0975bdf00000c801e0832b250004c880249a1af00020056870002408000e9023a9880be080085d029064805608000b3016180822e0800449080090500337500d2b397800064082788006ccd64a0027e0807db700803c80720800241096e00809602a064000c5c356c000636b4b000400808ca70081f0800608000970506f4800c08019b1002934805c08004930613fc8078277894004c,
  0x8001fd080021d0a5bf50008aca8540040080080f1db2fc80e6080edd70016e8802408004b1039ce080100801c1900234080120b2d3400a804ff74005c0801d0900442481aa30a040039a0800761006b1c8008080233501bee48072080346d0136d8803471fe50006808000b5064660800c0832e8007002b6f80050a8e1c800960800a3d42fe2c803435a0b4003614f778000e09101b500001c808208029690058388048d022b80042078ec400980802267002744818408002c512a94480020237b8003a080016f030b4c8072080885100558080c80a2e50012008001b17d93f0824a10ad0c0084085688b0000b4800c0803a2b0003e4800208023630029f880b8080977f00082880140803bf5042ce08004080b39b007098800c080003d08000b5441b41022e0818b1500069c80b0080165500348480661500b8010e39452c00d6021f3000ea08001cd1bee2c80de080bd610001e0800e0800061028d6c8004,
  0x10f584001a8dc638004e0301b400060291a0002e54045c002a080036d20ae108024027018006009bc6b50000188072080033b36948c802029307400480809d6100050c801c08002bd01c41c8014097e64001609efb2f0000188044080121f0181a0801602154c001201c2f0006609083a100002480a8034ecc00905f816401aa08002810151808144083e9870000d8807208004cd014574804a08055a9006e808046080295d009ce4806223401001f211d1c40334414a44008408011c500eed4802c08043e1001774806a3e517000200800ed10db5f0804c0223c800e608023c500f254800c0688e40028d881b40008088708b0000ac808402cf740048091c04500001c801e174d4000463df1c4002a03852000da08042890014ec804e08000830a95b081901e195000e642d7540106039f48002a33045c0060,
  0x587e68001e0216e4000c080f209001944801a2d6b8000a010002a1010a40808a08014bd025014800c080676f005d84802a2523c000140827e41000c8880e408000ad046870809008001670800305012591064608006b9021ffc802c0801f9106785c805446c96c004008021dd02b7ac803809794c0046059fb8005008042e3003c88802e02c0ac001a08008f9004ee8804008941b90000488072bbd274002a08003b303cb4080480800251017eb080746727d8003c12583000220800c61065b148062080116f02c4988078031e98002a0803aa903592480340f5dcc007803bd24006c211d34008c517a2c003a08003138c5488837a082da2500033481d408025810093d4825e080cac30008f08010080033501c110802c0419680004082eebb000090801e0802e1f000684801e08000d3371b68808c09e360004c29dc48004e02451c001208be9a300007880c6081b7cd0004bc8060,
  0x8008ad3e3988800808009fd0018b8802208001a504b3cc808a021840002c0800cb3009428818cd2db10031e08039bf001564800a0800011080015d0fd801401808002bd0b1150800c36fd38002c0255e0002a08016e5002e54808208005fb014c588066980604007a0807a7d0018f8813003787800480800a3105f028800e13d804001881052c004c08008db08261480cc080007f08000b30a617d026c081ad4300028c805e08001eb00b1d8801e08021b3002ed4803c08062fb0186fc800c09ed84004408d8a4003a10c980002a04a9f40024035b2c002c6118ac002803626400980810a03002e9482620800407004ab882e40804e2b02f980807e032d5c007037b42c000208015370014e08040080035b09fc60800208007274bad0c801e08008bf074ea080160802ff5028ddc80e41483a4003e08001c911a2f0804203e5b400d201ed28018629a6dc0084084f6630001cc8016,
  0xd26b88001a0800ae70b7214805e08021c7001308805601ce9400a2080009d080025701aa99010c08042f10003c080724546d4000e08002812c4a408006388cac0022080181d09b670802c8d48c80046088074040208005570be00883a8080050320f1d880a803f76800320802a0105cefc801008005cb0797dc803e257c18005208363f5000264801e0832f590006d8802608013373bbd5c80a00801bd105dda48020080b5bb008f54802a029cf80012080401b00abd4800a068f7000bc454d6800520800065080006b09d26d001a08003370495a0805a3add040018080164f0063dc802a0807ef70003b880186687b800ac0196e0000e85ae040028080448f013eb4801209108bb000030823c080f137000f888010080008b080048b078529003208022e11059dc801c481524001e0800511ccd32080e0080023306a52080600840f9100026081bc0805d170099688096080bee500441480644f58ac00800802dd3086b648046,
  0x236bf8003c0b31f000261af8fc00240804f810272d4804273fb68009a23b26c0032025700009408002a5005bc8812e1f11c400dc08002cf03f8c481500804d510007bc81d0189f1401b43685bc0156786f3001b008014b70047708054080127d1b32b880020800b23018de4801e0e34b800120d90dc00240cb344005a09d3db30000088046080359b0047648018081f20500078c80020ba658005208306fd00039c80500377d4009c085ff9500009480f00803a0304dccc81e610bfa001a8080015b01a2b0802003b6f00016080266f003ec4800864274c00460801df90abc48821e067fc4037c02cf1c00360800481051d988020080804b009808803408002c53d0c80806c08321c5000168802a1f9d04006202a6700022a04ae4002c08007db00293c802a08000e906aea0803a080d9250010ec802444a09c009203aac00004,
  0x8055c90277908004080067915a8a880900801db30036a8824e0c3741300000481920804357000b1880400505f801bc080253d00291080cc0800529002bf8802a0801aa7002124804a0d37b0018a07a61c008a05bba80032080146f05a94c80540800a391207048010080611b000b7c800c4a01e400e608303bf0000b8801e08015c1011fcc804e08000e308003a1014c8100a80805297000a1080821b728401f40800e6b001b048036bb7af80148080c1e10035e8801e0800aed0a8c3c804a23c5d80082080158f00878480360800b155f75b8804a08215350013fc801008083b100264c818204acf001540800fd92be43882c4626b2000320804c0d0002fc800a080146b0112f88014ad8e80002a03f664000433ec7c010403869c00481240e40034042894015e01995802a4083575b000060800c08001f704927880180e806800140800751378770802408005035408f88066080321500061c803a,
  0x85f77000da08972ad0000ec821a0800f4d00ca088140080228705ca08819c08000df0800199153811016a083073f0000d4817a086f74b000128809408019450d8cc08002080f4a90001dc802e02142000a235b1640068092a8c006408187c0068080bef3000784802a08979d90000a08012040e6400420801a35000ae8800408000d3080026b02c071006008006df0057f0803614b92c001e08008e10212e8800e399c04001e07d9f0000c080047f06234880b8080249b0193f88002080103d00107c80280703140044bc221402fa08000ad080015b04e8690244089df000d208085a30120fc8044080012563c83c8078094a5401300806e890004448398080bdb300165480240805f33000e3c801012a434002613b2b0000c48de580004080288106ee50802a64986c002a58594800021754fc0018080e4e900073c800a08004cd0106208032084b7b500003480040800115080013710f7c500140800503013d5c804e,
  0x198994000c0800a7b09115c812a080007f1f67108540080040f0fb430829cb54be80024cfbab000600800e7108e550803a0800295007d1c800208001c908005d50116f90022083fc2f00009c801402f73400a20809953000208805a08f4abd000014803002375c000406978c0006080346d000480803209534f100001c805e100003b29e92080140804a1d001cd8801608003b903cfe4800608001850d1100808603bc5c002e08007c347263880e40803f5f015ed08656243754003404fa04001a0801c0902dc88805e3b787c002602af80001820aaf0006ad99c5c010e01f0e0003008000a70a6800808c01b09800180bb778001208078fb00067c80340801951000dec801e0d6050001e098368500000c801a103a800006260b3c005a6c0dc0007208ad9e70000c48034080a9390038048048a10d0c00560800059105878800408000bf0cb79080da0803a8700599c80d6,
  0x8084f10005e880501244c80058080943f00d008800c08092a1003ba080b00801ab100a28080460806df70003fc800ed24e28005e11f004002002e5f400181afe1c004e08002e712c2b080ac08001e709ec5880447642f000469beb8403782a0e7c04880801ea100a94c80360be228003603174400225c12b8005c0802b6f020a50805408a6f8000408009c7057f60800871ef30004608073e700bf7c800208002f9033080805a0808dc5002d94803a18c10800540587700018080004f034680807a08000b5080010702ed9d001208018d1001cb8806014f5b8001c077310002a08278d7000d74803881acf40036048ec0003606ec9c00180800d8d75c67480520801bd900180080543af608004208015f700246c8042080052900c5d080080800095207bc0800c0800d21002738800c08002c500e3f080521b1d1c000808031c70011248012438de8001e,
  0xb4ce8400220870a0f0000308066080813b00b70c80620801ce1006f80837c0803067047dd881924ebcdc02300802c39001a44804208009a307e580800c56a6f800540802185003ec0801c035448000202d47c0076080022d080029302b429000276625c00400800649056e44804815750c007a080070902c05080640800ec3017bf8800208025cd04d854804008014710846248024102ccc0006080a7650002d0800e0800fa31cda4c80f4080220900f84c80e00801c55018184801201e89800540888861000020802821f81004820ea2fc02dc08043c70003d481a8080588d0093848062059fc0005a0804ec1004b74800693b6800028101a90001e325be4002a08001390bb62080120242f4003e263e0000280804dfb0011d080020800d4f00180480100802fcf04ab5c801e7106d0001a338bc40096087ef530000b0801c0f9918005a06579c00420800cb50a5d80809c,
  0xd4cf0065202f454009e724f300088481320000e080013956d85480480dba9c001e31dc38007808003290069c880040800b1506600080a4021ad80022080139300cd5c80260a0708000c252a9000120800223015dc480160372c00030080092fba2160804ec9a0bc000ead13680058095808000e08000df0a61b480dc0804609001104801208000b3037200800c096cdd100001884380c1a2804100803b8103a508801ea989940006108970004802b880000aa77b4c001240a35800020800d81006e2c80420598c000164ea49400f2abddf0001c08001b101a478803008006f1041d18804a058bac006608395b3000098800a0803acd00857480d80a233c00020829999000850805a08062830053ec806a11f118010a,
]

theorem S0 : RSFrame.seg 52065021000000 52065021999212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010001151014114551400454400550510005055040155450510514110510554110554510414515551054410115554415415511454554555555515555555514515514551404555554554555554515511555551514555455515555515514515555555555455554555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555515555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065020991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52065021000000 52065022000000 52065021999212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010001151014114551400454400550510005055040155450510514110510554110554510414515551054410115554415415511454554555555515555555514515514551404555554554555554515511555551514555455515555515514515555555555455554555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555515555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065021 * 1000000 ≤ n → n < 52065022 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065021000000 52065020991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065021 <= b) (hhi : b < 52065022) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065021 52065022 RSData.cov b hb hlo hhi
