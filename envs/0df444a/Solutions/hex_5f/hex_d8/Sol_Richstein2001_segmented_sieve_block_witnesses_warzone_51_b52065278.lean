-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065278
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:49.663526+00:00
-- url     : https://prove2.me/submissions/1a498633-bee4-4e9f-9d40-a1525f55ef13

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065278. Every even n in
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
  0x800c0b005a808096080283d06064c82aa080229f000f0082de08410cf0000ec802409af9c000408001a501bb4c801e033b2800320808a8500dce48004c3f2c4000c08043ed00f5dc80082cf1d400240b5e9400b80815ccd000bdc802c08005b3a0a6148046bdcca8001a08012b30134e480540b6b24006608069df0005208006081390d0012d480e4080026500700481544924d401e008034af003d74861202bc800002080038b070dfc801e086e6830001c0801808010030dbd90801e01cc4c002e57c888003c080619300a200807e0803f790412bc8014080969d0102d4800420a66c006e08978e3000038806c06c6e000160806817000bc480082ea9bc00100807f630102e480ae08046cf000e28803008000672257688002135c1c0034051594001e0822855000ea0802c034ec800064ef3c4000402460c0020bf52ac001808000efa0a234800a08089110006f0963c,
  0x80246b008340802a0db15c000c080013955c104805a0912600014080645d00a0a8804632f964000608135f50005a0802c177a5800221dd03c000208003e53e40408082698bec004408033a104fc84803403512400080800119080023b0102ed0006a9c9d000240802329008f98805e0809acf00078c80140d99b40046a7971800b44ecb1002c408005cb02c8388006082fd7f00041482369ba950012a166ddc028a428848000c08590d10000b08042080023903c884801c08006d900285c802c0b2564002aab25280024585ca0002208001152a2b44803c2664b40012c72000003208029e3000b8c806a02b608005c01fbd000121b43ac004610686000f2579f2c005a080028d0f5708809604f04c010624c330024c083ec1d000078800c42c1200012080006d080031d105fcd003010aafc00501cd5fc001e,
  0x802b33001f3881ce08020ed0095648038021c8c001e08015c1008a70800c4ba8f8001c08006d905dc0080200800089080009d04ff4100700a97a00006080016fd9ae2c8032123e50000c6a6258005808000b5066fa880b408010850120c0804a13a62c0096224d80001c080044f0033d880d802c4a8001a080089b98c62c82080801cc905c16c815808007cf01738c8268718f8c01a05ebb54016c0c2154008008bde0300002c80a20807115003c6880227648bc001a080052914680080880bc250001208023f900309c802a0fbb08003e5963a400241b2e4c005403a454002e0802027050a30800e08001c102887c803a0801e7100f5a080de041afc003c0626940056080158f32f24080ea0800ad900b084838a080018d080025102213904e60ffa040024080017b0327f4807005a21c00301ca0c4002a08011e7005cd08036b5c53c001e80b8d80024,
  0x6eeb4003c03adfc007e06fda0000611f3e40040080027700af5c8006028e18006e08196d500032c8060356b6400b80800bb715b8bc8072080f74f001ff8801a24e0440054080832d000d3c80fa08006bb0352f8802408001c19390c08032080a7ab00075480f4085a99b00009c827608000a327ecb880200800d3f006b08803008164050021688024081c3b500052080120800649003c7c80a819ba040004058b3c001a08005bf0550f08066080bc6f0006c4800c0832e39000124804208165bf000118817a808fb40202afba50004808002f9046b00803807003000840a8178006008006a1850438802e0803b39028a1c8026080ae13003d60801c0803fd300250880180800fb50013f8800608000fb0140dc80080802f05004c9c8060080163301838c802208004250f42488656080422f018a4c80901913b400460800f17036fc0803008e0b7b0000608038080a5110006b0809c1c2e48002e0800c6103807c80a2,
  0x80092502747080120800907001e2c8004081466b00153c80600816a9500009c80180354cc006c0804633021a5c80120e70a8006649a28c018608008db003de080080814a950000d084b60801e710d08ac803608007092e38c8802e0802e3303cd8c801e08001850bd4e0801201cbcc001a0bcfa801360805d1300168c801a42393800100480a8003e0805623028d74801602106000080ca2700064080d03300013880660800c7705883c80060815ef90000f0800879c82000901724c0005a0808d5f00025c817408053e90156ec800a188cd000265a54bc001208093ef000fa0800a1df1b4008c093a1c000a081d3b90005a0802a0800e350011c48230086297500004c836c0801b4f00106c802412b1ec0004080153d0039b4805601c0880046740ed4003608000e3073860803840a8f0003a62160c01f202e2480198ba95e8004808145430014288002,
  0xd8c2c000c14fdd4001c080044f0050f4802a081727f0011d0806208001c901f79c8040a93b3c00381dbc34001608086ef003b108050080060d15f950801c082ed3b0000d88020a601a800460800151104244807a082bde900045880060b26fc0072078f88004c080ab11002cd080a2081623500012c80987dda6400700800de5001f1480c609639002ae580a8c00d2080e0b90001f0800a080112d02accc800e08000e903e900801c08055c9000348808c0810967000af0805e080037300503480d80801337014fdc812e08009ef00b3f882322652cc009e103bf8001c080628d006810800e080de6d00013c801c3a6c5c0044509e84001c080c69100915c801801cadc004805f5ec001e0800a6f018f0080380a9f1000120f990400789037e4006608023f9001630801808001390ef98080e22cdabc0030080015b00b94c80780800c6d0082448056181cc002b8,
  0x8010f10456d4801608000354f9980805a080063d006c848072100002f415f3880620832d4f0003c4803a050cd0000e08007db00d024800608012df044188803004bb480132080112700142486c014d6340012044b60002a0875cdf000034801c51183c00180802a5f0198e48012080868700a740801236ea0c005a6a7a480018080371b003768801e0849483000054802c08006bb00281c80280804ea10027b480f208077d50025d0812c2891c80012094b79500001c807208030c700d150803c0800b8d002a2880a602c3640042109e78004a0bfb3e7000004801608001c17dfe3880080800d8733c4b880160800425044994800c0a3ca4100000c800c081f7d70000cc809c173a540012080e6ab000240800c50fe3800141efa0000160861f5b0000fc81aa0813fdb000180852402955801721b3e1c000608001df0453a88096080e4eb0004ec803c0806d390005648002080074f67ada08058027510009e,
  0x7cd180006080dabd0027bc8078080135d001fc4804c080023b2687ac80120824abb000b70801a0211b4003a08003b3020cb88008080061f0057f8801c080006b0800095058f810446080044300e7d4816e0bea080118019f6800420803ee1009cfc843252a100006e0803ffd001894800608000890ee088801e08001a5012a6c802e08026830016808050080028d080035f00f821001e08083410003d48030080085103ed9480042f0e5c0014043afc001c083ada5000474801e05bfe000440801e49038cc8801e0843fd90000bc8022083a9010002b880080af6b800be080095f0833c480300933e7300000c805674f800001805165000180801a3f001820803c0a0f2c7000008801008008f90c44b8816e4123d4000e08005a79e04b0800c08008e900453880180808b5d0002d88004090540009203710c0006080159719807080fa43fa1c0002080398b0136e880340345f000561230a400669e85280006,
  0x8000fb02e998803c9a91d000080800a3d261c40800408015b500622880620802351037d14802a03c5e000460802e3708c4548344080016f0310c480ac080139f1205f4805a01cc800318080059303e910800808149c5002a408010a89ae0004a0800655018d4c804208060370002d8804878c418000a0800d2d12a76480aa585890000408039b30559f8800e10fa84000a0c2dd8002a046dac006208078a1002840802e0862c330001148006433b18008608018430021a480361d342000780702d000160448a4003208002f5091fa0807679689c000e0300680030341d6801626b51240648080368b00892480ee08572800480800d3f04e768808408005c9010ad08026080b9ef000f04802a07d990006008000e375175080222d0324000606d38000300b80e000fc176628000c70ce30000808143e100050080460f3b4c0026,
  0x805803030c14838e080006d08000b53f1129000830f6080006080e81b00092c8132892a380034080621d00b460801a20f054000a0816f6f00022880140811a3b000890800c0816a15002008803c5226a0008a04b38c0010080125f01896c80ea034ba8001e047a3c000603bc10006c08000c502182880840800fd1015a5080b4095b537000018808a084d8fd0001bc800ca91dcc006ebd2a80001005ffa0006c212fb8002a528474000208054b300727080660801763000b9c804008006d30048548146080577d0052e880a692fd2402b237b01801f8080c72d003cd883f8107ea8005e080356505e98c8038080059301ba948016080008916f41080503d7b90000619def4003608016bd001768800608949ed00007c800a05236800560800f67002b7c80720a319800040e74e0000808c6e11000050801c0805045000d68803208012b900124c809a103440003c,
  0x819579000774806819a6b4009c080061100f574834208324370003b880303d65f8004608016bd00774c8012d063980024080015b08001d30bf161000608026f5011db480140827e4000a080062f5240b8800c08022730d2180804808001bb4f24b081c808001af7aa4e0806e08000c1046924826408096a10006ac81501ceb440028080147503ac2c801e0801eef0033308018032a600024080068518de78802427ce700036081bec90000e4800608011e710ad4880184908a8003e9bd5d4004004b81c000e199a500060089f9000e20802a730197948428080a3c7000b248010080093500396c800e080017fb0420080060825fc900010480162bd3e80026084d45b0000dc8048080114500106c816008b5d1700005480d808001014b882c80c8080629b0008d482e60804a2300306080060800a630ea9e48050a13494001e08031f7000508805424fa30002e05ddec002a080351701356080d4047c68008a,
  0xb403140048a9fd3c001e4888f0000a21380400d804374c004e0800da3030510801e080015d01392c801e0800ad9008d48800208003f500463c806c0809a8b0003f480040801f3906ebbc80060801ddb00127880540802e19000a20809c020718011a093a440086080312d03ed388088081700b000bb8845008d8479000018800608017b311d12c80023b0a5800ba0804d29008a448024080059f08b6ac80768d4d4000b00380600084080016101574880401476180068080040900c808803c19e19000420814b39003424804e0802975001250805808000131da240800e0aeadc01480805701001b9c8030c82224010e029ce8006c0803e81006240801404f3e800063fa3240004080011501f8fc80203d3a9c001608008f5002448805c08007e1071720830c080097716b508803676c96c0066080259700145080160b1c3c00080804bdf00184c80dc080009d08000ad1c1c7d006c,
  0x349fc001808109790007b48006080085300db40801033e52001b20800b892ae78c801e048e00002408005f30062c88376048e7c00020800425003808845601e82c001607cc50003003a0500006a0421400842ee6cc00301f038c004808006a102b32c800c2f74ec0002080095f02a7f0803c080cd51000448805e5d83f4001a080e1710001288096173e24000608147310012708058170d6000380811c3f000ef08036175f94002808067ab0096fc802c036e9c0012080341b050f788018080083fb432388028080141b004ff88030ae199800b4080160705dff0801ad59ebc01360805e450017108032d106e400340800d030ae09c8030080bce100054c801e083b2330001f8830e1d49bc057c085c84900002c801e0800ffb4e31b8804c0279c00012080035f00786c8002080089f036d588034080388f07287080081334e000a00b6b200002,
  0x8004a30331f8800e09fa94003a2469d8004e08000d315228c805c0805d3100ad74803c0803c350298b4802e08000a70303c0814408010a500c768826a080d74d0030fc80260228c806cc08003cb198f80805a02e594002a1979180046576264003c0bed340002155b10000c6e4658006075a9b8000c48628000162dc054001e0a40b800061fcdf400480856d8b00024c801208001cf08005270080e9003204568c003a080018501c380819226fe44000208060d9000998801008002330377e8801a8fe8bc00046b52b4002c0800e4b00120480a8258a6401ba193aa002960803463001444816c93a4c401d6091873900001082700800a390334d0800a080063d005c3480122bf728001e10557c00080804a6b00047c802214a318000601e5ac004a0d938800ac0911100012080a9d9007f2c80300801d6300e4848008,
  0x8015c10027cc800e0803a8700f770802802c70000cc08002cf027108812c0808d0b000ab0818e08567df00006480040800b15025674809e0802f0b0008b08010080013708002f5027d510032170194000a08008e1049c0880aa6d97cc00fa0802be70015308054080011b066c1884fe0803c0d0010a480304c92fc00060833c3d0000c080183c5c10000208139400480800bdd1cd3bc80061f6bd0001e0802e3f0005d480101800013b13d74801e08005650d12c8803216cc6c009033650c002a08019a9014c808082a7b05c003e0fd10000460815adf0004a4802475273c00029d5f0800780805bc9007508802a08026650056bc810e09449800700800c0b00bbc8847c0805e21003770829a05e4cc000632a4d0007208033cb0005bc8006080002f0a714080460812c9500057c80560800281c926d880b808000a3080020b0b99290024080006169da70804e2906ac00924b1250001c8365380030,
  0x800a3d00ac04816e0d2dd80040190c98000608010690255cc8036080006711088080320801d23000bfc81480802f0901cdf480540f6774006e019d3800060c2524000a080033d006018807208210730003cc80920804bb500a460825008001df0f7140809808021590026b081e41b2a1802040803215085bc08024080121f013f3880140808ec7000910800a08012c104ccd4807a221368004ea41334000a080082300e8f88012080391d000d448002b79350005257cec4003003663c00aa0af3e800f0123f6800760802a55001b24801408003f50187b48060324dcc001818153400f608021d70814b88258042968017a032aa402dc08024dd0030bc80240800427147cc48058080d34b00039c80061d1be8004ea87284003eae487000043dc6c8005c08000e98d8ab0801608006bb00dd34801208007f70aadc08096080195b0066e4801e09ba780036,
  0x800d87042690801e08005270059f4804202c7f000cc0b9a1800140803fcd02255080100800aed0019b0801a14cd1400780801f9904748c8292080263f0bf628834413712001e4633438004a0800347004f1c80d05962bc000e0ae7a800ba04810c000c052e74001c1f9cbc003608023ef0006a8804e5ca00c0012080cb590009d8800e1a1d540012080d2bf001498800c0f8e4000822b5f3c00a8085d175000144810a084fe8002a080af1300295480580800b8d1f2b7c807408001e70800551009f5d001e0bf83000c4049bd8004408065930009a08010100003508000490544814086080b381000614800a93eb20005c0807af900773881e00807d030002a880760bf03400060a01d00008083514d0006a08030051b80008e08006cd01da3c800c1cd19c007201c1580024080929900996080f0080004f51114081464a5dbc00a227e350010e,
  0x3e45d8005a641984000a507e1000321899d4000408003fd05a4148020080074b00e27c800c05813c002e0800a754ad1b080540450a8036e2e55a401de1632f0030c18b6e80014261e30003c0800551031988800a08030bf00cdd4802a071f70000808014d50016c08052b44fec001e08000e308001cf07a3a100020beb64004e080fa6d000640809608008e9c11eac801606a1b8004805ce08007808030df067a8880f808010f3015ed8802e6d8bc4001437f1b40004338d24005c27484400066ca59800288a81a8008005f5e801920801c73028744814203915004e0080013904fa108096080144d094fd4809808007cd3afe5c802a05d7c000d09ab720005c354e0800300807c8b0037d88024080089b02144080ae0efcbc0010080026b01bc3c802a8ccdf0000208009d934346c8012080138001c,
  0x80240b0248a880540806c7d0002f080600c0190004202fd1c003c0804e3500118c807204eef0001e3fc704000cdaadcc00b407718c0186080403f0095d88064080049d006ae0802007886001a2084396f0000b48200080483d000ae4806614bd500058080078b0020a0800c1219f80072080079f0161f480cc083d57f00063c807a08210050004a8801e0735ac00286d6ca4006c06bbec004e26d2e80002a53ba4000a08008c3016c80803203911c0150094bf400188ebdb400580822e830006cc802a365898017a0800269022efc8068043a8c011e0de558004408014e720fd40807c0800851d268588348236628000c0808d37004320806e4c9ebc009008e908100001c81cc6172ec000c080012500ea24808c0800b9900af6480640397ec000207f810006604b55c004208026ef006040802a083614002a,
  0x8000d308000fb0145750050080012501120480243d97a4035208003b3016140804401f448003c08016b52d2840801008069890019e081040801bbf01017884443000005b2b790c0127f53bc004608010730341a0800c08000e30faa28806c0a7af000068993ac004247b9e000360800301025b3c803808009c712785c80be0805a01007698801202253c00860810ba9001288804e268aa401120800fad006d08803c08002bd159f608038081ad23000190810c0801a89000c48802a08061b500594c8008080b8af0002a4800a3a6f200054371da8005603b5e400360809a13005fe0804e0801567001144841212d32001c20ab74d900000c80d20793f80044082b1cf00019080180800c950286c080403432c00014082201b0000b880240800821002330802e0d43dc004809e426500000c800608019ed021618805008002bdd68028802808494bd00013880380bbe0800be14e1c400960805243001470802c,
  0x8015cd007aa4807608009350084a880780801feb00967882e40bad10019e080035f07ec7c82e801fc940006980f18003a05db34003c438d740048081e3ef0002dc806c0806475000d2c808085abc4001c08322f700072c80600804d0f0013a4802c3d9cb4005a0805215021c20802201f83c002a08084770004c8802c08546650001308034043e1800620801bef000e54803408007db761ed4804a080028d0069388010080076100f7f880480c256800060800c9100138c80060803e3300588080960a930f300000c80720801c3d003330807e080236b00285c835cd0939402261861500018080002512c6c08014ae7e880006081cb1900023c80100800029066b3480260800ad903cb608046080031d00b6ac800c08005c982277480120800ffd0271f8801e3e445c000601bc900008c1b980002a3247dc0082080025727c5588072188cf400060bc2f80018080052fd96d28801e,
  0x51c83c05ee4f17b000dc163f68014a08029bf00153c801e0806c5900682880481000029bd8928802c549fe0001008000491056c080140787b80004080d265000150800c080570b0155b88008080d2fb001028805e08012970b3f7c801a080172307a52880900802d07036ce880520e3cac0038080222b00c4f48096830d8801d408011d700f610800619c0c400040802267001b3c806008000e508004c702a29500720f175800a401e490014808010b10776a081bc0801edd175c0880e0031558003c08003d10800709006711000a165ffc016a0a1978012a090410100005481e6215ce80068080c0310004b88070080003d03fa98803c08003a900ac80801401b058002296a74c00381216b4000a0800061ba49b0800c0800529008aa880b0058e38002a0805cd7007684800c0800761109b448060080052700db2c8066081ee230000a0800c0ff0680010a4bc68003e05111c00fc,
  0x818ce300009c801e0805e4900126080d208063d9000ad4c0480800035312aa4801e080471701d3d08102197bbc004203e68800420552e40002150b20001e6a0c9c00666f9698001c0805c290217e0803c08259d90000a88042082863d00015c80200803f3b008944800c0803ad50012f480640810d2300039c803e08020330093e880f6080124700422c83b8036c6c02f608001a508d680803c080010d05fb18805e08001f32f59bc806c08168f1001c4480380812c01000af4802804c68c005408001df01b96c8002a38fe8003008016e1166748807608497c500003c800e0228a0005a08059b100b50c807c0c452400d408003ad0045ec802863c39c000c083b3cf0003548002ae12e00010080022d05424080120806b9f000234801a073868001c08024d7001530803008903110000f08102151b54001a080096b001f488010080012500ead8800265d58c008a080004f07d6e080d6095b89300000c8104,
  0x4366400160332e8000c0895e99000030805c0ab09800420802dd3000974801c08005e7d25a9c80427f31580018080101f006678801408001510cdb80802a8be854006402702400320a8700008a49cb1c030604cee00160249ba0002c0282b8021c08004a90af5b0805a0802e570098a4801608032ed0368d08012080a793002964827208084e3000ea8800608c2d19000014800a161ef8004e0801b41000d448020080038f004aec802a06d55800340800f290d25d0803808000830800119062481000a0801a2300972c800c080089f0019a480ce0801693001e6880280803ed7049d288066080a7d7001a0480321dc33801ce0800c0703605c8120082d79300017c83c008000d3080039701e3ad00040802077002a9c801808018ad1676c4802a3da130000c08006bb8d3e28804210124400060800a75004bd8804e01ddcc0020476a14000a3d9c380030080281f000d08805a5bc0ec0024,
  0x81990d000930807e084a3c5000054800c080d72700012c803c5e7784006208001b113b260801008000b3018e40803606870c0002080836900c17080280800185014a0080c2b5ab04004c08041cb01002c8096080531d000e88813408062dd0170308018080bed90058a0803a08004cf04257c816a080078b003f8882f4080d01300025080de100002522667c80a85c3b940126082bec50005f881aa0dba6c002897ea5c000c046014000c338a5400084b47a400403008340014080008979fdd480228e27f8003c082fdc70003f0800c08cd48000208e75cb00001c808208003c70d767080600800821031350800c082187d0009d880e408004ff00ee508042080044f005ed4806e0714b0003008010c900191080fa6fe214013808274f90009cc82120c50c800b208000c7023e8c81167a9e78027a0807e79000fcc80900862b2d000204801a0804dfb000350801e080361100c824800406897c008c,
  0x5d0a801220800199040654812602d5d80190080c881000138801a080dea7001d0c801e9802280034023eb000780800cf10375008020080040f0a0ac0805801ca70005a080004f080015b0605f500f2029708021408045ef00a950812842c7000154282cd8000e3d3f840028095ecb100000c801e0801c2d00105080120f7d3400200af01c002e0800511008610813a0b9f440010070f44012e08007370f5c0080de9d825c013e08eba4d000038802aa0105c00221de35000064dcf1c00b0031934009431f9ec003608005e70058508020085b50009a0800a1f00324c804808020270071ac8078089062f0000b4827804e63400a88012cc003009e414002814645400420800e0900b328801808006df0936a880504516e800225478cc00c605c7d8008408024b501e2a0800608d5dc000c0808a350015cc8066,
  0xc66838000c086ba0005a08000d3063c7c8034080238f05a9fc8050081acfb00211c80583bfa9c011a0813eef000240800c0806caf0085388062b999ec001e0877e8100005880a897f83800480261280366080a4cb0006dc83164c5750000208009a300755c800608011d1005140802a064d740088320e14001a0803cd1013b3880100800161052e1880da281c140004080090501d0f4801e080503f00beb0808a600c0c0026080011bbf71f08138082cc350008c0800a080028d8cb91480e008027ef03f6948004080047f01563c801880ed94006c09e0ac005a14d9a80054080ea7d000600809208df9cf000064839601d870012470483800b62e48e4001c0800e1d01f6448012038ee000060830f4100009c802408000c50132cc800e02705000280800071029760801213d004006208026f50785c8805208137f5002124809808027c10d98ac80c408237370000b48012,
  0x63b78003a08002a50800419007d9506b008002390ee7b4808a4669700004462e88004e08c12fb00003c80203f961400101655ac0084092761500003c804808001c913b7a48048080028d080049301062d0018d27824000e19c688001c0800869001c208030080037338d780802a0254f4002c0834b710000948010a4d8640062080199301dcf0806a0495b4001e08270eb000060801e080529700e87480420809167000d20806e182504003a81f3f0004a09e03c001e080078d5a6b0080701ea26000360e57dc005a08003d108007c900510101580802db3001cf08168034480006001bd40004c02224802940803cb500db008338080028117afb0804008008ef0085b0805c08052db000958806016b72800221300a4003808f5713000014804608e4b8003201aa7c006c023b0c002208004196544f8800c0800e59001140801e08015170028a4804e01d1480038,
  0x80319f02a5e0803c0801d8905b62880461e40440074d5fb44002a0800191026020803087ec00000c08001fd591ed88018080259701efe8805408000710800511031931003c0464480016080018d00adac80b408030b900065480500800ef9195eec800a08001b1036ab0800808001af014fc08018080059f003d10806a080011b10164c8096535710008c080041b16b1a88024080266f000a30801e080017b0e30fc80b40815bb1001d5c830a0806ca90005b8822e0697bc003e0806367001120802a305a1c006c6a35f4004c0800be90052a482c608a685f00007080a008000890e68508032178cdc004c080205f00219c800e0807ced00e2288006080380b001124802808001f70e2ca48012080008b0800581048a39008075e248002a0802659009d3c80480821a3f000a24801c054f0c00420800eb900199880840350700020080061f007a50801c1e6f18005cb3012000060845f1700014c805e0d67e800bc07652000b4,
  0x800551337a3481f20800463080092f003ac9000204027c0018458fec001003c9240020080de190053ec801e0800dbd003e188136051ad400442f33d4000a0800acf8467508066081e34700018c8008080de4f000d0c801e08005cf0195c880581c7c880072063f6c0008080326b003ee4803015e264000a08004e10592808018080146b134790803208008a5830b2480fa080009d08001670c0ac9411001c98803f6a3f13c00c00807033004f9c8058082155900153c815808445c10000bc804608e980001208000893cc60c808c080042500ab2c8070080307d08f69480200803ebd0070cc804e079f4800820c3ad4002a0803e63015ff0802c075868004c061140016e0c7254000e0801f91001858801e0800b997bae34802e080002b080027724ab31002608010870191148004027e0400141ea37c003408026f500180c832a08004cd53bd2881c8030e5800fc08081bb000330829a0a1a22f00000c800e,
  0x81667b00031482140836cd900042c81b803247c002209f7f8002a08037f300470480509a4b9c00cc2941e400060802627001cc0823492fdc8006a5d6aec00480800bfb09d0a4803005c10c004e08ba57d00001880200fbf18004808007130dfce88064080082717616080da0800347034774832208024af0006a880380801b470e4c8880420d201c001ca9f314000c0820add000114803208061870065c080360800fa111ffec80ea080009708003a9019d0100dc080242900571880da0803d9d0275ec801c080269b029c1c805637cd30002e08009fd013b3c800e0962480040081089d0002e8801a080f87b0002ec806a08003f13f453080ea0800b23086064814a09f04800d2080521b00207c800e605998001008011c5000eb8800e7c23dc001e0800cb500137080240328d80004081fbeb0000c080b008038470010608022080359b00f00c82180804fb701748c8376080002b080006b073501008608052eb00331c80c4,
  0x800e2118192c812e0801ce100d0c0812008085630059008004080099b0a1c2880fcdc290000261c9c0400ac73cb3c015c08000bf02dc0c80e60803bb900a328802e0803209029d848014081257d00110c8034082c5130000b48086051ca000ee0811a730028bc803205cce0003a080019968e2b4802c95e2a400a0c532d40014c183d400b80f13440006080007f042930c1ac0800c9d001898804c08006f113530080420800191080055d00a1350012769d88001e08043eb0053648008080a5fb00206c835a1060d80498082eec100009880580801fff000b28801a0800d8166866c802a041690001e08003c7007f6c80528ae9100024080017504cb48803808215470005d88004b0f0d000320800fd30e88ac80c40c22ec002c08089c30117bc80228b1da8005a199b240084080091d02031c801e0803f8b0009f08006101d3c001e094908008612170c00e2080006104b9d88002,
  0x2b42c021c0805171000524802857c75c0006048048006208058a30003bc800a080005908000b3568081004201edec002c6020a40010088827d0000fc8042080202702dc0080740813dc5000118800c0801b25017f0080100800419019c208018680310002608000d309bbf480040795fc001e08012fd02142080120803f3b0109a4804e08003771698608002080a6df00638c801c06de8400f208032f305c8c0800c0801f490bbf28819632715c01c20b66e8034a179bc4000c66ca94001003078c00480864fbd00018c801a0803095000808809608016f7000fa4811a3f6c680040020b68002408055510021c0800c094158001208001bb08001e7085c150134054b9c0004080019105ec5c8002080150503a910801c080143b11fda8806259d7c4002208019330025b08008085836f00004080be108e94021208b11370000208166088175b00003c809e0803605000bf8800c08020e300af0080b2,
  0x9e9bb0008c0574a8000a05db94002008110c9004094803c7706a4002e0892b000320800fe902b21480160817d97000420800601aa9c000208025f9048e90800a0800167178c5c800e0801a11193f60802408e2549000028805a080035b0109b48064551e14002cbf276c00760806bdb0045a880240fdbf0008408000c702fe68802a080107b32aabc8002080597500a5d08006073bf400760a4f28003208005ab025934803407c3bc039603ba0004da19fc44003601e7200008201170006a080065b0476f4803e08001fd0a2080810c080094300d7e88020080064d004858802a0de3a40030b71f4c00541cd384001808b788f0000a4801808009a901d75c803c05692c00060805d0b007dd8807c01f110004208018c100b4fc803613d40000e606a024001c941e5c009e08016e1000c40809a0fd014016a082ab3b00032884e6,
  0x63266c008e0812077000198804408010a308723080ea2576540060081f35d0000dc80540809917000e5c803ace6e80001a159784002406997c000a0800c83010890808c0840d5f0001e8801209b62400700813157001314803c06f51c00083d13e4002408000596f3bcc802208001d3045540804e32ea4c008a2f499004620804f75003714808c08000ef00f97480820231900066080016700be44801408033b90033ec808491dd14001002513400a208000c12939d08132080119b34c89c80b00823f0b00079c801208035d5011818801e03830c001208008e1105ab8808e08000f1041fc4802408007550025a480ba0804be50123f080560864639000064801e09181fb00002880840801f5106b5c08060083fea70001008018080038f2696f0803008024cd001e50804e0801433001bc4802e1c0668000804ff4800780802db5002848849c10b84003180800649005d908014301918001c,
  0x4f3dc00162dbe200054493b18003e0a661c001208008230bb8f8809c0321200010080a699001a408030085cd250000608032080024107771c8070080018d6e535c802a0a4d780044080cd1f000dc081e00f46000048080263b0f6b5080160812dcf00252c82de380f4801086353d80402080a70f00031c806a084274b0002a08014085899100008880d20b9274700000480400cb364000c022074000c0800b2335bf8c8008290d740094aed91400322efbe800160800a6106534c809e08063e90219e0802a0803be1002e04803408016ed003c0c80120800a39a2e7c08068080097100e0f0801008001a508001c10cdf51000c08039e5042948803c083c9e50005408114526de8002c080f4af00034080160800a75001c7480500806bff0025b48136084b2b300010884fa0d4dac016c06600c009808012413acbd48028081e040012080098503f3a8801e0fa98c003e080085d0079608006,
  0x8032d100da04800ecddf30002408007c30b30f8803039c3880028080cca7000fd8814c08018430da50081b63a108c022c08001c915d83c81a00fb134003a1086a80032080efc3000164801210f900009a08005bf029274805608008295a3ca0804e055e94000405c2bc0048080370100057c803008019a9001b0c80ce1305d0005225cefc003c081135700378c803608052c901b708806237852c015008019150045ac8066097b11100002880520801951087ffc804808012bf1c671c805631c3d800780801bd10039f882ac18569000d80815aeb0006e0813608461830000b4805028864c031e08017c9009638800408058150011708006132624000c0802c87001734801208001a501c2d8805a436eb400144e128c00280511a40032082957f0005a880340800611081330803007809000d20800d3f0038348024080ecd700024c803608004ff02fb688072080188504c2548014,
  0x134f3402940817bcf00047481bc02b0ec004e279d20001401c5c8000c080129700232080a8080010d08002c5024971005a16582c003a1000049080006d06e3e9000e08009050f5d2c801808002230ed484802a0802a830d11c88012786c4c002a18f650001645933c018c0223140234447c24003e080586f0198f880280801dc50011e8801434c49000124f64bc0078080044500a57c800c085fc9f00002c80580800b030dd1b4803c080b8550048cc802609af10010e2de6140022085bb5f000030806808000bf24fda082020f222c00f00806607010e24804201d418007e01c434000e08001bb080022d008061002201c7f4000208006076d53b88024c06c50001e080800b0003ac803a597060002c1c49a80006c4b43c00d80823a9d000b8480c408008c34b560480da09b32ef000010813608024cd01038c8216028968000ca77a2000180801613006ff08042,
  0x80a937001ecc807e196248009008010f32a5958802c0846f750004a08060080065b2cab208100080249b0113a08062b46d64028e0800463005440801e42b39c0046080e63f00019881820809ef900ec1482b208103cd0031908096cbdb5400280800a31003e348036022ab8003c080050325ed508078034d40001414600800280800d8b0481688044164cc00052062b44001a0800e7d00149880720b98c400c608a6ec10000288040054288000612ce4c001208047dd005928802a0a9614005c0800b2957f4b4803a080046900769880205ffd880034088db3900006080120802077058a9480c832944c0070086a00f00011480540b0ed4003808016eb055c2481121e00900060179d300008027680001001ef60007e0cbd24004a08005ad002f90814208011630010a480080802065013e4c8070080058f2cb8fc801e08306cb0001e0800c080a33100292881b6,
  0x674fc013e12b9d803ac08000d30c4d40800c08013af0d2978809208002c507fc4c80180801ad50161a4806a080276d0214808018668490004408257f5000428808ad263ec00f06496b4011a08012730112a0800a0800685015a1480de0b7bd0002408987df000078800e080016701b3bc806c080a42300016c80340801d3f017e1480260764e0009408001cd75d4888050080055d09e458805802eb78005a08582350002c480380829b9300019c80360801163002ca8800c05cbc00016047664002a08000f161e6c0807201f404012c0fa29c0714080ec5d00099c803e42e7e0006603149c0012b3a07000661e6074000a90fa500012080004305f6c48002753d180088063a380036080021d05ab34804e081fd6b000510805008002f588601080120800b2d015644804e01c630008e3760a4006208d7e81000070800c0800edb648188810e08359290000dc8004,
  0xadce68012c552840000630ba84004413ff040010081bfd3000f9c8032080325900a9b8805408d91ad00008080960198ec00b208000e5053070818808219b50005e0804e3f07b400700804a0f00b10c800808074b70003d480480802ec30005a4800c0809a75000524801c49f71c001a08011470b2f40805408161d700015881ea3fec64009e0800337a03b38803c080016100f9b082ac07c6a80042081202b00060480460802b69002aa8803c080035b004bf0817c08019fd0bde48807014ce3800840800a9903105080900c3ab0000e0800f7f022274807e022d680010082e27100022880e00a2b7f70000088024094c5f900001080040800107264318809808002a1203a28808e0803cbf00156c81a004d5340022080193100934880e6080040f08905c803a08034f1003048802c3abf80001c080161b00b868801e9385d400a2080031d022c0880500e52f8003c07e29000c408020a101c9f8804a,
  0x8e2794000a3c1a88005a03e46c003c636c840138080b69f00021c83c0083570700030c806c08013370d4d9c807e0800137080022d00f769000606dc2c0026046670003c0801fb50007b8800c0800527012200800c08022bd001d08802e0ccabc00140800ce51c1c5c801e08017f502bbc8800c0801da5075cb0801e080653f00094c8096080463900165880a8084c29b000178836c551f8002740802aeb057d98806c080018d03f0c080fe08003470043b48060ba89fc008a2347700046ce0364009c02a6cc005a114a08000606ba6c00080818b1d0000d4800c1dee1c00b208004810076e0806004b6600030080045d003e40800865e870003066f05000be094a20f000024807208067c100471080023b411c0060033cd401380a701400a60800f5b043050808c4db718015a2942dc021608000e91409b8802abe107c00081a7c7400be,
  0x14cf18002458d690005808a0e110000c0810a60889c00c008000c508001c109f95d005e21be500272082b0ab000104801608003711f19a08020080094d5812a08036080027743d4a4802a08001df2946e0804608000fb0fea9c801808291d9000174804e0921fff000018809840afa801f05f6838006608054b300059480620546c800184c2488004e080fb40070415494001a080170f000a7880fc080c34f004d50804808001c900b00080c408017e9001ab8800c2e51e0006c08007b50421f88144080006b06cf0080300859c53000060801a0d982c0036080078b80260080f0a08920027c027838017425364000a008000e94fa10080c60802fcf004af4806803b6d40102188c6000ae0b04340046080526101b8888008081bd800700376f8006808030fb060b78800484fe1000f2866684000603d90000040801c7300de4880780809c350005e8800e,
  0x8000d30a901480720800923b1b0b8800c080002508002392d3841004805c25002d80800481648200810e0800bf5106d148118113ab4009e0a31661000008809c0fd0400082083a391000504811c081c26500073481aa09031000544948480060773018000408005990f1d40803c0991753000018802a08001d3009f9c803008144400f20680b000ca346d34007804b7d400667b97e0004e0d7acc00743c967c013013173c019a25a8e8006a44ec5c00fc0eae34000e08000c52061a080b808008bf0cc4b0800212410c006c08565e700007c8034d14804008c080090700885481da3579e00018080032905e2508054080014b876c2880641374c000980801b8306f890826808005030bcac080c00c78c0001e04169400120800dfd021de0807a0831a390000ec810c0800cb50c2844802a1f8a80001e0a6182900000c810a89e3d0003c,
  0x1b556c000ca35454001ecc7cf0010c08002c500a758832c280000725c52080823b59bc00240800fa7002f34803808075a1006604811208090c1002340819401e6c8001e0c94e4000613081000f46cd75800240bb4a000240aea98007808019c70cafc8805681e96c00185b6dfc003a5f30880062080022301eba480180800b1b1a978c80300826dd9000464804e18a358001e0885ffd0000dc80a828b56c000c104adc00704e5724006c080793f0081248026066b80002e0811ff9000dec80c8080538f019da480ea04bf4002700817c650000e082440802629007e48827c02f8e000980800a75006c7080400801c190036f08006080041b06b54480260801a3f0044f8806a084849300039c80360802ddf017d788066080446f049494800e663bf000884b762000080809311005890805a1baec400065faa7000061709440004,
  0x12b74000280810ccd0004b0802a07a5740012080134f0024188020080df5500030880161de9a40032080365900542883e805c4d800241bd9b000080229000070080013910de2080ea5bdb44000608005570945c080a808198170005d081c408005fb0094e88028080096b001c98808018af28001608001eb02bfd480028a13e8002a8e0174006a08001fd01eb40818e2c676400f00992e40028080013900e874805c0801655013f9c8022027528009608008330bb734805a0946c17000018805a08026b300147c80920801003037dc080b846c95000f8bef8e0002e080371b0069e48078c6e7fc0038169cf4004609c8b2f00001883487f8888004e17e6440008080007107df3c802a0808e250008f88012083cb7d00026c803a08003d106fab080180802a55002ac0802404be280072113b14020a0801fe1051780801a036fec007208006850467688042,
  0x488b44001804e3fc003e0800223183d2881620800305040c94809c080020908002f903e315011a0800083080009522304900ac0807e7d000900829a080002b137cac800808005ab04861c802a0800dc90011f88012080085f0044748016080017f1a6d7880140802089165490803643a344009a2a6510006808004cf011c80838408023090018e880f60802b3d0022dc805a08072fd000518806414c91000480801f9d165a80802a0803b590006e48014080091d0857e4804c080cf4d001bcc806608dae0000c50c7180006057714003254ac28000c0800061043300801c08006b900a3f8805a1f25dc005c057b0c007c0fa0a400740800b47004f4c83b8082903300044480f0081a3d100051c806208001e7080072700903900f008002ef005fc881a209867c01fa0803c650172d0801e082fb1f0000bc808a08008f5006500801c0a4808004e080041b0aa7fc8048060e64002036cf1400340413c4000e7436a8000c,
  0x33658005402654000300a29a0004808007e10062b0809092947000b81518c0000608027a7059b5c80020818dcd0014f0804806bae000ac080214f013068806c08000fb08c5b0802a080096b012a4480e60813801000530805a126c74061e085747f0000a0813e0fa40c00040800c1100249c8002080103f002a88803c3e0ea00018a1e7f00006080398b009e74802808016390edbc4801e6183a800187b54d800365cab940138088ddcf00009c80b41029fc0018083ba7300066c800208002b300c170805823dcc0000c0800481033e28803c08008330503708050713ef000280803f3b01644080543138d8000858bb680148041b6801e008003c71159688018080044301528880060804b5900dc1480541b387c008c021664004e925660004c08005270cf438801abfcccc007c0e37e400420800b51a9db3880b003a0e80022,
  0x8085a900032c808808000d302cf4c8008134c0c000a080894d0001f880605b2588003004c4e8000c085a3530000c080086317f000341be5c800b0115be8008433faa0000c27fe1800280800f7f0132488008080114700ce08800608031390175cc802e08004eb00d080803020d72000380800b03001b1080907098d0001c080033b0048a8803687f72c000e083c437000070801e080023300bf8c80240806da50003a4801c0800e950047648012080018d075b70805408006fd041fe880120801da700f06c801a0806265005fb080520887ac005a0800f4728c2d8804e100001d080006b7f077d009602b7d0001e32dc24009c01b0cc0144c8bb84020a07ecc0022e08132cd00015c80fc08079af014ba481d008002cf28dadc806a0801acf00ceb8800e0802c590ac7a4801c102bf40042080156b006f60800208016a900e254801209be083000008800c080c011000460801e080979300107c801e,
  0x800acf07a0108044080ef9f0013e880a809d288012408000e939219081866299640012080075500690080207c4e40005a01fce4001e08e94d1000010800cbd82e8007804eaa80060080d591000a2882b6080f65b0003e480080800029132cec800a080657d00049880626731e4001806e134000408001a511067c807e0802ccb000a80805408000350d96c8838a0303fc009ca6fbe4002008044ab00038c8060185edc009a100788008c0800611005cc080700800107080036d03b3a10042080095900201c80140800097026c8c805208007c9011790802608024c508a73c803c08001391987b48018080d2f10070ac80720b3173b000008802408fc5cf0000108022d4df6c004808023f3067aac80180819bb90000e48026080f8d70002608028080137b0021f08026080021d23bb948232033d20043a25800401f2080069d004d388070080146f0305b8806008244bd000078801208004451333ec806e0868bd9000188807e,
  0x80919d001374806c0802737001884827811222c00b8081285d000114803018d44c039011a74400120a7928003e2e109c00420806d2b00020880121387e4003c08001b149411c801e0803b4500095080181b20c0001e08013d5010cf480340836c0500006c800628fb90000cb4457800802ecfe801261281ac01860800f170575608102035164003c080146f0039ac806a0232b0002a08019fd03456c8032122d98005a08033a100328c808e0800b03003e88801208015251c2564802c0801db307cab4810e6a9fd0010808076630009a0800a080059500399c80960337e0002a1ae71c008617f080015c088df730000f881c00801a87093288803002083800061cb8c4000608001d359a33080180802ce10040e080440d1408000a28e6540030080166d04e78c80540c77c400920800557065978805208024fb008b448350080fb0f0001f48022,
  0x802dc50889f8802a3993b4003008001a5014994801a08006b9002110800c081424b0001b880161d9604009e08001bb0800407011171001201fea40046b1c7800032080005908002a10a992500a01acb44011009b0f7f000014804e0866600042080586d001b748076219ab0006e08008ad00f22c809608000c70800185012da90124080100f040aa082400682e004be0869d8d00014c800409921c001e0810691000420805c04e7780016082023700114c80320800b2947f96880460806d2701d0ac8032310bf80046085034100015c806608c46e100009080740805675000c0880580800dc90a3a58802c0a8860008a0810b7d000c1c800a080032b3a54f88050080079d108d5880120833fa10001dc800a0800167148260801e23e3ec002c44aadc00d008008a5007fbc8062080010112f32880a201dbdc00346b6c34001e0800eef049bc0801a46e97c0010399594008680866000a208001f3080037101c80502bc,
  0x2d4c680026080083f3e3324801003ddac003208e52a3000068804e0876fb50000348052080121d13150880440828d17000e00801cdb1668004a080690d019b1c80220855aa70002708128080085f0050208010080163902aa8080b4473f88003c0800c730529e0804833ac50006208d04630000148142385a8803a808bd917000018811c0803d1f001b40807e04b6d4000608020e70825388022a257cc000c0801613006a2c80a80804c67020f04808c026114001608bbff700007880080803d6f009b488024a40d100162081e2c900010c80340800e8f00387c800c08004c135f184803c080022d05834480b6049ec80090080b5ab0004e880847a026000660f8234003002d94c00a00814e0d0000b4805a0800067b2db808096075684024810eca403ca080d3b1000150801a0a28e8f00001480ee204d20002a3d548c00621742080078080030172395880284c9f380018,
  0x8006bb1863448054085f30f00007c8042751f3000720805ad300050c804830ac0c003a082c0ef0008b880425e1e5c000c0800a9f0056f4800c0802f290041ac804e08026150056b88090080112700118881340807d45001550815408041bd002e988042093c54013a08156f1001a308436080145900245481340805a5b000484802e08046b10003608008080c7f9001490801c08014b701e258803008003377f86d8807a0c2ac4004008100c30001448014080044559552c801c080146b008f1c803c080518f0004a4801a01e5180078050c68001e0800aa9099ecc802e080127103b910800608020770038048020080059304988c8060080a4590057dc802a08013f9046eb0802a080899500296c8082100004313bdf882180801bef01ceb8819c08006071bff3084d00840f2d0000b0807e08008e1002e9c802e0af2480038872648001e081c9750017fc8016080792b0009c0805a08009499bda2c807a081056b003ad880d808006fd0020f8801601bb4c0012,
  0x13c428005c084f271000040801008018d70368a08024089c6e500001880302840b80006080050982f41c8078291384001a0802ec10ad8488046424cd4002c0802309000d94803c038e8400044df3c400d803ba5400244650e401c80837e050001a482a608007cf1d7e1083ce080fad90044248006113918006a080040f087b34802c34c0fc0010066624001a0801c45001ec88028080f4a30024188044080cd630066b080160d940400125879400126358f14003008300d10003fc8050080cfd10082dc801c0820ce1001494802a289c68003e0802ff90007dc802a08006c590aeb8805a21d58c01660816c8b00091880c6080062b00666c8032080217d01b698800a01c6ec0018acb05400b40800ab50042e4801e086149b00024080680805d6d00047080b408000fbcd308880345906a0026c08015c1019a7881e40808f99000900817c0801625000b088024080005902b3408012,
  0x73594002a0b2940001c0800d4f0051d8805c08000ef05731080d208003fd625a2480d60bd300002a0fd6ec00c80800e5700166c823402d0ec016e02f96800282800003684ea880720eddd400921000025b6fa8084aa0816bdf001e7c802e081fa35000a5080306d97d0000c0800301407748802603dc4c003417aa5c000c080082300270c801e43ab5000489f6cc0004408b05800580805fe3001f6880120800841009294802c0868f950000a480760807e910001e080440802c77006a488100081893d00010880180856cbd0000488042151d1c006e095248000608013f30015f4807c080158300617480ba080085f003cf08080466f300052281784017608000a3086c0082865aa71c029c3df63c00b824feac0152080059529bc88807808000ad080069d031589001c067c8000021ff52c0030080393d006cec801e08002e70057e080044852080030,
  0x83348500011880343f9c900032080139d0296848048080ecdd00034c80c42a41940156067c38020408000c5080046904d2e102160e31b4003c259c140002036598000a0800c0b03dbfc8050098794012a0218d0002a0493bc030c757eb4009e080002f3876c8800c080019150cdb0801e05dba4001202903000300810a7b000b90801e08088930095248012080020b0d5f1080100803f650010b08062080877f0047e4801c08002cf0062ac801463c02c001895df640078543a4c001e095fd6700001080964ff5d4001e1bb87800281d9118005616d014001208034bb0467d8803601cd0c000a02f028008008009ad006a18806c04caf000720802b6f051134829e2b5b7000c8061d6000a6cae8dc003c7846d4001e0644a000560893d1f00011c800412e91c00060803fbf0068a0800808051230025f0801e,
  0xc473a3000004801c11763c001e080078d004830806e0800f3100f17c801c08616b700006c807808007f70800959001c1501500801fa5000ef481e0080229f01c3448042257f88028a080250101302482160800e3b389f08808a60c9d4002e02afd800860800779128d4480060265a0005e080051b0f002480201f714400460687d8004e0801dd7003924803242f3e8002808005170d86d880600800137016848804a08013c300368c80a61468f80056080a0b700989c80460493b0002c14e568009018e5180208019e78000608006d393933c805601bf70007c08015c5014c8881ecb04d20000c08027a701c068800215d5a40030043804054c68eea4002a02da78000a01ebf4000e08398b3000308802eb96bbc0012080077903697880560800b93152d948004376bb40024081034f001ddc802c0841c4b0001c4806014653c005e0801bd90117188020,
  0x9aa40002008028f707d180802e0809b630004ec800c06bb8c000608001190a7100802a03c03c00266b47a0034e0f84f4015a04fdd00036953b44003008069df002694801a0259f0000a36e49c034a69c878001e8ec04c003020278c0006080221b0013c0801008001d3080032b03fde10018080002b2715308036080103901e2348084115ecc00b40214bc00325f6b30000401c968004a08008bd033d1c8010081ef4019e3ffb58023005465800840800515004e70807c08009ef0049c8806808009e31a0d58806408004550057c0809c080018502c41880120801ead000bc4805008293a5000c5c803c083040f000694801c08001b1ad433c824e0801a4d068d5880040800647012bd0801e080ca4b00798c801a0801951002a808040080179f22d100810a080046312db94803a08013af0010f880140802ba3000bb080060f091c0042080cc410008c080720d9004006c,
  0x8002831ea11c801e0800755002118800e0800f29015164802a0800293080055700563900d808008510124a8800408003290069c0801e3ffc0c000e0803e8101f0888018080351d055df880d008076690048a880c20804d9b008c448004080013908002f500fa5d06260801931003f4081a20800107080031d00ff3d00188330940056080131900abe0801608241cf0006b4800208007cf00211080904dba90002e0a4814013a4db580002ad69034001608005bf003600800c080251902a048801a16e89c000c1ff94c006c08000c701e26c801c0828057000dbc81e209f7180054080281303896080580800bcf0317d08308080dcc7000760801617ba4c0084080011906b22c8128080236b00484c804204e938004e085ad1f00004c80280801e89001bb4804405e9340072ba5f00005e02247c001414075c00169c4410003608006fb0021b4800e05d8c800247358e00244080fd6f0034688018b3ad980054,
  0x25530008049573000a612d9bc001208002cf007020801a080017b2a451480600f62ec001e4057100004100009502a948802002be080094080033703d8008098080280308e03083482e1e4001f608004450324e48066080064d04fa58800e329b7c002408002b30800337005d45012098d5740102c0fb2000305fff800016100008303c834800c092b6dd00000c805c05e454018005fd14001008006d3008b5c80a8080794b002ab4803808160330001e4804c88275c005008013bb012f1480040800d8b0029dc802407428c003208038e10047c8804c1348e0000c08009eb22e288800608026c3003d8c8056130390002208033c100b0c480845927340186033108064a66f904002a45e63000300818c490016d0800458fc080006082b3570000b4800e08000255a368080b808003fd08005b300add1010819f8000062080018d886a4480ac028d1c0060,
  0x803a03027b3c80360808aa3000538802ead22e4006e080125326c000800a0834151000834803c080006d0681b48048329064001402662c014a08001eb024908847a086cf3700007484380800089080010102cc5d004c11c46c004e084fd1d00003080240a46e8002a0800e17002c4c800c080bc4500ad04800801ccdc00040801933001b84801470408c00243c42a4002a080081500880080160d1ff40078369bdc000e0dcb580016211a4c003e08004bd0050e0800c08027b300134880100800e573748f88090080078d005e9880120805d9500087c80987a26cc006a080062b00fd208048080006b490350822e080062f05e59c85764e95280024202980006c0198d8007e080042700bb5c800e080890900ca9080281632c0001e080074501bd44808c0800bcb045ecc80063e4620002808066070043b08038080fa99003d60801e081e2bf00097c80242cc824002a04c078001c,
  0x6455400500362bc008a0542b0006c0800bc3048878802a51d39c00b408476d100003480f008043f1010b3484128f83f8001a1629ac003036235c004608023d5007ed880180807e6b00946880740800b1b01010080161c265400ae29bba8009208015110111ac81200800ddb559a3c807e0d83c8001c0808495005ee080420f9564001a08013f9028be8803a080ed6500129c8042081133b0050d080a2029964004e0a9f50002c0808143011708802a123e24009a08001992842b0807a4d9a04000408001a5080063d016bcd005a0acd40001a03db940070080028715d65c818c0248640780080016f537c24800e0800617352f58800c081b0b30010a0800a05031c004a08003e500b948801e08004630129c480540258d4000a08130ff0027c0800609bb9d100000c8002080151f2d6d1080300333d0005201af04008414b80c002a08052eb0019b08056,
  0x3a00c00dc01ed5c002a2b0bf000c60b25fc00020803263003b80805208028030010ec802408004c72cb3d481f80801b730093b481f408000f107a674810e0837c9d00052080128d54f4002e2444a0001e27de0c004a080521900323080426007cc00a29062f802dc0399d000a84bcf80001801c49000b298ddbc006c5f76fc00662a0f4800120857aeb00003c804e0456d8000c080073700c9908086177d6400e2080eec10001e0819e0801bd9003a74804a40c2d00004081b4d3001848800611ed040018050db4003c5f187c00500809e8f00d77480de08007eb0794f880d060a66800620917bc002808f0b1500003c802c0800d4f00be2480a6080041901f0e0804e0c479403360800f6b001068800e5459240010080004308008230558fd003208011fb1a7a4880187aa8a8001c080260f001fb080240802ed301d1488042,
  0x8003a10146ac803c08458f50000cc838a08006c5003e888006a3a37c005a0800167024798801e106134002006a204006601f6a000063dd0740012080050b173cf080520ddcac006e0800821013330803a087d10d000054803e08030fb000c80811208001f70823ec801a08031b10042688048075208004608015b500d8e4806ecb2db0001e023ccc007e01a43800900800eb913ab588042083696500016c86900800823072d648010080006d1f860c8036037bd8000c080006508000fb0d02f1005a0b34840026080066577237080047315c8002a01b054001a08001a32be80080120800d0f009e2c8046154530003808001cd1917a08058485c7000a808000bf9326a08020080014b304ae0800a0749c40006083bc33000180805008014b10113e080de8f8cac0226026c2800980800977003848800c1a94d000100814b790002d080540614e8004e08023b100852c8008,
  0x80290303f11c81ae0802135076c088020b6e388003a4e1aac000c0824be100021c802c85aa74002808023f301050c806c08055c900365480e60fa840007e080016101c8d48024080a9d9002e94801c08002690268ec805a080023300d6508056080013308001df01e125000408020ab001bfc80a20814549001758817a26b0a4015e0b1d88000601cc6c002208210c700058880660802a25070d04800e234910000a02250c003e026b6001e408091510003a881ac01e380004815eed000180800f7f006940827060f26000640800d0f28e64880080a72d8000a0800083143c6480020800529143b30807008079b1018e10802c4be518007e0806e750030c481cc91ee640044032114000a21ba18006608061b50002dc814608585fb000050801c080018d08003f1011fe9002a0800199530fac803212a0c000700818e4500126080120800859005f64806202cac80096074d1c01cc,
  0x809b9f0027b48060027f0c000e0803e23027eb0804c56134800ae08001bb0bba64801208002bd0d85b880fc0270c0004408000a7080011901c0e9003c08002410800713006f41004e0800eed008e2480840802429000974800a2406a8005c6ae83000420a0324009c0800ae797209483c055d24c01b60800f0d00d52880ba24c3ec002208000d308002dd03339100600ae09000420801231000c84801a350a980022350f04009008007c309e574800208047fb001130824c7696b80036194fb4003a081da95000bb8801e10000172eba4480721d13a800120211d400961e5448002a4ca42400060802ccf00b0b8800c081dea5000090803c08278800062ef17c00140800a572ed1ac80040800049039aa4801a09858800280800293011d48803e02a5e400640f0a1400a836f24c004208004ff002fa080440319d801ce0ebf4c00b808124cf0000e4844c,
  0x800a851f8794803a0801c4b107f70800c102678000c560a600038080ace1000230810c807648000e080085d2b2134803c08001d30094b4802808211af00009c801a08065f3000d00800c0b83a80046080020b006dec8048080132d0155c4801208003fb19ad48803025810801383710b800320801aab00161c80a208037ab000c7081f20802467009f4c81900c572404b8080059901addc80340815bff000d5c8036080359b08659880560810d9b00010480c01e47e4000c080004f080029511021d000a0dcc50004a080f87100104c800401a01c00244e6fb40048069834003e080289f023ea08030b74940004008567310000c08162c5d69c007a0804d33000758800c080055702725080a01f07d0002608004cd51df4c80185329e401ae08018f504a83884460849c6d00016c81928fe50800fc0802777018b30802e080035f11cd54800601b8b80014b66420001c029358001e,
  0x8b00b70000508066081e740066080103d0045f8800608000e302c61480a803d5440016252330001e080c93700021c803c080010702c93481b80804cf10021ac84065816a0006608547c00260805fc5003ea881444c1d8000300801b83001fa0803a08005bf53affc802033b8e4007e08175f90001d08006085db5f00003480400800805042bdc80200831bf700008c81c601e9480090980b68000e019f9c003a0801609010e78807808003df003c78800e0800cb50023ec80542d031c0070080079f01f02c802a03be8000b40800f53003ac8806e01a38c0048b900bc005402ae14001e0812a800a202d49c000a080016f0202b08012080207700579c805008012bf000ddc85c8094eb4003e08150df000320800c0815001001948804c0ddcd00036084d4e90002f48014067bbc007e53312001c80800805016ff080880210c0000e02851c0030,
  0x596f200132616bac00f615e4b00040024390000608055a901ece480840807ce5018b348026081070b00181080287243e0009e0806d2500023c8142062520003c028758002a02d534003813afb4002e080329f00e32880da35734402fa042fa000f0083377300020080fa08000716ca5e4801e08465310000908060a49f70003c128bf8000c137880003c057708010408002cf00bc00803c08040b10485688046080f28100063c80de08001c137fbc0802c080102b05aa88801e0803b71031b9480a24533280048bd85b800ac0370800266080102100c1b4801008174ef000684806008002f501b954802606468800be08007cd00866480140805beb015f4480702057c400e40892d400c26b3678022601d7e400740810363004b4c80c40800dbd0cea3c808a08f8063000018805a0804eaf00ff248024083fa9900009c800208c1835000028803c,
  0x80402500c210805028d930005401f048003a08367af000624800c1cfa1c0036082c9710003f0804a0477640078080d2fb003d1c80060279e0004008032ed0008a0804e081f1110000b48050080bf5d000154800c047bac00a6073f8000540801855000948804472c950000499f07801140800067022920801ebdeafc0080047a94017808668cf000024800e08018431122c8803c02606000d208001cf023f9c801e26c380000c0891c3d000028810c080016701cb908446080564b00084480960821689000538808a08019fd000fdc802808002930123cc805a0804f25001680800e08039a700083c801c0806fcd000e048032091d0800d80b6ba8005e0830005000054802a02d918005615c46c0154081d71f00056480c208024af01a4d08028080032b045de08018410010000c03c9d8005c0f3e600024080179b0022288004027a5001a40ab3180074,
  0x100002b08000711690e1001e082e4590001a48002083f9890002e0800a56fc7c002a1fbf780038080ed41003188829208000b508006fb02322d003e080002b080011958ca79405408004930030808078080098f16f55080720801183123b2480ae01f21000d0080014b1f2ed080800ba110000a03b52c001e0808cad009c60800c0c77b8001e45bdfc0044040a14009001d1440030080059f0069648066080368b000548801c359d00001808004bd027270849208184e7001a34801208006b90068b8803c0743d000bc0812fd70003988106080103f009fb48186080094f00c780801a18a2ec007e08023ad0407f0804c05881800320800ceb0c7e34801c0800335407cc4801a21fc9800a008d2329000018800e26e4b4001e08ea07100001080540810e1d0037888030080e4cd000208802ac5e03c0006084f645000158860619fc94004603075000180803c6b0103e0807ea721dc004a03c8900010,
  0x89afe4030608045d9023148804207da3c004a0ad0b00012ae505400520800371307f08806e061e140060a83e3c003008001cd009f2c800c1b3154000c0800419006ddc803a18238800685ae6f800220725ac00742fc29c008a0809445010678815a04b684004839f7ec00260880d800b40800151014c00807212dc7c02440802beb000c8480140c5f7ed00000480880805455002064802a080cd570082c8836808006d300b1b8806c081d61d0000a080b20781bc003208011ab000e08806a97ead40254080058f0a486c807031c26c000201edb8000608024f7029d4c800a0800f25138dc8802a134c340032090d70d000020802e08000ef04cb84800c04d72400300d071c00981a01940048080545300061c801e21713000660653cc00d24f292004aeb7efc4018e2b7708005e0813d330003248006,
  0x8038d700063084980801a2f001fe080203950e000420800685010534800408004e100969c803c1135d400320af6e1f000008800c08075910003a0801c081f0b50005b8803208066c501664c80280800ce3035664801a204940002a0800a7f0427ac802a67e448001e6848ec000a08002770a5f18804e080010704c6bc8008032c8c000c08001a3080028706415500a8085b4630000bc802808016450b69dc80320807af9000b00807e0b8da40036a199a80046080078d3f759c80a408005ad435f8c8064080013d25c9748038080bd5900016c811808000e90690fc8038080027700a5ec801c08089fb000444806e03c308000c0809e0b002ec080546eca68006a089dc0f00009c81b2080364d0008e0802a02077400460800065591f00800804d890008e13ae5c002c080029500f7dc80120e1748002a05947400060802d49097748803a0803aa50005948168042bf4007208052c70054f08134033f6801ea,
  0x80122b00f690803608084e30018fc801218234000024f92ec004e080ce8f000860800a390b1c00140800097db166c80e412bc54000a0805ebb005e38802c0800ab5034b108058082222500018080980800529034c3080a63c3264003e080082713dcf880be0800151284d3c801a080303b0028b8803c081165d000fe08078080044f0039b080e20297e4000e619df00132023344001c0800dc70013bc865008061910032d48028669d5c001e080cd9f006e8880020800223011954805e6b476800442d2d80001608007090eefec80e00806b270030dc802808009ef2fe1dc800c7e0324004e12b37000aa0802ce1035a048006080009503ac90802203e8bc0084080457704b30c80780829909000744800e080754d000478800a080062b074c7c800e081b10f000698800608002830208e4804c080060d003f0c800e08034630080a880064b2a9400a803452c002e7c167004aa08051f50065c48006,
  0x80280d0018d4807e5e142800f40801bbf1b8f10805c39bee80004a00ad0002a82d91c000808204d90000ec802a0801e1300b51880160ab1a4004208010b1017f58805008233ff0003f880ae08171f50003dc804659af000060080018d36cfc080d2081863d0001448282080738d00106884b00800dff0019c880120800b8912fa8c8020028fdc000c2dbbdc001e02e7800030082491f0000a080ee0803979008f1c80660800dfd023118800e082f95f0001dc802248cbb80020082d48003496f750000cb24bc80092087ffbd0000dc801208001e700865080046442c8000208007e10057c48042b24f80009008003d700ce2080180bd0d0001e97a714009622e0b8002a06d8bc017a080f7cf002680804c08092c3000828802408006790027608068080046300bc50807808001b10089608082082d7bb00036c80d20803df30028f8802408040a900e1f08270080055d060ed08420,
  0x8876801ba0800371007b2480140801d990025ac802809525c0006080001d21d0e080320801ad50073dc805e08002650bcb80818c088518009e080006708000a30bb3e5000a28cfc8000208023f3000ab484bc08017ff08746480760800f59055230805432f658001e08021e5009dd480060800043080058105ab4100300909600072080008b06b9ac8014080d855000bd480281e4b6c00d20811be7000a2081a0088685b0000e08036081b1cd0001c4803a0802519001a4080500800133055fa080120bba74009c92ec6400360ebda8000a080e1cb0008948024080238f0de7a480181df00400540800e71006564819a65d2f00006221b9c005a0648d00072a3210c003a08076db00f9d880ea0c1974039208002ab08002dd012e61003403bf88000e02062402da099449700001880360800ffd0042fc80720f7cc8004208019b1000984803810c3c400120b1dc0006408000d32a2c288032,
  0x80033709c24c810e082170002c11916800160804043002ea48002080004308000a304a24900823811ec000608b8d80020083551500011880d6079b9c029c08058df00d67c813608000c50800101049cf90002080bde3004ebc800608002090a4128801c08003772b0ec080660804e6700b2d480140800125080017501bc4d00120483b80070057a080084053dc0007404a4f80040d43ce8005621ab040280045474000213ec28004808002dd13d228801008020270042d88054080dd6f00021080260823c0500008c802a0800823012e50800c0802e5b0059f8802e022d94002a10f0c8003c080090706cff0821210492c02bc026db4003e08002a5021fb880460807a650002dc80240b8c2c011001eddc007606dc68002c167aa000940803703001f088030080267b000bb88026080a397004814811455474400640800dd50081e4804408001f7012cf480160f60480008,
  0x8001b7097a7c806c080077359688c800e08b80810000208034080215b05faa8801abcffd400de43bf6800dc2e36b001ec08005297c09f880c605e794004e0438f0000e08002f900f38c80069113d80028082b9ab00034880023a09cc004e08067df006bf8801853d058000a0800a614f1cac800e148478001e0bda34000c238cdc0072988060005a0808ce90039c4801e0804b49000710809a080016f08001f301323d00247363140384635c4c035c1236a4023e097aecf00001880320879165000164801608000d301c278806c636ab0001808491d100006080320800cb9105a3c80429c0c58000c02c560000c081a747000ef8800a5fc4fc001402a7e4001208032f90012e88018081342d0000e8805405e990009008024df000fb080fa0876aad0000fc8050a416bc003a03d60800cc0c3930004e080a91300270c80980806b402bc,
  0x803ff100076c80188cca040028097d35500000c806008035dd0041dc801208000ef08001eb08af610042080042500627c8006be695000360275ac00c85518dc013e025b88002a080592102f09c8006890f08005208014210037bc80560a15a7d000008813008107d1000a0880121b02c4000c82caf4000c080470500243c807259be3000ce01ed64000a08002c501e4e08078080d211000270820c12f11803600510c801200811eff0007a880642eb03000020845f4d00007c802a02a2c8003a10dcc4001206d56000682eb8900004124e78015801d068006c5dd40000cc0805c0f016b28807e0813d81000cbc8036081700007c0800ed504c3f8803c0800b3f020430801810000171e5ca080120a7364000c032814003c0d0344005c0800257396e84801002fc4c0216033ca802a202a73c00a60cc8880042,
  0x806c73007e00803008007db005ee080240800425010878802c0800c5f50b30080344469b800240bfc70003e08000e56308d4800c08023f9001cb480ae390160001008151e50000c080960803e41000ccc800608003a9008958801854f258004e08000d302703c8020099d96300001c81360856785000090801e09d614000e08010f30e6518807247a37c036c1dac34004c0801da5010b84802480837400960803e0900e97081e20803217001b4c808808070bb000d2c80140801ac901a96c804801cb74000c27d9340034080000b1bb27480300800a3900333c80200800d13181094804e08001fda66ca88084c5ce6000820867945000054801e0755a0001211e5b400a2654a68017008104ad002678814808020ff0181c88080080890b001ac8806a0200ac001845de8400540800f5b002e74806608000b3080018d03d6510092082bcfd00017c81982a5b5400ca0800ae500223880200818c2b0000e881f2,
  0x800301080032b01c0e1000e520e740030080425503c2e480700800be1001b5480060454f8007e0805ad300e99480540813ccd00035480360820f930002e8805c1a2150005e0811b81001e84801a081f7db00080080220aadcc00d21e01c8006808047ed028318838403cec000ee080154908532c80fc08032750012b4801a147118013208014cb003f1480240841ea30000648076080605f000c608048cce250009e17a34c01a808003c7004104814c080d3eb00019c80240814b8700049c801e772c48001c080014b00b250800601a39400140cfa64000a08000d308002a501f7b9001a5a373c0028080003dae85bc804e1c7148008608004a3035f3c82100886c9b00008c80220d37580042080074511c2a48048080158f190efc80143d171c00c608008bf003d9080286c8f40001e333114015e0807d5900d22882ec080022d02faf0800c08008ef0cf828817c08000fb080021d0119e100f008034f1002f808040,
  0x48a26c004808001a501631480320bc09800640f8250001207796400560928d23000020812c0805243001318802e0801afb00b5a4815202d958004c084ce17000330801803540000680f1af000123dba9400580807861007104803c16646400243ab5ac00140804bdd00736c804008056b101437c870a0800a9f0150e0803408111710009a88024080138100c810802c08038d502ea4880164439c400440e5fcc00be0a3d58001a028a4400420807e9b007e70801c08004cd6181c8803c0e724000261a980c00282dbc34002c080526d0008a48118a509b4006808005cb1a4074802a9c5d38000c08000a34c7c6080780bec10010c08003c73406988048083da29000048808008b8861000028802208eccc90000248308080089f03bbb483b80800b15abda1c801208003b301356080320c4054001208006071d2fe8802402fc3000b408008e90b55588004,
  0x80236b0064a881a42ddb20000a080a4e10007a480440804b0b001e14803a931ef0002002387000160862c3b000054803e0801dc5004dc8804c08000530485d0802a1766ac001e080345501c3808060080098531884080060a55940054358d9400240800805002ab48024080028701386c800c434b5c00260802ab9044d68803c08a0b170000a08016023f9400440807a1100274c801c419064002a080012502e4a0800e08f8b4002e080107b12cd988018082775b0001c88012d554cc001a06a8a000e80801bef000a50801808000ef025c20803811d230000a08028750005dc802a080044f0078a880800801d350c81688076080556f000504805c080011902ce0c800a1afa900014085ae2f0000288046080085321a854807204e9d800060801fb505427c8014025ae4041e336a9801161918ac00a808f04670000148054080044500697c802808039eb05ce5c80180db57c003c,
  0x4dcc400322fd3e8005a100006104a7f480160801039003cd8824008016d30bb9088068106a78001602991c007e16ddc000682a1df002d4091d19300001882d6080480700ba0c80120807b1d000828805c080161b0074c0807208038a70246dc80520cc85800800800cf700d628804808001252b47388072080059317786c804e0800b033e8ce8805801abf8008c084f7dd0000a080d60800527043fd48120080062f5e21d4801208002410800371013fb1000208053230008b4800c085f53100025c806a2932e0002c080132d001bc8809608086d100020c801e03b2a0002208032d100546c803e8a39a00030080017508002830473010024080050366c868801ccade8000aa70c3cc003a521ef80072080169f242ed480e40808f650006b480307185540020253ae4009c0bd0f190000048016083bf800984babf80138518728012c080d289000c1080d85ef060017a08098e3001e7c8342,
  0x3b3a0007e0804f63000a2c801408008a53c0994805e08158690000c080f008073ab010aa0827e080003b08861c802802a60c061a08010af01aba08016cf4b9c002c135944002a080032b05b8888064144240003208011690ce504800408023e3019c7480600800cf70d7244800c08166e100026480320bfac8001cb19720008a03d494000c09f3e40018080013708001a513cbfd00080800b3f02762c801608a738000e14809c00244a3564001808001af1c4894809a10003550118808060aa6640002a453bac003044afb4087007e0e40018073ddc000808005a70030ac803004039c002e080032b007890804a083651d0000c4805e2f84a0002008007bb010060807608034450087e4802402649c00140ec7ec003c0ac394000608000713df840801208063d90002b480120800449005e88802a080260b00074c806a034050001e8e746c000c,
  0x8d069f000068808808016692402b8801a0a40b401780800185013ac4800808ef64001608000df08be4882fc08000bf02ffb0803a04632c00ce06944000069421dc005e08002ab7026d8800c08002e3033ea080d20805363002b5c806608043a90003f0801e2251ec0044080010700d80480304720c4003c044ce4000a08004fd2bc2c080e60800e9b0296fc80baad578000f053116003c008113e30018a080e40eeb080240080a65d0031b8801e08010f1066374801608000c708001c901905100440800287033788803633c16400ac0803c0101896c8042080004908000b39308a100300b9c4000cc08017cb0028988006080d8e9006ce4800c08001d3009f24801e08000a708000d3044fe900080801a931694d8801608002ef05823c806c08001df08006cd00a7ad00682147140046050538005a09dcc4500000c800c6ae414000808007b52efe4c803a02a82800662877cc001408009d90b1a4c80dc08001390c05c4801e,
  0x4c9900028233040000201c5bc000630539001600818ed5000e708012080038b0a8d2c801457704c006c180cdc00422fc348003c31db1000060463840064c96b3400020c6d88007e05794c00100800acf0275f48026230bd000fc080299b05dc6880f4080005903267080060810a6f00035480080802309002174807e080033d00cf88800a0806ee90009e4802a6ea4b0005c11fcf8001e080adf90084c480120293d80028a861c8014c0747d000760800133cb361c8086297878004008003b30d17a880aa481cac000608041bf001a98803a0804be5000ad482ba08061c90082f08310a5e7f000e40800737004f98801e443a840080080c5a7004bdc80041317fc005608005d100d6d8801223b6040042080a075008510807604404c004e08004630045d8800213befc000a0807663001050807a08145ed0029848012,
  0x8018d1008904801a2a4280002808000a7097e9080081109600052080386500114c819e0219c002b208001d30ea8ac800e6a94c000580800ed10040b0804a0800871dbf10480100817311000a8c80ae10ec000102058e2402422f29e800d6137b8c00c2080137b001348802a0feefc00fc08005bf09754c800a3436c800082d8cc8002a1123c400420800be9003d00803c080116f0019b88024039dc00030098920022e080385300602c81f2199820000c080030157b5e8804008020e3006348802408011ef2916c0802c044ba8000a080fe05000f548014080253d003ca48028080021d080041b02a0fd003c099e7cd00000c804e08031ed01f458803008008bf047ec8802c080096b00425080044c92780020080eab90001188052080188f0b5674815e0610180058100001708000c730883901ce03da1c00f6080f4db000810804a0802ce300119c80580856fd700003c84e008010a500390c800e,
  0x548e8011608243190002bc818609089c700005081a2080260f0104ac80a2089b0ab00007883242e4b2000300800083044580801a30618400100801597100d64802c08080150008cc8018080219500a1fc8046080064902de58802a09f33c00620807d3901880080062d1e2c0042080317f013cf08094080083300337880020803cc70009048024080478700d5ac80122598b8001603ebd400aa080013d12fae8805ad4a38c0082131820009e08003f5014c0c809a0cbd3000380800cb51c3c408360080025f06250084f808000b303bb10802208ee7570000248024080035f14994c802c1a3b5400280962340036080044340ebd0800c7e6c180018085f371000228801408180a30001008016088fea90000b48036080100f0120d88036081e7e100138c8018054d1400061cb84000142765f800160805bf10026ac806c022644007a0805413013e20801cb4f8b80020079bf8003a,
  0x800161238ae880180801a4d0008b8801e0801d4b0bfde4802c0801ab10ee63c8070080006b03c65482940800a3102117480442078d4004808004e10490fc8018ceeb3400040281dc00569b3e600010080001f25b480804432fa8800de0b584c0028080602f00120c80020441e800b40801c7300ce80803a0800059913aac801803c09c0008028a0c006aa86c48003801cce8047e0800067062f7c809c08024af000bf4804e08000e50157c8805a16518c00480825a4500029480680800a8b501b3c808a08581630000b0813c0800287043cf8802c18be40005a0800f07076b348052080056514ede8816208148d50000fc810a08152050003108028022bc0001a08064a30011448048083e5750000bc80120800259009a88800a0800c6100dc14805c061c540094080029542c8f48018080137b00168c8014080130701d93c801808003df126ba4800c0801dd7009fc4815408005e70208148096b862300084,
  0x80011b0279f080600802b9701359080120b76540044081456f002b34801c100000b0800065894a750056080abc1002b0080540802f81002f68809c084196300022080300800b110136c080460d272c01020805dad0004b080a203e124008c2b8bb4026a3e2100010208140d10000bc806a081a25d000288804e58f68c00420318d8005c0806011015b30803408000fb03c3d880427dd5dc002002a314002a01f85000425b9db4006607648000220800c9d00b154801a1000017702bc880eeac2b04002c080491f0028fc810208002e34f6af0810282bac400be08000f108007d30126f10006080947b0004bc800e0805f33008938800494d0a000300a2e400036b9589c008a0800269089ac08020080023300b5008058080071300e430800806d9c0001e7ae61c00ac0807d5900edb4809c08136b10025d4849208001f7093c3080e612cf5c001008b60ed000054801a080028d0324108064,
  0x8029e3000aa4805608002e71c3f40806c0219c8052e081a2af00082482680800b2301be7c80360833eab00009080625fc534003a843528001408036ad069cd080700b7450006232d37c002a0869b990000f8805a080198102ea24806a09f9f00006080058f00df2c805444678400242425bc008a08639a3000060806e0801051009974801c01dd6c004a08001eb5d8d58c0420405c40034acf614003c080118d0106d480f208e644f000010810201db54008e2e04d000080800445004e4080581763d0000e08af9630000348022081aeb50003908078080025f0171c0802c02cc480082080275504bb34815c0800151936174810e0199b002ba080079d041774801e080143b01e9a0802208025f700432c807410936c00ba08003710089c0802402465800948f0d3000920c058c00a0080096b075174802608001a300a8e080469223d402120803ed7000f108010,
  0x80017b027ccc80622cb3300028a1d300000c08000d3080023b0272b9005408003cb51d8c080365da89c00b4080033d00b01c801e08000df4b5d3080320801b730603f480844d17dc0022782e8002700a00e0019409ffc8006c28d2a000960807e67007f1c80168fb548000208a0c4029a0801e2f01dfb0809408010e70015a88188080017fb51af880040801345045390802c0b41a80004bf5ad00030b58ab00080b043d0001856c920005a085e33300004c8076080009d01af4080b62510b4020e0803ec900085880965f8f440066080078d003fc0813a0801ac906d4448090b5a5e4005e0ad3d00102032154017c0802d3b0006a480a008007d305c904804e08002590684a880180800815002fb880440800a7501dce0801e09cd8b7000014802ab4ab5000520816cc001408011470061b4806a08000f10d8f90808a081180d001254801a048c0800be,
  0x800065080017b154c21003c0803d1900b4a8804208014e704ff5c804403cf94007608000c103efd08008080ac4500022080280891a6b0000308018271c2000320800463080050300b3b5001e638140013607af04031e109668030e080119b1cffc4804e0806c97010d60810201c7bc002e0cd800003c08006a14fe8e880800807d330008a8803a0816a0b0004ec800c37ce6c00026f64e800100800ac11da768803204d83c0030080cb03000874802a08000bf0341c080781ddc100076082b7510006b4801a080204704057080d808000f10a1900804608001e701647c805408006d90446ac804408108b300457c802a080110b000d10829e080ea8500668480780810e47000864801e080166f1281488036052c5c000e0800f43015800804808c890012608008f505e17480ae023b580304023940000e7fe82c00040801ae300450c80082f29ac0064080017f00bd24819a0803b1100ac3080540806fbf000238806a,
  0x8000972d9ee880540803a63002af0801ecbf3c40056080009d0aa2a8800408010850013e08018080363b0155d080741aaed80024da7c80003648e51c00ba082b8dd000be080dc080017b1190b8804e849abc001e0803a15045210801408b78c50000588028387d98009008070f901108880d8080004307957880e6080614b0005ec809c080046900438480a01ed19401d608280d300062880126df334000a0804fd90022e0808a0880f2300012c808c6a0b1c00340804799000d7480420549a80254039e2002040e8d78005251d9bc001208002a520cd3080180800b231e37e0806e0b1704006402b74c005408000bf080028304479d000e080078b44bc78808e0800fd30b39dc80540805740042080010f08002cf00e2b1005a72816c009c080576d03285c803e0804b77000da8801c2078d0000c080356f00e0588020080fe1d000188803a11580c001a214bd0005e080008302183480ba,
  0x44cde400320c2440018008465590000408246c21f8c007c080007163c47481be6aaa40007008021f1000a20801e180594001408233dd0005a4802e1252e000386b87f000100801619130dd0803c08002ef0067988018041838001208019b50ad34c80f608008c300280880360813c3900042c8138080307100089480cc0800eef003d8c800208014cb074fe080480802cef00f9d0802eb72634000608083cb000468805608115b1000334808e080025906dc2080120800935d385c4800e0806f530015a0805401f7a800060f9fd4009408015410134f480da080105119cb70817e0800aed79d37c80c879f7cc008a0f50f000840801471006bc8801e0805c7700359c8016080e6290054c08038080832d002d50803453f028000202bf5400f008907af00002c80060801bd70bef7880b40bb3f00234080003d080006109318901da298e74009c08000df080010d03565500760800481039690800c080068534a1188060,
  0xf800c04960800a7f08c0b8801a0800859019ab48018080017b018fdc800404fcbc00060800c95138d8080140859de300015880640800125080030503bcd100440a7e58005289b5e4000603e058006e08442e50002bc809608085ff00433080463bfe5c01b815aaa40040080443b031d7c817063fd24002a301660007c1a35980020219f58001c08000b3020730802a0340440086080015b080055700c4d1400a080263f0007d48008094682d00001c80060ca1e00028080007f075db080f0080087100bf708038080018d32bc0080a0080c1c30008408300080122304764080d80800e09474ab080748718580024080001f08002950b5d61402845d710004e3358d4005a08403a50000c080ae10a28c0032912c800030080096b59ace0800c080f6890003c88012324b8c01b06015640114080903b000d3c8150080009701b28c80f40ae77400900802d7100186c801208006a396e9708036,
  0xc394800140b7b00002e080080532a924802c08043330013f4801004716c000e080c3b5006f508022082f665000414800e08005e7018730803c0275c800700805fc500b088804a11aa6404200807a0500088c82a42fb6740026080187700a150804c9aa868006c3b5c80005a08017270033e480600801fff00e81480240800821cffd5c80b00800653008624801e279278005208001850146dc80ec08000df23bb7c80360800b51006ac0802e08037ab0213fc8038080009502e49c8028081ecc70000cc80080800c7301613c801008005156959048038081862500025c806a70143001228a0ebc00520801319066a9880800d761801ba0800db7010f8c82a827e6b4001c081198d0013ec801e1e825000900800161110d9080a86110a00122080132d127fac801602c370001408004c70043e8804c08006555dfcf0805a07e84c000876141c0006b4a1600046181cec0038,
  0x85c3170001f0800402e788001e080008b1417ec800c1092fc00120802a7304b6f080260807d8f005b54806c08015c503f44c806620000050800061bc8d61008e0208a4005c0800f47015f8c80100272f40066080024b0c3ae0803c027ca80380123028043c080051b3d56f0800238d3a400460805e27001ce08018080f6cb005a30802a080016702fdb4805005943400120af2aad00000880107a8218003801ca980040087142f000048805404ab2000145ec70800480800359005ac8801208cd6e7000044800a18735000aa0802ff9000ac4800408090af0026f4805c01b2540010080137b01944c800e080199301a6e080a60805b0f0004ec801208004eb0030f0800208007d300bbe4800c080426100d27c82a008001df029294822e7ac548013e04b58c016c3d9044004a0800ec30589908034080036d04882880ded485cc003e3f13100004b885e8005408003979fa140800c,
  0x581e000105b0e00003e08295d30000a480280809bcf005664809826971c001e08002e300e33881d4080009d0417a08538044730009c4135c8002405f370002008028bb0028d0800c17a508001e30899c003c04c4e400047a348400020920680072080101f10213c8088080083f0c4554806c080c6b900023480320255680028c16fc801380805d19002c88800844433800704d2038008c08023b10055a08004080451300814880441807d0000608027c104a8fc80241ff7b400d60803d6f007d1080241a9d780014033560002e08077f9001734803264c760006c0806ebd0024e880665b1ef400486addf400b2080015b02dd98869808000a75cc438800c066580004e0e416c001e08043250100288052120ffc0104020d6400a20800f17003d78800c0812b11000520806410000170800049491509006c27f0000038,
  0x800a613abcd4807041c25c001208009851646a08030080041925cec0802a0800209024a44c0ba6b155800360800175bf7a44803c0c33e400080802eb10028648004b09f7c00420823e91000168805c080067f00434080121a629c00300801871038f8c81a808028030053c480f813a18c00b20815e03000948803205d964061808044d70006dc809a080d9f7000750803e0e534c0046080a3db0006d88038314bd8000a03186c0014030c140012080abfb00ac88800615d9b4002e08000fb080010f00f4b1001808003fd00b460809c08003ad005b68803041689800ce0805cc9000764823e155af000181e54000026035ffc0012084e169000350800c08019c7003368803643990c003c52b9dc00100802b7b006144807202151000422fb23c001e04eed0002602a28400340800f53017f34802c08035e7046fe480123ddaa0004808001c90231108078,
  0x807bb3000f18803808006bb002f08806c054f80001ea9ec040048080075101686480b4080164f012944801c0812fb3000f5480320800a570483b080420693dc00420322a800faa1cf340018080a7e30002dc808c08077b300235c805403ba5c000c0800ae700530c8016080070907518080061d9cf400362fabb8015c9510f001d0552370001805338005fa2254c4000a0869d5d000048802c0d5fe0002a080015b0293a4802e0800f17001b308014089a53b000028802a0800cbb00f1dc8006080045508006f7003a1900040800c5b009d208078115d70001e0813735002acc801e3f11e800143992500034082107100037880060de8dc004a038fa800240800d13356b008064080002f23a8e880360802ce300ccfc807408013f300a03c82e208011a100376083f61410c40286cf4c38002c0d1ed0001c0800be13965e88014a76ed00054080188f01e6c88012,
  0x80239504349080040a73b8007e08000650645b4803e996ef000701991d0005608001070b4d8480360824cc1000608800403a770003285331c000608069a3013640803c080085903402880120802e0d00ea1480841c0bf4004e0213800030080017500a820822e0800fa100a8c4805a0f5990007808011152760e080700800be9177b40813a04021c00b4080a640006080160f0ed9b8805e0800b7b3ba03c8060080efc50006548036082f1f10001b0806c083fe410002888030080004f05467881d41f89f000905fc190019808000830b9dc080320c3064003c080ecf5003ee4800c029c24002808211a5000f24835a01cea8000e08005e76bf95c801008001c12a957c802009aa5c000a080e3ff000af880da1bc8e4000a03ce10010e080183b0f3cb480f2080188502cd10804c3727c8007a3b2c3400f0080bb2d000154801e14c0f80012080031d02a794802e,
  0x804f63006f18802008006d300ad18801215ddbc00180c8174006a24c2a000180808ec70002708092077eac00de1089b0056a080109103b26c818a08062170002b8805608016db0409cc804208ec2a500003880461f9e84001e080119b25d0708042d99c5c000e080da230002f0804c080338306cd68807801f8d80014192da0000a0800013080007f1310dd00989b7f14005a32e1d8007e2ed14c016eb892d0000408a7b31000018802407a880001809a4d0000e0b4cdc0046126dc800f2080023307aa7c8046080003b085398801a080ba0700689c800408201230000cc80065414100066c467dc021808001bb00b17482aa080172729b620803c08009599acf6880ae080010f82d8d4802c4b237400180800805007a5c80340c159c00060800883008610803608015bb065cf4801219d1c003360773dc0050080055700c9348028141b64001a,
  0x578d1c005e0259c800d201b75c000208004d50228d0801c0801b65001008800e0801f9900590c82880829b87000064869c02c11c002808026d50da424800c03a6d400500803fad0005bc800608000470800089114401003c0803be105cfa8801809672800404c078800206001a800640af4100018032a600038080189d00ec90801e1b4c84000408018fd093da4800e1000043a55290803608010af12701c801c08669eb00003c800c08071e10034d48030080359b0319d4800801b44c009a080bb690003f080300816f690000f080c002a090001a0253fc040c08029c300c48c80120804cf3000f60861e09e724000c080062f3b013c80260800ceb02a880801808002f9054670802808001c9009f00805c148eb8000401a4c0000e081be8f0008bc800c08068d7017c84801002f01c003c0807f1500936c800e747628002e05b2fc00140bd3440004080076d073c5c8042,
  0x584580002081a4c10001348006b0c8580028353808005c0267a000660801b4f159e6c80420ed5b0051a16941c02180801d7d02c52480d0432fe4000604e00000804dc300002842339000080e9020000a07dd0c0002084dda10001d8800c0800059041a708090080801d0113b0805a08000d3035e7c8004532efc001a0803e0500aca08028080157f0036f0806808012b502d34080103a67a0002a2a5364002c025f54006a08000bf12eb20802608013d500112483720578500280dba290019a1766b400660bd070000a03b7240012080013908002690d4aa9005401c7700018080398b02b32080785e4e5000c005ebf00084080534500f8888024082126b0002a0800c01b2880032d35a0400280801849150c0c80360902e2700004880365e8ccc0014aebf0c00061bd918002408016150089808036,
  0xd1c54c00d8081e3550005b480b2080017f00a710812c0802c0f0267488176100003b3587b4858808008271a2ef48040080045d005a0c8020080747b0009f4801c0800a810b9dcc8038080735b0004b480060a189ad000008806c080683f000c50805264554c0006080a931001860800c07f248001e051b340026080006706a900805809c5d0003c08010a5002448806608001b700a5b480200d9084003a08799df000078804e080001708000fba61a0d001a1040f8004c35ba10004408a11a900008881ec08021c7005230814e0459cc00240801ecb00099c80181b3fe401220801fbb005e18809a5c0d6c03b6028dd80042080132d001cf4809c255fbc003c0807aa5010e14800a04da30006e1b93ec0034ccf68401041c2f5c000a0825b0100045080920c24a4000402694c00260a6018004008004c1141528804208000b30e1384805c085654300016c804c54687c0156,
  0x801a2f00182c80360d39300156252c940096080041908007c90058290064080421f000990800e448c6400a2080826f00ff50803c0800d031138e8800a0224ac0084080a2f7002c94812813d1c40130970a940042080bfd50062b8802a8d29940012080041b03a290801e0807a5f00197480960803f670017b8805c080017b078d70803c596ca8003c08001bb3495e0800a0822b2b00047480b608006b90e13a0804c7247e8008c1558700124080042504e228822e07035c027c190254002608019ed0008f8800c080037108007db00499100460804b6d01542c806ed9f8f8026a231f5c00fa080075718b40080b00801541005060804c080b6b30003d880500c7f7800dc08001bb146a30800e08033a300056c8016080142f060f1880145c60c0003c04d3c8001c4ab350003823e760001c3265980030328bd8005a0800ffb143fac801e080e3c90001688014b371d00036,
  0x814e8b0014b4803c02777c0070603f84001e080003d0489d8816e01e33c0038084a4c006003d6e4014486cd5c00d002bca40050080024b00a73c80120801ad70534d08064049188000c06861002000801ec50ddd50815c08161b3000688833c080040f01162080040800f171e90a8801e037b3c0014d7a6d4000608aa62300002880280800577017958800cb240400024512a78003c0a0b00001e340a64004a08002cf0056b0800a1126ec00088e414400220807d390088f8803201fce4000a080071f009db0806e265dfc002e080860f000f7880fc080b1e50068a082300800a93011a408016021744000604f6c8006e67c564013608000e301a04080e04d2280003a0c999c0006080017b114c00803608863cf00006c804e080013d0ebde881040dedf0019c0800f4d2940d880b4080042d0063f0800c122ad8000e,
  0x801c2708ffc0800c08001e708002090453e9001008063410012d8803608003d1005124803e08264050001608010080006d022380800e83744c002208001dfab2760805a0802f8100aecc803e08004bd0e03308058087c3a90000c0806644a0fc000e0800b65005a088004b02830000208001cdacc5ec800a2241d8000c116d6000121cbaec00e602693000280800b93001860802a080486d00983480441c74c4001c16278c001ea38b10005606d3cc00460e6dd80054080016700e4f080200809cfd001310800408002b3005c88800606cd2c004a080154900849880100805dc7000528804a0274dc00fa14fd60019a080094f010ab480642b083c0038295dec0052040d10017a0800c4100eed482b43bed840058080019108001f7010b6d00b40800f43005f6480c608001c967d370801a080064901a32c80c63bd1d0001c08002090800265078ca90026080071f00a8ec80181569ac0030,
  0x1000011353a90805059e250001c0b53f8001808028210007c8802408001250b40c0806e03084400100805cdd0021b482900800a9303558481980802acd005b94805a29d6400100080402b0024c0806e65f58400360800c251d6918809a0aafe4d00000c80200858fff00028481084c724c000408007e116223480420ca518002044d6080154080432701f680803008038b7000a20800c08001df007b48802c080099b00287083ee080ff0d0014648012080283d0ac0508038425b40004c0808f23006a68809821c548032808002410279488030210b58003c5a147000323f5524000a082f0ff0001f8803808005990045c88028284b38004408003ad0170308064080022d0099188008080220301a3d8804e1489fc00340806df7001af480e408008db01770c80025d4fa8004008000c708005d1022b1900bc0301f0014ac6cca4043e0801e0b001a2080161e9aec03200819cc3001acc805a,
  0x8002b30064c8803e0801933001b4c803a080138b007968801408001df270920800a0800685019b5480120806191006df882fa6f9a8c00021ea5b00012080004308000670690150054080431f0015bc8268075b340084033f6c000603a80003ce08835c300007c805a18c110000c0802fe700afa8803c1025600018080076d0101b080480824677000e60801c080015d044928800c0801a210447f080bc04f9b800780800acf001e68804c080008908001750c0e7100240800115b8d6e880720807d8d004104809c0c82bc01560800df310aa00817c080015b012ba880240857b27000040803c260a0800a208000e90231048034341e8c00200800b8d00313c807cd7c004000c080bcd100083480fc0ba264009c02f0f4048e8e25000042080159b00710c801e122140000a2800003cb0bec800e080079d033df0801e08047a50068fc800a08030230006c0805a07c2e4004404f174000c080247d0f310c802e,
  0x8002ef7f13f48026080067f46f7e080780803b7b049c1084204e9b30000a1c518c00121ccf6800480807ef1011568809e08f73400280800b235b592480f203710800100803b0300f528801408000ad03a7508094291f78005a0800b15148bcc806803ee0c0030d7e36c008e09c4a3b000018808cc8bf7000240813927001eb8831c08002573e1bd082b808023d50ec400801e08000b50340bc800208016750273408034193a28001402da90009a080e01700711c800e080672700cfa0802808360770005d08078090120008008001e77b70a0800c428fa8001211bbc40004025c8c00b00801a1121d3c4805402ac5c00c40805d0b01da24803c087057300003c801808001b7072fcc805008008f90018ac806c080154103185c82580801e01002c2c80f608045ef0064d080f00bdaf0011808006530c630080180804207000450800618201c0048026b74000e60ed680010,
  0x1b2d0002a08134470000cc806e0800dc752390080c60810f1b00022c8016112db80012aaefbc007e4f93f8000c12e0d0004e0800e271dfba48090080050307905c82727271500138154f00001608066eb0009fc801e0216480030083d2d700052880aa7310540048080a7fb00412480be036648001e08005510042848008155fcc0076080139f079260807205dc84002003187c00100800565006e6480324472f80048aeb45800462dfaec01d6080092f179d108292605f04003008012af2b9704804a0805e27005e28800ca74d0000400801fd3004080800c08001d301d4488032100003b7e55f480b8080096b014d24800e080bed90027e880362e86f400420250280048080657100101880463fe88c0072080004706c588800e08024d9003fbc80a008019790065c484280804fcf005c8c80240eadc400282204f400020e3440000a,
  0x80a83b00b41080700801da50067508024039468001e08004273a3c5c803c0812f400da0803bb90006a0800c08085eb00147880180800d3f00ca7881a8cfa6c800720802b13015fe4800c080023b0089ac8050027f94002e0b649000200800515003790800cc3e0f8007e035b4c002208007bbbdc31880260802a4f0005cc80068c25e000160801cf3003624813e08042c501189880d8483c1801320800137082884803c080510d00210c800208008330aaf38803435f040000e080312d01988c80d608002e708003a10053b9005c080031d024340806008033eb007580801208003d107cfcc820a02a3c80300070da8007c08cf2e30000308096d0f86c0030083097d0008ac802a0804a03000f308008d3c8e0003a080ffa7000444801a176078003c08113270028c083960805dd30021a48012082bd47000230800c05ff0800587826e800b4080002b080005907b0c100300a1be0000608064750112148012,
  0x800757a8c054802a08002e3012bd0801a0800a2100a99c8052043cc8002614ea2400a20b0ee8003408001070a4640805408001c10133c880fc0682e0001201e0fc000608061570037b0801283535c004889cba4001e0800119080013311d4810038080c8f900037080160800fef0070ec8060080179b00329480020843d9f0000a08054081881b000368806a0800283009e3482d008118fd00102c817401c8fc011608836ff000050800a08001d30800509018b65001208005150441a880ec0264200036614f240160088644000c08003b308003f500c5dd009c080098f2e1b7480562ff70800060807e7d0017d4812619d9e000460800257007d9480a4033b2c000608016c3006080801c08044fb008988802ab7be7400e461fd1c00a808005170094d4807a08d8c5f000068806601db7c000a44d19800080814719001a48802a640b44006c0808ec70012c482f49106c400d60d357802e4,
  0x4f7c3400620a211800b80800abd97fbd880e40800035449b2082060800511099ca4803c039c1c0606080007f07d41080343f30d800120aab2c008a08001e704c890809803a480004001dd00000808001d300a4f080120f691400540800f4d03df24809421ecac000208006496ce9a8801008afb41000078801e08001cf2158a4800e080033708003b90095810040064800001e05afe400060800d1f004c9880540802c09090bd0808620ec54000a3665d00008085a99b0000a0807c080ef710065588062080079d2c2904803a08000490db33080081739e000520ab144009008012b91c052480064a5a10009e0801c2700100c84f20803b530017b0828808047dd0003e08042056f8c000c0801ff3106f1c80340a9e9c00da0867529000208800c08e73000700803fe903d83080360c9f0c001a0891d0001008000350800097b9b951003c08027ef0b67d8800c08003ad104a60801e,
  0x5814f00002022f5401200800115081dcc83004c41a40004073404004a0800cf10ca870803411875800f2059c7404080804eaf02b564800a08003fbab4b00807e08c772100003c803674e24800540800061db4350802c080220f005f1880940821137001590800843fae0000c08006fd1f01f8801e0802aeb00215c802208005571bc5e8806808000a70333588022ab7ddc00080820fbd0001cc803a080049d04011080608588d0004e0801d1b017fdc814a080135d1ce540800c080151f001e4881040234a000d008115b1000180803208018c100546480a2046c1802d0081397b001348836c0b5220000a08021c1003e1c800201b83800166e331c001a0806d930003e8805e0804b590003e48036080254b0015c0801403a9e80024329710002808021c700270080621e27d4005810011c005a076098000c2af0c0009c88072800fea9738c0058,
  0x8062d5020058801850b188002402625000b62451dc046c08016cf06e73c801257a0380012081e8bd000924803c029acc0012080010d0490c880e63e145400520800d3d01b0a8804e080bafd00141c805401c59c0012020fd0006208645310000a4802e03a83000f6080a1c50008348258080007108002d711cb1500020826111000310801c30ec880030269ad80032080052f016acc800c0801433009b8c803c1237ac00040800959001b24801808033eb070c2c807e0801c27000db080aa0800653028c64804e080be8d0002c08084126928004208018b31d7d9c808a0802069000920807e0813d9b0002ec847e081fc490000a880380803dab014fc880facb60c4000e08187c90001d8802806d9c80050080048b01b218802808b1b8000e0cd74b7000004806408026050098f48086028198003a0809743000ce48026080546d009fc8806408008e122c6b0802a080c6130001a4804408017330ca0048022,
  0x72f95c00b408003a10270ec801e08dd8800dc0839bad0000f080540805387020388813e09e1540044080e6f3000244800c4830a4000c0cf574000a02eda0000e080c7ff0043348024038c6c004c0621240126080018d0582d8817608077410012f480c002e78400ac29607c01740817fa500044482f40387fc004a08000f103e9f080640e1d3800120817fdd00018c80140808fb70022dc801c08000c708000d30374c500267b2e7800061d5fe400962132e0001e0800fb500ecfc8018a1980400240849abf0000d4806a08001dfa25b98802a080924700078c82960833a570000e881da01bb54003c082b69f00005c80060803145009020802808003fd22af708056080bc9900a58c803a0b2bf0002a9c228c001409ac7c00a0080110b32abf4804a080024b1364208004080f4250002e8803e0801ebb03b2f48016080401b000750802a0800c7331d22c80a4a4ddac0016,
  0x2800005bc6274c06228da080052084bea50001a4814c08020ef000704803c1f450c0028080349103b604806e614d980024080319f001c40802a088ff0f0000648030215e3c0222b26e080504200cc0016808267bb0000b0802a0801e950176ec8018525bbc002417929c007c0fed54003608008db4abec0802a080103d0061bc804e080015b036ed08018082c293000060804208011810d6a64800c3332f40096076f98003c2cdc60001808008cb1bd650801e12a91400380844cb70004c4806601bdd8001e7118d401c00800eb900378c80aa6a2ea80066674dec01481c54440224c53c1401922315e0001808127d30003508046080035f029e2c80420cdaa0013e09cb9d300000c81280800ac101706c802296f210000608193a5000324803c6c4fec0038080017b03bf9c8016508cb00012080011b359db480020806809002cf8804e,
  0x800251cb9ec0806047ae80001e050a9400b424a2940006067f30005e0802eb700066c802c080796700061c806c024acc01de0ad6e802f429f64000383bddf0006c0801529030f38807208011d1004cac8088080006502cb2c80741a956c0004035e5c00980800e2112cc44800c59e934001c266ed400680456bc0006029d38004608110d700021c80c80662ec002802ea7c006c08016db0050c481580809f61001a0c816608002a1080050900e71900140800313063790801e08001b715e7bc8016082d3010004988056080121d010714801612435000300800329080046301395100740b27527000008842008018f50077d882ec02a570006e0800b5d7fd3a4803c03913c002259269800e4302eb0000c6e27b800069ca56c00243fd83c000e0801c2b00e0a88034099de00014080064d01911880040800eed012ff0803c080b6570049688006,
  0xc41100006080153d204b9480020800af303c1a080960801a0309182c802e894ac80042080b855000d148056080068300b2e8802808001cd0125e880800803d210353f8808408016f727ba5080ee08011e700702c80d201c1d004ca0801145045f34803008005cf008344802a1f401800b801a178003c082d17500012081e2184ebc00967fd230001c0529c80048080fbf3000348801e06903c0008080def1001bf4802e02fe8000300d6aa0004e05bc5c0020080352d000634801c1bd6a400800f677c007c0802ce3043cbc801a2d30e0063008022bd03d48080b20802ccb00189c800e0800bdd03e90080060809a6100026c80580984cfd000024802a01a1300048080046908c7608048080425b02cdf0805614cddc000a08000c7057f3080906e5d100018019bc000f6770ba4003039e7cc004e4c9b1801200d75f8001e07fb54000e,
  0x8004ff004cc8805408218ab0002a0805a3ac1dc007a5ed698001c0efa0000721f167c002498cf1c003608047390018a88026025ef402280800c5f360eb4809c0800e091527ec82c80800a2101325480d201f4a0000e45efa4007c29e05c003c08001c901149c8038080b4e50025f480120815fa70028c0800c0805c7501a558809a0b888402a208020e304931081360802ea5007b9c801440533400601c5cc4003c080020901a7648022033c600006d96554001a08a30d5000020802e01faf40030306cb400d205700000de080035902dce48122132400022614a6540026bcd0f8004208004270dff54821c08030d105fe84824402f0ac0012080032b0e9a008026080028d1c83ec80580f7f5c000e08032e90006c88010082f35d000318801e5bb174012ca6ea5c000e08002a1006d4880120800ffd3fec24800c08000471359f48016,
  0x8007450037bc80bc09c59c003a0800a75026700814408006a15744b8804408206830001d0808203ca5c001a0a364800040803e05032a90800237f5a4000608010b10024e080360d1b0400b20801ae3027b70804e0800dab00e0c480260800f0b00164880cc08001a5064d50822203751c001608004cd0079e0825a0a5ddc000c080d77b00374c801c0233f400780bdf54002a07bf78003008064f7000948800208092bf00fe3c80f00808af100496484d40f878c000a0800503012a98800c084483f0001808006080134500dddc80325125f00084080008308000dfc8b3d9000a0800a6f2a752480120801319004c50803608fcac000c08003cbbb6b6c802c08038c900336480880aaebc002c086a48f00021480640808a490064d4806005ca24001e08013f9018cd881046e6d400168080147100515080dc08004692a9c1881e808010af56bd18800a083e8c7000354805c023b3c00060801231015ef08004,
  0x80179504fbc88054afa920005808002cf006a5080020b504c004208018fd02c128805a01dccc0016081d789000c18800c080100f015b708024080e27500025880aa01c1ec013804c634018c08002ef080033500556d002a63cab8006408000ef0fdc50802c30d9e800a60f7fbc001808545ad0001ec81b2471068002ec7d2bc04a6086197b0000b0800a03a3d40036080035f01cb3080020803a67000e9c802805d1ec0012393588003c351c60005a080184d00678c80ea0278b8002aafe1ec004a08003371467d0804208c98c00420805db9003ae88048437258001e2f555c0024090866d00001c800a08002f9bae7c0802a02ca240018655dac019408010f10010b4806002d10c004e02fb18000a080de29001ee480440800101060ff4808e080017f00e2808246152f9400380804c7f0148ac8052080085f05736082dc08a528001e,
  0x3c2d4000c0803217008534801e01acc0001e051194000c08023f30006ac800a0800199013fc8804240c50c00180990fb7000024800c080038b0f5de480a8080e37d006174801e0800b0301530080200808819000340802408009fd0067e880340800761b8fcb08002080015b02dbec800629e0000018020830003ad204a4001a09a5e8001e2b839400360800e7503c980806408016db0144488408484ea801ee0840b3d00014c800a08048cd035178801a0801d1b100b64801e0206d8003644fd7400660d8b3000fc08000c508001fd034e5900ba08003ad08004a3005cd501ce080022304daf88072091ba2100002c800608b93ab00002880463726fc00841a022c00060805d6d002598800210000c10f4b648040080064d0dfb0c8042080405d010950803c0800277147378800c0801337016f20805c04787801c60802969001bfc827c4b77dc013e080143b064ab880b4252b4000b608055b100187c8006,
  0x8780c7000038801008003a100a998803c08f7c0005088762000345c5698003c0800089080093501cd410090063a200038082ee250000508034351888005c082d65f0000b0800408005ab308628800208019b50012d4800c080019109d384808407d09c0012084f237000040808e4669a4000e08045050118e88370474fa8000604eec400b0080051b2996cc81eca29274018c01fdb400785b936c02a008082810001f4802202b7b8001a08001af0dada4801808163c70000ac80100810b13000384800c08514670001148012080078b084af8802a080161525925480020817d0d0004c080120804e1700cbbc80be814fe00050080574d002c80801008023290115e0802403bb68030608009c7010404801808001fd30f54c802009e33c00120800e5d0235e8802e080017b01ca1c8050080a7d70091948106080067f00753084da08073bd00068481929ceaa8003c08011fb007320804a0809a13000acc803c,
  0x131208004408000710b1a00803408016b50063d880300808bff000198803c08003f10060c0802a1a598c002a01c2a800f20804ce700275c843c2733840024143d3c00180802735099f2480060800067027648803602786400689563cc00160800eb1001a7085244f08080012134a640052080006108002810b5a41000c04cc6800120800b579595d48020080c3d1007c7c801646e6d8002421d770000e0c82183000004800608184c70003988022080c09b00186c8018034af4002cd022d4005803bcf40086108be000420800a6700b7ac80ae036dc00028081b100018080071f0087c080140a2feb3000008803401e4b000200598f0002a01f2940028615a1400060801d71000b40802a0804b0d0019d48012081e86500061880185ad428044c080a18d00380084a25ae93400a80800065080028710f7c5000e0ef1d00034983dd80008,
  0x80003b0491c4800e0809299000268803acb17d4002008425e1000044803c0b132c00060800e1d0889f0804e0813d050011ec801031f62c002c03cc740010080c09100015c801a0828793000118819c0ada30008401d118001a080033b0098bc800a101ee000300818b57000480801408000c1252b18801e15125c00600806f650014fc812cd5cb0c031e080444b000568812008082cf004cb88028081013b002d78827e08013f30045948034040524010208039a103a410800e1cd3cc00242b6bbc0096080080f007f40801008074e1006d2080060808717002454809002451c0060086973900003c80360815be1001e48803808006f13c354880760c32ac0036080006b14430080500801367349f60809c5be3580016080246b0006cc800c08199d500042c80a20b832000360243540038080201d00707c801c0802303016e0c80809374fc00040865abb00009c80080801a93145e348076,
  0x8000438b9dac8002080141b021ef8800408001c9076e008012173994005c091e3bb00004482440379a4008608000654bb5108036139bd4012408002cf0087848134040acc001c0384b40152082e7230000888118710b08004808015410e9ef880020896d2100004c804e080629f005ac8800c04ae60001c273cd8002a080b5c000608032ad000468806815a828002a022cb400240a11bc00180802bf900a694800a1e8ec800c60800427019854806e0512500190b522d0049e08638c3000114809008096c1009744804803627c004409650c002e08000c7080037309a681001a080fe41000244800a0800e2f55d1d8802c08000a708000e528c5e100820db2640050080009d01d3cc80120804c1b031708806ab4feac00ba0803af3001470802c081aadf0000f8807e14743c00062f9bd000900b02d00054080b27b000508810008030a30004c880360654fc000c,
  0x16325800300805b1f02123880a6088483300009c81f20725280030080008916ec48808c0802795003610804603177c007208006cd028b6082cc08008e9226168801e080036d0414ec80280877d8b0001a4806cc28104013808002330404ac811c08241e100079c8078080aa5d0005bc8012062bb8003a08012df0380f4808408015f715a1ac80060437a0000c0358680002176584001e08003130fc538804211986400180800b9900482c802a080084101dcc08090080014b026fe08060c4076000d067d340017429bc0800aa33e80400c408003593c17ac8242080b03f00a64880425d3b3c005a01d44002ce07f32c001e085c647000138801408080c9007cc0807833a330000a0800fd100270c80200805cf90002a4801c03c5f4007a08aace1000070801008002b30800313012571005408013f303d6c8801e68c3dc001808007bb01acdc80200806c590071fc82a608005650147708082,
  0x3ce8800ae0800c6d015714801208029a70067f88002103f3c00460ff2b8000e08096ef0004ac804808015cd0296448004080c8cf001ee4804e1f3f98001a0800b9b001e1c80160f17e80072080173300330c8054080428302d1ec8098080026903cc1c802a29cd88005a08001bb0169ac801c08366e30007bc80aa08007f7003fe8801c08001fd00f150801e049314000c132fcc01081bb22c00f008001b711b5248012081c2a100076880080287f8000a0330cc003008000351117d4805c07fae40034080838f00069c801a08a0aef000070805251e3ac040a080c6eb0001e8805a8c2a1401b40805ced000294805008008cb06a32480d208000b30339c8802209564c007408069c500044c80a0080007196c8dc801208010f1001488800e0801dc5024efc80060815dbd0002c080287737f0004a08002391f9c54800c0802543002ec48004080016f02d75c800c6dea5c001408012c100c13480d2,
  0x972b0028ea6a2b4060c0457cc00460800083080022d16fe91002c133e580012080050915e3ec80582e8b6400120800665022c80801808000a70fc0f0804e080281b0057e480180801b31009b34801408016390b95ac80940800b15a1ba7c80382250ac0082a3fec000324648ac00780809f2f00230c800410df64002608002591c3bf88046d367c4006e06d6f00016080c119003aa480749de29c00360800907018e908204082572300108885fa0800e4b018cc4802842798c00420858600080079ee0003a45d29c004a080099b41dc58805a0842a1f0000ac801c087e4d900006c8006180001313d6a0801a0807edf00744480640804969000eac8042037320003e0800dff0b4d9c8034080026b00a11c80600198fc001434f1fc00540800455024a4c806411571c00960802683004a58803c08000e5080020b0c810100300941a0008408008270021188176088384048a,
  0x2b85000ac051888008601cfb401f08cc63400e419f7f4002a2e30b00020080010170c07080101153b0003e0802a4f000dfc801e0938c800400800065732618801404e2b0006c0237880012692ddc004e0ec3c8007c2c7d20001a080849500b71c80163cff00000c0800fef000df8802010c4d8001c0801c7300bd90814a01ebdc04a408f124000e08011d100ff8880a04bc34800060a7f1c000e6519b000122170e4003c3bedfc0084526d3c00060b3920003a0811953001a1c802408044bf000fcc80aa08d4065000070801c1505e800620800fb504eebc800408010a3002ff48014080465d00880c806c086eafb0000448066da8280006c0805a2f0080a8800a146c6400080807a69009d94801208025930caba0800408b528f00004880140af67000480800bc300aa20806008006fd02062080a8,
  0xca0f4400260809c2b001a3080904799f00028080026903510080f20800e8f02c4bc802e0800a210549c0802608008330ab3dc800a2b1ee0001e0f29640042080015100b46080065af99c00540805c09001ac48026080017508002d703c8610262a5dadc00982eeb6c0184503f94018609c078003206812c020e02f4a80056084a9ff00005c802e0805c0b001590807808000a364a460803c080223903d8d8803e03ab8c005808038e10349a4808c4e35a4011a08007cd2f4b908024c7c8e8001019dc88000e0c337c00c4080022d0072e48206080285d0be9e881481a8f380008106e88000412d050006e04fba4000608005b31c745880880804d6b02095881260800d6929f9048162086b4710001388210080187f04c33880c20281ec0042080008908007450251c1000a024c84000e2f5e7000902496b000d2019bdc0004080007105ae94801a,
  0x4e1bc005a01d5f800060818fdf00009c802c24388c0022a4c010004808015f70015c0805a01afac000632b680003c08037610165a8800e0801a7b0bbc348004080139f00dd948006080d8290001c880f6068d6c0110495ae4026408004c7005c2c81a8080251308f18480fe035c98001c0800fa30c2880800266c98c0012061fa8007c04c1a0001a0804451000c94800ad0b768002a0856b1500018c804284ffc00054258678003008001510541c8801411b570003006f010017e0800b9b02dd5c80f801adac00ba16991000b40801f51000e088022127a34005a08000b308001750368710006096c86b00000c800e170f0800046726c0002a02052c01d608107470001c082e80804f6d0016f08234150a88001c0806a910002d0802a08212290009cc80320805e0d005eb8804608035a107808480200610f4004008017cb27a9a48048,
  0x46b5400a208001c91afdc0801e080036d0087e480441113f40040086f7eb000024803003497400621d9228001c08067c1007fe080180802291024750800604d13c002c11cbcc003a0804897004d58805408070510008d08018080005908003e5060e41001405d718001808027b9075f98800620b30c00520253c800541350f00092064b0400fc749f4400580802717043fbc8248080844700027481480802cdb05d77480c008002d70bed04804a76dc50002a08b6da3000014803c08028610647e48052c616e0002a03dd04001808000df07794c80060d9fb000782b42e0002c080157d007ef88130b1844802ea081a0a500011c8108081c86100127c800a0884089000030805c080199900dcd8804e03391c000c0802ce10075a48006ab41180058020d48003603e75400c0089ef83000054805608006550d9030820a08236ad0007648132082dbe70007488046,
  0x8001bb0549508010080051100a6b0800602d7ec00326b6f00000a0800301671154803208035510713f8800a080a40f0071dc807e175db800200800eb7084ef880640362100038080823300220080b453dfe8001808001610800223019559000c391e70001008076b7000690802c080060d016ac8802e08010af26f37c8030080003b03e19c820c1de25c01c092f3c400140caf1c011a080025108008cb0076290076080114702324481ac0928b4012c03d48401ec0800265029054801658f9c8007e419d0c0006080028189cb80801408011692ef9b880540278f000786c1dc0002e01f08c005403812400060805c47015b10805085cc100082080db73003ef4800808018770045f480300801de10044fc801656acf000200803bcb00467080b23020f40048080010f0f80c48074080546d001694853436b58401745f888c003a08001b70800805009991003c8576e8008a,
  0x80002f08430081701577e0007e08004bd004cac801c08002c567abbc80969a8fc000e408078a10109c8802c15c9e00018a849d0000c080446500e67880640804429000e10802a04ca4c001a14fc9800900800bc30ff3688012601fe4000a0b33d0015c290058005c07954000ae5540a40072080125f00d90080700800053080041909132100980805ced025870809c080150b364f1881860358940376080010f019740803c6b0778001a024f0400a808000b301e37c801608001f7026fe880140da2f000161a712c00140f980c001c0806ae1000fb4801e08001a3051798804e08018710a0d7c804a0802b4b000ba8804816b208004c104cd0004810000350800043125041001e0e1054002013d9fc00040800be90da184803c080326b00135c807e08029030d5528801a082694d0000dc80fadb006002a8080169302f530815c0800fa3006f3880dc0367200428,
  0x3346e801a41076200274080a0db004a88826c08007eb00b36080a03b24a0000e10b8e40042c9a180001c08468230004088020184f480214080b91b0034208006080a42700126c80b408a02f100006c802029764c00462266e0008c08248cf000578802a080524300962c803a0800443581c40801202a75c0042080023308fb0880500800eb1002e5880100816fc70009d8800235619400487c7f440010082e7c90000b481bc08019490524348050080413302722480ae0803469005590826204956c009008075b500048c811a080002b193068820408007ed016ad0800c080eac7004f6880020800f0d3bc62c80120802ce302159080122b6f4c0018b1b63c00360810c870001f0801e8418340024874c1c006418c51c0080080094f01ced48076080fa43002e68812008789fd00004880ea080096b0047dc807a058df001aa22928c007813b80c003401bf9c0012,
  0x8010a50485348324d1bdf40284741694008a22bcd000120800d2b00835c804c0801d95037a1c806e0801a170574888010272ce800260801cc901d0d48060111524000602abc000ac0b6bf80014080310302dc408010080125302a360801a090ff5d00002c80581afde401160800a75a90d30801608034a50007a4801248c2400054d75e1800e00800617007528810e3a65d400240809cd900721480a00803c6b01128c80780420e4005a0804f63000810807808000496b05208050080015b064c00815432c658000608001d30d95e4805c0449cc012a080100f0012c0831806d1d0001e0801ba7094164800213dbd0002e597b940050033004001c0801709089e1480aa0849e110000b8804808005150a0898809026c0a800040800503004d70801ea83bac003608047e101c2d8803c08021c1015e10803e0ba3dc003c08006c500f43c804208001670eab788048,
  0x80e60900092480686d1b1c005a1a2d4800220d4ed40018080149f333264805c0a1a8c0054082a455000184801853968c004608002ef063828801e4f7e5c002401fe6c001abff7b001185b0200003c08001910d678880bc08011d100e35080342912b8001e538ca40006020ee0016208029d5012e3481700b97a4001c4a54ac000eb951f800600801669054088803607facc01960802615010d10830e080fbf3004cb480c60ef7680058080385f005778816a08009ef464e848004096a44003002cbec003e56cf000006be7e54005808067370079bc8098ae793c000c16ac5c003a0801c45000ca880080819283000538809a0806c650003cc819a039290007608005a700909c80d2090d80007282cb9c0056411770000c021f88000c02a7c0001c0800b5100190881040df1800106,
  0x8000f123f048801e7aaac400281b9ce400122fc5f800501eeac8002a08045f50004648004130734001e033ab0001e08baed100006c803208005ad8c651080521e1734004e5e57b00156080016101d84480142dcbfc001808020a10f7d2c803a1ec7f8015c08003ad0041a083a23df6bc03d403ba74004e08005950993f88004cadd3000149a03d8002a27eb840010322044006e08f8e39000028802a0aabc4001c080085d00dfd480800b75b710000048006080011518db808018080026500881080041a31a8000208004555a3794802808011631135a4801808009f7001b3c8002080ff4d0017c0801c0801a89157e1880721b30fc003016632c000208006bb0358c0803c0800fa10177f8808a080055702c0ec806c0800b930ddd64834c08139d50016a482cc0804135006b24809a17089800980804043041098806417cb80002608013d5001544801c,
  0x8016eb0010dc8108051b5c012608006230800647003c9900463a0d1c007a08006d90a6c58803003c688000a1143b4001a08bb6bd00004080220804b65008814802a0800c61026c58809c080010175297082d80805c8700034081d80801e71017610802a551bd4003001ba44002a01ffc8003e05c0a400400e2fbc00a20800ac1219eb8806c18edf0007e0802029000f84803013e1a4003c01df04003e037e2000541795180006083214d0009448040822024002c3718ac002801fa640030080137b1803e48030057f24004202208000621a5724005203160800c20802e1904ef74810808062410016dc833c0800ad900184c842c720aac000a4073a0001e08010bb126f84800609c1327000018803c08000252098e08068c628f000b4080421902658880fc080036d007fd08034053388003c0800ed1686310800c0816cbb0001088050,
  0x98018012c236bf00042077834005a66741800583cd2a8004e0800779005154804806797400200800b11001ea480640800f6b00555c80320376f000581b7b60007e08008ef019c14800202f8a0000c1deec80046080154101f7c4805609d6777000010808408029230d07c880a0d7fd480002080409100103480e80804f75006ad4808a0370e005820801d4b1619dc804808008e109c87c801208001eb5a50888174080092f001f8080183beb900020023f50001808714af000020800408004cd14ab58803c08182c90001208032199e9400d82b915400463af1400006080561700605480141509640036025060006008000c10127a080840800161012b68805a09f88c009c039ee4000c0801a2f0017fc806c086c9e500004c803c0593d400cc2ace14000610e920004808004b1008890810e0800fe95bb9a481b0080266f03b6cc8048,
  0x2f0cc0048b78af4003a046d28003c0d224000369ef88c0078089a451000024800608027170007c8801e0b5dac004241b2a8001a0831b8f0003d4801c08018d1001fd4803c0800f4f2387c4800206e5f0000408125a100013880500824235000b48806a0811ba50001a4811008025e10f0e5c836c08018a7128434800c0800dab003124801e080229d00543880b22b9eb4008408003fd274494803c08054d1032ba48140083c53b00006481022a9800006608021c707a774806c0826f650003c4807e08012470050e0800a0800eb10073a481fe02a27000560b39d4000408001679ce2ec801e08c8197000060801a080050309c7348046027ba0000c081d6f9000588806c05cdf000140802a890301d8802a0801f7b09844c8006044f7800480805387000a7880284e3c480020080047f7408b8803408005a7587d60805a34c58400360801693133c80828a08009f5001e2c80e8080015d06af2c82ba,
  0x3c3bb0000c081d8f9000e08806602f12c0004025dc4000e75ea380034080067906066080320688c40018080726700167c8082a00308001e89f7840006081300009608079570029ac80aa545c800064029a78001e1a4c3c00920800c3105f07881663f2fc4066001a25c00180800ed1001f748014083aad50004cc80120800c0b0050308006080006711ffcc8024a7cfbc008a08212e7000598803408002bd03fa808036076ac400201ae244003a0800dfd0089a080021c0624007812b09c001e09056a1000050803409b20d7000018802a0800e8f0177e4801e080002905cbc8c05408012b900abf08042080060708008bf003115000e08000470e0b308498080260b0449c080120477f4002a0805b87000268800a0800f290aea5c80d29e7f90009cb2ba3800bc0800ce32d0ce0833a043d0400e60801e890066e08006598774002808003d710665c8044,
  0x80026b0076c0808a02789c000a0800c25002d4880480800185012b88801801a95800080b25c8005a08005d524fd6c80760801cf3076278802c08000470800071043b11009a0d62fc03d45456ec00520cacb0000e8f0a7c001808008bf3bf8dc805e064a58003260293c01c85e89ac002402d83c003c080128f005cd4800602aa5800287d089800025b536401d80800c730cd524823403f954000e0802063002e00804208003e50c435480060896b930000d080641f66c8000e080052901539480245e442c000a3d0530000608001011e7404804a09d1b00040042b1000de0800067026bec803e080a1b7007948804608004fd35a36c800808e732b00001481440800347c016e480460801efd08fd78831a01a3cc010e2a6fc8008821bbf80024080017f070080805c42d77801480868f8006e28000052d394480fa080244302e248808c,
  0x678b4003608002cf0531c0804a080625f00fd94802808013433ef28c80484aa354018c0803b230285b4826c47b27400900803ba50007c480b407a8e4017208026c9001f5080360800119080039700cbf500960802ac501c3c880c804b00800b80800d8706ba1881ac0ba68000460801a89000ce4803c4c6ddc004a2785780024035de00018922e50009008010c9001ab08048087ed8100014080e80800815009b10806c080008307f968807aa34834003c047b0c00700860e570000cc806c04ded4003c1cfe540416074230006a7869fc00080821ac700012480842846fc001e08007730177888046080049d2d7434804e047a00007a0843c3f000034800407bec400c223b4800024107d5800060809f3700019c80d2080300d002f4880c61945cc004e08006cd01a86080640c10980174081e1af00099080d851c6000002080094d03c5b4801e,
  0x8002f9080038b019745005208577250002108056081435d000494805a9c23f0004c08293390002b880380800335039418808202ea7c001e08457d900007880180801ab100721881b2080181319252c836a0826579000060800c080058f0bd28880360800e590441b4800e080004336da0080520805a7f0013bc80749a081c00580879dbd00015c800608007db00ce2880ba080036d031d94804e0937413000018809c268170004e0814a290007a480082303d4003c08004b100ed1c803008001fd02624c801608050ef0003c080a4080d1b10004288004d3b15002360804f2500e7dc823a080036d010d9082ac78f4a8036008062d5002098800a761f64002a0802a97022410805a084757f0001ec8032216778000608311c00040805bc900359480260804453006ef88016080202d00975c800e080042d05c8d08004080015103046880300802ab9000708800e546ff4005e03d8f0007a6ce6d40070080380b02d69c801e080016f050100802a,
  0xb679e000240803983011a68808208156a9001974809608004eb357df8803c0802753000c9080140812afd0004a88046081a27300068480720805381006618801e080228706ef7c803e080db430046a0800c05f7b8000c2368d000f609ea9f900001480ae0881680036081a70500016c81aa25332800060803c2900add48012039f3800ac0800ab501392080b608018070041cc804c0e8674002003f764003a0996073000018803e08001b107ac7480221e3c480036080010733e22c809c15477c0018459abc003c027c6c000ea2158003de0e95cc01f2537aa0002286f274007814a2ac000606efa0001478a11800700801f01000828801440e670001033c3f0003608149d50003cc80120801db7022740801803b490001208006fd00bf4c80480312e400380803fe9001964801c08121b10018e4808614a388002a0403ac0240,
  0x7752c80084080103d051f4080704f3aa000f021ab00007e080194900bfc4803c047b2c00382a34ac001e08021af0070a0802808134050002708018115ce000065363f40026882fb800ac08000df021a50800e08052ff00041c803628743800a6080074f014bbc800227170800780806be1000848816c11bf5001444a5488002a08000bf017cdc802c13abf40018052c840010080048b016d7c807e0f6450002c4cde18004c08026ad006360819208073570013448186081106b0001508308,
]

theorem S0 : RSFrame.seg 52065278000000 52065278998376 0x410400000110500114000114100000414410414410114504114000114104051454514015554115504015510110445455015555014514404010415510545440414511150415514111451414541555505551551511455015551451415551455555554515551555555555554551551555555555555555555555555555555551555555555555555455555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065277991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52065278000000 52065279000000 52065278998376 0x410400000110500114000114100000414410414410114504114000114104051454514015554115504015510110445455015555014514404010415510545440414511150415514111451414541555505551551511455015551451415551455555554515551555555555554551551555555555555555555555555555555551555555555555555455555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065278 * 1000000 ≤ n → n < 52065279 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065278000000 52065277991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065278 <= b) (hhi : b < 52065279) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065278 52065279 RSData.cov b hb hlo hhi
