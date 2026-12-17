-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065485
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:22.012727+00:00
-- url     : https://prove2.me/submissions/25112821-704f-4ee0-94cd-dbb60a98304c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065485. Every even n in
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
  0x8016ed279ef480060802a2f046ed880725ba7cc001e08007eb007818801a32be8c01f80800abd1508bc826a08141550003808118069e70002a0801a3f12461480120b19d8001e0800ae700171c80140801aa700088c806a2156a0002002062000300803e33002600803601c6e40052247dd0021823794001660815fc5001fec80e00804e5f00205c8010080b4f700707481280802e3300907c8004040df4010808003e500950480cea59b3001e01ff3d001bc051f98000c0805a5b027f4080900835b4b0000e0800c080005308001610df1d9001c1a9bb0000c3595f800128ce08c0060082d941000084805a082784d000060800e0c1e8c00100800409020d84804208009070781e0801e0800fa133651c801e033f18003008036b9008808802c04fc30001008041f904d4f0803212c19c00ae283850003a23849400181000047638694802609932010000209634,
  0x804ce7001734805a08000490800827038c710072080156b09d95c8050080170f127da48006080010d2475208012087de6700002c811e08005d100dec081dc09787bd00002880520800fb300db8480381cc25c000c1aa20c00540c3be4004c08114f500198c80024ef9c800a60803fe904cbcc80140840f4500005c800408051e3012504802624c2f00012038524005204f8a800a246ce6c00240800059094d34800c084417f00003c8090081219f0001bc814008001c901926480640359ac031a0368c800480349180028819d68000208003c709c6d4800a0802ae3030d5080d81dc160001e06234c002408001b7025aac8006085019d0002d0807808024d900096083e0bfe220004c08003cb03bc88800208002a522f2a480303ad74c0066092c480034080cedd007dd08020082fdc10005b0800a0441e400a4084269d000194800a0813391000180808c06a8f8007c080063d72d9508066,
  0x80a1c500047480080800d553626fc8090084392b00034480f60913d00054080058f02f498802e087c8400420800d8700e0e880120800e2f2844b4800c08384d300035480380800c0b0421e480400804513000774805406468c00c00ede7c012e0a052cd00000882fa08001bb06b6bc840005cafc000e080af6d0021588028020598004408007f700299080480802a9d0118608010080035f05e140801a080024b006ebc807c18ad640006696288002408001f709f24080bcc45db8000c08000ad01a9f0804011ecb0000603339c0018080002f04b1ec80120a7f10001a080107300412480160828adb000a50801403aef8008e0826e010003548042025b1800140804963000d0080040801f3904057880920806079000b8c80460803d7b0013c8815e0801d410c3494818c08001e70199ac829a0800af1003d40813001c3200024081aa290007088018080364f00073880120800b2d12f98480080296e40028,
  0x34bbc0003c081f859000148805a0695d400b206f69000300800397033f90801808003f1113220823408ca6a5000018800201d54c00b40800223213464812608001af777d00807e08010c1556b44850208000f1114c0080064c11240002080224b00109080165944ec00560a5552300000880700804207000e88801212d2240092080005304a710c05844b2c000560800a7500bf5c815a85bde0008008077b900f9e0802e0800fd11750bc804208001b700ab00804208002e74853dc800c085c1fb0001ec8024916254023a877398008cbe38d0000420f928003808006470064b8802aabee4c003408a1ea30000548012163398002c3207a000220805e27003bdc80202c518c013608006ad4c2390805c03887800d008107fb000ac883740acb1000d808012af44570080b415fce80034080b713000330806204737400460801079091aa0804a08764b30000348010,
  0xda35000d27afee4003c136a9c000a01dac0007e02835c004a1e3fb0004c080001d382f98800e2041240030094514006a21e0b8001a0800e710386848298080be8b007cbc807a09141430000508136080872f003ffc805a080148d00c7b0803023f250000c050d48002c045400000608010af1b2b3c8210080bce100016c80480977fc025c5f11d40006080099b002580803e1acf44013208001d3178be08124029ec8003c0800e950023a08008117410000a1bca4400d80815d85001f4480080800cb5001f8480280801d4b01e62480a825c86c007a08eb51700003882b80805aa1000c2881c60829b150001448042049c08003e17c6cc001e080107b03e030800c0221480034041df0001e0810b6100041480320815f8500025080044e5b980084030c0000200800a850038c0806a0807ded00045c802a08019b504daa8802c,
  0x8003fd00b3188028080103d4813c880ce22535c00f6654b500114085d75d00011881ec0801c8b00fef0820a05374c00f4080357b00042c8002080030500fb90808208002773cec04812e048310004608000bf1638e48044230e240016080018d025e30800c027f180096cf57b4003c50142c001809b1c6300000c8072080012508003d10118e100140691a800a6080078b706524807208111df000fd880060660240032034a780034333330000e081934500012481200805e8b01a7a4800608008410e282881300804ded000a3880e41edf200096080065303fa5c80120335100020080298f02a17080220e34fc001e46e690007eb1e2d402d8083873700013480460dd5c800a4081d177000c5081681afc0002a408005fb00c228802c04de60000c037b28004c08083a700de308018060d80008a08688c000808009f7004484801e6df4200018,
  0x8011e7003b1c803c1e4d04000e4e89b000e408006b900a7a884fe08023a7001154803412a3a400c83c6374002a035f00012c0803a870006388120080319f02b048805408cf84d000040802e84dbcc00365bd2f800921e05140028a8017400120801843040320803c394c3800240800ec304b7e0807808001af01fad0801408105670000e8804008acefb000018800601c10400181216d4001e08023510ae9f0800c7d5de800480799380048158e0800144043f0001e53d2cc001c04e36c005c01e40c001c08007db2160fc80660802f83046b00805404144800680800283080046300977900580806d5d0008e8826440ef300060080496d000bd080f008001eb593d308032460f54002426e96400600800fd9000e9c800a01e0f0002c998af8004c080023901d100803607ebdc004e080044901bf78803c0816b7d000180808c,
  0x80017f0152c48080080102b01db3480060814441000ae8806008000c50266a880cc0e938000180e6dd0002a080c133006adc80420806493000c58803a14865c00360801a93058f088002d70a34002e153fd800127f62fc01fe05f95800020824cd70010f48028080273501647c8062083243b000100808408003e5009088800c080e143000560806a04c3bc002a0800d8149630881700804b5902763882fa08921bf0000dc831808002f902b63480120873873000190803608001eb18d114800a0800bb702fd9080300804445007b90803008575230000f0801e187824000830f94c003620804800241284b00046081a747000174806604bd98005c080074f002fc080f60800617023aec818a08003b32cb2c0811081d2e0003a1763f4000204c828001008032e902c358803008002dd005bc880240256e00042082975f0001a480121af4d800ae08003350ae78c8026032f500076,
  0x80005305d3cc80bc08078fb00a64c809a080057708008cb002e5100f608014b11e56dc80c808020c50014e4809a089fa00030517d40000e0814afb0011fc80123cf800001c1000025225768801808007e10068e88044080038f02645080060801cf9002f54803c08d3c7300001c81560b5720002208003f16e8014804e9471000138080e6d5000630808c09db08028e0801931013ce4819208004bd08006410057f90016080065b01518c80a20801645005ef8800808229c1001258812002c49801a408c62e3000050804e0e01a4005e0813b6b0003a880300815b23001338800c15276000480806fcb0012f0801e7fdc4c008c01d05c005a125768005e08020ef02fa0c806608024f70b004080301a5020002408008410725e880180801c73001f98844c14c090000608cd1c004225a6c00016080518f001104805cb8d9b400640800fbb4b663c81200802be700063c80fc112be4001e0832ecf0004e0801e,
  0x8004eb023ff080340808a490025988098080087116bfb8804202f4a4015408023dd000c6c80c613e7800090080154900ada0813214cfc401dc0800c114a8eec81cc08001079cac7480c60800dbd00bfa0818e08085db00341c800c65f3cc001616ac4001020800eed000ffc806e080efe1001a20801242d20400343392640042086c78100003080380213a00006612fc400300824d0d000404802405b804014e080035500a710800e9964b400eec1a0e802f0081ab13000238804609380fb00000c808a080015100ab18803c08000c51b53a080803dbf2000be05b83c021c0854fad00009c807880b884001a1846480022081857d0009cc8050311e0c006008003770640ac80427a7ce0000408019db007e48805a0801aff01ca94810a0800751004010801808000fb08002d70170e10006080586d0167248036082bf4b00078880be0802c870079ec812894636c02e80832f390002848088,
  0xef0480024080118148cbc0808a0f7b8c003a0830083000348803e080616f01a47c805211683805e208c76c000208cc613000070808a08000831e7f9480042bc0bc00180802bbd0134dc801a08006a3596ef080781fc5a0000a46e24c009e0801df9002f90800a080087100564c801408059b10021ec80126213d0001c080799300397880180800335496d888024080008b080040f05d301000e02535400480f765400d208021b5072e90801023523000482c9400006e12025c008a0801aad000b9080721011a4006c0801ba70044cc87f808091c10031ac8148080076d0070bc8008ca559c000408000a702c46c80ba0f1e18001a072014001c08009c70c3d14801e0800647004860804e07f6d4001e18000054f25b8802608246dd00089c8010080326b01026c8056080410b00a870801808002dd006980801c08086750056e880260809c9700116c80220800c07917d188012080134901272c8062,
  0x937a1100003c803e0818271000430801c08003b370c3f8803202402c00de08041ab046d78808e08013ed00200481e80801f91000a548292080187f00f7f882600800b9300f5f880040751e000060801f510007ec803c080139115df44804808000e304c6bc822812ab0c000808045d900904c800a0800685252858803002f2c80068ce4b98003c0801091006d308052082b06d0000fc800e080004324ed10800a080336b07da2480ce0eb400002208086e9000234803e04cf40003008021d7034f608024024e1802a608006b9016cdc815608037490057e080dc096a3c90000188060080014b0f0bb8817008017cb02f04883d8110218000a0800377062a9c80061514e80018130c3800240801a6b06b100800695139c001a08001070143c080d208044bf0003d480040822b2b00006c801a0815cd7000e60802a53c92c003a08004cd007d2880a8bca73800f008009550030d881ce080043f01bb3480081853ec005a,
  0xdcd10007469aca8006c080bab50004f0855094b7b0024e080570500235c800c64be140028b4495c0014022ed4005e0800191028f9880500991e8001c0335d000bc080c1970005c8800c08030fd0048a080280802f75035370809e08008f9202f24801c07da0c001e08003fd0f4aa0805a080026908002ef03ddad000655b42000120a1ac6300000c8044080047f13f3948036080462701265880ba08f9fc50000148004025fa40090080046314a90c81be838b700120085f0f9000130820e08006b9085efc83cc76cdac000c039b1c006208002770069a0805a08004b1005bcc803a080229f01fbd8803805c5b8004c0298b001220801f9d03e1ac800a1c9b48001e080594500c2c480c8039904000c27fc4c008a0800c25016c608046080011b483f3c8068080082100ed2c80285dc84c000e759d180010080786100055880080802033002c08806a080006709993c8084,
  0x499a4005405cb74006802152c007008011450f6aec8044080138b0010348030081cc97000ba4802208022ed0006d8806008000c7abde4881f80dfa88002608a11eb00004c804c080854f01032c81383215f40014082fa1f00010480c60804291001dc0802208004b1006d2c807a0813c25000128801e28bbfc0006080006d080018d0607c10018ad1b900030042d7000c6080025f13b3d4800ccb8cf4001e0800551379070805a08044bd00856481f60807dd50016b0838a0801c4b14247c818808001cd35b8ec802e49545000240edf48004e0800409012dbc8026327d00005e080059f04890c80ae08001f308002570166c900de0877d1f00003c800e682ed000180800eb7002aa080045c2a58002008000f18975c88024065db000904995b00036a20cd4001008003a11485b48006080009705e4e8804e1745ac000e061a20006a080038f00651c801a18f7d8003008022910011188034,
  0x504894002a0dd970007e0807ced005f34801e081c6db0004f8800c0800043080013d19e9c1007826b470005007b2f00198080683b001100801e470f9c02f20804cfd0319e0800808022e1000cd0804601cf5c000eb0766800180800e71015208802a08031d500134c80347b9c3c002a0254e80056080275f00169480c00808233007bec80dc080160f0028bc818e0815dfd00101882da10433400d2027150005445cf48001e06759c00261aede0006c08016b500804880580800551500058817608785b300003480640801b230d8e94818808000f102bb04804ccd5f3c005436158400780567b4001408369c1000044804e0801fd30115608048080021d046ab0801c08080e10003d8801a08003fda6910c81082faf8c00060805c2f0013288078941e88001e0808fe1005f0c80f032ecdc00b834c9ec01c2080115f001b48812e080023b0097b4804c63845400cc,
  0xf44b000be1b9ad40062599ef00028084606f0004e0800c080151f0c0c4880260388cc001c08009431f2bc4806e0435f800720800aab0199e481200a5964000c080017508001910a489d00040a195cf00000c805c1e724c0076080219500f54080020809a610045ec829803104400a40800f4f00d1448024037f04016c084d70d00005480200e374c001c4736ac00f00819379000b648050080bdeb003f44819e081ad0000a49e66c003e08000471934e0802e081ba870000b4801208433630001208006080047f02481c806208001a3105f70801e080c81100013480ee11230801f808020c313d80880180800a850037f8800e0800f7f00284c80c0402404004c0805633001284834a227b7000c6080027702ec34803601a7b800541588f00006041b64004208005ab012ca0800a8e36a4000c08567650000cc802a0801537004320805a393aa4001a082a71b000118800a,
  0x80033702f21c80cc07bff4001c081b4190001a4806603ea00000c08023c5014298803c0806d99000270801a0803a51029d4c80340800ac120601c8026279fe8001206f4840084090fc4002a5dc7b8020e05fd540098089453d0000dc80300c77239000004800a121b18000268ac7c003a4bf390000656fcf4001eb6cd18001a026764009a0800bb935532080180801b7f0172b0803e08116f500247c803c0800b118bc2ac81240802965002e44833c080008b08005cf02d92501ec08012372e173c804408009e3001964803c08006f15f17ac80040805d0b001f448008684104002a0800de75a80a8801c2c6940000c7ba578006e10504400120801c8003a5e509c006e0801f99000ed8814208076730027cc81fe20f448002608051f5034d3c80040201e4002c4a7bd4006a0f92280026026d4400fca6774c00fa0800da321cea081b8,
  0x3df390000a081b1c90020c4801408007614333248054086c3c003601cba0002a080340f0026cc800610000356ea14080a808c630001808ccbb7000040801214251c005855b984006082b65400143fdc6c00100800b155e7e8c804408aee6f000094803c080025703ce6c80283ce55c006e08000c120ad58804264f774030a08000e30ec6a08110080016f00c700812a628a340110464054007c319eb402660800eb90222f8801e0d4b6c0010080181d07710c80c00803dab024edc800809272c00600803d7300727c803a2dc1f8006e080017b05c80480301115d4002a08031b100f5488010081fb910001c8800c08116a10001e0800e0f3e1400588e3efc00300c5a6c0096074fb800540805d650008a0800808003f10c2350821a07ec8400e008008234361148196082a2f3000870812008047fb00df50804208006ad003bdc80f8315afc0330,
  0x48ab000a2051d1400c20801a510022b8805a2da3640016080003d11a37886840801aad05e6208020080ac09007b2080540a7a8c7000008801201dd4c0016192e58005608005150295f4808208017cb03a638800e0e4fc40046315a500008242b40000a087a28b000024805c0805dd300111480360818e7d0015888048080732100ec68803a4ff0a401043eb664005e9651c000140800ddb01a25880160e610c001408148010004ac80dc092e13d00000c80444f9694001e08272750007d8805863c5b800440803e2f0075b08048080038f8c4880804808479030000b0809c080090728b9588100b97a38063c08014e33339c080300800a390223e0800c421ff8000e967aa4001008040eb00111c802c0807ef7004054805a08016e50521808004db1ba8002c02b4e000dc43b70800e408010f300672080c03d55a00066058b3c000808001f7086974802a,
  0x31da940004653a6c007e08003772da6e0801208046d301617c802c080137b0017a4801001dc1c007a09a790005a08f14c00ac080085f01b894801208000a30664e0808401d028022e080469d011bd4817608d43000b808032ad08ca6081fe020d2400a4080040936cc8c800c08795f1000074800608023bf000f28808a080244d0a0324802e15c1080024080009525d640801e73eaec00260cbd2801360809faf00a854825a085ca29000118803c25ca60000c083c7e50003588016080fd0d0027fc80860940abb00001080b80840b0100006080423f3e4c02d208474110001b88040d9cc080060080cd1f002b9880260428140010080017b6f2754809e2dc790007610ea1402060811881001e88800a0817d4d0001ec80360275e8001a0807879000254803c08025d902776480065324e000224b3654000e08650ff00004080063c796400421496b000d0,
  0x800a570399d0803601a5ac00164e4308003008043af007368802408006fb12a4108042080023b08003df00df2d001202f448003c08a810001e06948c00ba08005cb003240804208013ff09b3dc81700810f07000cac8094080139100abcc80f0080043f0b7bc480c2080a9850003d080040813d810001f8804208007ed09f39c80380bcf8400ee9f53b8018c080038f00b520816408dda4900002880f4109cb000d808058df000f0080de08000b398292c802608010930099e8805408a37a70000d0804c0890c61000078803202e70c003c08047870028dc80665e64f0005228c0d40050d3bc2c003c0805d13006674801e080c86b001438807808001334b530882f2080a76b0015848014029084000c08009a30e653c805e1671a801ac50af7001060d0a1c006c7f12bc004e5b6cb000260808b570001ac8096080078b01c748807008003df8f86f8808c9c5e0000a201d48c006c,
  0x2326c0012069d4000520800d1304cf2c80aa0807bd30002a8803c080ebb100145080300800ce503a2d08016080dcc006608016d901a8988048080207d029b98802c23f3f0005e080004f08001f3485cf500d88f4cfc005a0900900006a565dc0006080438b00c288802008089d1003ad880280441180066323b4400541e2eec0158038bf40276022c58026e0e12c400e0b5fa3c0052112998009688485c00c00801aff00093c80120803b59010ab8805008685800226a3c7400120839d4300036080120800b29004ca48008707fa40028080697100086480200803fe90029cc809011f084004e080016134bfe08034080267b003438802408047a5000a5080e08c2f70016e09919c005e0802ae3004008801a080023b0db664800c0ff2b405cad67b28009c34418001265339e400100803d9d00675c8026750b08003c,
  0x101530007c035388032a020a3c002608ba0a100005883ae3c7eac0004080089f039a74801406a114000459bfd4000208cd033000020802405b3d8009009e446300000880420800a99d1d74c801e080067f00a2f88004080701f000450802c080045d00a0b8800a08900350000cc8020a5206c00ea0804919001eb0803ca49008004c080881b0001e080484697d0003ed13d1c002e0809fc700115880120800f31001fd4800208122e7001bd08048094d80003004d2600040080007f0b86e0816861af100056144d6c0136aae30800c00fa518002008007cd0479d88024080007f1b3f50800407f93800c2087d6400d608000c508001cf1dad39011a31e954004e08861650000a8806208001b7080032b03477500306e443c00600801849002e1c808a0803a5b00de50821008023270016d080fc08027770009b88070080014b0855d880ba174a4402066d3708002a,
  0x8007db8b5fb88024029cc000340814e2d0015488074080009d031cd0801e07c874001066b8ec0050036364000408e23c006e01ec50000407c0680002080157d031a5480b413a76400b808012710019bc8024080017503d49480b008caf5b000014801607fd88005a0563f401c401b0f400c608088cf0076f08012080083f002abc80e40829a890000f48006081cac3000f98808a0812c7700124c801e05f2e8004803f65803f0080f40300018881c20817bcf0013e4800c080028700b7a4801008630d70000b4803c083ea5b00003c803c08016b5078564801208599c90000a8801808001f702a6a8803008008413beea8802c08715ff00002080641b5b3800681c5538001008000e9080015d2c82790006080013302f904802a5429b8000603d974013a036158004c08003d70ffe708138080511700d200807a021de400c40242f4000e0803ee10502e8801606d80c0056,
  0x8008a5002d48814003dbc800300804d6b001ee8804c080010d0240f0825a0800139483d84802a080eef100104880160806d0f000234806c080b7d100135c8134166ebc00ee080016f0e460080ae3f7e0c002a04fb30006208118130000d4800ac3a03800084c3b28004816e20800a20b30bc0154b9765401ac0802d1f058abc8016080091d1494d8800e0816a1b000434802a2d9088003ca2f580000a020454012c08036e901377c801e06d03800140882d9f00005080280800a7b02d5a0820a0801edd09102c803808003b306e684811e08036f7001e6080420d91ac01880de2d400e41d324c00180cd3f400420800c91002ad0800c83d1a8001246a26c0022a59cf000a80800a57082a40800808001b101dab0801e082ead50000dc803c0804db300319c822e080a03f0002e081ea7a3b8c00fc082344d00012c821e0800eef006bd880280858eeb0000488020,
  0x8172790007b0803e12974c00c00800ed11a5d54806a2c9a00021e080004f42ad7480cc27523c001208d308001c0800e2f3ee1d0804491f648000419e8400024080f4850015d88014151cf00016adc424002a087aae3000090800608058b5003e64802a13cd10014c0333280268024ac802d24fc34c01ea415d7000144706a800120805b190003a480162ff5f800900803055002958805a0802eb700d47c800e06a3b800041000011409ce080020471f40036080013303b930804805f320004003c1200042080074b010464806e096640007001a6a0005a1706ac00260800d036306a0804007c0e0004a02574400280801cf300320480b61b6c50015408014b7000ac8802a085cb3700006c801a1f376000d2b2a9740052080058f0129a8803c08002c5062160808008009350108a080f6080410b000ddc8136,
  0x8004490034bc81040800c9d01b79c8004171e9400320825a630001a0809608002ef0e496480181f3154001808001e700e234814208000e3080017f21693100860808aa3000a9c807008003a10ca1ac838408b50610000b4808a6cbb68000208028bb00e90c804608096c100d6388048122928000814d6380054033a70001e04b11c001c0801979007f8c802608903000780800151017fc081fe022b64004e0800665009d28809604c87c0052080bb9100034880142d947002a6039b540040563cc4000608000a708007bb01cf390032081e637000094800602aae80022080021d08002e704dfc500aa08000fb01097084920801e8f00c25c80040889bdf00009c801e6f0078003004ed680012080110b070d7c802412921c001208003fb71d76880300803e870016088044d01990000a82203c000c08000e9025cec80020801da7013be0804c8b0ab800181fc998001e080bbc0006,
  0x827c1f000078803208003ad086f9c80ea7291c0004611cf34003208070a5005170808a0801583000f1c802e0800f07007aa0801401d578002201c38c000c0801159129fb4800e08007c36ace4080520801d7b002274802005921c000c056854005e081c0790002b880140800a9382ee6081e66cfb0c000603815800180800cf708d7b8807c08085a50002a0800c081456300016880326b7efc002a08007db004450835e080001f22a43c801408008ef00692c80040800a9f001e248002080602f00082080401360200026080030500a82c833a0d66200020080057700da20808a23a4dc00460800397039780800c08005b3029bf880960800ffd00300c814a08000670a453880a2080417b0093fc806008b23c000e087152d000058808a080033d02df14803a0e3a00002a0800a6300210c800c838b84000208012df023170807808c412f00002080361533c40028081d6ed0000cc80d20801faf003b408336,
  0x12e19000081aefa0007c0fae1801040695e003240801cc9008a8880ac08001e74e7140802c3d6b3800040813627000420801808074a70118b080800801807003070844e286c1400020bd7f000880800029236b80801e5ebd5c001e02eba80044081c8af000380804230a514003c90074c003008009710042dc806a0bbef0000202b0ac000a121218000c815ca0004e3e6f34006e01d5d8000a08039a101c6ec8084025e2401400568e4015a0b7d38003e081fbd30000dc8084798dcc00be09f16c900001881f201bc240084065d0c0038072d0c000a0800d0f02f4a8801408002bd0d1fc0800a0c2afc001a31c2080054080063d1250b0803608019ed138a9c80640800551004b2480b65d3f5001a80a7a60037e040224007a0470f0003608053470004f480064708580100,
  0x8001df080029302d529002a01fd9400620800065080079f0360110192080739300c2448172c2a828013808001f3054c48801408006fb0116508022080c7d5004fa480140804c55001b2c80229fdaa000200808003000520802208010c900b46c803e200da00030080036d008bc081a8052c50017a75948c000ca492a40014086559d0000f48010019c140032081412f0038a8809c118e8003e20800097080015d09ed85001801a48400020801e250395388010080673701bbe88020441ba800662a64b4002e08000e308002e302df01000e01a684008a080044900365080ac533a4801340805083001fd0807844122000580800e177520108026082c48b0002ec801e0801fd30007188052089431f00003c80ae08132cd000318806e5a5ee4013208009a908c438800c080080506eb30806a08044db00036c805c4b27c4000c08460400120801d6300bd3880220229bc001208032cb0082e080200802beb0126e08058,
  0x8a1fa00028c150f0008c081752b000ec880289d4688003e17215400b408001af08006c500b0a5010c0806539018e948290080028116103c801c08001c100acec80420806f7d000570803c12d6c8005a84a734002004d0bc000a080035f836850801813176000120803c01011dfc80661838700260080142f01679080420c4034014a082e5e90003c880ba080199701ad3480100818f4900021c80ae080049301507880560803d0d059524802808852a300003c802a0800e5901c7588044083a1c3000050801c080618b00ab78806608003cb0481d48026a4f78002ca080064922696c8168213454002e6a4f40003c0827b110001988014650920005208000593c378c802a0cb0580024c389a000020801c55002ddc8034080061f052d048048080078b0071f4813208005fb334c80803664589400440806e03006fbc8030080020b5471e480b8048174027008001a30bdec4800e08007b51fa840801c,
  0x8005ab019c6880aa6f0e54001c06e12400261e18b0001c0853f80038080a39f004af8804e0825ebf0003f48006458cc000820800653143c94800e08001f30630e0806008010af004d6080f00803d7300148080ac08001cd00e718813e08a187500006c853c0825543000ed48034080113905274c805401ddb40012234c000020088dc000421d20f40048929c84003a08002870304f880a40804d9b01325081840f109800080800989001bf880a208009a93f5e9c802a085c40001c08005d520c778803808016ed20b9788004080035b004e30807e026784001408055a902b1bc80160800737340bc0802617f8b401960800d13004cc880d808007277f12c8816810000170e7978803c080151709e430800e06a3f4010e8b881803ca080008b3b36648018080042508c4e4800e080045d0254a8803008008c3d9c3a8806648dfe400a208001e7082b088018080074f01cfa8801608077cf00a80c8026,
  0x43d2c01d8879abc00300541ec00066731a0003e080d537000154802ac1a1d0002a0803afd00586480ea057cb8003408021d713e0c080500800e59075260807604326c002a08010030500a0802a08f40c0042633588001a0805a290010dc802e0261d8003208007090036ec809408763c009c08407750000e4806e038fa8001e0800ef9006f94800608017d5135830803a080103d003b64800e05860000fc0807dad001e6883fc0c9190001c080281f00b4a883180817489000f48805408000b31e8100803e080178d148e44802808894190000b480780afc44002a08014210466b0800208000d308002570547ad00a8080039700598c8030080da0f000104803a6dbeb80050ac4ca800040809dc30017a0800c0800f5b001a8880120800503024834802608000a7065518801e08002dd01e85c806408007c300605480200800511003a64803434b864004208001850964388090081234700010880f0,
  0x45c708000808002410c10e8814a08064270085fc822e0806c6701c53881e0080add5000b08801004a2c800ec081f1090005508046080006108003df02cfc500da1f39100016086b53100012c805c0a4c8c000c1a8f7c0012080c59f0005b080840803a03001408804c0b9190002c122d0800dc08c5b690000608054b18838004808013f9022218801214e134001e08261110003a88038082dc800100800a75168f78803c17304000300805d3d000a20814a0800b152c16e4848009a86c01080ec934014608001cd3b5b5080280800c2f203fa08020080120d05ff6080420a35f4003c0801e4f00a3c48006080c0370005188042080006d08000e304130d005463e71c0012081741d001498801c029e50001e08003d100b8ec80080800af3025eac80040a5f8f700000c81380ce0ac001a850958002201eda4000808e2fb5000044801001f26c01d00801393002e3c852008008690de1148044,
  0x1e0a10008a0804a3900064481ec0802e3f01083481540a9db0300000c80620801f4900a38880240b5490001602d474002c11a0ec000a0801a69009918801e1b906c00920800cc7003ef880a00800d8d0399188018095ecfb0000188008080023945c9f8810e080164f000cc4800c1fec7c001c1e7a0400b408011a510ceb48014b79a8400a608065530005d081ce04b03c0180080e2ff000bc48012080006108000839a2ed1007408001e71375a880840998e0006462b6c80014080156503d130804002ab10001223037c01520800b5d03bd5881440800b15368ce0829a0801d2307a31480369038800006cc8b3400161d2578004e0d7e7400202beb1401740722d4017a45f2500064065a78004e08000e55672648018069fe40024080133700738c8102021db0002a080220f0155f480300811f05000414803c1061f4007e08000710297d88030,
  0x112ba001f602214c01520f59b0016c189ee800120800dab4e941480740800709c33a94803c0cc6f4000608000e34325a88004c6f4e0003808044290004d08136080808f004f2c81081d5914000c0800b992e6d64804a2203880012caa49400be0805815013cf880380800377028748801e19bcc40078082f6c00a0080a63d00b8448042c99408024c0884700002357b3c005a072518005e080f8650012248194080135d00c6bc84c2080373f001810800a080030106c87c800e0de460005a080076100cfdc8028bf82240006080cbd100087080fca43358004e0821fa90001a4804a03f08800063d9b04002a0831633000068804e074fcc00f4b1987c014415684c00380800ec300397c8006081827b000dc080360801c3300093480784f50ac002e6e1d3800120be23c000c080e4cd0014dc80d225a7d8011c,
  0x9323b804b607a58c001a080015d0b7db8801e080009702704c80340800f311a37fc801e19bcd8009808574eb000098801c077be0000208000a308000e30899bd001802c584001e102fd0002e0823bcf00051c8038084137d00049c809603ffe8004e05b864002a082a3c10002f880ae08047ed0015d480600800329004f4c80a00813b7900279c8228080a03f00051c802a0c3eb8006e080052901baac804e0808d23001df081cc08008ef0910f880f031cd58016e04e39c00600802e33005d5480cc080d315001ecc80f2080071f001f40801e08007d312898c803613e338001c4c6920001e080101f16c7ac8002080011b08005ab010c6100120cbc8ef000004801208004c103054880820ab39c001e08000a301b0a8802005e5e800167420ec01160800397038b0083ea040274004cc0489c000c080ede5000594805002170c007608105490000f08032da46d40046080011908001fd032a010050,
  0x80b56700142c805a083b100010080017f68697080240dca880012080040f069fcc803e080017500b90882f408050fb000500805e0800b9300306c803608a3b17000018800e0310dc008201e798000683121c003c08000ad0800119023ea50002380b30001c08372950000d880020803ee100687480660801619001808804606d644005a0225180024389ee00342264b1c01aa207dc800cc080003b08000950b2b3100021b7f7c00c601dfe0002a7e6a3c0042056888009014e328005e08008dd003ec4801a3f1748001e080e6f30008cc80100804d9b00120c80300806fd300114c8104080052700388c8004080052f080063d002d85000212cba8005a080141b000f94809c0e5dbc007c0801a171cc50c805608001c1048f0880840318b0016608001252b3a04820c08233ab00009480062e68a000840587d8003a077b8c00de183ac8006c0800239070cb080e4,
  0x803d2d062850800e08006cd030e5c809608173f30009c8805e02859c001208022030036d8802c5b3d9000100800d8111193080c2050c3c001008004ff68af9c803608000970a88a080b018b8c000169e6d3c0062080009d01c07080d2080177b010fcc81c60fcde000bc0812503003f68811801cc9800f2080107b0044bc808a227b00005208003b90070a4800891897c002e0815a1f0026d0804808002090a91a0803286702c00187bb9bc0058067e54006e08005510e6a4081602da08000322e5794002e080115f0f3fc080500a22600072b08b04001e06880000b204797c001e212ca0001e1f97dc006c080015108001fd00b965002608002cf080043f0065010646be6b8400302e3a64008c0362140010323f7c0002082480f000cf8800c0800ab50628c0800c080848b012578802e0800b578febfc8044080d5590021948066056f68002a,
  0x280b4800e6080118307751c8100080f773001194806c080841300435c801a0469c0001c46f908002a551ab4006010001e70621248050497924004608004691bc498802c16d8f0006408002954bb538806208af567000044817a080d2a700613083104e873000442149d800280843c4b0000d8801ec0bd24016e080049d03366083a40801ad71682a8807208037f1015dcc802815114c001e080d73f000288801a0d8acc003408002ab080045d00ecdd001208005290038b88008044b5800700838d7300043880321afe64000c0377fc00421443b8002808394bb0002b880180806a870059e8803c0800035355500801a080d1e30009dc8018854d34008e080006508000c505748100a405ef78002a08000ad14099c808288536000441364c800462d8c3403ce08002930283308352034dac002a03f198000808005ab00ed68801690ca4400268f03500070,
  0x414b8015a080251304d1b482e80802f4b01785c833804006c002804289400a2083ebeb000180801830ff9000660800cf7102f0c805c08017b913e1f4804605784001b6100009501dfc480088a47bc002e0fcf18007408000b508001e7035481001808001eb00b830801e0800f0700263c801219df900042047fec0052080006508000c11e502900142c4b60005a044e940012083182f0004b880660b0054006608019b1001010802e4e054c004208033a300aef0807808004a9080055d0076e1000e80ab8c007e0805f1101c1488028081d567000378802c0803e1100b26080de0800161347dbc855208066b50009408204082fb970004a8800a89e9440048026d5400360fb0e800061cf14c003c0d517400a41a8b44004008007cd01acdc800602c550001a080134f24665c80460cea90000e080045d03851c8018088e75f00001c805e0ac93800bc08001b10244f0807c,
  0x80028d080042701acad009865f984003a0205f803d8054eb800440462200006086e7f500002c800a49884000a409c87bd0000088204080346d001ab0801ec6b744004008068e100aefc803808011ef0127f4800a08391000a42ed5b80010080b795001a58801408095e3000220801608976cf00003c8014080015d0bcb2480480805e390068b48016080016109bfd0804208026b3031a4c8002080958f0005d880ca08636d900006c8018081809b000114806005637c018e0a1918017a0800b9300e114828808007bb0f586c816e100006b128fa8803a08000c5018edc80420801795001b9080c2081c1cf0001b4811a08dab9f0000388090ab87880028080cd810004f8801e080616f00152480240805029001c14801e080001108000259d42f9001806469800540da130001e2857d4000808028130035848030080bee70001fc800608030910004b88040084c98b0001088048047928001e08092a1003444804a0801af3007e288018,
  0x180000b8b1e44801a27e458003008096d3007978802405e720003a0850939000174800c08042290010bc80420800223080022d070e9100486adac000200800a97d13f00801e70bd940010080004908000e31de14d00500800a5700b6e4800a02cd30006e094aa970000148046026ef802de0800da31bfacc815008016c30022c4801608000e30432008104081ed15000b48844a021d54013e0f696800045791e0003c080d62d000738802a080152500318c801a5b82e000163213b4001402026c00280812a0f0000cc804e0818bad0010e0801e08002a508002d7006c0d003cb0868c002006b82400060625600006124b6400820800aa90044d08024080081500430880ea080001f080004711af0d004e074c5801a6423e6c0028080025f00ab9c80180983c4000e08019fd002b9080100804771001890805c08008ef05a6b88022080325d000864808c0f211c009a3af8a800360904e9f0000248030,
  0x6b520003e0815e030008fc801e071d68001e080b70d0027ec801c0801f0d039e4c80fc0d97c400262ec99000900801d7b003790804c0800b03014148803602d39c000c0801279009654804a08001511fa42080780806f85001f10808e08003a113d364800208010931d22b083de081bd0100013482d008002e7005c54804ecb28e8003a0803f3d00093c801801a85c002a076c20004421cff8009408000476391b0805a080b9cb00102c801e081b9790012c080720803b710041f4808c096158d00001c8022080810d008580803c08001c140cfc8800605b0ec00621c5c38001c080032b08004b100a50100a4080296f0beb0880e20805e450004ec80260838cd700033880160801d71051fcc8014080051701f784801e02c4e8001e0802ac5001acc805219cde80030080002f30478884d601a60c03ac0821b9f00018c801e0281280068080098f043808802e034644001808050530003b480081a7dcc00b8,
  0x827c170000c080a210cb2400cc080010f021d1480380800b3f1b21dc80128c9d500024b0915800100351d8008c6c7eb0002a2ce06c002e08001b7080024b07596100680427d001720a429e700000c820608012df00faa0802a07a8cc0046080529d0037808042080207d10e00c80060801a9305f6d0802605c08400060d62c8002808039a700e688811a080089b01799480c2120770040eca7944004e0800313026138801808001a51800f8807e0803635004b14812a43d8f8003c0878bcb000120805602d14c000408002ab03f21c802a0871e93000078810e0800e3b031efc80665115f00014081aa370000b880100801f01001098805401c800001a8aaf6c004808022b70014b481380838f1700073c80b20803299000528803c08030bf0676b0812602ea940468a3bb34014a080013708003c7017c4100140800071599e88808408572870001f0804211d104003aa09ab8003c,
  0xb2508000c0801d530ce48080884645b0001e0a3b24004e34dda80020452a680012d5943c009a11e20000ba0800eef21a95c80ce0d1890005e08002cf0e205c8042081e44500033081a008049e70007d081da08067510005cc813008010bb0368f4810408044bd00077c804008003b3005ebc8032359b300016080003d0550bc8026081e1bb00036883660801807001424800c066fa4005e01d058000c08025070012c0800e0707e40010080040f08fe44804a0469700010957630000808b206f00004081380816685000b90800a08003b94a9a0c80a25e02a8006008001d3011628802a09e21401b201a0000004022ea8001808003df00c498808c7a4b500124080678500028880b0315b7800ae080043f012e5c80120800f0b000ff88010080326b01675880720904740258080060d04215c832651cf28002208030d700642c80321bbc600010,
  0x8000c503024880240807a150015e082500f2dc0020408052ff0044b880720317dc003e1077b800040eb2f000480802011013740808001b3400084080d837004f8880be08ff02500003c8008083f9c50001b4801e080c55f0044b080520880a400081e4fac01380829fe10006a4806608000df0800199051d01004608035ef000444821208004eb004eb0806013ed70003c08001850e69a8802a08000610c5bac800a08d450002008011f5007af08052081021300215481da080090700604881b20846d7100014c831208008511be3f080520800eb10086c48012157968004a08021730010e4801c10000b304446c8026082e01500077080840801f0d006748800408002ef4435208024027d08007808023030145c8800c0801c2700bf70802672671c00900869c6b00005c802e09ba7800d4ad10a0003a1719fc003008355e70000cc807e09298d50000308074080457700bf68801e082100d0001548028080624100b61c8002,
  0x80032b0345d0802a9cbda4005a2583f804085ae79802029e8b24006e08010fd0013b8802a09f66bd0000148012080121f001c008004c9af08008402d030002c0641a80054130190002a081a00500188c80580810523000504803c080c919002154801a088634b0000408046080ad6500125482ae083621b0004a88024020d500046080243d002e2c801e0800049061d288062081161700028480ae0800a970040b881cc0800bfb002cd0806c04ef48018804f568033a08001f3025cbc807a08019330026c0800408168fd0000a8801209e5e6300000c801a09a180b00002080100810ca9002340800e08056d500ea1c800c08004a900f334808e0842001000090801e0800b7b0020ac800c01e0e4005609fdd00058080004931ee4081d6081d2fd0000a480345b92e40108082194002c32f314004608005030083e880c2088ef7300002c81480806e03004e0c806c0800dc903b3f48038080d0cd00016c805a,
  0x7c0c14005a0803b5901ea80806008004a908005db00834102caa18a940038080018501b1ac801e08006df347d80801213c1540042899c7802d6080031d819944802208177010006a88008086014500003880640daa90004e08013ff05f51480a4080307900395c816839e65c005843668c018e1748500084dbfa78000a6a95e40042080077900a0b0804202373c00d202a108003808002dd069668807804b898001c1d9130002a06d68c006c080b9d1001674801e192438003e9dd26c0034d89e1c013e0b8e4802640242a0008412a2a800060199ec001e083b70d0000f080141db9d800360b416c00180808867007b04802a08022db0b5ec8802208197b10015e480aa080055107eee08054082179d000818802e7e7f8c02ee2ac3c0001240fddc00020ab0280030080085906d5f8802e0800223045f3c80b6,
  0x803b1b01f900800a08041cb001464803c080023315de0c803608244d30000a88026abe4a400582405f4003c2a141c006c5a9b7c003611a810008457dc68002c03bb30002a073514001c01a8a4000c08005f3014b2c801e08000e30d24b0801808031f700ac2080f0080e7f100030081321a151c01c4028034001605f86800381852b8003a1c971c010e08187af0000d8800e0800b03119254800c0a08c40022080320900993081100836595000190808a08f0b5100001c823a745f4802080800eb9015fa88048080a943001068804a080051501ed4c80300804d9b024754800a08011830eb56080440813c150000c8801c9035a0001aac2c3400647deb24001801c08c000e097a98010c08000b50c3000802a0802275009d8c812ea50b30024008003ad176150800c0807ce5000a8880640815ad5000450809c08010c9230508802c08072e300e8a08016,
  0x97ea8d00001080cc1a87a801f8661e3802e00ad118010408052c9000380805e08088d3007fd480a208000d34f428080e0080536300fac081ce0815aed00134c80161e26b8000c0458a00026123d84000a08002e332b38080084a6050000401dd18001202fba4001e0800445008d78804e080011b10d5ec80e40800bc3001d1c805c20443c0016087670b0000c080f20806d25010ad48040a7741400500800e27003af4805a080187100204880286054d8000c6f0ae0005408047fb001d5881700800a13024f9880460808077000a5c800c08011c30b33dc807e137568000cd23ae00212080004f09f17c806008132c045a4efd38002a080015d080017b0196d5001a081719d0024408018080060d0261708058080028132d8a080de080187d042e4c800e0800577006da88052080035f080048100a5b5001e1c3518001808039790160c880e608091f9000694828e4bd990002e088224001a,
  0x8003731402d08136080017fc87bac800e1836b8047808013f903f0d8818226b3640024080010d0746bc800c56ab9c00300800de70029a4803a0801d99074ca080140818197000548801808000592156488046093b92f00000c8024079d64002cad43ac017e87c72000063dd5ec00680804db100a7cc809c5b070c0022916ff8004e059d5400bc080046913577c800c080031d049064816e080137b1a1f4080400801a2d0428408092169ccc00e208005930166f88012080489b00b214801a0800d8b002f0080c46834d80302080222b004bf481960800a396b53c8801208002e300cf9c802a08018b900717080200b32700010047910003608228c700051c800651103800b6080f02f0001f4805e0810e2b0041d0824c04f8d800120800a63022a4c800e0804c15002438807cb11b00003808002a117315080060804be9000514802a0801bbf000d10802e0d6b84003e080a0f100c8c88144,
  0x3524c0002a08008bf04e64c8054080d157000af4801e080181d015c888006084c0ed000244804608038650011d0801e080650b004434800e26f6a8000a20456400e40804cf1025a048026ae245000520800c2f03411c802007412c00060800115041f00801606b40c0002080253d088150801808067ab010d208016041d8400542876f402220807e2900ccd882c4080465d0036008060081e9c70000c0825e01bd1402fa01dbb00006042954000c5eaf4c004a143158007e0800d55040f24805e0800fd3019560800e080d2fd00847c80180807f3d0075ac801e01f678002a0813feb000364801209e120000c0652b8008a08000c108000e502179d0058080001d12d6bc81561379b8008003b3a8005a0b278c00180801bc500a3f480300800a5700af24802a080064d00f800800401e858000608027190203ac8008081a6e700061c80823c69d800421094640002,
  0x800b8d226dec8016080385f05b5488014865430001e080e16100763c807c05969400484f7ff400620a3cd8005a0854c0500004c80e80e388c000c0800b152e8174805c040c3c0042080085d020710805236c90c003008052a5000d5c80320802da9001928805e08142bb0005c480260814c110004008028108a5000fc08001b1020bc880ec08013bb0033e0834860e230023a6cdf54017a0804c4b002cc8806023fb48001c0800511031350803c08167270001f8800201dc84000a02df6000780803c0d0084f0800808003cb028a20808808002dd0b18d08050080262904fe108130080012503ef10802006ccb0002245df2c0024149d9c00120dc62000300801a4d005a00801208027d104e63c805a080037108003f1010e49000e284b6c003a0800065926328808a6b7fb402160800151069888806e019e1402e6081cfb500057082f4063858003e032bb40006,
  0x146400003008000fb19a2e0803c08001eb03c6a88074096bc0008821ea3000260b6aac002208026d500132081be0806f53003cec805a0d891000340803a2b0013388072080028d1e26c480060801697000bb8803c070620000c28a7480048081ed13000c7880300813241000288802a08125e7001d94831a0800e8f079e1082f2d09a040006080f8ff0026a080743455d8001c08000494d04008096080169f006834801208027c50294f080120808143001e84803eb1f85000c0065a10003c6612e8002a19d5dc00600800c1101221480be0601f8019a207c7c004e0800f95001408801e08006d3003f94802e0802921008a6080564990e4004e08007796f5a8880224b159c00060cd69800ae085cbc900006c80120ac87801d60505b400040800c89001a1c801401accc04d208093110094c88104080305b00538080220a7779500000c801e056a00006e,
  0x81c4a000f4ab9678001214d8dc0008080077979061c843c080bf0b0006fc806c415d7c001e0a90f8001e71a654005008000670f659c80520802ea50019988116124c540006080089ba589c080600800815064b8080540997180028d176d800ec0800959001a5081b408000e508000ef0116e9005a080e7610008ac800808037f300127c805e083464b0000d880f608008bf0b4864800239d6b80022166044009208004eb5e9cf080540803d79001438800a5b7364000e0805777000508804c080067907fb00807e10881c005001c8f400ac027c0c014008074e1000ac4831e08003f5018830807c0800301089f888086083680900007c808e080043f037f508212080004f5fee5c81d409a6fc000a08009eb0056d0801e080023b0a25c4802a08003d108003f10120c1000e0800c83002744801008000df01b4a48002032a80000a080010f0b3ff4801e041430007a02efac002e38202000f0,
  0x8000a7c702708022dc02b4001a08002a50055b8802a7c62bc003a0812e2f001cb0800605c28c004e0803b7103ffa8803c080c1db00063080a20837d7b000264800e52caf001c6080ed8b000a4480420b064001e60801945002574809017e974001809d59c009803323c001ed0b7480036080341300055c80f41922f400207badb400880800af30320dc817a4daea0002a0814e09002a6c8044084c97500023c80dc07178400420800059080006508f479007810e468002c0802a6b0010c080cc0800f4d005c18803a038d9c0026081d341000878800633a64c001008003fb767eec802a8374c8009804c7f801e61c74ec002808224ef000384800e080321d001580810809c8bed000010804201ff3c00cc0800c9100119c8064086389300002480240801e2f043284802c0857f0100029c8160097a7c01080814c8d00081c80860801b590c22d08052080032901a9dc80e6,
  0x6f0f3c00240800a3100ede4806c078fcc00ae08005a7038520807a084c140060080c06d00044c83e208039eb02d498800e9396ec00182de5f4000a080aca90023b8801e08000e3039b94800629c4000018191670001a0363d4004c06816c00241ed32c00a40801f39020e6c84fc08000a306b9f4806c080010104a73c803208044d700d940806601a9b4000a0801c2d001c208032080023b00a154801218da6800100801fe702680880140800c61004d50803a0800a810075248006b88ff000b0b1b030000a2c661c000e1cd980002408001c901f3a882b8242a98005a084ae13000244803003c5bc0022865170002a080074f15a2cc8158080b0ed000c7c803648000028aa8e8c0160800305026ea480180800371005304801a08000ef014ad0803a08004270947f48044094f52b000014815c3b7c7c02ca1cb758011e08002330c7a048066080068503af208008,
  0x8e68000f8080002b0992f080ca0802a550012cc833e0800a6f34d380810e08015410013dc811408020b9012d6c80c4080a43b00050480600801d7d16deec804403838c00be474e700014082271100132880240f9580006a4112ac002a1439e8003008001150145c880720801a7b0246848102dbdc50006c115788004a2a6b44004e08002590117e8803c080064736421080100806fbf000c90805a0b172c00244905540026080bb2d0099c880c40801b2300cf60833008007c90b97c080a4981da8000408132f7000330801a08225530000748024080cb7100308c803c08002d73bc68c801c080009508000df2eeda5003e0f34d8003c4b403001bc080025f0077f8810667472401da080014b080042d00cac90092af6e8c001608166690000a8803e0ca706b000004804e03e510000a08025130085a4802a174498002c07a6f000040801837060be8805c080079f00293080060835bf300049c8004,
  0x2039640264080058f01026c82480bd13d500000480060800b150021f8800608022ed000ba4803a08006a1005538806e04d10400ea90f2c800a01a503800600807bb3014a48805008039bf008768806008055d90003888046080006b080017f14d57d0030071ba4006208398150002f88210080d4630047f8802292dabc005008165ef000b14803c0800e6b01ee148094080021d08004070228e5001e08016ed0763688012021b940092085e87d00011080a6468804003ea245e8028c08009f54329f0833e0804801021ae4805a033080000408057e50004f8801e08006b90a8f3c802c033ac4001e080eee1000158801008003fb19afe8801e0807e73005a9c80066c2f4000240800409015b58808a137394011a1c971001b82149400046080042d93a56c803c075fe4000210ea48001c0800d85014a0080440805f09001e08801603ab2400084f6ea40048080032b0106e4800408013d51229ac8012,
  0x8059ff01227c8078080035f004dc4809002a5f40042081b3ef0000a880420802285000b4c818e0801d4b000db880ba0802bf901bc8c81bc080402100163c802e049dd000929bf524017a0800f170ebbc880240a9fd0006a081c2170006e48036d58cd0000c94f9080012028bfc0006080085f00a5a88024144d8000480800137080016f10d5510038080563f0006808004080fa0d00118880740837d002b202554c0462080b1a900048880040220e000080803a03000d90805808023590032a080300800a9304d64080200801949025300803a03d23c000e01ce50004e07a92c003402f57400300803167000564805408593c900018c803016755c000208001b103dc00806a2ec05c01d4ca458c004a0a5f10004e54608c0016080dac9000d0881b609118a700003c807a0784e80084cdde40004c080391d02230880120800679786bac803c0800a750016d48018,
  0xadb05c003609816000481164300008419540007e20b594007627b65803c6080705100087c81c8080048b07070480ae081ed630004e080202d21200036af096c002201a250001408002ab024028800a306ec4004a99cce0002408753170000688088059e38001a080501b01771480c616a36800be2367cc01dc3afb8c008a080259d00094080280800d0105031080125dba2400c008000a71b7ecc800804b9c4001e1c4300005a0e52a40082080025902fe6880260801d35007994802809cad4300000c807e0800d131a66d080e0080393d0015d084c612dfa400660466080008080044501d12880520625a4002a0807e6b000330801831c6e0001a080285d0da22480960801aff00d90080108a642000620a603400acc5a06c000e0805c510018c8813c06897000a40a071450000088042080642b001d74801c,
  0x88836700003c800e05bcd002f40946b7500002880703311b8002008004490357f8813e085abf300004481f0bc96dc02ccb00f6c004c5cbb24003e2f00e00066050c2c001218b1b0003a080510d000f3c804808000bf0173c4806c0803bd7000dd4801408004070089e480460801da7034da0803603561c001208031910075f08042141fe40002032f78005402782000580802a8301cdd080120800119080015104aed5001e08001bb2c7450804801ddc000480ac89000780823987000e40803c08000df610cf8804408059b300044080465c613c00d808001070451a4807a080094301e37080b29264b400320800805390bd880720802ff9000b74809408001150156e4836e082a52f000560806a01ab140044081202b0005fc800c3650bc00b2434118002607905400ca02b878000829556800180a4cad5000008824a080009504c98c814008218b10000dc8004,
  0x1db580010080606b00d18880180800443195588803c71af9002f44d2b7801a621434c0406077e5000bc080065b0202888016066474001e08007cf1f1310803e23726c001208091330001f08034080028d0b33e88008068158001c961e0000960831bfb0008ac804a08004a30040c0801808007c3851ed0802e043734001202979000920806839005d64802210d9b8009c5017b0003e080015d11ffe4800408897a9000054804a080061fd3ff58807808013c3000cc8800c088aaf10000508030178d5001360800517005ea482fc39695c00cab629080150085f44100007880360266dc01f2082395d00031880120800b230dc8fc8044dabe4c00400803335000f84800c0800185a3e39c808c23a844000608006077f6de0801804f750004e48dcb400a817af340030bd500c0016826428003603d6d4000608000b312c000805a,
  0x8011ab012ac080300801ab102bba08024080e52500045880068a140c01ba08005f32ca4c883c60801dc500cd448018157254009e3dafe0000a08000fb01c584801e08337e10000f08032094ca7700001480120825b85000bc8800a0804a230003cc8024080398b01ea5c801a2271580028080317f039af8807849a688006c5d2ca000682ae0b000840800a1f00df28803001b658004e233fd4000a08008ad001d88801408011390016308030080033b015e30802225b6fc001408008f51cf90480641f502403e008011a5001a8c83ba0804d950008a880ae084ecc500016480ca080941300040880540810489004d10803c0883a230000a880202891c8001e08000b5bf953c802a86b838005808003f10800407008e090018053508009208000c5080062b01a2fd0004106914004a0609f8002a88da4c00280805a67008cdc800c2cdc6c008a045ee8003c0800bf552e180808c3a2ed80018,
  0x86f76d00002c8058080051703090c806e08000bf116ff08034080009d026ad88054080061725f5c0801a080295d001724833a34c7b80084b1b9700006081767d0001d4802a073f50002621e2e40004065eec0002029e4800220acb53500000c800cbd188400720211f8004e063fe4005c08002591a1a9c8094085a49d000054803e0808a77003460807c6e24e8009c0940c33000030821c0801a4d002e98809e0814d0b0005ec80101bec64001408015b5002f14807008000a70b5af480080c4e94005e0449b800c611af6c006e080c7fd003b6080340800557005ec8801a0805a11000814803c056434004c01e1ec00320800e57003950807c080134f002088816e080005302cf94807e080006b23fdc080a81034d001a608002a109c25c802a3d84d000ac08008a501d11880620259fc000cac340c005a0801a9300a74880420805da300d0fc8028038acc00aa,
  0xb891ac02d8080004904e94482e8085fc4d0000bc803a080085108009c7001d71001e0801ec7013b6c8060081680d00051c80b602e29800300800359012008803408000172290208050080357d000640804e080b311001fc480160800101080010f337f99005a0800a859a554c80300e697c004201a52000380b0630001208133bd0001c480600800959003314800a3ebf6800864c5e54005208006fd73174880720c12e400a8080013d00b2bc803e0a8238002eaab554002a0236580030087438046e0803bb70024b4809e058fd0010039c930003808001af03ad8080040803085010a88803208043250234bc8064082559d00024c801808000ad080063d02c37d01ce367f8000260800c61314e548034080052f002bec80442a502c0006d175a800221957ec00920800397b2f670802a080191b07e78480288a2154000803f694028e17f60000c0823a8000c639730c000c,
  0xc2d68500000481a804659c0158080028700617c802408000ef02a3ec800c0566e4001e4ec91000be08003350198fc808a0800ddb0055808024080011b00f3d8806e411524002208011ab02daf8802a0800bdd0282e4802608063d900125880100801f7b01fb4880381325180046080086901f7ac813a04e20801ea074cc40008b1283c000c08003370057ec80360803e0f060380825c08023330c70f880302adc08012e01db7c02f408018490244c4802e08074b70003d88050692938008a87cd54001208615e3000230808a028f9400100800d6934f32c803608500090000308002085129f00008c802a0801a690c7988800a1e08c40042080090705aea0800c0801f1b01a83880de40848c00ec02cb3400d608007eb320d7880b01b35f801001bcc7800aa08009a9a79fd48102720890005a08006d3469094801c01b51c010808172f1000ccc80560557f80052,
  0x20b10007808019cf0165408030036b60000602203c000608003d70153c8808808026270008e8801208002650097d4802c08002d70079ac8010045e94002a04e22800e00cf1d800d2080038f038ec4800a033510002c0f58d8031208036ad001244830679077800160800c073227c480a208035bf00079880440800c253e9f90801c0801b47001db8800c11aa800002080eb010060d4800a08232e70000a8808a22fac4000c080078b00582c801e0800119015c008048080326b0178b080180800445030cc08048020df000480813ba30017a081dc0fadd800340801229023a0080781466d000320810bd70000dc80480811a230037ac800a044d780006080025f00b91c801e080011b08c4c080142c1878000a339cfc007e08036cd002cb8807e103ac400c0080bc6f00027c805c080e86900397c800607a378002a03029c01ce052da801ae080d577002fac82a8,
  0x80018d00917080523d7ebc00cc0801a2d1effe4804aa6a80000a6206c940012839130002603ff34000c0a78c4006a0805f11002718801a08114c50001ac8096084ac5700003880f40c9ab000ea5c86ec02640801da700264c837808308b90002dc80504f97cc00063fc71800540800a1f04f43080580800049080004f196681004e1ccc5c0042080002f5355608042080038f06aa0480020303c8003c08063430195e0800c1436f8003c8ef4b0001e0806fb501c12c80182a3404000c085d69d00008c8064210ad40026080098f001b6880104885f8000e080b467001f9c8088d97cdc00140d306c006c8bf8ec01b4a13bd400b60ea8a8000c080325d004300804808005ad05ff308018080d211000340823a091f5cd00002c814e0804e5300057080380800c610013c080240825c130005f88010080011902a0a8804807a6b8006c42d29000e0,
  0x843ed30001e880e808158800020803bd1061bbc80061b9de80004080040f02dc0080480815661002d30803c02a1c80042080089f2f4fcc80440800e2f00241c801606144000d2080323500d23c801e0806c350058208062080120d00187c80181445fc00522ab088003c0800a1300417081c208006a126d12c824c080247d0d2b34806208002510381d084aa0825bc0004095afc003e080289f00219880460813f0700056480260cc5c000040330480042097edcf00000c802c4cbfac00060806be10003d08010080169f27b9708030590a9000444ade180012084469b000034805208000df44a48080260800493172a6c800427d8e40032080178d00a0e88058080363700043880320800e2700503c807214419003940800d8100b56881e80852ea1000088817413e4d0003c0804423006388807212b9e400c40800305489d74800c080138127b1b48030044a840030082ed590000cc8032,
  0x8080f500087c80143d7864014a0813b1f000560811e02b0ec007e05e4e80032080128f004ccc806415f66c001408091450004c4836408014e300b124800c19b504001408017e924db64805808006fd00f27c800c0800257c8553c801e389d48000e10494400360801145001e80800608071ef0003448006080c24d0010b8800408115250002a0801e02bf8c004e0cf228004875fca8001e08000895f0acc80ec0818ebd00017c8282130160000606d66c05400802d1d00106c806a179e80001408001990550e8803c09109f300002080ba0803a51001d148022080285b00f2e8800c0803541019d70804a3168640046080136d0047708006080166f00fd5c8096801d08001209e34c0018019d94000c13d49c00181dba34002a048cd800120807a5f0065c4801a080036d0053b0809a90357c0038222aac001c4c869c00120801ad518c6308044,
  0x8001eb080023302c11103660805045000a6c80167163880024ce22f000b4082848002a081577b0003e4801a095cc0006a080139d00195c8006080007f08000ad08dae1000c0877a7f0000a8802601b47c0090282d8400ae0803c1f035c8080c422e0a800320913f2100001c80061be888010808023c50d32c88132080037301d95c803408023bf0037d48012032b68005408031ed0025e0804e08000a708000c120e31500780951d7b00000c80600197ac000c08000b305f76c800c080d355004dac80065d4ab8000603e64c004e01ec90005a020e4400020801b2f12a7088054083651d00017081c20c0c7c0450032d74003a06b4180098075958001008000351e85f8802008000833a7578801c01b390000626726400300816ab100009c803c0808cc50003548012114e2800620801e8900289c801008066b9018c6c80240801e0700864c8020084ad9b0003dc80066ddfb0000a,
  0x80139f00ab5c80b408006d30556fc801808332290002148010080b58d0005ac801877a05400481baa94004818357c00260827deb000140803a08005776f3a5c812680e98000800803a1500488081740800d3d0039e8808801cfc80024100000d7572c0805a08000c108001cf0be8e50012026e68006608004e100429c806e08b6e7f00004080b851ef1000de083fd4b00003c801206ef10010805a12000f00eb38000c605d96c0054d3bedc0014080ec1b00310c8078084f15300009480243adc8400160806b27000240809808005511b2e10801811926000ca080003d080008923d00d008c08015cd0270c4803408019150037bc80440286f4000a08005570abbd0808c244f28017a03b794005e080135d00175882580803ed7013458800608004fd704454802a0800b93007788800e0815f6b000184800608263ad0005f080702c2a70000258a144004c08033f1000474802608007f780714881bc,
  0x8013af0138bc80ea41ff98014e05a59401ee090190002a0881b1d00002c804234b278001c080f8d1001ec0803c03d4b8002408018b90079808024080819b0007088062080a93700056c806002ce54002e081500d000d9881f408071c3005870831e0b8b0610000048028080028301b4bc807ea3ed3800140800d5500f440800408020b102242880740801565004910807cbff6b8000e0372a4003a8bb8e8000e024a94005808ba64008c080543501a804800a0804f8503735080200259f0001eabe054003c0802ea50012bc809608012b900c7d08100080a23100267082240802af100e72880a20820b4f0001cc804008018d100ee8c806008006a130ac1480cc0e8074001824cf5400360958b0001241b824000e08008dd0029508060080080500307080044641a8003608001510bcba480ce0b62a0004645ddc400c8080061f04065480c60802d490427a88372,
  0x801cc9031fc480340801079003c9c802601c4080036364b440088080b40b0070bc80680804d6500f79c80be05ba70001808147e3000720802a024e64006c0801ab1003b1c8056080045d015c5880dc0803d6f049410840e08032f900162c8200080033701234c807608013bb1ea9c8813e01ff2c01fe08013df006450801e0800d8700a9748020026edc00120266b00048106a60004e0e78ec006401bf6c001408021a105db248028080063d16443c808050d78400241292fc002207a65800180800e17092778808c080040708006bb006191000a0805ba30015b4803e7661e0003c080035504fc28800a11e32c01ee08ad6810000b8846e4abf6c004608009ef3726f080420802b6d0017c4801a0800815033028809c0809e47008a2080b808be90000608008bd048594800e08000e50119088076080281b0a0c74803c080610f0021b480060800c0b0017b880243fa470001808008233d43a08002,
  0x82d3dd000390803212dc04004c021a14006e14f5880010080062f0062e8803c08097d9002ee080188a09f0001e5285040036cbabe800660802ddf001dc4804a020e78020434de60037202d8a4010608001a502b6508036043d4c000208003976acfc080040c2fe800d26ef7540060080025f00adac80440805903000524800608024bb071540800a0aaee0d00000c803808055fd01048c80b24d6ce8000202371c003c0802c2f003fd48064089c3c100003c80de728ec80044725a10005208021e50058448056c08b00001008026dd04ff2080720800065080011903e1b5001a07afd800ee080038b672d2c805c3573c4001e25e5c8003a0800a7f002034868608d5b9b000058803001e3e8003008a1471000088802408008c32991d08012081815100128c800c08000f108003ad01dbe5007ca659fc000e080319f00f02080160800b5d05db648024080004335dd748050,
  0x80754002c082234f000d9c80120802291011788801c04242000062f640c00247e24e4003c080c59b0004ec811608008f918ff2880ac08065e3002490804801c440004e03ac8c00d20800883833880811c2364b8009417622000483a0ef000780449a000a404e328007c0801a7b048ae0807a0c6644001208004450dcc2880760803571000a8c82120872f6b00002881ea0800305006edc80320801bbf008200801e0e7914001213d020001e0273740004080448f00110480568b22f0002202f24404c408001c104206480529b4fc0000e03a334000c0807d590009c4801604eba000240800d21002ec8802a0809c5f001fa48002080ed2f001ac08082080432500309c80024ba648001e1e9ecc006408010a516d4b4806208017d503ddf0801c0801b4f077da8808c0809aff0019a081cc0802beb0009d8811008211ed000098801608007cf0083948036,
  0x5fc2400b2080040f2590e0803e1e694c0016080454100040880900801fd300c79880c0019c0800268dbc1400f608020e3014de0807e08018fd036164865e080040935c988802c08074ab00fcb080400803cf1002310807202172c00140822cd900007c8028080025700f48c800608021e90009a88018080277301504880260836b9900044c8016080035b566e80801208000c50800119019885001204f4b80024516c90001a03afac004ed266e000965614c400040818b4d001b54802a18cdf8001852d178001e13d37c00361356c0006008008f54cbf00809817e850004e084efc000a080387d002220803e05fd34003c5d7334003c08003350486d4820a08d820023a08008290f7514808a04242803f6080733d00121c8010083bff30000b4803c08002e70b2674802a26a6c0003008005d10758a0808605ade400040801cb700f324801808026b30020648024,
  0x511a401bc0800c3100f7a481a6080013d00f0c8811208034bb00cf8483c808018e5209854802a080545f02aa10801e0bc31d9000004803a01ea20000c080a88f00aff8801e08006ad00d86c804e56da500008088eb530000a0802243e45c0012c52ea8007808000e925d08880381ceec800ac744780006e08003ad03749c804e0266a80024080033d11f8c080a8080cb29003410800a91575c0002b7d8e800240809b9f00019080f426db88001208001cd88ab5c802a0ce8500054080745d000a68800eaee234007e08069e300d5b0813011dbd0017a48d2e4015cc6888c04160822ae9000088801c6d6980008a1040dc001e0800e1d1d2b3080320802485000dac801c08002c508005cf00b6c50006183b580006080133700b07c8072100003dc1d508803808003b948ab9880300800d811d4e9880661f016c001608006f70df7d080320ac98400120dc11800a2,
  0x9de3300036080137b027f3c807a0a2e56900001081860837aed00073c8046081406f000198803008056230042d880420800fb5008334803808008ad010d1480400801a7d1d85b4800e080125f2c07f880460854e6300005481569353d001020800b5700f4a4810e03d4d001ec3ccca8004408678dd0001d08010a73a90002c59e85800300806fd7003f9881020815adf00043c8006144908004c08003f50fe790801e080007f08000c181e8a5031e549c48010848511800087b522800120c40fc0036890798001e031bec0012037118002228ee94004a08000430800047256871001808012df007100808208148790002f481280a37d4000a031458001a281a74004e0800119080016f00f339000c8951f000184b6280002402e7a80046313fd4000608000ef0432608188552110009c0800599003c98800c080a033004240805808012bf021c9080382205e00082,
  0x85759b00015c80240801b41103bb480020824d690010608082ca733400621bafa8000a08000971e2bd48012080022d00cde0802a080121d14c6ac805a080aaab000258804e02724c000c08017b903a494808608001010800161013109002e080064d023424804e02cfa00018080024b019e908078080010f080017503eac101dc07248800820db1bc00ea5d82b0009c1000013cf81a8800c080084101cb60801808004fd011af0801408011a70c566880400812b7b000228802079af18001801a96800400af6f800060855e40062080eb09002758802e0800059080033d0803c500c29df8b801b60800985003f34846c75eb2c000c08000d302721c805a080521f001968800e0289fc000c08181a90001cc8016080d7b1005148800808076730003e880369cdd9c00ea05667800b8080bff300130881220800ae5005774800a057060001a03d57400540800df30db4648034080939500024c8018096404d00000c801e,
  0x198f80090ba4768028004b0a8000c353e500018080062b3846c0803808006473a8b308058080018d3c52e0805608040db0083b4800408002a10a674c802018d59400180b870ad000004805e0d224004ce08084ef00c534807241c0400044065a68001c0800053031e00807e4b168c007e08004491136b880141a13a000300801307079a8080060803be100070480303c8a44004808008e900ebe4800401ef9c00a208072550002588026797224000608011c502ed20801e080f463000de4804c08000c50e658c801803eba4001808009ef00489c802c70985c002a3ecf00001c080189d0042488030022f3800a408022e5012760807e06205c00be45f768012008096fb000b888176080946d0004b48480080730300037c8006084e8ab000050804805f260008e080032900f51c803816db04005a47c660004001b6600018080006d0234308042,
  0x31e70007c550e180072108d14005a08002b303ac2080e035bc6001a21854fc00c007716c0006080013d02ba1080060829a400245d07140026080a65d000fd08066083519100006482dc0801c19000ecc842408000df08002ab08493d009208003a100ac00800c0803d37040cb8800408009430f6420802c38c0c8000c0800dc7001810800a17febc005408002bd02ef5c803008004a900c3248020104f54001808017e9097cc480be1e2fb800480800047080015123746900da080366100063480ac080099b00af1480aa080b465000b68803a0687240054cc20340042080a39f0098b8805448207000660827d4f000984801a02053000589d5d80007408024f700c998815408098c9003e70804201ebf404b00d3cd4000cc2b7c4001a081ab430004c080640248b800201fdf3800300ac1d0f000008801832abc800428680f4001e0800841001c288060,
  0x3005c005e1c0f080128cb25c8006408009ef3cdb608014065978000c096162f000020801c0800071080011505d9a900184fbb5800360800043051a5c801a4da8d8001201f7e4004c08047c302229c803c112134001e862b18001e08026ad017274804a48e9d8012c71e700006604897401543226ec01ca03bb48013808136b1000128814407330000220d16c403c8081d23f00008c805808002dd080061100b01d000608003fb2450d08006080028d7115c4801851351c00120800dab046e3080380800fd923b120805e044c7c007408050ed00dff4800a08308a7000228805c1a6b70007c080025f080030100f289005031a138001028f668000e0800b2d0259b4807e08001c90800481024861002a080661d0049cc801008008830290dc802406666c00c60848dbb0001f88030080319901a65880264ccb040040080161b0018b4801e023e50005c080cbdd0059188024,
  0x8000a70800449045a11001e0800a3d01d27c800a08006f70144608068182350003c080307d028aa8801203a18c001c380ff4005a080043f00b1a880180b8cf8003c080010108003a100fae1001a0808a19005fb48028074004004e09e100002406b6b801944c7d5005d4080c371000258817008345e30008a881060c0e7c001808019a301adcc8032080bb91000638800a1304940006080006550d1388044080055700b740802e08000fb080018d010c1500260800be900e10880a804968800160803ab70010ec8008b4eac400480802ae3000f34802a23d2a800600800593015748800c046d5000940804d330083b8800c025dd0002a081002d0001ec80360c9e1000380800bc3004de08018081e2050018d08006188edc008806138c00303d8804001a65eb8000a805b5d001500be010030c0806bbf00618880ac080351d015ae08054080ece900085881200800c410db7388242,
  0x241f8001208001c13fa8e480540800fef1a5344801202d528004408010b1001760800405ed880012080794b001c5c803008013ff0011c4808456d9fc0026096d40000a9f3f24007a025e6803543db43001860bea76300000480120800e9b034760802808002090546f080f8a3fbe000c008000610263e0801c08003d7026ce88024c0c4e00042202074001809e334005ac3e11800120808843009b04801208026050031b080720809ba7006e4c804e10000250f0db081143aa3e800a2080b9b7003da480085b9984005a04d0c00040080095f0f0240802408016e5020a188006038ea40062ad7f0800f001dab8003c0800fd10355f0803a0800dc9004f74804e086457f0000c0847401d4a800320800ab500b084805a08035e7002d408010118b6000bc021f8800ee08003b305940c80bca51ab400900805c890196ac82260804159000b8880bc,
  0x11a88c0036080010f08003e501fc19001e28d20c00f022ab8400286a2234008a030dc8000ca69b00015208114d30048dc801c08007090051cc846808000ef02d1d4815008024400502d62b400901e0ecc003c08538ab0001dc80d80802e3700403c80120801f1b008038800608013c302606c807003348c0048080006b25017c807a03a3a80036021a1c000608000d308001c9029441007808001cf014770805409d778004c025b30009208001191b506c801806e36c004201bb9800663c235c0028864984001430d444002e4749a800d42345b0007c08000b508004450301c901bc54c600001428e2380054080824300155080660801d0900796c80900bd6597000004841408030e500073c809608375b500031080a80807fcf000460801c080030101f4b880680802d89011df8802801f308001e0803c1701d9c4803001f64400900801d9f00a68c80ba,
  0x6ac184003a08000ad3c7710818008001eb041c1081c808000c77e414080e002bf0005141c183800260849ff900014c806c096a64000c5e163c0042080017f0512f8803408001010f96f08030080062b1235d0802c08005ad008618800a082277b000d2c80028cdb20009008302530004c080720c005c002a080c385000788804c3e0df0000807fde000240803e570047a8805a051f64001c08131dd00048c801a0813c43000218805208024cd0328d4804a1898c00054d83ce8002809d818003202fac4002403075400300813c0f001e1c80d8089c00100002c8046080068310f200802a04ead40192080293f00ee08862008003130096c880fc0316700016080011b02d8dc803808008db01eadc8022080022d02367080060800287253bcc803e08014b1059a08807808030c7003a88800a04bdbc006c0276b4009608045530023a0804a080378d00dec4800a080020b0269e8801a,
  0x80e963001bf4801013911c005608015d71210d08004029a7800020e9d7c000a080002908000fb07b9310162522c0c00180800c5b002934800208003f100a348801e2e151c0022080c499000378801a080038f0080d48058033dd400660800679009df8800260191c001602c6b8004205283c0018080149900e004801a076bb00064080004342d5d880361d78ac00300809aff000cfc82f002d95c015a080371b004038819a08000fb0d019c80d202edb0028c0800f5304c3f8806208008ad14c77480048ec29c007208003e50b5278801a09774400b2db8a900038080013708001af087921002e08036f7070734801802841c00380800679003f8c801ec95408000a357ccc0032081c1390001d08004080335b04b918802408000710800133039721000899ebf0005a9dc8a4003a0800be967027880840377a000202ddea0000aa32594003608325630008a0800e,
  0x8030fb01454480420801a35066c18801a08001c103d88c8006090f129000028800a0800e7101efb480082b04cc006a2e85a000623d726c00824842a8003e08088030002b4801208058ab00ccf8804c0771600018143d30007403c0e800040814521000e408092080016109cb9c80cc080169f257a5c82c40806f1700051482ee0800a7b00352081020cc3c4001005ceec0018080137b0680f480ba0805aef000c18801208005cf21ad4c8096096a3800600dc6f8000c0800ac1012b108048087e5690000608014080384b0287c880460862add0001ec80320803653006b188094080288101c3e0811608004193d8b9c8042080023b1f4f9080180806ffd001e80801674796c003e074d98002e0801afb00f2dc822a08080030030c883660800af3017284818c08028f70029fc800a01e93000ea1810bc00300827b9500029480300800059080010713ec9d00027028a8009002ec7800366317740018,
  0xcaf7c002835298c00501156c400ae510cb000be078324008a08478730001e080660803fe9000b1c801a08015b50069e080b8080017f00eeb0803248fd3403b408003a903c2e481b0080043f6daec482b80804207000fa4807c056e2c00080963ac001c0801f490018848042cb60d00008082750f000340804c3462d80048080098912e418803608003b905c7cc808a08548ed0000a88006187aac00380801871023e6c80220800305108918801a11a8a4003a0828e1100027080620801e0b000d0c80640c8ab4000e08023090008f8808808001cd05ea88802c080024b016d20802808004e10dd2508006080015135208c8048369c84003808005aba71b2c80063a1938002208033d3004dac80481dc8ec0224080648500567482800760a403c001b63c00060cfab0001208012cd137634801a032e58002a08000710350d480c0080029305519c803408004ff0be6d48030,
  0x800527006b1080260864d6300008c809a081db090003f080380f3e80006c1e8968004c022e3000600800745040650833604bbdc014aa94850044003e7b00090080062b3cca90805e435dec000c0b4384002c0800dbd0094dc80060800043080043f09c0b9001292641c000626e9880060026368001c080059500a170801a080151722837c80228f5e78003208034d3000dcc80e808001a30fb25c812e08009ad0036e88028525d08010e080020b0354548002088bd950000f8801e080062f003844806a08001cf115e18800208257f500025c809c6a582c001e092e7000ae2a80cc00a0045d5c002a080015b015de08434021c2800fc080006507b40080420801aad04e56c806a081548b00022880060800f5900111c802a08041e7044ec880c60ec8ec01400800fef00116c801e080091d01ea0080280800065080026b023731003608001fd080078d00b6350062080319900278080100802a010420608032,
  0x46ab98000608002c50c4644800c080031d22fb848012080041904308080027f130c0028080244d000e7c800606e22000060800a2100444c8050082379b0000a4804e081758d001af8803007f558000401af10001808e8c0003c01e498009655d2a4003603a8300102080040f0629948012080a9c100be38800e08049d30067e480c008006cd0021dc8312081a0a5000208803424eca0002a0800305014fac80925388380004080739300a1a08012080016f080038b01f85500380888ae90000c482220800611893408837e0f7294007002e64400200860e8900004c800c08003fd003bd480a620df7800720800ec3001404803608054eb0024a8801a0809a7f00df54806c080078d1a4bd4802825de2c001e0d3920002408065c50068588006694d040042100003dd45698801e10f284007836e8a4004848195c0012080007fdb1ed88032277504002208000470800653075b4100a8,
  0x87f4ff0000a88056080134f02a80c8036116f600018086bd0002a55cfac003c08006f1039fd4801c35583c00f87b69ac01ce2b4f60003c08045130041d88198080004f02fdc88070080003d08001cd14fb390104296c3000160c2034000e081520b0012c88034080004708000670d12e1008c0800b230042b88064080016705f640808a50721c01689b1d8c023601a110006a1e86c400200471d40046080010150bbf08030022290003c0801fe1001248809e0ded84019608001fd00b3d0806c039e5800200859d800180eebf8005e6d53b4000806de3400e4086db1f00019c800c10313c0028080c2bd002f948002431ca8003408000b3080019901dca1002407e5b80068080009701e50880360800fa706b4748072082f933000368808e1c2b34001a02a69800300809cfd007a988826032c7c0008084cb6500005c80486c2084000a,
  0x8007f7028708803a080062b00caa480ae14d46800325f5bac002827f99c0044080033d01444c8058080b131000324809c5ee0e4014608000b5013df8801c08018c10091e081f8081cac3000f90805c5659d8004c08000df2068e08002080510701f45c801e0a1620004c0800d7902a6188050080011501d1f882705a5768024c08005db2abe30819008002a516233080260c18bc002803bd540006023718003207bb3c001c08013d9039e948002080002f08005b30a3649001e1abcf400100800b51002724806224fe3800b80904f8003e080cd150001fc80040800347cf5c1c80b001bf64026a0800125010dc0804608001a5080049d01095d002a0800a3902a960803c08003ad150fa88008b552c8002e03036c00960a9230001876752001ac0fa438014e08005e73b495481021eacc800d8080052f43b88880246e9850009c65272800de08058d30037d48042,
  0x82d8530000908002080249b00222480120579c8002208010032681648020d25d64001808002c503d8648070079cd400a21342b0000291dd74013208004c74b660880041a3ac0009c080366d07b6d8800839f0280016080023b00f6cc800c843bdc003c081a1e300126c80bc0da4bc004e08014330bce18823a43795400160801ecb009b28806608cf94d00005481e80800329005e4c804ea158500006ac0bec002208005e705f1008084a9300801b8036b78001c08004eb01e27082cc254eb8000a051d8c0044098a4c005a0800161080059900c15900280800ce3003978800c0309000030087762900012080b40396d8005024f4b800d00d60380002080011b08d63480a65a3798002a08001c936d4f4805a08005770736e0800c36a45800240805c0f0051c0805616e394004e16f70800d00225d800d28541fc006e,
  0x800293013f988192083270100033c800e2758d80042080981500e95480309c0dac006a029f100024080b65f0001f8806c0810127000990802408018850013688042081143500059480e0226edc0070021bc4011c023194021059e81c00961d9bc001ba08013370150b4815e0800655002c50809634798c0022080035f28ed20802a080254301bd8c800c08007bb00234c8026082ac25000118800cccd5b001780600600018080092f06ce1081160869239000064800c0815ffb0000ac8010081393f00192c8048275f4c00780823789000b7c815c1f568400027ce6b000b80801b3b000f6080380a3430003a080d8d700054c81e622a9d0001e1fb9e4002c1cd8dc006089d25c001e09dd200060c38b60000c08008f519ec38802a0800a67283b1480903b63bc008459b03c045a0800bcf007a88800e08001a314998c800c0806c9b000ab4803a,
  0x8002d7008ac4804c080042d007a94803c093f29100003c8078ae5fc4017008000ad08001cf04ed0d005e0803d190003f08116080724300a21c81121251c00222080016f0c1aac815608000b306bf70800c4664e8003008002e3015618800819c508004003aa5800500801d7d006008802e08040870122dc806801e3140024ac27f4001e0800293016be880dc0803079000b4081c4080402b0176988024080023b0083b0801e08645e9000034803c06033400405948dc0276180000791e5d0810a02f294027c45442c00f40856ad3000114803208005cb0091d8800c0803f3d03aa2080400800e7d00282080360dd64c005008015490c12ec809008047050015ac800a2c3ca0008c3d9c78002e0802975001764803c08000710376ec802aad232001f4a18da8003c0801f010023008034082a2710004688164060fb0023e08018d101bc8480080812d510015a4802a0b123000b20c8c1c00a2,
  0x800fd3015508809a080153700303c8012080962f0002d080681d3d40001c3661c80024081b8930000c080020815f7f00026c80040801319007b3c807e0800a3900cfa88090080521b00088881520b8e1c026a031f60013eae84bc00520804ab1032a0080140738e800164b9c3c0030080006d08e9a4805c05024c00485c069c001c08003d1b6238c8060020e14036208041150007b880be081fc970000e480261000043046a808046081511900039c80420800a971725908074c50258003a0800d8102ebfc8020239764004c080002508000475a04ed003006861c001a0811ea30001288028080248503c01880e467a910006e0800be90c60c481b4cb5cbc020c0805387000764801c080074f0f3da4802a111c18004e071a0c006e08009070e8a30802a0566fc009c02437c001ecef63800180803991022e288046041f4c0174080747b00075c808008656d700019c800c,
  0x802923001dd08030080035b2656b0806208001bb0151fc80480b9104007008002930cf74480800803805000604822008004c702d39c822e0271200008080003d08001610c391100280800b930c4a408026080daf5002e94801e08018df165c0880180803be3001418801e210c4c0024080035b0149bc800616ecb80010080075501dbc8809e78184400460c3390003842bba0001c085cdcb0001c880320805b9700614c806007543c00f008000ad02927c827c0db9140208080eb0700309c809e0800c5b133d20812a15c53400300af95c000c08a68df0000b480620802e2d00403080366a5b54003a08100fd0000f08048080011901566080300800355005dc08032080045506b1ac8066193450001c062fe80078069078003264f67c0022080045d350940801a058a8400ee087a58d000030816a080085f0079f4801c0801085008acc803608037ab002b0880480b67a8001a06322c00c6,
  0x221024001c0800ce5007134808408003c7503c34802a0821e8300084081dc01c8b8022008143c9000c4880180800779004a28801e0e1a2c001e0833f8500036080683b5a50001e01c70c02a4080025106000c812208024d7000748803c0400f0000a2c312400a208050fb007788802a94793400060c7068001a7db06400120800a3904be8080ba080085300cdc48006080050900c200801008005c905bfe0800eb67d840166081295b0009188012020cc400680800fa7014a44800a0924dc500003080800803367004670803c0803a15003d288088080025705b9688294025a4001261ca67c0066080009d049ed8800893b248000c0808939002b008036084e829000094805a080059508008710034a100cc080f2690004a883d60818a7b00023481f208001a519f24880261566d400182d94dc00069eedf0000c080089b33d708800a080b827000b64802a080074f00c81080080293200028,
  0x8003b90065fc80061f964000c6080159702c354811a080626500de8084088890d002e091e93000840809e8100043880020a2ebc004820d0ec002e3886c8002a084db1900006c8026221ac8000a019a64001e03658800e4080150b022e00805c085f87b00002880160800de701c2cc802006e3ec0010067944000829aba4005e0734d0002408001cf0af2488074080005302c84080120800e5d024d7c8064109df40012081ab002d205a704000608061e1000400804001b780001a65135c0036080035586ada0801c08001c93c3a98800e028994003c08152a50010c4814a08740e900008080f003862000e407bc38033c081af8d0000a0800c0e6f1800423bd95c002eda4438001a08012b500427c800a0800011130ce0805a089a31f0000b480cc05f5bc000e2a26f8004c08c6d6f00006080247a31180002,
  0x9fd6cc002e080033500bb98806eb0620c00880805ca70029948012084d0c50000a8809c08d314700003080f20800a3974d3bc8124019ddc025aae86b0000a0801b23001c8c801208022f700b0e8839816e72800ac08027c10462f080f008dc90004a080024bc9afc480ae0806e950184a08012028c1c0066080010d080033500fdf1001c06b238004a080003da1a0ac800a29fd90002c080467b00104880282528e80078b98e48001e0808d0100978c8018bebb6400740f256400460800a998ae1d880ec080048b11ed80832a08018ad0016b482380800fb510dd54804208001e71770d880f2080076d03f37c80120802c41002290805eaf4064006608017b30767e8807e03224400260808cab00dae0805a46db6c000a07de680006080006508002dd0760bd00b40801d1b001fec807228074000861b5024004c2cfd0c00320802f83097e98801671799c006c080abf50001d48074,
  0x1bed80018230d68002a267a6400dc080b66300047483fc08000df08001af133ecd008a74d0f000ec08006651f0e9880120791cc006c0288ac00c08cb67c00466787b0008c080060d2254a8802a0a180c002213dfa000200800293080040f0086610058080018d08709080380803491037240802248ddc4003e0804787004d80803655bb9c003643bcf8000c080069d0df9d0802a537404001008003ad00d6448192080083f085098806213f474003c08ac8c100001c8022b50b180060cf6648000c08001071c43a0831405439803880804a1d003bb8826008007c919d9a8800c021cd000160802303001ecc80140801867044734805e08024050bda80801a8b38bc004c08000ad08000b3229945004e080004320fcb8807e03bb7400080e8bbc00520803cbf00af98800875d8b8000617fb6c007208001a3020258800c080eb5b000f10803a063c0c0014,
  0x80316d001fd880400f3c4801226ec12c0070058e6c006808005d500731c8040080107b185964843a0800821009970804650fdfc00500800b6f27ec8c802a2331700034080008b04306880126f702c00120800565332ca080980808ddf00773080282babe0003808006490058d080280ce820000e0817c570005bc80060800c5f0019e8803451bfd0000c0808483002ce8804e08000e5080026911108500a8080306700183c805408013ff0b0eec836805786c00120fdc7000521b3bc4001e08006f73c4c5081ee08018c115d5dc82462130b8021408011a104e78080120800617005c1c8018080a17d000a7480920816cc10001b8808a080083f0271048016073848007208002ef005a0c803608c55f9000018805a0800815001f748002a9f4c0001808089fb013fd08010080103d4d6bb08020080354100d3d0804224989c0036080013701ef40806604adec009a535a4000c03fe1c000a4,
  0xa10c4021e0800e59004198807602793c002609709000160800a8500c26480300806c7d0023dc8020093f4c016008009850042fc81aa04b690001e080065b08514c804a080016700d000804e08fdaad000034801e08090af000e488016080477d02dd1480120800397270eb88026027d9400306907dc00663faca0012608011a500155c85c8082e0390001448038081254b00035c801c080961f000cb4800e21f940008a080160702281c800a296238004a068dc4000a080509f007a708018080050300d2c0800c0b37180050080d513008138800a0c8604003c9ae71400020c515800160800f59001c448062100018d042bc8803413b4e0009e5dd91c00060801115042728804c0800f170894c08152080d979001ae4803c1a7dac007e0800ed1002c98802212a28400982de60c026a08002a500a7608016022044005a08005bf063300807826bcb0008c,
  0x3fccc0002080023b8ef9188034080368f0157b0801e0801db703d224802a082ec00038080377f00dcf0808a08082df00179c81ba086c35f00007880da01fabc005e0b98f800260806ae70002e4804608002a5080038f016081000c0808df500bc888056082f63500022c80221ada98008a06903c00201a440c001001989c0038080f6670018dc82040807d09007594801c08004a31d495484aa08000ad62a600801e0802d4d00240c800808000474f471480b4164edc00660da7800060028cc000a60805d790086ac800610f33800021dccbc001608018c1098358806c8864a0003c6f6fd8006c080040966a8f0803e08017f5013ef48048228cf4001e08002a1022978c01c03a650001208002331141bc804e084ae0d0000308006019ee400a448457400a608043eb053910813a08010f1002294803c6620e40034080015b1f881c81520803f3700f71880d2073a9c00b8,
  0x8002e7005d48804465b1f001ba080be750008ac800e08003b3003f4080580800095080037307047100560804adb005c74804c01ba5c002c081f12d00070480600e80dc0010080016f10e924801e0b4ac8000e0806bbd000bb4803c459b54007e08021c7000b68805e080085d00a464808a08006652f81e88150080092b1bffd8839c08002d734a5e080d472e01800a008045e3006ac880380268b800040c1740001403287800100800269011b9880480800517056a78804e46143c000e080141b28d6f08154081aa67000408800808082070020c880640800a99014430800205cb5400b402abec01e60800eef003bd8800a0800ae700693c8008080025906a19c80100800233019674802601d5b80024080017b1a1aa0802831be7001100809203005c3080f0080d1bd00311080280c3f00005a3b9c64000e0922ad3000010803a080a10b00b40c80e6082be0500017084d8055740000c0f64980036,
  0x8180a90005a482ca08d54800540816025001ee080301f388000b20806b8700162c8050b84e64001003c084000801c414003a08023a70223f880181e409800240800233014fa08096033fcc004a0800191010de0804e08001bb0380ec809c1307e4032e1ffad0002a6e6754012262b568006a0800aab00a17c803095b5e4001e080003b05194880682b5bf80034019710006cd0ac8800aa08012d1059c6c82b27cfbe0004202d34c003c080c3ad0010648018081a32d00016c80300a1dec00b410ee24001608003df60c7808030083005b0001e0803008002b308fdc0803e02e2ac0004126a5c0006080010700de30802a080208900171c805a08ca28b000018805c0800db70035b081aa08421f10003348276080258d008930808e10727401ac1bbf5c000a147558004e081b6470006fc80240800de722e744803c082d48500006c80ba,
  0x19c74c003e0aa570007ea058ec006003125c001208065a5002ed0804608003d700728480660800ae7961788806c08004a901c0e080c808011a50343d08132080115f00301c80fc08045f700080c82100801efd04600c8016080028100b3888044057b6000363b311401740800599010c6c825608005b3bb8a20802448dc9800480f45d8002c080138b00329080d03001500002d78b34002802177400360add3000b401de38000c080077301d970802012199000640800be1001b7880080f4c18005808aac8005a08046f9000bac802a080d32b0003c080308d726000140800503012158804c0802fd10008a0802403c708007803f318008070ed5801d2083d7ef00053480d80801f0100102c801e028938003e3d8c140030038c0c00944c8bac00729e3550002610007d30021ac800cb1cd9c0076082feb70001e080c2,
  0x1a6c0002a0222140072c1f0d801f80ada7ab00000882800801ab903f9d8802610000530c50448004020f4c001e0802e570011288096080e50700020480740800c1118b8ac80d2085ff7500019080120800f2901763c822c08085d30006b480240805aef000564800e080210002408210350002f88048080fde500240880308f90f8001c50490000d40800e210267c880ca518bd4000624c6a8005608042cb00200c802209e238003c022b9000027eedd40046080109300a1408032080050301453c81900800e5d001be480300800d1f0a0d6480b00803571004504808a1f1c9802dc0808911006cb082d4080c029004ff8801e01d82c000c0802f7d00945c806208019a905f930805210000477ded94806208327bb00027880188f25e8000a080451100036c804e07a5f801740820c770009c0815c0718680054089684b00006080260802383005e3c806a0800755005ac080140a53b80016,
  0x4808400240803e33006504801e0800abd18580880302aa03800840800449543210804e082b3370006248002034990000a0c678c00720800e2f002538801e0809a61006a5c80189e74140018080156710ac6480140808477000af4800c0806ddb0079e48004623cf400a25e83f00072080a70f00027c8050082c0d500005c809a229fc800240812a0f001890801404a728007c0491d00006206bbc000ea71c9800a20805d65003aac8016082187b0001988098080024108004c1008d99022606cc540030162e7c005c08017b31fcb7c8024080069d00bedc80584b24b401640800fd10013e4831608063c500e9b880a82dec28003c626490006c08004bd24a33880c60ad69400ae2259300006080bfad003d148056151f28005a085a71f00007c804008048ef008c34800208000b30800167169f41000c81b788006035b2c8002a0801b3b0009748016b3e4880014,
  0x64bad40002080085f0cda388058256338002608101ab002b3480280800a4904025480202f467c00c0080065b60fd648054084a54006007109c012a0800b890024c081282e7ad00054c22778000c0802c0f070bd08028bf3fa0004405feb800c0019b88027008010390124e884740802a2f0239f080d601fe240032080022d081980801c033c48001e080007108e4f4800c08004bd1d83d4804e0801c4b0018d8800c08097c3005f40803008005f348d6e080a408038e30017788060080028d302bb8800a1186a4001808fa54005603ba8800a22f5b7c002804ec0c00264c0798000408038dd002700801e70761c001a3d9cd002285b394004560a8b3c01aa2da1c0002808000dfc452d08072080e1fd0001ec800801e94c00760800c950060f0800e0800305043f3c8016696c180012122c34007a022130000a,
  0x1955f0005809fc00001a0200cc007c0801d7d000d74807a910be0046251173c02be0819675000620801e056b04003a306810003e0800c83053efc802e08001c102104880d208034130104dc800c08000a30160748098029d9400640800683004b9c80080800c5f0434e4802e080177b06c618808408012530267f080180441c0005a047c4c001a9505d8000c0c3ac00064080340102752880600800a85013278804208000e9d12014800e0808c9f0005a8809679ab3c002e3177f00006124fbc005c085a6110002a4802e0800ce30018f081c208004c700b994876208002770300d8800c0800c77433050802007dfb0003408007c9002d48800e042bd400060944c00042083e8210002e4803601b6d00004080009d1352e88024040680002c0818e33000428803408000173f00c0800e081c5a300140c8024082be79000104807245ca48000608003590060f48070,
  0x80468100c91c814809ea84001e0dc6e0006e1a4eec000a289bf0006207a69c009a0801bc5002f2883e00d341802400809725009038802a083acab00012481ae08077cf00484880320e8f54006c0800133044354807c090624001a08005572332a08004080bbf700037880069e16b4000e08046e5004630801e03a514001208023a7012950801c080042700412880180800dc940b318801209393c004202220000740363e800dc080563f003c6082b8080def1001ef083a210523400fe3582b0008808001f302d1e0802a0ec99400ec0803a15002144806a0800641156960810208024170372b4803c8fc2ec001a08000590a30d0809c031748003c9001c00006080006b66da14806608001d30d28a8801c0800a815c0670800201b04c003008043b500053c801808013190024ec803002e33400663d8c50001205d7540016081fc090007e08038,
  0x13f35c00b0082745d000b54817413c42c03a008000ef033a2c801208001a3277200802a01c944001475a24c003605e258004c080004f073c808018082d27d0001b080140802f090004e8801008001cd0171d8804e080080504218c807408006ad002ffc80d0030834000c08000c1101994802c08005f30d907c80360800a8b0074988006080067906c194804c5991e4003c0806faf000aec802c0803347001a0c800c0801763000a3c80040897b40032748c30002808000fb0351c0816e0813e9b0004ec80de04e528065a080d99100063c80420e1210000808021f501c72080760800b8d01dfc480f2022eb0002e080819d002b14805048a604004202a550001e051b8c00041f3f8c001a08ba6cd0000388004080033b332af080321d7404002a790f180030637918007e3d99ac001e06ac400028614970001a25736c001e08000590800067114401002a,
  0x804d1b0230c081b6080955d00551c800a08027b300324080244b6a9800320800e7d0381d4800cc07b8c005208013693fd0088048346338000808005d104740880762ae43c003c3c62340018c7ed8c00780862a0d000024800802ebf4001c0800071103d94802a5b6038006c080040f02f94080140800577005398800c229280001c0800b9b00c468801e0a797c01160800bf50080e0804808006b9090f10801c086bfab0001088036080025702d48c809608034bb020280827c1048f801da08154430002c4813e05449800900809c67000b88802602eaec001208002d702ffa88028b82a68026c08169030000a0804608065c5000564800e01b65800240800595008110803408001eb52a298805008029e9002e48804e034544001204bb780060594f08000a0573fc0006268d8800260804c99003e74802804188c004ab9a778000c086b3830001c0800a,
  0x8029e302df0c80f8080052f144ba48336b58fe0025271c83c00e808000c50285b480300800fa700428480200802ea5012c8c80160bf76000620bfeb4004608002dd155a9081020332f40014080774101729c800608057a1027ae8803a378e040008b57aac007008198f5001e848060038844007208001371387508242b198ec001c11a174003608040db00d878800208083a700124c8006d74e9800765d909c007a4e18f80048084ce9d00003881a42855e002aa080138b07662c816407b91c008e03c7c8002a0800161d16cc4808a08002ab127e00806008024190024c0801408030d7011458802a08052c7001d24802a08022b702c6b080b20801b6b0015cc803cd97574003e0b1773700000880167273a4001808007377a6c4c803806b4c4007204bef8000c0863b5d00005080cc08066d10150c88240028e3800469ead2c004408098dd00025c84f2,
  0x9f711300000c80440811f6f000644800a0801d690a3b30801202540400da045f68005a0f53cc002a0801aa7007490804e08005fb009f64800408027af05372480140801afb002d7c806c02182c003c0800cb30846d4804025014c02c60b7178009c055910003a08708970000fc80fe08504310001a080ee0800ef929b314803c084f1bf00003c808c6549c400ee67b8e8006808ee4ff000068801c0800a9700c21081401199f0005e08000430710048008095d74d00001c81020800035067fc0805208011d103c60c80060332d000b608001b708002230097cd009008027c10196fc811e080c641000ac8805408000c508003470168610116080644f000df480700801087003c9c8024080011500ff3c80800813e770014e480d2080455500b408802252caf40096029028000c0800295c68be08060204720005a080016f85947c809808286b100012480489d6c84006008045ad009c2c802a0662f8006608022630c58548028,
  0x80e8bd000e288062080059f00787480b408003cb1ccbac808837653c0060080385f017acc80bc0870a650000d480060801cb50465f8802e08000e90abd5c801a0801279095d5880660671fc002a179ac8007216fab4005419075400c0442f0c00b21ff4b8015202f0e4008e022fc80062080038b05eb648054080c17900190c83fa5053c8006205f294003c08056f3003b9c800c0403f4000608008f91af34880700800ce321fb8880d20a0b54004804818c00240801a230008dc80740802fc300b18c812687635800160a63ec00680800bfb004f6c804e08000a708311080162dac74000e08022090fc998802a0811aa1000d3480160427c8002a01bdec00c60781c8008a0b9e7403660800a9f25456880545b2cc000380800137167830800c300dd80070288e8801620c05c40290259c6c003609d598002e,
  0x7734c008c08005ad0288f481f208000830872308016080357d00372c804808021850ba7bc806e08030df0445d88046019b3c003627f0c0017c05f1e805fe080934300069c800608003370087c08032080a29100019c802429a1c4000624d678005408045f50050e0802e8569d4002a1d4f30006c799cf8002c080062b77620081140817a0b001838801608044bd00060c801e0800445433fb0803008011c50c1a70800e05a55c0072080016100ff1080540801c33031658802e0e57340006080c8f9001b0080300801727012f6081163b617c007c081848d0009fc80e61772b0005e08337ff0000fc803c37d51400fe045e800096327b44021c63280c002e08000bf03384084080800095032eb08002b1b29c0016931c80006e5ab1ac005e0800773006af880020800b2d0411048034080006b080006d0307bd0006086fdeb0000308050080089f138d70802e080f38b000204801e,
  0x80185506cc9480f4035cf4026c08007ed02e13c802e080037701eb28800c0801b0500a320802602fbc400064b32d8007e0802f4b0005148004d23594005427014400240f488400bc0801ac904b524819008005575773ec80080898b40082099a9801260ee74c002610e2900006d29a94003408000e5029bbc80200805a7700029c805208023510016988042424d34023c0804207005fcc8328034f44003230ba38005a080159128f49c8046080089f006888800cdad7b000060800a21032f948018080164f01fb8480140801d5300bda480300804717003df4819c08012b300b484803008038b704b7bc80d20804c5701653080b40d090800680801139003c3880e41f673000104b68d000020a990c001e05fff0001c081102d0006a8804a08011810030a4800a0a245000080800f59001220804e08021af000aac802206738000060800599002ab48054,
  0x8ba931000060802408000d3080034702c179000c6ae480009808004692179708010a5b310004e080004904263c80a40801af30efa448012c4b5f8001c3b83b000b0187eb000100b1b70000809c7a0006a0de18c006823292400a208000df08001a5090449001e0214e4002a01d188000a099e30500000c80d2cf58b0005c66719801f802991801e00811c7100096880520800971056bbc804408001b1a110a4812619a3f0014a3fab0400e8080871f00057c801204e738001e031fd40044080159700a7448082080006d080028d085201003e082a6d10001ac80d0068574002a035550003004c95000cc0894480006080026b00acbc80120800a8b004548803e08039cd0152d48016332dc0004408000bf08004fd01ffb9001c1ad00000600c024000505c8f60025c080108701a20881880588680064080011505a8708062081dc2100056c803c,
  0x800137080017f0206e9002c282c700024274e08007c0ac47001d046e6b000ac040b78005008002a1005bb88016080006503b154800c0800779b53b6c803c13e3fc00a46e35e402144ede3c004808003fb0112a480ba080002f0e6dd8800208000c101b47c80d208002810067c0805a080055d054c7c8048080094f001a248006025d3000160817ef90001a480140800a7f16eb448094080051b02283c800e64a03800120801c4b00240480540c24e1d000004803095ac1400e835784c011601b3d000c60a7b340018a5a5ac001c0800af309099c8042085601100031880241a0b5000423c846c000c2ba7fc002a02ce80009008001f70994e08002080017f01ccdc804e0298c00040059f40009272e89c01cc08000b505583c843a08007616b1c5080700802653009ed08098080017500fe008076080669700195c807e0802273004518800ebd797c008e,
  0x3360bc000a0805ca70003c080a80801741038730801ab6542400be080009d0cda4080545f64d8005a0801aab000cfc803202e880009c0863ded00003882e80e516800046e3b5005660808ce301072480120802f83057880803408003050485e880cc08003fd0ce580805c01db28000a080109d000ec480140801cf31a9a8c8096080016701b260802a0801efd041bc480160800c410013208042080041b08005db00a4c5002008021730c0064801001b90c00ae0802b3f03bd60801e1e2064001408024cb0f40fc801608002a504b9f080d808006833e6ca08062080024b787844802e0744c0005408034c9014a48800c8ef080005403c2b800e00806c2b000ab8804207354c006a0210c0013482a288028e0832b25000674805a08012df007108800c1c1ed0005e080062b165ec481e69d9188000e0b9efc00460800b157f07408024536dd8001e043f8c0014080351700066480a6,
  0x8378cd0000cc817c67857400ba0801d5d000ad08190080061f0046b085c408001e717ca48800604a754003c080075173e0248012080073701c560801a559474001c0225fc001a221200004208003132520f48004b92b3c000c08005a701782c808c0818b1d0000dc802a0cbff0001e0801367083294800c3078c4005460e39c0022088b900050056c3000300800cf10b44108058080007f08001390fdb0100b0080332b06a4e081f224c184010c08003970cb8a480f2024740011e0861e23000204802a0809f3b005730801e58d8ec00140800329019ba4809a0801c8d0855a8801a08803b90000648012164fc003e2480f0c00b008acdbf00001c8006080260b000b308036183dfc00724fd3c00012081380100148c801c028284002a4065f000140809ded0001b88046beac94000c49a5bc00260800641002dc880040805d0b001110805a08096d300345c8074,
  0x26df000d2080128f0014f4802408000c501b774802a0800e950a5930808004c63000120803ed7000554807e1bf9d0006c1bebd800600901c5300005880e23907bc001a08006fd031ba0805278dfbc00988f8bec00420952ca1000028801c080003b31fb3083ae0813823000b7c802008e234026e08009c700208881b20b61040034080c9bf0021848008080085d0d978c8010080014b208c2c804208000890245b8801432ee70000a08025cd000834800e4d91400060019a00001c1cc3680002080044592d344808420a644017e08046f9003b4081d00800709002d2080400802ccb04cb60803e08004c700598c801e12ef48003c3f98300088080010d0eeb60801401ec080066034cac004802bab40010db531c002c0749540028080496d00063c80060800f430134e8806208003fd038d14800a58c5300018d77000009e0841fc0034,
  0x800599012bd08074087757b0000b8809408551150000c0800208019ab17d22c802803a4c400080800b2383c8e4800608001e700c430801e08026dd006e2c802a08040db001cc0805408030bf0012b88018080b8f7004c28800c080012508002a501879100280800191371400806e080fe41000d84802a65191000889efdc000180802bfd008d30802008005db2f8d50807c0800dc9003738815edb1bbc005408a056d00007c8094080036d009e3480120811f8d0004c883fe08000f108001c914e0c5004e3953300004c03648007a05f37400061da5d800344b4da0000c02f298002c0801a05000c708100413df0001e7855ec000604d328012e0802a010039ac80069bc780001608017230aca94805c06a484001e3030a000a812ceb001ea0804b1300468c810e08006b9028aa083ec8160b8003608115f1000bbc804013ee34004408002a101f6e4800a3b5ec0001208043bd00141c8006,
  0x8008db0133e48058084780f00048c814c0805d4100071c806c024b8c0066a522880018080020b262918804c08000d315d650800808000c108001250dc7c1001608001c908001e705cf1d0014080b9c0022080112d005f5880540812a510042008024080061f0422b8804ec97614015c08001390edabc8002080ede5000260801001c2c002b8081b72d0018308116648e2c020a89e8d0013008000df3cca508066080075700d23c802c080026b0095fc80243c9d9400481b2d7c002403682c00f408027b900138c81280800761004dcc801608006a1384ac880620800d2b002344800c0802a73002ecc807608027af02874080980806971000af0801208026350488a48028a5af74001a0800ac1180778801c080011508002770279f1001e7c0374006606c978010e54dbcc009c080033501fc5c8276080570500070881d4080121d1875c080060878640026758608002e080024b02ebfc803808369130000f483760800185080028303b7910030,
  0x1d626800b03423f8000a08000e301755c803e39b1e8002a1e85b4001e0812b570002d880040800b2d02eda080320801c73002b9c803608003730395f080a8080566b00cf8080780840999000190801850d6a002c2080018500f8348008387dac0028080038f012684801a211138003a0a5449500000c8078080119b039edc80080800665163c6c8118080008908002b30404ad002a2978d0000c02cce8003c1e1d40006e080546b032fd480c6d9eb18000a5c3d5401165d7bb801060825bdd00089480e6080127d14264080700800acf3bac60803808098b9002ad0800407b378003208649db0001248076080b9b7000228800c080026905358080bc026fd8011e08012c1002fdc81dc9738d4012ab33f4000c6080049d00ca4480c00fe70c001a0884ff5000080807808014a1341030802409f5f8004c081fa390000f0818e2e4824001e02120800106bae58001a,
  0x8012d10059008118049ad00098080214f00e8a0805808000b30ada90802608001913d232c803a0800da30f9930800e5654cc00060196e8002a0833bb100026c80520500d0002603f23c003c0800c950025e480c008008bd0077a486c026e33c008a0800551005f3880240801b050010d080880803a510045608012080e3750001148078021f3c000c08024d9012cb4800c3882b400c0080006b080007126fbbd0018b2d5d40036100000d080002b2b8781003808158410000b0802a1027dc00524cb048016a04019c00100805f35000c6c80860808bff009818800a7137b400060800305080031d00d279000c082855300006080062bc38c00b608a42b7000028803a0805f77005754807a080003508000490b9f01405a08003c700b39c806c0c7a4400fa24618000562274f400880801a7d00be8c8054080199700546c83300801e710031ec81d65663f000640b27280066080bf7b004464801a080011b0d21888010,
  0x8002f906174080142046c8001808000df080018d19f929002a093b5c0004ac2ad400420802531025ff8802c09155ef00001080b40800d8d002638803c0286f00024080013d13b7a88046080451302c31c808c0804135001784842609f533b000008829408179f5000770800c09296800122bedac000a08057a100a9e080083e80f000280800b6500c6c080d205ee84006e0bdec0005408517800900e95a800166598d4003e1838300148080094d0021c080680801cf30023b0806a02c934000c086f325000114803c080f2b3002cf4801208184c7000d98800c0800b11a998f080083da540001c1046e8003c9cd950001e0405b4001a08008ad021da0800a0f2394080008000a7062e54803a08015290083b8804e02aaec00026e19c800040800527015210804e080094f1344548020033e0c00280800fa3071ba4800e080134300c2f8801008000c7024ca88044,
  0x811bd50001a4800208055510044a88034080337f0004e080ec081e5bd0003e8803c1b2e7000220800e091f413c803602f220039801caf00022080033b0fc0cc803208017d5002a38808a080009d080011b14666d00b808e896f00005481620801cf90009008006ae1fd4009e080058f045f58800608030df01525480420a7610d00000880280809c7f005dd8808c6f9c4000e208019a9000dd481c4080d6c30035a48052251f10006206059c000c155584006a109aa000080ed1d0001e08052e5000e3c800620f758003a08080f50008dc8044080094f040f4c8028080069d8ca4ec8014080267b0046b480580806593001ecc8014104b6c00b81e603c00500805d9500f92c819c09ea92100000c875c03983400cc08045f7000a74801a01e3b00034080078d110e68803e042c4c0030080194500e4ac803c0800f4d013ed4800408013d900c834800608002a5111de0804e0800dd33526d480060919ab9000018803c,
  0x8024fb016e6c8012081f49300058880300801ad500250880f2080319f00a89481320801a21010a00817ea343dc00320640a0002208098410002c480360828885000b70800c5ad638001e08001a5009b6480e40846efd00015c80380828aa70003ec804c0800af301377c81c22ea47802c608175e10001cc8070331f14003c3a910400440800815062d2c801e044a20002838991000300889f750000308038080009503ff8080600800101239240810801dff0002e035214000c0802ec10225cc808c0802f0501663c815005852c00ac385a7c00c20470c8003011ff38002a0752540040081c38500018c81d620ad48009c08868970000708010086a5670000f080b64b2654003a08000970e5650834808000a3c17a0080680803dc90008f0809a08000ef01434c8068052d0c003a5426580018080043f0c74b8803c17dc90000e7b475c0018374dd4001c,
  0x80f7d3003f68801e01c0640018080c07f00970c800a081a6b3000c18809008095cf007c0881e208043c7000c7c81a208028bd06a47082a83eb7e000100621c0007a0444bc01de08026c30044108068a61cc000c0041bc0001e080047f0e6944801c026244000c5a887400062e3a8800440800b6f3116208052081aa8f0000b480180dd9ac000e0800dc700955080a208230350005b48022080bf5d000c188014080068503fd008096c2fe6c002244e8300018725d60001a08000f1038c2480846786bc014e15d42802c6080089f00b114812a0552180014119c8003cc08012231173b880420801ab903be3480468815f80072080011b089034804a08018d10026e0804808004fd3b867080302c7d3000b4243298004c080aabf005970801208028f701bda4800807970c00280800c0b401c1c8048080430f00044480120802e1f017b38800c0803ae5001920802a,
  0x80201b0060f48004080078b0d908c804208003fb0188d0800e0801849000dc480b813a244000235e6c0008202e284000e0800f670014608040080193112c4e0803e0b011c00400cdb0c032a9d16d0006c126a0801f2600c0c04105d53a4000c080a06100181c8024080040f00b2e4807e060d18002e0800c5b002904800e0800101080010d02b42100580a809000500f5bd0003c0e5e88004e0800ad900d124802a080006d08000830523d900160a704c00180832a7900066c801e0883f8d000090800e0722bc0052080041903b6d08062080016f2a019c82ce08ceb0006c0e43a800a20801ead0864fc8002059e300066091894001803f0f40040080131900d68c8024080465d00098480067280400024080446f00034880180a645800260801fb5001d3c8012080112715d588801e080020b06a52c803008006a108e3e480240806f6500eef480305f0eac00de,
  0x82d15d00009c8002080208902fe5880062e1c24002201edf8006009ea4800900800af100b8c8807e0801ec5034c74800c0800d2b00966c805a08005b3186810803801b10000901c2220002e500fc40006080121d2dfd08806c0804393002a6080240800101187d2880421fbad400260acb68000a249804001208011e711f67080125a01d4002a02c268000214697400a806ee24003c029b1c0012036cc80034080008b08004a9039a810072080150b20fd2480061fa4f000321324b4004e080010d2618b0804007ea500114081b655000198820a0800493070bfc801457a3b406489e9cfc00841aa9dc001208005bf004cd0802203381c0056080033501030080604f4e4000640800829004cc880120800be905450480080800577048cec80540801159046f4c80282f35a400081819dc001008d06c000e080467b0004008012,
  0x857640000e080002f0718e4802e0cf6480018091634b000018809c080006552cce082a008107db0002a0828a084b8e900025c802e1cd1f0007a21fb74005e0800a8b125b808056738a34000a03cb40000e53201c000a080164f0198f08026080289f027094801607d8c80108088aa8100004880fe08169400a808018fd00701c81d4358b4c00223ccff0001a02387c001ea829e00036107f3c002a091097d000020800a0800c9d0011f480305039dc003e4990100060882d90008e0804091002ebc80320287b0051c1627b8000c064de0003c0ad695b000008800a09759c006c0800565005f6480300881edb00015c80023ff5980040080232901bee8800608007090b2f5c80541104fc0012080002b96e40080420801d63001cec80320800bb7017648800a0800d6900180c8018080b8d5006a8c804ea8829800500802e9d0096288016,
  0x2ee8c00462d8250008401c8a8000c2d73b0007248eebc011402fed4016236d8c0003808000b3016e70801e07fdec00120830c110002508030067930001e08154ab002774800a080737f001a40805401c6c800e40801feb05e5f080de080011502c4e4801208001f304be7080080c49a000180800209199990818c0400d800f408006cd08f1308008080022300fce0810c4379e8000c082510900015080960809e510003248236081f951000098818c0b05c0002208003555d8b2c80aa9fa388005a0804bb5000e5c80de175e0800840827be7000110802e080157d001944803c2aa9ec00b07a726c014a080368b051508809061f348001049078800120806f9d00069c804808009894012ec80500801a4d001a5c80a04ae68c0060080836f0004748048aa289c004e08000bf04bac880260c52040034080091d02efa480362922480024,
  0x523adc0014080008b08001bb026f5d005a0802a6d0c65988052a7ccc40026081b9fb001ce8804e02c4dc0052324c1800120468540018b72a6c0030438fb4002a08000df0c66c080140824c53000e18801e0801609009a94818c0800f072e3c6c80340800053080071f034b85000c3d335c0026081ed630001b8801285868c00480806bff000eec80520801b31006d208008364bb0009408003730074e8806059ddf801ca3f097c00420800061108190822c1009f8003808a9f8001c085530000e0310840226057c4801ac080422f00a4b0804608007cdc03b7c8020099484001061c674000c0802d61007b0c80200800511014c0c803a080bdd1000168800809413910000388276080365900055c802ed72ec0002c751118002a3e6e1c002808000710ae3e48018891f24001a0804efb00032080220a66aaf00000c8062083040f000068801c080d29d003a208032,
  0x80138b0056a080440801163009518807e083d9810001ac800608009fd0920f08030080659301ab108058d24ec0005a08db7c100003c804e0800cc718eeb0803c08005a79dcab8807a08018b300e63c804605584800e603497c005e08003551dc1f0823a180000bc79824822201dcb8003e086165d000044801ea3e200000610227400400801a51098f4c802008001bb017efc823808146150001bc830e0801d5d016cb880360889f7700001c802228b8e800120800409cc4c14800e0738b8003c04ce40005408012d1010fe8801008000b506efb880f605eb3c0014080080506d0c4806c116c44002208006d90037f8804e1225140062100015b00ab98804c07a3d000080800c95001ac0806a0800233b1495c80cc08e2f1500005480921000f002bc05308800860801039001864857a08005b30124c880261f64d40078d5fa6c0012023ed8005808000a742181880200800bfb001478800a,
  0x9f6b9100001080400800107080017b01a73100062ecaf4005408187af0001ec8012363738002024a4680042085017d0000ac802201bdb00078080004f080088303240101be08003ad4026d4806a080129700c57080620802c39000874804e59e75005520cc03550000048016d47180004ebf3064007e0843109000318802a086a9c00201641f40012319cf0001627ae6c001201da6000364f647c0038a86d6c0018038ca40012080b639005ed081f608d5bb3000054804423a74c00120819a4d0000c8807c080055d011e20801e08008c323f13c80b0027ca400760800cf7002628801a08018df01046c817a08027550e069083d608003e525cdc4806c08004eb023904803c52cf44002405e05c005c1f1c9c002808003fb03b31c80440802b4b001cc480060800e1d17cbd0800a0502d400120800df306f7c881861dc124021e0801ab9003bf080d008004bd0034508048,
  0x80055d004f1080c009ed537000010801c082705f00052880021a80e400e208139eb000f3080540239580026080020900a24480cc080a69100cbb480d6080188f042d0886267a64f4000a0bd318013e44495400360337b0000608b7040018083e5750001ec80b406447c004a0801a5102f438802ab2a23c001e0800ec3025eb880469cec1c000e055d800024117f8800480800e870118b8806008180130000b880660802fc300ad5c80b8080549100501c80440806f17000e5480280803d730380ac802a08659f3000180805a23748c005a080008308000c5c88cf9005008070f900132880181844d802a00801a69037348846802877800240800071045370804002df30002c08799df00018880102bb01800b6080460900067c802808011c5189a5c808a09caf65000018802a0800167022b3c800c3a8714003c01fb9c00261201d80136307974009005ab64000e,
  0x3a2d800200861ba90001188046a0dd5400720800fa7103cc880a4080078b0b741081329ad474009c080013708587c804834e7940076540678024c49fe600074080467900cf688334080dc3900243080d2080d9eb0025d480ec07df140018080357700136c805a16f8b000100b7ed0005a08023f3003ad4800c08092990009b4801e1ba7b80062080812f0001f480be0a7aa8019407b7600022080037308004270046750014080f7cf002a2c8024083f6c00120854587000038800a0812b6b0000e4805c025fac006a3e71c8000208000e926f3d4801e08b7ffb000068801e0805d17005be4831c243ec4001a87f5c00526080121f006ef4804e630498006c01e900001a0805ad300fb14800a08000ad348dc880620979c7700001c800a0a6560003803dc100040080078d51b37080020800443076d14800405f54400389f02b4001c0800eb100222c8026,
  0x806a75011b5c80020800511c82448802a03010400a009b28c001a02c2400022080137b20151c80080801f490054948088453cfc0056062f90001e089e4c003608000f10118e88024080089f00254083940800be90a2288830e066574002e0809941006420801a08548db00010c800a16d808002421039000a4054f9800f608001a500dcdc8130098be2500000c80060dbe70000e08001fd01c9648022080048165ae108068080003d08000e90601410006035c4400360800061027f68803c0476b000060fe3ec000a080269f00105080c80b5fa0008e0803805017f3480c80b953c001208093b50006d0858229f9ec007214a808004e794f8c0040176724003c08049b5002c04802607be38001c089e0cb0000f0801209ff1b100000c8006023160002408001df0b5ab8803006acc800244712d000064c3f74000805812c0046,
  0x8012bf0730a480ce86c74000180800425d05ef0802a080908b00530c803a08013f9003bb8805a58a25c000e13e93800ac0dffe0003004eb40000c0803f3b0021788060080028306de4880620804e91000404807c17c25c009c080a7d100015c8002af55500684132a2801740800097505a008066144584002e8f93b8000c0808bd9004740800c06c9180030836c88005008006f700edf88162168764002e0313f80054082d2510008a080620801741001fc480240802ae302d89c800a08004a3534840800609aa34002608006b9002d5880240204a00016080048b023ba48072082a8db000210803208b446100001c8022078888009002080800a815e4d801ec08010f30427e083300828fc100024082dc080085901d8088044082906b0006808046080f0e9000ffc800e08006f12cd958800c080ea890029c08024080032b00d0488066d5385c00a009b7b40030,
  0x80010f08002f506629d000c12a67c00060800800018080122b3a6870808808001a31958408020145f000022080004705e89c805a08dea07000018819e05cd54006e03709002580b1d40002e0800dc7008c048078080003508000c580db650410bd6134005a05e660006402b75800140819bb900011080187de4000004080004908f47880060807f790046ec80200d5a8400220805b1900526880c2019f54005262afc0002c08009ad1d9d28801e019dbc002e0800f0b002490803c2800007286248c04808039ef0022f8809e08045e30004c4819c0803d8501140c800c08006cd04727480061000025da9df0800e085a4a500007c80600800b1109301c808a08012710e2c40837e05a69402e60801945020a78801e080050b01256480a8144c6c008016eb6c001c373b3c00020813c1b00019080340eb428005627a8f4000608168dd0001308018050ea0007c0847c6f0000a88006,
  0x8fccc0046080247d0b8410801e08340e7000054805a771d80004207709400aa080dded0035d885829d49a40376180768005008115070007a8802243cd04004208013072375d080541f8168006e080010729389c805e1cd670000e0dfae4001063d6bc0020080315d0060f48046cc472800660455040014080058104064c801208026b3022e70805e0800ad900360c8006bae2080014ae790000042560c80050080172300f83880829b83140018080ad81001134801e174e28001401b640004c0800469359658801e080055d00393c8086080034700616080821ffca403020800dff016f7881d201e69c012872eb9c001c080050300ba8480b0021ecc01d208005950f92b881684786c80020088ad2100003880761070ac002008003010536a48046150ba0000808006112ee550805222ee7c0042084b5e90001088002,
  0x3b47dc010e1dfec003dc56f418035c0800151062470801608023b1001b6c805407e15c001832becc000c080025700a9ec800216a0f00034047778002438748000142e9e8800640800517005370804ec92724003c03854400a4828a94000c082f5e100004c80dc08000596ad4e4803024e30400200804681007afc80040afbb400a42770e400120800eb90050f080040e8818002608770c00520e62c80014080038f03de70806a1bb4e4012e02ce0001024e5e9400400827f2500008481e608001331950f081f8050f4002a88cec10019008011fb00135080180800cfb073fe0802a08017f50635c4802c080336b005b4c8018a162840010058bcc003808004070038548004080089f002034801a09c8d8000c08007eb009e608058321bd0002640ecbc007e106448002e6d90d40008,
  0x8024df000fa8802008000e901d1f8806a458a6c0062083ca250000e080c408019150d5678805a08076c30002c4805a0801517005f70803608166c10000cc800608bd88001a0800a6f3582ac803c83596400720744b8001c26709000600525900038086326500004080100801b6b063ba0804e080163916428c803c0e4e64000ca23e4c001e080073700a2a88084080824f0009908002ca2b2400d2080125f02dba8819808b3c93000038876e2bfe1400a0080003b1ac94c801804758c00140801d6900dacc808805c61c005468256c00360800071034d40800601da0c001408018ad07d06c808432648c000c091784000c89d8a4000424c27c00060802c3500dbc0800608004e1006c8480262583880022234ffc00300800239a3f1c480267da5f80016b4f30c000203636800160610a4007808241e100027c806808000a308b60480c0,
  0x33a18000a0802aeb0be3d4808c35bd4400540800713011f3c801208150650007f08034090a82b000018801a399554000a08006f701be40806c0804a5d002598801e1cd424000608000df08002d7032ee100b00822ddb001040805808000d308002650d7c1103060800b5d003594802008002ef00a094804e080e7d70015c88046d6050c016e07d3400096080ba0d008cf4821e0cb368017e081b9c1000804807a081e661000088803c086d96f0001d0808261b9b400b008010c9004aec808e65bc5000480801bf700252080140259780064080b6d7001230801e08008bf01be94800e08029d501fc28800c080008b0f938080043e9ef800240813fb7001950802c02d548002404f510000c0803b71033ed880b46995f000240822bef0000e880060806d7b00029c803c28ff6c002208023e3008a008020d97ec000040b0aa8003008005b3003c1880621f598c00fc0822531000b748708118e7c000a,
  0x80b0b10001d48516042c48000e080015b0132d4800a088792500013880449594a000120801f0f05698c80160806809007650803839a8e00022080e68d0050c480449c5dec004e03d3280006083e1c7000574801008003df00c42c804408cb2400360489c801b6444f9402321376b80014085e1630001a080240808249001078803c080097719e020806a080468b00e2ec80264800002d113f8c02e08002a5019c8c801a0802519091150801008046df0004b0800cb75da800240b37f0016401cfb804aa135d24002e02f0e8000e08004c71b0154801008abf4007405332c008e0811c23000288801e080195b0010ec804e080161b00762080500800bc3377bc08012080477d00075480962f5910000408018fd0a5408813e081bded00030c80961836c0006c0827d7f0003188002080007f080013d59e715003a081045d0021f080b0c6e830007e0811827004c04808e080240b08f6b88008,
  0x80062389403c804a080025908002a101a441005a1c9da4003a080042d932da8802a1e6a7400a2083527f000180819480139800220801039003b04803c0fc9fc0084066e64004a08013d91e800080547865480118080008908001333a63c90230080238300a498811a06522400becd4508000e05bc4c00100801b47028764800e423bc00060080009db0ec00801238077c029208009a35c866880020807973000a24801e08004cd09690880580e959800120804a570016a4805602dd8800720801369063304800a080098f005400800c082d9f700007880540803fcd00b640809c03b4480054b69ca000ae,
]

theorem S0 : RSFrame.seg 52065485000000 52065485997166 0x410400000110500114104114100044554455014455144104105105115554051145514404544115544115551554541515514555154551554515554554115545114504104154555514555454554515505545554511555515145554551514105555554515555515515514555155554554555515555555445555555515515555555515515555555514555555514155515515505554555555515555555555155555555505555555554555555545555555555515555555555555555555554555555554515554555545515155155551555555555515545555555555154555545555555554555555554555554555555515555155555555555515555555555555055554515555515555554555555555555555515555555555515555555555555555555555555555554545515515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065484991808 0x0 D0 7531 = true := by decide +kernel

theorem F : RSFrame.finOK 52065485000000 52065486000000 52065485997166 0x410400000110500114104114100044554455014455144104105105115554051145514404544115544115551554541515514555154551554515554554115545114504104154555514555454554515505545554511555515145554551514105555554515555515515514555155554554555515555555445555555515515555555515515555555514555555514155515515505554555555515555555555155555555505555555554555555545555555555515555555555555555555554555555554515554555545515155155551555555555515545555555555154555545555555554555555554555554555555515555155555555555515555555555555055554515555515555554555555555555555515555555555515555555555555555555555555555554545515515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065485 * 1000000 ≤ n → n < 52065486 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065485000000 52065484991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065485 <= b) (hhi : b < 52065486) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065485 52065486 RSData.cov b hb hlo hhi
