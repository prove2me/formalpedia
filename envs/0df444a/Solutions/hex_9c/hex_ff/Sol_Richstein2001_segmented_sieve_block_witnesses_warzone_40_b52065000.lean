-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065000
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:20.492622+00:00
-- url     : https://prove2.me/submissions/4e6afa24-999b-4a5c-8718-2b88c7e691e3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065000. Every even n in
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
  0x588a802720e662c02701e443c00640800443029afc807e045f60002016b32000422f5414005e08011fb45eb2080021825fc001004f074000c08000a30236ac806221f5200046080048bba9d5c800e080074b021c88802e18020400180886243000054806008001b10c743480a8084b04300006c800e0800347019900804e08013bb0034e48172512e8002de08063e900129480360800883001d98802a0862f1d000104823a08009ad00d2508090beec50028e9643fc006a08000d307e780801208006a375e304805a0895ff30000188044023d20000a046b5400841b3f54003c0808d23002c64807e3af5f0006e081014b00016480220809a7f0005d0801e0801e4f000bdcc012080305b006630800e01bf1400044f628400c8080279d0a9fe4802a1267b80054188a20000a092feed00002480444170d4001c087986d00003c8044295a5c1606,
  0x4b0f0c0006990ba001d008080210016c0800a08004270da2bc8146021da0003cb9bbc800100800dbd01a8c8801a01ac0c004e0800a630203d881c80816af900023880a808047290003c8806a080760300ec948072080010f01c9e08044097018002808002a5007788805a08111400f004176c0084080092530b6ac801e0800dff01ba50800c023088003212eb4c009a08250390000c08068b331b0006008009fd0018d080f0049eb0038408001910970e88046080391d0041c48048075abc000e399650004208003d7080043f007365008208000a708001cf0ac699000845612800481fd7b80070080035915535880060805f990150b480e008053b9014ef4804e080001f198ca0823a02946401d8080161b0011dc804e0804645021a20803c081be150007f880180801a5116f8a88026081596b00084480168f07c000140800aa9107b28809a13983c005a0824f07000ab08002b3c9b40022,
  0x834340016124a40003008cd0d9000060800c0800727121158802c0808047001b10804206c7e401d20820c800982589f800f6080a31f001c7c83180814959000794802208009a300919880260800fe900d4fc802a0814e610001d8800608032ad002b84802855d91c00ae93bb20001a0802905074a7c80220801087054798801a080010f08001af0100f5000a080455300f960807a16ff3c03cc01af9c000410fc2c0036083bedf000060802407c2d800060800e8700123c80247dd1ec006808005cb09dff4807608019b100dde88014080004f060620800a091e54009c0802bbd000984829408003ad06bf4c825a01c95800c00809cf1001708808408002f90b9110802402c7b800160d42a40012084cee5000078801408115e700091080e808001df0800529008d61007ab2f33c001c08004d5005484805a0df50000303bdc600018080050300333080300895557000030801a080114702d04480b8,
  0xc5910002c0801f85006a488066080040f006d24801e08550930001908012080143b0013dc80360861f7f0000e0808a1858e40040080175d2a0dec800e080417b002630800c0800833350188807047a4080026080a21300c22480040800955031b9c80180800565387c24807a08408001ec0800577006ae8803c08013370097108016034944007e080063d01a38880503e4f680040080004f080016f3e10790042080003d37611c8008236e8400c416d5d4001e080017f00d4108012080153d02364c80bc080756b00044c832e7527d80186080170f00d29c80240801b05001824807a0cac90004608046a90060e4803c44deac0008403904005a0800607394ce8800a080138b274584800808db4a300001c80060802f29052b28809a0802f4b000954803e08000971e4ee8809408011a5089b8082180931d4900001080100800823005cd080a281ceac0062080144d0060b8801c0801c2b03ba9080900800935c374108020b6a9500012,
  0x80064d0324e8801008004270c63a880142a0400004608002d7077fac810808033a1000bdc80b4081a74700009c805008005bf4b84dc810c0c7a4c01b80800a670018ec803408089d100243c8002023288000a66bb8c006c0c5d0c00061a3a30000c790248003c08126530001e080ea08000c5018234801a080069d00a118819e80e0f401e40801e4d09f7d4804aa85bc000d8583ed0012c08036bb03d5388048100019100d868807c080259d048570806006a3b0002a08004639a832480200800a630138c4801008008ad00b6948020215384002408017e900506c80522a2d300020092ad9900001081240809ded008088801e082108500159c801403d4e4002e08016f7125598813808047050219d880780c7608011468d9c0013808000110eff10808a0800b6504677c820a037b180396079d0400380800a7f079b7c8042224ae80018080346d07dab88036080abc5008554802e,
  0x61114001008006fd1ba194803829defc0012080155f000ae88072aeb78c045c027b2402b821ea7400900bab24001808006fb5df5bc801e01b310001e245e1c003a0216600002087f2c00340800a7500bc04803608002ef3666a8800c08000b516daf08090080b17900777080060801cb501566c800c01b93c00060ace60002c0acb280012863ecc002808000c709d9a480960800827344748801e080513501719c808403bb440062594520001c080017b028cc8801a080033d0393c480180cd3dc00ba08015110096d0801808ef79d000020802e01af4c004e0804c330009a880240c86a00072b3ca0c001202b188001e542f04000e08024a100520081ea572f3401166800002724b50c3940a47d800aa24772c003401c9bc000e0808341008500802808001373a5b70803003a05000d40cdd780030,
  0x825abf0000b480320782f8003a080702701ce84801e081a9950000a88038693f38000a546e04001208000bf08000c707ae21011a0804c2d0004a4805423cb74006e0f0f08002a0800b57056fcc812a3cbd000038080646700065080b2858da400606142a4000c01fa04000208006c500367080702d20100008029b60007808001370a5ad08012048314001c080373f00252c807e01ec18006e0807b5f000cdc80360809739008d5080b4074e480078080435702b1a8831640a36403cc19ce5400de080ab11000fd880260800c6d00710c801e155630002a5f91c4008e08203e7000600800e01f97c00dc6f87b40066349860000c4f2078001aa969f400160580980014cf13400028080a651002fd0800e080a30900e80c803a0800d010257a080a263b8a4002609e3f0002a2276d4022006a1640050,
  0xa5e2340078086a0bb00011c81fe08008272b1e2880280800907006ee8869008000250a2ca880380871e93000118803cbf6300006c080031d02739880180823cf90000888016080315d0229ec8030081ba01001c2c801e080014b015c9080245281f800246788a0002664516400a808006a31477c4800a08084830004b0803c08006c5292548807808015830273a88026080008908001330b5e5d40d608d9633000030801a47047c003c030e3c0022080112d08b02081020801c190014dc8266081430009c08014b700dfe8809a0809f6100048c8206083a8bb00029881f2c87bd400043eb9a4002408006bb0052bc8014cd021c006c39ac1c00d20807781004e8080660ad78c00940809f230060e4807e08b9d59000090807e0808563012534801408025cd0e95fc802a7a58e8000a4448f4000c0800eb1004584808c04826c001e0b30d2d000008809a041ebc0024076bcc03d4084536d0004f4822c,
  0x8042e303304c804c4866fc001403a5c40016030f48003008000ef62e7b8800e117bd400165dbd000080127c0000341c2b58001408008590452308018a91fc000040fa998006c0230a0002a06a0d400301bd3d400805cb4b4003c0fc51400dc080307100a734804208cfa6100001880a4023b3002a008042dd000cd0802808001390a5d2080781e6bd00044b3e658000a14412c001e5608680018076d5801462eaa4403a8105bec00100800151080015b1031dd000c0d683c003c080be9f004134802a08382310001c8804eac863c00140251ec000a030630001e08000895b3b9c800608056d5012498803c081bc9b000f30802408003b90094388018dc20d8001e080124117cf1c800229ff68003408006a30033308012080002906410480960802ba9001a408098baa030004e9ca8c40018,
  0xb9ddb00104080a105000218818608008ad003f0480280eaabc001a2765c800cc0eecc00028100000b0800053c38fd1002c1712a8006a08159070014ac809202d6e0025008002ef00828081460bcf3c01c2bb987000c0084d87b000050801c0801d0900efb8803208004090040b4804004a76c0006bbb588001820c4a8002408021c70015308042080721100e70c80a808051d3027d5c800808000951bb5848352a9dd78000e01dad40012082fa5500018880880800107023da8804284dcd4000808bcb0300001c80b40805eb7001c9c80840801087072b24807c080065500e334800c080bcab002f94803e080058f005218800c0801bef0bb51080220b13e400e006c63400340808861005a54805a0800d810045f0812c0800f3100871880b007b3680028058bd8007a089dd89000044802a89d2e000c408009850215e8806e098200f000014802808016bd08eecc84ec05229c0020,
  0x10ac04008002e51c001017ed1c00480801e4900b9dc805408007c900be5c80180859f1b0000cc800c083898f00012c800e0807b1d001fd08118080002913662080187ae410009008009eb03ee508008082258b0002808028309990027e06a1fc0040080089f002574800208e686900001080b208014990034148062c1df680166080d0810027848180080010f0782dc82646b46b400301601dc00f088470c00381523ec000c080060700413c8018064c84001208150df00056880a80803a790079b88064082682b0003c0804a080319f00b8fc8010022ca4000e080006707ddb0803602f4dc023a08008dd01ebf08142080e1d100218480b40801391067d048002080fa25002560806c0800067206cc880280c442802dc084638d0000c0801a4399c4003608017e90019608012081dc8d00139c800a080099b052a588048080e85100019880080863cc500002880840868e5d000040804e08003fb003c64809a,
  0x8010250150f0800c0b3da80014bd5fb0005e083257b00006c8018080045503ac2c801e08001153274f8800c08227050000f0801e08016930ebbcc8048035fc401860f4fc805280331c801d4080008b0800259050be10002080429d009b0c802a08b2a470000b880220801f990011ac80020802cef015400800a08000fb2832b4802c0800907003814802208c790001e082280700117c800c080048b0f8124802c8c9054004e0804eb3017ee881000800fad0100c8802c2712700024061538005e7794b40026080007f0357a0804e0445e4000c03d504002a0399380078080e8e1001eb880120800a6f3e8ba480d22a6160014a08217c10006a4800a024e2800126ba21c005a080cfef0016e080b0087d6e1000040813e06b98404f208007510404608174085f8c70000c880160800313009a8c803008000c7080058103663d001837bad4000e08dff4f000020800c09dd78000a5ea4fc0054,
  0x80035503690c810e033f900066100003d33f42c83986a8514044a028000002202b4dc00cc08002e3080044f011515007803c0e400240802ce902c7b48038080b10700071c803609e450001c08e60800020804ce70007fc805831c584003e08002e733d558804c08411c10004b08090100b9000320841040006080564d000c80807808020ed00dcf0801e3ed014000a024cc00008080142f3977b080160801237000ec4800e58944800641324200072126ce400480810f790047f480189ca62c00c696d95000c60800c89015edc804a0827b030009708022080cfcd001bfc80ea0801079133d888506086de1d00004480fc0801537000f14806c0842e330000a4800601eef0004c0801d9503d42880aa080006b0d198480c0098dec011405f6ec009cb9dbfc003c0802921003ca480243f04e4004017e944006c3f80ac0042080044350d9d8803c,
  0x37ab880010029a18005a0800251071fac805408002cf033924805a0da118010a78e3e4003019253c001e729448006608002c501250c800a1fafb8005c080075700a4f0809c08527bd000068806408006075ab7f080d8735fc003dabe882c002855b0cc03d40b1044003408001f300a824803e08001df0a909080100803ab7006bd080300aa3d0002c0800445011908805a13e9ac002a0259f0009a1985640054065d3c003e0800269154ce8801004189800320829497000b2c800a2800003a6a9a08012c2ac3c001a0808c1700a49880a6310e0c0012cdcba8001a056df4003a0943a8b000030800808001f32f8fa0800a14346c00120800a810276a8804219e804004e1c2eb8005092dc5800a8080115f00287880045b965000540802897001098801e080052901d5a4807e19ea50001808241ed000900802a,
  0x129bf401925e53c0007808002930065d08026080bb610001fc800c11d9f40040ab98f400c80800bcb001e9480be04ed200372080015b04eb4c80e408079250023c4810809d69a700000c802a5225d00032088ec1300002c800608742690000a080368e3b5c00040819033001a948002968b8800724a1b84001c0315e40122673628000c080043f0481108006467c9c00d21b1fc0016644f45402c008022e100310c80280aa3c400060a012800860800ad900548c800c02dafc00be080079f02cc5880500801d1b00086880540800a8506529080be2d55bc000608024c504a0e8801e080142f0073a4800e507bb0006006f73000240800dd507edd880460800923215dcc8084080016f06dcd4816ecb1e2801a6085c0410000dc80de0552b0002808000c52253008032064e2c004808012412b300c8006026c00004008005cb11ce80808c,
  0x3b0a24001203b1c0001e062f7c001a080059f0084508036080004f08002830408d50028120dec001e0b45880038080241900c7488006d5b1dc011208002ab0806b8800e020884004608011d7001b9080140673d8001608024bb009bdc8020080ebab00385c8046080107300225080480815b41000120805a128cc400f00800377005cdc817629ff6000c0080341300b0e08292080815f00050480183970a400420800e5900edd8800c100005908000710478b10048099360000c5a9d9800080c7148001c02ee000036081e923000684801808000e918f624804808001190d2b7c81081ec8ac016e08002f507ba98800202e28c003a5c373000b60801e1701822480480800407011254801c08008dd3f63b4800608000f108003b302efb1005608012df0046c480100808509000924812e23a1e800120240f40048035c0c010e01faa800d80aa498007008002a102b54880a2,
  0x1073c000284bbbb00060080625f003c908018052380002a1046040008080766f002e1c8052080cc4d00016880500800e6b13c92880186e96180022080d015000e94808639d13800c4084075d000090802c0627f8001c080045d061bc080303901e000b40810c8d000cd8802408021130071d08072cc561c00066612c000080802441000dd0808a08001f74c140480580800ae70027b4811008000b303b86c802a0805c870028b882d00801da7014c6880fa080204700f414803207360001b408008697a6838823019f46800225cb65c00a204f7700006393564004855a4fc008c080673f0005cc802e080024b248b20801834fa10001201979400620691e800c485bc000032080eb6300013c807e080078d0092e080fa0801a0500a2e480e00800e21006ea480e2049f98012e062e0400fa083675700010880b00c61b8047a0279940010,
  0x8053f502a96c804208155930020288042081c97f00138c807e0a4cb800721d3c04009217cd2000300802ff5003680804008001fd408000805a0d899c003c08003cb005f7c80020a401510000108046038fac002c2c7dcc00062f8ee0003a900c8400020665c8013e08e916700004c803cb1ebcc001008001250800407015e0507580800b57003b3c8042080d643000c20801208036bb0172c480160800617005d30801e1297bc001801ac1c000272f6a0003a0802ac500a644801e077430003e051284005808008838ec824807e3ccc48000608001af066f6c8018212e14001a080348b000e3880543302f0001e1d8aa40028085b73b000054803c25df4c004208005a736d87880020804d83000af4803408005b3004014803818a81c00161beca0001a536a64005e04677005ac081395100055881caa2f76c01e608008f9a1f588803c,
  0x4d59b400287297a400ae0800a1f010f388018394ed8001e08028f7046bb480620f0d4800121fb8e400782641dc0004a7040c0066080246705bc80801808009e300fc9080b606c1240082180001758c6e08098346510007808036ad00b6c082220c5bdef00000480660801f85000730804008000bf1cfad080c60803ff100393c81a608060650052788358080029344ab888152023434000a0801fd3008730803808006d9487280807c4c10b8000c01bf300080080023901d050802851ba60006607182c0002347ff000460801f7b003e4c805c0aad8c001c222084004e080108700b568805495f1300008029d80020aa60d3c0012088775b000148806c0800f0b002710813e76dc9c014a08709c9000020851408002c50aac28800e400bac0028019a940012080927d00dae880780309a800260800251011a7c802e28d3700012,
  0x2d384c003e711d5800484ce8a8004e080b6e300017c800c612e3c004208979930000708028080006508000712acc01000e535ba40010080094f006bf48050080028703afc480241cc984001e0216e00024080c137001298800a08296b9000654801407cfc4003a080385f028db880920561f40030084760f0000ac8012080321d06680080343ed1980024080015d1b2370802007e310000c0ad1b5b000008804e2bad7c022e081fc1f0002008054080152b1b38d880b20809d3d00155482120808f9f00073083f4080c1810013688038080930b000808800c080137b050aa080580805aa1005b50803808004450868c0805a255ee40022080082900238880c0027588002c08006f15b5c50806c0300c800100804de1003df8801e08253d5000984801a0800107027ea8802e08042e3005e74800c0800fd300207c80e6080707500033880280801b230413b8812805af6800ca08001fd01278c80443326a403e4,
  0x8004931503d4801eccfdd8007c3582900014082d13900009880280581b8003e022bdc0022080f3670021a880500865c71000058807e0802c170c6d04801e0208a000c6080009706553c800c086be5100008c802808766f900003c801e01aa900138080019900d68087f80800161080051701a551002001e130001c34741800080804cf101de48807808002dd292e08801208016ed000bd48042099aea90000108082dafe5c000e67c330002e08002cf00e4b48030092c22900000c802a080e5a500174080326b5d2c002e0806a93007080800e09b3ec002408013f302bf84800c0803d790003f4803008076df001c34805e0c30d8008c80f210000631379c00180801e89001d6c80a6080c8d500016880140cfee0000ad7184c00140800bcb07fabc808a080013302c270811295fc4c04921a22480408072bb8002c0800b470354208016080122b02556c800c08000bf59472c8024,
  0x8002d71884e08040080006510e8a0806c08036370010c8805c08000df08001670103310010810150003c0d17180008360ed8002a188ecc00360800db701ae58804208002390efeac80780b037400540fce9c0352afc57800d2120c2404ca5a3250000a08009430045248096081a47f0004b0801808015bb00894080920b651c001e0800c3107d320806602b544000a08019fd000900800608016b500d68c801408000ef080028301271d000a0815b690025688020081b66d0002088018c24b98003c107cb0007e0800c110145dc801e179ff800360810cd500256480600800ef902f29c80040d0434001a13abf0001c569328005a01e72c003820b12c0286080079f5313a8818e081ac5f0002a485c80802803017514800e08088f3000e008010055560002a16784400480994a77000024808a08063eb01ccc8801e028adc003e080afbb001d30801608004490284348050,
  0x80011b6a6be880f0485878000c0822cff000220803c0ead18001c080009717ccd0801e08001a300e6dc805ad27bc000e6080201b0e072c80122540f0000604803400120801df502be2080a608004c114c3f4802a0e2680025a01a72c01fc087c40300003c8062317cf004921c1804003608020ff00c280802a083866b000044806a0800a3935ad68805008013ed002878801c385080001a080041b010264802e44d0900020081dd8b00049080126f47bc007608080410143a080240800655008418805403d650003e04881400120800be10182b0802217cb5c000608079070014408060080715d000600801e47c4840056080015d08002a500b799012a0c40d4009c080012508002230a949504c40801f5102e034808a080058f0bf8f0828608013070e580c8056031a6800287786f800442eb02000c408012fd03ca08801e080057709f33c80200903997000014801c09909e10000248002,
  0x2095f4007c083a44100009c8036089fa0008c08087c500a448800c0800b3f0be910800405c988002c08006a141d6d08084080033700a2088058620f88005488fcb0002608002dd6154cc80160840d630000d880320803bff03b49480942b569c0030080144d000d44806e06b9f0002e080ec5d00039c80360800107015f78802a03528c001e9648a800141dc9f0001c08040f700e418801808077b9016c08805608001f308c22480fcc8062c00280802159056f048002057290003008000df8489b0805e080136d00129c806803dc9400460251280006080d9a5006b3480781e150c0006080775f0004b0846808032f9002640836208091c9003f7480b8080150500186c800c34b9e4000208386770000d0806402fb38008019b388000428bde000b408087c7003ac8800e0aa864000c0800c73360844801c0808f65000264800cd6f0ec00120a2690005c,
  0x8021e50139c0800cc60398003431adc00056080064900ab04803a0801fe700cf60800601edec001808001990b9874802a08017c90cf7b0801227d14c006888979c015408158ad000144807a08028d5000b8081ea2aba3c00860904af100002080544118180016108c6c0042841db8000e080147131ab6c81aa08058150079b8848a04d9dc003c08277c0024036c6c0002080158306b80080640ed64800720aced6b00000c80240800641005064802c04693c0004080370703d9ec80360bae4000420802cff0624b480140803c4300a6dc806a08004cfd9c5c0804a0327a4001e080072715281080400a8150000c11adf80044080094d004610802e09c54c00060800eb1003a0881fe080d10300017480800803023019c3c802a6d58c80010080673f0082c88002083164004208162550004d080d6081d8bb0003e480320800e870061a0813207eb2404bc,
  0x80109d0016a8800a08016330023dc8008080079d005a748060b382f4002408020ef001c8480900804f19001b4c802e08002b300aaa082480eefd0019008b9bcf00009081400802a6d005f9080460809deb0002048044081b919000214802808310e100009c80660800241009180800e0802e2d0061648028157a64006e082905d0000e8809c080052f0157008162084630300046c823227c10800900a3d88004e080074b149b5c801a1c2a8800041f5660000609b9c3500000c800e328be8004c0803d75001b608056063e2401020800d21002b90813608278b1000444841c05f91400420656f8002a08018b308cb6c80520816ba10020708026082918b0004dc8016670f38000e080a09d00adcc80522e81c8003611129400060800bfb025da08032080110b01e064805a0f93f80016080170f000d2c8092082b3e7000158800408003596341d080140803139001528801c080a5a300a7d08008312dc000c0,
  0x80060d06391c809a08001672caea08024049c0800604598e800180800c9d005448800202b19c000a470130003c8bbf780020060b78004c08001df0132c081dc08050830184d8802e08000a7019f14841a0801139067278803007216800064c8474000603c78000980dbc7000a271d9a400240802ce30008d4807008027b900440480263364b8002201bcb40006023c580008044a88000a08006a1042c9c81140801565045864801e08000473db54080260be12ab00000480120800c0702c6f08072604c6402c40a8e2400120800de512e6c080222ae334005005bdfc004e08001f7080028101ad41012c1a39f8053222131c001208004d5043da0802a0adfdc00780801cb701341c803c1099bc004e0800557a743d880148bf420003a039504003e080850d00041080544a43880004b1c0c0000c16a5f80050,
  0x7deec000c08002bd497e5c82e40cd8a2f000004810208000df04664080c019e340003a08018e500099c8036080015103402080566d68ac001608cf6bf000018809e0800f5b004e34802a146168000c06bba00022080066510d0f4802a083d237000618807a0800e5903664c8138046324000a0800f0b07173080f0080070907005080c83a4720022e08061cd0007b480a00805147002fc48002080698900b5c08028081efdf00123080422303ac000c13647c002608001bb00ca58801c372e7000381d2a60004c080060d0025f88050089db13000028800a080ad530090248014080bf89000f648028a43ea402c0080122300367c81c02f544c00ce03ed8002d6c8aa7c0006080004f05ac58806c405fd000160805ae500030c80263dc6a8004c08187ab000360809c44e4b8000c080467b0006f0807e0f7a7c0020b40d3400400800053080010d124c8d00920800515012890804e,
  0x8007cf440bcc8094039dec00140b85340066080059f0e0348802e4f5d44006226b5b8006a080008908000970360b500560800f0d002f08800408332210005108014483ec8001208030ef08d82c8070090f91300005480fe0800133055cb881f608186250001a4800e036e80001008051d3001c2081b208013bb000e14806a5b20480014069a00005804edb00018080492b0343208050080015103d480807608f369b00003c805407986c00a8080f9a90001bc818e02918000c008005cb03370081b6080af5d00319c80a8080017f08001f30419fd002e5648b800060800b3f486ad480bc081aa3700018480d608003c7007ae880f208266f300028c816204f93000be0828cbb000324808608018d900302880060bf88400460829d35000b70802a084ff0900030c809605271000bc02e49800a009a1a6d000018800c0800065bcc4608014158218000c0838a8f0000e080342007a800f6080011b24cf0c80b4,
  0x4846800a83dec78002c128440000a10d3ac00b0a18b1c0040150aec00380231ac0318080266f00858480581f298401f4084da1100016480107db2e4000e032228002e08279cb0003cc80440800a3198abe4803c92f53c007e0800af104a00080780800edb1dbc108054080040f2e776881181b23b80038087f513000038802808009591c9f98801e7aa2ac0050080247f004bf480c008004e108005fb006d2500460800511a976d0812c08002dd3c07f880fc08003e5007ec081d60cc8e8f00000480a60803bb902b8a88048080bbc90028c880960800607004614801e0805cc300087080080807385002ec080240804627002a2880d8080d8bf002968801e07763c0036080044f38d3e0802202f7cc01a40802e85084f2480560a42b69000008807c0a6e300014080026900cfb880c0be1d380022080a4690004d4826a08005cf60a350817c0f5cd800240283d000780806d31000b808006,
  0x3f55d4005c080621700b32c807e35bed000cc080277700096881f6084444300018c80060c9ea00144080039700d78884820800d2d00447480360804ce70209a88046020ed400660bbc50000608306730002948018154824004a0814107000e808004080005308000fb03f4390066028bfc00500801f751618dc8078cc394400060cc3d0003a143a54000208003c763b2a8800c0802a8b001480807e0c871402dc0801843017f0c811a188a380016080510b01965c8006080050b00b9a0802a08000bf078d8cc07808038ff002b7480604226640218081dc2100055c82e21dead8002e08b644004805f8d4003c08059e90242ac802008019c71461ec80580807c690077c48026083c8270001e8801e10220c0082099d42500001880200be6b800160801849000f6c800c080017b011fac807e0810673000258816ac7e80c012a0db06000260800685011d1c80040800b990023c48012,
  0xabd620032a0404dc001e3f8af00008050fc0007008427490004e080320801e8f02026480220c62b800140802eeb05b75080460800de725599c80020801ef7001180806c080582d0100e88144085738f000220801c0878971000168802c080035b019750805e7ab20c017c027e5400ae08b890100008080ee0800de5741d8c81bc140ae40074050744002a0800a670507b0800a0258cc001a080671300e0f88016080128f00e844804412482c01800808f3f00ae148102176c90000408000293b5b18801426fbc0030acf7104000608011152699a0802408071fb000be88018080029501bca8800e0876e3b00002c80580800a3d03f00c804a5b325804f208a2b7d000064800c0802cad00262c801c0802443010824800208084cd00043080640801bbf01dd4880240d5780000208005e70026d480340803c11000d148012080100f006270802054e6f0002a87a2ec00d017b1c4006c,
  0xa00948001634aafc000e080094d0307408028031d10002a09135c0012170178002408003e5003990802406f3d80008081af9b0000e880220805083022ee4810a2a33800046d9689c000c08000291f926c801e0818d9d0001e0803e1e625400102364e4035c068cfc014ea9e2100182297fa40162081d66b00018882281039b8002808051710002b88014257c60006a12c65400ae080337f022d70801e08008bf003bac807e35cf2800300800b9315b688800c31e0c00048080023b011d30800808012bf000be0801e3a451c0046080004908000538fd979002a110f04002608353e30001b880161129a4008008000ad08000d303a96d00a0080109d0f7b0c811cc0697c024c20194c008e0800ceb001e6080ec546c080054127d6000d007fa40001203d11c00360aaa90001a080283f089c74802808000c5549bc48126,
  0x800f0700285480c0ba7a54003691e71000420a2eec001208003cb0384e880beba153c0042080022302ac78800249640c0012238c60003c087b99700006880ac034170000e080251905ff84803c08022ed00563c803a0806b57000e2880d80a0cc800b0080259d00768880ae030ac400ba046378017a08029a10032ec842c0487c4001c26c4b4006008045770096848030d68dec012c0803599000b648008080115f0666d4803a08f55b100001880060805ffb000414809c08002237ea3ec80120800557159480800e0800107353adc80120800151080016f013241005208000e508003ad010255003025d514001440018c005808059e301452c80020808dcb000e60800408000c102c86880749221b0001805e3c000a608023bf003bc4802c0845109000124802202ca4800b01d2a7801e0029ed8009c10ea0004304501e000500b2d0000245669d80018,
  0x8018770023b48004d902b400120d0ad0001402a368005208306a90002f480f80800185500a7c8010080091d03a01480b023ea44005a08000c50d73808030083ce9b00052080469b982c010a9ce380010658a37c002a0ec16001400800737af74a0801c080098f002e68874c691a300016080387101296c80200801391000c64800a5da5f00020080005910ed308010080010f08007c9015451002c08f4693000058802e46cb0c001408047510047548018430f54001c0761dc000c330894007208007e10562b080b60821125000dfc8066080064d3ac3888082082956700045c80445e2a54000a2bb1c8002602fe940006080032900db80807e0805e69014bcc8028d48b54004808024f700060c80662636e801620800161080029504439504020800805550530834e037bcc000c0814ced00096c800663ca50007208041e701a5ec808a08236e100061880084b0a880036,
  0x80260b0007b8813208092b90007e4802a02ca80001c08001c101df88802a0803ae1014c34809c082368d0004a48002080123103da6880a80ac07800601a7718027408004b10294c0801e1301f400c6021318004a08001f702e204803c01c40c0076048600009885bb3000dc080013308001b701da79013a0801a6b006afc800a080085149641080a2134cdc01ce8259f0004839216000bc08040bd0070d8800c082098f0001108028051b40001e080dcb70009cc80182b8084005c12a55c005a080229100f2f8812c080003b13ce508048086c4af00008080300803ed70253a080160803509000abc8006080003508000c10f706900020709f4003608003f50e4f08803a084261900005482a608014e70cac3882d03876d80054084f86100003080140803e0900920880060800e7d004e5c802a080207d0007b8809c0804729037670811808023090487808038090765f000010803a44a4140056080014b00ea50802a,
  0x35098001c0800a390c29a080200800b11006fe08012080130700acac808803a95c0042a3d65800120801e2500458480561e1a3800cc080f2bf000d00805208039fb02295c8012b78c28000c0818ccd0001e08002080007f04043c805a0808f8d000bd8807008002cf6ba018806c0abf30007a06ace4003c2abb0c0094083f4ed00009c806c2a09cc0458c664040012080259301f450808e0802263007cbc802a080004904e600c050080051b1c4c20804c08006d900c64880080824780048080094f360088801601d3f4007884a28400c01336ec01620800815068598813208004c10412a4801a08c690003c0800fe9006bf8802a1049d4001c1232ac003e0288100030287530009a080161506d26c81622ef4b8004a1f417400d209dde000420204d4002a08c342d000028801639612c0060058b5400540803517001764803e,
  0x80926b000258804e457d6400240e4ccc00181608e4003c2bb42c0024b3a5ac02f60351e8055605124c001e08001eb08003fb008311005c02bd68002208bb55b00006c800e08005571357e88010080363b004788801a08013ff11dcbc80040801bbf0194f480121184e800060ff71400240e94b400540a8e26900000c800c082330b000654802c086636b00004480400800dd300e94c801405fbc40052080015108001f305fbe1003640b0e4001234ce3000c8080252700a340809401b558000208001af080092500908d00060821ca30000b8800c387430001238843c003c080a4cb003d3c80705213f404f40226540412082b18000c0807673000210803c08002a10af45880262274dc00661d48c0002408016e106f0088006081284d00023c806008168c10007e4804e0803b5903c8f080a2080013700f974802208f5ac700001880123c4d7c00120209400014,
  0x4549800680800773002138808a080253d040ea480162832d8009202e324004608a1c8100007880120801537013f448020080fc41000c448096162da80004039900001e020c7c001405f5cc003c0d2d4c002e23c2380030080115900445880600dfb48003808030a30157e8801e0590240022043f98001442571000060800dcd77630c800c05662c00309d1df4004633d380000c09093450000188002081140700014c8042080232f012ca0808e08010f101137c80800808105000adc80d6080064d0167b88230081eb5100053881b6080283d042bd4817808005272014d4808c0801d3f10771c816008026dd02e0a4802608060cd00080880240ef9900132080d50b007ae4801236a658005e088cbed00006c80260801bd7017b6080540ab1b800040e589000185dd380009c08000ad8e08d8801a33adfc004e0a17eaf00000880761fb06c005a,
  0xb776801be0800259080026b038e65011808007b5267a8c808a6827580042080241700156c81f2080050b008880811408001bb0367f8815608000e307ac4c80c60e1ae000aa3c539c000608002410160c0801c3293e80032080071f034ebc801ca75d640120080210d007fa4800c084bc0b0000b4800e080013900fab88010b1d0c800260448340018080be6f000e44808a08278bf0002f8812008006410534288066082a8a10000dc8048080033b07e92c81fe080774b002ff080c04f9d300262bb4d3c008a02bd28009832c2b800e201971c00d40806df700c41c800a089680b0000188066d9aa84000e08039cd00d04080100815967000ae0800e080028300fdc480040801d1b000a5c8008b3ea5c002201eb580024080035b01ffe0800c093359700001880123e6afc009e080443f04bc2880c00800cb90028288070879e2800620809cf100033480e418000405f22fa19801e0,
  0x8006652118a8806c0800be1005d60802a0804f9103620480f008002f900641482880800d2d0130a480ae0f0cc00006b5be1c003829e0840024080952d004ed4805408158c5002cb480940c44ac025a080652f0003588060147b48000a08000d310f5cc80480892d4f0000fc808006852400660801b91000878802a080aceb000164804e08000d301ba888066080d1d70002ec805e08159ad000930800c0800101cb0b38806e02491400ee10830000aa2836ac033a20b96800e40cd0b000b4080006d080046302e399009608002b36ec46c802acf13f8002c0902b1d000010802808000590413a080240803139001548800e0805d4700029c80d20815a510026a880a0080028d07891882c694a30c0054aba574002808002a126865c803209d96ef000010800c080c09b001e0880220801d4b000edc8050041e1c001008016cf0012b48038080003b917e0480d20800377b1f08080e402ab6800545f4eb00034,
  0x89e168003c08000250bd1c0802a0804adb0015c480420802b7b0249c8801e4a19c4004e0bc4100018020d200066080febd000344802e081fd8000202c65400782dbfe400060440d80054093903d0000108030676c9001089a756003ee65a5f4017608000f108f01880d8080015d019ca8801608004455d4cbc8008025ae40076080026502448080ae0800fa10010d48042080a2070076e0800e02af4c0016080dc9d000a38804a080357100061c8022202c80001a0820879001084801808037070126dc801009489b500002480060801ef700123080080866d3d0001a0806a06f5ac020a080d4a500025882280805cd100343881340d00c000c60803ebd03620c81eaa46b200014080758900a4c880463666fc001809a4640014555904000c3d0fac00961261100006080150b00b414802a0e95f00048080a31f003aa0812698e6cc008e,
  0x9dbf400226236a0048e08e2a8f000034804c046e24005c63aba4000a0fc1e0000803539000ac1e41b8007408003d102a4108052080246b01d2a4800e9a9bd000be4d65a4002c082df1300031c80220800ce312a1e88014043ff0001e28958c001e0800fb300279880d25128c4007026f9f4004208008db00d110805c0801e0b00cd8880100800eef0017b8812609920401100800ae50016fc80c608001fd008f80806c0800d2b001838801e0800cb3896714805208708bf000048808408001e700c540826a080069d17ae6483360e118001087a24d000320805c0501fb5c802a0801a110fba68805a08d004001e290ba8005a14506400e4080036d007c5480100f3054003602bec000d208001df017e1480487145940054080b1400140800125271714801c4cafdc001e08001af00fc48806e02fb9c0030080b4350001f4802a,
  0x70d7a8003608001c13778ec804a080e629001558800cb97080001608000e502a114803008056ad000d5c80260805e750034d8804c0805b2500039080cc0819913000138800c092220000868d7d0004208068bd0007c4801e34b3d0002831dac001be08dc6790000648004050cdc003201c078004e0344fc00420800cf1006e088042082635f00029c803c080002f25bbe4800601d290015c081a7fd0004b884bcd02500000c7bcb78001c080003b5c9c70801808100a500018080e4043cf800124979c4001e055de800020389540010080002b0c9f24803618a4b8000c08011a7001530800808001af019ba0806606aa24004658213800f80820efd0000f8806c080005308000fb347d810084080044f012ad880640a671000066f141c0018bcb1f4002a7d1f6000622446fc02380848dc008667dc6001e4166cf8001a,
  0x75b1c010a080070901dab080580375c0000e080ce4d0002a480dc08065ad00174c807a257e58009aa9e33c016499b41c006c05839c010c06fdec002a080008b08000a703118900b408005f32b25d08002081c6a3000e5480640828e0d00011480560800e1d5d8248804012c6d800a8b640a801340843c610000a0801c0231a8007e080139300b10c8068496424028c080043f03cdd480e608016b50011a8801c024a80001e08c7f5500006c802008001cf03c26c8066a37b78001201c034003a45fd2000e60b4e3c010e08001a5014b88819e0802c9f000df481ae080051701e7e080063710dc00060406380018080020b40c03880380a8d580012080b46b006a1c80e8160764007449512400284bf65400440829fc007844e5f400041a694c00060802ce9016890803c0256f8021c08005d106cf00841a262f2c011a,
  0x47c84003008abcb900002c803c08001eb0146b480360b304800101ce1f8002c0800fb5189740804878251000180800049080007f15c081000a080086994e0fc8006080061702da20806c080176300cfd8805a080263f007a34803225d650005208000d308edc48092095fac1000028801c05cb500018080002f08000e311c1c1005a0801f8501061480084405fc0040712b0c00061aef50006203b8ac0142080018501bdc8801408001194ac6808048106c9004c208235b10002e4824c23afac00345cfcc400480802e9d0011ac807e0cb8200092086b80900002c802e080033b23d660804a08003a9055f6c805e080112701ca10806008010930f8b5080680bbb8000a2080184900193c80040b02140012040e90001209f5c40030083673d00009c801a080006709eb7880120802b3d00860c80ca30bfa0002401c0980078080364d001608801e9946d4003008007ed6c0ec48024,
  0x81f07f000ac480520814ddd0005a0806e04fcf401ec08013ff00359c8060080085301b484800c04261c003a0239a0003c08165c70003a880320f199c00400dfe54023c0b9cfc00c442b364013a08004550039b08310072930000208153550001f4802a03fe68004e080e1ef00017c801608000b5022b3080840d9b7800420800e7d03bcf48018080d4b1000c9c80240aa94c0026103a00002a088a0910000dc80460801e890009608036080534700270c80fe0800c9d01b3b881900817c95000828825a42188c003a08016090afa70803638ab7c000207f600004619695c0008080b8f70002cc8006080064d13269880364c6d5c00300800acf005ec4800c08000fb0425ec80060494d80018083aff3000088803a08014a1002d3c802a0800cf70a21b0813e080067f046a64803e080160f02beb881660800eef065d24802a1fcb78008c0800ec3001dc084cc732eb801d6,
  0x100001f0a990c804608003ad017958803c080095f05fa0080482a4170006e0817ef90006ec83b41532a4020a08003290f40a880480800c5b0a8148800a08000a748186c803c0806c3500522c802608093550019108028175920005008007b508c5c0804608000c7080010f05b29d006608051cb02644880262c1fa40046080025f011af081140800a21042078800c082ba050008708054080c88d0056288024080669700096080680800287892c1080060804337000dfc805808000c50171cc80060803607006b28803008008f900d6c88084080075104c6e080320803703002f848022080009508000b301960900d808006fb0036a8800e14e51c0168021d3c00043a35fc00d204a8b004d0852710014886fdc000120801337001fa48014580f8400480800a5711f0fc80a60d88e8002a0800c0b03690c80a808635b90000248086080025900b58880580802e010008e88050529c48004608023dd07b3cc8012114828002c0803a13062bf08006,
  0x800d69344d9c804806fe4c0080080321700134c8106080116f015f60801ab5772c0034081152d0011948072089256f000060802c080cbe90003b8800c08002e3080052900d07100ae1196b400b408002cf015afc82680802a6d00387c80980363ac00de24e71001b6191d3402763b7f38001c08003f103fa208012080294700222c8018080ae49000f848056081fa47000260802a080018d5c62dc801608012471c57e08014854ca80010080b3ed003e88805485b990001204d88c004a2a1ca80118188a4800180802b4f000918837a0800dd3001e2c80400800dfd05b31480440393140030268bc4001e08001f71520008016080049d1deaac80300c1a94001808a9345000054807408008e90773a480a007116c000208080030002f88040080159100211880c29c54c4000c08015c5031d6c80340800b1100330c8014080188f06bbf481ec08061870003ec811e080332500214880140802267013ab08096,
  0x80033b006198800e01e914003405b8fc006c09e037d00000c800c096948f00000c80386ab3140064060cfc004808000e90476dc80380a1ccc000408008693c5b8c8008a5ae4c0004091c20700002480aa0937b800644ff950001a099d537000014800a19084800141e74e0000a406adc00a80735fc005c080035f00dcdc803a080122b005a3080200807883002e9081b60289840004081900700015c809e080004908002cf070ee100f40800b7b0334688038080013d00e1288066080976f000e848010084d8b5000114803e08000c701342080180825f1f000070851401ca5800080806485004d98803c080008301c180801608009fd005784808a07b240002a080107b05429480120801d39002a1881f40801ecb0c1ae08058080023b015090800e0800d3f00b4448028080c6eb00662480b00803b0301ffcc80d008176390022d48050336e84000a9b51d0000c9be5d8000c01fda00012,
  0x70ac4003608254f5000a08800601f5fc0002b9dea800228fed34005672378800040800b11001f20800808001eb0904d0801602a74400600598bc001e088a00b000078804e08030bf016fa481bc080042712f33c81f2080ce210008708216d5a98c0102080080f009000833c08000a708001b10b7c7900202d62d8001e06a0e4001e72cb50001e1bb30c0012081e90d0001908028080026b5bffe080480801ea10bb7d080b4080055101ad78800608034010042e48014029e54003c08b5bc001802287c001603f1e00014083463d000058803c08036cd018280802408000e90af7a8802a08cf49700001c804208c300700002080840829477000b6881740810763000110826408235610005d880a8080062b481118801c08018550023a0804e080026502244c8006080120d199008805a171e9403920801bc5006a6080d2080fe1d00025c8004d4cfac00262d6e780040326b980018,
  0x80112d13ab8c801208078e5000210801a84bc74001808002bd1bdc04803c080024105395c81a4b80604000c08080cb01615c87c6080269f02dd98808c080078d0156d0801c084a7350001c8800c080006b026e80800c0814b4b0001f880200808b070001d880100800409b14428801208001070101ac80201f147c003c08000ad080017f043f1d0016037b000020080121f012a40802408025cd077128803c10000070800065565401000a08045f7000474806209cf2800040805c0f0002a0800c080795700055880120804f8700933c801a7163b0007e4b25dc0012080098f196190801c0403f80014965ff00016081294700150c803208002dd044ae0803a0801763234e3483920454a80130080115f0b53f880b6080051701516c806c080b2150001fc80d836142c01da08000c70c550080fc11bc2800301c14680036080755f00802c804e054ce000461c5da400020801499000cb0806c08002810059d8803408b6b0007e,
  0x81c58300126480400801c2700299483a408016ed01d554801208042c50004a88006212e7c020e08415cf000090810a08000b308000c501bf1d00a80806d7f001f1c8006080015d08005cf020ae100b808000e506f2d08024080009d08000c5023cb900604d64a800f80813429000a48802208004b127632480260ec798002802f5f80026083aa810000d480160800e75009f608008080cc1900169080160802cb7028bcc8008080086901f88c8006080384b013d98807e4a63fc010608113510020408048080d44b000f9080ea0801619003f5482524a21b805480801387066b088060097c723000028804808021af023ff8800c0893c0002e08262bb0007bc8080080223100209c804840237400ae08a7e4b000058803003192800100b15e8002a19611c00300803139000ef4800208004070698c080120ebb44000c29e1cc0028080352d016ddc803c0800fad2734a480320800e1700bd8880220800ef901cd4c804e0802f75001728800808005e79d34d8800a,
  0x81ab790000bc80a60800cf117f460814a87bc64018c05892c00e60a1ae8002813a028006e2638e4000a080100f0061988090d4545800320805eb70021dc805a7040f0005201a5a40084080468b040a7c815e11f4080078727088002a080385300311c8010083d5d30000b4806e025aa80082080220900803481e25ca28003e8030c90005c086b8800040801279001b90800c081c837000528806240256c001008004a9009a8c807e0801b7f09ce2880802bd278007e985114001c23cba4000c05f574002c080ed8b0001b48010080083300848481b208039af000a308106080016f3ed65480686c6d7c00120809e270001d080c417d0a80084080061f00f3c0801e0805f3500cb348050043b5c00120807cf70019c0800a0804541002e4480d205530800960800305024fe480780801cb70d54148056080229f001940801c0800d1302ae888092,
  0x664e14000c082cec7000b74806a0474180126080349707da0c809c283efc0002303c70001808a3c93000020801209a1f1d00001c803a088ab8002003d7a80046080015d08001a3036f6d001408031730031e4800c08c5bfd00009480c6c9c830000623b6f40018302d0400123515b000d2080061100323c81202b0e640006080769f001a2080180800a9f016c708006080092b7381fc803c0808e2500029c8076bfb5c00008049ed0005a1c447c005808024af02232c80cc3ab7bc000c0801ebb01dfac80780752dc01320800f4d00bce881d0083de7f0005f8801815d8e800780813f870009e8820a080004f0373348048b9bbdc005811f904008a080425b000c6080320bcaeef00000480100934ec0194ba268c0172023490007e08000a70c2a54801a06c520004e08084e3008aa480a201d3800016d316040006082924f000558800e,
  0x80059302b23c803673ecc0002608009fd0159bc800c08002770800761009a3500580a3116300000c80245c444400ba080013304773080140800265005df88018381158007c08196ed0007e0800c080618b002bc8800610000295de454804820ccdc007e37263001d60800d4f001da48462080064d140f00811a14cedc006c2e20ac00360804bdf003b68803a080083f004a7c801208019310d791080080e7820002808004eb01deb080145a1f78000a05421c000c3e970c003005f994002a03a908003c08e170000e08069e3000b8c806a0801e170268e080a8080010789589081260800841467e8c809e068c18000a08002a108002ab040165001408082f90053d4807608016e101d7608032080175d00550c802808095ad00bcdc801a20fc98008a080799100028481540800b89001adc822826d084012c034104008608394a300005880340800f7f02c6a08062166f540006080011503a5d08006,
  0x1bbba8053408003710171b0802a030e5c000a080006d049cf8806c0800185009ab08026080cee30071cc80161599d800a40802b1301c450802808000c72345a0802c080017b08004bd023789001808001df0592888064041010007810fce000242bed98002a0a71fc0008084d899000134804c0800ddb6f759c807e0802851007da08102080080f007254800c0809e0b001824806632e098003809028fb00003880040800a39045b40800602337c006608322f1000348803640bbc401280835a710003d480a0080067971d7d480c2080640901a96880640251a0004244c9c4002a080149f000e288032081da2300179c80640aec3c00302a123c000c080023b08002e3007fd5007e0826753000558801e04df04005008ba4c100001c81440830b3b0000a481a4097384013e080014b04010080e808005ad0e577080840ddb98008008068d10008f88058303798008c080008bbbcba080f0080472f00758081ea,
  0x805bd5024dbc802c091028100001c801e080f4bd0007f080246edde8009c829ab0028c080224f001ff88026080009d08003b9045b8d003a7e2cb8000608006f70022a4803236560800180800a9905243880180c00b8001c080098f0064508002080062b01238c801608007570ae6c08012dab0bc0050b8fa8400820819afb000a9880f0051858006e080b65f009ae4830408086990011ac81500802f4100369c8002286990007e0806fa3003c448090080094d001a3c806408003df01ea5c801a19d1b800ca935544005455b2040350bfdd840042080035f004328802a08cdac003008000ad1406ec8016043e1800507e94d8000a080582b0004748036081f6cd0010c8801e020dcc0092a11c880052080bc410039248014080d9eb0001e4803a042888000205f7c4000c06238c003a11e1e800420806bbf00588c80a44c1a04002a0a873b700000881f8,
  0x55b108022408009a301037080100800371599910806e080003d06ada4800a1f52a00236082bc570003ac80183b2e0400280801c4f000a7480085ec9840006081b39500044880040810217000150808c86b1c8008208001250dd274807a1f250000c4080007f08001b141d139001e08000c7080010133b18500b607799000ac083585700058880600801aab033c48821c080034769618081ac0800c5f068a988202080490d0029dc80f202b0400004080013700dba8800e0810189001de4804cbf603400322a90a00016080048150eefc800c0a0044021808002c500d3e480960800727006e80800c080151f006e788064293e200026082cf3500059c801022557c0018a8ed54000e055a18002e0f165c000e0803071000d90802a08033c100147480425b6fa80004080055d023d9080e00842c5f000070800a435ad400f60800a3d774f90854008023531253d08098080002bcfac60800a32535c0054,
  0x50ea8001e08037d50536e480520804453005a788054080003d03fae080180808f8300aad0801a080e1350026a4806a080006108000ef0a5ac9003002dbe80014080049d027620802e1e66cc00120801237053220807eb7bcc400d4081315300107c80120a888b900000880180c0a1803c008074dd00026881d40802047007940802235e3ec0074080033b0124e4804e1166980216080032b06862c80284277ac002601e1900058059a00003c0809085000498804203b58c00065cd7f80072082306b000144802c2d8f14007c0a1176f00000c8026ad5f48000a08006fbac8c6c803294ca00019c0ca038003208c144001e08003d10086c8808201cf8c0012080051b00690080540250980030c9dcc802180801433003248804c080232900b850815c0800c9504de388020080c83900288881360801ff3043c5c803208030910012288010080059f104b6880260802d6502e2a48142,
  0x80016701b77481620800a99001d588032b96084001e080a6c1006b48804208044bf001964804e5c796800ea0806e3b0002a4833008039e5000c4c80960800c890031b8801603bfc40066080959f0008d0803208105f100025c802475e45c00460825ae300022881a00801669016bb8810c08002dd008c408030080644f0005a08002081b2c500010c802e08024fb000600802c30548800f0080043f03de68815a080078b03cf0c802c0803e570015d48010304d94004208003773c30a8804a08306f700005c80ca141db0001e080010706c2dc800e0805e2b000ab880a60cff6c004e0a0470000e0800101010304809408042190004ec8050080016101543c80400748d4025440e32c00c608001a50dc918803c0805c87001f60802201a814004e0803ec30003c0802c0805bfd004dd8804c6193b000c208018b30b272c800a090a593000018810a02e07c0364088d7f100011481640230840006080003d1cdab88030,
  0x4daef4002648777800cc0586c0005a0801273001fac851070e6a4005408001cd0bff3c81d40883449000064805808072f50139ec80a2080f60d000258801e156bac001408000f11ccf64801c2bd55c001825eaec00020812157001958800a6011dc00240c957c00121f8d68002003ddd8001e1495c4021c10336c0102083e0570001a08010080cd3d000600803808124970007d0802808000ad2dfb4080480805c4d00057080a208158ed001d048060080009708002a10ce3c5004a08050ed02b92880040800a6f001ad0809608004d559280c801e090429d00001880de104f6400e42873ac0230080109d238954804204184000460805b970059948044080082104f504801209257d10000288190845e6800c001ef18002a084f46300018c800808002ab03f5cc80600b89e93000004800408092e700c8ac809c0e5194016801a3ac00660804eb30061f8800803bcd80016,
  0x81909f000dd4807a080032900a83880460f3e6400120a4268002c1e4280000a8c3acc00080809b63000664803a0807e7300043880620e7154002408007bb0040b4807629e890012e718c1c01d2b6fc10007208087f700531c8062080074b020528800601bd54001e080a24700100080280801ce103c57080a408002ef00765880a60807e710143048002080123700e6c8805212d6a400de080442300cb5880320804b490014a480a60b49d80002080033705660c819c04721401760800d5500ade0800a0a3914001a0800655006f58820208126ef00093c8144803ea4036608002cf1413c0801e09c888100000c800c10199400380801537000fdc8030081f69700041c803c51138400480804de102f4f4803c080068349f35480be0801073003de080720800925006654800e080011508e420801e04e97c0052080004708003711ca341008a0800ffb05d30c8038080c5a100721c801e08017d5035c80802e,
  0x107b9c003c04b9c4001202ced8002a08047b100150480460800a6345c888801408010210254e08130080052710e840811c0b5fe8001808004eb034658803008001330520a88018080094d028b3880067ac024004608000830674d08018068a00005401fd280168095ef800660a06a400fe362ec0001008000e5046e6080b408001f708001fd00c46900d4080044540cd50846808050a10008c080a80820c8f000770800c0cc71800527c2fe400060c3fd80038080035f062e8880180800bc3007bb8802e066d5c003c0802fa50625bc800e0f0058000a0849619000204805008c45c0048080121d00b734812a08026350bb3808054080003b08001e708e39900080471f8001c080090703e9d080600b7c90003c0801df90390d8821089b42800800f28280012559ad4001e0803a4b054418805e1e92c4015008111670021248050080151f18ed34804812b20403e8,
  0x3f2cc4001a0848a1f0000a0801208002bd0eec0c813c2a078c0162080103900324080de080026b5a42548044080aa6b003f8c801e08003370245c0802e3c98ac003208079930134008046a16fac0438080401b00ef04801a0800223c3e8d0801e020774001608010a30550088050080694f00c77880341cbc6000c208005810f87ac80421693b80012080093501532c80840267bc004608712bd000060806208010b1036bec8012b20c28007235fbac001cc6aadc0032080541301bf98808466653000300b98900084d7d98800e20805eaf007cec803c09d74c00960cc06000de0800989001e5480b6080640300ca78807e080e447000244803a111be800380809f3b0005a8806408040df024030802c20cb48002a0801b7f008d2c812a0804243008c10848808018f5096f80806a01d334004a29ad580004b302b0000696be2c00020800359004600801e,
  0x87772f0000f0800e0801b7301a6fc805a0f9040008806bfd00224080074501b158810026fec802a2121a0c01cc03bba4002c083072700005c8076080025103fa9880140802a6d000e60800a0800065033fcc80c075d13400120800af3005208805442abc0007e0801e8f0060cc80800800dbd00eb4c804203bfc0003c0802029005fa880940d88a001140c3198006804389800060801241002c2c80541d93fc00060800443072778801879be08006c0800335045920800c0804ad500042880520c8a6c00600801e6d05ef74811c64d65c00ee08001255112908152054ac4004608064850014a0812008011632132a083c00800f5b1a77e081aa081061f003ef4805a08007512348888086080402b0145cc80180433f400160823f090009308018081fa330006c0800e0d540c00341f25f400080801de103f3648006080035f0096e080180ce83000120806dc3000974807c,
  0x32524001e08293630000e0800a6a166400680800b7b0187b4807e080300d022cc0800a069cfc00480ddcac0096080010d01f3b080c8080214f007ee080482d27d002826de43c004ca395e4009608001b700cdc8803c05bef0001208faae7000024804804da6c01400812707001234812a0800ab55e8c7880061330d4001482b584007804a47c00960a812b50000088004080b6090001b08006057534001e08013ed087b888062096f35d00001c80308d95140004a5057c008608e07003c660aa9c015c17dfdc0010025efc000c0804a5d0005dc80020807cdb00107080280805f3b00cea080480800e3516a6108032080528100227c801c0b1b94000601fc0801081448b8001a0809751000d04800608022390021c88022078f84011a0754e0002a08fd2400140874a2b000164807608c34f900007880aa0824cfb00008c800a,
  0x358d1c002608035a1035bd88012032a4c00ac2d9c54012c08489cd00003c81020809cbb00aec080060800409004cec800e08002930d0888804c080016f149e8080ae97fca400200800295259c34800408000a357e04cc0b0019e740036080330701c0d0803c0800859001c18809608008235c89cc816e0808f1d00041081200802a2500457081ec4609d800ee080024b02fed4805a040bd8000c02dff00050080024101a1d0803a282564025407c7bc025e29fc48003604486c00360898bd500008080100800c0b2647e0803613fd7c00060800167066bb880080802beb0368388010059d18003e08001b15ca5e4801608028f7007dd0802aab6b7c0006307050005a0802d4d00210c8080cf40fc01a805259c01ce08004b100399080420806689009024808003a66400de15c250000c0dcdd800ee0801ac901a004805a224778001e08007eb004b3c8008,
  0x2e17c00440daa94002808035bf019aac801210f068003608019a90062c480600800f59010e3c80200827c830001b4804e080005902981083ea080cac3001114803a4c27c800549b14e0000837c4f00070080009d080013d2d8af1004a055a0c02fa08005bf01b7d881024f4f14001008001334ee28c806008018a701a0f4800803adec003c0800115133bbc802e08066e30052e080ae032e5c0018085cd5b0001bc803c08130e100351c8030080085900ab54805408000ef088fec80080800b5101f00c8042d75ac0003c0270b8001029ebd8004e09dec7b00000c800808009c701bb84803a09da2800ea0802b990008c480c608001c900b47880d4129a000382080017f3d52ac800e08003cb00d1e08028080079f09dd1080804c2a900010931d10005426ac18002a08000710ffa5c80da08036f70104c0807008013930330608038209090001e0802f830025e4809453e32c0054,
  0xc20460005405e0980002080a5a700ba2c80941ae434008451cbc400801cbea40046080046305e9f88002045bb400dc0801ce100201c803e68194000060804e2b000d94800408066b900078c805608052ff0065008004082bdb1000198802a07b9fc0006175f9800120800503005c64809632e2d8000c0800e09001950801e08024f7002184807801f374002a01ef300038042ac000ac080001f0b4e88805a080637d000564802009ebdc000ab4c360001e3947040006abb53800cc1287000206080513500085c8030cc0a9400100805d5b0286ec80561defe8007c0834f130000908054177c18005408011a1002280801a0406e4001608011c3010860803208018d9142e7c803a080003d0a405882960801319009ca482c82dae54001a080025703093880480807b1d004ad88054080341902bee080180802ddf003b5080101fc830001e,
  0x456f3c004a4a2828006001a3d800c0019be800a008000a32ccd7880d8021918002a08488bf00012c801e0800fad0486488014075620003c08a5d01000028805e088617f000024804a06a118007202c79400460833eab00013881020801fb5002634809608002b301cea8801437ac30002a080875900cfc4803c771a040096080222b11ff68813e0502e4034c28b18c00f60800059080006704ada9007a03e8cc00060834fa9000088805e02fab400380800f4d0191fc80225d91f80008080a7c9001108803a08003c701a10c803c08048010093248006080fff1000a208074021f9801020800a9902debc819008122110000fc8038080018d08003730472b5007c3409d4001a0809f61001e9880940803cdf003510816a08018f5005c9c804e0800c11010a208240080005317896083cc0e495800301410c80004080a8370007e0801e0ac18fb00000c8048080157f0a18bc803207f5500028,
  0x8b2871000024804a0826b49000070801292f84c00340811ce90014ac80060801997003588803c1189200084098508001208042f102c88c802a08007c9031ce0803008018c100ab0080020305d4003412b46c0038414ae4011a080092f002f30847e0ac5e4002002ffd40016080016f04cb48802408afc0002a1c6a1c00200e257400061df06000ac126d980012140ba4003c0800b2325a9f4802a4c4958002608002dd035cb4817a080ebdf002c0880d8268a9800d6080ab19001b9c800e7e092000280507f00062082693900076c8034080116900ad9480140803c6b000c34808208003df0184f880480802f1102752880240292200054058578004e0800a93001a94801408013eb001c3c8006160a48000c0802911010270808e0810e7f003114802a71ece000080800a3d09d130801c15f018002a7819ec029a10a5b0011a,
  0x13d78c005a030850006662c3bc0010080009d02e46480440807a59002d7c802406b08c001e081542b001dc880c60ad3e4008416531c00b403b3ec00240801cc9079144801201d750007055ec9000180802ce3000720802c0806f6500b40880100802e1f073068801a08000fb29b5bc801208054d100f170807208000a33e20cc8006084d83f0003a080a208001510187cc80460804bcb020490832a041c1c02482864a4002808710f500008480240813c97000e4c80320e7310005254a71c0032080016f029968818c0800e17163310810e078a9400de089def1000028801e0803be1007c24800a419da8005008011a1003868801c080891b00507080060818abb000abc8036411b880018b96988005abb9404005c0659cc00b20800943179658826c1a3e000244080079f024d9880a80800dfd6c3f18800e08004cf00811481e00804a1d00052c81a40800175010a9c8040,
  0x48ff0000808251db000b00801c5e4ef8004e077b5c005434af4c003020afe4002a080016700def080300800dbd055410802a09f82e100000c80200f7f040022d6c278000e0861679000034800c0b18ec000402f064000c08043ed0086c4803c08003cb11d8ac800e16d950001201e9d4002808957250000cc80f80800a8b1604a48034082ea2d00048c8042080ef2f0020a0800c3d0d880068080008b2d33e88010486b88000c792cc0007a080eb6100475c80060e3e4000400333c0000608000bf6759e480120887823000090804808005bf03de0080481da4b0009608008bd12282c80a211130000d80822ac30000f0828210ee34038a08080950044b880180803413000a38800c080092b5cc6d0805008008c3313cd080e40862df50000f8804e7a2b64000c08019fd1447648076080166f1b8f28805c0808cb1000470802e0802b3d0c47c4805a0800c610074a0800e,
  0x82449900032c80060828463000710803608026cb076bd4801008033470061a4800e023fd80028080179b092c588002111a0c000c02e9cc0006081df81000bb0800408006fb01159880d2031fa400020803b4500166080240802f4503cb68802a082d64300029c80d20804e5f004be0810e09b4f5b00001c80ba0807f63001bb0811408002592c3ea880d00805b010003a8801e080011b07c4c480980808eff0003dc805a08f1325000058805437f7c000dc0801499013cf880020809e470001f48034080069d0066cc806208084f100840881082edd98005e0d3c2c008408022310f092480440b455c00340d6a4c000c080075500aecc803208051cb000f5880528e5ce403aa080067f7788e0842c0800049080051104f3a900528cd18c001208005170cf30080180801a030282908032080110b209524805a06c1e8000405ab1000780800515022d408018062910000808000b50ed58080360fa3c4007608002e306ab18800c,
  0x800ac10064b0800e078dc4003432d804001202d6d8000608003ad00423c804a08010fd048518803408003a1270060800208020a1004744806413c62c030831c1a4055c1bcf24001e080184d002df0803e08030b90009d480161d389800300810e49000288801a08006110316cc802404c1cc00060805e7300028080722f9f3c0028080139132997c801a08002810301d880a201e73c00120800b99009b5080367cb9d4007208004d558a6e08046080c6910088d4801845bcdc003c080f17b00024c800c04371c001e080042d84be9880148382d0002e085698100003c81a40800aed018bdc836039ff9c00260800b9304f900800a0802bcd00eb74805a0809f53001cc8805c108c80001e0865d41000134800a84ddd0000e0802383000a6c80f60800d8d176cc8813c08004cf04e39080020800757070604832208004cd182cb880ae08001b111f484807a0800679007918803c08000e9080016f012ca10012,
  0x81b8ed0001a4823c501a2400f6080017f08002410a67b101f008dc21900003080360807597007ee48038083715d0005e4800a0826beb000120809208002870411048016d9dd3000200801fe1030ad08094081fdf30004688026aa404c002a024ae8003a28431c000808010af034124809a0803469001dd0804e94221c000e0803edb010b288028080096b007218807432f6e00090080062f07ff00849201eddc021c08047dd007afc81e008245b100014c800408257d50007d480240df10400184d895c001e1f7ad80048180000508000539bcb990044069a70001e1145b4001008005cb13e27c80120800329cbf850802a08002e77772dc80ec0800bb9001c0c800a0800d2d0013b0800c0800493030c18800c7c4e2000120807d6300039c801208008f51cba38800c0803f3d00c84080080df250005e0808c27001f748006080ad5f00070881040330e000fa09d83c004e080357d00969080061887e4005a,
  0x22164001e0800a31014820805a030ad4005078760c002a0803f79000e98802408001af014530800a0803acd0011c480200800449610ef4803c10001c101093c800c081cbdf0000a4803003288400b814f0ac00060802cad04a1f08044080060d00a4188070080085f4f5fd880e608007cf0129948046082918b0000f0801205b9d4009608011471ee9a083443315b801800802069003c68822001b5880008080043f043918803008002f90134c8800c3746f00072081dc400ba08046c7008db880120542240016751818004e0800dbd001f4480060da1c0000e08005ab08377480a203bba0004048f9600044028d78006a01cfec0006110e38004e2945340008080098f00e72c805e0352b0003c047fe800180801ebb0094c8802a080018500fa14801802ba1c002c081c4400100270cc0078051bdc0054083d50d0003b48480,
  0x8c6a0001208014b100b1e4801e08008e14ba500801e08000536cbc7c80201fec8c00ca080135d001f50801401b358002e080022d27d83c80360800949a69200803208076330017b481b4080031d04a22c831a08000290d1000801063f42002d80834e4100017080041ce9480066080102b0270fc8074080009701b63481120823251000510801808512b90002a0806091bde00024080085d0958f8802008180cb0000e88006820214003c048ed400400802f0b00ff9c8044cf0c74001e08001f30edc10801207660400e801bbac006e0800f950689c08048064210000c109b8800100802c09001c98811c28db4000580d1070001a053b1c061808020ff003824802e0800dd52429108018080a1ed0013e0806627200400180800fd100171c8018080119b0687b48024080bfa1000444801808008bdb6a36c82701c8f2400300800b1577d9cc8008080106900113c8006082426f0005e080e2,
  0x10000434c0130806605d7cc001e021038011824166802820849d6b0003e480ce0820a550000c882f2049884004e719748000204722400421586f0000c3601a80030080fd6d0041c880a20800445055acc80340801795000a44805407152c001805226c000c08260a1000114802608004070c3350804808119cb0024a0803a0800f29019c2c806c080017f01539c802c08080030008b4801258b8c8004c08005abac5d80801a08007e1002dac80103ce0c4002c08018e50d312c8288130bac02da0801fd300fc9080608bef9001bc9657180030080259f01aec8803e587f540058080023b00864cc0440800a610ef944804208057af0007c0801e080259d00183480905f34ec00de5c9f680184087415b000120800208003b304935480040a25c7d00000c80240800e2108334c801e42a1d000bc1b31a801b00f3e0800543ccfb0003a50829c001e,
  0x810cb70001b0802c0801b9d000ad8803c9453200016080010108001f7015505002c03bd7400120801f9d024a8880a2080009702026c801e08380830001e880760a9f55b00000c8002080534b0025d88072085232b00002c80367efe68001029c5f8001808001d30800313009a99001e080052f115884801e233b50009e0803d3f0009c4804008047fb003c0c810a080060d0294a0800c07ecf8003cd98bf0001059355000b0655b700618080025901fba0828002e6e0000608021b3000a8c8032344090000408001b12001a8803008d0bd10000188014081181f001a20806a94cbe4000e1b6d30001c083267d000438801e1d649c0008082a12b000a94800436213c001214d0c0009879e85000120d2ab400040236dc0090493344014603d6d80006080348b013b64804608017e1030a20808a08003df1e70748054080570500081c805a09539830000308078080094f003b408008,
  0xa04e140048080b8f90034d4801401d4a4000608285e5000aa0808208ae94000e1f3d0001542507e800382555f800d6052554013402680c019c02daec009e251ce00028ad835000840569b8002408050ef000b40802abc148c0692a9fb8800040db3c0003e080050304d33c801209bc20000c27396800160805243004854803e01d020001008025e103264080cc1fc8d8004a684dfc007011d3840030698bd4002a0800277011d008068080351d086ad0802e9e33c40098080082120270c801046d0f4000e0bacb8000a3ac1c4007e040818000c0362400020c36500000603ef54007e080e4e90000f88030034f1801de08125e700012c802615e4d0064219cd3c005824990c003c0800a67003abc803c30d1c4001e08045550004508060,
  0xc8ae64002409ecf4004a08006ad0244a8806608022db099fac800406aa3400143734d4004009419400241bfd74003814a44c0046080d4e1006e28802008059ed0062f8800c08cb10d000070801c08bea290000a8806608006a305223c815e91c790004c08003474fd7d880f06485e8024c023ca001a404c5d8002083a478006608055ed002f8480705685fc018cc35f6400782549640002080b40b00986080300802983001040814808003131e1b90800e6d5914007814c1bc002808001a5035544807a080050b0a196080068602540066080127d025ad8802a1b0254000a0801085365d608044175fd800c6442dd4000c38c404004c0802d1f005e8c80380319dc002e34a4900008080ba65002d80807c2db238006e0800b471c65a4800608078ad00c7a0802a0820c210005b4800c1cc7d4001208002b3688fd08016,
  0x805b97004bd8802608013af00bdc4802a663718000a47b20c001e08022e106a66880600892f1b00001880140802b4f034eb08036080122b009a1c80d0080bfad002f1c804e8d9498003e0800a970088cc8036847d60007e0806521000d0c8208080019100a4c480e608078dd002a0880a20800517010c648060082209f0005d48042422000000408000fb0800101012079000e080808d001d8c80643b6a6c007e01a628006801d2e802d6080b7c1001b2c805e081bd250011a0801e1d0afc002608005512bb4e880e81c6cc8008c095bf630000108034324078016e01cf5c00624193c80046590364000e0a9fc000108f63a00014600c68000408fa3000203146900022ad904c002002e61c01e0c46c2401c619cb60009008003a100f6c08002053ad40034d13b2c00f20809851004030803c081314d002cf8834208016331a003c8028,
  0x8059b1000b4880420a0efd500001480be0800565033e2880de08000350aebc481b608000ad24c750800e08b00c00780814e7b00013c801232696000420801edd0a68d4805a76cbe800880800823010938800e30353c01da049c4802260881edb000054800608291c7000090800c0803d85003318802a08092c3002c9480020800d7902bb8080240249280018088f0330000888040310878001a281834003a080149912d320801a5be45400dc085a1c04020964c8f000030807407bea80030026ed80006499934001c08039bf0298d4806c0807e6b0008348186080006b08001bb05028100e42b8948004a2ef4840046081a11d000108806e08027a705a1dc805a0800b150b7a1880d808d1e80016390f6c005c0882ed10000f4800608003b90bfde8809a080030500ce94846a0800ed1124360800612caf4001002fcdc001403ae3400060800175012200808e080033b01356c810e,
  0x850c6b0001888060081e22f00024880a60539940002aae958002409ae40007e080158f2bddd4805e08000530b7918804a080a76f000a54815a45e7c0016e084333f0003b480061862580026082b01f00014c801601cb6000201947a0004e02d80c0084091b02100003480f0088f443000044850808106af0022ec80183f8b14000e077cc0000a63051c00380800955012824807e082ea030006408070229e600030080252700528080086ce810007ca896d8000216889c003a08000113a92008002080055701045c806c0aabac01f00836aaf00036c8072080102106f060802008085d5000920815408019db004a2880060807b0100038480a20800047080010f64954900d42b478001ea0506dc00e42140d400de08002f93eedb8800e080280304234480721392b8000a08724910000cc804e08001a5033f188014080007f01d330803408011ab0387188008bc91e80090,
  0x89dfe00070889140001e08034f10031ec8078080010f00e0c48030025164002a0800f5300726080841450080152027574001208034bb01e43085e2c6797c0010185574000c080010100f95480127569300012080fbe9005bd4803c08002f5106be480ba3cb6a000060803037004f7480ae080142f07d68880320adb04000a08004cd08c580802c080139100240880180286d8004c0813a41001320805a097b0c0066081949f00096080182d37b0001e080016717375480ae080e6f30001088018698b08001a08001fd56e5ac800c04bc440030080183b006f3480360808c47001c908042080091d268b8c80900800bf5017a4c8100099ea9d00000c81b010c85405a01fd934006c037c74006808005ad00496c800a08001f786e53080440800a310b1b48805a0800c77041b04802a020cc0005a3477dc0046890400002a08008e900482480380800b1b0f7a448012,
  0x8021fb0a30e4804208001e72cede08058024390002c080008308000b301b4e9006a08005510030e48036024d0800020b91c400a80800d3f03878c808a09030cd00005082620800647004074808c1c343c01ba0829ca10007e080500814afb003080803a5e2414000e0801d3f0177b080ee081e0b30001ec80060800dd3001488808c0800aa90105b081ce0818d310001048148da871c00720ff0600012226c44000264c5b8002411d0b0006a3800003b357dc80140801b9d004f6c80369f777800047bf3000042080010f0800257015e05002c08004fd06036483ca0802b55012450809e08020b9004844828c61dff40020080085d0296848042080038f0088b880ca037734018208003771182a080180800f6b003910801c06f1080002080cfb300011c801632f3b8000608001993d8dbc8080098084500001c800608003cb03e9508004080063d004ab880200813643000e3880a8915308001e039304001e,
  0x808fb7002b50801860cba0005a08007c9025b54803c08003c700fffc819e08089ff001308808c024260002a0800f4300254c809608d2a9f000020802202fe44001e077b20003808004553e0690845408006230046f8800c08035410172b0804e218c940008046924000c0d9ffc000c043c5400120814c2d000790804c0d9ed8002a0816a0b001a7c8090081112b00105c8012080060718570080320800503d4c04480fc09c4fe700001c81720805b490126c0800e2ee0ac000a0801a1101f8308048080214906bd0080500800eef628ea081ae080050900b3c482b4045e540024081d15b0013b4807208009e30017f0804e087125d00017c807c08019cf00d974801e0428a000ba444e7c002a08079f7001bd8803c08072a30002a0819808001fd00a5f080186b1900001208004630eaaa48020066df40030080130d00edf4803008003d1015374814208001a502a94881e608027b300b37c800e52c9d00066,
  0x44c180036083a84900004c80fa08b8c5d00001880422e95cc0084080ff0d00012c800c080387d0008c4813406df240096084eb5d00028081740809c9d00f5a880460800095080037101992d008002588c038e0800593947af0800e042a0c000a01bcc0002c0807f4b003058803c0807f43002a50800a0803dc90426cc800c08026530ca134802ab8d43000060800b57007a7c803801ffb4014e080089b031bd8808c0803c290011c080a60801615000a2c810a883060001825d530003c2d6e480220080240b002b68803c0825add000180800e0a19fc00b20800053080008b916e0100e64968bc00f40328ec003201af08005a0846a8900038c806408067bd00de54803c039a74027255b130003608048f70042c4804018daf400140800a6700397c80160800dc94fd0d0806c080008b05e608811a08062ff00198c8080040e04001810ecac00ac0809af70025ec8044080025f08002e3012a950052,
  0x10aaac00fc1ec944001c8a3b3400320335f0001c0802b31004a88804a6215fc0046034c98004a0800a6f08d314855608030e50004c882601816d8000608005ab0cb29c802e080022d00c390806c11ce680006080041b0094ec800c029f0400686570bc00360800049080032904f77901da080160712158c800c088082d00001c800a237168003094d3b80026080796700436c809a080d03d001c08801a0812cc001e3a9eb8006443fbc0002a08049e502895c802008000f104070c802205170800f0080095535acd8803c082956900033080b03cce50010c05e818006e07245400d208014b1015ed880160984b2f00000c81040803a870003f484740397e4027408b19f5000024801e08c02630000188006080016f4dd234801408003a110145c80103a5b94000606b328000208026f500e1ac80ee0800f43013d58802c080e3d10001c080429048f40012,
  0x808c1d0002f8807c1107c0008a033e7c01be080020b2872d0807013899000440801051018f588024042d0000f4090f4ad000018817608f706900005c8082064f980078080fb750004f8804e08004e134c1dc80300801a3f0a7a9c802cca971402d00800dcd33169c811a0812f790008508004ab94f80002080006da44d548046080d58b0008e8802a17fab4000607a628003e01fedc002a212ff8001c08001a308001af01a13100bc76fbc802680ea018013a92d16c02c8080a6990001a4802c15af94003a081d7a30003a8803e0802f8300853c81200801655010684800a080116f01ea38807e08008dd013a0480600325440036a59300005a0822fc004808019db00209480f8073f5400340800bc303cb04804a01e290001208023ad041164802a04970800280800335096b58801807cc08000c0800dd500474080260800f17001514800608005bf01caa88012,
  0x8008410048a88012080055d11cb74800c026214002a105e88000c092340001e08055fd01995c816e08047b1007f08802a08071ef00204c808ad16dc0003e5c4ab40232080002f06c360804e080db8500638481161d24c8028e0816987000364806c082966f0004cc801001af94001e10001c90541f8801408004450077208004b25ee80006061a64001ea8f69000140663380066082116d00008c8154081d351000a14806e0b8c1800160938ac004e08021971529d08036081f7bf0001bc808a08058d30003f080c808022ed00158080a0080010f080026b00e7c100484e4950026c08007cd002ca880540800e6b0088d08202161334004402ea2c008204416000aa17113c03ac71fa0c000c0aa13c0002080201b005b88803003249800160805ed902190c801a311168000a08000f10ae3e4802c08035dd0140248018080018d296e4c80100a67be700000c8092,
  0x801dd70037f0800a0821f400980388b4008e080049d3b1150800e080061f002dd4800c2d24f4000c72bfcc0030080058175169c80180801d390021ec80c6131fd8015a0b4d44020ca915e40010031a94003e08004c146ce40800a8b1604004401e6c400e208405410001208074101fa8028084feb8003201e2e400520800fad015870803e0b3554007208001250923908118021060011008001eb08008230080c10004080c5c3003768804e08023450077048020160cf400100802f450007bc8012080026508002cf010669004208311f900015c8012080258d022b90801a08010e7002f8480220384d803c0c26508005c080b9a100044080240800095064ac8800c108d60001625727400864712c8000601de2400040856a1700017480321087700006080529d00988c803c7a7814025208174d30006f8821c079d500024081e917000d588010,
  0x8385003a8179700045208009e300455c802e080001d080004f389a01003e1bbbb4007e2b2218014e03ef4c002a09bc88005a0615cc00140800ae52b1a8c805464aecc009a08038650496e08060080002f08003fb094261000e08a8ec00280800af3260d3c800208011d704987080180800c41002c808078080cfcd002c50800a0b8f5c002a01baf8007a03c394003c25bf2c011a789ec801d20800757db77ac809e0861aa10000f880e23bab1c010402df4c00240801f01004114814208002652cffd080489b0b80002c0fe66802800800b5d0d70b88090c75198000208005651ba8c48022935f400002476bac000c0c2d339000004805208056750279008014027d2800d608468df000084817608001a5020d408142cd890c00ec3b9a5c002874c8a4020a083baf700018082ee0868e4b000084805c0f791c000a3a25b80074,
  0xceacc03961a87a00146080074bd92884800409bb4b300000c802a08000890800599048a09005a080010d09144c802006f31c01ba08003d70399f080b0080006d1e4e70801e0801777002c248016084e1ed0000a8801e080064100ba3c807a08007b5015e98802408007cd085f70801c01f5d8002a059f4c000e2d5ea8003008003d1018698800608c198d0000a4800c080570700f53c8040097773d00002480083764e4007e41b348004601fc8c0048182cac02000800b5160685c847e047c4002c608003590319e480241c15dc0006d22960006008002dd0065e0800a080e0b7003ad48050080002908000bf28ee85003a08008510059b8802a0820ad300012c802a08008c3005b50800c0808cb10002288080179948000a08001670800239050a850026080003d08003a9130da90034072270000c08fb9ef000018805673111c00280800a6703a2b48050028d84003c08000c71d671c8040020fc401340804a87001cdc8046,
  0x19cbc01620800503003a5081f214b62c0128080587b00c85c837008082f90058ec8038080022303ffdc803c030b8c00180802975003544800c68ce6400ac081827b00048c800ccd164c001e350640003c4bb3e8000608013490059c480144697cc01180801093002d3c8008081001b0013848028080653f001adc802a02eb30001e031b3c000208699fd0000708028080077306ff60807401ec38000a0fa554005c080008302667480780d75dc037e6dca00033c0a0af8019c08090df00039080c23a666c00b41115bc001008567650001bc803808024d9002774800a08007ed349a40801808003d1069ab080380e61e0001e08017a5000e2480160801a05008dd88042c0ea3c002a526f20005c080118d002b78802e5a0f0c007e5941500006080003d08000ad31176d002063ea4c006c019b7c00a036a77c002cb74b1402a4,
  0x16f34400b0100005308000bf02f3d5004e0c04f000100804f9100a470802a08011d111952c807a0a6378004c45555002f02a82d001ae0800de5009c54803014b83c002c0800f1700a214800a01d298006cd3b2100020084d98f000310801e080cbe9000164803a57c9c000020805cd7000db4801c0804ded00a884803c08007d319b66c80140800a9f5eaa4c800425f3ec006e447e00001002bf20004408003fb0066688024081265300133081660800065080026902424d000608008db0c2b68815e81b8dc025008053f5001eb4802002641400760801697006450807808004cf0be14080e017ff000162aa8a2c01680804511001dcc80402962d4000c03da4c008001ec14004c08dab37000024803808001cf1f3b1c804c08fb12500003c806e01d128000a0824655000a8c801408c5e250000148016080042503b430800c7e6f18000e083162500023c80160800d69001ef0810e,
  0xb3328001e8f5eb4004226fd780006d18b3c001804aea400060800935af0ce08032042a4c001c080085f2a9bdc802a0802a8300d5f08074080021d05822883fa035424002c51802c00280800053044f7c80120217c800540801d710112e080440bb0780010080040723aee88006080103d0057b480a40802beb0a83ac80220800c07013b60807804ff50003ec6d1ec006a08000d3011b20816a08025f70a2e74808a01a8880004080055100363081ac5188e8019808001fd113cf8815c08000d308001390306d100d685aa5400a808004cd003714806209ed76300001080281ea860001e13358400864ee9980024083a31900011080220874afb0000cc8152081a4530014c880720b3c6c00b408000c5091a74800a688ed8002608013c302bd848006081f43500115080160800623039abc806c08758a70000cc80c07f96bc01ce0805093004770812e080095f00b2e480f4,
  0x812a0008635d454000c0800359080040f00427d00280800fd105e3bc805408353e30000fc801e037818000e080b413000494801608001cf8efbc0819e3bc1cc00140800d7916f3e4806a08019b1055fc8803267c6040052080001d080009745ed010030360f6001707a654000ea1d312c008e197b5000960be55401ca0a34f00006080564b00506c8052312ae0005004a9c00018082f21b000130804e9bf3bc049806ae4c0010021abc004e082d3410004088006295bb400427ce8880008080009708001331251b9001c1ee9700012440c4c003803a90c001c08011a5001d6480081e9e0c0022040890002608004451025ec8142081f93d0000c0803601bc6c0122860a700324076bf8000c0800959311990803a0800137058644803e080169f065740804007eb4000504122a00046084e72700015c802a080006d080008b0d14c1000c,
  0x46c004001608007091abf80805a0e1f3c003e08013190013d080066ea0c40024080040708114c801805822c000a1a6ad8007a0261ec002a0800a7b05687081f0042690000279e76c00460800dc703b100800e08ed70d00001c8028088c69300006c81b83eecc400a0050ff4002c01e40c003621556001ba080094304a36480782164bc0032080254f0f6e48822c080082901860080265ed50c00640801d7d000a2c80e008062e900197c805a274018000c0801979207520807208b0d6b00009480286e8f2c001a0642280112080cce500087c80c0126f240026214108006008000c7c2a938800a080118304abec804e0800b3f002658805c2e2c20003a2d239401a02ae86400dcc807cc0020080019918dc2480a20804c79008770822869382001e4080163d07789880ce0c3b140022052f3800c25a112c00ca,
  0x80007108000c7734449001e08027c100bf7c8012075348003c082702f000180802410ca28000e080d7ad00395c801808004190135a4802e0832323000270805402347800069a40f400328101d80016095d6c001e0800029080025f1bea9100de1e627c0014b60a04008e08000b3017af080f81b9f200574080247f006ac88290088995700005880cc1e298000720a4fb4001c0801ea100666c80262352380016085688b00012c801227a788001e395dcc0024093cb40030080692f021a2c800c080074b00f1d4805a08033a301120880140ddc300004083c36d0000d88020131258003608011690de85c80a61f851000aa07d4c4001608003a95d8c1080620803599035a34805a4d74480124080004f11781083c60800821080092b001d1d000c0d91340002103e2800160804855001344804a080177700f538802208020a100138c80f204832000b808045490016b08302,
  0x82a9c500006080781b64b000b42922480032bff51c00a01000025c1365c80c808007cf009e2480dc0801273000e34804a08029a100ea6880e208003f50b657486208cfbdc0052080326b086460801a080004308000b303828500520922305000018801e080044501245c803c0810f19001cbc801a0800869002020804608000c71384bc801802cd0c002a08089d10063f08032cfccbc00240806d390006048058085227700018c800208303af00019080668ef70c00104b3ec4000e081f46f000278804e73e04c00842749640006024d280010091f3650000188054080035f0241b081b80800ec301328082760c4827300000481500805e130004dc826a080102b13a4a0800c083c605000058805a0809d610002d480a8089734300005c801cac3dac005a080a1a5000168801261f6ec00200800eb10023148022c8b410005a080128f00606c809c0803259003ad4800c548934001280eb48003c72e430003c,
  0x43a0401ac06b404009abd3ba00176ceebbc0130194c1c01980800d03001284803008010a502496c806008466c0026092f380048043408004202cdbc003492fc940008080014b1461bc800417fc040086091018001008001b10083e8800e0800f250012ec80660672500018080061f004fa080a80fd1f0001e0c9bec002a1c5bc00040317340009208004e11a851c803603a6f00036021e0c00d012bcf40288080060d045bf4801a082fb810004a083a803fa7000220493ec012610000599b9e808018173f10002008f90670000108088204900000e08009d902702c802403799c00300800a610068a48006031df0005a086208f0000bc80182198e4004c087918700006c800e080055d005f188024080267b003470804208002a100c5e4802808019510177b4801208003f100f64880680800d1f004a088034,
  0x80728f0032fc800a31f8780008029888004e0801279003d9480060829da3000430800a08000e3cde32480fe08009a300470080780a304d100001080220802f11017a6c80560802e5b02b2e0802a0800869181564807008005bf04ae74803849255c00220651d800080cd8980030075a480004144cc00020191a8000960e960c000ad055400044080538f01a548800a0d39bc001408623a50001ac804e0800eb90e006085680808281001dd0802608000ef03c14c801e0836a55000068809c080033d09f670800c0e5fd8004019abc8001e08a954000803fae4005808005a700e9ac8008024d040034081fac90004ec801805163c003008b85a300006c80800800dcd161444802a108760002479f2580040513378008c3a2e8001fc080cc61005028803c28bbd0000e0803aa900293c8060080160f001f0480220800047224490808a08216890002ac8078,
  0x80e3510005dc80120802bcd001740802406f0480018db65e80018080135d190638805c080f6890002e0801c202cf8012c0801e070023108120d3a310002c0851349000068843e15a2d4000c08006651c851480600603f402ee0800a9302c0c88046082db5300026480060801a870043b0801a17512400520c27a8009e0802197011594805808001f708004cf02000500240e628c0026080259d000bf8801e20ceb40060080016f0734fc8072bf17e8004e080aed10017fc8034440bbc00120804f3f00ed3080847fc6380030083c3550006188036080098900615c80960ec2500798080006b08000d320d721007208001fd0071f480020803d1b00662880041dca3000142bea28001608006cd43c9d480500801a350026d4800c4c9cdc006406939c001408103db0002a480a015e8bc005c2075cc004e0801003009760808208005cf016f1480c61f7070002687e60c0054,
  0x801cc911431080163ed18c007e1abf38012e21dbbc02100800ef900e59482a008b466500008c80041a922c00080807c1b011174803a8fdcc000a40cbb7800d20ce084028808c3c9d00001c803a0804eb50011d0803631b3b400300a1394003c0800737001f4480020808351000d8880040800905004800803608002411d754c806c080127d07edec80020300680046d7a984001a04b23800046b64f0003c08004cd2127d881be037c3c028e041da000ac080ff8f000138801204dff40066080c3c700277880aa0862c400107fec84001814d57c00060804c0700331880207f98e8003408002230330c0808a0800a63008634806c08f21f500003c80a80808ddf007e6c80380e3c84000a2f5980009608000c109bed4802c08221bd000094810808004a908a97c801008a713b000024805a08001cf01aaa8803e082b6df0001cc804e0a8b00008e,
  0x80003b08000430510010006080f63500042c805c9b053c00520df9c80012080521902e7348012080008b2f4510801808004a9003c60809c040878004824b5f800e60a2904011a08019a900123882040803bad032dd0815608002e300a42481060800c0b00a78880aa0801d530573bc80c603b2b8001c01d280000c0800125025f08807a0801eef000c34803c0b6d04000a080b345000af8802008058b50209488028b2b468010e01a76c027001e26400180803ee7003d74803024d8e4000842a724000c0801e89000b5480b82e8b04034e080a2a900016881b0080031d0817f880080815043000758802acbd514003a1a8560003208004b103cdfc800a057af8000e038b54000608011810413c0811a082c89f000784804e2ed47000540246e80028080321d036078803876d9780018080736100024880222c5b24001a2c8ea00054d536c80084,
  0x6892402ee041920000a0808ed30029648012083cead000348805418000172af180c056bc497c00041015ec004227f49800020807d590038b4823826abc401ec573204005602d830001608ef04100003c801208000970a80008014046aa8007e0801c13107fec80460800029080015b08a511001a0800de50012d4804e1d51800556c65064007808000ef19368c80260801393000cb88030d78c28001c04ef00008c0800223080025100dca90066723ae400ae147640002208018d1081c2480480d77e400180883a400600800d7908dcfc80028b33b800421fcf7c001608000f10f22388102be092c009208010b1005ae0832e0806a7b00e304840a22c99001980805123002f8080040abaf8000808096fb0008c8802808006b903fdf88044084c100018924520007208030c004c6984fc00c2080065b01c0a080ea080009d017d148046,
  0xa4440000c6c07280040080018d011a18812608026c9056fac80b008022a30dddbc8030084113500022480060802e790013908022082ab5f0004a4802008005570e174c808a065f98001e0802d1f01b5d4800c1dc474004e0805455001ee881000800a3900c4c882fa0804ce700e2a4803c08002e3520ddc80680802f410005d48028080142f014cdc803233b2b8009a0803d1b000bdc8150083a13b00006c81b804e5a401960806c5501d9e880c008012291b41b8803e080553901883c80040805083002694806e24ea3800060800e8f053e4c803048548c0006080af4f002c90802a0800fb54bdbec804e0412a0000ccd47b8007008005fb006d08803c02fd300092038204005e382a10017005eab001b0045710010c482538000e080365300a9f48006aa7c10001e27329c000409bde4004208036590009d8805a0828ae70007bc8026080016100d808807c08000672b63b0828a,
  0x8070a50128b080400802db50017d0805c03d568001c08007ed00576080c24f00cc021c15bb1c00940826c5300012c801816f9d40012ad2f08003c0800283295ad080060800dff0037ec801e679fc8007e04532400440800e7d00fe6c801074ef7400785d9da400f691eb580158080031d0cbdc8811e0f4dac00320800f0b000f8880ba1f1bfc007808011f504d77482461ee1580282563cfc000a08000bf021e10801408038710649a88094bb128000120800265008fac808a080010f19d5c8800e06ae7c00a20d24b8010050881800141e06400036081c4fb00031c801c088a13700006c801e08008ef012ba080080808e0100023081080801b6b0050c0804c080075500f07881c2080030101e47480080800b93999bb4809a0803e110007e082cc080560f002ac880a6080ddfb0041f480ae08074ab00ada080a43ad94800104b646800fc48f6c00080,
  0x81159d002e28800a22137c00384876ac0004127be400ba0801051001f988042080013d05c97c800c0801e890063848030080007102790c80300802b33004a1c80a208133c30012488068111068001c0802c6900bee0805c0812605000458800a180b4c006816319c0040085114300039c801e0801d2100a0988012080013302d924805c0811cbd00021480fa08062ff001878837208005b305b97480364ab428002408079ff00c720806e061c8400361e53a8000609f32c004e086c4d9000070802808005cf021420803e08001eb0303ec802808008f5001e2480080803ad502eb7c808408b33b300002c84fcd2828c000808828a90000448054081e1ed000694800608002dd0658c08022086667300008480080801fd30c3f8c803403147c00140f84f4001602943000120962c4002608000890652c0807203a9fc013c080023329ee24814a08176e3001b308014afb1a80090b935d8003c,
  0x801e1306b98c804807acb4007c9b8f14001e08004cd1e1da0805434a2c8001408016d3006650803008007730050508046359cc4002c080019903bffc803c1d869c01aa0876963000140802208091bb007e3c801e026c4001340800137080021d01b519036608688c7000194832808000651b10d4801e125700001803f690001208c7cc004808001e708006b90080c5003c080871d005d3c804a08000434a4fd08028080517900b3408024031e18003c080017502fa008038aeee300040b8b630002c0531b8006a0946a4001a0f889000041b0348006e0800eef0b3fbc802e4c473000a408026c3012a288022026424005c03fbec0034080bd8b000e34806ca9e804008c080129700e09c80a00802e9707d85c807208000130ccff0800e32b8ac00220809e2300045080385bd360008438a568009008004cd003f888486080403f000ed481e0080155f0053ec8132,
  0x1a35c04060801b2f001a2885960800a394807cc802e0800581048360805403c888002407113000147f4cc8003c08012313b78908004031c980038c0cae80030042038000a05fdb4001a08002bd5fe8b080100827f91000510800808057a901ef40802a0808f6500a0048018080f6df00408480040803be300ce64802a0a1460009c036df8002a080759d00051c809e0801039006298801808101bf0033f88028080007104aef88128080009d0e157880641d718000e00a9e4003d208105d9000124859e9db660000208005f30b720c80d005f49c000e02a8e000068d45dc004e080808d000218800c19da20001c0800815017538801e080637100521480664b9420000c779028003c082d39b000b10800c080fc950030a880180803541013458800619721400180801df9001c8c800608004e11fbc00804a089ffe300002c807e04db30008808000df080011b00fd21003e,
  0x8073df003d84806008097430005b4808a0292b8007e081ec0700011c81322ae88800ee0546e4002a080095f03e238806e0809b35005bcc8022080024b0800257018739002408000f1016ad0803003a1700002080a079008b4c80820bac4802c008015972c07f8801802da580024049df0001c082586500100880020dbb0c004c17aa5c00080800115012ae4803408031ed00b52c801e089227b00007880441e1b40007c2875980576080983b00db24815c0800713008ba4804a0c21d00028080007fd34f408006080a0b70033fc80144bae1c00160e9160002c293e78002e8411c400680934c0300002c80720c44f8001808004450225b88012080078d024f7c8070080092f002bec803005f6040026080214f012ad88060082a68007e08017ff05503c80360800509710e90800408075d100406880322b6cfc002202b140008c090467d000058804208007ed02bb5c8078,
  0x802737004430801605f7e4007a341e1000a2080121f35e9b4834e0241d0001c1b07f8001a080328d00064480b20800e8700a02080060804a810004a480540817c1700015c8014082265b000ee4804643afb8001a080022330727c80480812f1300100480f0080038f012e6c805808009fd01a8bc80a2adade00012025a34002c0bc9653000004816008001f306eb5c836c142134000e0800a7f01ea70801208297b90000ac80d00800949213c0c800234eb9800a8047158003438a870015e0d3d6c004c08037ab000b9480c80803023085544800601e98001200804dfb003dc080240800a61074ac88064169c50001a8f405c00241bf01c00162b5c1800301406b800c6088a35500005480020800a93016fa8800a2e6224000c050b14005613d8c0009a0810f610008f48078140874006e0801ee30704c080be4aa3cc02760800d136f9ee8812e,
  0x8016db00aefc803e030728005a0c4edc028e08005a702318881d204fc2c002606aca80276080059503c37c801e08011e7009e908024080031300b9a8802e0459fc002a4d788800980805eaf000308807632286c0078422ba4005608001332421a080423493040010918e94004808000c519479c809e02161000ca08001d351176480e4070134002c04a8640046070830008604c8440246080202d0046288112080ba25000c9c80125bdcd0005c043fb8009c08000c13bcea0802803efd000081f5dc0001608ada2900003c806801b764013c08011150293c480548822c40032080bea9002fc080220803f6500234c80ec080607900203c8094083504500009c8008081540100026c804603e76000120799ec00f20da7c8004e082801300016c800c7526b40190080018d0340bc81680800265006234802c8f20e40036,
  0x82dcf100009080a8080167504a100800e081095d00038c801e1ef95800300802b13008c988024080c019001a0080100801181005160809002004000023b8904005e0801505000c008008080021d0e8610801c0800f171b451880320806ff100049c800c052edc005870821c00260803a5b0034c080600800955057b80801201c7e4004c0b9cdc000e0724d8000a08002d723fc7c802611186800466f2124063e080254b0013c082440302e800384bc178006a01c2b40078085eeb900012c80200800bb700244c800a08003d731a3708008040a600066080730d00022c802e8c06580018080017501ba68c02009ed38000610c1ec000a035fe800500800607007918804008029470145388032080006108008590376b50030081de550001ac8030080025779eb2c802a0804e1d0033508030080028324c2f0804608034e10062ac800208071c900592080a6080112d0053f480e65beaa8000a,
  0xc3d83d0000048066047c980016080146f00507c801e08048ef046b30809c0812ee70026b8800e080051702aa9c800a08000f12d4188c01e538bb4005a08011a70010f8808cc2f4800078080368f0269f0805a0800359bd6ff48114d1c6cc05a6030208011408012d100604080460809887000ec4800c42fef4002a0800025080015d0b2ed9003009646dd0000188038d1b0a8000a0807ba1000a2c800654d488005a05208c0012479b800044080254300287880120804cfd005e9480286ad0dc002430ea0c007ed49f40003208010c915267480163cfcf000620a7ef4002a0877c4b00006880940801e4901257080080801567061660801e22a854005208018d904b780800203b4ec002e080356503f360800608163f90002dc80062b1e9800540808c5d007320800e080351d00163c813008071cb001a948156044ad806c80800a1f005348805e83445c00120809a750002e8803c,
  0x9569ad00000c80060800035080007f9ebf39001808180af0006d880cc082159f00039080320802e03000e54800a0801aff008358802c032d8000580800161cc0330801808725e3000060802c080552700aec8800a27083400ba08082b1012b40801808bede900003080c0227c700008080028334f000802e080524300077480ae082c07100010880b6080609d015e3c80fc08016cf00250c80ba08004270800493009df101f83a64800172080074f1e957c80305ba5a4004408030a30087ec801608044a503199880300802c09000af880743052c0003008001f74f41208034080018500a128800e0801db7007afc807c0800d85006c9c803037bcfc003c091a62300003c812c081961f001c5c8398085fc2f00006480280802875000b04800e084f76f0000b88004085a6c5000150805408004ff2b78088012080266904a40c80aa081e527000730816c080179b0832688006080048b0b35ec803052a8d400320801ec7028558807c287070000808003d1007e40804608011631495ec8008,
  0x16d7d8009e08094c3000d1c807e0800407003b2080e2082ecbd0001d481162935300078080011900ef0081f20812fd70010548262028668001e0871a7900003c805401fa1c00962d02e8003c042ff000c20800b23002dd4800404f55400380456d4004808030a900530c803003275c0082080008b534de0807408806710000e881fc1a25000150236ee00002080026b05f35c80c6080009d020830801008016e12c04908050494d1000122324d4002408009f70fa664800452a1e4003e0898f0b0000208022080004908000ef47343d018001a2bc0122405658032a07418c0010085f441000054801e08020b9046308802a08031ff00a44c8062023c50004808058d3001040801e080085fad843c8012080115f01ac6080040800595005dd880022716e4004614716800b4080076d4486e0807202dad4012808322f10000a481da066538003408000959471908036,
  0x17c0f400140209fc0024081014b000e0c807c08099d7000174816e113838014a436cbc01c80800fb5002f9482e2080046302c40080cc0800cf1004ab88240080021d06d0c88006080229f010e24803009558c001e09ffc000380802bf90008f080060800b29002b9c809a03c3f000140801ca3001be8800c08001b105f8708018bc17a00012080641501c6648066080aeb900017080120800b7b396f1480120691180072062eac00400802777065394808608186590009e88060080317f003c8880340805273009e70801408020e7011c3880beaa535c045e09f310900001080061bd00c001c0800a9300d4dc83680f4e8c002805a57c005a08001c100d218800e037b7400040805047001c8c80140802add00d184802a1ff1680046080836500a1ac8014080808f000a7c80601f9a3c00188b7e340012080c829001ed08010527190002a080035920ca24804805130c002a,
  0x7595f00004081dda70001088618026418001208007bb0043bc804490b3cc0036217040006a08000c701ccd48018bd86f4007e0f72c000a23dd66400c80800a9f007e0480760efe8000ba0885517000054802c08002832ef45480100800d3d194fac803813cb94006402c4fc004a06126800ee08006ad7efe7c802a69feb8002c4be540000611ca34001e08025e10032a880b222bedc009e080071f7e55b880a00819775000438804a08dbec00b82c346c02786a6d1402c4091853b00001c82b208009250467c8804205ea84004613e3d80054080004777658080660883bf90000b4801e080125300a2a8800c08180670013e0802a08077030180848008128fbc007608002930cb9d08008072800009c08740e9000038800635562400580891ea900006c805c08001670f3ebc800a15a2c000120a4454003202af380046,
  0x2ac590010e064bbc063c08004c707d5fc802a08926a700002880160816ab1000594800c615dec00120800e6b00a2008008a5cfd000123744dc001061410c00600a38cc004a07bd88000a2a7914005041ee7c001c063b34000608004a3568b60805608097c3003614800a0456600062080121d002cbc80d21395f8030c080062b08007bb0030a1000a0807e9d0004148066090cc0000608013d5018d44801212e0700006756d5c00120e1f6000a22da32c004e027300001e01cf4400d82b362c0072087e071000150827c080eab3000288802008022850030e88072253abc001010c8cc005a08000e508000e9015cc10086080da9f0001dc8022033330002008006f70581b080044afaa800180718f800cc0731a000080809ac700055080300845e510004908018080010d00fa4080068061ec0052918b100080,
  0x537d8002602044c004e0801a23004970805a329704000a0801a89215a48803008086630058f8807a14ba54002208008150574b08054080085f001b78800c08438f10004b08032026b2400483ad9a4002a06c9880004080006b254a008078258450000208003c73d2aac807208043b502eb888028080031d866bc88042b0ef1400120800137080037705ee910002068fec00040800bcb1d95148024080b15b0053ac80d40bedbc009403035400720b932806681000013c96d488268019a28009601b06c00261fa9b0002808001d3018b4080141003480016080019901278c803e08072d70031d080300763900012080806500048480060802e2d02f1a08030081b49d001a00800a08001f3008d6c8050178ccc001ed6b790001235be5c00165c13c000300801da7001860803608011c300b4cc803608157b7002b38801e051c3c00e00a496c001e,
  0x8340e100012c808c08000df0444bc81c2954ae8001c28fec0005a081304b000354800e06a4b0002e03387c00b628000058c56b8801627b184000c0809d550035dc808c12dba4000a1289e8010a0e5f4c044208000610b1c60807a36b87c000a08006a100eb68803c01b9600024080007108002e3035da9001e08076f100806480562c287000ae080b2bd004f3480220930db9000030801208ad6e900003c800c0391ec0024c2ee540060081d429000114808608097eb00fb008028080e81b003e708140080227f00077080420832f930004e4803003f70c003a08023ef09a5d88080038438002408010a30012d080a608000670345e4803e08073ab003ff880240804285000e80805434a6f8002e01db5c006057e4840042080018503982880c62d80dc000c05c814000e080017f1f6a1881a408641230000b084e008006df2a7130814a0824c1f00013c813e2aefe00004,
  0x853a7d0001c8805a080b11100360c80c008026b304f704803c08001510583a48020044ccc00161942b000540ba558005a080025901aa9c80b67a4928006c08001a50093b080100803d21003ff0801a4514ec00160802f450045308074058d38001009c04800540800013177e40801e080130d03d23c807e14503800061645a4001e08003290de6c0803c67e198003c080b5ff009c9081e213dd0402860199800006369c9c000626734800120803dbb00291c802a138b70008608026d500b8ac80060815623000b68801604227c0008103fc40022080049d0392b8813ac72dac01b0080026b2b5f34800a251bb000a208010af00b7e48062080029508002b30075f901dec4ec9c008c11b70c000a0814aef000180800e080158f073d9c8028847a04007a0800281070ba080102ea40000c2080993d000e5c819601b5d0000e0518e40010,
  0x8794c900013c80480804445000ac4809a080671f001098800e08bda19000044808808000c1080051504131d00069d83000008080fb00034636c48009606df44008cb6a87400be0846d3b0000a884b80804bdf0005f880100821f470010c8800c080146b0014a0803008001251716c0803207732401420823efd000078826633a4cc000423b0d4003c4999d40014080041900f7b4802808042b5000c24800e080521f000428800a048804005a12ba30007806f9c000262ba4bc006c05a5bc00102fccdc009c080e83300030c801408011c500c29c800c6e458c00120573a00048080f9a9000170800c3da85800420801f0f0009ec806c0802c2302d28c82b8036e14047e0801af3000f30806808003df1431e08048810290015c577408007e08cc2c002208034190836e880020bcdf400360800c6d02711880100c2538001808032ad020c588018,
  0x82acbb000c7881c2214a7c008007588c003001ad44000408d028900005482d808003d700b73480220806b0f0093488030080632f008da8809c080006b23a720811a08013570383c482580800a3d002c4c8020214acc00100801b23004014807a08013690012e880a808002cf080075700707900c00817f9f0000c8804e2ed6cc007808018ad001d6c820a03630800b208006fd001fd48038d250d4002208baa0001a08221ef000aac801001e6cc00180803f3b00b5448036277b900036046254005c0800df32ff10480220fd3f8001e080376100429c802a080015108002390c92e900a408eb1000066d153c00280a42a400bc04ffac067ed55f2000280802d3b00069080801dc57001c8870800001008013c31cce60800c1705f80024c7f680001e041a8400060800b9b013e78804a0805fe70005e4800c080028d0f571c800c080072701033c803a08000b30800481041a010002,
  0x80008b160930808202499c006c08001cd0c1764801403217c00480800f5b052294803c034f3c000601f8080010026088004e01fd1c00060801f0f008e50803208020b1009a9480660800c775ae9c0807203a4fc013c08002690358a482420a26e00004080092b00184880202d66e800280800805002a18805608085cd00049c801606fe10003e05a57400060801a930376188018061b880210065b18042c08001c10125c0807c78c8b8001e4ebba400240800bf500bff4804a02501000782bed400022080050301d94c802a08001f704d418802a01f7f4000808001fd8a6fc480040878ef300006c80540801a0301b1a480200bbbac00ae081d351000ad8805808000ef07d748809808044db001618802e08004c10354e480260801a89027d708006080058f0aa774800a0805d95015570801208000a307950c80120813a990001688008052a48004008002690d0b4880f0,
  0x7030f80038080028d0090388018025658006a0806b11001554804a080103d021e008118153030007e080058fc5853c829c0808e790007c4801e033e2000341845480002023e54002a08013df007d20803a029dfc00260809d5b0019a080940db7c8005c0801c8b0a1e00800a01dc7c00081000cfb0036bc804208005150071f8818a0805f4700162c82c00804f2500223480be28951800c80dd768008808016eb03c9488072083367d0001d4821e031f28004e7c8fa400660894b5900002080041ecb88000e0802f4b00aeac80105c56a4006e080b0870031008010084c52900012080420800a810b3cf480320800c5b0082788022080b28b0005ac801208004eb00bdf08002080043f00bec48018080164f0016dc80460329d0004208003e504cdac803808079d9000adc8184175a64049e080020b080033b0091c903003c8478000e195524006608001c9009370802e092828100003c8002,
  0x4583980358aaa9d8005a3f12cc002a08000710d824080b06476e0042053c9e00094080751f006d98803808008a524f44880420803a5b002ce48040236184000c3e862c0008080319904336c802a56e8e800ac0800b5d213cf08014c0bc68001c08034ff029310803c0800841112d58801208000e9080038f05a415003c02a744000e0808357002d2080480216d0000408223ed0001c8815808004c1009ba880e80804327003978820408005e716698080f8080775d003ad0826202be8401ce08031b1002df0801e38000036908ac8008024adc00dc214aac0066080067f002b2080860bd61c000a08099bf000540800e08069bb001b74806608168c5000988801e257024000c71b1d400841935bc004c0c2f4c006c0eca84006808015c5000e3c80a20847d230000f8804e08040df004d8480127e4d480034080204700531084a607459c010011f964007e,
  0x415188003e033f64003c0800653004724809608016f9006088803c0824df3000c10803601d944009a084edbb000150803007e090003231282400f0080510b0381bc802a1d4068001c0802605008160801e08001b1102da4805c081cdf300065c8046172b600098108a30002e35e0bc010208008270d56f0812605bf4404f408081c7000dac80520c66180038527d3800540ca0a0015408164170002888066035e5c0060089df010000b4802638c860005ab36edc0054080a5610030ec8096080540d003ce880121893a40016112d8800500812d25000128801c08001eb07dcd0800e4e84ac004e0800ceb853418804808053f300069880120800d0f002fa4802e019b7800540800a97038700804209314400f2082ea2d0001188046080014b11b1c4801808d7a400ae08014b100108080de0808b13012c3c802a080077902a690809e152c3c019e,
  0x645e5c04180a6e9c0006080f2b3000648802018c1a80046080003d08001cd3d7b75006c0d9f14002a08080c90009608014082303b00048880a008000e50f72d8803e10853c00060805fd5004c1080600800d2d05b3f0805802e800001a09c44c003cbf04ec02aa0800095080010108ca010116080004908001bb0a426d01800806a8d01763c80068abd980046137a24003c080069d0193a4800e0837e3b000728800c26c590007c01bac8000c08016db159780803c193638006c88ffb0003c08033eb04edf88050154768002408f3f000d20800827001e04800a28b5e8003008f564d000018814a080856300024c80020803637020b60804265da2401f6080059508006f1005131034e0801ddb00294c800c08114df000ec4801e0804e530003c0808029fec00006023c3c007e080143b0020f880722be7f40010da604c00f8080089b08f09c80460800a6303b65880140808dc5001c908004,
  0x8004fd008b60803408001bb009dc8813456987001a2070b240066544980006e084eb810001cc84ba0824ead0000f08008080090502dce0801e19097c00180803e11004994801008104ed00011480860a0a9d700000880660801aff001bdc80061506d00256080201b123c6c80140801ae30cd57c8016083259d0000f08002254ddc00340803577000d8c800605bd880032aa305c01ba0dd0a000b60800821002464807c086befd0000e4809608ee30000209f1b4000a05683800b63b1814001c0827940096080015103c43880260641bc00404a9ab4003c0800cbb292e54819a12bcb00364080458f0013388050a79f18002a080058f04cc64800ace0b20006c08009c7006e28805a0a53fc00200b2ea4006c13e7dc001e21df400084080015b08001f300c8f9002e080d04f000414802c080569b012d248052080002f080010f0aaee100e0088a0b50000208006,
  0x8001c93c1c98808409c42000980800ab500da9083e4080236b125908823a0800c11137c0c803609bda4d000008803002ba380034080302901ed80801254339c000608004cd08006830056d1001e0807e2b000b34800e080188f0059f880160800c2f10d87480060800139010a4080b608002d70800665005a1d001c43326c0054080089b00be44801a0206c0009051eea0005e23ac3c033e243898000411dae0009608003e5012d8c8020080dc5100122c808808018710738fc800c1ab344010219af28006206c3d40022080ca010060c0804e0807cdb01548c803e084e431000058828601eb940270082bfc100048c801408013df04453c801e08107b70010d8806c0800b5d0f820080940800eb713da1880506421580018080014b012c8880340800d69076320804208005932153f480620800fad001d788024080b3e1000890804c1f1238002002666800240800be1ab5d70800a107acc002c63eedc0012,
  0x800083080055d024079008c0803fe9001940800a08224e90000e4816e019b3000f00800a6704ca7080365272bc003205f1200660031a60001807e2f00024080194501484880040802519002ca080721c5fe4003208016970f2ea8800618c214004e0203300010080020b094770803878e860003a01b6b400f80804f3f00ccec801208d1671000038802816c098001a080189b001a6c805e08274f90008b880380638c800421000d8500f44c80040689dc001a080033d0237f88054084989b000040807c08012b3030768803804f1a8005808016330397f8803e1a6014001e2f407000069eafd400122107400010089e021000060803c08000671224a8803c080022300879080500800fbb008f5080a604016401260805bf3003918805421b8500218bc5a6000420765d40004241eb40014080285b0048dc8072080069d0553b8806a097b87f00000c8006,
  0x848d150000508022708ffc00300811d110011f4803e0592f0000a0800c1166a614801a0800061082208801608060cd00984c801a221a3800164e710400c6027930006008011f5070e30802608000c7080035b0139cd006c0801c27003d048016080be7900042080440c72b800701be8c800b40435900014082857f000278800a297d440024080247d00126c803c08001a51b2bec800601fe48009025d8f800020800a6106809c801e080eb6f0067e880ee08310b100005482ea6a53f80010080017f02c628808c08032a70134c0853208004cf004bb4801818b6dc000e08058bd00c6508010080071f829d1080800e96500016080103d00d98c801402fffc01140806b0f00295480480802cad09b68c80760800fe9000f78800208e084001c080625100ad34800e11d0e000121a413c000a0aff08004e08006cd043ddc80660800833439b008032d5b834004c2894f40096,
  0x214b7800860800acf0369bc801e9d14a0002a0801d6901291c80040800c0b02e05c803c082c47100005480260800283008780801c0800b9b1f9b1880185b189800300948780006097112b00000c80549611ac01dc562c1c01ba0804c0d01beb8801e080032b01d394800c66d14c003c0800827151af4809c12f504002a0815797001680864208009e3001bfc80062392b0000e114c940066077bd8002463d6c0001e027ca4002a7351100010080b5010005708018080011b017220801e3f05f4005056d3c4001c8814cc000208069c500623880060801d350917ec80420802d1d00a53880460800b2d0ad5bc8008086058700004c805a0804efb00bd988010383aa80050027b08014202f45405ae080089f022d48818004fc48011208070570017dc801a04de30002a01e9ec000a0f8d18003c05c2b00014085b9810002a8803c,
  0x80013d057e34802a0d4ce800440c01300030080044f041690805a0818e9b0000dc809413b36c000e0802fe70009c8803c14ace00048029150000a080149f001bb4800818df240028080043f00950480980b1e8c003601e68000481b6a70003408009ad980a7880486f2268001e120edc004a032f0800043999600006080076d002214803208000958d8ff0800a01bc54005008008ef00e50c81245f4a74047c0cf96402d6080df2b0031f0805801afa0005c026be8000408014330070e080421217ac003004b6b4004e0800529005820801408001c9045308800a9dfddc0032080094d031d808096732134001c32208c0002080018d00d4088096080002b92efb4807c08008052024f4805a085097100024080600800133035e8080120202a4002a08001d30126d8802a07c44c002441b5fc002c085995d00019c8016,
  0x80017f045ef4800c2cca54002608033830314388016080048b461f7c808c080a6ff000c4480182b56ac0010040344004801d6f4001e0800493b4073880660268d4013e080090700426080741e693800880802a55080448804a0ac93c0046064ab80006080009504083c8024037f8c00200803fbf03679c8204080ed7900034c83ea082a8d10009888238080007148a6c8807408009a90254808006087f919000154801608ae28000c0800cf102145080440807c190003b880100800c8900139880188d1848000808005f3004ad880360801c4b0012dc801c0801f0d016c44802a15813000300800815002cd080082800a0000a20934c008a025548003e065b94009403f9fc002a080978700f3c080620807d8d000544804001c5e40014019a84008408155fb002aa480880800c4118629481e0080d2bf00021c864a08022e503ec38804625dd8400148cd8540034,
  0x50f28002008004e161fc188012100004303f32c8012080134f00bb60801e08071630002d4800c099bd81000014802a08048cd001ad88030080949f0057f88016080087101bd748044080b3a5000e9c80540cee9402f80800b9b0c483c8314080079d00727c8024026a44006a0802d89000e28804e08e1d9f00002480300205bc002a080007103bd18803808041f30003f880040810811001080802420da980006080b579000174806c2fe5fc006208025cd003110806601ab4c00de08004ff04688880e40805a5b000ec081420804d27002de480a40800233007ec4800610d798001c080076d040d70802a08007e1031ee4806808041150446a480360800463204ee080820800d2d02aa2c801e8b55a000a874dc90002a5530a40062079748046c08190a30012608006080015d08002bd04784500141d04f4005208003590776288026082585900007c80a6100004708000490500d1001447af0804e6080a39f00177480060800a7b0027708022,
  0x2734c00042a2d54004408003a108003a900418d0096091be0000a0fa62c007ab45a580078067f28000c0d3a50047419542802d0081fcaf000158801008115cf000ca8800c02aab00024476268001a08005cf0073f480b408001a30143a480183d1e84002a08003d7a4e2c8810c1993b000aa080878f0004b4803c7baed4000c19909c000c08008bd002b6c8058958ecc002a08008e9005610808a0803be300a17c802a08083a7000d38806008000f10bbcf8800c0801669005730827608002d7091adc81620683a0001e50e3ec00a40b2384007e019de003ca04e0cc00965572200026080f0f700284c800a26f1000008080010f290ef0802808037070010e0800c8e69380050080024b007078802806ded8006e02e8dc004e0808131008a208064019b18003e04e254001608012df0a1c10801a080388f0271dc800a,
  0x81c267000798800e161e54004e08005cb0147d080520800283006bc481341df7a402f22cd2a000180807633008670800c027588000808004252cedf88072bdd43c0046080025f0a7f88808a08022670176c4808c4ad4cc01c0080041900cccc801a2e97980060294028001236d694008e10f9c8000c080084100252080480805215000cf0809e037c4c0076080009508006df01ba090162080044f10aea48086080089b00b94880040821dbb0007b0800c677da8005008021a1000e08807e0805149000d0c801e08000f1030f20800a025ecc00480804faf018294805a3d4a18005c0808b130013d0814e15afec00062adc68060e82886c00241609cc0004082223d000cb48006080fe410000f080621ad11c002a0800dc9004a3880640456f00144049a280024080013d0fb04080660800c5b00356480320803c6b000a308060027a90004008005b308e3b0801a,
  0x80fabd0011f880f408013f3009ff0800808008f51b8800805208015c5018e9480360800a3132b8908006082f6150002ac80e03a5db401124daf0000e6080fad900493c83f06e0a640162a1353001965d620400320806f53005f008022054a8c000e0806ff1003260801601e384001e8e2df8003009d79e9000018800e0802c39001d4480160800e59001d7081460816705002cec8070080047f45816c8014495e7400ee08008ef0785a08026425e7c000408000df080015b01026d00a8080e0d70007bc8078080013d00c3b4801e2f3cd0004a168fac009012ad9c00400801fa503a0448026080040902a17080960800049210584805808002dd62643c81c8080d687001d7c808a0960b19000030809e02056c00540f0ebc027a772b7801fa086e3d500002c801008006c50d21a4803008031c701d00480320801bd7004de080660800b3f018f4c805a023e6000300800355492ec0804608140db0003b48096,
  0x1f9fc0006080236312fbf0800a0ee17c0038067964000408020ef00500480200828ad1000a64803608701d70000b88010107868008408004e10077d0800614e3ec003c2ed33400180801b59006b04800201aeb8005a081f3bb00046c802e08c21c7000078803c52fad0002c08013931a50e880100800af1001608802c0662c0005a03591401f801b3f4024027d444050a0800a670257488004080be6f0003008024088c0470000a8806808004c10035f88004080b20100b820802a0894d4100002480540807f87000abc8078080067f048f3c8038092a5c0006064c5800d234d0b4001c0810c69001a4c8018a8cd7400440801ec100dffc802805823c0080073894007c0f123c0032080013d203818800a96db3c00120803e41029400801208976c006008003fd1d3b148024040fec00189602f4004208000ad4709a080120801a4d1942148002,
  0x811da70002f88040410b380008076ec80030170f480054080097100ba10805e0806ef9000a2c814008013eb000b6c80b40801e2f004c4c80540a999400340801c2701edbc808609863000fc03cc58007c3ce580003c08006fd002358806e0246a400040800985004b84800c0544d4000805fbdc01142c26fc000a08000fb30e0408080080895700afc08052080057705565c80908acdbc013a08139db0000f8820a083c65f00019480be02cec8001408024d70012b080100813fdb0000f0801e10000676d8f6c801208fd3f700003080ae08ad29700006c809809cac400d008001df1096bc801408007e100296c804c08000bf08001990ca41d00f00a5455d00000c8060080128f001bfc800e0686d80162267b8400a808009430190dc8148080ee0900018c801889937c004440888c005a0582c8002220c30400fe7fad6805a4080065506573080480d51800062,
  0x800a2175a2bc813c08000b518fb34827608004a3080060d0047290234091a100050550810006a48e03400c807a53400460800745522a80804e02d60c0032442480001c08001f7009768803208006fb122384805a08002ef046190801804190000b208025f900e154801a0800139016358808e080016102e11c800c080358d02255481640806c7300164c816e17873000600af37000641c342800a4080083302c14081e008004c1007600812c080a3af00131880ee0e0f04001e080006b08000970e1b714008be2f80004053970000600378c00108296d30019e0808d79000eac80320c3fd00010080017508001cd0139b1001a3b07040022767328006e0cdc6950000048028080002b9c08f48042080013709b02880b60800373075ac4827c4af14c0250207204008401c044009e79bd00009a0800377021c0c8090080574d004a9480543da97c001208003350800925004ce1008c,
  0x80c24b003e4080840803f670369488026080205f0144f4800408003f1006a1480b40bdd8c01680dcb6c00249001a400980800db751d2048022328f50014a02685c00081ea08400120800ae50024b880282b0db8002002ae08002a9449bc00240e4c8c001231077800420288bc013c08063670011948116080628300287082e608079ab0137f480260805d0b0204e8800a02cc940074080729b00036482e208036ad06fff881ce0802149004334803c0a159400640801b250e5e6c804e036960004e08008cb0dfe6c800c0800edb00633c802608004d50687e08004080078b01456880360813d570006e480180879d5300009c80062106900086080906d0056e480100803e09001074803877a76400e408064c9005fcc80a80800a7b08d34c805e080003d1425c080120800b5713cefc808a080003b887778804a0805917004054802403c3ac003a0800ef96270a880480248880026,
  0x80728f002e3880080806d2700719880120801b2300367c806608000f101fa18804e24cde400700800e7d341f34801e080017502a7b0803c080032ba591c8800e080116f02900c801c03330c001217dae0001202649c001a042b68008208023f900aecc8024080079d003084815888441c029830ab8400140e321c00701c9b8400c04e8ab40188080d72100485c80760800773003348800c08027770339c0804a08002510800257007dcd00245d9adc000a08000e558641083bc0801b6b034d78800c092789b000040805212ec64004204b6180044082a3350003d0804629e83c018208092a1000e80804613c8b40074092877d000014804002f5ec000e1eccd000540868ccb0000e880420801fa5000a84805eab66a8009c0801aa70038108002c5a4cc002208091c100c8b88044080336b00f080806a080058f131e5c80ec08018490ab67484fc08002a52aec34800e080f0a90002c08040,
  0x1cf134002608019b5048bf880460802069001944802a2a4a28007e0800c730053ac803608000530431d080b40800ed101c3f8801e0800257080034702327500060800eb901ab80806808022a30086f0803008003cb101c30805808012af021de0803008003b9130bc0801e08004490b3ff4805a0800d3d2f35b080ea0802543000cb4813808019fd0bcb5c836214e3a800720803d2102064482b6102c4801760804fa5013214802a08009770022188022a7361c002c08008e1008294800c0800fa70022f4800a07a01000140803a1f0015c88006080c1cd00044c8016080363701fd70807801aa60003e0802a1d0061b480180c8e34000a082ee1d000060805c03f0e800280e94a8005c01f8a0002e080746b00024c805a080044f0681308036080470f033fe4808c0804bcb001dbc811e687c900110022790003a083f9dd000084801808139f1000a2c888402f7a400582023bc0026b2eb3800187b73580028,
  0x15eb18007c08000b53d5780803c080285b0598688036154d4c00960e3cd0044421e058020a080cf19004d3480240800e9501422c800e08000ef010150808208076df000774800866835c004e0806c8300a54080c409edd5d000018801e16a94c00085801d400120801b83000fc8801c07b7b000320828ced00007c800608000718eee20809a0817d970004a48122585698002a0240f400040802d4300f2ac801a0801ecb00f2088166080a3e10036fc807e01d91000fe0803925006f34802aab590005b608021730256bc80380810f3f00271480183dce4c00522eef3000441446e800a808015d702db68808e0800da300618c801e080a76f002220807e08021c100858c8018082d5150009548006080010d0800409018e890056082ddd50004dc80a80824235000164801e04289000120802e7f015a7c803c0b09b4001c1c4f4c0066188c1000680d8c4000245c7538009a,
  0x8009850111a8838005c06800dc086160002a0800425024504802c02b1cc002e0876180002ad9ec4001e036878004c0800dc70534c080c2080d82b0006d480700235a400560801ba7031f1080cc45824802ee0860b8d0000c4804208008f90076e8804601bf6c002088028c0064100003b54d37480486c7c74002c298474000a111d98000c080033b42ba30802c08021590042288088086aba1000078805a080154301dcf4806c080009708000c14fd34d02be0f5fa0000247e25c0060080330701ebec81085a7c6c01780a25e1500000c8038081ddd70007dc82c42d09d400060a28917000008806a0215c40042080059f002d0080540857269000108804208071ad000294819a0b1260000c082140f001148803a037c44000808029a100fc748010090dd4006808020510512e480160801d95000e88808641d29c00c4080040911295c8054080671f000234801a,
  0x80489b027648800cc20880006808059e3002950804609efdc0074af78b401260815fe9000fb0850808002090334e08098080bab5001e708010080112d002a30807aac92640070088dac0056086a91b0000508040328770003c080463d0009788012a3ead40020948fac00d208007d316a650807e0818a43000ab480222ce8f0002c080368b0004e880160805bb1001a7c803c0818fad0015cc800c0807b7700024c801a76e1b8001e046bec00341123bc0086042908022c0800f1703138080ea0800b89201924853a032aa8010a5a59bc003408000df080017f2e647d004407887400660ea268000c0800287080033d00c7f1002839d200002402f8f8003e52c934001e0800449273d00801848da90009a081683b0003b4801e082589d000120801e0326dc002c08137c3002a2c803c3f6ba4001208004bd9dfd50800408001eb00757880180800761002b088090,
  0x8045770012f481a2080011933ef288008080015d080020b08c8b9004608005ad05e104808408006a30050dc805415e10c0072,
]

theorem S0 : RSFrame.seg 52065000000000 52065000998282 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110005151410010455514554541454504111055555551551414514551545545551551454515501455550511055555515551411550545455555041541551555455554555415455451555555455551555555555555555455551555555551455055555551515555555555555555551555555555555555455555515451455555455555515555455555555555554555515555555555555555555555551555554551455555511555555555555555555555551555455555555555555555455555555555455555455555555550555554555555555555555511555515455555555551555455515555555555555551555555555555555455555555555555450554555555555555555555555555551555555551555551555555555515555555555555555555555555555555551555555555455555455555555555555555555554555555555555455555515551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52064999991808 0x0 D0 7553 = true := by decide +kernel

theorem F : RSFrame.finOK 52065000000000 52065001000000 52065000998282 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110005151410010455514554541454504111055555551551414514551545545551551454515501455550511055555515551411550545455555041541551555455554555415455451555555455551555555555555555455551555555551455055555551515555555555555555551555555555555555455555515451455555455555515555455555555555554555515555555555555555555555551555554551455555511555555555555555555555551555455555555555555555455555555555455555455555555550555554555555555555555511555515455555555551555455515555555555555551555555555555555455555555555555450554555555555555555555555555551555555551555551555555555515555555555555555555555555555555551555555555455555455555555555555555555554555555555555455555515551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065000 * 1000000 ≤ n → n < 52065001 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065000000000 52064999991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065000 <= b) (hhi : b < 52065001) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065000 52065001 RSData.cov b hb hlo hhi
