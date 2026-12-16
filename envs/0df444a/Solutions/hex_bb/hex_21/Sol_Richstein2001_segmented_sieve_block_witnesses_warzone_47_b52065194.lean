-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065194
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:53.536807+00:00
-- url     : https://prove2.me/submissions/79fb5518-b6de-4f1c-9856-586a6464bfb3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065194. Every even n in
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
  0x2a1e3c005c080567500067c822608000c11b1cc8800c0800139080078b00f811000c31f8d804740802047021150819898e380012c9b73d800022e35ac0006549ea8001201d8ac00401de9a4004208008692fc9d0800604457400321b7e80003001dc2000c002a4a000187a081000040800cc711cfe881ca04e28c00940801d6900d19480b40203c4012205b700016006edc000026155a4032a08131b3000448815c0800083080008b241a310018080020908003a901870100b80d5bd000200800295030a7080169819b4003c1d33ac00141af44c0082b6d48000660803611026c7c808c65204c00a00b853c00600803ea1015144803008b7b69000084800e08ea011000020803a0a3e6c0062080ecc30005f8802a0800419169054807208010a301ce70804c080334702e9c88020019dd8001c0803607003de08030059f401624,
  0x80101f12519080bc081df75000088805208000e908003a10507fd005098a6ec006443992c004403664c01360801357000ee88066080055d101d9c8008081a7d30008a4801208299cf000b6880a2411c9400de086e1eb0000b8804e09dc94004c08006170f86348024080204d00c4bc801e0264c000240800bb7014b68806e0801c9900553c802a0c35f8002408039bb064100802a3c0ab400b282a7d8001a463b2c008a08000b5036a00801cc3c55801ee08061c90006648508080061104ac4c801e080003504d160807e0bf7e4005c08034970053fc808a030c3800540800e75458c30801608bbbb900008480ae0809a57002cb8801e4f599c002028df0c0018080335b07067c804e080277f00b2a0802a06f46c004608002f90800347015481000e028b5c006a080025f007a1080549c63d8006608039cd00b5a4800831bf44003c080d015001e1c803cc75a8400169866100012,
  0x800043203a00801408ff4800900817beb000f9880060801ca300521c80a202acb8001608000b3014db4804a03ef480048080059900426880160a545c00fc0f926400900a320c0126080464301774880420803e290064bc801a080690b00b0308012041a5c001208001fdc0e518802201b00c0008080713301a54c805a11df80000c2f5ac80004b58660003e0804be500206c80400800b5d0016a4844a080207d002eb081c808000c7080011502eec10020080095904010080d2080999500e72c801e170b6000180803a5b0006b0800a0805e2d0051e4808066b02c00060801b050087708016d563e4004a0bda7000240802cef0016588082617cf400120801e250199e0801a077b1c0088918264001e03192000200c84e0003c0eed48001e080153d00ad148012021d1800780800a39001e288352083fed7000474803c0800481736cd481a45fe68c0162,
  0x8b1fbf000054805a490b0000380802fc300c0b080e868b140005008007c92d172080b27cebac00182361240044c9ef8c000c03edbc002410b85c0004bce524004858449c0036080089f0071a080485d4e90005a5c6fac015e08003e5055be08180080b9f90004a0825e081fe4700008c81d833b6f4001420426c01c207ff28010208005090133948090080010708245c80460800463012948801e0803ee10003e48008080c145001954800608008f901138080103d2960001a080018d00b91480280800445399edc800c025fd4002408577bb0001ec8042080348b03a428801e08008c302cacc80c2080088300e07881c808002bd049268819008068ff0002b880260802c93009a54802e0800815002e20803608008bd088e84801a03f1c00070080009d38a720802a0b100c005a074aa800660804417000b9482e83e9f6400c8242dd40010b099f40006,
  0x800f0d00b20c80ca08048b90006c0818c08000bf1982588426b9fab4005c213e74006a0804291004ad0801812f72000aa241f3c001e0800df3001f1080c008013eb00d85080185d7ae0004008000f110e360801e08080ff000c9c80260f75f800c60884dab00001c80d608058a30067e0800808007b5090290803c0ea35800787703a800480c92a8001c3463e0008c01eb68001e080c3d10061e4800410c4c4001a08014e300bb3080120b92cc003608152b70031c08060130c00000c08002a10d4cd880120802683006de4801e080107900777880181ac128002a08256190000a4803c608fb40046037e0000060800755331d64800208220af0005b0803c14171800969d48fc006c0814f4500080c819008037f100047481e2299330004c080059f01e9488240080062b03244881f408005fb076f9080120325ac00420801517004c58802a0800137031ccc8070,
  0x8016970057488560053ff80006080113901ca0c80340fab8400500cd9dc0052080092f0018f080180800313bdc4808006479ae4001a0804c210215c0803c045b7800180802ce908dae8805a0812f79002a1480580e3fac006c080097700210c8044322eac006408156230011f4821e0647300016947484002a087ab0005008001f700c3b08040bdd0b000141db6e8003622d5c4000c348b9c005832da2c000c0803ec90017dc801a2ba458005e21eed400721e2e0801220abf44038a0930279000010804c08016390136c8801408000830390d0800c0af2280142215cac00cc0800301284f7c800e080005310ef808070080f425000120804a0ddfbc00100800119229f2c807e083a3730002d0805008030fd05c710805a080428900067c801808004ff01def480ba05d3b8001c080065337dc40802a02100c0032339e38005a,
  0x870be900017880280808fad002028810214607c003e39c0580030021368004e08068d1004ef4805205d138005402d180002401e078024c0801343003f60803e04d2c4003414d3240318080019907ffd48288081d20f00027c806c0806b87002904801408002b346472c8040080c45700039c803c0487d400080bc35c00300878ee9000064800a080002908000350aaa0100d40800f6b103198802a0bfabc0018085a589000074803c030004001e08062ff01e0e080221d0cdc001208002f50800425018679005008002f90dfb888072080021d00ba64824c05bd2c012a0cf0a8019e081606900086480b0080173300878c801c0806f610004a4800e081833b0010a8801608020ff0147848008ce7cac0084087233d00002c80ee9d44a801ac1a1da000040800cfb01873880ae1491cc007403026c01786a59b4001e06844800263fb74c001e4e68e000dc,
  0x9acbd800e6140a2c002a0fcf080022029d84002c062044025e184c700094020748002408000e50b91608006029ae4004e4164d8008aa15464001e02c7180014096c80001c080003d13aaa880060800f070d9c2c804e65e3e000260800049080014bb32d250072a48eb0018408004630051a8802a17559c00b0080166d001c0c80d608211b70002b880382c1de8005808001250394c880661b82bc0030080c97d0009b4805a080692f004338807808009e301b58881820967fc0018080082900a004801808e08cd00005c800608007790029488028080010d170da8802a08005fb06a89c80bc04e6940456080101f00b7a08016238584000208057070038f081560806bef00681480066260d80070080486b00ce5880080b5e2800360804e8b0090d4802e080006781b640807201c34400120827f95000948800608414cd000114803c08001d30b1aa4800e,
  0x80478900046c801cbe01dc0044080026500b84c80b88cc13c000e025160002808059f5001e3080504c9670005e0ec1fc0044080002f0c524c804008002e700e25c81280802635087eec801e3558e0006c0800fa10d3138807808037f1021158807801d8b80084080adf500a960811202022c035c69f38c00ee01c2a800260802795001c34804008001b100894c8050997f0400600806c5f009934810c080147101a7248020a66cc400ac115dc401341bc2a400040809a25000dbc807e1b792000189dea5000720cd9bc00a201beb80012080526d004a7c801a0800a5702bc3080464ba4ac001401aabc002401d204002a275a200028187cb001740a0ae8006802dc38003c080011b6e26a0805413afc8012c080134f0270a0834e080044901351c801602d61800181c5d980038080015d964a388058,
  0x86397c00680808d790034ac80460800fd90070b0801a080073713ff4c800a09e0e8001e08859150000b48044625c940006048638000a0506c400303203640014a889fc002a0a87b8043208757630000a4800608e628003a0810f7b0002f4806608004b100f0488018080004308004190667f9000c0a4f10003c02122800500220d80136056a5400180ca08c001897428c0054080044501422c803c080223100150c803ead92f0003608f270d00001c80100803d3f000edc806c08004250041c480a80802629070b848140021a84008e0800bdd039900803e0349b40298044514005a0809a00042080d925001e9c80540271d4001a080036d08d94080ae08878c003c086c35f00003480a00a299c034208011a10032e8818c0800f31006030800e08000e50c2c8c80120364700018537d60001c2533380026121de40018,
  0x801bf70008d0802a7240d40002080040f01ce28809408001998e8c3080140800cb300d4a8808e08008cb606aa4801437708400460800b5d007938800c0ff360018e080b17f00403c80480e3ad403280e223c00140800b0300833c805a036d7800281dd798003c080000753acc0c02001a980004c03847800480d8258009c080569b0007e0802c30c2c80058080108729dee882fa6e4084002a10000839a9230805404a238003c0801f7b0474308038080d0990031c080780800c31002ef0804c080084102dca88098393dd8005a080012500d43c80240ef89c00060d32800028080026b086f7080a83a3ce0007e08041330032ac800e0800e8716dba88196769f14003e080124702152080120e1c8c002e080103d003ae080560809e3b0002e4807cbd2a6c00560819fb1001e50855c05fd780078080002526230880c002cc8800722d180c000c,
  0x8011d10053bc80245b54540036748fc0000608893d1000094802408039e5032b54802808003f116bda4805c0803a1f0306dc801e08008a5096ff8801c02c79000b4080445100124880bc08000a7080010f1832310048080003b08000e5ceae0100aca28238021e0800191312fdc80d601dac0000c0802fc3004b7880140800b6f07e680803c080f7630016a8802a086f7cd0000ec807e0806e89012ab8802a41c74c003c080251901e1cc80ac08077cf000234806c02b944001470e824004e19ddc800601a8a18003a0800abd75375c80500805d95000f7c8016080039765a318849202792400720877041000150804813dee0000c31e49800444f93400016080074b7cbb64805014a40c0060b5d30c000608015d70026d8800a770dcc000e344a58002a080175d02d2bc8028080f7bd00083480140802287000dfc83420657c8018601b074007e086d2cb0000a0801c195b88003c,
  0x611c400900bfc940096472ff80074080013701078082b6615324002a080037103f0c080120803941011d2480060912900024051d380002040c3c00421f4540007237d1f4002808003a900eebc844a080692900fd98808a089388300002480e00821e2900046c80120ce900002a08089db00019c802a084cff100005880060800821160f1c80045f262c00fe0803ebf000ec881c8080077301ad98804c01f0e00014076b88004e71a11c014a0400e800d806fad800240f5410002808001f75b068080ae080352d00447c8012030f00008c080877f003d88803c08047cb00671080100800f67037cb0801e0803b8900fc54800e080298f0542d8801c07b0c001ec080123127afc8815e0801eef000c8c8016349800003cb1fd6804ec3326d0000608058c70003fc803c080000d21fd2c80320800293038978807609cb41f00000c81aa08000e39ec298804a,
  0x82b1d7000480802008000bf1976c08036081e62b0001848006080050301fdd8800a080058103465c803608004eb0033a88134d56b6000d00800133080013905ba4100080807195002410805a080183b1ad49c80841dfe0c017ab00780001008007c90316e0801e080392f00401480540816b170000e481ce0802e6f0010e081fe080075101f91480f208013690086008132080026b9a747c800c09118a7000014800430f74400240800dbd19044c80180359ac00360800b1b001a28805c7f8be0008203c92400da01c89800ea0806ccb000574815a964f200002080919d0010cc800a9ef958000e0321640046080094d0a7d6081620800949044b5c803e08375ef0000a08156081b64f000304800c0794a400a041b104001a08a62950000c88102051e2c006608001010800a5700de0900f0c864c80052080059907008c80c60cdc080050ab290800220862bc00502675d40010080008b0eac548018,
  0x5ee4c002e492bb80078cf8b68004e080004308000895c3905007246393800120800be10fc774803c080020b0800259021f0d00480803d330207b4824e0800c956ac030800c08a448004e080c25d0017cc81e604ea9000e8080085d84bca0801222a9040014080015b010a6c80485f38540012080495503e3e08010080002b0800053496141001e235a1c0092028d2000160db2c4000602aca800ae080002f5cbddc808a354dc800120800833007944803c08000d3080011909fcfd0002039968000c08045ef00110080ee4d169c021e0802d43002bb8815a0800e7d004f44805c08019990164a4801c080166f00293480d40bcd0401540804b1300279c80fc01fbfc00ce08c2c33000020805a983c3c0060080a99300019c810c24279c0032080074b03adb080300697300078080197904fa60804008002a103f5a0801a0801639003afc800a08000f103bad8801e050f64003c8965d40012,
  0x28f38001229acfc000208041b7003dd0801026c5b0000208010f300d8a4800408003292697cc802631cd4800280bd7080002080247d06512c80060819e770002f880400800829106488803c020640003c052f98003c02b59001762a5fb405c83976ec00c8080279d00ab6481620800397005c00800a0801ab900b37c80420811a1f0000d8800208037f7031574802808de37700003c800ecb5ad8002e080013906813c80960800de53ab8d080320472ac003408003710058ec801e0800347016c68803c080071f011010803219c9fc002e08000131eef708002063664001607f500001208be84004e032ac000560276c40090959bac008e162858003208010f1001acc80c60803c5b0012f8824608027af01660c80ee0800a49094b00828a081984f0002a4805208000650899b88018a3d23800140800cc7011930800a088573b00015c807e0ba720000e,
  0x80b04b00023c804802362c000c02a1640066080006d022af8801c753e4000028eadd4000a08009e341c1a880240800f5900a32080de080673f001f7480da08004c165ac7085da080098500351c801e2b260000ba08153d100144c800e0a0d107000010807224bf840028080029522305c805cdb547c003c0818f9b0008e48012247388000608023c900781c80043091ec000c080051b60914480a40bd8c29000004805e0813d8d000798801a0817b40072080017f014da0802a08058f1006bfc80821be0e80038d7967800040801feb001110806e0aa05401080b09bc0588082ff2300011c801c0453cc00128df6a800900800107080026b0964c9006008003cb0f2238800c602880002602a9a400a802e81c02e809c1f7b00001c80480800b030318c48004027684000e14c7e0004c19c578000608032770009fc80c608023ef09c6908006080b56f0005ac8036,
  0x211b0006c080066505ad0882c0080002b080014b23e83903a22c26840024121d840022190ab8000c0802eeb002b50808a0e693400380806d93006bec804c2d5d3c003808007db059eac803409e4cc000c0591240086ac70c800240ec8d000040800ac10934f8802408127130009c080123b8dc4004e037500000e08008410236bc8004081967b001014800c08003ad1cc08c805a081154f0000f08018080125f1b92a080301b258000780800c770052b080200812dd30031d0823a04e89c009a08069d30005e8806e0847147000034804c0849b9b00015c802408026d502eaf480d2057cd8005a070cec02fc067cfc01660313500038087a525000020813c08006df0164588056082bde700085c8016080094f01f0b0802608004a30097f4806c0ee90c0034080022d350a0c801e0672780014080007f154be08066081af0300043c807009615a300000c824208000670280108042,
  0x808ddf000308802e0800b5d00783c81b2080092513112880b208077a7003f6c8632a40ea000be08002c502f514800e058a68001616e9fc0012081b14f000a9880420800493009f6c80ba0801ebb00138080800ddd8000420808e910002148052080055d08006fd0047b9000c0804783001bc0800808004cd047450800c2e70a8000a08002e708006a100b94d001208009a902fee0802608553a500014c80100800233082e6c803c62c97c001a8171a800180800ed10029a8806a080059900803482fc1cb03402ac080f26900023c81740813fff001f04800c0811a79000db48052084f2df000330804e4c8c84001408045d900172c82100400c4008499a4a4000a080046301053080380f11e00022080d9a900489c8020080c2a700110c805e08050c9001620800c0811db5001518804e0b535c001a150448000a0803235004fa48030daf97c000808004bd35de1480160259c8000c0800f17005e50803c08e3b270000188024,
  0x800071264ce481fe08002871374c0816e05498400200cef5c004c51ba54003c043d1c001e0645a8001a0800e9b004cac802805c7540008a79d940024039acc002a080004908001eb037079001c08001375474d080024bf2e4000c092bef900001c804c080023308003730069e500140803029000ebc80be470f28000e08022db131bac80069aa9f00024080034708007db006a59001808012970e54c8800a431acc008c313d2c002e081889f0001b083d2080045d17634c8038080080f00297481060800cbb198b10800808010f104dcc080480800611476e90802a08032c900941c804246212800a20803599069a3c8280226104003e0801faf0e1268809c227f60002e0802c570011c480540d4f4c0038080082947b534801830a27c00100a4604001a080122b001298803a08078d30001ec8096080833f0018a8800208001af108844800a6144f00078080011503bc4080080800823004c708024,
  0x83fa3f0000688022080079d442b6c802c1a2bac0046080076d150300802404c008003e0800bcb00283c802801d22c0036081649b000d8080560416cc014404627c00ba76e238001e05e8bc00040a96d400240e78c40008126dfc0010c53c4c00240801fd3011544801e08016e100151880500802ff9008638847e080042d3388448338043e9400360e45e000101f6500004e1b9ef4002a08000831b825080902db190004a0802fb3051bcc803a0800757a86a3880120800f7f04f05c802a0806ff70011d08078200000380db808012872a54004208024af013a58803804125800220249e4001408001c100954480460801849020790800e20cce4001e0568780084523af000182c9e60006c0efa9800120801cc912da548004285204007408021410cd424845a3084c000f00851cc700006080180800281194c1080ba,
  0x803bf5051508802e35c7cc001a09f71800e408006497b2d50803c08002810073d88046963a740018084780f00006c806e01e4c0048608c965900001485980800bb701245c802635e288003408324fd000090802a081b91f000ffc804a1d77b80006084bcd1000044801008004250bc12480180829a2b0000fc8014080406d0023bc802239b6a000200803f3b000fa080180816b1d0002b08012087adbf00007c80520805ad30032888012080275f022f2c8048080101f2554ec808a080580f000ba0800608030fb00195c80386e63e4000408010f3015f6c80182868540084080022d07b03c802c2aa85c0088b217fc0050ac07fc003a086e419000138801a03cc5c00f00812be3003a9c84300803ae1000b04821e164dc800de13ecec001e22e640001c98b788001e08009a94d700c813405d64c000a081ade30020d080c00805e39001230803008000e32df4b08008027b60009c,
  0xd2597402d008026830030d481420808759002c28805c08ccf0007e4458a4052c081326700015c80300802627004adc80241c7274002008003df00463c804803c34c00066afc580016080327b005604802a081542b000798800c0800a75012ae0801a08004c101c214800c0803ed70229648016083be150000488062118a24001608000955575688006081b14b0000b48008080102b00f43c802e08000df095e80802c24cb080024193360008203f15c008c080050300a52c80720807f4b000da0801608016e52a6e9480f201e6b000d00803ffd006db0819814f100034e080169700714c82ca08193e70024f0806601b60c00140805a1700125c801c2c124c001a2725300060084b619000190802808016a9000d208026afa3b4005a1268e0002810000894c55d0800c04c6f800200770c800ba028fe40016202f3800661356840056af4b60003c,
  0x2f49c001208024b5031368804e0800623ab82a480080807591000d9480060801a23002c508058035d00009c0800755098da8800c08006416caa70803605991c000e098fd8007e02485c00360800e6b0368c0800a081827b00086480240831193000444806c080026bc72744805a0804c55000df880600fe6b8018034fcf803a203bebc0480080ff07003894803808f2489000014800c08000c5014cd48006080013d00bfc080182d2930004808052c3000880800a07a49c0014105a640018080fe93002344801e0812a850000e88036c6305c003c06a5340034620d6c007802115c0014221af4005402370400040802659000dbc8024020964003e858400004e882f2c00ba080094f569ab080222e73340018081de21000da480240406a4005a08008ad003180800647b80c000e0847c87000158802a5f9f2400a00801da7047e8c808c,
  0x8051a7001c28802408048550019108022081fa87000174801a0806f65000808801c08044830004e080325426a4003c0801b2f026e3c8102335cc0001608006f700d10480621000061114950802a080149f0052cc820408025bd083a1c82260803d7b00cee8802a104b2c005401a22c00780804c15001c4480240800d130e289c8018080064700c48c803608c9e3b000018802c08030d1010a0080de01fe4401c20805cc300e540815a085627300003c802008022a300067480520804207002988809c0719d0002a414a5c001e804ba0002a0b385c002408015290326f4801806597c0044080c34900019c80060804e35001a00802408025270e919881320800aab01cbc48480080b1b9003f7481d408022b70281a4807008032b3004f44800c0801f9d00072c80260801a9306003880581119a80002050b84001619f0f80008080031303fd58804c57f72000d208057b50010ec80b60807277005b90800cdabf180016,
  0x16f230003604a2bc004405120c00641f269c00de01a178009c0ef520003808017b9000fd080b4415628004e0805507005c8c8010080c473001c74803e027b500028080023b01eb40804e0807f1900672c800208013910371e0817a29ff5c006418d6bc01400824cf10004fc83720802185002080815637e1940016080041915fd68801a0820c2f000104800420000031000011b8f2954026080094dd2b660800a080267b000b94801208022f70038b8806c08000c1080010f016c51012201d15c014e080020b00eaf080560a456c002a0803ea10048d0800c080e1b5001148803a0808acb000c6c801e083247100043880020802bf9000b8c807608d4953000078803008007cd0044b8834425b7300028080b17f0033c080d210ccec003c08012c1005124804e0a1a7802a808576a3000248802a13e9c4000a080011931d190806808008bd004000802808000710800161193a11000c080dc31000d9880500873ed70000c88030,
  0xbabff8004608004a957fc9c80204a56940034083d97500009c803808014590256fc80162217780012080040f1daeac802a024840001e7d934c006008cae400c221d24000ba080e6cb0001c481f80a34fc056266fdc8000c080a3a5006600802a0800ae500d1f4806208002f92b37688010080125f0027788002080222b008a5c803607cfb800040819dff00081080c008028c1000ff08036021d740014086f0c003a0ba0a800b608145bd00095c809413277400a208009250026d08078026100001a0804229005b04802202cf28008c52f5500060084de03000050804e080d87300403c806a08003c710fbc080aa0d86f40088080772100f30c81920219d8029008007c300ca78802e0808af1004c74817c08048ef0073f480120804e8b0009e0805a08000ef080011b0d669d002e475710002c08086f5008428810214664400400800df30063848026080103f002108804c,
  0x67980004808112a900021080c808000d308002b30417a1010e020264034008003b317771481ac0800e87039fd481780803dc901143c801e995640003e07950400183ba8fc0010276bf40062080362302d4d0800a080116301731c80060800ae700579080ce080c3b50064b4802a0d952000c60800043359b0c81b0080460100064c80460800139080082700d579001e080a4c3002f348096080042d0bc040800c0241c8001e0f165c002c0887dc70000448052080028306cb10816808017e1001fe0802c0a59e8031e0800a9300e44c8240080c3ad003f8c801031656c0056080185502ef40806408068110135d88032089273100008c803402418c007408006a1008e8480609e2acc0022082c5ff0000c080d203a02c000608004ff6d0a7080560800c830aa5b48028083b6cb00003c805a08033d3068a60802a08972ef000024804e14a870009e148a6c0018087bdd300002c804c0800b1b0080dc80ec0c2bc40006,
  0x4fb18018e0802e970005b4807c03ec9400140801e2500394c806c0802cff003cf480e808082bd00044481fa1be36000ea08095050001b480be080089f008c1080085800002c61160c0660525ac009a081d0f9000600800e086ff610000d4800624f3f80090251c18005a24227c0066200438000a080002b08000493b4aed0006083478001e16038c001808051470007a480180809aff00b844805a12ba4802ae082dabb0000ac80a6162060054808018a7163f30804cd53a08000202e7fc0016359388001a095e24008408e7311000064802a09e768000a0a967c500000c807e080016105de8880060804ad502796c80080801c8d01af74804e044c500054080005913ac48803a0804f85005b5c804208039290139508032512e64000c09d3a23000014803a08c2929000060800c0f6c48003002ad6800b00296d800280603480032026204006a,
  0xc6dc20004802f07001b89356e00060080b1e500286080161846740008ad194c000c09379c004602a6c0004e08015050036548078080013d01425c803e0fb9c8009402bd700014695df8019247c674000a0800b1b23ac30809e08047cb00190c805a267ec004c8086380f0000b0803008004638fe3f0806404a448002a0800f0700a6d4802408004d505fb5c805a080170900334880ea08014b101014c801a080fb000280801a2f0bf0a0800620595c00b432b74c003608009ef492c00801e07673400600ff4d4007e080011b2ac5888018266988003206a36c00f64452c80028139bd800c8276578001e56433400460800acf03ab6080123a8ccc00068365b0000e0ce834001008004fd00579c80600801a8700b25c809e1d9998007c0800d01170280801e0801df90037a4809608005ab012ee880f0,
  0x80b9d1002d0c807809c127f00000c800e080245f00074880100801807064878809046d6b8007e12b274005a080275f022398808404a1f0008a16058400140820040016080031300868880308b9128004208003c7080040f00dd1d00605d12cc04d61beae800fc066f80006c02cb48009c08019b10165108184231378000608000d305e134802008016f9000d0c80160800b15190350801a08003d7033404802a0802b97062cc880b202e1dc002a03a110003608075d10047c4802c01fdfc00ac07e32400200e40ec0012080dd570007d0804608175e500281480200801fe70007c48046081c6a3000888803c0800bfb00252080020800853001a84801c02e0ec0026240388009008274870001d8807e046ce4023e080096b00d2c0822e080031301b20481d6080f65b002d88802808233d50003188042080098f00f804807408667cf0000d481020c8998010608166a3000bac8006,
  0x6759800221005fc003c0800c0b002cf48018082ebdd00018c800608074a70079508018dac760000c08001af02d07880300809c0100b7a8806e080098500bd8c81f806ccec0256080087100f0f0803c1701d800302d0d6800241424d00038295720007610000c139b8bc8018315aa400b608004a300d4c8800408011270bae70803c01ec78001408487cf000170811a3793e401200b33cc012408002411e2ea4801808015b5000fcc80b40812943000d2c800e080089f011200803645019c0078083f3d900030481ec0893bc04e008039bf0172ac801008037f10022d4800c01c9bc0014080016703b45c80220800f4d088a2880600800e2103298880621cdf14000a0805a2f007ef0800c080017f02d1688036158b2c005457b2bc00360812079002e98815e2f7bd4001008006b9062ba48074028cac011408230cf00017c80e40844bcf0003448018080048b003f948010,
  0x8016f70014dc807867c35c003004e42c005c08007ed9007f4801e0a9ad8000a0800355091c44801e0800463003e5880262fbf3c001605703000cc1008a80054024f30000c1434a801266351fc00080b7660100000483180ee9c400ae33583002e026cd30001a080011508002b304bc45000a080f40d000168800858bba800480800ffd03c7a880de5378ec00280d989c00c80290bc004602b2c0002a0800b2955ade4801e08002590113108006080a5290043bc80327cc540001c01d508007a118fdc000405c964000608008050ca8008012080025700d59c8018080010d0120cc807e97ef90002a25adb40122080164f0020a88288083168d0009e883600414e800780210b8000a272994003e022198003a08083e90069848098080025706e18c800405ee6c000c2837dc01161368f80048,
  0xb2134002a0f9240000c080006b8770c8800c0802089011cd08056118d840250760e3c02f0080a10500560c800a080026b03d2908030080553d0005d0800c08002d7026178801808000bf141ac8800608006bb01d94c802c400c9c000c08000a7080055701fe650022080c02f001788803c0965d00038021e80008e39030c002a0252f0001e08004a30f66248024377bd4009e065ed0000a08003050135fc817c0801d8903de2c804c0801777010e5482660800f310103a080060eb0540064080491f012834801a11bd68009608127790001f480f4080099b00ad64803c080a53b0047ac801801eef4007e03f7200014065c18005a088107d000124800a61b2100012025be40066b082c000bc248fc802a60802e8500887c803a54352800660824dc3000d5c801808015c50315cc801a128158001c08014710445e080540bdd38001408016af1baf90803a,
  0x8004d500437c804c08051a300bdcc806e08001395e52b08006080a9390034848006080006b04526880d608000a308001bb06a44d005008200f500163c800a061b780014043510007c08517d300004880188a9ee800d40fd4200004180798001808000ad29cad8806608000ef0668c48060080074f11952c812608028750038d08120039450028a081f477000d7c801e0803d7b053b00803406f708001208e7dc002a08010bb4be160806076bba000c024c4e0000208564a30000c480540813d1d00028480360824131000c2880700256c800c8179f38039c42e4e0008217cf4c001a0a0d8d7000008807208018c70284e4802208020ed0009c0807e0806c5b013ddc801e0800dd300e658802c08012b50f8f5080280800fa70614a0809e080083f16a7c4819cc94f2c027e08003ad056270805e0478d4000e09fba8002208008f500314480142d9f940016900000002608296b900022c8010,
  0x8006074fe4c8c03e0800c0b00de44801c0886d3100006c805c0800b3f0194ec801e08002b3cc443081da0805e1b000a0c801203de5800c40800c41072030800c080010d04ada8801408010f1001e50800c08182710004e8806c28208000180205100040084b7430003308006508eb4001e080154307c638807e08000f1080013302bc15010e2fb89000f8119080008e08009c700189c80b40803be10030848048078a5c0230056ac402aa080002b080009d39403900180983e8f000018802007b4a8003a09856bf00000c801402299400703b45340014483064003008003f16e83e4800a0860b09000090802c0851d75000038806633ac5403343d173c000eadca58000c6033d000044606c800603ad47800840802fdb01b36080b02f3d40008e0407f400b621f4e8012477193002a80880e39000020800620bc640012159250002a08188290007e4800c,
  0x111cd00022080886700057c80f0224f1c0084080d82900015c80420808eaf001a4080183a2bd001aa0805171009aec804a562208007c63ba90002c20b5c800060820651000f4c8006211ac00060080276b02800080160802e9700089480200800ed100124480060805293000d48804e080544100eb0c800a01ed08002c080ebed0006808006a66d2400423f6c1000067df71c001c080008b03f66c803608001f326d3c08060552480001a957c74001c0800209059994803808002e3008324809c10fd6c00460800be946b7e082b204f944045608008f557b3d08158054b20000a08739a30000fc8054080018d065bd48026c33188001e080065300673480460803b9b0004b0802a6e019c00240819a0b0002348014043da4004601f20000140806db7000ad88072cc701c002408127bd000284801e0800cb900de10800a0802309012a1480200996e3b00001480b2,
  0x8e326400a80260d400ca0800101080074b011eb10006080357b027414803e0800283047ba880400800e2f0036a8802408003d75bb30080020f41cc00309010dc00700972cc001a09f568000408051d3000a8080200800d7923aa4080246ef9d8002a0842a5d0002548048794fd40006252f38005a3ad64400361c33780012059374002a079b50008a16da4c04a4043ef4023a9c6760000a0dbdbc00a208006ad0023b8807e74721c0072080064d5114e88030080060dbcdf18803e90783400120800aab66eb58806c08008ad001d30801e0801c55020d2c80640800557011154800684d68000440800851016d3880a80800a130155688022080151100b6ac805623c4b800520319ec001208000ad080035501b7b1006c080132d020e08806841a3280028080157f10b0d88014053050006a080076d018ffc817c08065b90091ac84a80802fab0020948062,
  0x25368005c4e54d0001c08017e90c98288002080f0f100157c80de08038e3007f18805a03f4cc00fc79f0dc002e08a75003b00812619000e50815408056d5030648800e0804ec1010574800a0800617006378802c08021c103d7608084850538006c08001c101a00080340bc118003601c5cc002a01fc9800c20800a6f00156481c208b166500007080061edc64003c2a16c400580e4e34003e077f60007608006f70022d4803e324f38007602d5ac0048080009505b98c803607971000fe7ddadc004008032f9012fcc803c081881b001ac4800207e63800223e58240014039a4c005408003a1005da4808e08011f500166880140829b4b00008080940806c7301fb7882be08016750019ec812c3b987403f60802ae3004d8880f008003010197888014080061f0043f0800c0803b110061a8800a069ec4006208001f30082608006a7396c0030,
  0x28234005e080062b00b80881444e2f10003201f4bc000607a6e00016081480100065480323740b0000c103688001c08001cd05a00080860d93540136080152905a1c8818c0800e3b006bd08032080060d01430c802802b5840008080464500fd4c80520804e1d003228802c080130d16b55080643f4e4801ac26e270008a0803bb700067c82260800d69035250804408003cb032228800408004a901a52080f609d68c100000c805a08002f51d0d0080fe0442c40042150280001689f18400262187580036080485b000ac48016080136d0171f0807e090de8b00003c81160801d210009f882860802c69008f4c80320800a7b2c89888012120cac004242a0f000dc0800d2d00166881d608005270aa78c81360817b85000120803608002a1033cb4803c04bb1c0012029fb8000c08000fb05fc40803c03e208004e080a2470001a48084080a05700daf480320800c0b001340804c,
  0x2120400380220f4005e153528006e5732cc02282e978400d00801a3f00924c801e096ab000260801d75066c74800c02b85c001c080059f012174804e08005db5681e880ba080a23100035480fe40b4a8021c08006f102731080c0475e500174080184d000bd8802e083071b00039c80540807c8b0014ac801a08090530066708040080158f080a30802608039a101034c804838218400100800ef9276e3480063892980060176178007812b53801080816a590000d8814a3ede040078022374003608011a7440c588078080384b028db88068080321d00ddf880160804bdd006f6c804e08000df08004cd025b91005008000e525fe1080d0ad0610022e04494c00920800a31aa11108060080055700299080120802221000874805e0803cdd0035d0817c0bc2b8015a0802443005094805c0802cb701462c803c835fcc002a0813e9b00010082f808032c9016650802a0d81740014,
  0x80023b09d1e88014087d70001808178ed000220802408031730047688018087554b0000588100080028d04b9d883cc13941001740a16280024080040f016260800208009e3001fac80a80805111000a3c804808e5a93000044800c08092d50007348012aee380001c08052190061f8801832fda8003c080f6610008a080080804c0d00379080060801675000d54802a0800cb3931430801c0593e80066051c0c00140210ac0054080049324939480ba171a88008208008e90231cc806801e4040042295bd00028083f40003201a11c009a0801de10018788132080164f06291c800808009ad00198480d208193a50000b08078080125f00ad60800a08002bd00b6c4803c080d82500023480a41f2a9402e208010c900480882988e090800ea0274ec003e7b1f8800180801a3500401880180801cc9000a88800408011c302fbe080b408000e51c819880380808617000e08800c0801b4f0049708016,
  0x8041ef00165480363abae800100805cf9010908803ccb5920006e0802e3f001db48204081bfd9000bfc8312beaca800720800fa1001b34802e08000e50a2eb880120800107076e24803ca8eab4000e0800823110720800a01df64003ed4dd300178080d8e9002b208002080dc310002b4802e080003b075000c0201aa04000b208002d7063054800e08002c574d64080c60800ab5003c8c80ca0800eb1003f60800256b92401300803b11011ff4804208089cf000be88036080468d0009e480200802273114694800408133d300036c80781313c400246c555c002016403c006a3fb6b800ea25c824003808031430007fc8084174e5401b008002570202dc824a03c4c800662efd4c007813bec401b2042b48006c08001fd007c00800a62b2b4000c169d04002c0823a7100011c8016080017f434a90800e3d9c34000a1b282002e8062a30000c,
  0x80045534059c804a2432c800dc0800cbb40611083de0800e95001d94801e4237c8003808466b10000b882a4081fdd50003c083180c513000080800841004880802a08000f10bcf6c800c0365bc002e08b6c8003c0802dd3092f40800e01db54001286e3000006082150f00050c8004080040908f514801e08022b7011550802060961000100800161292e30803208042530025e4806608218c50009208010266d00005c08001a30593f88016080059f122ebc8014080015ba7e8048030080109303e224804840eae401420809b2f000480801a080013335a67481080be3855000004804208cde8008a03559401900800e350012e480ce0800c61001bc8804c96d110004e08009e30064bc802008e31e5000014809a08000610caec081a4080018d0eb608820408000830348f080d2045aec0012080007102f2c88018c4705800380809c97000178801ec1edfc000c08017b9006a5480900803ba7000e6c8018,
  0xaebb140174080094901a0f4807a241790001e0800305004bc4801008105cd00522c800208001010214d08054019f480036080132d047354805a1b9ed800180306f8004e080891b00060480580804e19000ef4801a246dd8001c080025f024600800c2da72800c223038c00700ec3c40054086ab7700006c81942c9234041213e1b0028401b398008a0a91d4002a05d920006008204110000a080840806bdb013888800a080009708000e32aa50d008408067c1001794800e032060000a01a91c00020802c5700a20880227a3ae4009208002cf031a60801e0dd2ac001e08077f30023c8801c818010000c0815719000ac88002081167700028c8052084e6cb00003080322732b40076080013301ff20800c080024101f2d8c01e080025f08003d701497d0014c387f4000a0800737005c10804e42b5ec003eac61c8000a1f1a54004250ffa00072,
  0x2e42000042080139f016abc801e08000b33684408052816c54002a0816a9f000d08801a0800b47750634804008001a308003b3011e4500060800eed000f78803203efbc000a030cf0000e020e6c00100801ad500756c8008c1a98c002208028bd00b580802a02361c0038080009502272c809408007d323718c803808018370568b4804c10845c01444e1944018e0804e5f00c65884e4080026b01866080360814ee50000fc8018080012501de7481100802b99003be4802408049e10009ec80902daf9400061641d00016080061100e94c8038085c3bd0000c4807c08058c0048ba8124005a08004c15fa79880180213a8000c6883500054080031d08003ad007d59000e08009778a8ce48048a884dc004608015650a11308066080010d09813c80a87425fc000c3dc17c007a0802a89000d58806416050004404a1f800016bbe80400ae0586c80078082169d000198810e,
  0x1aa0000fe0e4b14000603827800160800dbd278cc480360f65a0006809aa341000010801808022e1019160802a0800ceb002fec809c08003f1556e148012083d1390000b080f615d5bc0006da82980016a2aac40024080cd510012cc805408044090040bc804e08024850e5b0080140922f0b000028800ca9f340038e080540d017b8c82a8082ea7b00005c802808031a90114e48012080052908005cf007621001e05c094000c0c5b74004202cc580050ccb1f8003c4491b000cc02b25800160802e3300081c808a150be8000608062ff000aec80200801fd3000cbc801c087b7010001148078569e5c00022d5d20001c41aa98002c08008e1003d708024080017b09d178805208001cd2bccbc80e008026dd01d24c81200b91d29000004845c0847d1900040c822822f8bc001613041000de18df740014788d4c00880802263000834800e3195a000f0,
  0x8001af634e70804092115000682beaa0001c082190b0000788014793600019c06cfd8009c06b310015e080360706f0ac8072080217d02ed908012080064704633480b2a58f28009208023ef01b37c80940a79dc00087f5d3c004608000bf080014b1d5381001814c07000260804a5d00cc7c804c35eb5400d8120b1c01040f3a2403f6084468f00005880be01db5c0006080fb8f005040802c0800af11e03f880520804c4b00030c8018080049d097884801e0800e4b07ccc880240804f85001590804a08024d90998e48060080042d012994808402453c004201ed1000d20826b3700013480de3b4e30008265c3f4004a0b64fe7000008804c026160002a02426400240197ac008608045e30081b880ac7087e000b414b788024008000c516e97881d45af9300240080018d03e9d080b40db5280008549068000c384e800040,
  0x838f5100032c8004080085d00f3e4800e14ec60008a08029bf051464800413ea2c005008000ef00fa4c801e08004bd1a685880760938d99000024808406467400f00207fc00084448bc0024022534000c04c8ec000c0210040016040620033e08014450044248328ac1ff4003c08003d10282cc815c03924c00aa080245f003250803c08060f50004d8807208004a3025a0c8018c87344002a0801693030250805408096d3003b98801e08000bf080016f051435001821d2740036080038b3bb8d0805808000ef04a1008018080052704ce30805a02b68c0006400830001408149ef000cf8803c2a2dd00094080079d036438821e54f13c018a3ad0280384080ae0500453080f822400000060800943642f7c80de080eb5b004df8803408005110399308032096a9400280807e3500054c8002067cd800040804ed70054308020080510d0059b0800a0788ac0086,
  0x4dbb00074b395e800221a34b4004e06283800080800dcd03266880780847d8008e100002f66cc9c82220808ca7002178802c081159d003310800a024ec4001a080555b003ed880186ffe3800060fbfb4000c603bb4001e080035f026548804812c628000a05a57c0218080122b0023fc81540804e910007d484340805c7500ce8c80ee0800f0b001578801a0a721c00042aec7c00260800257119810802208001df0ad9648096a21ce000180818ba700117080740fe788001008003d135b998805437c8c000301d5f20005c2f0438001e59fb0c002408006b926ec9c805aabc610003c0784d8008208000b5080020b16973500e404292403660800a6f02da2081b002b980000e0804e4f020b648018098af3f00001c802a0e07e0000c08056ff0016b8802801c0f8007485229000100802581020d30837e08019c72460848038,
  0x800b3f0201d8804211b5fc0030047094001e0800859006198807a0800d87001e14805208011d70f24f080240f78180006507a2c000602d2d0000c061098002401e510001e080afb7000354814a08009850105c083c008064c1000fc0801a080271703ff04803a0829c2300088880f2080287509137c80d80800c5b0dc76c8160081aa5b0000cc801e080895701072881e0080223106085881500802983000c48800e90485c00300800829b6f83c8012080a9070031a8806608037df009c2c8036081f4ad000470800a0bedc4002c144c14000a080038f199110800608045c70270b480600836da50004ec808011d4b400b80a1337f00000c807a08011d1003aa081fe08052810026a4832a0a50b9500001082fe21a05c002079c924001c02c0c4000c08d99c00380806ef30005e4804621b478002408000fb07aa00807e0800ce384eff480140204a4004001d2140074085bb1100008c8022,
  0x78edd400e408010a3006a94806c0803ba5000dac80480d02bc00a2080565d001138815408009c700c39083d808049e500b700802a08005ad02ef2c804e0802a890578108006080fdeb00015c806204bd40000a080587300063c805633538000660800ffd001f7c80c06c2d64001c080016102c2a4804804ee6400380bcf35500000480401255740014080150b006044803a0802e850a15e0803e0800de7002fb4809c02b39400a005775c012e08009ef097130828836fb80055e080ab05006b5c80340622a4001e0800e8f010da0804ed466340002080a793002d8080b20800fef3604ec803821a2ac002202fd4800121ed05c000c0803d79007854800c080037305dccc80185b3e6c002a08000bf08003970834f1003c0801ae306a608800c080003595a0008030080022d063ba0804a08000590fa00c801c119b8c0008080065302c074800a36baf0001201c3bc00329ad1380010,
  0x26b400124411e280050b362a8001608061c702577c800208001a30358a8800a080061f002fdc80320802921001330803c0830cad0006e880dc0800de72d9900806203694400c0cc70e40010040bb402281e1e8400ba696d98004a080038b006f8c835e38764801f216125c003802e094000615aef8004c02049000027cde94002a0802cad005068804e0425b4001e08002e72d3560800a08028ed00a7dc801e080de410003f080202b28f0002812a68000120892b3900006c80140801e95002504802e080062f36787880980421a8003604b37c00a808001f70c3cec8006740f60004219d1dc0006089840500005080280800337005a0080784438b0000203e41400669c1040005459d39800462a6c0c003207bab80024324b2000280800d87004e3080263f8ef400e4080017f23fcbc8018,
  0x23b0c401a2080002f17e0f8803c2420700194080ab71002458833008afc9700002880163592a4003c08998cb0000e4801a2fd1100004082157d000978803c080b6db001530804808002bd05f3a0803208033c100ae9480040803995035754802ac52920002a08499db00009c8002d08ea8002e08045f50003848008080085f018e2481e426b824011608049b5002558815c08003d700c470c0b40800355009458807e1cfe74000407af4c002008136f9000d348022a76c400024886698008c0301600016080011b0b1bdc800201add000400801fb5008df0809206256400120603080058080016108001a513c33900e408001cf01afd081aa0d8a8c0032080041b008618812a08076db00123c80a80800cb908fafc819e039b880162080771b00216c82c002c47c000611e618007006df3800b60807aed0061cc801208005fb06d0d8800c3c3280004208000a3021874801e,
  0x3878c4000e080008b080046904feb9007008000350ac1e880182a6a38003008005fb0382f8805608000bf080015d0291c50052080036da834c880a2080142f001df4801e080335b000b2880380260c80052080d783004a4c80081227d400c4503f0400b00800fbb1c14ac808a08008f5003538804608069b3000f9c807808003e5046734817602ddf000c403e1780060a70208001a0ed5e4001e0800a61001b58802208010bb070104801284a050001406a328002e01a7e4051e5bbbb0000a0802a73010d1c80060cd6b0001e080524500c654802601cce8005809d2d800c6083a9070000cc80b003a07c007c59feec002a17868000143263d800160806c3100315c806208012470030e88028080316100e9e8800e15091c00880803e3300e04c8014081708f0001cc801c09f9c8700000c80320800c8300d5f88066160e04006c080333501bdac81422a3000007a,
  0x81c03d000524800416c02c001402d4cc006a08004ff0032d080060821cdd00006c80129bd6c000200800be114540080060373ac00a208006410348d083d6080048b15c65483a8044214001417ce9c003a08003f55b3d88803c032ee0000e592904000c288ea40022080c39500037880660800dcd012b4c802a208ab801fa01c66c0078028b44006608002590a59888034021270000699b184001a0800be90133f08010040fb000360803c4f019b6c801402b894001e01d44000221e018c00203cef9c001e403300001c05f8c8003206580c00b8092ae4100000c804e0803b8901510880f2080230b000b7481200802a8900c9f480ea80d560015c08038330062f88186188ca400420800c6105fcd88028080028737b948800204847c01b6089716b000058827009e267d0000088010030e28000c0800dd504bb408036,
  0x8007130653d080180480000002080ddcb002044804855081400121727f8000a08002651050cc80360d1a1800b49c4560008a01a19c003e08000710466f086ee08015c1003e7c80c2081a2af0001708012257344002a080011b028588803408004c100729080180800cf10359a080500803bb902e840805e01d964000c01a13c001208004070264488098ad44780030080055d01b6c880eec5565c00145c74fc000a080cc1d0010e0800c08011270013c88060a828f80036080007108001cf07f2b5001a0878f800361e66a4014808008510e784c8368b25b14019c08071f50005348012394980006008008710024c080c28d335c000619453000481e4a600040026e200012080035f01044c80620818b9f0000c880340800dc9004d70818e7a26b4003008000490aa3b480821103d000024054340034027264001e1838b8001a,
  0x66a7940078a70e14002abedfd0000808061390054e0801c08002ef0c6b88802a09696c0030bdabb405ae11d718000a0844c750000548038080161300132480122b7c9000060200b4004c02592c002008165430000a4802803c7ec005a0800f291fb5b88014080085d01042080244cf448000a0801159000f24800e034b280028070c98005a0800e4b001ee4809c08059e902fb14808c0800d6904151c80e801be7c0012b28ba00006081ec4001207a1f00026080003b08843c803608007d303651880d001c87800060800065080050b039205008626588002080801a230c5c70832c1a1da801480834741000048812e0a5dc400b80d2c9c00020800f07002a5880360800e8f001c7c80a6c0c6000044126b38002a09d72f3000014800409ecb7d00000c807402042c001208026590095f081b40801bd90045188036080d28900195c8006,
  0x8004270036248020037b1c00103eff7c0020022bdc005805d4a400200807e01007bac8048081f3bb000d7c802e08091f9007d888078080444b0040c8805608026cb0041fc8076080009502c850850c0aabddf0000088018080224f0024c880240800b9917e6a0801208198d30000bc8012080033d01b00880040774900038080153d052ee0802809e7f00008080413b04f040807e08016ed1bd0c4804c1b849c00120801a210c3b28802408002f914bbc080180802ba301eb708086253c0400420800b29002680818c0245f8015a08039e5041514807a0425c0010228873c001c02d9840036081948f000f18802607006c00540af4fc002e01c818001e281c340008080b8a5000164804601cd70000e080170f04fea4803002830c00460800115081a38802a08005170030b48080d24d4401c2081a0ad00203081a2cb6e740006070a40009008016db0181e08036,
  0x33569c007008000c125bda4801208008dd00642080ea0a824c001401eee400340dbd7400907dfd9c03fc08000fb01cc7481d60863a6d0001788216956234003008001510123048004a7139c0074080139d006bbc800c44581c003a045510006897c420001c2e495800120800269007f44800e081cdcb000a18800a17a81c002414cbd4002a1021c800020fa324003c080016713075c832808002b300d824804e080229100ed30801208029d5027654806608014a1005fa08030c2b8000006080092500219c807401fcac000c08002d700fc4c809cd66e0400702e307400320800f0d6895e88004044850006826f1200022a4a8ac0114080033700620481280816d2700028480a603e9b8011a01f5b401469a28a8009621272c000c08363f500017c810e08001c901bff88004090450025e08001bb09a95c81e0,
  0x8013af011490802c0808551002b88828608037c9008a8480180800c1105a50480140789f4001c08000470800241044e5d000c08063e900d29c801208000491ec00080083795b0000c04e9e8002e1748040032080763d0090b8801e206c54005aab5f3800640800ffd215ee0803e256994005a01d510002208007c95e39bc80920800ad916dbb880b8041688000e4ae8ec002402a7b40006080004396e4e8808a2fd55c00d6a43d1801340800223032b4086a20801ecb00079c81a40801bbf017b04800a0803095005b20806801f01000100514b0002c032fd800520226ec003c080101f002c04801e08052bb00b58080125b205400300800053058c8c802608003a907f6f080244d0408002826dfd8003808000d308001fd0199d9004608002590133bc801e2239e000120611f4002a080076d00d368805c0800af300d0d0810c08dfdc3000078803c0745e0009e,
  0x1e884c002ab250a0009a02b47c00420800f0703c01880c608ce19b0000848048082b0c1000c548086238300004c080125f002c288018083208006e080064db6dbe4806408001e708005db007d050090080035500caa4800804b58c005a22957000640800017080004921e5f9000e0801b9d0018bc801c0800e211d58b4802608008a500c2d880b208039a7007d3480020800de72ccae080720803aa90210dc80580800d8d0327fc8008088d240064080063d00d584833e08007ed0800821002829003c08000b5161980801e399b4402c808a4a400500804efb006934806012789400b8081992700213c806246a6e00028a2747000185885a000180800a570046b0809c065628002c0803871012a60801e086ca8d00011c8036023c7800460c1c740098081dae9000cec809408433df00006c80060568c800ae0800a9300f05480f8b628940586513f30003c080008908002771948390008080011508b418801c,
  0x1cd3c4000e08000b308001b7133d21036604cafc01d4080955d0018ac801c08000ef29ecbc800208011ab000e3082285b03a00028080465d003bd0801808000c5483f60800c0808b93000bb8800c024e10004e080051502a06c801e49135800120802b3d007644803cbde5bc000c0800b9b7cb12c804403184c00100801459026724834e08006fb49a8e08014094a63d000028801639657c00080262b400a20b2cb800a055096800f80800f4f01056881bc080223902e990800606e884026208009590102c0801eae54840090081ad770003b480380801e170098bc80283d287c008c085398d00008c808e817e30008c096688000c0801a931c6ac0801c08091c10004988014080176300c4a0800a0ab1a4006e3954d0005202016c00f02eac040050080138b04de3c82ec063aa4019a39574000be32e974005008008bf0b3864806a08838f7000090800e,
  0x303b1c006817ba6c000a080120d000d38818243ad8c009a080002508000d30c0721006208001e7080033d0228ad000a080269b003258801208062d70004ec802a1791900020080032b015f10810c08014e700187880624658fc02ca0800dd5015fa083f00801fb500ac00806a0800053218ab48050262cac0016c24a20005c456e98004c0800f250014d0800e14743c00341a478c0072908748002a03b13c000c2c4ef4005a096a08008a0800185bf9c94800c020a84000c2180dc005402427c0056080028d015550802e0802a2f012ad4802a080321501ca40800c50698800182780280036077e740006533e80019e94bf84005a0807f4b00081080500800d1305d8b08066080c037002efc80180f6c8c00043f0dd40002178418002e080061707ad3c807208004493a390880080801445000c8881d4041a5000f00808a5f000230800a,
  0x996b30000a0ad22c005a0800047080007103c7c9001a0801a1700772480280803ebd057774800e027248006c913310008e080e7cd0009e4800e071d38002208004eb00423c8002437930008a028f04002a08080770010e880a60805701001af4801e783c00003e2a332c0006322258001e019774028e0800db700dd60827608001330b3c7482680801ab1095514803e08008050127288034080031daa688080202c8fc000904b23e0006ac917040030080012508003cb0131f5000608f82000180801367005d90807409e2e0700000880340805fe3001fe0800808029a1099a308028058b00005417dac80080be9ad800f4028b3000ba0b9d8404be0800a7b0d2e80801e08174d100032c805e080015b5a95b88024080368f07e84080260802fd1001a24806010b1cc00527c6230008c08017b30020f88040174a680014080191b08bbd0804208ad040028,
  0x4594cc006a08248b9000660803c0b1858002a36ecdc00f80802b13005c54800a723b10001a1fd56c001208148010002188052173094002c03becc005e0800641030900810e08eb2401ac12875c004e080147100185083880801565005160803e163804004005cebc0036080025703bef880125fd26400a4080130710c60c80100800611006dec806807a9bc0012091f5800160464ac008a0808b5d01036880560804283000d54804c20a1ec00803f60bc00ca203b2000a408017f300be8880040800f5300c45080380ee4e0001684cdbc0020080018553d1ac80160800d1307b498807208032cb0039b480060804ded0004c8804e080016f1daad4803e080038f008c80800a0a3cbc039e0804a7d00b1d082b008093dd0001b08060491df000560268040028080071f00c4a480b6026078006414ee6000960801fe100078c8002,
  0x873c0003c136938000820cfc80036080492b00037480a6328680005c0801529005de880cc081f2a90002b0808a08089ef000d6c80780801345005c0c803485c95c009c0800f470f5eec80f0080003542bd3c801465309c004038d30c00380804b85000d0c8052080010d0393908012080075103d19480180800e6b004ddc801e0481e0002608078fb001f6485940800c9501db3c80ae2fbff00018080d715000160800a080e287005b7480cc08006170671dc803c08008bd02e2b480242fb9a400061e30d80012080051123a57c801208000f10df02080180800a61001650806c08008f546a0e8800602f61c003601c0e0000608c0799000084801a0906b8f000020800a0809bc5001164800608000df080018d0f0b41004e4bd4dc00fcd80144005a081d701000f7880260800b23051d64800408033a301092c80a26970e0001808022250146708006080316100609c804a0803b11010330808408708950001b8802a,
  0x8001f712bc64801e080078d189df88026080062f0bf08c81200804261026c14800a01a0b8011a03683404a408022f702b9448068845a8c0036c17f30002a092054007809cb115000014801c080074b61683c801a080045d3d66a0804e080587b000784800c08062d5001eec808808000c708000f1074875003e08005d10052a0802a11a34c001e08008410064708036028e7c0006081d965001a48804664caac000e28f930004c080066500b778803c16c3200038080a8a90027b0804e0800607020aec804c2ce2240026882e90007808004c1718000803405fd18035a349d1c00380b4d9c003408015c1001af4803c22d454001e0802c4100133880720a101c045c08001cf078b7c8080074abc002a01df380064b3cd6000201c2f20001c06cd680014080b1b9005f00801288d41c000c11914400360718a8004611f13c0006,
  0x8001fd05842080060831ee900004c80184a3834002e0505080042021da40020080c7e10002cc8010080082107b144809634b52800c008003fb0053e8818e21bd8c017408bd41900001481ae08000f102b54880a80803e6303a8a8800608000a3080022d08fab50008031c4c000a137c58001a08020ed002c148084080b6db00035c80280800139032fdc806e08001070e867082da17b9d400fe12cd00000a08039bf0005c4808015e404000c08007eb3619dc801808001a35626cc8010ad685c00189f780c00720801c45000810809233cc1c008e08004c700fe10831a0800f5b0228a480641ade94010408077590042ec810c0802ce105f57480de08005c9095d18800808001c1052e3880240dc100001e01f5dc004201e440000401c7e80050080294700555880540809ac300043080700800bf500273080722548d4011a080526d0043088062080028d04b63480641df4e40024,
  0xc5fab0001e080184d00633480ba0802c09000ca080700800c0b0021c0805c0801e17001ac8803005525803c008071ef000fc880d20800a63dbc554804808006530242ec801e03cf08002848dc98003e2836fc000608004bd57bde0801c080062b016f988032041be40004064bb4009c1318ec00240801b4f0399e480f610000351495b080680809b77009080800401ef18004a08529250000c4801002fba4002a080232f000ff0804803576000d20d4bbc007808002e301527c83b63b3d20000a24ae5403cc033fb400ae2ff9e8002c0802e01003080803c3209f8001c0800167060bd0803050e6b000240a94b800c8082225f0003b88004080046300f990801808000adbb05608038034cd000100801147036210801e06993c001e736098008a0801003083fac80080800ae700a604805a21ea80002234bc2400060809a8b001b308008,
  0xc9922c008843170c007a08064750002f880220a0239100000c801a0800c25008110800a0801f0d093bac80080240ec00a65cf52000ec080003508000a7a8e0a901560800aab002e1c8078080555b00139480a0080028341b53c801a08212a10003f880708a9af800a208072e3000c9c81c8083a37f00027c808402808c00020807d530002d8807e083061d00040c800408000710c197481a47aaf84001a081ed150000e880600dfee80004080020971691080b006041000580541e00020080023b0211a0805a080eb070004f4801e3e5cd0028604232400aab7b8300030949510002e1702d4015008004637a7d4481ec0803e1d0007d4802a08001190d3db8801a08022bd002d64803c08018a7000c448084022b2c0006089cc950000f8804285ea0c0004080019924801c80020800bf5001dd8800c0610600046d2eae400240803a6d018bf4804246c1b800240805cd101a4008098,
  0x80018d1b41b0800a080112d006f0c80064832d0001e0815b23000294806e08000c508007f701673900dc06edc00012080160f0098ac80740806c31009a3c82ee08036ad01b15880c60a34d40024080027700784480660802fdd00d9a88090080010f016478807c080078d73b960801808009eb012d50804808010512723a0802c03cf38000a045594002408111eb0001ec8410492a1c00120800493007ce8801c0800469003b1080200800355009190802a131f5c0046080003b1eb8508006080496302088c807208002410800443007e61016e60cda401e0448a04031819e6cc00080659b40016080fb3f004248802005aff8002408002f92f6890801e08002a105b16c80842526740066080003d080016f064581000612113c0016080aee5009f4880480ab2b8003808253f700020880a2afadc4005a08f77c30000108028055b0001c4684b18017208002e30089dc80265f3a38000c0801b2f001ff08012,
  0x6fd65c006008026ad0047dc800e4ac66000fa330c5400307f0a9400a40803a5b00c95c824a0800ab50cf3f0805c1756780034080047f006ed0802c08092410015f880fa093e69100000c801a08030fb0088f080760800fe900ff54801213fb0000ea081ac0b0000e480c822039c0064080d27900222c81c80c9414016a0802f05000530804c08032e9003c48803e080058f0137cc806c0840ca50001fc801008547bb0002f4824808208c90000a481960800305080033d0199c900424d60340014080ff7f000334801608085d3000750801a0811ccb004bc4800cbd1b2c003c0813373000244801608001b70cfde0807a14e094004205d81800180c0938005e09c2f0b00000c800215a838006408232630000f08012080066548369c803ec30cd000780e81200082080db1d000f3c81040801ca302e8748274903b7c014608001f70f96208046080187700165c80082e774c00100809ebf000684801a,
  0x82fd43000514855c01d0ac010a0800af11249a0805e12ebbc00124ecf0000481ffa70003e0bae7400960828dab000148800401e6c0008408008e90560b8806e7e35ec008a0800d1f0164488010080007108002bd02d91900620196fc00a678ce2800364266cc0008080137b001f54801608018b309573080a29f12540026148a600094199128003e083834500007480280800dab03633c827808005d50060c4824a08004bd005208821061d2380246080035500b6948026b3ca50001809b0c0001c08000f104d7d880140800c5f0802a0805867425000b009e9f00012262de4001ca8294c00c219d7d0007201dfcc00060800fb5038c808004080684d001ae880361942bc00081976840030077c740090082b2f70002a4801c080091d0469ec812609c1863000018805609a963900001480780800b475167248246053ff0000a,
  0xda2b0006208113ad004e4c815608193e10001008618080a18d00e8f08096080461300b1a4800a08039eb0017d0801808d2367000060800c0800821062ef880020d0cc400463ae9d8002408112390008d080209853f00022080023b0ec27480440800713038ec4803009790770000148004081131700186c801208512150000a8809c0823f93000ba0802c08006df454168806c1e721000303c81d0007c062298006008001eb06976881c8080472f00b9e8825e7066ec00fc03b88c02960231e8005408001a32f9ec080a20ae9ac005801f86c0060d2708c001a0817e250004d880403e1948009208003e502fc7480903fe794002e0800dd3001ab8805c082523b0003808012087538f00006480760800b6f02bdd080741821b80004020880000208948850000dc80180890fc001224a5c80058080c42d000d98802c08008230638208006080a46900634c8064ba8e5c0050,
  0x807f61000724806a0343f8021e04d47c0054080dc6100293c802e08008a5009fd8803601e9fc000808a7f1500007c801601d190001a230b0400045851d4001208001190270f0801e08001df0118ec800608a9d2900004880542f24a000320802777034dfc802a0807f6d00054882f408009851b0440838208008ad01ec84806e675e600006054fbc006c080024166043c800a08023630a0638802a0323640026080327b00a0a88070081003f0001388006081f11100012c804808001b1080032902486501a476971c00f80805c0501b92c8022d78e900008026540005a03a60c00160800089028c2080723fa4dc002408d984008a036ae0002608002bd00c45480f0080047f09982c801621d75800a808324c50002588008022408001e34195c0004080064d005ff4804208000956b9a6080420801181044004800810d474001e2456b0005a0521bc0016,
  0x5def1c0014080169f0115e48030661acc00220809e81008cb88012991c2c003c61c1dc001e0837f330003c080200889c8f000080800a35e26c0012080549d014c5880860803c3500347c8018065ffc004209c3b8001e0801c19001a8c80124a06080012072704006c086c16d000034800c080a5e900ad5c833608017d500125882f85fed88008a08004ff0800851003085000c0806f850013a480560803091000fe0806008007db10a060800a08002f906c9cc80863db700001008f9a000e43d468800d216c0440030147774001e7943e8003e08011050030648030adb22c00286bb1c4002008010692294ec80c608444590000a0804e08060bf0006648034080146f08109c80862326100036088274008208012b5001aa080b00802263078b008088081afed0000f0812c150a6800c20847fd500010c829403683c01a801e63c004208000c10188e88116,
  0x111958004e080107b0b288c800c08041f300058c80941025dc034408168530000ec80ba080e8eb0029e0801208080e7001c7c805e080300d01980080300af6e0002c1cfca80046080bf87000444801808096fb0021b4805a0805d3d00ea18801a01ea54001202d080000a08002a500de24810e0805d4700147080d4080263b0080c8814a514b8c00b894c9d4003603f1f8009608017b308ccc480da073a78009a080d8370016148008bd5cec00c60801bd1054d5880b808003f10274c88104081bad3000470809a098ea9700000c8392826118003a0dc17c00aa05843000340802681000dc8808404d28000060800551be0bcc801e080017500c1988012080e2d900015c803e77f4e80018081eafd000608802e080716900030c801208000350eeab8801408006cd1a8e40808808002a50826b08044081d843000968803c074ab0008a0800d697d30fc845a08042f100808880300902e80012,
  0x1f956800de8c8534008e37ad30000605a1bc00ea08003a96a85d083800803cb506931082040a6c78009408002d74ad48080240801525000dc88018038d18000806ba58001c08029d7018fc0809c080017f0162a88014080031301d3e0801208022f70203a480a808028ed000c448082087bb8003c08001f708002ab0278d100300805ed90005d08060064290003634f61400320db9800252081d8bd0000a4803008001cf0df3cc800a08000e3084468800e08001a301ec1480060800e270141408090032620013c04e318030e0803d3f03eefc831c8b73040020080215f0028b4801818d06400120afe4000280fcdb0006e4d79f400104dab94005409d667500000c805c08011ef01a854800a80490000420800665003714803c0bdf9c0020cb1994008831bfcc002408002d7006804801a080025906e618809404c410006e02556402be,
  0x83555d000264808408252af0005648014080285d0184ac802808006830156e48012bb21380098080048105e8f880160221940020080016716379c80220a31b800240b98e000600830fbf0001e0802a08034ff00b82c801e54fd5000960801c99013c74808cb33b64000a08016072e4298808c080094901592080160802335004bcc800e1291a80004080016700a4d0805c02c73800460804b1f00921c80cc0800df300bd8482b80802fd10030cc82d60800a8b0f3d6882960373c4004c080280d015804800e08055f3004e588058080003d187e78809e08ba89b00007c8024080051102f4ac8024080254300dd2c803c080c5d7007a44803408008dd00339c803808024f5001d3c801608000130800371423d81002a24425400de080a5430001b0801408056f300d3488024c12a00000c43b448001608042e3000774801a08002774d802880340800b470602a080200285200024621d5800e408002414d96f08006080093500250480ae,
  0x80d5df002e80801202556c00f082878c01ec08010fd18191481ca080037708006f1007f31014808007f73fbb80802a080b0b1001a0480440812ff500047c802e081f1a700010880061340ac005439225c001402b0b4000a080050b00b958802c0bf3000090b7ec2000520804a0300f05480560800427008ed0808a080357b0064cc8018080011901af3c805277866800060800463004fec8120080f45500291c804208013190040988014037e700010080496d0006908036080074f8c4c6c806208021b500536080160800f5b007cbc800e08006d9002b588078080033d03b368807208078e500e56c80f6021c98001e07780c00109857f400380802c090b782c814807656c01f408023bf00545c852e086611500009880240800a97001f90800402821800140217c0001c08036b906b8388062080e755001d74801c08042190161dc80204e2b040046080009d021840802a093061b00000c800808028f70026d48058,
  0x37fe0001e02f85c011c06fb5400600814fe7000f3480220d8ca800140801b590130008012080051100472c800c1fa7ec00120a1fe00016080025f01a334808a08007bb02efe0802608008ef001cb4802ecea85800720804513003a2c80020801e070115d080640304f8008c08007eb0edad0803c0811f870001b8800a09699c00906d1f0400360800101025f3882f40800185756ff080ce081dda10002bc81860817ec3002378803062aa58001008b144b0000188032038e1c001c08003f500ae3c80984cef1c001e08001072848c0803a08036e902382c8224080abd300baf48282081507300220080161bd22400540b3d24003c0802273007fa48018d437cc0002042880003a082f953000054816408081df01220c80f6027788001c568da0003c080d50b000138801a4fd504000a02d420000c080d951000258800e081b70d0002b4824c08000a30169c4800a,
  0x801f4b024124808a08001a3c34268800408000bf0aa61080063b7fcc000e09ee3b300000880060e806c00162fa1b0008c2568c8000c0806e45000bc0801e0879340042080017f42d60080480801bf7003ef0800603e86c0040080078b002a9c8032096880003abef8fc008408000c72dd92c82a808002cf006db4804c086124001404507c0022249f900008056720005a080134300c47c803677c480041a045cdc03c00807d8d001a74801c224fdc00140239cc0010081c8df00018c80020800d13440a98803c032690000420f6b800260800c0b009e8c801e08091f900724080286679b00006080015d01662c80182a450c0012b0e5f0001e3d8c5400aa0a280000220802add0bb284819402794c0034087462f00003c86a8080d6610045cc8054080266901b6e4800c080958f000b7c80c00809521000ef48042039d08003c,
  0x2a448002e744b040002ceeeb8001ca25490000c2e39c8001e6e325c006003f8c4002c081b6eb000b9c800c080085d005d1c80060802273018880803a080236300bd6c80360800b15025560800801bdf0005403fa5800c4080090505e92082340800257080040700a60901ee204db40036073d5000960815f4300050c802417e3cc000c0803be10045ec83be027ac80032019ccc007c08003a90052a48066080005308001e703cd8100080800125029890801005dff0004a081a0c50001c4803408036d10011c480500c02eed00000480be08070270060d880e008001b1080021d0088d900240860b4b000070805e0807cf701545c812e0291f80022083050300006c803808000498cac1c800a080328d0507308084470b98001409c46000d0534a800048635f70000c080035b007728861e080015d7f6c8c803008308ad00018c801410b16c0036080156502b328800a080049d03f81c8014,
  0x8008530b3cf4808a0800c070115e081222462bc0118080046934d094805484c5dc001a082226b0008b0800408009c7002568809608098090023ac800803d2d400160829971000c608014080041b009b98800c11eb2000820800949099774800608051cb00f690803208031c300dc3c8016080003d09300080200815233001ac08028077df0003812c50001da0826e3d0005cc8060452d4c00fa08017e90125e88168bb8258023a06acd402b20801de10be050803e08009050580b480ca044ee0000806c53000060a930400420807dbd00f340802208020b9000da480b60b027000760804f7b00243c801429d52c001e1042c00018156c50003407c098002c08000d310fe10807c0ee8d80260080011b282c3881085ae4b800780303e800060800577008b2480168e15e0003c08000b33d5ca8839e208414035208013f30011e88068069b780048,
  0x814bb7001098801a03fd0400d235f1b00070100001f22827080960800e8761b30c800801d4d40040080015b00b36480e4b6eca400320800295059d3880b208420ad0000b480540800ad9004d648018bb2444001e0800fd30066908078080139302fc4080540a8978009e08000290800071238afd02ee562c00011ad3ad1c012c080145901ff948052165570008c0af44800b40800425007e70804c082671100007880964243d4007a08011a70911d881b40800287008490801405c438000a08016db049c5c801e08027d1007278801a09ef74000408002f501da6c80180809a610011dc800c05ef8c006010000178353ec804e0800dcd3adf888032081315300112c80a60837c450003d880140811bfd00020080760800043080011b0360b540da06e5a00160088d56b00006083b610aa34002a08079f3012220805e080060d3d401c80500805b0f0077b4805a039b500028081480003808007095752f0802e,
  0x5ddb2c002a2c641001560805aef003754802a0800175080017f16a6f1000a3f5acc007e08006bb0023a0803204f2a4003a27b7d8003c080038b004410801a038ad400f008a27402160806485005ad083601a8e5000e408002a50087c8803a08256c005a08029690a3260800c0800119c1f54880086f5ed8005e080cd810005948084080b01b002c0480141e5ddc009a081320b0014b8804808026dd0016f8802a04b1ec0020097c24002845075c003c0299ac0030165e64004408027e30f0dac8016206bf8001e11337c009e194ba0001e0800359008d048066080669700308880b2080115f004d948206029ac8018c030d7000c601aa4c030c03f2bc00e4080002f057094800c08095b9006d94800a043ab8002408037a304fe30801845e640006e080990d006b14802a5d0670004605646c00060805273000e888018,
  0x98e10700001482e8080010f3fdd0c825219c8b800227f4a3c006204a7e001200800257039aa080060cd73d9000004808208001df01b3908012080a937000ef480120800a990a624880140800a491b5120802a4c8b0c001c0800fe903c03c80180800685085b54802c0802ddf001474804649af40003c080b04b00064880845643c0001e0800d69017bec80845289e4000c09df41d00000c80240800e9b06b4cc804a0804a1d00383880a606345c0206080387d005b108016080023902376c804e0804a41001c388056080089f238de4801c1c2cb4009c0247440024477fb40036708b2800420822f5d000534814066b4d404360918d8f0000188002080de770002d4800a0800ef9010650801a08b5cd300008c80220800d0303a6c8804e080002908001370d0bfd007e080028d0256808048216e70003c08b49c100007880140fd7500066080813b00046c80166e6c58002c0ae7000010081c08b0002a0800e,
  0x35ce48000c08004430131f0801c09864d5000018802c47080000700802851000f6080500800503009f80809a08018c1073fbc8056080b49d0003e08040080142f001b6082160814ad3001b3c8048b51c1c000e506768003c080b56f0001f0808402f378003c02d7d00118080064d00cc608078080079d045e7080c0080909b00c690801417c46804a820bba80026080a09d0011248042080135d0046188004080049d13716080b608002572e15b48006080e791005938801e1d68ac000c080181d018b84800a080006108000ad093d81005a083328d00051c802a08a045f00004880085c8bf8000c385d5000240810d2700390880480804a45039b38802403b09000060803119000814807e096f5b900002880360327ac0010bb02240008080c4bb0013cc8036037b200010080030100a800802a08002ab01bfe4815c06d7640002080092f023f508034032b080026080177b020ddc8084191084024c,
  0x80014b8dcea0800802e9100058080004908001610450610030080d1e30004808024032fe8001e08001b127849c801a0a3138001609dbb40008080049301b1fc80dc1218e400323cec9000180810c69000bc0807676065c00381e297400280835177000144851e080b65900032880780800d0100f8f880040800581013f20801a09ce440028080625f001b84804a080370300054882562380d40206be0fd000b80800a6f0a87e0800c08003e5012f18801e0801867003e04801e06f3f000322e5b9c0018056c6c00420803229002228801e5ba3d4007c0800fa362b6bc802c080115f0018dc8024080026b045ebc801008003a100f08480ae21fd98004a08017cb000a248066057218001c2a8c7001ce08007574c8bf4801a0815065000140801c08002691ae158803203065c000605f198013208013bb000c1c802208007bb00c450817c0800fe9001588822c100001d169c2080bc,
  0x8268eb000094801649f968009e0806b2d002e94801c0800463003e1c80a81ea68c00b6087f8ad0000c8802208019fd027c84802c083aa51000044802e080c36700411080080ade400006081eedb00163c80361e2d9800c008023ef002068812c08030bf02da90840001d670008633d8ac0240155ca40046031968000201a91400e44920ac000408015491a495480ba08011d1003db0802a0800a3d002904802a1096980012094674001402cd44000a08023c500e08880180806439023a188038065ba8000408019ed011be0808a02642400320804ded0024388058368058002c0837607000220803a080089b00dbfc800808302ad0003d481c2093e733000028834608486eb0000548066070800002a081ecaf0002c4814a2863c80002083a18700055c800608003a93be13880540800139124460809622f294001208000e90105d0804608008bf8dacbc82301b3b840142,
  0x801b2505019c8042203298001401d5c000c60800f5909efbc80a008002dd0b301c801208004cf037b90804e08168d900011482cc0924b3700002c839c0801e010284b4806a08001750e1030800607694400c8b1af1c004808033a1001c6480a808138eb000d0c801e0804c15002f088022085cab3000084803c02766c003873afb400040be7f4006227806000825b8abc003008000832923a4801869522c00300a7203300000c80924a08e8001608006a300f83480fc30000034b4a34812e01ab1806280807dfb012a988098ca5dd8003a080020900d3a4806c045b94002c6ffab40030065f2c000c080235908a1dc804208062d5008ba8802827994800680808003000a18804606c95400240800fb309c36c80244845b4002c84310c003437ebdc000e08385eb0000d0804608030d100894c802c01ea6c000c08018fd000f648004100006b2ebe4c8134,
  0x8001f70840cc809811ebd400ae080201b01181080161c4d3c00a2080006b2ee7e081aa083659500035480b0080c98f004da4812c08004a310369c8054080ee810005d4806a0b23c800302222b8008030e198000a08000610371f48014364c640070098f4c004e1b6fc001b20741a402b808127250000dc8096057bc0003a02f9dc008497d2a4001208003590046e08014074678005a92c324004029c2ec003cb17284003c188214002608007e10def58814208000ef080022303cf0d002a080cf7d0032d080060804681003d2c802c0801105146dd48088a797fc01ec09d8ce100000c821089664c028a083267d00005080180800335bb550080dc965fe802060803aa50007f4802e0224a0000220777c00041158cc001427bf74006a080008b04c6088026abfddc0078025e14003c0801fd3001c5480c4030aa40018,
  0x1d7d740212091a78009001cad800040800b89003d808006337824002608039a7007fe8801008002dd5a4b1880500801eef0b62a88004080020bd285e0809c0814863002ce88054145f800080080127d01a180800a080025915c534801e08077d501563080266b7e54004c08002f500e6f484460ae34000360805e8b001844805208008412710b0800834e3e0004607aebc0002b6737000780f782001020803c85004ec4800c545b840180d761340060080759700ef6c804c0350ac00986e6efc00160800be900351080800842e57000070802e099b04300000c803608ab28000c01a55000124ce9e4002a151ab800620f4f64004e08013f9029248803a081990d000444803c08000610347dc801e08006bb0041108074080082304ac9880e41a2cc0024a1d5c44010e08006116f7050800205c5e400a8080cb0500525480340800119080030102bc8d00fc,
  0x81cec70010bc800e08144730004d0800608451d5000494803c080bcab0001e48034084a8d300003c806260ec2000240800f251d85288012b3bc3c00f004aa14015c0803eff04a63c828c08032f30107048008080356f040664802837521c006208cf22700002080282b1df0000c0804c610072d8800e08002b301aaac803605e810002a0802c810049fc8094041bbc00665d08b8000e0802ea5005e8484b008023270144048018595a8c0052080002508000479f7609000203e08400580814651002814800c01e8dc004e080011901b99080120800d85044bd48078080634302403c80aa3cc6c8025e08092ad0006bc803aa9bcd8001e5c3a6c002408002a10113f480022304100028022740008c080b32d0077388136080b3ed00021c8026096169f00001080529c52d4001208007550032888036080019908006d300dcbd0008081577b0003348076166ec000360807295000c0c803208036cd000a908292,
  0xa55b8002608017ff052a44803c08014b729bf6c804e080ca730002d880343282f000f036beb000860802a89000574805403590c00ba052258021a04ae14013408006df28c4a4801c08134b700069c802a08006d382eba080440800a93438568802e0ab551700000c80f008001f308002ab00e79d0104081a55100021483e208004c70a5f30801a0800f4f180184802e08004435bba8080020a2cf4006c02c894001e0800bb74e21b8802a0808f990004f4800a65c40000120800223007224801e0270600008080629b003c1080281a6c40007208cde7300006c802403a1f400c0ab6a44013e080274d02b878822a08469400587b9ef40050080962f00076c802a03f5e00030080048b9bf140802a048f7c00580804c9900209480aa13f268002805494800a2019ca4000633e14800200800f95002828809a0d0104010e27db78021c53f40000ea,
  0x8002230114a880060801fd30021fc805c082cc15000724800c030064005a0cf1780004080097100471080ba0313ec00141be7a400280f9edc008a0801b6509f9308044058d18005a226ba4000c0809ebf0001dc80300804f7b0037dc800a08000ad07bb88804e080001f212de4800208006fd00f6b8823808018130ad8f881c408c7d0006c0f8b7801d82aeb08042806da6800180802cb300e87880040805b2b0009c0802008008ef0b4380801ccbbea8000c080017f00c93080181800007080002f644401005aa73c4c000608000830b94c08036080a6e700015c807e08356db000228804a080059fa91e3c800c08b75b3000014802803f2dc003234e42800520805003000bc48104143d4c02560a55a00014080109d001658801c0509400060080051b003000805a10e93c000e0818a7b001a5080520c770400f075222c01880801253007f54800c080f8d70018648076,
  0x801433001b90802c0f82e8007060e3e8014a082ba450000b4805c7b9e24001675d20000123726cc00421221780014026290000c0cb278003608032750144f48036082536700044080400800c2f0345c0801208005cb029d2484280800cbb0fa66483060800c9d020ec080d208028db021c34802e080251900a5c080180805c870003f080060803a6d00a86c8006be345800140800eef0a8430813608117d10033548032080000d0800101422c010034026c580002145ad4004603c49800741fa0e0001e02338400460801b7f0108d8806e0809bbd0009ec80528974c80006040794001401e50c002e0800239015048802c080107b05791080341b8b68045e0c71f2f0000048208158cc401b85834fc000c080035b00e9fc80361d6d380028081dea50011b88152080014b41eae480283ddd9c003c31364400260800c6d030ac0806c0627b80010,
  0x941809000014804e03b80000280637b00014043a78001e01e1ac006608000f1080018502af8101120802a6b01605c80c20805e4900b2a8816808001253435b884c60ca5e4012008072f5000b1c8024489f9c002601ec680030080028d006248805a0328fc004e0207e8007c08000e510c500801e08483a700023480bc080004f6df844803c0814d8500024480640bec44000c09e38bf00000c800c17e344001e080011b080024b011821001a080058f23b61c809604934000cc08016b5017ff8800a0800e4b006804801208002ef41d270809608091130045e480560803761036ce880c408001a300a8f080261b3e8c015c080c0d900260c8414062884034e08124cf003458801608008154c44fc80842321dc001208137530016508020080006108000a7060f11003a04ca94002a08016130336188006080544901d40c804e0800125082740803208007138ea32c808214d198002c35c980005a3d1704008e,
  0x80005316c6dc801e09cb30001601fe5400bc86a0c400705a84b40050097d54001c0807e2f0025bc80620774d0007c01b438003c08000c108001a5021361000c0800aa900c6d880120aac34002a08003a9025410800608013c306a7348012067860001e080103d5542bc8024080b4bf00015c807e07b2a0003e14364400280800d130772bc803e0800335686468804e02b7bc002a0800d0f23d8c8805ea5c78c00420800133041ef881b208012cd0089148034080136d003e94808a052668000ca0c710003ec3af4c00880801c3d00d8e480d2035280004808023c90df6b0818606c624048808008830037b480220808837013a70805a081503500045c8006080017f08006a3015271009e0805d1300054480046f3ec4001e0417f000200800d6900a61080360804b0b0109ac8006080061f008668803c0802875012460801897c9f0000602d77c001005fab40014,
  0x80006b08000f138af55002008184c700037c8318164e4c003a08002bd1baa40802608020a10ccefc801e5b2a4800ca020b2c000c0804735003c6c801808000b301de2c8024082642f0000e480620801241394070801209ea34013e080628300385084bc080008b096758803a0802a6d00252c802a7b5f70002a0800eb70314c4801aa7a6f8000a835ee40048198a5c004a08012d1002cf080f031b4d0005e082c8190005948006080d715000c188018080017b0800359036d9900cc08004810800599006fc1007e0450fc004a08384a10000708064ce5fc8002a09360a300000c80320805aa1001bb08018080631d00040080040f6138009c08001fd00b4c08020420b8000040801d71003c18804234ce84004e0800dd3358818808408026ad02cd30800208089b3001ce480460ef7c000268b121c000c080032903c66485be3622a000a218c5ec009008855cd00005c802a072bc8000ab27eec01f4,
  0x3d71c00006086613d00003c8008080f10700088c80041bd3ec00505965e4002e080004308000610c4621003608016c300408c8020082be4300073480240804d83001694805a0819913000938800c0801afb01af608028036ed0001409f59b500000880840460600090080060d00364080040677e8059408001850966908062080e8010035bc80ca14f6b8001212678c00900809d970002c4800808051710008d4808a1f0d50009a04e20400142bc91c000a031860000601b2ac002c080051b0161e4800608005db01e850806618d72400542ff9ec0040189c9c02000aaf8c004e14482000cc0800469067a38808abe7134000a0800175510ea0801e2fc31c006208144850007a0801008007db0e4f00800e0af1ec00240801eef00b95482b666453001b0080015b7d5f508030141c900006049b84001215cb400020279d00002e,
  0x80021d00b490817c080050b09ab38803008008050311c88412080022d24b7e480380800d8d00650c80044b471c00140360440042080006708001af0526910024027f98004008042c500e2c8803e0801073000eec8058080079f33c54c80360f65d000447c6e88000408000a302a7e080a808000bf08a0f08014393fe80006d8c59c00366c2ed0003c0800ae700cdd8800602b454005254b4d8000836047800160801edd00344480361f002000b008002dd03afc0817a0591f400b8400c14018e0801d35001040803650638c0030020dbc001c081c3af00030c80180eb854005408002510320ac80060812b57001e18804a081186d000634864608003a108005ad007639003c0801a030aaac08086027e1400420800d7900bd50800403b4a800200800c8300a2f8800a3df2840012082666b000e70802a080045518f63c8048057264015c256ee4001e049ae800cc,
  0x804465001a6080540800ed1034b08800c02e520002e71c24400020801b310019c0802a085862b0001c4808ab1c59800244b593000f003a9900054080146b066b08802e08011ab001a1c8086025f60008e27ae6c00c80802d4d0005e4810205f330003a01e7bc00441def9c00100800107080014b02ac6d008a0881f530000c0809e78bdec0336080018d02d6888096085a6d300004c80160803dcf004440803008286000303ae3000012080491f001f5c802a0800089080016f2eadd90066087345700018c82ea03cf88006401ba2000061c04640014081e5b700092c803004b814001c080546100731480660800e870d08488050054ae8003c7c21100070081bf13000270801a4337bc000c104d8c00d002d38400120800ab5058080c06e088cf5300007c802e080afbb007bd88018337338003808084650082188064078120010208037d50201b48276,
  0x80098500d744804e08e8b9b000010801e0aff34007612e9b8026408018fd24264081046ab5d800420ebcb40024397d2c00100805c51024414806e01c930002803fde0007840f65000bc0a93a2f000008802805e398003c031f5000960801567003a2c805c1e41b401f241547800700313f800680802ce303b4c880067829cc003c0805c0f00143c807c138d5c00a80800137080035f02c3350038085ff470000348244080052903b33480c050760c003c05fc9400300800e0907dbec80482fad8c002021ed2c00b208bb207000078802c080010101f5d080360801c1303373c801601c9f8021c08000c105208081da080085100adc481f203e928002008018eb0cba28800608eec61000014803cd014d40018081ad4f00011c80120861b0006c0ad8b800d0080014bb296f8803e081077d00017c807853c8fc008e080c4d30075f08038,
  0x6f04c400300800abd2a757c804e057800001e0911a4003a0bf25000384af7a001de08003470068948110080723b000a7c804c0803541016cec80265e6160002a0800059080051103839d00180ca1df1000004808208002c54cd5c880540800d0300abf0802055cfd0004e08001eb1425ac80820280b0002a081745f0006cc800208087170039388034081427f000150818c9239e803960337bc018608003711e4e0080320806c550052c48006a280b0000608006f113946c80b408002410f23b4800c613174001203e4e0006c0335a8000c9a9930001208001b10141ac80900801b3710f7b48016080110b451080801a01b56c00121f32c801300b18b8000201f604016608056710036a88012080089f0185c4802a0802da9017280805603975400480800427004c0480040801c2b000d2c81e818811c01061402e001da3f1a640066080185508dea0804a,
  0x800c5b06f4708004121518003208004c100386c810608001a50165d881160805c2f000b5c819c085f14000614c7d8001208005a7005ea48074080078d5951448064080033d15a164801e0afff8000e0801a9300ca048046b98770007a937aec026a080a3e5000e6884060f8a5400320cc6f8000608004eb5311248036b510c000103ba4e000440800b2901ac38805a030014004808019cf0009a4801c080127901724480020fbaf800465dd3bc0038807bcc010c01e6240048080006548411c802c0830ebf0000f48012113cc8004634a574005c080142f01a2e480769798d80062098864005e0808bf700022880420800641afef24804808005cb00f6e4808a080031d4439a0809008002dd195480801441952800947e8eb004e83c3e2000401515600012080775900083480aa08008710025a8801215e6bc00060a9108001e,
  0x800c5b428b44803e06260000ee1277ac00f20a3b40006432c298001a194524008e080167528c518825a36628c0012080349100b1b0803c0260d8002a65b98400240800053080008364fd85001ec59e000090080555100cb60838e30f3240008080e4c700013480280800b037105a4800208000c11bf8208006076b74001c08020ef008b8c80f61abf50008018abb000be0804a89003c24804e251e080002075c2c0034a90554004e0b52f0003008033c1000870806c0800557143d78801a0800db718dde4804c08010b11f395c814c17a9ac0010019e6c001408060230034b480220800c77004848800c0800647184350802402bcc800363a5024000e08000b309e90083ea0802cb305927c817243b5e8003c08000b396753080680dfd0001020ce254000c021b84004208007550263e0803a080dc0d001b3c80480800c11022b3c8026,
  0xdc384001e0801df505131080b208d17400022c7f68005a5e5d9400542daabc009a08000670bcd4880d20b028c00420800dff0056d0800e1545f4005208001018de370811c043b28006c08004cf0054e080d0080055d43878080361d51c4004e08008710d07888032085aedb0001fc808a08001f31a9f0080d608001d337c074810a080064d2d49c081c675c50403620f82f001206bc7b00046275184002008026ef024874803608001b7080044f00ec090004080123100867080189209400002088b34003c044c2c002e21f4f800300807e41002448801a0804a0f000d04810205801000e8c58800015e0260e4001208f9e00094680268004e080076d00633c80060801025005070803c683b38001e080018d0b4c3c8042080020925d2f88048080d4690032b881200815e3b000d98803c0800577400fb0800e080087100889c80122c44f0000a,
  0x80127d001a1c801211803800380800125015b988018080089f49ec5880940c99f0002c08007cd024c588022a2e60400d408047c300f244803c0a9e3400162f14380014080534500130080fc0800cfb211eb8816608001af0f0f6c817cb5351c00100c27fc003203c5c0002e100001308000653f10bd00c20804847010fa0833416afe801089e4498009672c74400b6134a10002e08006070061bc805a0802fdd000b40807a04d9b4002a56dbd8002408000ef080026501e37100c0cd53d000a8064be00082080012540d6348062431338000a04c0ec009208efe69000020809049c24000b40b9008012408002571b34b0804e0801583013fa4804208003770fba3080cc080bbcf0001f880ce025424043c080085d03c60c800208008e900f140800cb94e680052080623b00d98c809608016d3108c48806808277210008c880a20696f40034080042510797c8008,
  0x800e750836c4804842b9dc001a20a23801180390a8008a02baf4002c0801fa5006164828804946c010602b9e0005c0802f0b0033f881e6943414000c08016a9001244801c1a96f4002a080007f01bd9880ba1056b4002a03435000f008596d50000f081e8080119b179fc080400801b7f051fc0801e02e494004208001330235808020027ec000040834f7300010880360c29c4005c08043a50029a480300802b6f00574c81d8080205103215480f0080343708a87c8002839ae001364426ec006c0db54c007208007c30049c8804e0800c95791d0c805c081afed00118c80220df6e0000208008690c191c8036a3be50000408000970924d880b401a280002408060f500175880500809409000b48800a10d7b400140801c8d0a27b4801804f124006008012b508d434807287bf48007e080151700e444801c876d5c03360800359014a488276,
  0xa9cb5c011a0800fd10726a0800a31923c009605d2a0000e0800139140464800a080ee81002cd0801208004a9023cdc8006c83880000c08016390b02988020030e68017a08054d1010edc82ca081421f0039e082a60808231015c1c800a080040f01df408006080642b007944802008327bf00049c800a080080f192120802c0800301046508801008024790071e8805c26cdd0000a080c3010017048020cc348400221ac718009c17b0e0002404d9b800300800d3f196308800c0800191009f608036080145902022c801e2cdf180012021054000608055790074e880060a9d80500000c804e0816b7d0001208012080033d080040701b1d500989f3bbc002e081e595000990801a03dd5c022e08000b30b0ce0800a0801229005afc80420894f0f0000188218080431f000c8880f008098c3000478801008000e50e71f8804808011fb002628802408007d30365408006080cb590001d480440800223009d9c801c08028ed05328c800c,
  0x80019910f63080540711b8006c0800cc70fb390824c01b6e8003408ab09100003081740abbb801e00ea4380036254544000c0800fa7338ed4806208015cd00a480802a0814237000a64802a08023830049b8800c0b9ec0005a047c6c00c410c3a400325fd8e0004608133bb000a8c806805911c00180817a37001bac803c08005cb22c45480460d45b0014409a36990000188204115e0000ae42120c007808023f306cb7c83c216d570000a12edfc009c08009ad103c2c806e6954880048d1a8c8000608009590a18cc801e4d15f0000605ae840028027a8c00180800e4b11007c802a080c01900915081d60803c6502941481087ff7fc021c080110b02594c807e477f20008244abc400180fae0c005008000a308000c10183ed0018080458f00658c801608000d301617080120800a8b0033b480180800f29062b5c806e0801ad515be0082d6,
  0x825def00075082767dc12402d619ebe8003203232c00540800db7005f9c80345515ec00680843bc00280808819002b1480320749e000360a4194001c08010e703a94480a8824e7400060a31a0000e0362e400042484b4003002612400080204d400460800593006fc08078108b70001a401134002408178e700015481027dfb100084bfb5f801926e01c401380c340c5000004859e081276d0015a880029e94c4004608004c10124c8801e0806dcd00437480444bd6ac007801de3c003a13ac40000c02f44800262fce34000c0a249c0006080006d08b168804c5c2320001e027e040008080253d00181c802e771108007a04f18c001c29607c009c03320401080ad2d4002a3e3cd0020c08012cd0034d8804c080214102c8808012080277300ec9480b6,
  0x2316c00020800685044b888054068aa000600800949006d60809a080169316467c82100c441c016e08181db000450800e0801fff0c21748046080615700bbc88060142bd800240c4c8000140c6e1800100802c57060888800831acc800063a0784007608021e500117080380809ca30003408060080045500c700803a080382100081c8110082c95900022c80dc0801b3b01e27c821212df3001d44fb4a8001e29d9f4001211e568009a885384001a0fc620003c18ad0800fa1d757c00264ba3a80246b23d7400041ea50c0006024c48010407c4c0001208015110023fc801002d51c00ba0c1728002a64d5740030080541900551480020800815015a1080480817c0002851861000304c5930000c080ce21000198805a0800257008484801208000c108002b30bc2e1001a02247400b8080aed1001ddc8186,
  0x80d94300097c801008002230335f48062080023b00aec880827c91dc0006080004f0e8c9880180957655000018800c01f4a00014080c0b5006338801c38f100000608e014007e57aa580008cc7cb80034080042500d980800816caf0003c105c580010080092f26599880380807d09014ed8812c08015410a34308108080708700040081f20800ae704fec4807608003350514508032025ae400160c05a000244c348800320a3d9c002e08008e10175c8801e0801f6700fdec80301d92bc005a0802fb301018880de084210100015c80da01c6a800161e8b2c0006656ee00054080221b08e27880f808bdc800e80806f3d01e4f880d86b7b28000e080038b0800577005fe500065a9e200070080015b08004e10148810012080011b195a8c803c0b8d1c037a0809fc7000230822008001d300bd908012081b5930004a4801a661568001837e6f800242da9a0000a,
  0x80121d016b7080300801393002270801003f5d000080800377083a8080341339980056019c94001e20fb7000300801a6901157080040b635800660f522c00ba4cfd880002061bdc000c0757dc002462e15c00640803109014eec805a0801e490019c882580506b8019e5326d40276080050b64db50829a080a40f00648c80300803fdd0056ac803e080019136164080781c68d0001e08016c300a99c801c080078d00c504802a0836f2b000528800e23d394001848e8b4003402f2ec00303b1f0c00ce08003df027f688006080063d02c7048018113084001e08e2d23000020800a08094450021248006080408700744080b62ec97c000a594240005008000c712fda0800c46cb88000608000d3033bbc800c0808eaf000bec8030083b1890000dc85160252680424080116900c1b0801e85b00c00080f8f84000408023c50b9b148050,
  0x2f82c002aada7800006053afc0048267684004e082c4bf000348800e39b644002e024630004e0800d2d00464480740801a23000b8480040802ec3002b2c803e09bde800160320c4005002ff84020828860c00440827cad0002448184080015b080021d0a35b5036c0502ec004a07b65000460326c4000208005810069a0803608085db0081ac800601a6a800360818451000364812a080024108004a9015d09012c0801835004e908080080763d008c50801603b28c008a08022e5099b10807a08007b503775c801c08046c000208008db00caa08058051090000e0800c610041748042080b327000730801e06f6bc00ea093700001ec010e4004e2c8e88001203f6740012081cb8b0001608028080044f2b3cb0806e1b4afc003408a4c1100003c824e25355000a244ce1c004203609801ba0802ce9003174802046cc340012,
  0x2c54000820800443022adc808a6a2d68002a084fa0900008480023a943000040922a2f000018802a08041210042cc80260833e63000428804808009fd2c9ae8804608008050b43848194ceda04001c08001198d3b1c808008c9715000014813808004c70b0d94840c0801b590038ac818c0800c110027cc80bc081b66d00025c8010081d08f0014c48014080156501a8cc80162f3fa000620b8f34001e08004e14579608028074790006015f8d0003608b8be5000054802c08131a10000f4800a08008bd03eb08802001fe9800dc07e0c0004e16017c00741a3924008e01c7a0000208004c10225d4815c0e9df4021608112390006588004045e10008c080606b008af880280800407080051b004549008c44897002d61427fc006c0b36ec021008d6ab70000148046026e80000c0818775000be8802a1ea3bc00cc34bd8c0002081ad800222ca0840030,
  0x118770001a08becc900003480040800cbb2aa0ec80200dc564002a0801f4b000d008034080061701ba6880860801aff058274802e080016100f810800608009353677348054095134300002480120c74880050080279d0008d882764ab2c4019c080015d75387c82d8080066508ae8c811a08006d30034f080d8044200013e1a6c0c0004080201d01556480b40faecc007a90bf600028080042d258d5080240354a8003c0800c313e3eb08008ad74000022049a940014080052f02f23480106f162c00062af79800184b05e8000c080013902a4e0800e04231c02b61624c800ae085a1ab000234814c01d66c03ba08004bd003590803466d8480030080067f1e2ce8800c080059300a050800c0801f1b0e94188014080025106cef0803401ad18003808011a704dcd8801cb19000006008000d3047340809e080041b0318ac80700800bb900390c8284080006b080009d0f659d00ae,
  0x615b44003a02cce800980a9958009408005ad4be1c080ba080385300053480720802ba300ce88806e58f7fc0184080044311b94480205ec7cc000c2745dc004c0800d3f3ca3d48030080062b0a7c34801e09b298003c0801a21013e0080e008dce77000040804c0801253013a2880a20cb3f400084cc5f4005a80cc20000c08006a10ebf788306081e779000cac8126d09af00088080003b5a42608044093b7e100003880a608210c7000144800608005033fa140806c165c78000608001c925d7fc805008042cb0015dc801008006c539bb8c801e02eaa0001208153e300287480242064540032306490003c089d1290000b8802a0800061041104805835a984003c0807b01000b34800e04118000940801d690007f88248080125f018838854601ce4c012c2e78ac00b822f83c00021cbd30001c11b30800660800199009b64802a08160730002288024,
  0x3694bc000e081a0e1000130805a08053ef00a22c80121df828003a080074f0102fc80a4080658f000de481aa0803d3f02c2b8809008030ef006b9881120828cc300090c800e1cbc88035418c6a0002e01a69400de080008901fc68801a081cf6900173c800a08003f5014700808c08041ef000aa8804c08019fd0e2410803008000e90655b0808408004253f8f8880ea32eb2400380800949023aec803008021970227e4800a239df000f20ad86c001e22c15000061bb49400641155e400183182ac003005576400960800419042a80804e081e3b900012c803c0837d69000294815e080349d0737308048080028100d4e080240a07980018498958007006d818007e0d6a4c00f202d0380468080017bd68aa880f0081594d0002f880362b81fc001e395fb00004080092b90df9880840804bad00078080360801733002e5c80420803bad018c90804e081022300063c8074,
  0x35a6d8002c08002a500fce082d01199c0006c080f9fd002a88800a080005911ee6c800c0396cc00060801f67001ef0801e2bd1e4001e0801e950098588062bb427c004c080034700a2fc803c080247f00ed0c807802627400c60d3cc80038021a18000c86fce000820800035082bcc80200321dc0034080006d054ec480c60919f801920a373401040806d9301175c804216604802020808ef700762c819401f85c00160888600050080002fa1e000804822b9700024080004704b6388034080111507a1c0805001cca000040801391012978802408000bf18957080ea080060d0b89ec809e07ccc002bc2736a80006080959b0003b480740a4fd400120d1270009608024f7068c84800a652170007e0e3574005c0806713000604805ab38dc80016080f667001a948048080afcf0014f480e40818e290007a480b0517634019c,
  0x30dc200012080002f0bbadc800208da1af00002880160333fc00480813c1b003aa480ec081aed300008c808a0851a970002f0800c080018d0908f8801c0e2b00003819e85002f401b058023e05edc403020622a80022082206900008480865d33080006683d1c001608000d301176080120800b9b46c02c800e027c2000ee08006655905ec803005c52c000e02b7a800160800af3482f04806008a264002a080038f00bd488056030adc004c02dad40050483d6401da082f443000770804608011d73f3eac81320804e9b0071408074080064d14ead880b408014d5000af080ae0cf1dc00f60800b5d40cce8828e08006b9070b64804e036b90001c0808da7001608802a0800b150665dc805008005ad4bbec4802e02f6880042177edc009c29bb84004833b46c000623e9500006081bb8300018c80120800463c33c6081be217f940016,
  0x5bd088047c08009eb03622080100801387249480805029c12000462506ec004a4c4240000ac61c8c005c10a6bc00960821a090006688054442d6000048f4fd800682f85b8006408002a503df8080385e0af0000c224278001803b1f8002e08003d7004fec806c03189c0002025990008a08001af080031303dc9d0016041af0000e080078d012704803c081a02f0013fc804c0800e3500111c8072d4a240002608009f700388c805a1781c0002411e1c80022065c0400086f109400d208002cf0c710080f409db7ed00001884a62a250c00066f194000220805ae5017d3c808a253e4800d4c1fcc000c6160dcc01a208011d10c2b5080140804945010a68803a3a9584001e0801b250290e88014098d055000010801804a6c00034080033bb7cd68806e14249c000a0810811003198800e0800f3101ba0c8016,
  0x34324004c024bdc00ce080ad45000440815435f50802f42e707001ec08003d101d7488084080296906add0822a06193c004844fc140028084c58500003c8002080032b04bfe8800608055ed00944c803612ef20001c080025731a8088080088dccd000098805a01d5cc000c03f64c0018081aebd00022481320804a0f000cf8804602d99c001216f21800484c3b78008a08007b500251484aa0800755025860826a0800fe900e5ec803253b3a8002a506ca4000608c2280082a77b7c003808025d9064b64801808003cb24a7ec8070080004f04ebc4805c0801e950648948066080510d0007408006080451300125c80402d44c4006e080ce990089c880360818629000de480460cd3e0006608000ef07092c80ae08008bf414d988030080298702c3e8803297eac4007808000c1031774800a08078770003f08006026e2c00862c0398001e0821f7300011c8382,
  0x801e0b0c233480020286b80072b4b674003a0800c11048e1080421d978400860816cdf0006a0801608002e719bdbc804208000b33119108002080150500145c804c020ed4000c080d099006324801e0802c35035340800c08065530009188008080c6cb001748806c0897585000040803408b46890000788116082cdd300016c80489549bc000c099d0c004608008233cd57881e010de680120080199900f25884c209919830000248038024b2400060800d01018da88052029fc4004401ff54008a080033d0e1778801604acf4000e0803901001150804208012cd00e18c800c080085193c17c80a846a38400040801f1b0010ec802c082a4fd00074c800c08010fd005f3c805a0bcae801660800f29002064800609c78000420800329ab37a4807a2d09b800100820411001638801421c1c00018052450003008007c3b27410805a093a6c000a0804c0d000348804ab8c5440030,
  0x801ad700247c8016080261502e0c8823c08004bd003af0803a09a1e4700000c802031b0bc000473160400381fd1ec000a0800083080022d037ef100180800e35631620803e08005031d97648012052f00000c080152b0019288048080011538429880fa746a9c009202b64003e80670b001887d6ae0002825deb000260801b6b08db2c82340768ec0012080048b04d968803c080006d069640802808003ad0b9730802645154c009a08001852e2b7080060801d890018e4801a058990001e08606eb00002c81326865f0001808048cd0053e0802e08007bb33032480180816c910000cc8006080bb2d00061880300800dd504375880680351c8002e742c2c007408145cf000d54803a0679e0001e080001308000e55a033d0042185b20002c5fcc0800d208c37d900005c80de081f59b000788807614915400d2034e7802300a33771000008833c0803215034a8081180800ce52ea3108102,
  0x80b2ff000e8c8066033478000c2f1190001208016930016e48078631d5c001211885800a2080a0b500427c80940801349000f9c8138080011501ca34808605c8d0002208774ef0001748038205ab4001227681804e408066470012f08266080042700444480400653940006043ed800026fb24c00121dd8900006080050908007c9003b8d00900825eb5000e44806a01eed00018080316d0234c080c808002f50487d0800a084757f00009c8050081523b00077c8046046e9000180801d950b49c080080800043080015d0b27f10018023800006a08000bf333ccc808c08012b30579a480ac080018d058794815608020ed0019b0800808028bb014e00815a0800053080010722283502ca066948000208f421100002c8024080014b0cec5c8076bca78000b6080010700f9c48262080037104dfd080ae0271a4006e01f988007208044ad0008bc804008404d700018c80120800cf7006270802c2eb1d80042,
  0x3bf514005008008ad1603ac8016215430001208ffc400420806dcf0201188006ba63b4003601d7300092084633d000154800c44185c00642dce9401d408000351d5fec85cc0d1fb40010080410900396c805a0806c190018d8800c0801a110d38008080080014b014f0080180801871002570802405fed8009a08005c9138f3c801803c33c004208018c10052208018084ab0700003080c808003c75cae20802a0801ee303f73c804802c3d4000608004a903c7f080700825bcb000c30804a0803ee70089b4803029fca4002a01f5e800240809887001180808e0800337248a0c8080111b9c01de08007d302a4f884200806fcd00487883d406fc40003a080fe75000444802a08003fb0826388042c275040002080080f03bb30803aabe9c4002022a1bc009c080ec690015ec800408045310057cc8024080161901a814801a2a220000101000065947be08002080e9510005fc8024,
  0x7f5a2c003e2c12300046074b440014086d4400160800e1700bb5080bc081609f0002a881740803b230092b081140800139023558802e0800ed5091b6c80d808028210057e4800c37e2dc00560804faf003298800c080003d080005316de61019c08025cf0169f880201e7d68016808024f700b0c881f8080944f0116a8800c0800a930f5f50805808054910121e080361ed6a4001adb62c000700800607051360800237f46c008202a9a8006625f9d40026080016f0493c0801cca18680054094aa000b4071cb800187dff58002c0808759002150802e01c70400384ef224004c0808a7700021c811a080319900f37883c208002cf007acc810e055d1801aa0800257023d34800a08016a9016cb0800c0800bf50015a880c00804efb000378813a081638100081480281175640038034d2400600da0d4000c1baa9c001608012d1005700804208002f50ae9fc8030,
  0x80245f003414803e08b36b10000208088080006b1646d0801202535c006e893cb0000c0800fad003598801c080169f043ec0803c0b2338000e0804c4b000c8c8046242be000e61bd18c001c080020b3bf13c829402bb9c00e0080594b010b8c80060962db5000028801e10e8d4000a0801ec7001248807a09a2dc017e1e87a80306081b8db000264801a081f6f900015880364de684000a080191b138c48800208001af0b624c800a0b8470000208003df00f12480121fb698001e0802e9300eeac803a021768006e0f1e4c00ea6657e80082cd452c000808004ff2e2d548016080003d0b82d88282052e0c0224080b49d0007b480b20802b7b000ac880020807a1500b764811a3397a00018080b70d0028d0801e028e14007807e54402d6080375d0059a88022080184d002d84809005912400060804db10006d88006a8213c00060808d710015908012,
  0x579fc01dc533df400100292ec000e080004f06d660c096081526500259c80240812ac7000124800608098c90037a0801e080125f06415480227954e0003c080016f97474880381acae800e4034c3005160808fad0015f4800a10e4b00014574d3800164341b4001e08007c9004f2080240823cf50004f880e655d6e4000a0a0c98000c0803871025260805a06c174000c0800335004a7c80b658bdd800c40e33a0024c0201d8008c0801da50169d08042296c6c006a09e3b800262ab29c0196c09960008002326000120802e9d040f24801608238c1000150803e0802a6b04cc6c800a0803ba5008d008018080adff00b0d0801a14dca40042080ef95000398805204cddc00027be4d002340801e9500eeb8809c0e42b0004c136668008a12eba400e008029d501aa948292080013702364081706a1e600022,
  0xc1c6f800b00806085005818802e080018d14dc3c800c0367ec0062080250701c66080460f1d4c004a0800bb7007e80809408035bf00883880e403ec1000a80801db3019ec0803c080348100127882760811129000174809808141c50000dc80483df3cc003012f764001e0a898000a09d404002d808242090003d0814e0838f7d00009c805006c19400100802f11002cf4815e191878004204295c001c1ae22400560800abd3152308090080361100a0d0800a3eaeac000c0810d3f0017dc801408007510ce59c801804d09c00220f07680026062d04003608000a30dc8b0809409f7380092ac52bc0142472b6000ae080018d00c57c817a08409001ce2269a400362fd46800c20802f6f0622f48148bcddec000c0fe6ac000c289944001a0801cb50059b08034100004906a8a88026081373500017c805a0811a4f0002a880ca,
  0x8008c304e7c8802c0801393005d408060080b0ed004d8080220aae48500000c80081529a4001e0813099000fd0804c08008db0067c8802c080e545005b0080063d650401180803cf100426c808424f2ac004e08001c90434a0800e0c44e40006080a35500029880360d3d44006c90afc4008208000fb0800407057f31003c08000b308000ef0172c900680818c1700080880280804a45004818800e080b95100179c8060a80d240268080006108001eb03c83500c60fa1a0015802b8d0005a080130d00361c806c08039a7007c24801201cd80033615fbe40180081d8b50007ac800635c8e8001c08024cd019350803e080395b0180c48034763b3c00c002364c001208003d702caa88084065940001a0803eb90007e480165b91a0000630f8c4001408004a3044564802e080097716515080500bd0d000e25ae754023420355c003c080160f001c748038080052901750c8036080548f00ef90807c,
  0x80015b00f078801e080a2b30044ac802c080546d003d248004080149f003414801e07c8f0001807c200002442c378001430e6b00028080006702ba40802008006a100eb008034080033b0196388092081cc3100046c802408036f7063e1480067deba0002208008532b458c808a080775f000d6880563f786400b821dc1400e417fdcc044051d1a403d6080013d03e7d88086308e9c003a606b2800120800503004efc806e080321d0007a8802205c7e4000e0800d1f0246b8800c080033b08003b90044c1001c080008903ae48803e094069b000014805a44bbc800040aa01000120f8ba4002a0808acd007218802c080b44900218080060838e0300004c805a08008f51aabc0801201ea5400fa051f48008a03942c0018080094d034c1481940ab33403ac082afb500006c82fc19ef2c003a080b62f000618800c080007f28b7e080300802065002d00804e1b5e740066,
  0x80e9c400a8b9abe40016080015d02a228803c080092f00b6a080380832e19000190801c09bdd800201aff6800b4a379b000720801cb7009f5c8150080317f000a64856e080290300cd50800208dea4003401be34001208020690068a08030081f04b0012c0800c044b98023008001af01a1888148080008322e408800802a2080004d5cde00042030f6c005c01f8740048080063d0222d480240802c81055394800407d0c4004e1baa58005426ea40001a2deaec002241a3a8001a080058102489c80845aeda4000a0800ef9005f58800c08002ab080062b008b21006cd28c8800087e37b8004608171610000b480183c0da400143a459c0006136bb800c60802b2700778c81aa0828c070000888022080002f0ce8a4804a6da990005208002dd078c54806e35e610060c08000c704cf488016080260f00270c80361faee0000c,
  0x800101012d2c80f08f9c4c0194080436900065c80401f17cc005c080c3830008fc80400800989002acc800803128c007e8a7940000408029d7000768802625966c00dc08052e5003b4c808036cbd40028080042d02fb2c800e0800259b12918800a049f7400025eb790000a42f77400080229e400946bc39402a2080174104192083ac080c82900037882ea099bc2300001480540bc20c9000004804e08015c115f9d0801c03c168003008ef01d000048800e08002f5065944807008000fb080058101a575000659aab000840804831000df8801408003d70122e0801e080e08f00089c800607d8880016080006b28e09c80369fe40000080807af500035080480802e3705626080220d93a4001e6b442000684e9470003cc1787800460a07f4003208010b1001d08800c080003d05f450807e1cd9b400280802da9007e5480de059e0802362dae640024,
  0xc7234016e6151b80090813c58022608344cb000204810e922f50009008266570007b0803e081cbd9000344804201d6f0005226502c0024027474005422512c0080080003d3e033c805e080395b01bfc080261291e400280f9ffc003e080011508004bd01977900105e2d38008c0800f5902ae9080ae0804c550391e483b408013ed0063a4801e0800989002bf08048199d2000ee4b7914005013e5ec00ca0801f01034770800e083b24000a080a87d00972080b00848ad3000040801c0801525012af880740804be9000ee0804c0809d97000d0881b808167d7000ba8800609c12d9000014800c89a02c0028ae852c0020229144005e023658003617a7d4001e046e0000665a8544031a080ec0b004d0082a429eb780258080116f000d68801a080061f2d20bc800a417e400026080156700232c8016031d580002080e7610006d4801c,
  0x2c5efc006801c154001208009ad01bdd880340800329010f8080080806ae7015430801c08007cf026fe881b009acc800440d4f30005808088910016e086e40363780008085fd650001188012081db7f0001648096044c18003c084c483000200803408000f1080011b04ef49003c0800133122fa0800808e5f37000010801e2e9abc00060e7e98001808100970004488024080065300589080100800ceb0136508012073a94000e0e5bd0000a080259d00a554801a080ab0b0008c8808ea0808400480300cc001208026b303eaa880c2c1948400f60c500801d4325340007007116000b408009f5095e9880b6080064d0fe23c80420807169000788809c0800b57006af0801c3514c8008a556c5c00500a09d11000014801608000bf08003a90477d900125063c4001e08000a7018c188012128094005c080669500cbd4806c080959f00b3448208080914f006e34809c1ffadc00a4,
  0x85bc730000e4805c83984c01020800359030d008010080686b0068a080682b8890000a083628700027c800606b4f0000e01e674006408006f702301c801e04c8f0001aa8119c000c080881b000884803c08026d502632c8028081fe3d00120c801408010c900382c800a180000508000499f4f81000cb8d1a8001a080243d098c2c807008392b100012c8014096d2af000014805a080050b005938800a08040a300567c805408007550a89248006081e8590002d0806608005ad0027fc806c080062300549c806e08000c108287080a871afa00040082761d000720800c0800ac1aca5388036080268101b17480840800175080044302fcc5001412992c0514b83b8403980818f49000c1c80280870e6b00003c80840806b930008f4802611fe90003608d314001808072a301b794800404e9cc00261165c00048ce9e700028080006b08002230dea21000648f36c005c080580f00a7e480360a8bf0004c082938001e,
  0x19a0c00d6080849500f55880020858f8700002c805818d52400148e235c00a208004a31d411880ee086946d00006c81e20800c2f0293a8802e08093010016bc804aa2b768003a080c4370011f4802a080015b7668908056084f07f00008c801c08317dd000054802a0f0258001202571c008601c9880076080004f23d0fc801823691c001a095e2f700002880660444340168080556f000454817a01bf0802f20a65e4005a09ab9000560239ec01ce021ab8006408164e9000a208050cb42c0000a082403d00033c80984f9a2c00d208043c7000fb880040818a91000150801e0249fc005c7a344c0016080011b83edd0801a086e6c90000948040480d74001e0800f6b0c6240806208bed2700001480460b13f000de0e4dec00060800223094e78803c021f90010819872002540a2b01700000883e2335d0c001e22c0c8001e,
  0x10b3ac00585156f4002a080906d000390808c081178b0006e8807e0800281080ad48028038f7c002c0330ac000a083314b000060811c0527f80028080003d03aab88018080009508003ad09388900064cf22400c8080262904a9a4801005502c001a08344ad0002a8803010850800360800b8d75a804802a08006f100d7088036c2c54c0070080059500486c80480f42fc00620800779147c888028080005304cf6881c4080273500a2a083d2081be530003d481da3ffe38020e08021d7002cc4802ac2c7a80038080014b69f36880220800a611c0d9480068ca018000c080017508001cd0c6fc100021dd614006a019818006e09131cd00003480220c0f48000808002a1007a08801c08001df44a0008042080d939000edc80300803a13003894805c086fdff000184802e08024f7004a8880020805d790005a4800c0b8e1f3000004801808a557100005c806a0802ce100352881440800409006f60827208010fd29e7148144,
  0x67310007026e8f00020affb50000a2ffbec00420808fad0002e88060080088300f0a880921285cc0016729f18002029e748004c0800043080007f1369b1006608021e900363c802406533400c008bc2c0036029670001a09a2067000014801e0344e000460800cc700c7ec803604222801280800d130022d880cc080002b08000c73a5f8101a2080085f369c2480440800b99025fe48094080098f0023ac80181d5eb401b808009a300415481021157d8004808006f70284c881c80802b3103d5f8804c0394500068080011501de60802a08015c503e864802208c58fd000048802670564c005808006fd12b39480d46db94400d00836b45000564800e01bef800dc080008908000e507e151001801b1800020080105103b9c080d60808447004ddc801808012d101de14803e0805197003ef8801208034af00074c80100c2c64008a0942d9500003080480210000006080017f2e6a1c8680,
  0x806d5d002afc803608001e7080033b019ab9001408030fd0342a08018021550005a08017cb076abc8166080118300cb7081223903640012034d08001e080050900fa3480160800053080059302e4a10030da76c0000e0432f400ac3c8c9400362d7920001e04325400500808d9100373480c408013ed02478c8024080ebb700030c80500809c7f0001cc83fc08014b700d46c80b8088deb700002482060c17e000700423c000060fb0040032080017513ce50809a080711500879c819419180c00180804dcf002a8c8010078fe400c0080038b00be8c802a0803cdf00bcd0802408caa590000188014030fe000640807c07016458800208103270000dc80c018f81400060800b5d16e12880400802755000918801e02192400383b84ec0036cb353001607fb510000e02328403ba080a3f1000a6081ec29dba8001cd7a390001e2cabac004e0800469003e588224,
  0x1830d8004e027e34002059687c0016092dc09000030800808030590093a0802808004cf51dd108048080059f9b520081221705dc035a080138701091880a2081c7630006ac801e3710f800103be63800c008002bda13ec8803008006653db378802a812fc4000c0800d551be37c804402c92c006c0eaf7401b00801c33007bc48070a5a89c00066b535000c002e470001408019330016488178080094f038c888132080037703239480540800e4b0036cc80c80801db30863fc800c08d623700001481600820a550001ec801e022f9800320beebc0034b7e0ac000e569d40000408033b902293880445d3b30004e08032cb062dbc8006221228020e03b22c01742a207c022808016331eb6c4804408002e70069748088080019921192c803e08000b31b9fe08084083aa830001e880241401b00078080062f0111e080ba05c48c004c3e2d940090,
  0x83a717000444801e24da2800aa08068bd00046480220801e130db1208024080f5cf000108800603375c000e0816547000170800608025e1000b548094b16d14002c0801433001dfc801c08172c0158080c4870042ec8024080060706971c80760800133090a6884340801d9502aa60818008017ff007520802208039af03626480260838afb00019080e808035ef003180806e08003479e3314802a0807e79005930801c080020b0170b8802608002ab0c6124801808007c90aed9c80100803ba70059c4803c01ca34002a0817b0004808012b50188a0805a08001f70c98f480c808d451f00001c82b8222ff40190080bdeb000384800208080ad001348801c0ba45000300809deb000b1080240baac80230080032b01c0d8829824df680020131618000a03492c000cb1bdb4002a16f6c800740801dd7000af0805e6c25bc00a8080229d01fdf480144896dc000c08d82c003608084050031b88040,
  0x82d34900021080260ad914003441c394000e057b0000900800ef9006260804c9791e8005c0802275000cd082a0059050033a08006a1002acc808c01eb7400420c1dc001981f15f0001603dfd4007208044d7001500802a080d0cd00120c80540f96fc0030083c5b700018c802608022b703473880160bbbb400262c402000162fa9fc001a087a9f500008080f603bf1400180803c17000fd4802a6baad0008e1ca58c000c0801de1006d8c80ba08006b91497188026080298700091c80100254c40042081663f0009d8809e080f863001bc4800a080035908009070055f9006608018d100648c80c008021970030e48272080008b08001a3208449000a0927d3500002480180800e17001e248060693c0c033e458848005a0804be5005f9c803408006f71b6ffc80da08002e7008ca88144a17920010c080221b0073c8802c03389000180d14800016080164f0051548090,
  0x9afa4000260800a67019eec83101071b40050080156b00367c804004893c00060807b0100457880cc0802983013c50820c2ee51800527f01c400600800d13011ae4802a08011f503bdc08020080a0610002008006083351100044c801c08914d500009c801e0af3800060080032b0800511009cc100440d21d8004608b488700006c803008004d5baf14483c8080edf5001e5c800ac1c698003e08037f700544c8004080e2c1001fbc804208000fb5e01a0800808048310082d0805208001b10ace54804a080289f000f08804e22edc4001c1b132c002c0aa614007e4ebbf000940857c3500004880b0080079f3aaff8801203ebcc008e08024dd000a98837a080052f0e90b480900800c890e5d2c809ac3516000141fe718007008000e946a77880300833133000588800808223f90000c8803a0802635000e94800c040a4c001e787260002c0807e010075e8803a09c0e4006e0902ccb0000388034,
  0x8000353b2f8080440cab38005808003b96c6d08800c0f117000420d34340018080ade7009c6c805c2754f4039c080014b0417ec82bc0891e3700005480021074d0000441d948006c08002cf6674d080123f0534003e0fdb700048082c11f0007008004080efe1000a98804813f3f80020cc8a28004608013d505c96480300cd88400180802d650019a4801e080100f00c8d0803808241630004608064464cb8000c08003e50574808096080127900c8c4802a08820000560db8bc01b608014e72b3a78829e08159cb001b3c802cbd69940010869cc40006bd9c180024030de000140803b5f00093880a80a6cc9300000881740803a79005c8080be08002419ca1948032080025771caa0803022f640007208001256ba21480ee08000adcdb1808050080113904d8a080340814c81000678811008009ad086de880a80804d33002e588016650bec003c08278bf00006c8012,
  0x80130d008b08800e226954006a03da58001808007c912d90880080800e5900b0688030052298000402c22001100800083080031d0a2701009a081700b00042c81040800b29044b54802e0801837029e988068080038b01a9a880064c19e4000a08a40ff000048801a77b6cc004e08000c50e5228802208054c501b71480269d60e8001c0801e71004860806e05f7ac00a0183c6c025a080033b0151d0803a080269f000e7c802c5d40f4001c080153d02538c80620800b3f0103a88130057ca804d408000655e50c0803c0801e010086588038300f38000604eafc003c069dac000c080099b03074c80a22e7fc8002208068870038dc8038082ece500014c8010080116f003cb480620801fbb000b6080040801acf001698808a080002b14b0a4800856c8ac000608003e5975c88802e24defc000c252a44004475009401b604a54001bc0bdd18011a0ce294000a,
  0x26758000a75354c02880800029c082bc80021bba50003c13e898000a08033670060e4800c0238a4001e08002330127b08024080017f080060d016789001ebfb9a400201ab61c002a080a4d5002de8803c0b5a8000e412fb08066a0803ab700098480aa9962b0006a3a4b5c0002080086900de68803001e898000a0800d8500675c80500801fe701ccb4803a2ef110001a081228d0019e48024080044f0060f480360804165003d28801c273330000c0800a39003288812642a2e4004a0802a730005a880488b9108008808761e3000078809808198800300800e09000fc88052112794002a080881b000b7080060804285000744802a26f370015e080009703673c84a8151a04008608076b50198388016080178d02a5948054080018500b424801a3a363000160801697008ff481401f9b940208080013908001b101adcd003808032f9001264800a0efcd0003c,
  0x8e4f950000188008620f48002a040e2c00849259c400b20943f80020080189d032f38806a628c5c01920843b3500015083687561c0004e080450500965c802e05d018001a083425f00016c802e0801e8f0015188026080006103fb0c802e0d2630001a4388fc000a08002f9014e3880301f675800ec1bb950002e080335f00972c80302b51bc00020802627061c10801e1a37a4001873c38400220b3b2000980800d79062b1080b4080004960b0a8817208003f1477a5c805403747c00140828bcd0003048076736638001e0806493012594806c0802c9f00558c806e0239d8005a08b7a405ee0808e7500b918805a080166900329c800a0239a0000c081f1450011588036096ba3700000c809c0974dc000808004b100ad44803408007ed0102fc80360801f6701c380803608009fdb611148020081aa7100035c8064b18f64005cbde90c001e,
  0x807e5500720c800c2e8414006844ea74000a43abe0008c01a1380036083005b0002d4840c092673700000c80680808cad0007b4803a080016fa4d300803201eab40162b048a802f20801aab0021248002a4dc100028200000308000c1a4baa1002c0801021038cc880183b94b8008e051b94005408034c9004734806021e364005c080106900772c804ea4a4c0003408034f10004c88008079ce8000c057f5000340986280044046340003a023334000e02587000460800bcb00321c801e6aecd8001e081792d002a0c80d20800c6d1da7f8816201cdc4017608361250001d880ac33f480049207b06c006e081f9f90000808036c2246c00186683e4001608001a53ff4c8800e0f4bf4004838a2fc0094080c03100534c803e0aa2a8000c08310a5000070801c08002e306ce58806c029c4000209641000034,
  0x809e5f00093c815808224810003448180081165900090482140801e0b001e9c80960803217014010800808009a300382080060a8904004008001cf103224800808004ff006cd4801c080307100525c801a08085e100053880ba0db04c00460800049052e188050068a3800fa09beec010238b380010e14c16c00147ef13c0040035d8400620920e690000288030030a7801600804283007ff880c07e6a3801ec080079f00948080ba4a7fcc002c51fd0400300921c400100801c810efba48014083cbfb00005c800a08006df00295880681cf5b80042d2ea34000408000e505223c827e080003b5988a081622338dc020408002e3005d5c800a989f4000661d4b7c0026080038b005e8880280815db700016880185b72080014080de29004000803035d02000100db1800084080df5b00061880b4666570011a,
]

theorem S0 : RSFrame.seg 52065194000000 52065194997790 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514104400405115111144101141010414544104544111141140014015110450104541450105540140410045104104404044115104441505511144115141044414145101144145151554114045504151555141054505540041114455104114044145155500055105004144145011445015151105551544145514504155014115145401415554154555144505455155555555555555515555555555555155551555555555555555155555555155555555115545155555145555555555555515554555555555155555555555555555555555155555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555515555555555555555555555545555554155555555555545555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065193991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065194000000 52065195000000 52065194997790 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514104400405115111144101141010414544104544111141140014015110450104541450105540140410045104104404044115104441505511144115141044414145101144145151554114045504151555141054505540041114455104114044145155500055105004144145011445015151105551544145514504155014115145401415554154555144505455155555555555555515555555555555155551555555555555555155555555155555555115545155555145555555555555515554555555555155555555555555555555555155555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555555555555555555554555555555555555555555555515555555555555555555555545555554155555555555545555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065194 * 1000000 ≤ n → n < 52065195 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065194000000 52065193991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065194 <= b) (hhi : b < 52065195) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065194 52065195 RSData.cov b hb hlo hhi
