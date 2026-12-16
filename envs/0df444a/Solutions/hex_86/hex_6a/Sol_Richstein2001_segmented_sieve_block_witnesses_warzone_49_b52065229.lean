-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065229
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:00.566158+00:00
-- url     : https://prove2.me/submissions/8f7246d7-cd80-4601-b554-9524ecdd182f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065229. Every even n in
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
  0x80092f959f34805a081c06f0007f8801415f0e0001e02d334003419b3cc00322443a80094acb57000502dd7f000480800829a01800801e08bbbd700002c8010022b24000c080079d0e559c802c286c04002e0802275002b9880d203c5dc00f26403d00012080082300a99c80360800b2d004cc08096019ebc0010913d7c003c081237f00047483f208027c501cef883960ec76401da2bbf680078066fc8001c08507f50000f08020080089f015d308046080c9af00018c8008add11c001609e49d3000018804e0ecbbc0030145674001a0274d8000a0800fa1000e648018080073700cc0c80240f3a8c0026080248502320080280515700006727b54003e08073bd00075880340293400006295614001a18a180002e0801b23000ce48066080035bc3826880120800d0110dc7c80b4080118101be7c804808007db03f4ec9562,
  0x800577363848803008051df00093880720803d790024d48022046260002c080a59d000b0880125560cc0018080232f000dcc80040822807000084805a04ff98007a079f04001e080048bcacad8805e080521b00041480ba3796c8029c08002690cb9e080c0080006d0375a080dc08029830919388206080fc6d00056c8060084309300028480101bc89400e0526b640010080007108004e103b13d00081ff79c013c0a500c001408002ab02ee948030080074501b68c808e026310003208010b100c61480d80809a610036748058262644005c0370b4004e0b5de650000088004080258d03f5d0805c0fb458004608005d1005724801837101c005aa2577800f008001bb84b028806e9efd1c029808021350012cc8276c2523000420800ad900342c80381800007d39774806008178d5001d7480a03a4454001e74b260008a08080ad003bf4801e08416b700039080060803f370123e48024,
  0x4befac009e08000e308001670228d100fc0850d5b0000f8803c066fa000a64beba403120806f7d0139b080e408005f302a52883fc08053f501317080a808150650001e0802c080023b080047f013109006a044fac00083401bc00060801a0504fac8801003adb80018086eac500013880740802c5703322080300801e2b00c6808090098c40d00002080160936b4005008368570006ac80282d7f5c006201fd800030020da0002808000c50456f08062080357b001a1480482d65cc0022080026b4e2f58801e12c594004a080025901fe3880a608000d30800139055ddd006e17254000063f63440030080036d13037c803c08028070028cc808e318e40008608075bb007484808808096a700ec0482d211678004c00800827007200800c08032750099488026969694004008014a13455ac8044080038f06214c80ac0908dc001e0bdf000042080018d907b3c802001e53c00280e58e40002,
  0x1c5a2001c406216802a60814def001c8480d2080017b00a8e88048083108b000088800cc874c0001e29e5f4004c0805fe3004e84800c0e73b4000c08007370117e4800608006f70de03080080800049100de08052080042d04b744802c0264d4000a082060300009080328a358c004c080535d000a8c80a20800eb1034a10804e080269f01b8648008085156900004c804c39549c005a02026800080cb8d8024408380ed0000c0815c0800017080002b85126941ec20a81002ae080021d3f482c800608024a1009208801e05497c010808005775c6b6480dc0c165c003808a784500002c808209c030001408008150035a8800a0802485000edc808c0808357000d6c800614cf30000a080033b0071348036080092f0053d0800634416c001808000e503b73c802c0f53e4003608007bb00c7f0803c085071f0000888006309a5400044ede84008a0802c590069f0806e08147190001048034,
  0x2e36040096080c8030002008022127d64007e08278d70000c08068080438b0047f0802e08002811432ec80200800a930018c48016080048b2da6c880241354e0002a08006cd0024cc804a08005993992a880121152d400300800f1701dccc807608f0c1900001880aa080271702c3fc807c080153d003f24802a2f0748001408004a300aac08042b2d02c009002524400be08016d900732081820801feb00107c83160814e1300195081b29eb0e40006080139124220080d008007512616608036080cd5b0014ac806c080002f1160ac80084e4fc400480803f41000b548016080006d080009509b1f1002aaa0a0c00120800a6f003a38808c042ac0002408009ef341fd88006080103f000f2c80062c1fa0001298062400ae0800445004ee080fa080635f001bb4801e07ce3000140ca5280084158080000a08001c9264ffc801a0801357013718807208309c00ee0ba55801221a132c012a,
  0x74b5401f008006fdccc8f481be02d628001203c82c0006082e7c90002788040019e78005c08002f5062e00804c15c4080014080006d6782c08064278418005a039d1400080809bc50006ac802a2a5da0000a081d0930010a4801208002b3522198804808016ed0354a880183c409800784f45c8006208246a70001c4812a080085d0eaba0812e2d03bc02080d52f4014608024b50727e881bcd3a6f0005808003ad1c6ec080c002e5c0000c01bf1800180800065032e68802c0800ffb007fa0801209aaaf3000014805a2e9c58009a0802e3f000d8c80a8080061706063c801a28aa700004451bd8003c0860b0b0000908060080277f080790803208031c7003c3480066b6260003a08032a70221f4802608012af0fe920805e13cadc004a04b7f0004c0e4798013a0c824cd00000484de1c7da8005a033b4c018208000974c48708012,
  0x809a9d007ba4802208001fd0c9e40804e080060d1c06ec801e0801dc50053e8802008003e590f908802a0c872c002208099f100045080d461b778004e08013d502743c80e208005510e3c2880561797740064080133701c7dc802679190801a402680000ae038d9402ee0820fef0002688028060c78000c08008e9007ce080242ca76800148a7e100064080ae23001338800c080061f0060f08020080028d0a6fd0800a04df640012082bdc30000a8802a076adc002608029750390e8800a0803e1100267c8006080cec9001a2880aa4c1cd4000608051a3005e7880760cc77400780802011012bac809608025ab0006f080480804d27004620800608007090078b4802025b58c00760800c6d382ae8803c082b90012008af463000030801a31744c00127de7a800d008007f700b9288032045fec00702190b4019a08049df0014808160857940023040ad20004e,
  0x4f00c005a08042730008d8807808097150017d880360804e850005bc804e021d900018082d809000800801ed22cfc001e0800a63024ea880220800a13006ccc802003023c003c08032150029cc802a08063ef00062882f8111a68000257f4ac008208000b508006830216c100800361c0003012caa0003408026650288a8806c080027700a6e0802c454678005408384970001a08006727a3c009a0801445042420804208004a9087a4480260810b25000490801002caf0000628beac003208001910575008042041cbc000403f5c4001a0814f5d00014080160800bb700573c80380800f470499548004084ff850002f4805083835400b23b15280014080e0f3001090808e08030fb006c9c803e0cdf880036323aec002230e02800201e3ff802a40810b5f0005a081400802905000e60816608131cb0006b4802c05d88401ba5608980096543204002c,
  0x8010a50031b0801e0f5f64000801ce2c0006080009708001b1073c1900223127a4002c092a37f000034800608038330285b0800c08052e50011f8800c080025f155780800608077350008ec802a0800c83012ca0806c08056b1000328819e02bedc00460809e23003780803856585000047c5378001a05278c00520d2e100002584f3c00781379cc006c1f05040126080b03f001f7881e408000ef0197108086c25ff4031808175810002b48028080011908001a50216fd00180800a9f06300c802a08028210864c080b4ac0ff80030024ac80072966b7c006e0a57280012142f6c009a0818afd001ce080500814441000a4080220801ca5006eac80eab91f780012408ef40008080521300821c8010501b64005608008e90746a880964c27dc0030071374015419e4ec009608015d70545588060032bc800d85d40f8025281168c002c,
  0x5a71ec0130081c2e500009c801e34c89000206019900028080003b0a0c80800208003f10303ac800c080048b017f2480040804553015cb480ec0289e4006a0388b0007208018710182c4800855ae840030080136900242c8028030d2c003208058bd0006b8801606369c01b62a8af0010808003b97acd0080a412e8e802da18150c00240813a3f00054c80780806703000444803821364400ac03d05c00a808084470010a48168080205f016ddc8044c3815c002a07b188003008001cf00d8988048457838001828bbc8001e083fe400101d32ec00865ee580000614961400300848ec300005c807808092470007f4802e0801f9102d4f882940e3a6002ee8cdb7c000e02d6c800840267a0001e081c0e10003d480642d10a4008a080015b26230880fc08022e50089d08002080092503259c8048081e87d00054480a6,
  0x800f6b002584801002b32c004e080e3750019f8803e08003715c577481740800d4f002e84822801a45c00586a4d54008a918840001409136ab0000288022080127d02baf4803c08007c9003c9c82b808001670800185035b750018080156b0181bc805a0ae018005682963c006c08027350005fc800462baf4001a080771d009ae8804c19b2d0006c0800a3d004b48824208048070230b480301e9c140090080804b0003448264052dd400245e397c006c8e139c00360825753000080804c080657d001548802a0817cad0015cc800e9477880088080dff3000528802a080815900f89480140800977001fc4802e0845833000330800208009850032b480be08001a30110d081100197b000d00800827084990813808006490029a080240801231417fd8802c384ac00094080153d014f28802a01fbcc003e0806a4b0072f8809408026f50064e08386696b24007208015372de810801e08000b3070ff48024,
  0x860dbd0000cc81080801c8b0bbd4c806c08000250800409115f45033e080009508000df07dfc9000a08dc86500003c80200682fc001e090019f0000588028080006d0b6e38803e8978a400943a4a24006c080066503c83480200802f0900683c803c0815ccd00097c80521d53e0002c2bd58800420b9abc004c0802627030354804a080e48f001e9880062e5eb4014a296ff8004e08071630002cc801608022f70098d0803e05244400a63648d8006604068c00440956eff00003480f427ae5401c80805a40068059bcc00e40800bb7004aec807012f2040006d32a08003608001c902e7f4800827667c007211738800d00800355017d78807e06bf34015e094d30b000020802e7a3574007e0800df3002d788072080091d3f837c8024080058fc6933c8014080de1900035c8072080051b56659080780803ca700196080ae0806e9f00202c81800800d7900106c801e048958002a,
  0x3ae2c0004083f50b0003b4801e0800449065b38801e0a743c001831e2ac00e40808b0d002814803e0805815016da8801e08004cf6889fc801e60a5b000120357640016080004f492ea0805a0802d7109d35c80060800c6d76e660800e0801e4d00412c8046080010d039c78800c0871e8100006080a83bc5b0003208004c100472486d8029e4c001c08052bb00051c80322687e0002808006c50450f0802a08011ab161ed480ba080556f000e88800c080045d03fbd0806215e83400720803f8b00045880240800a67007d00801e02ef7c0030080061f11313480881efdbc004215b0d0004801a34000120800ec302c22c8020794f4400304c47bc002208020e300544880060800119080023902c40d00300808c9f0050c4802c08027c1003adc804c05ad2c0024080035500761480540800b110031a4804214329800060801541000a8c80661272900030081f493001770801808006f10a2f008162,
  0xec854004e08088190004b88066363f64005a0807e410024e8806c08472f10000808024287ab800a0080041b5bb2588024794430000801fe2000280807133007a70801e0d335c004808084ef00c234802c01b25c000c08019970436848036080021d00c358801208132a1001c7c804c0803edb001ca4802a033018008408012b500dad080960800577131a6c8092980fc00186be921c000a0803ee102c8e085960825b29000214804c0899cd90000e48008a3b634003408002a508003590105e500066ecd78000208045bb00098c800a0800d13152f40810208008f51a412c803208022b7005ac880460801b4700da34803e134e10000ac33234000c0836c2b000054805a0808ed3000d50803638e0d4000e22dc080034250980003008003ad004e608032853d5c003a08091c90007f88044080044501474080540800e9500623880340818d69001cb08030082c7c1000b10800c08066b9022e78806e,
  0x8007b553affc8048086485b000114801ea20bb800e40800059c0cf6080e008200270003e0807608000bf08529c808a080022303be208068094771900001080540801f4b00ecc8802208006d3003c54801a0800d79001e10804808000ef08002090d32210040061aa00024021d68001464541000309d56b000c40836b803e60bc9f2f000004821c08010a301c114806a5676f000320800d038e846c806a54a908003207cd140096323b48002e0b7da400140424b400120814e61000100801ea708c4002e2a727800180800a672aea78803c080468b00084080180880b00006080026b5f1da480140cc3ac000a080048b0141488036645d8c0048080830b00e1cc80420800ddb096d9880120800eef015954806e083a5ef0001d880340811851000d2080500814be100154080220804423000d8c8036080aeb900015080540800d0f00925880740800ce3001a8083d008000ad089520816e22a8440248,
  0x80353300c86c81c8084fdd700008c81b0ad94bc001c080b4350003fc803020ffc4001e112ef00014083b02f0001a8804c5bbe1000240a49e8001e02745c0014080004310adc480282b1e5c0048095dc3d0000248042082e8490004e0803208010c900227c804c1b000c007808010b104cb2480262024a802a00e7db8003c6d32d00082092b14006e053f30006408000a307be88806c09345000da08002e3018ac48072080a0bd002ae8814a0803ba703a27480120800097c7f220801616f7640012080015b011d30801e0844cc50000cc800cb5bc0c0024080296900218480309d97c40024084a66f00006c80500835b400120800b470048b88010081f1d7000b58805408015052f44808074a36af8001004177800180828d050000a8803c0800551030210802c1d63f803fc08001b1014480830c06c058001c08001af080060d0089d1001816a1000006,
  0x8dca9300003080127ced2c00aa08016d327daf8803cd5ec60003630e95c003a0800d4f006a80803c053b08009eb45744005808024dd000a2c8014258c8c002a0802335099ca08030080220903a6c08040080d0a3006240805cb59ce8001c21baf0001402b6a80006026bfc001e402fa0002893bb50000203db1c010c08027d1002d84807e08d028f00001882ba06a90c0030080178d0010548076720e28048008001fd47c86880180800c9d00274880080801b2300758880280804a23002c58801a080052f00423480241ec82c004e08050ef001430811a08007eb0022dc801208063c5004258801c080005308003371af401002c8736b8004608062650020ac804e08004b111fb8080320826927000214802ab62cd80004080d9810009c080141332e80040080187102ad6883440805ae50090d080540800161080017b01319900340db18000384454300058062ee00236,
  0x22ac4004e03b59800661386840194080bfa10018dc801808001d34745ec801e0807efb00042880d6080f58d001e548038080e6810001e480be081ec9b000090802c0811339001228800c099152d00002080280800f6b002310800608004455a8304806c0804625003294801a01c018002408003fd05f9b08018080098500de4080281c01d0001e08008f50361ec8030097cbc005c08004c100499c809a0801091132eb883442e04e0040ccee488005a08006a101575c800209817650000108016081675d0002648008b325c4002a0800443bd9b8080283b87d000180cf60000920815f23001ab4803c025084001204ea40004c07bfa8004208a0b400440800ab50032a4808a08f4e6500002880ae2fe6c4001e1f5fd000220d1ab4002a0801cb5002d7880900296b800ce080087103b9d480b80804285002afc84ce0b415000bad39dac0032080107b000de88034,
  0x80016f0800251044d6100201947e0000acc8cc4001e25c290006e08d6cb7000064807c08ab7c700006c80bc09d31c00780bbaec003c1bd8bc000a0800115377ad88030081b92b000258804e0d475400560937887000020802408000c5013ad8805803151800aa2fcb0c01261433a800f60801645001a3c807c08004ff2d28ec8014096674000a111ca8000c086070f00003080800802b6d0008f08184082c8c900043880f20806f1f00478c828215d5e0018a080161916d55c806808010b1005404803c0803a130006448028080f0cb00039c801208013df00609080860800a4900790c8028080015b031c14804a081a4c5002060809a0800427011934802a613308006e08000c109d8348060080060729acd4800a085ae8006c784e90000c0800b6542a9c8800caa7d2000c61d865c003e08000bf13e788801220374400a80800c6d0a7b64838808000c5080049d04533d018208020e30aa3f08016,
  0x1384140008084ad3b00008c80340553a4001e080319900bc1080620aac6c003008004d501de6c802202dc78001e08014bd00f0cc8006080a553000180805c8116b8008a080042502855c816c0800e7d0034a4803008008c3098634806e92ebe0053e08000d301c4ac80480802d4906eae480380d4e7c002804ceb4001408001df793c5480520b3fb8007a0424840094028e5400060802033123420800c02776800140802519011da0801808052bb0017f0800605b07c005a08009ef003e308016080a837000bac80022b628000420800abd04b8fc800c7f834c00d22260c0004cab45d8001a100004f04cb04c0420806cfd001810805408039af057598812a090a14000208009a9028790806a0800c2f051edc80960a5c3000541de2a8001817b90800f2067b74015408002f90fc59483c208000e50c6748817408018d71cf6a0801c08005270157f88024,
  0x8060cd00054080120801a7d00e664801406b65c001608029e90023888008096c08001c0800d3d0eef80800c0800017080005960d21940120661bc00b608091bb000e3882560c872400180807ef7004b8480e608060bb003cb082c408015f7063268800a06d86c002c0841c410002fc800a062f88001e0980b1d00000c802401a16c00120827e41000a808018080545503405080500800a970062b08034115038002408017a50a3200802c0fa1c8001e08046df03760c80065eb0a000280801525018ab080780801951060360838c4f5b08033026cfd800100804a7d024798801e0800bc3001dc4809812ff44003aacf008002c08010a50125b0805408006470bab18802828c758000208007c90500b4801604d658003006ec5800a808c16db0000488060080059512f2e8807e4f590c006e0800107247160801e080041904b9ec805408008590ce24c801008017f5054f9c80120800503005ef880ea,
  0x5a35e00022081247500419480360803afd0019b0801e080109100393c801202e3b000180819f4f0011a08014c52dc800ba02dfdc006c01a9ec008e08006b90d6830800205d334004e0529900022044634004e0801f67018450807a7fb62c008207e588006c0801b7300270080920803c710081f4807c91e654002608005ad0395f880760800dd500ff848060534444016408005f3005384803c0803f65008bc480ae080501d01097080462a6dbc00780802ccb004b6c80180c552c003c083865700066c81fe08a09f7000030803225e40c000a081c41d0016c8800256138c00c6037148018c58031000460800fad005634801e06c64800440800fd30025c0803a40b99c01d07c5cc4022008000a73370148006084518100036080680a7110001808145f3000520803c27aec8002e09e4cc00060800463121c8080920800d81141cac808e,
  0x5e080c007e078e2800300745f801101db148027c08002b30f3b608066080007f0609ac800a772d4000380800c91050650807c0801ab1000888803c0556200024080118001e0ef0f40048080013701638c80b6140ae00064550e18005c22aa20001019884000020800de7009d24810608b309500003081aa08007cd046d3480f808008bf005ca480700800fd3001554804408105cd00011c81860816a590003f88280080025904d478810a0806b0f0168348012087121b0000408034037b48006c180006b02c70080c6080135d050a3c805008000a7080050901dc5500340802b1300dac48006bdc7e0005c08000b5071e58801608002ab080074b006e1d00260b63f0001c02f8980006177e1c00363c4f8000380800355007190800608097510004c4803a870330000208017231f53ec8018103904004208159cb0001b881420801d2100cd5c8050a91bc4002a021aa005a0,
  0x80179501f98c805a08000c705af78808608203a10007b4804608015c10075c0801808056ff00111080360c8c7c02ba08b67e9000050818001aff000e4080070900fef880880b5098000cbaedc0002a080c665001a94805a086571d0000488038146918007c08000ef08001511c8c91001e08019cf0eb95c801475e8e400062357600042ba869c00a609beb000f008168fd00069080d408002a10109d8801008037f702aa9880500803c9700f9288052bfbb0c011a08001f301f6b0807a0879dad000034833c3cc2cc01ba026b50003808001a500cb20800c3a8a78000a080028d2ae40c8042b8d97000060803dbb00081c809c08059890011948048080125304fd0480260803c5b030110800a082223d00047480200800ceb036bec808a2695a80018082e5790001d88042084ce830003ac8120080042706d4cc8160100004308000c706c35500f20806aa300af9080305e3f30005802c340007a0804b4900062c801c,
  0x81ddfb00042c80aa08c24e50000808024187568002a0800be100380c802e02e3680020037d98009a080016f15f864800e0893cd100003881728b68b4037a08008ad00c860804808003a900a2d08034223038008413cda0004208001612f295c80c0080582700036c802a08022b701cf38805a081365b00069c801a080028d0d84a08012134c840006080033b041b30809602066c00300808bf700076481e07767ec003a080421f0098d080a80ef460015809fb77f000010819608048310026c481460800fa3006f0880820befec00cc04893c00ec9b068c003013a65c002403d0dc008e427200001806177000680806745007900803c081d2430000e88004080010f197e80807a02a434001c081a0e10005c4806e08003b30410188034bc3f10001206816c0006d4cb20009208446bd0001b480be05e14000a408003b9051f9881da0804eb3000704801c,
  0x80013935f56880ae0a67af300000c8186081c8bb0001b0814c17a2d80010080014b080031d021e59001e080036d28b2348008083e78500046c8006080315d0061608042080035901d4ac808e1cb3c000080838d73000410824608006170990ec80780809bdd00578c826a080d5b5000460808a07e1c400d2157d38002e0800239059334807e0807bf10002d0800c490a88000c080e80f000ae080240c0cd8004a081278b003f64806408002b3005a6c819408004a900b4c4804075c30c00602f7e64001e3e824800b6081e2d10018ec801c400a640038312f74006a0ee1100002080191510d5b4805a09e2a05000008830c0abb60002e08007eb003564819a031b700138080006b0bc66080300800f4f0022c0800a086c5dd00006c80182cfcac000608040eb0006f08006040b24003008043b5003a7480c6082aa6f000078807808043bd00214880aa43ebe4001c080206501b5648110da32340004,
  0x2a300002a03845400ba01a4a800480800fd9048378804e566e140020437f9c001e1d91b0004808000ad180500801c5a5b68006c36dd10024e08077a700055481065686c8002c08016f90083b0800a08002cf00bf94801415ec9c00d6231d68004a08055a9022a0c80420959619000010804c080210d06bc28816e0800a1f00434480d4080510b00031c81904bbc7c003e080e0f9002cf8807e0839253000424800c04115c008202b1a0002608012971942cc8066198a28004208001cd01475c803405c01c00847176b400200828fb50009d4807c0800e090079d481a608e9177000050803001b4f0002843d1600056080300d0008cc804e120cb800be031b0c006e65bac000481b9850001c01e648000cceb860006008005ad03fa208008080038f080050b0105d100280802e39006b4080560800e57001f4c801e01a7f80040,
  0x115d24001808134810039ec80181b5474004229b18000241edbf8004002e398003e080acf900134c80ea080008901fa98804e081be17000ed4805a26d638003a0804a81008034806c08005090030e48126ab91800116080fe5700017c83ae8f7e68001208009c707150c8004080758b000d2c80240827dff0003fc800e080017b03e948802208182b100104480b608006d3002918819802fde800d62dd0440056080689f00b350802a0834de70001048046ac6890006e047edc001608008690073f88012080065303b2a480300bea0400680813ba9002a2c8030080300101de0c807c02748c003262af88000a084ad9b0000e48024080022d080026b01edd5000c08003b9091e0c8032030a60007e0800bcf126974825e2972a80054080021d0071008082080128f01f9a4822208027c50015a8801804e55800841c5480004a03d6ac027008015c5281aec8048785b0400be,
  0x8757e100010c80400807e910044c4802007aa94002a052310024c0803533050258803c0800493006d6080764578e40042080013708002b300f9f1028408214bb00060881ea0810a4b0025a4817c048d04001008107630009cc8008094e4c003a0805ed9000f7880361e734400120821b7b000a688002bfc404001c12221400b4080082705ccf480080805c5101bddc8022080062b007fb0803608f0fa3000024800c080346d001f2c80020806a8d002168806a27b01c010a0821535000200801804235002b60b34cc002008226bd0004dc8132091b40008a08015173570bc805a969db800520801bd1116b7480180877ea3000054803c080060d2f14d48096080059900498080120812e8700042c81740784bc0090080017f08002650a5d2d005c080bf4d000e24800a3638280014080c4550028a0803c53310800cc080051512ba5080880800dab1be7c080fc080083f00efe8801a03a92400d2046b700006,
  0x8045ef0493b08032080b23f00384480a808360370000dc805a091f78006608006cd060aac82f80802e01000894814c08012d1005534802208011d7440b50804a0969ac0030bf04140004080023b03423c803c08007bb4bd28480260800e1700d630805a335834000c2749fc011e0dbdf8020a19473c0030080170900783c809e0813f61000f988004080389900a7108074118da800d27d4ebc0082031620006608005e72f0d3c800e7afbb8000603a5d4000a0809aff0029b880660800265025b9c801429a26c004e08002b3012bd88046080894d003b4c802a01e768004e0809127000474819e08038e1002d30813408149a5002308802408cb5a50000208004d1506800d403f0d0005802fc40003208017e100d654801018bbec001404de4c00160800097022d5880080711280004b12e5000740229a8005e0735cc00b017440c0024,
  0x8032a700045c80240868ac500002480bc01aa44001c080125f001e3c803c08000b315c1ec80020800269bac22080120299b4007c12576c002c080e357000494806a0ef298006008008270b6e68804e0269040036050f10000c0800b230202f880c608006fd02ab0480422e11780090080145900f1c880080cc3f8001208028bd000e3c80460805eaf0003a880487294f800a8080144d02383880b6823e440034080340f0319bc85a20802e3300f8f0802e93885c000c1c6fd400740c5ba0d000004802ebf917800ba1f2a5c009002ea9400181d3d84000201bfd0001e0805a85008d2c801c080127900351c800e080bbf7000b80801608000e503a4ac802470cac400360801cf9071820800608028510007bc8084091c2c0012080325901051880365ff9640044084058f00012480f08329dc00280d9cbc007e21bd180048080042d0897d88084,
  0x80035b004ea48018825764000a0800851011c40802a08003fd10f1dc80060574e000142aa73800160828c8b00008480440800da373d78c805e05f568003c085d0fd000090801e02ca6c007e1887d800020800c0707e86c810c0801c1305fc94811c099f94006a0800971005550806c031fc801c855be5801f80800b93057c1881320803d7b008ea4822a02942000401ee5e00014080011508001cd04713900660800b3f001ebc80300800209080071f00d455001608002e30e87a0803818583000300d75d0002a080c8ef00067c80a0080477d003f8480320807885005618801c080983b0068a08038080628d0004f0809a03f75c003259dbf8007e01f2a40010080bd35001af4800e080050b004a2080180801cc9014e30802a1ab81400280299dc003e0800e9b094db081c0101490023c080296f002b1883d20246440072080591b008650803c02dd28001876e898000a,
  0x2614800120804df9002f4c800818caf4000a1a91900050082825f0009b0800409aba800540802d650a27e0803c09688b9000018800608021b30008f4805030a59401c8c247dc036a080152b009e5881f208004c1005c04821c184af4001a0800805054778802208002bd04737c801e02b4e8004239a6a4000e0a2965d000008801e0801565003acc80340825081000594800e1095b8002a080067906e294800408002c501d274800e080107916447080360800859067c4c80600803f3b03e59c801e080148d03b518808e047e8c00360802287005b8080561e83a4006c0800b8d15a18c803408000e908003a906219d014c08004cd00829c80ac0802d0700b60480747fbc64059a080443f0006f88088080e327006108807208005d500c4148042080015d02b110804410000970d7498803c1c2f10000a055eb4003e08000fb27cb80802a02980c008e08c4a2d000030803620b8240024310554002c,
  0x800f0b00237080300800283080031d00717100542756880018215c580002039f44001e0800e71002008809a08002ef1978a4804e08000890398b8803c080a97f000b108026080084101eba4803a080002b0bea70801a05da5400100800b570051cc800c08116c30041f480c60804dfb002b98805c08006850b0080801c4a0cb800540800d0f001920805a06207c00380800ffb0ce64482b66e6910011c40b5480520271cf8003c02ec20004808f6700020062d100036358d140022c050a00014022fb8000a021bf4003808b048f00004480ae87fcc8001c080007f01da60800858bd700016c2d8dc000c1fc11c000208010c1048988805808001b702173880480814237003018801aa21ad40084080455300085480f6080346d04396081441ef088001608002a53b4bac800823a11c003004f4fc00160804c7f022350800601cd4c0006,
  0x36dcec003c081e3550018248014ad44f40046080000508006df3c0001001e08001a500b07c80ea08013c300e070808a081924700186c80120800083461ce88008032918002408011e700e86080460da9c400540801f9d05fae4801a4f18a8009a0804807001f4486682185940034080c4990032dc800e01c85000300800b2d062350807008005bf022ad080060800125067f5c800202266000280801421120870803ccf0588006c080bedb000780804aa22b1c001208002d7023af88046c02814003c0803ea1004cbc803008002a50800829006145004430d6fc00360800337c0ed7081d20800b15005ea4801a54b788000a08002692fdad480384adea40030448f64000c080064702ab0c800a080bfd500070880a80b338800f20802c410229fc8192082cc2100011080640816b410012a8811008005c996ea6882a60800871002d7c80c60800bfb01a9f08040082349b0011708062086e44f0000f4801c08000f10492b480a2,
  0x8000e30179d0803c0800bf5059088803c080432700ff0080080800647096830806a0800161080019118594d001a080081559049881e00801efd003598812c080040f0140f081620800943010f0c80580800d21008cc4806e54d780001e08066eb000e8c80a60ae0a80036097a08b000024809c087ffc00240811fa5001a6480242b5444003c080134f009024808c08000e98ea31480be147a08001e1579bc00123e8b480060080f87b001ff8814410c65000980824df30003208004021348003806245800840802821000e2080060804b0b0039048018080716900127c802e0801b7301258880ea080090700f5c480d2080613900f570819a08024cd000f7c835e08012fd0334208116033d94001212dbd00012080be9f008594801608042b5035ac080440815589002ca880040c2fd0004408a10710000288028bf01a8000234ed64002a0800e9512e20080360800e9b0c82c4801608053b9011f588018082b6e10000a88006,
  0x1b8064005c4bd75c014a06e48000281a691000243b446800240814ae9000420801808000679ec6d08002080422f0012ac86b808021d713d904803e54e780004e01a02c002251552000303420c0002408746db000048800c0800cb90e11e0805408013f30016988030080675100268880780802f6f000918803008005d50254b8805008045a3000398803c031510003c01ca4800220803cb5011c64803804eee400400308ac0014044cfc003c64d404003c08003c7038c24802e08000170800137472c5100080268c0002231e6fc00e679807000580c8280003008000650800119051a21006ebbf14401420ff3c003e05e580000c0080006503ba808204080079d004e98802284aa4c0012079110006e0805a5b00e0b480600800a6703928c803699bf78001c080012508003b90368d1006c16d9580006080137b004104801e0800b47002af08060,
  0x8effc006607e8b0000a080004f5b7ebc803c08042e30029f4821e25896801fc08002a5006810815e9f7144002808092d700137481581829e4002426b84400122bd57800780d73f800281458d8001eba30cc00360a260000420801a6b01abec802408009850026f48024059844017003577c01300808861000444800c080279d003e4c800608002bd3392588036080046302a7bc804a71b0a800540800ffd444f20808a0cbee4003a0768780176084002b000344840e0806341002030800a03e72400440809faf00c0ec800408006d90af50c8056080015d012800802a0805563000ab4801ec9bad00004080f56b002448801808001c90082688054c71430004e0815c3100083480020802ba900b690801269dffc00460ec04000900800e09029e2080b0080c27b001040800a0812fb30001a4808c3a92c4003c08000977740d4801c081c3b5000edc800c,
  0xcafc800262e11ac005e08003ad08006a10087910026c85b34017a08007cd007b7082740800185017418814608003fd08008050046cd017a08039bf02c34882762c4e54004608011fb028650801e081e6110000e4802a094c8000245ac918000e0800a390046fc801067794c002a08004550b5ea8800c0235b0003808000a3080016701b9e1005e53d9fc004208014cb05b8608078876090000c30000034bef68800637a8bc0050080bf8d00016c801e080b65f0002f08004080c1e100a4e880600bde58016a08003c7008aac80b20253b0008c069cc8007c08013df03f8a0802008010854f14e0801c080c1c30005e880a801ef78001e09612c00261341d000040805045001de8806caad1b000300803325010d7080cc0db2280066203fac002612076000d2080267b001d14803a080062b067f9880bc08006d3c0533080a608007b500228c808a080215b00435080aa08010af0044ec8060,
  0xa25ac8001c6e6340005c0830799000428801808008230f14a880660441ec002206a63800780801b3b0054a8803c0815a210004e080320802a89000e2c801e0804de1001340800a08072f5001f8c80780232a400082518e4003a083ecc50003488020025ef80042081af4005a08093dd001ac0807808003a902e2108018080080f00f8e08034134b08008c0800cf1006620800a07d04c006e5a56b0005808000c10fa800807808009fd00d530806208032a7001a54803c01d34405ac092ef40136019ad001be4c6a74001608296150007f880260b8814001e8298a00010080098f2139c080121800011d7bfd48032080c59b004e28803a0c3a8c005a08000df2e3fb0803201b65c0022019d28004eccfb1c005008053c0042080bb270028b88004b85a20006c1ac598001e07119c000e033530001024f270000c,
  0x144ef000640800c2f2feb48801e080d60f0020ac8020080075100235c80040800989003c6c80a208038b7019140802a89b88400142134c400100901d400aa0e4910001e0800a7f4c914480ac9593f401560800233183ff0830008044ad0204908032482ca400180803c4f039f64800a137538003808013d900255880300815f97000128801e080317f06c24480b410cf6c01e40822549000114804808023dd00c90c80ae08038d70359408014083e1470002788034240bd0005a513c5400141a9884004801f214002a2f71100030080669b000bb080301fc070005a0a1a8c5000014802a03f3f8001603c41400a80a19d4300000c80b40832d67000084814c080fe5f0004ac8024081716d000154803608211b10014a8802834d6e800ec0809d0100ea10813603276c04ce08000538f284880020362b4004e15ecf8000a02781c00080800f0700e4448006,
  0xa52fdc0036080357700049880420802e7901599c802a0814ed5002670809e0ba34400342638ec006c080022d00cccc805a0801525000c0080d208022ed00165c803c2623440056080728f00144881500800f7f0ec3d8839c080c6f10003e0801e095884001268090000160888f0100002480600afadc0036080025707d77880560813c0f0005148048080570b0004dc80a80805c7501886c80a0080babf001d4c800e883e400040131ac00018080001d0aa8b0808c0802eb1002798800a08007eb154e0c80380768d400a208016e500361080c008061b5002c3080100d407000320804db1000944800a17c1a800600814f57000a988038094c5f90000288034082996f000a8080ba08ab7c033801aa94021425f2b400a4063cdc00b40800c951503f480700a33a4019a080121d013d30800a0800f0d003354805008037750006f4804610ea50004e05796c007a081d2790006e08048,
  0xc76b9000180800685a7eec0803c080028707dda8802608a04c0024080580f00034c80d80cca1c0076994de800c608018d107614c8084080fa99000aa4801402c71c0024080007105dc7c80400800e7105d5dc8006080074505a2b880484788a800122fa504002a0800e5d6aab80801e0801a890016bc800802ca8c00c405f814007228e9780002b0813c000c049654000a08060f50023e8800602f3c4007208010c901ae9880321dc24c001c08037f10256d4802a08003a10f2b08802a08043bd0345b4807208002510800269022f810060b03940009eb575e4029436052c0184080401b0021fc802a080000d0800059441001006008000b308001a51c134100060800a1f00870c80260ceeb8001008002396732d8802a5b07ac011608048b901bc58807c083fd000022dd15c006040c054007004517400066f54600074a7bf1800060815a0f0020e4801c,
  0x80329f00103080ae3677a40210adb02400187cbd940006080013705d4a880dc04d1c000185c92b000380801393046fa08034080038ba4d8b8800610794c000e0800b47009250809c08044bd00fbc8802a0853d8900008c803c080076100bc848070080091d0040bc801e08005a7ac4cd080140842a3f0002388010080110528de9880e0cb9798043808498d300009881ae080028700753c8020082e53d0000ec808206ef58001a24e6cc00b8092d84003208004450042108028691b000012080229102bfa4800c080496900285c808a080033505d3f08002040244009602ab80005808021970091b080380803a150198a0811a0803d2d00b57c807c05cacc006202227000341672380018100004921dae8806608132d9001b6c80620b11b8008408154b5000140823e0800d1313e2ac81d03b131c027608000b3014498807201c85c004609be98006028f818000c,
  0x742714011a065e3000100563700018080368f06dd408030401fa000028973ec00247f07d40064080235100cb1c804213c758001401c6a0001e081be990004cc8030080634f00192480100dec54003205318000d608015f7006834800608009fd0079f88042d5264c003c080055d90597c803808f3e2d00001480c00ae3f4023854b6f4004e07e3f0004244a6fc005607bf2001cc0312180032033e8c028c0800f3100141c80da303dd8007608001a5021e048060389a6c0024080099b0d2ce4802c0e5e1c00460800dcd00300080060380f400020892f0001209793c007c3dbedc006e08019450f8de880100800d794a19d88002080098500176c8024081351d00039480460800a7b328b0080748b5fc801120b8224020ad16fa001ec08db86900001880200812ef5001fe8805803e9280074,
  0x800259098044804e0f99b8009a08658ff000054801a080c0650007908028284be0000e5040f400586592440012044f10005008000d3016ff080040800611b25648801e01ac1c000c466fec000e0ad938004808000e30a8368803cba21b00048095200007608015b50ce2d4806e571ef800a82b6b0800160cfc9c02840406cc02d408002e31a268c800691a400001e05853c029c082bcf100069480702f82b4004e08021d7002eb0802608032d101c8a4803020aa54000c0807b5500026c805208126f7000d38803c08048a1019d108062163654001608001675d93c080c6080313900297c80260ac9acb00000880040933600002080004910c6e4801c3ff48c0042038460000e3c608c002a225f70000a09ffe9500000c8006686550006201d02c00640240e401220800a210962c0816c08046e50074288512,
  0x80009530cc308008085cba90000408042080aa470019fc80226b3bc8005a08002e705b50c802a0801a930121b08036080118302a99c80360800b7b00a368801445ccb0004c03bb9800bc0806cb300022080300f6680018402b1e800ce0800eb9002804832e0b0280013a36b8b4002401f63c002276518000020804db300199480460801aad000f308014080060d00d2b8800a187a3400060818e71001ab8800c080125302ebf0801408042b500e01880308ff7c800341b01e000300800059099fc081045d48c800cc080006108001392eda21004c080970d0015188048045468002a080909500453c803806c50c001205cc50005e757e3c000c1fe8dc001e08000250800101064681009e086f1f700012482c20802e33003cc081c4080004f07f14881a2080049d03524480e01086c4002e07f548001e0800d8d006d8c8048080075512e094800c0801b05000edc807808031430014348008,
  0x802867055e10807208014bd009afc802e0802b6d003ed080845f96b8006c102390011030b170012c083938f000068827408001bb0112b0822e08001b18407d480ae5df648007a08002bd080036d00718d001035b86c0048081a605000144800c080010102049c80aa0802e07000ef8802408019b52171e0803008005d50146c080400803299068040802a08006a1003f5480500ee90c00a00b6d24000e2e3810004215b20c000608077f3000320801c080096b0297d88002081089d0009ec80700800283011ab48074783134007e7993a00162233f5405b09462b40030080341b000eac80200a51c4006aad9418003211452c008a08007790022f08022080305b001d94802421e52c003e081b9f70000c880360807be90086a4803c0801f99001c24800a048ed00026086132500002c80dc2b16c4003003e10c0078080005308000ad02e11d003001a49c00561f0cf00010,
  0x802da90087c4817208036110028e0814a08098b90024e4810a09dbe80016080a5350007d480120bd2b800180825859000b888012080180705bd1c80440800d3f24421c803409d994b00000c833008001d3c30e648054080337300429c808c5ce35400120341200034080570101630880440802d650007d0800c0196e800420ee1cc000c02acec003a01dce800a408002834ab180812008000832fe04080661ea24c002e08047cb006b88805433957000300df110007a1588540316191d30003c08001f3828c1880380801b050049788028329328003e094f4eb00001480c0080beb70007648016081bc350002108068080526d005ec080240260d8016e08003c703253c80120822b8300030880180800191080029505b6e900121aeb7c009a44cd30004e084e64000808000c70149ec800c080002f1945cc801c08085a3006c848062092a487000010802a08012530c22048064969d440032,
  0x800517004d7c804231062000428acec40008083fa150002b48036147ce0001e0800ac100156480100b9d54006608005090eecc880500804e17018c68800a080048b07830c806e082545f000118800c0806971006710812a21078c03982d148c00a204cd78001610dd24010e080248505f1c0804403ba5800240373f000d8080026b01184080040810b9b000a9880960219540036082b9bd0007e0822ec541bc00e473af040048080127300b25c803e2baf3000100800067080006d07d791000223dfac000c0cb824002a0f0c20001e3c7f640090257ee400281d271c0038020aac00d002061c01408e92dc024a2da17000540800c830241388074af070000063da984003697c838000c080008b267f508004041b3800060841d3100030c804e10000359a9740807e08048cd00ea6c80080260e40138,
  0x11c950005e0800115080026b0421a5002c0291f40016080015b01e030804e12fcfc000808027c503e60c802a08a88dd0000708042080afab000d1c80240804121000acc80300800883005c5480783a567c03ee03a9380072080f5cf0016ec80fc0801a110e3bbc823a0802b7b033b8880b408001390264c08056080005303c424801808b8ea1000044802ec3bbf8000c08005cf3d59908056080169f001c1c802e08a497d00001880380821e750012e8802a080a5c10015dc80067f3d08000408002cf01ba508020080044f003d708018621260003408002870064c88050080008b080037103f7790054083e2eb000170810e080187d046d2c802e08001cf03e2388122081f06900042482140e48c4014608008f904d380800c0ddf18001c08296db00099080140800bb73f3ef88046a49514003e09e20001c6686f9400720805cc90065d0805c0800aab01529880e4ac86d000de0806c6700215c80046f459c001a0803bad004d08803a,
  0x1cae0006a05c1b4001a29c6a8004c080065300258080b608013190c877c802e023e08007a256124003c4ba6f400180c5256700000480580806b9500b0ac80780804d5100fcfc805602ac70002a080d50b0005b4801e080038f20b0c08030178760005a06922c00ba080a9390074f8801808005090525388054a473e0001637901400060804955039fa8800ccab450002a0eedac009e05d80000280802db500c1508066161e8c0068038c9c00ca080043f082c8080de0800a9326375482820801edd01a9408180470c400084080051701957881b6080c0bb00141c8048080009708003f506edfd002c0802113000ca4807808001190152bc807e20d578001213b784005a08e4be9000020804866d2d0001e080009d24f694802a081365b00038080280800d79178830803c27ad28003812f2a8010608004e14e456c801e080002908001330c4e010050084e2b30000a08018,
  0x2301c00200e2534005e0965d000980213e00102080ffd90002ec80100832f1100075c80060801b051201b0800808113570005208022080092b01989c80480800641004884800607a940003e0805209002464814208003138c31c08120080071f0063008032129154002e01d940005472802800380c64e802e60800a39071fac80ae04b600001212d08c00147e28e400de080159b00164880420832ecf00008c8028080150501dcf480aa08005abab2e30805e0a0c7400cc02b1dc006ea5fce000dc08004cf057ee8802a080004308000c5560c3500c21ee870005a08098810001fc818c080edf50007e4800c092da4000c0800d792b301c80a608023ef0016f88014080d2610008208034080003d08003f50f2269000215ed4c003a0800bb700d2c0812e0a78ac03e8080041900671480780841eeb00044480ce0802ed30010b8807008e5e65000018803008000e304c608802a08086630002c480aa,
  0x99bb800180801de1007de8806e083779300021480067bfd3001d42b75b800100800a4900c2e8806842b638002a080113900230c811208002b3c98280815e2394dc02dc01dd94012c08001f7080024b07c9ad000a6ceee0002a080199305018480ba316f9800180808927007a88805c761350008a17548400be7cc1a0000c07d328001a123e8c0046080b2bd003f48800c0811255003090806201becc008e555db00024084aebd000048802a231b9400020800eb100fbf080480800c0701aa2080042d32b800180803be3004cc8801402d20000a208030d10009f4808a08016c300d838819c08053450032d08018080a1ed002f40816e3e78f4009e2f36c804d87f7bf800300ae2b8003c0800139080015d0243610014081023b001f188028080002b08001eb0eb3990018080062301882880624fb2540030080014b00f6f4801c0e91fc00c8080766f00bc448040,
  0x1c6d402a24157900016021ad400300802a55012ccc802c0800ae54bc9ec80ba0804465002a68802404d4b0003c080109323399880580800653039d0881864589ac023c03ade4003c0800bdd0017b48096080293f00a8a080284b9e10000e019d54002e03bd48001e11000400301696ec0014585ae40076080d177000d98808c64c6700030351ad0005208001f3111ad482e80800cb331d0dc800e08069d3013ea0807e0c373400540bc31f90000048016080008308002c50384f1001e080187721b22c808c1fef14000c2c16c4004e872ff80216080107b01972c810808045a301148c80de036650009628de1c007608000fb02c838802a173a54004e0826533000228801e08000c708001611e714d007201a4d8004e08526fd00003c80e008017f3001894803a1ce7c800440800ffb1114308082080013d080025700f7bd01400932e390000148082086ad80090,
  0x2160b804260806ca100225480b23c199800240893d000180803259019d408078084c8f5000030802a57ad7c002c08019a9000fc48006179a68002220e17c002c080138b03740c8016037dd0002c03b2e8000a080366b01083c802a01e4b000540493f80012d0e66c001208003a900e6a0803c0801c4b0af668807a0fec8c004c53d3fc019a08024850051e880040804ccd000420801208001010cc54c802a1c8c18000605b2b400200800d2b003d5480be0800af110f860801408000650be078809a080254b03ccfc824c091b3c025408e664000408024c50700d481fa08fbe4f000058804208005d106a3ac8024081a75b00017c803c08055b70062fc809008017ff00c1948022080037718ebe0801e080008915da94806608043c7018a38802c0811a2300088080060804a87000d0c801827067c002e080004341575880480890ad9000048803208001c90172c4803c294ee40214,
  0x7bd44001e080a6b5005328802408003550a8fc08002260fcc002808029a1001e84805a01bc1800440829087000410804e0801d3901b68c803c0ccf9400520801247452ce8801408009430113f0806608008f9097fe480c6082f3a10007588022023b8c00566910180040080001110d1a8805a26d18c001804143c0042080239500bbe0801a32385400940c4044029409d9d3d00000c854c120a7400260816b3b001768802a600f8c003c0456a40042080064100abb88034065d000048080004347b650800e2254040084412b5c00362a84e00040083d249000420800e440c24000a0800a131c35f0802a080058f1e8c7c80145dc674003604d15800160800713008fac80020800ed5001f58800c73b70000760bc6040038080cd3f001ae480180b36240024080359b05543c805201aa180098080010108001e700e489017408f995f00001082c4,
  0x8007730a9ab880de0820ce3000b6480260862893000070804c15adb8002a08730c003208007bb00532080360801aff0019048024021034008a6be70800182c52580030100003b689e588012089668f00004480047add14002a080142f03b988801a02f1ac00160802e7f010908804421bba000b4080011508001bb03bc190018474098004c08002e3012ed080020875d090000d4806a1554a8018c0806a3700270081d00800089086120833a0aa69ef00000c815802068c00820800dbd2b1ef88084080086985abb0805ca782c8006408001fd074fd0805a8c910c003208947bf000058805871d1f800084955f8006008001f306bcf88042083734001e08292e5000118803c08046cf0024e0800a080007108000e3b7cec50026187880000ab78c04007a080028308002e7006fb901eca854a00390149780007c418d2801a008270bb000ce8801c080011b066c9080266cc17c0040,
  0x800d1337384880ae0838e3d0002ac80b608005570d9a30822e0e2684005208028df006bd080d47c6df8003a08009a90024cc804e06d63803d4080bf8900a250803c028678004c0800059030f0080121bddc4001208002410611e880c245c574001e059b18001e081772b00137c80760806d3f0017d0802a0806ac005a2ca9a800b008022750032788040c4fe4800269531f4004e0801b2f000a0080e808005170bb3b083a2080050900471c82ae0812175000a30812c08003c701a308800498c430000c03d5d80030080b9890044288026889a14007812445400640802cad00102c805c08000b508001751257f5000602a5900010174cf0003275412c00300590140084080008b4185ec80220242400002080ece70059ec8040086418f0000cc80600800fb301d9348090080013703614480a408111bf00020c850e091998008a08017f300c33c80ea32fd30006c,
  0x85631d0002ac82d02af504044c0826f21000254801608066010006f0801ab3bb7c0046080134f20e950803c08493f70001688018b534280008982bb8004e0804c5501133c801c081133300152480140829f170002b4800a033fd8000e08005fb54a15c80240907ab300001c801e2cd998005208007c3059b8c80a8086c41b00005481283aa654001209cd00007eb63aec00520801307265f2080140800c893379a880040803d75000bd080500802077002ff0801e2694ec006a02e680002608037d500cc94802e12976800181e2268017c03851000b406f2780090063598038a08006237b0e548060033a1c00040802fc301191c800c08000e308002cf0644c50098080e8e500311c80060803f3700443880ac0801df50a15e080a80801021578490801e080268f038424800c085c35700012c8048080029308004a9006bc50012080143b001ba8803208005ab15c3f48046080e17f00115880780801ba70347888018,
  0x80900d003150803605ec44007a080c8f9000d708004080010fa153c880b4080a1c30064e080242e5a680026080017b08001df04885500100815c73000d2c808c08070ff00022c80e238000034c4eb080200800c250b2550800a8268e40062281ab800a008003d10800443004309013a1ae0c4044a78d2b00042081c675000094802e08018d70012f0809c77ab28000c0801d9f01530080200644c0002808010390010b0803c029e3800380800eb108cf788004cb83800026c24d4c00a8084d3d50000dc8058080004908000f112dddd00c808007cd019da480660ef998000c087865b0000408028a436d0002a0198e4001208017bf05e368801e080661d00d6d4800cae89c4008a080009d6cb5508012080022d04df1c80b4080089f207f9c80800250ac005e377da80044a3e1c002340800a6300e5788006080011903037c801610001010263a0803c08007371961b8802a09bfaaf00000c801a0800bcf0035208016,
  0x87de1b0000d8805027d6580228a57eb8001c07ad30000611fd0c004a080052f002bd0808e0805f6502808c80185504dc0060285a14001e6b8668008c080023904fb50800a08017b9011274806605a7b000740586480010080029528be88800804d4980010081eb80018028b48008408046d30013e0805a08013f31884e480920805ae50031d8808a08174f70008a4801008003350362c48012088c5db000030800623a2ac001e0800233009648806608002bd43f56c81860fc7b0019809c4200006080647500390c802631e3f800060df07c0006080024106be308060abe4100160061d10003817b7000280080101f1a1600813219ec3c000808051a100979c80880d57ec002c0802af100061c802408000d3080017508ca0500240817ba300019c800a88638000d26c641400fe288ee00106378e940044080f4990041a4802e,
  0x803f41000d388014080079d169a80802408018c1001108800c0b07e000120800a6304b35c800a230988000808174ef0000b8806408008bf001ad080d408000f108002f9061239003008011830712a8805408f656f00002080240802a1d022b68801e01c8640064080085d00cbf4802c08124ab00058480b20800d2d0ec568801e471a4400a808043eb00620482b408001f30a265c803c0804eb50003d48004449d0c001a020350005eb2788c0090080074b1fd8d48446080015100c308800a080039700c7d4806c08633e50000b4802c4abbac002e188418001838bbd8002c36ec60005a01ae3400400f069c00020857dd900005880180f195800063c07b4004c193aac00f0080279b0cd794801e084ad47000348802a04218c003e49c238001c080048b0d8ed08066197de4030208001eb4343e0815020c38000120802285019e34802e0800223b83b0080140803cb5002f688040,
  0xefdac00100804c2102c5a4802608004550123208010081a147000180803808071690002f080a608073df0003fc803c08008c3d52d0c80da0898f9500003880280801a050fe3888054960ae0000c36ab18005a0833a7300087c82ac86196c0096805dd0003c080082744a1c880ea0800af100b67c80803ec6b400de080796700021881e63a6c9c01ae080006b061c20800c08000e9088608806e338ccc0004029cdc000e0807ded00e7e8801864919800484e8678004608048a1020964810e97a7600044083c34f0003f8808a08007f70d5b9c8034080085f029eec803044451c000e23eb200046080c707001a64800811b3b400840aee44003a0800f310dd17881880800b150085588112469e3c003e080026500f898806c3cda8000c408002b301bc4880a80801ce10029588050080102b2edde880340a026003000800c6d013c20803808f0589000010802202931c00a2,
  0x8344350001f88146226dd402280816a950013fc8102080075125a198802a083c4030001b4800a2a7800004e08fcbff00003c8012085736d0000c0803c0807e35001458801a080846100070480460d213800080800acf05c94880160850095000054803608004c700e5208006080020901956c8044085163700002c803c0823e9900014c802e56e7e80020080093500ca5880280800bc3179148801408068ff000dc0804008019b51107c0805a08285d30008c4813203f40801e808f494500003883c674d47c00280800d2b7b5b44800801fb5c002808049e100f5f480420802c09005dd8803e02399c009010a114016e080002908000a316b161001608020ef00228c80246783b4001e08004cf002f708020080538f0005f0805e02a57c00780800cc706288c800e02c918004c080005902cc10800e080279d00529c80e80344f40030080e7fb00113480600801d53006fe480360676f80090082d4b7000108803c081b8cb000240801a,
  0x800a7504632c803013a364002008001075daae4801008015410021848008081239d00287c800c67acb4009a023bc8008a1a51dc0012080006108000e90792c1003222c6940096065f90006657462400fa08006a1052230816e71c16c01560804423001f688008096368004261d1dc01140b3a7401ba089145f0000a882b2080026b08444480060808411001968801401a7a00060083dffd0000e0804208000c101776480400802e7908bee4800622be1000bc08007e111abc8802a028744000a0802cb7001d10804408138470019b88022080183b02a6548020083e71300005c800a0823dcb0008d0804418302800341bf5a00026723c040006031e5802e8056488002a08028d500d9c4800608008410701488022080505302ed7c801a116020004008001c908d5a080083ff53000602aa57000340800ac1030a98817408026c3002f40806208087a1002b34809a,
  0x2b56b80124080003b05ebf080180800071080011b4d45a1009e08012b300a2dc80820801bc500d8608042080065b1636bc800e080026504a440800608004a30032bc8084080c4eb0010cc80280800eb100be14805c335f0c011805187c005c087c72900002c807e08000b50a2440804609e46c004408000df080033d026a950082034368008c080156b05d37082f808002bdc4a2e0801406a02800101724b800080808db50041388106080368b005b1480380802a25000eec801608002e759d96080080802ba5023ff0801e03fdcc0004022ddc0030082941100093c80260812f91001d6080b8080017b0c90f0804208005cf004a4c802ca89fac0010081352f003ffc80e60803bb90003e882e205e2ec031003486c004208024af000900805408250e7000228801e08006fd0173c4801417b8f4011e0907bcf00001880540e5ad00002080e56d00112c80302208dc0096081b89300068081b43419e800020c0d3c0040,
  0x1925b800381e569803247a12b0001c08014992dfbb88030080040f0311b880720802327015fb4804e0800d03024e28808c080c81d0010408054147db8001c75c8a0000c0485e800080800e271442788064049290008a07407c000e98a140001c08003b307b8e8801e085f2c00140e8a3c001e0801b4f00ba2880600800761004eb882220807e7d00667481e0082674900027480581387bc0006080055d008118802a080051b01638c801e08003fb00e2688012080020ba6014c8048081111700065480360800281036288801a0801c4b01a98c8040b83ca400e408402400de0803eef003600819808001072dc4b080140be8c8004c08006490a73d0809208611a100005c804c080009702dc6c80da081afe3000220802a080b2a90005b4802a080349103da38806ca3c5a000aec1c9cc008808001511f3074811a08006f73895808048080002f080025f088a71010865742001a608ed3c013e,
  0x80021d680a88802214b674003808006170beec480de11cd88001201a3ec005e080028d1bf3d8801808009050209e8800204525400360803d37002588805401c63000060800047046bac806c02520400a60801c730723c0800c658128011c08008bf024b9080360822799000274822007dd3c0030080006b06ad4c801e08072f5002d7880f0080003b080017b0441d901582c0398001c080006b0bc2e080aa0805579004ad480121d4f980094bdf6c0000c08012cd01fe78805c3098900024083d53d0002d88046159d2c02e8044f0400c8080049d0838fc80580b41a400120834df90000a88002080f9610040c4805e07fb7800382ecb880036912b24008208001af0800445011989005a02dccc0014277d2c003008003b902aa3c8016755d6000624436140070089298100009c816e0808a41002760806e0d8e1401200803805006bcc80f608150fd0012288058,
  0x88b1170000548072080031d2e6608802c0800335006e80803a084dee100003c803008021b5011f6480560800259034f008076084afcb0000e480ec080092308890486640801d6301263c804e080021d182e98803008044d703a3688002025f4c004c080232900242480060802e0d001ad08036080078d604914802a2d177000bc0801795074ff880183d95680028ae87780050c7ae18004e080011b0800185039a1d005a08f1f97000028803466f540000c08008f91bc2588036090f81d000024808c3b836c0018800e0c002a1de1e00030082941f0002c080760801e6d012444804a799e4000222a4944018055cd3400bc080157f129d64801642f2b800f0080003b0f4bd8800c08011a1002fa08032080ede3000a7c806007bb9c003a026dd804c85075e8015c080152917ac00802605ea4400180348ec005208007d30f0060802608d54ff00004c803c08005b3206c248030026e6c005a,
  0x802a8b034150803611c33c0046080122b013728800208006f12ba96c82b013e74400a419ca540142087fba9000048810a0e84a4037c6d9ecc004805be54002c080fe2f0001b480360801b250060088066265d9c003a08040a902ae58803803ec68007813d3a800280801697001968800608001616b5b548024080692f006b94806e0801f39001838808e79479c0012598008000c080015d016b90802004ddb000400800be9004530813a029bcc05ee070e4000c0161cc000a0080049d04ff808008156e9000160800d87016b3c8020040f1c0088080026b43218c80020353f00010080019914ef508084080a6df000258803c0800095080017506b0d1000c0808209008b08803c2cd540001e080094911406c80260800f53003c28803c08029e900c440810608006cd00bea480800843645000064800c08001a50ecf0c800608081df005a70801608133910004ec803c269f1c0018,
  0x677770003466277800320802795008d648004027b34002a0800da3009df8804e08053fb000d8c800c0819df90014dc80120818c2b000270800c0802c0f06286880180842f3d0000a880602fa648001e08124870001a4800e12c970042a08008e9003f0c801e0800dcd00a320808c080051511d7a8801c080074f0071d0805ac7e3fc00fe0809e6f0003e081b609caf400120864b41000170802e3b333400120370b0003008001610c7830802010bd1000240800fa300393880fa081dae30002dc802008035dd05bf7c819205fcf0006a080360700789c807208008e101279880480804ecd02254880068c74a4002a09e8a7d00001880920d0fcc004c08004ff496af481d4080008308000972a410501c20597000120080121d165e4080205baa80002e44d9e4006e0fe13800360c07cc006c08005cf006194809a081373500099080a808008590c3480801a2d4124001016dbec006e,
  0x8090730014f080905dc83000dc082932700010880a407c69001a8132120008a9f73740018391704003c382af40008a7e04c002a7e0ec000062298040022080022d8c4b70809e16639404b008375fd00079c80e40802d49000604800a0800337017d18808c0800653017020806c08018e5008c688004080006b062b80805a039e94002401f794003c029d0c000c081f9f90015cc80080802c1700331c802208e5681000060800c080092f00cd9880067c8fe4005c0800c1100130480301e46b4006c080021d00eda4804c082270500075c809608011d104d7a8809c080043f9e6b50801285806c002a0806b5900052880a408018490e5f3081085de0c001080286d0043e067c5401fe080250101f4d8801e08b687f00001c800a0804b430003a8802008000a3080015d02078900a80800ed15456688006787754002e05433000120f237c0006256bc000f8,
  0x801a2101a58080e4080156504fe4880680eb79800220806ca100255c80d80800257006d1480787e2f0400360254e800204fcce8001c08001150146a0800608008211dff6480060803c5b000d98800c049dd0006c6f2d1800300808365003168803e86d22403240805db900488c800402c9f40078080078b959484801e08001d3012540800c0802b33006c48806e07c574003c0800fd9008444801608017330258d8806c0801e2b0bd6f0803008002410152d0803629517c0078080159114fd6c800c0802089008eec8036300b70001a080349d00049480400800f6700d68c8024080048104f19480ce346c78013008015bb0031c8825e080021d08002d702583d002053e72c001e01bc20001c0353b8004a0d02ac000a080092b00c900801e08043330012248032094b4710000208004080091d01e8888020176fd8005209b724001e080cb800602bd3b8002a08007eb015dec80aa,
  0x8060f5003bf88006467404002a0a28181000008802e904284004801fdc400aa237c880076080016108003f501de8d00860800b57004cd080be56427c016e02f6b800de04d6ac0068c29314003608049d3026900801e080130d0160cc802e08026ad0271088012238f2c003e080f04300017880900800b1b4002e8800a080143b028e3c800c0814cd1000294805008055e7001cfc800c07eac400780802d6108e5a48046208ae8000c08002ef00e250820c06ee58003c0800871008ea081440800b5100275882040800049cf979083a808034d3010e40802496732800587d8338003c080001713cb9080366cc6b4008a08006f7002c10801405ab1800161ea0d400480801df9095f7c801a0819bfb000ed8801231eb0c000408008410a5144801a24f72800520815aa500120c80661558080080bd73d8000401fe60001803ff3000065d999c0012,
  0x8c8c2d0000348036080001d17f9008022080037163ec7c809c0832d0b0000e48068080021d0151fc80fc1a5c3c00cc1876ac0016105c4800360757a4004e0f50100038080144501da80816c81e0b8000c8d525000540bee78011c026f50017a080e9d700053c8004080244d000714804e08142db0008b8804e080f66100047480680801ba7000ae4800a2368c8005608003a101502c82c40810f3300012480240805411000e2c802805f28c0012103548002408018d902dc6081e05eb1200018082207b0003f08060080094d0c23108048876720001e080223100632480540818a3f0000e48026021eb0004808118210019608028080003b0e9af0804a082e7710002cc805208002c5255cd8804a09f2e4004c0800013080007f1b5095043a2376c800120806113014d3480c60811695000ae88016080088300468c802a7fb4680060dbcb280084080013308001e7013741002a080312d0008c48002,
  0x8002dd01936883de19f86c0120080041b032724825e02b8f000180867c0002a080011b052c2c809c0800f5300d854804408021c700ec9c806a092468d0000488024080006b02bc508020596c500048080c3e30013c080060269bc000a08001f30655e0800808002ef04f45080483482800054080beb50005488024080b5fd000190801808003f10468e0803c8bd2e8004208007cf0a38048016081271300088880020804fcf008dec807206337001120800c310629ac81ac01c91c01921cd05001e604628c0010080023915b2d481083722340006024f7800080804c0f000448806607723c00180738f40060261bd4000a08009a92341f880421884cc003201fae0000a08027b900074480782d47040048080316100a61480326398a800ca038814006c080034771dbc480120804bf7002328807808005ab002f5880a8085a51b00004880420800f170049a48014,
  0x12dd6800480c12c8000c081794d000f808190080051523c8e08024080045500aab8802456ceb0000828dbc0011808005ad01dc7080500801a69001bb0803403b3b802ca0847f8900006c8042080061700435080b02d6950003c1fa9c8002a07bc74000c090fa4001c6bb65c0030a72d1c00a2028d10006205dc8c003003bbe40010084f41d000144806c073ac4004895aa8c0180361efc0032080024100934080ae09ee8401920803b81022b4083240967780234080025905bed0802808000590473408006078204007e080010f0885d880861fabdc00060bd3a0003c080025f5e5368804c0197d000327e59b4001814987c0006480cb0001c04a958000e0edd2400100893ee10000548048080062b02871c8066080103900282080783104d0000c0800fa3049d28806008000471176788018,
  0x800fa101695c80740841d050002e48288c3bdbc002208346030003d884e80801e2b054ba881cc080a7d100b01080020e57cc0004080181d1a7a74804e046a880062080fc37000f1480180bf6995000004801c0814c11001a4c806e0e1ee000160801d89059e14803608008f50652688014080093518bf20800a02229c0014082b0210006bc802a025f300022080f40900054c804e08002cf25d8508008460be00004080017f04e438801e635c6400ce0804f0700604080520802dc700f44480240b541c00500800c318c84ec80d6029598000608015b50047ac802cd374340034080010f2f271c82f44877f400ae0800175017cb880420800101032334808a0807267004da082c0080058f013a20802a08006cd0077fc800410b72c004808161e70005dc804e08016d300d6988014080a5dd0012b080240800ffb0036e88012080037700a90c82a60803eef031178800408028ed0af77080388b970000300813621000220803c,
  0x2933400d8080035f02c4fc801203bb38005c080006108000672d17210070080024b00b4c080380822e730003508088058ec000380800335148430801e0800599009a4c803608412f1000038801008001e70d84c8802625f03400b490bd2c00720800ed100877080a0acc530009212ba64000a5426e80168080015d0212b881be0801a3502e18481860d91e000e204dd3c003676be1000060800d2d0013ec801401da4c00b20ccbe800386bf258005a8a7f7c004e0801c8d007a78821008002a10790b88004080051700579080301f2450000c0aaad8001e08053e90278dc80aa080045d004be88036052e3400160803d370110d0802a0ae9e400262066b0003608001f7017e7c800609bc080052080b8f70001ec80500800d7931da3480420478d0000414bb18005608001bb04d25480102e40940072080074511a07880185d3e88002a,
  0x8003df6460b880180800e75001318815a0817a590000b48032291760002a37520c00a008002410293f4812e141bb0033c084ad610000b8807e050504000c0c3f8c000a080007f080010f01f1d100300803f5901b450801e1874f4007e0800287385a5880740bb85001440269c800400633780018dbee68010e27c4bc00381923bc000408044fb006bdc8078080be930064ec80aa0800097024500810c081ab6f000438802a080035b2bf29c8140162c7402a408000c502748c80cc080009737a9ac803804db4c004808009eb00c22480960805683006c9880120a1d0401680811a1f000bbc8018081c5790000f4801608265cd0005e88030af3ed8003c08000fb08001cf0176a10012080142101a25c803608015c500ba3080c608001150106d4806e08003b308006650055b9001603ab5400380800269056234808a0363880304080481900b6d0815c080238301a2688132dab41c0032080038b028e708082,
  0x80080f0bc8fc80060800e8736da08869c2d5c2001c2149d8c0078028bd4002a563cf8001c0800949016b60801e2ee24c0024023304002a08039e50147a880c208021a1019d74801c0abf3c004408000c50266748004080139118e694800e0807db7006be080240811389000f88800408005c90127b080361bfe4c0048080042d00d88480065e021800300c52f800b41ad84000180d7df0000808026c90019008096080042717a8a4804604fc68003c058890017c72a6780022080068301c11c83f608956802286bb368011a7ccfbc001208007ed77f100800e08013ff001bf480360803b1b00279880063f4d44003008029470025ac800c2ec07c00547b88dc002e0800c770ab87080420acb0c00080254240040080151f005b74801414e2dc006a161ee0009005544000fc0890b80074d72c60003c,
  0x23a7c00d20801b9100a490803a0fe91c0120081565b000564802083c63c006c0801afb00d73c807808167f900067c805e080c253008238800e1d272400280e13cc004a4b30c80094102750001202e5b4005c792b24001e075e68000c16e340002a01cd0c00423b819800400801fb50253388044b3cf60002a08023c90076948004080065b02b3ec8020085fc8d000104802a05369000c00800eb71db5d08118080086904f2c0822a04d27c01e40b5d3401aa17907002de080102127664c801008cb7c5000024807a08000890253008022081ff99000d8c8006080085f01b3f080140198e8000a15732c0050080332f00080c80163460f80024158d60002c052f28001e0800c7700c494801682b8a00032085715500002c80060808819007670800a0801ca303ab9c80262915b0006608001f3080021d00a8ad0016524268007a,
  0x1240640070080017f0c0cb4801413e0c40028080058f0027e4802c15401c028c0801ddb004d1c80a84e093c008481a59c00960800133399a688026080135d00c52480040804bb3000324800c0801505005ae480f808006530058dc807e081a2310003a0802408014cb01aa388022080217313539c803c08badc003e0801aa70f96a08022080077908817c81b868d77c0240080008b6fbd1480dc0800a97022b3c804e10a328008603991c00340815fa10008dc809201e50000a860401000349d2b2800c2080006b1fba8480287bbfac001401e05c0040092e609000024800208016e12c60c880ae083fac700007c8012080035f03b7f88010030108002408026690127208090405b4000322f7a940070080017f03f9e4814c0efddc00482eabfc00d6080163d00163880c01314d804320855e550000848008080359b0047e4803c081a0a7000a0c80340800373014cdc8050,
  0x3a0a9800520b5f5c006e2e81580076024b940026020aa0009a0801517042a8c80da08005170072388022080020900b01c806805dfbc009c0804d9b000784806a08026650723a881261d460c002c08011630122cc802a08001cf00b86080940808ed30007988054041070017ccd8c3800820800a6700b85c80da080c937001d60824647003c00a808010fd0117ec801e01fa180028102f4800440808fd50022d0800a33c924003c0947c400a208001d3424320802041c3e000580b0a900036344d0c003c08024410020ac806e0c94100036080006118f3ac83b8084b05300003c80120800f43001230805a0801d630008c4803608001cd00a770805601a68c000601b8d800a666c114002a08002bd00a098800c0801525001260804408005cf0060c8801008628870000a8801a31d30c00b40801d5d022e64815006f69401ea01ba0800f2,
  0x1f1f7c007808000fb08005d10140f5011608013ff2138d880f008090c10024b8800a091a53300003c804e9fc318003e080011b03500c808a06ba3800c4080377f0291908090080111501da3082940800101013ed881ee4c180c0082057d08003c0800977011970805c08014710474b88012a2e474001c04a2a4003c0800b89007bfc8008080032903346c800c06115c0054a5e6ec005ac21f8000760885027000024804e08054a9000d9880800805e7500044880520809b51000d5c80500d51c400e408019fd00dcf480ca080262900142880cc0801ab9056940802408046c70340f8862608026f50008748040736d94001e080147500ed908050347450002e25a0c400420804f3f001950802a06c564002a0802983053e3880628e288c003a0199b00002c4270c000c080165500b95480a63a8c4800180801c19011da88044081ebf50003d0801608001c115210c800e0e75480048,
  0x8c98450000408012080276b01a10480060806e77010a50802e080021d1f7fdc801a08037a3032c80800c080634100438880580800269080029302014900e439b8b000d80800287253bc084ce02a834006c0800fa1001854802a733218003208008230c0c64804208011fb03f0708046070b0c00a808000d302340c800e0802615001538801e0807dbf003b3c801e03e32000427743ec002acdccd8003c08180ef0009b0801e082467700006480122885500022080040701ab5c80380569d400480819dc9001144804e6aacf00016025b0c00440801b55000d548018080112d0016dc8042d8e6480048126f3800be080017502ad8c82f05e61e40028080f8ab0047dc818e080815900037080120816ed900028c800a080cf6d00058880140800d01009fd080366e21a4001e0800e95068018801e073cb40034080016701e81c8018148014014a0800ab510e8a0801a0801c811c77ac8012046058000a,
  0x800c9d2bbc6880300333e8004008023d508cd188012b43a5c001e08008a51206d8800e0800b3f010534802e080128f03ab608032081f4710000dc804008007090a7ed48018080067f59670c802a6103c8000c0800a3d1a06a081700800949011bc082ca09beb40486054e60006a080250109ce0480b408001df01e3e48002529d600040244f200014083416f0005988094080006504a13080140800e57027f28800a08790c00560826bc1000148801608000c75a1c5c8032098648000c7f3580000a6e5b3c00620802135004da8802808082250007f8801e1bd1f400482871cc00200c5fa4007c938f9400240805eb700d6a48006c02100003212a804004608192130000f0816a0805c3300083c821a0318a8001e0800aa9005b2c8002433418006a0800083289e9c808c020e3401361dcdf0019e08158350030b4801208002413093f0800e022724005a,
  0x8f3cfd000040803a09e8a4000e08008dd0173b08046089444b00006c80e4080546d00513c802008002390c359c80a6313cb00020080732b0084708118080018d009a20802a159144017a5ac43800b601fcdc00240800a630fec2c808208001070b2020804a0c02a57000004802811490c00320212d8003c03a220001808001d35d5350809a080035b020004811008070c300b8b4818608001b70090d0807c0806869001c08801a08152e1000854811e0800097080010f05ed5900c80d617800760801145007f74801e08004c760a890809c080019919bb288060080b98d00034880023949e40012080035b08005290084d1002a080df2b0001e481f60807039000330809c08001b7080020b029749003e6e58a400100812d190017f480360801f850138f0801e080188f00621c8056576a180136080a3a9002574832608003ad00ccd081440689a800de08017b3008df4801e080079f051e508018081264900010080723c27bc009a0800b291187288008,
  0x80446f0305a8800408013f9071dc080140800ac10019e880700887880060209ce80030078978005404c470003008005ab0478b0808a03a2e4002a08009f74f8eb8803c10e690008408f689b000018814607a1c40180046fcc02280bfe719000004801013f344005408000f12720ac801a0800e2f4d7dd080040800335011748809c142530001e0800b650083f480a2080061716ba508164082709b000c2881e0080079d7607f8804808085e1000a7880280811351000438803e08041f3000c2c8028084b157000054802613d350001c08283e50002e880180808fe1000198804e02225400b608032e90025a0802e0581ac0048080183b06f57c8054080a90700081c8036067c200018080010d0ed270809835ec4000725afd7c009a08003d7005c8880fca6b6900018c86280002008002f5047a4080ac096c4a500001880960800481396f9c818e7b8c2000660d33e4014a,
  0x5e050007408094a500bc4880ae1d2cb40120080536300423481c202e9d800826c38f40024080251901bf5480060802813007290801e0803c4f0042848056080101f00219885700800c8300339880300801c13003d188016052c4400240802047005e5c80140804d270005ec802808022210030548032605b2800160800e3b00d5fc803c2048c4001e08121b7001428800e72bd0400420456280022081baaf00009c8054080862f00027c8014080394101f244802e08001150179b8800e08cdd7b00004c801608009e308cfa08048080064701b750801ea37574008a0933000048080028d01e99081a00965dab0000108384080b28100050882dc37d890000a0f9e34001e063f6000540801bf70167b880121bf5ac0006496fc800060800b110fc8f48036029f7000360361ec003801d12c003608000ef889f18800c0804bb30030108012080149900311c803c080159b0021dc8006,
  0x21ebf80024080032908003cb0055b10006080199302ee3c80021f6d60001608da5c001e08005170d2eb880080832c6300017880580451c8001260c93c002c08003d1009c8c8028797acc006e418690003c19d758012a0800aed01296c81380801f5100bab481a40800db707cbfc81520803c29030818812a080bfdd00795c80367949b800aa08046c70043248058023dfc003208002e332d98080cc027208001e0800d1f001474801008002870c9234806e08031db001c708046080c9190049d480b6080ebb1003d78803c09d040001e0801f91001c9c80280818dc0060178a6400200cd94c004608045d9000ac8805c0a5670003aa0e36c00020803a13007748804202bb04001e08001cf032cd8802e0662dc006c0a4eb2500000c802a080333503e310804a080445304274c8024080018d08003f1015605002e0f6c48005408000e308001250233d1002c082c635000538808208e6440042,
  0x801a870434e0809a02985c01340800745006184806c0806e930005b4800a0801073001608800c095a0000300943e0002639b344001808183d90001848012080004308007e105a5010118080089f078a5086d808002ab7948e0803e080f2a70000f4800608019c700ea38802a0800a6127fb548010032ea4007208002cf008f40802008010af037d00804c080b875009768800e08021b503ba5c801e0801ec50033508006074a2c0064055f8c00080923a6900002c8016048300001408016eb002a0880700818ba7000108801403cb50001209225db000014801608254f5000d808038080100f339bf080f6080587300cd94802408004931da86c809008088510039ac800a080947b00e9888012b46f0c008a080082703ec10820c0800c91595ce881080633c80150026338010814964801e0cde298021c080010d1525a08060080035b006ca0801c06ead8006008bf080048388218001e08004cf64ac948012,
  0x8509a5000354802008011c3140884805208007bb014580803c08045af01a238803018000131e92b880d411000001f0192660006808399dd000590807e08010b11e49c48048080160723ca1c831608004c1055cf8800c0800b5704d2808078080696b004530801408cf49700005880467c521c00440f4d440022080023351b73080320803eef02ceb480100b7cb400b40801a210350348020405734004e0956c80066080023900e584800cafc844001c1d7dd4007e08003f1008730803808004930040c081846d9158007e087daad000024805c141d9c0078019c6c008208000ad0eaab084640f509800dc0893100024080042d03847880080f87b80006080409103269c80580801ebb0583448030080cdd300210c800c9dab14000c01bcb40114080bd67006504809e08061cd0007e88024c251c0004c08052a5000bb8802c16a9f0006c0485680034080e37d0007508038,
  0x9bc0d1000010802e1f4e2c014a08006f70063c080c201eddc003c18a50401000281640008080efe9000134801208028db000eb0802206e9ac00800615ac00be5d34b000bc0820485001018803a0815b0b001944802a080035900b130801e02c484004a31334000ba108d1c0054046aec009a0ed09000b00196f00130080009508001df1b1dd100d40801c191282e8802a08110830001b4802403874c005a08039a1005c78801e0802141000ae48016033db00078080017b040920805463e358009e55867c003029f554003a08201fd00082880a208066730007bc80c6080001f26d43882a202b4cc00d0222a2c00d4a2ddec00340800ddb002b8c801a0801f0f039e908102080350901f1ec8024080545f01420c802208001995ed0a0800c08015f705a708803008011a50010f88032080006db80d548048080e0b7000104813e27d98800b408017b31f50d08136,
  0x8016f9000b0080160803ae102094c80080812ea700016c80707c4d3c008a448cb0007408020ed006ae880527bbed401940800cf7015f74816c08007bb0030cc80602630c401aa0800c2f004bf083d2080e6b70040a4801e210030000209bf3c005a080029301808880120805aa100190c8018077ddc001e082895d0007d88028092da15000018801409ad7ff0000108028080011b01b3c08042080035902fafc80aa080013d059d88800c02adf0006408000b508003f502b819003008005030800515006049002ab2f854000e080724300023880ea080099b002434817808014a103558c80140c341c004e2dcdd0005a08006f10a07fc8048258dc40058080399b0730ec803e0800c5f009040820e4fb5dc00a408013d92be0a4822e08005c9043c008148080006708001513146110048277e60001e0801229035dfc8006080b52d00a128808408069b3001b308090058ef0001a1be02c005a11c3a8001c080013708007eb00fcf10050,
  0x8010730032f480860439f000340814545000438803c080089bce211080f83389e0015a0801945064f7480e661d56000040ee7e8007a31f66400120800dd5095e00802e080026b031adc806832f9d400400802f7500c0cc802616c5880004019800000e01f59400360800265009328806402ca900050080e609000130806c080015b00bab8808e2c19cc015c046c44006608005270d372880440803d3f003f70852808023ad044840803a08045f502154c800c3940a4006c08011e700a464800208006d3017bd880520848a3300005480980855ef700003480060800b2d1ff2e8801805a15800540423a0004208a137b00007480a00850da300006c803c34e03c001808105490000e4800c046dac000e080004908001f73c2f0100420801bbf004de480ee235ce0002a16f47c0084080016102bf7480964a41680024080067f014490800c08001fd837408801808021d70334f88044,
  0x65eba80042080820700120c802a0807f4b015d20806c0838b19000078809e080009703d6f480c4080008308000fb08c7fd02d6d79088000c080016108001bb021601003008004cf02e0e08026080041b016c0c806a080422f008b80801a06f5a400160800d69008be08060080011b07dee080b0080026b016a00804e0802aeb0006c4804608091f100028880200805e8b014ff88072571694000c0806899008854822608000e94fbe1080684aac8002520a637c000a080018d080026506b959000208003d1058e1c80cc02956c0096080038b00fd0083a60800b8910f3a48036b21508000656345400062e68900060080b6ed0022b0805c08026c302d5a8800a0800cb9195804802001e52400101396ec000c047c9400265c102000180802f4b0013f080464347b400f8080b7130087ec815408085a901425c80c80b330c002e0801e2f1192e0804808015cd003570802a080099b012e04803e08a009d0000408208080164f010290805a,
  0xb9aec001e080501b00c2c880b4083c2470002508060080492b000a1080120716b4003a269058000808004d50220e8803408011f50010e0807202ea1c00120806f850030d8801208760c300003c805a08018f50657c080d40840cc90003b8802a08013bb01873c83d0ac1dcc0012131d00006008121b1000240804e04d34c00742118a4011a080013702db6881f205b394000408083dd00503480020803623000bf8801010000254b4d5880548dac50003cd965a800443724100016080025912a64480300c9ffc000c080055da89f24805408a6c8d000054804a038170001008f001d0000308018085bde900006081465df014002a080974300104080d2b0101c007c08009890018cc807848beec000ed03c880046080ea6d00084c800ca5b52c005a08065b9005dc0803c08012b50639488018080162500c1f8806c080002f0800359057241001a0e3fec0064a653e40006,
  0x3437e4001226e8b800040ea8a0000c081779d001638800e4cd834001008002ab039024800e1381d0002208286af000114804806780c0006081246d0000f0805008028bb077dd0818a42d29c01c2080325d006a988086080e9a1003704805a5c93c8000a0a8eac002008007eb0c69bc80180432f4004608530870000d88630080214f02989880020800617bf77b4800c0cd4cc004ca9eb1c000205d6b00028052260000e0808e25000e6c800a0272d0001a0227a4001c0b1edc001a08e45d50000108018045260007008000c5080033d033901002c80f828001202485c00482f8d3c00040e0ab400247d5f5c003001be340050081c9af00128c80f6661cd800de07e98c01a808028d50009fc800e080059304e83080400318f00008037f0002760810f5b001504821a080205f0064e0803c0809ab70015a880aa,
  0x90e410001c080004304210880020805b9700f86c801e3fe5e800120801d9506e9ec806c09451c00660806b570153b0808e0800d8503b79c80269d6ef800ee4e8dfc003808020b10bca44806008d0b8b00008c80e4028e7c00ea4505c00052093179b000024800e01e580011a01df9c04d2021738006008000974d5a58805a08008ef004a4c800806f7cc00040d0bb4001a0805dd70006f8802808000a313d2c8801e64fb24000e08301910002c080820800dc930e43c806e08f8f53000020801009aa400074af479800900802e2d000d588028080af13001758807e1d2ac4000e23a770007225de04012a080416b00160881e2080029302bd8484660902a0f0000488020081278b001ec880466f74940026080017b00bb1080c4038e080026030bd40016aa05b0004e035ea400060801bd90be1e8802008fdb8000403c600001a,
  0x6dd1cc001a03b8a0004c39e478002647fa6400460800a9f001cb0803e06bf6c003602cae8000a080017502d9fc804208746410000f08032020fe4001608115d90010208044080cca7004c18801c08001cf15cd20805c08091c1000b68809a080100f0c36e4819804eb7c01e808bf9c9000014805a080028d57df00808a08004a304b41c80043fbd9c002632dd180064080006b0537f0800c080550d0026b880145a9950002e0878f40072062c70005c0807e470026f8802402a850006601b3f4005a0801ec10dc21081c20b998d50000048172a112580114025140002a080003d10f374800e08000a7a644d0802e08002f902c40c843208014cb001110815c23f8f80044081cbf7001450804e082dc110002a48010100004f1b17c4800e0200d8004616cddc00500802a6d0979c480040807a59003b0480bc04abb40046080059f046140802a0823ec30002ac806e,
  0x802e85016ae880189f65b8002c0320e00010030900006ea0e0f4001e03acd800482663a8000c08074e7006740801c081c26500034880a8080431f00145880181bed1800020804a390011cc806014bedc02aa0802f7d0050d083ea08065a50141e481b8080152907a5f480040815dbd000bdc809c08003f50081e480449b65dc004e767c080046080246b00542480321200e8002246680c000ed4e808001e080696b0073948004080141b084ec48002651d1000f408006cd0b9b98801a097204003608422f9000038802a1260c400341a75c40012c87378005a0864a750000b48068be705c0144080ae61007ccc83c49d92cc030208007450062f080c6066c7400120800ffb0bc0808070025da000320801fbb02aecc801e578000000c08002c502ebb880246f9fe0000c08003050913e88022080099b3fbae48012080228700a5608006,
  0x80149f004cac8042080091d02cfc8801002110800e027bdc80036375be4001601aa000006080011b0d500c801e0800f5b038bf8806802378800060804f25009fc4802a03d2b80024080ea2f0005c0800607d3cc000618c1a8000a0a1a54001208b050000e0800ac10605fc809478d6ec002c85ebbc009a0800b23a7eaa0801a08016090013e480544a2e4c001e08019b11c9d188010023ce8001aaaf62c007208119a70005b08172080c173005814806e08031190052f080540813f2b001b988024047f20002e2c3b5c00dad36d30055c06a428005405e5f000121a7eac009e080127311b9d08054086e53d000098801c0800115452eb080080800f67000e6080280800c610011d080840802ba3000a088044080012508001cf021e81006c080041b1565788024134ea00028080bce10027908012167f64002608748b10000a0805408f344f0000588028,
  0x80027706b878800a08011c50472d480120802513024030807e0800883004494801a08005930051e0803609298b300003480b21171b000200803a31002930801c6f4d58002608063c100b75c800a22a268002c0803dc9036260801008000df03a200801808060730047d080ba0e5e0c02c092a4fc04d4080002f0922fc803c1223d4000a080031dd53e2880504cc8b8001208034450005cc80e20804847000420801808000e50550b0804a08001c9007edc80164f6770000615b2740062662320000a02214c000e08009a3237cd0802e0800aab00450c800e08000ef0708e8803408201950002708062083df730001b48060aaeda4002e04a910001208003fd257afc8024170e7400aa080b053000770804c080dc9f00064880540805035001fb080b60801871000b2c80341243bc002a0fb7a800423af7dc00780816e170003848030080602300282c810e057d38058e08005e70af9ec8020,
  0x13713c000808052430099a4804e880040001c05a858000608002f90693b4801808036e3001cec802c019dcc001e0b3f480034080001f3bda50806e080472f033cf48010080046909441c808c0800af102c9fc801c096b6df00000c800208000e3049c00801e0bc6240036086eaa900009885080846fb100004883f808215c90004788046084579d0000cc809009066c001a465278000c080064702d820801e079c8400580802acd005bd4801a7dddc0000a080a52b00d2848012035118002407ac4000143fd4f8002e0805bc90068dc805a0800509070158803c08000bf08005e7038371006c08000470489d88020c66b680012053ef4006003281c004603241804d00749c802160b99fc007c0ecc04000e0898845000058803408002230915c08006083b7f50000b4807a08013df003c40802a0802ea302438c8028138114008a087da3d000048803c40d0700044,
  0x23d0d8001e90be4400060821455000ba0800608005fb007e9c801e6699d8001a5f7724000a080313907aa30808a16599c00e0b9ef0c01c20800b2900fbc882d667cc7c001e680ef000360312340066080570101a91881981d420800062286a4018a08001f7011fb8803e085396300007c809a080004f1edf6880320c8419b00000480100806887003b6480060800e871eb0b8804e0826b3f00078c804210d6b800120af67400140806d0f0039d4800a0800fa1271f388066080281f0035f480ae08003731aef20801e08020b1002ba4802a068970002c08001bb00dca88054080094d3656908034850f9801a6080c3b500013480ac080b4350001d48008accf94002e080c433004f9880560800397020e0c808808005f32d0564808c3375ac005243e7e001520858a402aa17d0d801dc08002ef00535080060d4a0400b201c4400024080cc410006788006,
  0x24bec01506d781c001e111968001008000bf080012503ff490048446b98002a080024b0450e4801a1e9fb0000c7bd4980012083c101000064800a08001cdade800808006710000102dfde00006141cfc007208006c505fd30828a08000df12cca48220827e5c00720ddad8005a080510700833480bc0856575000104808203bcb8006e6e66e400dc080063d0435e480360800fa75dc3d880247a0940000e0319640082080085f0f9ae080240804a6b00acf8805c1b3d60001208793f700006480120801a05000c98804c308940006e928c4c0054d6c2dc003c08175d5000a9c80dc0801a2300cdec81dc2a4d84023a02f7a0002e08027af002a6c815808d303300002c81960809883001248806805667800120800f67002c84806c080081501654480d2080011b019258800a1de6ec003e164c78001c0807a5f009ab0806e080170913982c8016,
  0x8065a100b85880180a7ba80016080214904152c8132082ed27000258800c0807e01000390807a1dee04001e0801a2101b040800602551c001208042830525708004080006129e128807a1b46240040087807100017480720800db7055890800c5cfda800ce04f8940018085779100004c804609e940004e64d3ac012e0800a49010c5880cc0801247075590809a3bfcdc00ec08562450000a4818a8a5130020608022bd0acb3480b2080074f53cee08098080c88f000f508004080392f000fd880500809b9300026880365c0ee40036080618701d95080960800185016f0c801c31752c003c080336b05e1dc8008080143b001b1480f408053f502cb448014a5bcb4001c0581c40036080001d09cc3080066ed084031a0812f5b0002f0801812b8a002b60800607002d8480328b2a10003438bc98000e722cbc001808036f700083c801632c07001e608017b300e2a48080,
  0x14e9680014080031300cc4080a208060cd000d84800c08009eb004ba4804252d9200022080170f002c1c803c2a774c0062080013917a520804e0e869c0018080015b1bcee4801e7e57380070156048015c06c9c00012080065502ed4c81e2080046302d868801208013df003a84802a08007c3b55e20800a08003770146ac805a08006fd8303e880d40a1d69100001082bc080c2ff0003d8832008000a707c7088012387bd400060894867000098801608016af0014dc8012080049d023a488108065a48005c08005091acdb0804e0815b77000284801038b584002cb49c64006083a31c001e0803eef00f9a080100803e05046bc080140393b800461e91a4003c048cb4001a193de0001208008db02f4dc80480800827001fcc80547b40c4023e081231f0002b880a2080011b0c876c82a62b1898028208930e500003c807a0310000030080047fa30a208030d76740003c,
  0x802a650006b4803208104ad00254080161bc9fc000e080095550af88804e080074502761c8042082b38008208004435e4e748036080083f006dc880020309c4004c084e7c0026084cce500008080480800d5500c350802a07d27c003a2ff6e80018c6b898008a243e64007e082688d000738817c020ef00042025f3402ec0808d010098f48236057a28011a0800455010004811ac202c00010080bee7001020804a029dd4004e092270003408007f70d7c28800208018d904fb04804c080badd001464805003b18c000cd8f214001e03ec48003a080c455000bf4800e080102100f1a8801007e108003014cdd8004208024c502eadc801808000c708002e3065de5016208018d70083108098053b4001a4323ee80118080c51d0002e881da098fc1f00000c80481fc8cc00c616f18802d0080013d00e8c8803608119e9000204803e080564d000c708004,
  0x800199020b64800a0804799009e108044080016701358880582b3d5800d865da0803bc08040eb004c908354024fe8006008035dd0072e880420cdd341000004802e08001af0642a880180803aa9000ee8804e080004308000b31a80a5003e082abff0003e080cc659458008406e0000034472008000c8da080001879f4100006080ae4d0003e4801a08003f149c4b0803008100490003b080280284a0002ab9526c002601c1c000040800355015f78802608001bb5f797c801cac2cb401b83c63f4038808003c77e5d848062944350007c080393d00046880781a2c3800ce7b346400fa384e88003e0806673001834802a03a5b80024080019191b0e080520805fcf0246fc806e8a93e0001e08018770028c4801c0804bdd001194800c0e9b440030080011501386c80f80d1d3400480801a170ddb9480580af704057008249e90003fc806208026350279a080be,
  0xa196c006604a800001c08002a50800469007f69000c0800a6700387080800801ac9014fb080520c08c4004a08004a90426b880243339d0021c080c5a7000ec8810001a8380062233f6c007e5fc10801e4080013d0227d0822808598870001e0801403824800040800259d124708024bd7428000208001d30800293057c95001e08010f31f16a880a60801e9500222c803c080ae6700093c80360800083042588806008000fbb7cfd88248080163d0111b8803c080109300187080e40801b410287a880160816c39000c248012256818002608035a1005b1c80a0080050b062bbc80741d380401440e0be403a2b08e38006a08098b1000174808a08004d5016d108062082711f000064804e021370000a2e2e040036251370000208018d7002c84800a08070a5001878805008018c10019588094080094d03d710800218c4f400100800c5b001d4c800c0806fb500066c80980804bad005224802e08002d7080032901d6290002,
  0x80187104d7d88008080098f69dfd8800a01e68400180800fb50099cc8024094d45700000c803c0801499253bb4800e082bd7500018880460800a57197a24808a3aae08009e080040900ff44808e080007108000a3d71f9100781011c0000e080215900d8bc803665f7880016087b70700003c802612574000880801237002bb08074359b480054080648d0010a08046082481b000444803802ecac006408007d301d22c801e080020b01f0e080260800b939149148046080443b000738805043a8e8002ed07544004a08012df0029088052026afc0044080c623000a9c814e080314b016590809e08320b30001f4835a080279d007c0082340805387000db8800a2349e4002414da4400360eacf0002a07bdbc002405b0a4005401d03400c2038458004802b4f80036084d72b0000ac800a080052906faf880a80800e3555fb488014136e80001647fc7c000608004bd07aaa8803e,
  0x8069c10008bc80160325c80054924de00012080112d000cfc802008001cf03f35c803608006650211f0802899e04000020802e390181b4802808001a30168b4815c037c2c00e6045e18020201c68c00c8083028d0005a480a00a244403ea0804b1f001740800809617000460806da500cf0c8042080951700e76080021e6784001608050770252f08012080016103438c800e080013d02437080460800a93055f5c8014081251d000544801e080018504a8408024080119b000f2880484ec428001e69f30400241110dc00040801bbf0237fc800c1912bc000664930800261ee29c00060809e230085a0807c0802a9d091068802c1602d00178081854d000f60816a08015c5000d34806c549e140078d1290c01260801223010438812c17e1e0035408030d10042c8808208007c300323480960800949002f28803008001eb00d7b8802a03045c0072021f90000c,
  0x594d20000c148098002c08004631b3f10807605e9bc00da080004f16c5b0805207f71c00205419dc00ea087cb8010005abe80512213de40030033bbc0022317d30001e3814ec00560801145005cf8803a3f372c003608008e104a868803e08901ab00002c804c030da4003004026c0024080130d0d1274800e5ab6b0005a0805d3101ebbc805e0809917001f80806c0800e8002c49b2f0004e5a3a3c002e08003b300532880184b90780044028d20010611274c00ba08256001d0080175d00098080be0801597093ad4800608004930eaaf88218566518001c080002508002dd1285b100660800ad91387a48012080085105d4e080080801ae300a730802a0340f4006016eb24004851780400d0080218500959480140800fa1054d648060080024b06fb8482b80800de53bb60480400b6f4c006e031b680072,
  0x86c9d70000e4802a0807a800c8080089f015908818c39e1d001a8080002508002833640e1001e2a12cc006c080177b02f52c803e0800a810945b0805a04075c0010080011901e56480ae0801777002820812808077a700d070803c080038b40611880cc080025900d9c0818608002391fe22c80100edf6c00080810f0d00043480040cad4c00020690b8001c065dc0000609f3b0100000c80540800e4b003c24808408503ef0003248272080181d00212082c4080b1e5000638800694af54002e080247f0087f08018200000d5dd080808008038b702f780800a8d914400120800f9516d3e8801e03843c001208008cb229cf8800c0800d1f5316f08078051ae0001e0805b79028b54800e0890b9900003880580800185080094f009d3900f608027d10014c4800c08002b31317e48260636d94000a080038b01da00803c0800443368b3880380809041002978801228007c002a0800527b7286080220801a7b00c9fc800c0800029080032916ee650012,
  0x1ca9b40082095418000250bcac001e08000fb09f538801c0801d9509ce40800e08002f55ebf74805a08002870800727005e9100ac08000df024df882cc0801cc9002f8080040801b73000a38800e081fdad000e4480242b8854001e080077908f3c88018080d9ff002ac8804619f29c006608004e1ad87708012086d09100002480060801cb5004e6080300801c0009c0802cef00208880a4080083f520dc080480800125080049d01f691005e064b6c01460488a8017209e2ec00300acd25300000c85bac508700048080380b003020801c31018800140442c0001608010510032dc805466f744001a6f6f0800160313ec0020160aa400102de22c002a0800f2562aeb880129d1e44009008d24c000637b5b8000202a08c0012080023908002ab00f4610048032ad0008aaa817400ae080998500836080766c9d2c011426a144006808029a7002d5c8028,
  0x80029356a5408050080082116daa08076080490d000f84800250f9b0001c02b248002c08022db001a6080661ed51c024403141c000e08016f91044d0801008003df01845080066de96c003c209694002608031b10056c08040dae74000d402d298005808031c3067398803830656800ac8d59a0003c046fc8001e08036d1000bf4806e08779b90000508030080767300be70815405fb08016a07ff1c00fc34728400580800b29aca97c817c332f84001c0801a510036548048082f34d00012c81020800611207dc8804a194e9400ee16762801380fa338001a13daa4000a03dda0001408019db025498800c082ea0300032080761a26d400200b8664005a080151706310080be08005e700fb04818609760801ec0800053080015d0fe761009e116854005202f040005c080069d860de880420820377000104806604a5a8007e,
  0x80094fa497d4810c080081518f6b4812e0803023005ab0800664a9e4062e08002813bc298806c115d700002080013d00c83c8012080134902ecd8809a082f0f500062480082d5bcc005808017630022bc800608005a710dc888012043b240002c4e100007c0808c5d007ab8801808013ed236268806608001bb1a70e4804a14ba9800a2080721900ed44808e17422800385754e8007c08042c504d9d0804408142bb0000c8802a0645c4001c0803c9700756c8048405c0c001a0fbff800780811e5d000608802208387f10003cc814608003fd0112188096081d0590005fc808814b9a4008a0281e8013e03609c002a0b2de8003e0801dd7000b8c80ae0800a9f0148a080780a687000ca0800595002e2c81f207beb8023001af38001870ca98000c02af500010608d3000260656a400240802d71011744801c02aeac01be08271010004788034,
  0x8001336a20fc806257404801140807d630081e081480804b0703d65080f6081cbd9000cfc803e08004fd742fe8800c14b330004c024138000c080017501e5a0c01250622c005a080055d377c2880421e8664000e0800a214bc59880cc5a6ad0001e5ffedc001c49c17c0012080045502bab8805408035ef004f50809e07849c001c327474002c0802a2f0d13d48418082573f0007bc813408a35c100002c804802040400be080254b00186080cc080013903fdc8809008018c1003b5881da50f90400260363f8003a080031d0718d4800c1000011965e74805c0db6bc00845b1204004e0804bcb013540802e10731c000e09c80cb000008803c0810d3f0005b0800c024368005808008ef0495d8801adc052c006602b958007008028df057e28803e0bd16f900000480240807dfb00ed94807c037a04003c090e94001a08244f700014080d208045d9001964800c,
  0x33be8001a080033705eb64803a410100004a08248270001c48012080e94b000a78805a080040fd2d87c801208034570038b0803408000a7080010701b289006c2ad710000c0803feb040b7880206b09480082029ed4005a080172700216080a8080003b341bb081d6c1429c00ae0800a6701c618810e5a860c007e0800d0300181082bc0801529012a9880e408001b705cd30815808079f7003740814a0809715002c6c802e2e1a900042080006d08002871292f500260c25000010080094d007ce080140aa33cb0000088004080003d03eeb08026080b1f500125c805821f84c007224ed30002a173c4c00360800713019590801e2f08d400720dc2f0000c614e6800126243e4004e080007f186ac8806e0800d3d80224480300be0d6d000004800c080d3c9001b448016080085300da28807455beb0000a02ca6c00241c8a8c00860691d8001608000e9b4e394851208008230c6f588016,
  0x4d3e800020801ab900224c802a08013f9084a10804e361654009a080006103c0c0803c08026650c7ae8804208006a3d2954c8014080082300760c802808000c50eb2e48080084ec1700011c80826609d804940858e0001808009d90322708054038398004801cfe8006408001f712b790803032c7f0003c0803167005e98816e3fcbdc01d4ba36cc00260800e350e51c880220c97bc008c065ecc0012019ce80042082344d0000d480220800067080006b5f6a01000c385d58005608f36c1000014806c17b82c007c0af8cc00023cbe48002213785c003e08014750c9ab88124080015108004430174610048080afbb0001b084200800f4f0167108086214b2c0036080028300c778800608016150107a4801208015cd01bf68804e626024005408008f5002974801e0800a755d22288094080007102b440803c0800fd909b5388150080065b0076c881d008115eb000418804e2fd0dc0022,
  0x4a1200001c080041900f7f880324d658400ea0d5130006408069df0004c881b8347ab800640801e25001710837452a7e800900804c1b0017f882c4318d0000761981a4005a01aee0002a080103f0124bc80140803f8b021d04805208000e90381c0806c080009705962880140800713004c40800a41ed94006201d668002208043a5002ed4800208003a90049608046263064001807e3b4004a0803a6700259080280834057000180806c080ff0d000348801808005810114788026083ff5f0005d4812a0801367070b4880bc16fba000f00802441017c8081440805fbd001ad881780821bcf000c488024080280d0009c0805a08000ef080015b00fe7d0042080001d08000257f7809408a09f0fc00380806781002504809c0850daf0002bc82ac080210d01454c8022080037304431080960801ead00429c8002080016f080065b00cd01002808000c7061350801e5184fc004405aa6c0046080006508316080020caae4003a,
  0x98c3c00120260c000a208002f5409ff4800601e970000c25c76800760803ae10034ec807e080017521b130842208062db00059c80522cf0e80012080a597006a5c800c0809fdf00032480241dab640008080018d037f9c802a0800cb31bfb2080122be55c004c080397903cad4802cb21abc002a025f58040805b9d8010288525c001208009490023808022098e8c006205ce1800280808957001068800e10a63c0018032b1c001608003f1006630803608007e1001ee4801808012c1032a6c80361c0ed801460a7e24011a0b3ee8013608001cf039e0480ea0ec2080050109148001ca2f270003c120b5800960e45f401141188e4024808037610006d4802811c61c01a40800a8b264b64800c08000e504b5ac800602b8180002048844002408209a50011d480060801f4b1186a0802e55869c0002,
  0x80220300974c80b83bd09c008c12f31c003608018a700a70081560834f090000bc805e08001cd370f98801804a9580012080008306221482a20803a2b013a0080784ec97001b60817c59000134803a0800b47003ed080320929cc7000014811202446800180854280036080ad5f0054cc8008080854004e0e6f200018080043f0c0af08046080281f0e36f480b071872401361fce7802522b8e4c010aabfb2000c408183cd000768802c050d4000720801541023b8480d008000f1032244819a279818000a080007f080017b09bc1d00440805b01000c8c801608016cf002940802a0807807000714809e082eec1000410805808005cf226980800e45a9b40046080028390f4f8802008010e7001408804c0800bf52f760080183241b0008a3fb10c00d40812f4f000124805a1951a000127a771c011808040bd00eb5c832a08008410194e8802a08b2be500005480449b4c8c003c,
  0x800acfa5a0e0802609e8cc012011af34005a88d2a00010756900001e8c72040006080006b0543a8801e08009e327bd848048080359b02beb480ba09749fd000018806634c7f4000e08034e1006830801851dea0003cb7b1080040122b0800140802db50088c0803408000c10f7cc8804e481f440066bfcaf00038037a000034083592d0001f8814c843b00012c08023c9023a3880540812efb0008008010080235308f9a081a4138bb803560800ce3033c7480480800abd0022248172080658f000f7880126a3134000e35a1e8000c100002b5756e0808808002570800259006db1006211adc4010008005a700a1c4802c080280d022bec8060036d4c000412f45c005a056988001e0801c55000aec806058ca04015008064670006cc804e08044db003540809202b2d4001897e724006a0801229454878802c08001af00a24080c4080013908001c10da3590122,
  0xa1a9c7000014817a3538d00016080006d10a43c8018126d74005408013672ff03480143048ec0004080051708f0c480b611e0f000303d6870000a083358d0001bc800805c29c00460809e5f00870080084cc5d000220800f17002b8c803008003e5004704815211c7f800823df65c02e4c7c63c02e6080009506fdb0801e080010103440480267f8ad8002e0c183c009608019150c0f0080bc080055d1487a8809412d0e0000208013ed0025ac80100809f0500bafc80060387f0002635e7d40030471a1c00280802c3506f7d480c6d9d05800320623fc000614f0980072032a9400460800bb7047e68807e98217c0074032bf40028b6bfd4002c1ab31c00280a6a0bf00000c804425c35400c641bb0805ca100007194501c80100ad52c00ba080023b2bb810807408008bd003188800a24c624002a,
  0x6ccfc007e080047f0117c0801802c6d00008079b80001e0800a671b84748036080b65f007948801202b474006408005d102430c80b408006471e975c844a03c2d00116b4f52c023208000e9030de0816a64be44004e080009702f030804e0cc8bb30000048042d9c5d0000a080535d00033c800e5e8f2000465b0614003c08760d5000024801e085d22f000060800c113f28000e1ecd24000a9badc8003808005d15c0be8800c0801c55043510819c03313800081364c8001c01fef000300802af10030f08104080bb9d001948802e152cf4002c080141b002df48036047768003408001b1a20f6080060883ec000e0aa5ee10000088028d9d778002c0806a2b00353081f808007cf00b06083ae09e36c006a08187ed000690806208066cd0063a4804830b1dc007c131814001808021dd0e4f24803c080ea3500525c813a0800edb0b5f488012,
  0xaf0bd4005a30b2e8003a080045508c37c802a17010002f6039c1c04440800e1d039394803a0902bad000018800218e68400f4080095f001cbc80861196e0001008001b70800223032701001a084c1c50001ac808a08000bf016a38802413039000220800e75024744807e085c72f000210805c0821029000208804008031030078d8809256cffc002208012fd0258908024080006702f508809e049694005e05f1f0007863c4e0001e08057770046d4801408041bf0411d4801c080b0b10005dc8048100008375a59c805a13398000b418b9b803f2100002573f57480060b318800480892b81000118803613f99400040800347770e14801e08034f1001f98800c08220910000f0800208078e5009ea4800a080c613003d08806009ae23d000018801a080098907bacc800a574fb0001a08726650000648016025b90006608010fd00255c801e17080800180801a4d0c1398804a080b4e300013c8064,
  0x809c350029708032185da40006082e40009a0800097080026b1a46250066181bc0063ec27e2400600451cc00040559a40038080051503017c81380805ad300080c805a0800c070108888046080274d00a9ec804818b36400240807cd50007a4803c3efacc001a3e60f8003c08007c90a38a080b40800257007528801208003ad079a24802e0801c81089658803208307c700007c80280808baf00cb64800c31e44400181e9bac000e1362a0006408002095a709881b8173a8800880854efb0000a8806270bfbc03782c540c006608037f1001178820a01b1e4000a08d6553000030801e08002f501922480683741a4001e5fb0580022080004f080012515b3c5001208001850300c08026081177d00012480280817fb300053480660310380012080146b00d7ac807208001b1122fd0801262d8c400720805e7300cf188090081836d0012a8800e08121750002ec801cc51b4c002c,
  0x86ecd70000308008b99ce00028080025149269082e8198300002c6470780028081359b003fa88092080195102fda4804208efd000340800623005ec8803e2fd31400605d643400660907c3f000040801c07f878002a080312709bcf4803c05a8c4007408006a1005764801e9d12b8000408003a919833080380f51a000160802c57003cb480020c83900064080032b006a0880620812dd300080c81cc0800397070fbc816a019be803480807a69000a4881146f2b400294630ae8001e0801ab1005bfc802a96dd680004020100000808030ef036950801c0becf8000804a8e8000a721d940018099560700000c802a1de590003608001390195848086080e3390023d88028083cd6f000138801a9af4e4003401c5fc003c080118104185c80720801e4d0021f08018242820005608003d7003cec80d2080062b08d1f080a0080183b028d108030,
  0x47b2540114032d84007808078a1014514802c08494cf000044815a080008308000a763e701001e080293f00945c80c00800dc701838483c20801b6b1b6040800605008c003a0573c000f0080bc5d0022e0807e2b179c000e0b78a8000a08019970011f4807e230f58002c12c160009a1857e40044120214001206bb00002810071000020805c05000b2c80180f6f5c003c38b7cc0088080262900acbc806e080bf6b000c08810c080001d5ca000816e08011fb05fc6480ae0800acf353958802c1158b0003c4005c800120265ac003008059e900027480160801bd1001ba8800e214a3c00120729080012080024190d59480180804c0f026efc80040813c5d0027b480500e083c0016080014b00b22080a461e128003001dcd80106080009708000ef073fed00fe08002390522d0810808920ab000020829e98d894000650554800387649f8001c,
  0x8375e500023080040806409024be8800e080016f028bac80100e0cdc00e60800fef471f20806008007550a4420808e2eab7400326bb6a000660dab340004080022d080088300752500146ffcf4006ac94a100006080e4f500111c80781ad204004479607c002402662c0006080037308003a100cd29000c080c895000220806c0806157001568806c042fd00072080314b03ec8480de08006494eee70802408024790011a88168980be804e6089121900001c80041f3b5400d85ea4cc00ba08009439f240080207919c0000669a51c004825e43c006408003b9006dec800c02256c001a0800b470b00b080040808609000498811402dea0005c08006fb002e18800a080107b1f13648012055a1000060addfc001208001df008dc0800c08001f7156768800808313bd000388807857a8080034080ae8f006b4080060800df30050dc807808011a502ec5c80660b0a78002a,
  0x8020ef002bfc804e4b0fd00016080139d001cd48036080015b193c0880260802273036d84805a1d3f38000608010b1003254800408005a7002e74801a03b870005e0e3b4400081cecec006c099f37900001c802e140e50001a08a4940016080510d000510806c6da35801401b7df80048084171100006882800808ee700046881980214f800180d330800260800101080022d023c1500240878acf000044807004dae400a202f070035c657248000c8450e0002808000bf0bceb08014080476f00482880425355340018080058f00d31c802806a1f4001808263f3000264805c044534009a08309bf0000a8803606b9dc004a03dfd8000c0885d93000070801e378d1c005e0733f8003608000ef20e53c80ce0800269184d5081f00802b6d0005d08324067848001801ecd80030456258007a0867ad50001e4806608021b50027c88024,
  0x90319900001080b408009f73b9618801008002ab0066188012076e8400300800e570030fc801e1c77a8000e080105110057480e249315800860b3764048c0446cc006008090c500082c802e08000432063b88018b913a800301ca328003c09bf40000655704c00140804aed00c50c8040284634000208001330d4a38c010080010d06b23880ea080041b00e7e4801a08013ff001d6080161828bc004239e37000b411f9e800200800aa9007af8803a2d8fc4002c0320a4007602f670003c0800be917e2d8804e03d8cc0024b96cf40008025d0c001e2d731800600fdcd800701b47e8002a0801021003d7480b601b53800ee084576f0000cc80b40a8b6b500000c83b40800f0b0a02e4800e08014cb057880809a0802897001d9480d808000890292bc805a08000f1039f1880b04a5b28011a08010fd02665c80c6080f25f000f28801e,
  0x80108530ea4080820c47c4002003981400f00807dc0028080385f0009248002644138006c080050b0117b0801c081df89000198802c08127fd00256080100800c6d083340800609c136f00000c80c608b548001e0778ec001a080151107ffb88052085e3550000b4802a537e40004e08000e9080035b061a1d026c3bd18402dc2d5a7c01c22763b00010080410b0045f08042080076151a7dc8006197ee0009e084b08b0000bc8004082055500078c801208001150800305061e19001e08004a310dc0480c8081f6a50006a4805e080221b0332d08042080017b1db80c802611db60000408063e9001a88802a5c9eec000e8a302800a65ec9d4000e08109630032c080600800035080003b096381002e0ec2d40152080017b029f8082b61a4d8c012c019ee400bc0cbbc4002a3f39100106094044009e080993d0102f8813e0780dc00040816723000aa48074081d93f0002bc80c6,
  0x761a7400180800dbd064ccc801e0800eb906eeb880420800977001c0c8244279bc400aa0807f13002be8808a028b94000a04e5a0000c080003d045498800e080b45b000acc805a080469d00173881bc08010f30757c083a86c7b7000060800d031dad6c80400800ec300117c80120814ad90024c0801e1565f4000c151944001896cc0c0038080b8bd0003f48012b3caf8002e031d7c007e2402d0000608009f500279c807a080023b080024101cd3100420804c0700d004809a33c58800480a1c8801e808296b90000f88046080149f00ef94800c0802795004dc48042080427d005eb0804a080035b1669b48030080c3a70026a48028081a6e7000ffc804208077c50007388002502ae4006608007ed0088d8855c05ebc0003834fc10001808036e3001ee08024086a5c5000028802a0802485003f94801e08005cb40290880e408182c9001b8080120800bdd457d2c807001bf6c005a08041f90005288044,
  0x807e43009144806c18a25400a21efa2005063b908c002a080004f08002a508980100403bb3800014083e767000068803008021490014f8801e04574c004e0800557b42da080480a2f703000010800c080059f0029c8802e08003ad05213480020cfde8003408eac53000030809c46bf18004e02b224000208000b3080023b032619001c080038f08f3a0803e08005a70711c4803c08005110036c4807625e240000e6bd95c008e08026b300148880a4a2e840002207935c007e07590000ae08074dd005ff48570625eb400780807cf700023480320804a1d001e7080961d9564002e0d5f48000cc413d0006e5b2bcc003a080025956b080802c77f908005a080050b7c885480220800277019290803e0ad9bc00461ffc98001e02c4fc003608067030037808008d7dcb0003aa87b54006eb642200078070030005a0806d99002d8c80b4,
  0x181074001a08172790002a880580801ad501b7f8806e02cbac002a0bd128002a8f5a54001608ed2e3000018802c0249d0005a070994002808053990006b480680800305053b34802e08037f10301208006080010101140c80140ed2d400360800fad054280802a0461cc0078b39d2c0030080d16b008954801608039ef03bf1080260804465006104807e05289800540800a93017bc080ba0821ad500007c86d2082e84900011880342f22c00012080013917b4ac802667d4d0000408002573d8558806e69287c00100dc9a400e00801ec1002f24803408039af00195c802c178b5c00100de87c000e50ad100018081bc61000560802a080883700925c801c01a4e4000608013ed0cc7f88066080001108000d319878d003c08002f5057594801408013eb01534c80485a386c0190080ce15006f6c800c0abbdc001e0802807011358810808034af05b54880661486ec00c0,
  0x80040f008c90805a62ef9c005e084912f000480802401a62802c4080052f04401083020239bc009608002d7004e8080161afc6400080800f174d798c800613aca8000c0696e0007240d49400d20800c7300c9c8801c081341d000ba08056080fe630021bc80184cc32400a608001010473e8814c0800e1d0db6a080a00479a0004e080746b00168c80026f0040002804c1d0000e069124001e76ab78002210671c0006372078001e0800b650028d4804a0216b8007c080074b1b3c0080020802beb0308ec803608004ff16f2508034028fc8001814fb380024080ca25000690801e0922b9900003c80f8080045503bcfc80240c718400c4080f58d00038482dc0804ed100032483ae081c9d90007e080600810e770001e080021b2b0c001c08025cf06a20c80360800bcb0e4498803c08000950521408050080033505f1208036a5c974003c080040f0096d48100,
  0x800061314424801e32413800a408011e700184080ca0801ce1038064816808062a5000a2c80440857d1500014c8442064590018c3bcda8000e080dbb9000134801e027320001025dac0001a081801700016480360727600034078bb8000826d4b8004208011f5003314800608009eb0197088094080095f01179080e60213ec002e08005656f58c8802c026a1000b40800737008338802263cb04003208016091a4d60801c7cf9980072080134f080604803208016f902ea2080a6080021d2f24ac80980ea3c400d008004b10691a4804408004e10193f4804608084610001b080de0bcafc027e0801931002ba8806a32a4bc018e121d18000c02e8500028098be000aa0803e11004e8c811208d5451000018804808bde8300007880980812dcf0005f8802e0800f430029ac802cb9dfbc000a0b29e000028e209400185bfae400540df49c002a,
  0x8018c7018928809c08000ad04ff4081e60804aef00d49c818008003fba6fffc80100800a1f01439480260875d49000038800a08035dd08534480660802011000738804245e19c00182c736c009208037ab00695081ea05e95c00a2080da0f0002b88024080005318a530801a16a50c004c01e9240026080877f005198800c0800a7f1d68c080d0080149f021060804a042bd40010d9395c000e0be6f0003a080015d069d5c80cc10209c00061c6e4800a451e650007204fd1401bc21445c01ec08051a1006d0c838408067c100ae94805e08000c56c8508803e629fbc004ea430600006088c29d00003480546146240028080113911cc1c80060805e0d024b70806c17005800300f5a7800360806e3b001bfc80240aef24002a0802a89016230802a0c438c0068085d78d000044802e0800f0d4f599080600800e87001b308098082f04b0001a0801608035b701b45c8018,
  0x2d9f78001e08000e56a73c4806208000c10eb2b880823d146c016a10a440061e0800e5d027344801c54660c00181d010c00320809f95001e58806a0800a6303738c801410712c0006435110000408001e706c3d8808c08043f90004d0800a61e2f4005408031ed003d8c802408003e504550480e636a6c000cc0802c59001828800608002a1006afc80408ba1cc0006080008b08001150f1c51001408e32690000588010080016708c0b8800e10368400220784f8003034c218001808002b302e3c880360b7f5400180815e5100057c800628d6d0002408011690028f88222089bb1b00003c8084198c0c00ba04456800fe041f2c01b42b2d14018001e39c00980800745014054808808000ef080013d012535005015802400e819616400020a1a7001324756940012080e70d000188806408002f907d94080540800aed49bf4880480802c570279788008,
  0x8005ab3416788046082bb4d000234806203b8d8006a08054710106d480560b48d8009608621a300007c83ee080904f008700801801e1500032073934004cd323cc01b829343401f239638000223689c40060080139d011f34802408032ed02b53c80080801b4700b0848030bac4e401440bde08b00000480424b04d800280803f0d058cc8802a08027c10e8be48020173d140006080079f004808c0220da7cc006c53f15400300802e25000ce48098081cc03000d24800a992ad8003c05b830004e024d7401560801b3102881883b408001250800293099a21001e1900140062393160002e18cc54020c4d94ac010e0584b00160042bd0006207757c000a246c18001a0d3ed40006075b98006601ceec000c19489c003a26e3e0002a0804f3f000da48008516d04002e08000df08001f7097ce10024,
  0x808e7900267c807208007e11f39688012080215b060fcc817008344930007fc828608071ad000978804e05ca3c00080800c0711e43c80543d54fc002830c44400080c96951000004807e043dd8004c776df0000808001370535a0803a08020a1002e2c800c080622700089480060802ba5000e28803c02d150001408001a300e638807e0820cd1000814804c0800371008d5480140803b2100c88c803a08006d3003ee8801e07a0040090080109101f1f4801e383be0006e0402dc0136077208041645460c00cc0806fbb00140c829a0b39e000280803e6300045080560807807009224800a081683d000bd08012af7844004e08000a3041190801e0800223037adc8036080080f1752a8801404c0000006080007107600c80182a95740022082fbc7000180803e0828715000154800a01aa9000202865d0006408f5fc50000488014462c4000840807c930009b880d808001330270388018,
  0x99aa0006c071f980016080011508002a104449d008408115090004a4800e08011c5017dc880283ee03800420b50140008080095f001b04802a0808e8d000380804608012af009fcc816214853005540848e3f000058801c1592d0002a087a740024080215f0043748014080011508003f5010a6d0048080065b0d65c48004080038f012bf4801a7024c0002208005d101c704803005b26c001a0803f4103c278806422d5e000560ac8f40006100003d080007f03ea090034080001f080010d1b000100385c425000480800d0f4b190080720216d400ee08005fb7d994080b423a9480092040454029a080017f16138080ae08032d10359cc80100809ac7000dbc803c0800b5102501480183da1fc001e01bba0000c0800ffd001ba88008080059500ab8880040800e7d2771708026281fa40016080223902f0b8803008008290066a8803e0804bb3000d6480c408042730065c4828402ea2401980812c2500094c8058,
  0xd68384001e1697400194082af970002c883ac08467a7000240801e0800a6f52b39c801a080d76b000490800c0800cb52a492880300345c80024080ea35002470800a02055c00b41a193c005ac4ab20003208023f9031c4c80240820e150003ac8084290ddc003a08001a502b09880300801e8f0157f8801e080014b013764801a01cc48001001baf8005a08014e301c6ec80545e782c004208006650126d880188501b8004e108504004e080001f2c808081ca74576c0048b6ebbc00460476d0001e080244d056a54800c080730d00960c801a08052a5001e588046080015108003a904cbfd006608007bb0e6190806ec9b6fc00400aaf3400320801ad7074d7083a00868f39000090819808017f31197c080c8135290001208016f92a794c8006080201b144e0080060800e5904b9c48022081003f003b70803008019331a26508002080770300208c80d80879ec004808012fd079cdc8096,
  0x805e270022ec8014080006b0800851028e4d000a09aa10000c175848003c01d7000008080094349e8f0800408005e70dc9f8805435c040002015b800000a0800059080015131ee1d00020b404f30000088028c3a99800380801da5001a08801017aa38001a343eec0046080088302ef68803c04f470001895cca000bc081e751000388801603a824000608000c5065e50801244240400ae0801df500f6f08008080002b07c2e080461f6cec0066080002b1b4b188044080a1a500488081ba08009552a845481be06433000a20801f1b033dc48370078a14003cab80c4003601ba9800c6080078d05352c8020080058f0be484803003e53c003a1886e8001201a1cc003c080b82d0002c4800e0285d0006c08000610591c88064591e100002080083f7a5dec800c0df9cc001c05856c0038082471500014c80ae03c7700336052c1c0004,
  0x800ec300862c804673287000082eafc0001e044e240012080058100cb208040083738d0006608018369c300018080003b08001f308508100c0807c00000606eb2c000804b4f4003610c658007808024a1008a28819031f878007e04ff2c0068080c25d009184805a081f5800880815b33001a888104080a4d50004d084a20943b2b0000248012ca1cb80030080e75300061880680808d79005a98802408062db0027108030c440b0002a0ad3cc001c08011050283ec801e357df8001e606f0c005403b82c008a08000a7089670804a064f9c003a080002f0535f8800808000c59ccdb8801e04813400040800f5902b074802408003f507f74c813e08004931ae8f080480800db7008ca080203a16e0004e0800fb3001e8c80e408001e700e32c800602c17007ba0800329cde53480aa64a468001e080e8eb001e4c80482fcf3c0042080645d015bf88046,
  0x80109100287c81d4019e6400ca080079d427ad0807208182390000cc80b046802c010001dcf4028e0800c7306ed90803808002e700bae080c00e9260003408c2ef300001880120806e7700267c801211d870006608040a90051e48012080013d3cb40080500c2ce0003c0800b651eff2880120e944c000a063570000e3356d40132137750009a08101a500084c80b0080a30900d72c815610031003048b9ff8000208409b70001b48036025d48002808001d30cd4b8814a0803ec301d79c8164100abc0022089a78000e0803517000c8c80ee0808923000870801e0801b65008124809853b68400a208004b1006ce0801095cf400026b34d0c0096080187f120e388036c19e1400be268da0004808000c55bc710813209c234006e01eb9001d4525cc8025c08006174f719081100800fa10b5f70803a08f13c0006cbb230001a,
  0x8053950018bc80460800185161178801e39d65c02ae080074500224082d008000c70b5d20811e080015110980c800208ed4390000208006129f4c00b4080d99f0001b4808e080cd510002d08068040780008202ae1c0018080cca30044dc80140618d400280803dab0158dc80600805e1300107480720800655007f50803c08010f3005b988006051d5c001e08051d300dcb0806208012d1053a4c801e08001370193d080820800133080035900e82d001e1eeeb0000808021c70222e0809a081ce8900024c830201e09800e208007370af8fc803c07029c006c1557cc02040816793000ccc8210a5ad04005c219874001809be39500001c8064080019101b714804a5264d800120b82f4008e08005cf10552880140f1a0000487275b000220801ca5017c04803e0801ebb00b3b0800c0804031002d3880ac0c54c000301b096000741dab68009a508824003c08082bd0109a48110,
  0xbe1ec004008fde4008007c8bc00960222b8004e08053b90114348088161f7c0068080166d0d0c548022098e08002449c560001a06fbec006408017f303fc84808c082bc0d0000ac8012080143b001e98806a8ba094004a01e68001060325bc00ea08069290190e0803225d65c017e08010b10012c0806e0805e2b004d6c802a081dbfd0016f0802a0802275005bb480360802e6f02839080100198f000243000003080004f5e2979002a08004270fa284801e08016eb05dd9881520802c770083cc80a8262ebc0036ba4dc8008a08337970000dc8154803e8c030c08008bd010be4801208001a308001bb07e00100020801c3304020480a8ade55c000a080263f012708801a080690d003cc4807e0c573800a0032d4800b608032e9004384803c80ec640024080107b001da48208080091d006894800c08017e10056f480300800ec3000f54807a080026505fc808028080002f06ff908026,
  0x325c8c00e6025a90015a180000508000439c67d542dc0dd10c004208001fd15cae0830e08025ab0007e4804008f4a59000024800e08043af000388805a08079f3001ccc80240800d016017b4801046c8b400120428e8002c080dea700013080ba081a8850002b480a20800d03468818807808007bb2fe568801208071e10131fc80169a50d80014a707b0000a19251c00b63a8190001e01e6d4008e15ac08003c8141a0003c066ca8008008010c94d25e8821408007f74c50c0809202231c00dc08005650160bc801893264c001808021b505c6f48032080070901546080460b5a34031a08021b301d4e080420967bcf00002c80700b0e8c00447a28ac00409c2bd4001e01d92800620800abd00f8d480a00801b0504563c802615be28002e080394d000ffc800e0801ec5000a30802408000e3077ea88010bfc4a8000e080241700e44c800408003e50130a480c8,
  0x80998500308c80240806a2b000674805430511c002a0804e35011b48805e083bc3300054c80084359ac00e24f60f8000c04d0d000260804cf301918480060800ae5007978806a080001f1310dc802a080609d0003f080140803a2b03dd188012d9af4400700802479001cbc8024b84a5400140803b2d0050e480061777b80018080a85500d0d88028080755f0014e8803e080363701fe14805854af5c061a60d808001809ca1110000088042080cc4300823c800cc7e31c00a62d33f000a2801e34000e08009770052f08006c48f4c0012080015102470080064a8f9c0012024fb0020808007cf002c40801a080150b000f74810632c5800002080006b048664804c08bfbc0074082e8070000f4802208003fb1713d8802408013910097b08008081f7e1000a60801608e91400567997080022a4e3ec00182427cc00240bea040050052b440028,
  0x8000e30ba15080300802e0101257080440e15a8004c09579f1000030804a08019b5001a9c8088081a73700032480621fa368001c0827d0002a0800295009714803c0800029080014b0e3425002608016af0020f8800a080138b000e4c80720825c0003206dcfc006408004c100510c84b0045294014608002bd08002e3007b99003a08430eb00035480020dca5000480d0ba00082080749b0007d48182080ced7000128800608010f1002c2c805808001bb0b5254801a5ceb38000c0808c0b000550801c080913d000948803c08000c537ea20807e080b82700492c8030080794b019ac4803208046d300206080487c15d0000a11d93c0008026eb4001c0813cdf0004748050080f72d0006a48052080102100c630807a40f4ec003008011c3091664801018b16c00480800161046794804e08000c708004070281d100f20802b3d01f66c8070082c2930006b482ae47fed0019c08000431c0bd8831e0752ac00182f9f4c0038,
  0x800dc70a4a30802a08038e10032dc803007a16c005c0a50dc001e0816fc70000c8801e0800e8f00d64c80700800f070e2e9c801abb57a80028080060704f8788014089bd6d0000208024080032900582880ae08194570000ac80240801d5d00b45c802e080015100bec88080ce5d0803ca19edd402220800065080065b04da01000e37aabc002439aa84001806901c00340802ba5005c1c807a0804417000bb08016080022d0bcd0c800e080163d072fe8801e08002a11d104c802e081b3d900009080061c32840008080034700c69480180804d8d00034c808a08001bbd6dcb08018080a9850018a08096080142100296c808a08016970ad420803a042cfc00086f3c1c007e080013305e72080f40258a800140454f000280c318000180800115048630804e0d63440014032c6c0028080005303d82480e61cca50049c0801475001d88820c2ee0200042ce0be4000c2094d4000a,
  0x8bc8800a6666eac0128080812f0001cc80364d41f0005a03ad3c0006138df0000a080927500c8648036d8fb7000120ad8ec001e1a7d50003808e7fa1000040802e5d60540038097cbe7000014800a08012970032a0804e9f078c0068080a6ab000f2c827608002811d5078c058080187d073ed8800e080a2a900424c8004080008bd5e61c805a29e3800020086600100014080042a33180006020f1c006608514e700012080c810ee30002e08025f70158348218080049d10b80c8276080010f08001bb09b979012c080013d3b2f008006479b04005e08425f50002e8801209b9dc003808000ef0187b48004241fa40062087a839000028801208006fd00c82c806a0425a0003648515400200291bc01f608012df00349880f8080025126e23881840800665004170802a080610f0005dc801e0803d6f0030c080f01195e00080080030508008330057a100100ee7400018,
  0x9e67800401580e8000c0800679002ee08050080f1ed001cc08054406498002e289d940066493830003208065710007fc80480812b3b000394801c0808acb0004d4802002606c004c080655f000744800826fd34002e0805d41015300805003d420000408005a717557880320802cb30219dc813208065c50002f0809606e7ec00640b3ea400bc35629c00b2080beb7000b4080ea080024b05da1484980802363053994804e13c920006008005fb00cde080069337bc0002080083f008c9080480801aff02cbc0801231d924004278d378000464fdd000600a0710004a08005a702e094800c080adcb00574c81147d92f4006c01b4fc00160838eb5000438805a087db7b0000b480800803a27039bec806608009f5383e48803a080da1d000804803201e7a0005208060e9014fdc802002c74400480800dc700860c80720634b800eaba87ec034e,
  0x32291800300645f80040aa4eb8000c0815aa5002790804a081db6f0000d480160800823002df080180801d41100380802c3dcda80016231144000e08000ef0800257013821005408017cb080b48800c080ce93007760802a0fa26401321ca19801b408000fb08c40080146e34b8001008000672cdeb8804a08000711a1cbc806a777db000a80800dbd005700828a0803e2900223481b00801d3f15f784813e081394f0010d0801e0801b8300181c800c968fd4001806bd4c006c3f6184002e04216800241ba110004412b6480046081183d001f74801202578800440801b9d032810802853ee00000608074b700c054804404174c0096031dc0001c0fbdd800ae08030950591848030080044300597c80da585db801ae0801391000b7c804863561c00600de09c0056119140006401a95800cc0803401004f20828414a96801b0,
  0x2badc002408006d30b6bd48008080047f005e64802208001fd2e4ce88014080a229002b00804808003ad7cf4b0808a08a10e900005c823208018850835f8806e0862e090001c484c003e364001e23226000120d701c0036080032900d0b080ce08c9e400040bce5c00440805dc70020e4801e08006cd00b248802a047bac00300201d4003001bf640052a9b0f0001808000610346808008080029301339080a8080038b004a60800c15d2e8007e0808cf3010a4480228354e8001a3b026c003605c618000a0800647c9011480260802ba30104c880160322ec0056177650000c0850bb7000118803001d9080042036d340018045e14016006d344019208001c1034e60801408111e50010a88024082ef550000b08046032c7c002092e29400ac84bbbc04f806e0f401760800f951212d0806601da74000c0986140012,
  0x8030910151d080fc04f7d803fc128ec001d808065fb008cd08006080faed000d5c800e0394e8003a08003010476dc8060080157f124e3c8032059a50000a0800b1b00147c80f008ac9c002a0803551001f6880720ddc7c003208864000060821adb0002e4806c080159703880480160586b000127b59c4000c02d30c0080096925300001c806608055b70007588040065e6800240d34a0004aada74c005e1963500098102ca0014208012b906054c857e4c66a000663fa2dc002802367c0032080563f00686080400800175080033500d4a1001e08003fd047e4480440808d85000214801e378920001208622a90000dc803408667db00002480260922e800e811e788003e0cf7e400a808020ff0016c4802e08003a9d7ef5080c208006df3c6efc802a0800059080010d57abf90004080094301ab50800c08035c3001338803217b54c009008000e3080028702084d0028,
  0x8cac0000482a6bd000060801669003c3c800208002b308fce0801608001d308006a10090b50006081f279000078800e0c4694b000004805e080002b080027737d31100200e3ad0001208008150136ac809001d47400c6085f3e100014082b60802b3d01be4c800608023bf00124880cc08001c907da3081d00800191039b50813808013ed00d2a0824c047728003c0a32f7500001080220899940056080f911004de08018080063d0033d080963c4564001c0800a9700279c801808003cb027a2c806c0b7834002488baec00749aa00c00401daa8c000c080e70d00012c80c0080c70700177c8006080074bd49a3080480eaba000140802615008818807808002c5005578800a08030df05cbd4804e0805d790003a8804a080358f028684805808000bf08002390d73350032,
]

theorem S0 : RSFrame.seg 52065229000000 52065229997572 0x410400000110500114414514110515515515554555555145514555554554515555555115555555154555555555555555155554555545555555555555544555555155555555555555555555555514554555555555555555555555555555545555555555555155545554555555555555555154554554155515155554554555555555555555555515555555555515555554555555155555555514555555555115555555555555555555515555555555555555555555555555555555555545555555555555555555555555555555555555554555555555555555555555555555555515545555555555555515515555555555555554555555555555555515555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065228991808 0x0 D0 7978 = true := by decide +kernel

theorem F : RSFrame.finOK 52065229000000 52065230000000 52065229997572 0x410400000110500114414514110515515515554555555145514555554554515555555115555555154555555555555555155554555545555555555555544555555155555555555555555555555514554555555555555555555555555555545555555555555155545554555555555555555154554554155515155554554555555555555555555515555555555515555554555555155555555514555555555115555555555555555555515555555555555555555555555555555555555545555555555555555555555555555555555555554555555555555555555555555555555515545555555555555515515555555555555554555555555555555515555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065229 * 1000000 ≤ n → n < 52065230 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065229000000 52065228991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065229 <= b) (hhi : b < 52065230) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065229 52065230 RSData.cov b hb hlo hhi
