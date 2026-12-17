-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065420
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:17.205469+00:00
-- url     : https://prove2.me/submissions/e0c9258c-8592-4683-a197-6f569c5364b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065420. Every even n in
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
  0x80010774ffc8804e04b8d400de08006550800955002981011a0800f6700ab44804208001d30665a8800c05c81000d00800e8f1e8610800c2a36d8001e0801307012384803e08020fb0257c0805a08006470597348004074dfc004208000c1025e00802408016cf000bb8804e60feac00060649500050ba2db000b42e1068004c080092b002c108084085fc110000d885f601bd3400640808cdd00125481100a4c5400220800dfd04fe3080740476f800540800035048f40801c2eff08001424ade0001c0ef178003c080babf005cd0800803ffa0000a4ac13c0084c7b12c003e1897b8003a15bea4006608018df001db8806c6ac4d0001e0802965002634804835f10c0098186d94003a0800043059b80808a817a7c000e186c70008a08020e300bb24800c0959440004960fcc002a080017f08001bb01a569004430b8401624,
  0x80c51d00016081386e61700024080010706c9f8806405ece0001e08018fd0065f480140801a69000adc805808001b708001cf04e51d00380800757010204807e08019c7007ee080041c34e8003009cc7800622034c400400800283025e3c817a08017c901ecc0805608075890171bc804c79d16c0036080011b0b14b0807208040df000d2c80660800083080017b2272e1007ea081ec014408040b7000894828e20000074074c0810a08051b9000bb4815a048be801340804e9b00ba70802a1899940012081cf9100018880180bff48002408003cb0b8c60800c094b949000028801c08004fd0800641004b910002080580300319c8072080029500a29880420e188401a208000351792e0803c0806b230017588006616824003c0800bc32bf31480300800f6b24ceac81040246dc00e20876edd000108801a0f5efc0022080a421004080807e09fc1e300000c8060080033b0142bc830201e6400130080d6c30002a0801a0346fc002a,
  0xb388bc0102082f059000550800a080022306de84802c79489c003607f658001008847130000a8805a081c46f00048c809603f978006e1816e4001e01e02000420429640016329d90000c080028100634880a4085866100007080343ae46800bc080bf5f005a108066314e1c00700a8052900000c829c08001370a1c0c83b804017c007a02cbe800361963ac001664e150001e087611b0000b4804a229b80002201b7bc001ec38d000042080001f08fb2c80140787ac003010bf4c00e407673c006611ebe00024080124141fc188046104394005401db740026080e2f3000f2880ee0a344c01ec08000e3022ca480684eabac004c0ab39c005479cecc001e080e363000318800695f57400721b292801aa0452f4017c081f49300008c807206ac2801c2202d14008a,
  0x8005c9162920807864415001f29ce41c0498080c211000664801c0802b6f000dec801427d564003008003fd016f1c806c0800dc9002b7c800613fb880046080089b0cc2dc800608003df0274208014080024b95f8a8800a080009504a4fc80540800acf0edf8480c805579c0046080159701026080180255f00060081213f000b708036080d9ff001674800c080061714f9c4801e08047ed03d3b0800e08a37d10000bc801e080008923e83880a8080220f04f928807608001511b19bc803c0800779dafa8480f20239c00010080826f00cd20800c080acf90005288054185be00036080d8250022bc807e080843b00fa98807e01b77400181e2694006005d2dc06de0532b0000e080a5df00092c8030080091d02411c803c098f440036080170f04a2d0806022db7000d20805bf301a7ac800a080006d0254b8803007e408002c0800607390f40803008260470000a08040080bf710017a0800eba6b440018,
  0x262b00056020e2400160d3518000c0842515000360802603c6f4006c08378f100073c800c08000f101f9dc800a08005950044708002080032b00e234801c43ff4400120800e2100f150804a4187540006080b69b00061080480cbfc000480811083000170803c029e88002e080013902052c8050063dac0034063bdc001e084a167000258802c021140013c9cb7d800c808064a30084f887a820ec9800261cc144001003fd4400380c5fe400040800b890061ec8018081c6df00126c806e08040310005088010080036d0827b8802c080048b0cf88080220805989026cf4803e08020a10637c08088d6a1f0011a0800239008acc801a08011a70027b8802408000470cc4008018080229f000a30802808000b5834a80800208009850063c48046080079d049a70803c08009f50019c8802a09249c002628c468003c0805b670013608094304338010801d5f80044,
  0x8005fb0df700808e0826f650005c4801e4aea8800d20830d570000cc80140806c3500290c80ee1dc4000110081d2fd000ce0807659694c017c083566300024480280812f83001d4c801e08005ab00537080725c586c008c68eb1c005408058730129d480180339bc000a56ea880020080d591002bd8805a04c35400640800cf117766c802476ba740032080082302a3a081422877b40230813ed4041812be5c001808002a5163bfc800e01cc40001801cdf00024610bc80028100001337ebe8c05610d24c00ae13b590002e1332fc001408025f70c9f14802e08010f30087f080b603a99c0064068694002a044d78001a080004f1e4bdc80300805e0d001154804855e34400b80819867000804804e253d5800c0052a280024c299d000d2aa7e04023c0802b3d047b54833a080d427000300816e024aec008a,
  0x80020b022d04802008033a30843dc805208010c9003798801e08000d308002e30126550026285a0000304577e0002ea8c50401467b7118005401f970003006ae10002808005d104e420808c87c56800120800fd153f9e481ce23fc68000a9b268c06746e2534002e08044650011d0800208ae5a700002c804208446ef000058802e08298750000e48012020748003c080049d10b8108006080729b000bc480142d5d7c00bea4ac00000c0b8038002c0a6c30004010001910264f0801e080224b127674805408461c500006c801276b948003cdb5010001e08000a308002cf092785000208023a70226d0807028b93000060805d5501548c80bc16c5d400460211e00036080010708002d705cc95001e0429480020080554f00e3c88046080857b001c14807e08001af080082900915100a408009591bc4d8822e0800b89046d44819c0a19c400420801877017bb0801456033800b4,
  0x800dab05f130802a6489cc000608000ef5532f080962f5fbc00120800ce50160e0800e0805db90002748034080c90500033c8008088584d00002c80460883800032587eb4001e080a98b0001a08078082b351000070803a08142870003fc803208f3b6300002880c60800a130021a481f825a17c001e13ee20007667299c000e218d5800040804cf3000330803c08013d929ef98803e080033511829480281e4344002a08000950b69588002085dfe900002c80460545b8005408001cd080042500d681003c309138002a08026cb0005dc805a08026ef02670080484c45b00014d307c8006a8a6bc400180800dd543cadc801202c6a000860801613001594811e080017f48ebf8816a080b5ff0004e4804e239588003401b600002a089121900008485040884121000024810807f9ec002a03a1400014b72218002e22ca04000824ed7c007cb890bc0024,
  0x80b43d0049388036033594005c1f2d1c01c008000d3080016f042bdd01a608099e5000698803c0802635047ad0806408007bb00b0e880cc08029ed005c70807e0800a490496bc83bc0801a8715d81c806417ff340030080073701806c8024080730d000b94802608002f5080032b00b6e1001e864a24002a0802f7d0139d080043b4d98000e08010fd001cf480280807f630003cc801494f84c000a089c0230000608038080e653000e5080660253b400ee036e880174080da5f00726080aa080277302105c82888c85bc0034121704002a0819903000480800c08009c7007368809657171c006e080035b00b42080ba0cf044007c541e840072081eebd00027081405dbd50002203ec0400420801ec10032588032082b1890000948024080fa6d000224804208005811345e8805201c53c00125f9d30000e98c26400280801f49019a7c810a080207703f07085d6c45b0c00ea08000c1061bd08040,
  0x39578003a080e62100111c803608124690002e880a832cda80066080055d00392480062b25a0003c2a45180036081427f0014ac810a919358000c080041905d010817e0a0df4004a080819b000340805e1cfdc4001e080013908001b7036e2901746c82e00030080489704260080080803ec3002350807808004bd115300803c3642c800120800f53400e4480429d5e60003c0800823014e78801206460c006408000e9155cc48024080061f0212948060080179f059b4484281ea6dc025286398001ce08028d5012d34801c70c9740006080119b0a03e0802a2927dc00300f0a740056080085302c5c08030ab5f2000102aa5c000740804bd90344d8800a0800c31001794804a0262d0007e02c7bc00dc0639cc00060801537004bf08026083af670001348046572fb8002c0819e1d001240802808000df0521d080500804b4900ea5081021ff8ec003a,
  0x801391170e0880f2113a04004c2566d400327942b80060080092b00477880c41c8bd000de0362640008028c1c00160d0c98000c08012cd06d2c0800e02159c0024096b9a900002c8094081406f001cec803208284890008f08006028ebc00b8080ca4b0013a480083ac5140028082f13100012c8126099b79700001881f2080b821001b9c82d20802a1305c7a08058323970001e0800043080035f10f92d00140800fa30026a4800c080150b001114801008004a3003f84800e0808eab0003288040080148d2c650881920800d1f6bba3482583d07ac00d40807b1d00462480464aab10000828e1a0003c08005ab018ad8806c080092527bed0802408001670dcc48804c0800a9700c5d080aa291fbc012a08f5680060081495900184880a4080e18300254080461182cc004a0800c11001b208046081e2ef00039c8060043f2c002c08006f708e664805a353348007e081dcad0000ac8432,
  0x806037002d348012080119b0a4218803008055a900866880240800125910250803a08050c9003c6c80240800cc72bca1c82d003a524029408024b5001974800c905de4003608002e3018138805a0442ec000601df88000208004250053e4802a03d0f000a81357a000100801727001ec08050080065b172a60803c08063f5012b18810e081172f004d84802e08291010001b08038080191b00b54080640f7b48002c0800af1217e20804248632c0022080380b03a8a88044021710011408c218004c828f3000babf679c00c80804ed700076c800a083b68f000168803604002c00140c7954000608008416eb298807c080079d00eee081ca6d94cc000608021dd0455c086b80802b4f09ee508018080b91d0029a080062be8f4000e21a43800240df910003408011690698e880087b90c800186bf608001e05708c00280fe4cc005a4860d800a8,
  0x80de770001fc801c08003a10054b4802a01a1480050c7c168002e080010108002a5043ddd003e9b7bf000060802fdd008f6c802808015650095f48014080568d00ccd48090082c23900014c802e080bab500015080d40800fe900f2f882b20402a400a20800af301316080a60392ac000689bb780030b81778000608d174000c03bc7c0026133bb8009c08004a9012680827032566000ae06ee6c001608057050016c8800e08c3ee300004480408e5fcc008a080043f0787f8801208003470494ac802a1544100018080124700b4c080b00806dc101946081b60802c41000e8482624f62f000360801db310704c806c0b5f2c000879163c01000806e45000234806817188c00e866d014000e06f320000609c0aa500001480280802b13006aa48030080025f035a3c800c08951e300003c802c08009c705d2bc806c8e26c4038e02a600000c13d8080026,
  0x80009d65a934800a080016708003a10207a90002035da4000a75f2100108080012500e8e0801e0827431000c248018080015b0941ac807426d41c0046080031302fe8082100fcf60000208000c108004fd0130ad001c08091c900035480a8083949d0005648002080094317171080460805d67000d74806e0800f29012608800cbcb3f001660800ceb0960fc817434d40c034e0800685a78500812c0800af1008c28800203a67c00a2030fe0004e0800aab001b748012080164500cb2080363202fc001802a1c4001e124c180006080141b0b7f748054310ef4000a080074501fb00800c08001257c576880440801ab90018a080067a4c1400420800161092b30801804ee2000220800eb90ef814806e080d6af00038080664ad09400d00803ff10006fc82ae080022d080069d00a08900d0080017f250cc880140802185003830800608034e101b9bc803c080166d03950c802808012531fcd1c805408012b900207c8002627610001e,
  0xce5aac00bc076504003a29182800960804135005fdc800c0803b71049074801208001c1120fc0808408251a1000d0880020816d8d00014c80d208001cd0b6410802208008f504ff8c8014080363b0015ec80aeaf7ac8001608b08c0072080eac5000fd8803641223c00f80f076c057c080025902a43c829a084e4af000050805208005ad065484802a080004908000df1409b9003c081ef170000c0802408007e15a598880500803a13000668803a08002d7051024801e0f5268000e080416b03e024800c08013ed2921b4805a08012b31c1cc0806c0a94c8001008003f50bd8b8800c0823a1d0006908036606384001e08d378003c3cdfb00044080034704d4388046030b1c00b4080d5490087848044081d28500017c80de022670007008003710ed75084a0087c57100011081320800cc7005fe4818408dd04b000024801208000e308000e52d6ae100080801183009110801e0fce24014405287c001c0800a75086a2480bc,
  0x26d9c0004a05281c00ba0802d8900c818805a25e08c021c08017330b563c8172080344502a0d8801a080577d016bac8366382408001c080174100a290809008000350584708038093d600070080021da161c08014130628000c07e1000100cea30000660800fb511745c805008289ff00094c80760801d69003be8803629ae7c0026b93a70001c08000c703e0e880721cdf64008c0800c2f0029d480661c663000360c5a83b000004801e0333c80024080001d11aa008004080092f004bd8808401ee10006c02f2f800380805a1f01607880ba280ce4004608000350b2db8817608d1aa300002c80d808039010059ec801e08002dd080085d0066d1003602ad2400a00804541004dac80141116dc005a08038ff0140a883000804a03040148807008045d9000b28802c080035509d4b082045f3948009a08000430a863c80200805029004f9c801608019970397f8800c987c30001e,
  0x10657800200803dc10073b88004080025108e0e0800631e33c0030319af400260cd4d8003a137f1c011a08004cd0f438080c80a1f9000840801d2100117880ba30da74000c080011508002650e3315005e080006d0800617033d21002405b7e800e0949078013e08002cf006e2480f008092a100142c80580e903400365035e0008a1e200400420cb4d8003c08002930060308024080022d08004eb008c5900240802e5b001680808c1844f803180810e71002b2882880327f8001608355c005a080107b00ef58800c1ba1100092080159b01589c80160800071080008bb3ade1000201c9240018133c7c00101b8db4004208001eb0cd6688054080098f013fe08018080bdef0001b08018019800006c09a8a800ae0826a5f000f0c80060800d3d00294080540224b8007242029400020808cc5000f50801836a4000004080007f0283c8807e09a5cc001e,
  0x8009236aed80800e08000b5033c14807e06da980006080be9f00035c8084080028708002ab007a75011a1533a003a80800f4308c4b080480b9d40001e080aaef00a53480280bf6640014080399b01966c80660800089080016f1300c101000801085136140801e080006702e914806c1fbbdc000607dca00072035f64005008b2e4d00002c807008202390000b48026080c17900029080400356d0007a827bc4009a08005a70120d882e43f428000101b1560004a080b49d0004fc8070197bd4004a0804465028fe880580801b2500b5c881dcac685000ae25c004001608034e1000738801a5cba0c007c08003f50425dc804e0800ce30037e0806c090fd8000c080046900ecd081200803229001950801808059f5000840801a08007db66f904805208011ef006558804e14399400cc0800b65002e44810a56bb200210080038b01de0080ea3ef914002865cf6400420967c80018,
  0x226a4004408012b304c6ac80580800af30601448036193a88010e019d7c001a523d9800220708e400ce08000e904161880040802da1001470803c8ab7480024080161b001770806206de8c000c036a4c00fa080215f001a40800c19c8d800560816dbd000674807e01e68000d22e4764025c0824f530000cc816208009d9005d6080140802cef0006e8802e0807be9000dbc802c08191ad00010c800a0800277019ad0806208180410010f4802290e5c800060893640054aaa54c0236110e18010608065ff00381c822e35e6200072228bf400680c23d4000a080642b001f08803c1ad660002a491fc4000e3966d0001807a20000240b6d087000008801e090520f00004480400800bc3002844801a0abe18006c59d290004c8f4c780018080444b0097c880020804d6500089c804208001bb080083f00a1e1026e080d6e100386480a2,
  0x26e8c02664be1b0009408000a7063858802a0459cc00bc08018a7003b74800a080017501c2788062890a4c003643a1c8012a0800b6f049b9c801403c604007c08296c30000e4801a080002b057cb0800c08000e3080016f053e79008a215d04003008096a100362c806a08088a50001b0805a053934003007d12400026f04880058aee8080152916f04054a0800161080035f014c11003608007550040bc800c080253d002bd4801e080010f093d50800c1b9fa8003c08000611359608060080003d4ff020801a1425c4001208473cf00026880ee67f49400202b79fc00ee0812eb10002d080c20804f75001e2c80964b8ce0000419db0800320a6c7c00180803235000724803c9ff19c0222043d6800ae080083310309482a0080013705497480be4433d0005409c0225000018809040ecd8000c080150b03c810802408004430155b88036080137b01044c8078,
  0x803e33020abc801e080002b080011b215139001c080044302a51080682eb680001c64ce18004a08001c900a0ac80b208036e900ce708078269a600008080970f000190807608316fd0000848048ad6f4c0014206e9400480801efd000de4801068b2cc001a97e068004208003b907bc8c808215d74001523e3d7c00dc080006d0bf58c83ce0538780288a48aa8001c0800233099300807a08010695286f48046080460900078080080800d0f4770d0803607b154001208000a708ff20801637d9c400300623f400aa235f00001c08002ddc04a28802a080046921357c80b60804177002978802801f1280020c631b801c008200630003188012080319f054aec800e069f58006c07b620005a08036590268b4806a0800bcb101628802a081967b000bf480f2080b495000ca0804c08c448008605a7ac004612627000a202678400ce0858f87000230812a,
  0x800a7b00ac7480b6308fa80018088d49f0000588034080a397001e008018083ee370001b081700ac81002740800751003e58801e1129d4053006733c00820804e3700d3c8802a08001f302583c801e82b018000886e418002e7d907c00420800a5700c198802c01ecb0003c0801e95083098800408008f934059080020801459003df4803008053ef00a27c8022488658005c08009f50067d08060080068308c9b080400572d00146080d8fb00166c805808018b90009e4800e09a408001c0801bef0014a080140907b4f00002880460c5d3c00864099a000d2081daf7000254801e3f5b400076080027707b2948006103f98002a0809f9100056480081df32c0048080040902141c809a044be00276080021d4ae404803c080c9bf006e1c862c10a92c003615ac2800060a1bfc00040807267009a5c80a2083b5df0001e080440800503004c8880241f56500006,
  0x800683011d4c800a080132d2fdc0080b00800bb70312a0806c0800313004d98807e08086ef00030483580ce4540134a58924001008050b7014db4804a34310000d8080092f262b1081bc0801c2d003ed88006a34c3c008208002a1986328801e1e08640056069f20002867b210006c633ac8001e138a5c018202e258009c2b10c00030082a2f3000a6080460801c09018bac802408025ab00c36c80020802f45000578805208003773e1b34801208000c50800355050dc1006e08001b100e63c800a085ed810000f080120801e1300621c805a26c3b8004a537e5402b8080008b78064483fc08003f53ae04c81ce0801fe7000be0800a021f0c00180842ff70001748096b46030003cad85d8000608022090189fc803c0817843001b6c801201e3300020081eeef000230801c0290e8005a53b3a4003e0800ffd00b068801c0806673000330800232206c000c408d040028,
  0x800281057b00806c04cd380016085736d0000548060ba7704003208002cf0a5728802a08048b900332c847408006a102795c80160800823003ff0805a080b8af00042c802a082f86300094880084ecec8004c01cbc00036a1f544002a08017d51305008014c0812800180803bc30144588040065718004208002efaf46048074b0e874004e0804cf10319a0805808008e9001b3080180800c313b5440808c0800a99121958806405be60021208081a70016dc802e1ba9e0000803d07000460a7064001e08000470377e880b606304c002808000f105841c81ec080246b0034d4850a080addb000ba0801a01bb1400424e530800240800061080019904b46100760828b8f000b6480026a1210001e3117bc003a08000df01adc08024080007135929880140800e9b0af510802808029ab001500806c0800ec30041e880487b24a8001408004e10089508060127550003a0805f7b0151148014,
  0x14fb280054692690000627994c002a08000c10bf5908084080187f0c03b880060800c6d01420480480801f0f00689c805a080099b025c88808e02a08401be2b83e000a6029a8400620814c8d000bf080d20561d404080238f400580d83fc001a080c119003ad88034054330005ac3f1a400a80fd704005c0b566c006408002f92126048008d68fa4002e2c12a000121667f4004466371c02520800a3d002050804008000d30522308006093abbd00000c805a05c8b00090048ed00074029a58006a5a84e400080804513000664802e082bde7000c1880380804d1b0011f8801c080151f008e208024137e0800300801ec5028ab880b60800e9500cb74804608194990000c0800608011d1095a9c806c08034ff05400c803208022870135588154080028d08003d10271b1002a0849ccf00003c80d207c3f8000e78a2ec02e00814651000654803e,
  0x84676c03cc08000670800071027de5028c0803a8704020c80060855d0f000030803e1c66dc004008003a9a079ac8012080078b42bd908084080025708002dd007db90062468a6c0016080121f00436880081d6d6800302df2f800460fce0400a8110394001e08005cf0bded0803c082963b0004c8806e08002d706a97c804c53cafc006e08093b3000c98804001db08000e06bb1c0066b2c400001e01e464004c080078d04fca480a205a40800783d1ec8005604fc8400100800db7009a1480322b32c800400800f31006588807e39108c003608003cb090c6081ce039abc01a417ac3c0384080014b1194b481740da244003c085ae270002ac826a08079cd0030c08036080e58500090c802420637c00204985fc000c08008c301682c800603d1a8002a0805b4b00773c80240845929000214800a08024fb004f08803c080055721eb8080060bc4fc000e,
  0x80181300104c804208000351e8ea8801608004d501e984801a08373eb0003688064080262701aaf0806e0821071000a2480480787e40052080013d051ba0801e98c76c0026080108700abb88004230c1000147ce7d80054080148d001e40801608001df00cbac806ea7f96800967203940046080010d8f1600800803e2f000406109b000c80b29a001960628bc0182080351702e9d084fc8e3c0800c20417f4001c266bd4000c7d15dc000e0812a51003a58800a08041b7000714800cd06ca4001e02562000144faf38001208008cb73ecdc802e0800e75001038804a29834c0066080017f692878800408001cd08001e70abd51007e024a2c008c081e0c006cc764fc00180800959006e5481c0080817d00111c800e0801b230b3fa8807e0cfa1c004e08016cf0ee100807c0800ce5001188807e080146b0767ac80504102b4008e0800dff00f2d08062,
  0x801bf70008d08002080028d2de94480360e3ec000340800bb90021488030b337a80024080648d00c4b0801e9b0124001a08001190319c0803007f1600114080090517cdb8801c080657d005e80801a08139f10015ec8040080110540542c804407635400ca080004704851080500800305011570801c0802a01001ab886a40d6970011a49ee5c002a08058d3001688801e083337d0004f480460812c1d0006c0804e0801271007c44805004dd4c00b40801faf06a814800a718218007a0803a6d001a3c805e080094d062718802408002a501e99080300818de70015f0800c080012508fb0880ce08005fb07de2480222314980014080143b042af0804c03a368000c1eafe00002205834001c049644001e0800017287d1880de080016f08004c1017e2d00bcbf2d1403a0080215900fe4c83fc7b64d4011a080001f4c0cf8804208291a1000084800249ad400052080820900023480120812b6b000348800e,
  0xd65360000cd30ba8002a080030554db9c802657a648004604ac0400300802581029c7c80f208d54ed000028800a41328c0066030e88000808012712738c8807208047b1003a9c80400801f67028fec82961ef1b803c053dec80144080247900103080a801a780001008000fb3db1e08036b5bc8400061fbd68003610b264005608006df00385080220800c9d0f23348008028d0c00180800377015e44803a08028bd0008288008044c780012080040f00638c808e080025f0068888048080016701d898800c8107200018d53c3000ae0801139001fec800603ad280072106ee4001201d4c0003008001b70911a080ae08011a5009d148026047018017e0801b5500f54c800c2c355c008c01d0bc004608000179f6d808012080e455000954815c080032905dbc482a808002570800281014e4d02ec0801a35009a2c8086080580d00a7f08042b31f1c005e,
  0x804e3502f4b4802a08004fd003ed0804808eedab000060809803bf90000a450144000eaf5e800028157590007208005cf0175bc810e080451301adf0805c0c9958002208000fb080037301efe5002c0805fbd009544801608001330800199105ed1000e08129d90001dc801801ea6c005808005cb0ca83c82ac08025e10133a4811608011ab00595080b208002a1a3f14c80680829baf00020c801e03004000ea080254f0601fc8498032e7c005a080a6510008d8802808024f500535880420820ed30003fc804808002330091a48062080010108822080361841b400040802291002664803608000c708000e50b640100020800097023444801006c264006e01c700005e08024b5004cd480b00b5b440028081a16d00012c803208009e3020e90800408000bf0e3ad880c62681040008037a14001208048a10119f8800c080bd5f00037080480800fa306c2c0800a495a14006c08235f700021c8066135c48006615323400ae,
  0x12f34800088bd87800340804e5f000390806618a0a4003008051df02bbcc8038080668b014234802e08004070578b8804e08003a9080047f0058450048ae771c008608003551bb6c081360800ffd000eac80d4080dc310003d480120803fdd000418801677838c004808005b300530480122fd07800360800d550028448044685544006c080774100079482340467fc031218b0f0028e0251bc004e2b87d80006c9ba5c005213558800121800011b91f6c802014729c000a080010704623080480806b89003ba0801e0e25e4002a9b3310001409f2c800a808916ff00008880100802273001f0880480800dd5004b78809008146cf000768806205eebc00dc04166400420804553000a08801e080812f006d2c804ad8bcc800be02bf4400c837a27c00f057192403a808144950008a480100d3cbc00fe08181970002608316080c18d00156c8078,
  0x80032b1e2ce88024080001f7d9c40809e09db94002a08004bd012d9080a83588a00070080868700b40080321480ac0022073338001402d7f00022081009700015c80240858513000084801e0802beb0058f880440802ba3004ae0849c130758002603fd5400227b727800547594b0002a13f77c000808017cb22b3f480cc0e00e4004238459000903b24b001780326a0025e08022310018b480441892cc006c08014710059248028080004908000b50f44350032636eb000300801a9300125080ae080074b2a8774800c0801511003814800a230e6800fe08004a90c44ec8034080028721627c830608017b90d6398802c0802a97018620802408113cf00041880060813a570005b48016034ce0001eb474ac01340b9ce4021c08372250000dc81a208006413702c0810a0907963000034801c0428dc003208008a5012f10804810000610d2380808a080214100121c8082,
  0x80017f04215880481b902801360801ea1000a4483680800185025ffc82d4afa7fc00f20800067080008304c131007608bb475000084802049ac8c003016cdb4006a02e170002408018d90f43f880449ad420000408029a1030e28804e1ad81c001e080167500870080d4c0f428001e08001b1008ac4802821cc540006080109d10f8c080500800a75029da0800a080032b0374ac802c080e3fb00461c80ba4f1440026804b5700152080c3d1004ad4822e01b530030a08000530800593077fad0098080010701d894800408004bd69de2480440801343018fdc802a0bfde8005863a6f8000208140090002b48010080611b001dc4803208000655f2a3080280801a8900294080a21f4f4c003808001cd4eed4c801608000ad08000b50fd7a100540800293080058f00f0d90060100000d215ef8822a0b77671000004812a0800751041f1080e61301e4003a558ed0003008005b301641080140802f6f01bdd8804223e18400be,
  0x80847700038c80dc08040a901206c800ea95a48000c10a2c000363501f400180806f3d000c74819c088ba2300003c803c08004090858cc808003db34004c7c184400720804eaf00058880060802d8902dda4801808007eb014a6c80c00809ef5005244806c057d44002008000ef0800503010f5500760e02980038033ad80058080325d045eb8802008012af055a18802e08000fb07461c80b4080025119169483ea08000b5080016104cd410288087e4df0000f080260807e55001a3c800a0812bad001170800208001eb0c353c8022028d58004a080663b01e4348090543f4c000c7bb30c00600671ec00960802a55002b7080120b521c00640800cb3103764805c041bf40046126f600020ae4760001016d040002057f0800028082abe70000f0801802f40000c8080149f27599080360b0a34002e0821445000fa8800e0800e170013e4804c080491901fc8c8036080269b0012188110,
  0x8001cf02460880d61d9dfc012802de9c000406bbec00540800cbb006a14806e080033b0936e08028080018d011d308050080025101fc30801e08044c901c9f4807c080010f024e7c80f208c698023a6d0bc40076a319b80008080bf3300048880220a743c00683e965c0006055da80046080e92d000e7c801203ba480024232d10004804e0c0009e393274007c080079d25e36c81a008002234c16448018248474040208000530d0f28800a08c7cc0002080e6bd000280801c0801bef0af2788024080594500300080180816a59000d5080240800e9b005478801e080928d0049ec8078d094dc00080856f2d000134802e080298709999080a203116401260800e711900e080324dbb1400600738d400280802d0702888480260b98a000a008007bb6ab960803608008a5b0055c815026655c002c080098901ecc4826a0800223072bc8824c032c500132,
  0x88c140014a1a68c0022080363b002040808c08001c1248ed880d806f788009a072aa400a23c5a0001e80803ab70067f08016286d4c000e0802e3f08ae3880420b1ecc001608002b395938880300801d530007f880200804dc90148b8804c08000d30be800801a0802f7503530c80d6080cf7d0025e08018080006b0dcbf080a88c38e002dc080637d002ef880060933b3500000c803c08006111b087c802a094e30001e82c65c000c0801091004e6c801408033470348f4803008011fb2cbb2c801e0835bed000118801212f34c0156080105100e588849c080002f101fd0802a080030100d10480c60800c7300a230802a24f204002601bdf0003608032ed0022cc8018060dac0004157f740020551ffc007605d7200038080179b05e93081aa080042d03deac83767477500018080035f010440801401ab78002408008830072b08028080010700ff00808408003a90117488008,
  0x8004b1021ff480665c285800121fbe24002a3855e0004008016a904a520800e9ff76c000c080013702c614809a080371b00175880800800f7f3f7738801c05a3c000ea8333f401340f0b8400960800dc7034d6880600800ffd16e98880400cb538012c0c3fc002a85ae2d0033a0807b71002244803e080050b04d300808e033a5c003046a424001eb7c348004a08003130917b4801801badc007e08016d3001228801e60b8fc002e37bf90001808001a301d1c0805008000bf022a20804c08013af000d98800c03cf90004208001bb021bdc801e08007ed0035d0804a08099290006bc80be04212000660802063010b9c813e305f88007e080bce10016d480c8080a805005bb480a6048d80011408000ef08002950af1b9000e08006f749aaa4806c06700401d404f81c01fc09551f100000c80a2080c8ed0007808072c5cb2c007408e6fa10000148004,
  0x2817b4003801b70400460800821375f6080660a0dac016a08021b500d040831e97115c000a031fb0004a02718400280802bf900237c81d6080860f00086080424d815400040ff72c00f80804a39006b5c80160829431000468801808007cf003ac8804a56ff8c00940800e9b0cad6480b4080644f0040ec814008001b75e72fc805e067c9800e00844ccf0000b8802403116000c408000f1080010108f779005c97e3a0006a09aaabb00000c802a08001c909337880a202205c001e087018028208038ff000c24801210fd70007a081782100013480580803b5f0004a481680831a1d0000fc80022811e8004e05705c001e080154303bbc08060080127106e800801e0bc1a400540de43c01a2054768029413b0f0009e136ed4006608000c708003df048239007002aee80006080191b00a6d480067b1c5000380800241026840802a523b640024,
  0x80179f10e08c8064080490d031e84801e080122b10df10803c080c59b0056b880500841a290001b88004029550003204f66c006a0801849000ca880bc0363e0005a08caa4009608010a5004e8081901190a003902d12c0003c085672b000168800e033f1c0018042a64004608189410006308098d72940037c4c843800085cc8580046080032b00792c8086080664d0004a08024080a855001bf88030423c980036080539f02ddf4801c080368b002f1c801844967c0032407140000a0802cb300a0a48042048918001408034a505f780803a08000b3015e1c80fc080011901e3fc81a62ee0580114080efdb0041208084080680300084880ea0965ddf00001c8058080121f0013bc80020801ab900a150800a189a8c001e080026b0705c0800608005d1a0c7c4808608000e9683258803a08020890014f4806c08023bf08a354801e080004341d2a0803603e55c004a0824d87000a608022,
  0x6b545c0058290b5c00080800fb53546d480640801ff3000bf480545aca8c04a408047b100e27481ca01b418000a08392e900012c8054080015b05f40c80320801c45000998800608003cb321f7c803c08002a515e8fc806c0800ceb00a984802a3293a80054035b00009a39252c009c061b5400143db59c006c35f5c4002a08015bb0031c0804cc4867800320800c31003214801c0800905006d8c81be086172d0000d0800ad885d403b6084406f0001308022080135d37775480422174b800740801a6b0033e0809a080368f0015b482e82f77d400200c24d400480800b6f0cdebc800c0815f3500018480040446f4007a08099f1000a78801e080421f007a6c8036055b50002e50fc9400de096d680030080048b08008cb003319000e08005d10800959002ce500a825c45400060806ee900cc208004822678002029ea08003a080e8330001ec805003fd6400a8,
  0xa3c980012096f74500000c805608026cb003b9882620806731010074805408009a9011a3c800608000e5080044301f3e10036080121d113a8480329c6110004eb75aac001c15027c00200800fa100b7d4800a080288107870880020800a39011f8c8052080428900ee808014138ea80018295d78003c555010001e536974000a44dba000420832ec00605d5d54003e2d6e6000a80438500130080009504e21081c808008ad001c2082e408303bf0002a880727a0374003c081667b0000bc801208000bf01e878804c0801999027a80803e11f7ec0142b55d8000b4080146b01c5d880c03799380092080336b00161c800c066a9c0048069db40010080dd69007e54802c0802ba5046544804618fbe80018020c28000e15ec0c000c02ac8c001e0d5a8800245f8a20000c080175d017b288052080025104812c8042104be0000e,
  0x18000075fe2088138084f72300006881aa1d621c02e8080045505f74c804054dc8c004a095a9a3000010806c0801d8901d8a8801808093ef001b68803a0f6624001a08005d507dda0802e65d57c00123cca20007a0811b67001db4806a01fc98005a0800137080018d00d32d00e60802ee700f2a8807610001eb03bf34808c5bada4002a100b80009a84107400780e30dc024004b924011a519af803de08002ef02d45c8032081649300029880583f9198005c64c9a0004216cb440036340330003a0800049786324800c0812ce500216c801aa6ea1000ac0800133046578802c080089f00394080580324300020ba5930008208005810123b480925a6a1800940801ca318fa8080480800f6b02517080080801acf002ce08010080258d0e7840804408008690728988006085d71f0000d4800c03767c00d208004491f85b08072704ef40454321e4c02be,
  0x800755013efc80141bee3c010808014d5044efc81120801d4b0009f083ae04257c00180800e75057e1c808c13d41c00e26cf048022a0860a4003004fbd400161963f800140800065061840801c0804c0f0066788074080033500f520802a040894000a020418009e08011c500464c8060080281f00de5c800608011633b35d0805e0800649032844801e096320500001880560804045001a5480528cd618028a080033d0075ac812a08000a708001a31f9501034808048070013b0813a080af09000c148004080109305d90c80200a96dc013008010c9147cb4806c08916c001a0800089050d88805e32ad14001e080dcb7000570804208016a90cb2ec80860289c00016081f1ff0000fc800e0803daf0006c880900803cf70173f8804208003373c2ffc800c0831435000064803008649870000ec810808416c003a0804ed7007b4880300199f801c8080bc0300058880780819cd300019880303e6ce80050,
  0x689e4402d8084436500007c81a821dddc0200087e2c022208981df000028801c0284a000ce08130c1002e0c801e08b9c51000088803a43044c004824396c000608007450146b88008080091d918e78805208003b908008210058d5000c08001b7010fbc80240807897008b8c800204d4e0001e08000610800095317fa50048131bdc00709050ac001e080025f080031d01a5090018080df87000b28804261b1bc001808a06c001408010f300803c80a608004c1011fa08078089748900003081a02db95000820fc6fc06480869f40038a82c2c0058080ad530001d4802008002bd0912a48030192a64001e11606000068656f40046080095500e9588002081227b00035c8040080108706510c80060805957000d9880720751ec001a08251dd0000a080646e1d3800b60805219004ce48052089247100010880120800e7d0011ac801a01b5f000067c240400461bac680006,
  0x80024100c56c802208003b30563d080260801777021db4800a09fd50003c0800a3d5a70c88012080010d00ee5c8008080023b080032b01fdcd0006080119b121298801c45936000620813c97001f7c802a08030370047d8800a08011c324dd648038080011913e844806608050ef000758801808756ad0000688072081576d00019c804201bf20002e0340bc007208028610007208092080005904eee48072080048b06def8803a67220401881b541c003a04e06000260f19dc002a080e375000380849e0d65dc00280802e9d00726c803802d3ac02aa74ee300084080103d001c6880142c710000060832b690000dc80b20800a61280e90800c1d8f0800080c626800160800d8500120c801208aa6a10000188014098126b00001080707fe9f00008080006508000ad56b001005e080049d121a1c807a02c210001e0807bd3000434808a4ef500002e3d46ac0002788a20004608068d700a794803c,
  0xa89d00022275f64002c0a1804000a0976e000560807087002b3c80180300a400401302b4000cc3d9740006080a9fd0001e0804a0801bd70542bc801c08009eb00695480ec5f53e40150080f02b00569c822606b7f002120802e0308b8ac828e08011a700a01080e208016c30031d4802c08030fd003e3c80223eae70007808317b70005408056085afd100007c803c0544e4000408005777e0a448014bae8dc00a60b7420002c0b000800121b7eac0016080061184d24880260805f5d01fa2c80040ad844006c08219bb0003b48048197dcc00141ffd84006a0800061080028d10cd410068080055d03691084ba080becf00741c83ec08026c30f590c80605f3d34005eceaf78002a2aee8c000e090ffa3000038803aa1f13c001a0807e41000310804611775c0018380d6c0024088c215000114807a0221c800728da8f40060,
  0x8001a501d958803608103db002b74807a08001af0174f880700801db30f7728830e530c8402400686b4044e080094f2d9a8080420376740038080c91f000b8c8006080b82b0002808004080028d080060d007b790008059348003a080013908004630233ad007805f85c00200801f9d001ffc801608018c10023e8802c0f2fc0000c0823321000668800a0800a7f3a14fc802a08081b300054080260800eed155644804801b08c000608005650e3278801e05e16c003408b40e300003c800c7c08fc00128f0ef800680b183800300801f0f0e7e188024089bb5b000080801601e38400500806ff1000dac81b0028fc40334080425300521481f403d3f402e001f14c00480800dbd2ef7ac80440803c8500c73c8006080378d030e6080880807aa50002d0800e080183b001dfc80040b136c001a08852800540804aed005b70807c080035f03c19880081e5398001208005a701ca7480044072740026,
  0x8125050014608012d3bf1c00280211ec000c08005a7094d64816410d62c0168080413b000b44800a080058f00799880840745e000120801f4b01530c803c0804c01006e348002080005908001cf0ac3010028080833f0004b0804a080102100406c80040800eb90059dc800e080181d003c38806c08000bf0173e080ac08005ad4ac2f880aa049604004c08003b309b5448140080cd51008dbc8520082792b00012c804e2f208000020813823000b2c803a09a78800480804d2700061880961c34dc001801995c00921ff978001e0803d2100cb5c800408019b5008064801ebe81f8001e080052f1ba9ec80140201c400280a0ef9300000c807e339ca800140600e0005eceadbc00320802d9d017d808042080909b0003348084627664001e18ccb800100984e790000188006080030505865c80060800251bd0d808054099ebbf000018801e05a6fc000e08010690126808042080028303ba448082,
  0x5d6540188080050905065481025f201000481009000048132e3000a6080151f016e9c81a00801d89026704804633bfb8000e023e5400043a01dc002612cfc8005a63ee6c007c0800463724bfc80506765f4001c0800bcf014db480840804bdd001494801208004eb05f5f880da06c3a4028208001b702188081c2080bd1d0057f480102b7a9c00cc04b48c003c0b400c00ec044bb4003c33fa6c01b0b2e22400460800ae7c5319080a20801dc5025fec80de0801475002af080300803e0903f990802036b290004c08021af067188802c080e4af000e008022080f70f00324c80381acd94000a08005d5011e988018940ff80074207f2000040804729000c18802a0800d69007a94805008037c900feec800a080085f008bb080f008014e302cb50815e033eb401ec0800c9d002804801208020470008488180031d68024a0ac56c0002,
  0x8083b900140c8072029ca8016e0800c070276c480b4080018d052f54802a08001390119e080521168d4003c090df95000054806e0818ca1002018801c080f859000870806e08001df0134d48666081ab6f0000f880429dbcf400040812811002a0c802005a79400666d00900046114b7c00422c14e00048080045dbdf150803c2ab6880264080293f002e50806e080025180fca4807608005518da1588008080103d002b8880460832d3d00024c803608002a5019200805c086439700005880121765fc012c080a60d00022c8028037f74000c08013d9023a84806001bf6c00a401df5402560802d6100657080600800095859d1082e40801cf300c45880f6062cbc007602e7d0004e09674400320801a2f0043d080d26cbb64003009ebfc00340818c97000744800c080098900f864804408000f10ffe24802802d8ac001e080b82700016880021c72f4000a34f3e0007e,
  0x8001cd02fb888006909acc00120c7468000c080357b007bb0805a08003d10049248006a6fdb0014e080059f2417ac816208023a7067950806e08df30d00007480e8080085126424c83e608006ad0085a8802e08035dd029e2c80082590fc002e08011471c6d7080380809e51001520803c0804ec1025d18806a08004e150dbc4803c08030d7006a2c805c08031c700059c80065c9a88004c15dd400024080137b0029b8800c0800b7b00162080800b9e60001e081129900157c801608037a3000738806c08486f50001e08026080766f0032bc805a08000430957a0804c08011ef19357880440d768000c6080092f01304c80b2082f1eb000150850c0801fe102154883544dd2f0000a0254ac0030038f7c001403901c007603c8b800ba07323c0024080005308000711e7c75000e0800481003bf0807c0ceef8001a0801b3119133c801e022d480006693cdc001608142b5001a70801208080ad0009248008,
  0x9e312400484c7c64000205189000760f8994003c0800a491df574804a27ed08009408317ff000930809c0800b3f1cfff8832c08aed810000a0818a0801b83005fac80b022be24012c083a12300006480640806cc7000ce4816208225910004c880da0800ec300929c80463f5da8005c082ea930002f0801c0e92f8004e0800fb300102c80260430f000340800115019938800e0800611009794802e02b2f0000208093e50002fc800c6cc98c00460584b8003228103c00d69dfab804d40800cfb63a2f0814471e36800f20800bdd05981c8048080294702b7ec80120800eef02afd0804008000b5024a5080144db2e80036aac974001817687c002a08033ad000bf880d6080033b4aa3b4800c08887cb00003c802008a0a9500005c801c26b524008c0802dd30457f480d6132348012076c9f8006c08133cd003a2080300813157000180808c08009853c1bb88078,
  0x800d81003280802a6e171c001003816c003608072a3000720804447adb80048034798028805d7880070090ee8700001884f408222a7000830801608024d70072cc80420801ec704ec0080500a6ea000820800449005a3c816a01a8e800100800c73001ed8802a0805d3d0004ec800e0855c9f0002d8801c080ccd10039c08002041704001c08007b500feac801ecaf3380002066e84001801a6d40070080021d0534e48066163c38008a081f86700012c803e08044bf0137a8801e46ea340082031b1801a008003590187a883aec7e3f401a42d4a2400be080065b01c548821e080033b24b11c800c1de33c0028080061719b984801e08002d749cf388014625490000a01b5dc0018081be2d000a44807e35d390001e489a14007e0800e4b0124f8800e08003b301b46c804e0800a75092600800c0f5d68000a080335f00813c8012080103900d9b08006,
  0x82db8900017c80b80801ca5008ea480260800565006bc081e620172403ae0372f80016082fc930000e480020840861000068805869a4e800120802e1f00d5fc80ae08001fd57db48801a080087100305c8094080004f8d11f4802408046df002e1480e6082bde9000a18800a080148d0016a4807e080001110f51881102d530800160801af300a3148038080006b08000bf68a39501f6080c8f90043b08056080108700127c805a024fb000040603a800140800257013d00806008034f100efc08004090b6eb00004880485cfdd8004a03df24003c23b37c00280f5d9c001a044dc802f808002b30126a882a28e237c0004542c1c0066088845700003080061c9134000e080033500aee8804209d98d900001480309e9efc00160800407006a68800c0800071359ac080f20800da3079124804c0372e4004408015290019f4808e02292000c008005090473a0801226c33400080e9bdc0036,
  0x800265521ca0800208027af06397c801c080038f056d9c804a096f1000761d316c004e08002e7004c68808408001a3013f808002080055108f594804e080033501e2608028087f3d5000030801a0800a1332a73c80161f6cb00014048c88001c08004a9007c50800c08182390003488072137a6c0024082ecb70000b4803e08096a10002b0807806bf20001c8ad608004a5077cc010059f13c00c6032778017608010e700b08481a20800151021d6882640834cff0001b08048d00740004a05e24c000c11e1e4003c080142101da4c80220800c2f0014888008138db80034080038b26b02080060808483000b0480200801f1b003a3c806608001f70beb58807c6a2db0001a08043bd001e2c80c64e48d00006083396100005c8232041be000da0800a8b007ccc803c080055d84e92c800a0800469026e208042080a9df0008f48014026884000a0801025357de08030081db1f0002408062,
  0x80135d00c0c8806a083e98700003c8026080959b00398881c2080309500059c8024080007f364b5c80180801c4b002d4c8006095de000280800f0d2881508012080007108000959d059d006c02513400720494700012b4f78c000c1f232400260824bf50004e8800a5c3de40116082bd290000c880d2080035f064b2c843208007db025220807e081949900008c802808015f705eb3c80aed99cf800860c689af0000048052080136d04b9d880aa0c538c014a0800cfb01ca20805e080035925061480e433cd8c00303a10c40062080024b12ccc8801e135634000a41e3c8002c0801db7004250800610a0d400523e6ca0004408005770038a880040818e5900063080500801855000a108028027ae00080081e20004608002390077c4c1941ec91400d004682400e499cd5c01883e959402d631e17801000800c5b08599880fe4c1744000ca74d4c000a,
  0x7852c001608001b7019c8080f8080151f001e10800c085644f000118809a318a5c01ee05cee805dc08000bf02785080528fe65c004415ac9400364ab048008208024dd00195c80bc080405d00baf48012100001da781c880060800577006d6c800a08047b1002cb8801808006d90593b8803e08000a302ed9c80460802f27058b60800c08d70d500001880240829b69000840802c0f3448001c08000d3072ab08020080078d266d50809404b078001208009f700c72c80360db04800020805ad301a72c807208008150197b08060080023908003b301ed1100f408319c7000378803c08031d500c9f08068378860003408082330058688024080003d040bf0807a24464c000a08003df0fc43880b4080ced7001d40803c0801b6b001308809e0b9adc0112da287800802006f80088080011b08001b716b769007abf1ecc00a00836aff00012c805a04a790049402f0480006080007103818c800409f0abf00000c80b6,
  0xc89f400d2bbe82800cc0804e37002970807408008ad0403788330268eb803b40800137d4de20802e083aa5100054c805408184a90002ac8042083495d000498800614658c001402495c009a1848f000860800aa90195d4805208162d10000c080240800119080037106d219000807ae280028080febd0005b8802a0800e1d01f5cc8036056c28001e08000f102fa2480063a0110001408295030000c8804e1ededc00840803feb017a5c80120805dad0002e0801603d02c00262f80b801680423980106024edc009e090a30039c081230b0006f8834608001df08003970352150026080090501dc00802a08002812017b480040803d7900714c805a8b6a70003c080277f01e648805403249000060987b4005449a8ec002a154c08001408002e7004e20801e090d1c005439a1ec00420804205017bd880840a6d90000a1a1984002a2f4d98000e,
  0x8008cb976064807e6c7978009a0800dbd001bfc80f0080170902069480f608014b7022ff881f89518b8001a05e094001810d9a400ee080005904a718804a178b0400be080011500f888801e0895740014445eac0022080127d004710800c080089f0155b8806c0bf880001a04338400360801b91005fe08036c4ed040012030bb000d0036090002008001cd08002650234b1002a2913d400a8080048b00c92c87080800101016bac813808016bd00389c800a08032f30094f8806008018eb0021d8802a080061104644c800208001d31822608006375f34000408004cd0d6a1c8042080fbe900013880149954a00004080744100706880740b9450001643739400660cdff80044080016719e01080520803235000d74807e4697d0000c01c0980078075918003008042dd001788802c0802c3904a2f0804c08007b501fcc8806608018a700cd8c802c392be40004,
  0x22a1800185ed2b80154080161b0736b0827c01e6a8015c08006d9002b808102081dd3d0000b480cc036174000e085eab3000278800a08000e3231bac801e2d9eb80002081a2810005b48054087cba900002c80304abbac006c0800eb100c1ac808a080076100908080245899a8003008000c5080017f23e019004e08004935e937c80ae089df7900002080b80b45700146083ded300005c80b2080018d451f808006080244300216c800e075988000c08007090059c0800a06d4dc001a0800101024a18808408000bf080044501f691001e2952f4003c040cac009408006c50033cc81d6084ff8027402ec80004a0800101080040701027d002a09443800400800bc30033d8803608019b50011348014033814000a59f910008c0f3dd8008208071150008c48032b773f00226727df4002608008a500b7e8801c272760000c092b08008c080006707319081900800107080063d01a311003e,
  0x2877f000200819b79000f50800a493af4002608002c51f9970800408048010118f880300802aeb000528802608086a70016cc8024051de400900cc7249000004803c349714000a4de63800389b09f8000a08389a100027c80a8060a1400e60857781000158810c0809b6300a410807aaa680400060800d1f0031f08010027270002c0716c8004605c5ec00920871cab000068804e0800515373c24807e080ca9f000fd0807008006d3014af0800c0802e1904009883480cf888003808055850041f8800a01f3bc001a51e6b0007e05611c021608048801c66e865c004208092b900eef880740800e2f0045b08028200000586bb608030082b6af00018080c864d1700106032d0c004e521b68000e04554400304ed414000a4418580026080efc30011cc80e8080034737e204801e0802b270036608012135dd4000e0800059080008303bd21000c,
  0x84836b000378801e8b119c000c080754d000474801e0ceb080014080b9470050508004080085902491880180a59a800de080044500f3848012080143b0590b8801e080120d0d57a48032080e90b000238800408002a50091b080120800b1122d45480360801c45002be083d40803d430185c8801868151800040800823002ac0804e08157a50003fc803c0800f171bf2c482d008003a90041dc835618cf2000041381f8000204e14c001608000f1015618805c080052f0114108004080383303d9388050080100301622880280810d350001388014054170000a08000b308001cf05ba6500360805707032c1080020812ca30001348004080889100066c801831215c0080202b8c001245f2b0003c7a3af80072432e6c00c40807a6900150c811017eabc001e08002f500f3708156080179f002a74801e080cedd000d58821a080189d126a7481680800557211ac480440819e8b001f9c84b4040be4003c0993f790000248006,
  0x83150d00016480640850a5900009c804e0800ddb10f2c08054bec158004e14ee24000c2c064c000e0aa1fe100000880540801bd9026260804c0800f6b042768815001a02800260815b150029ec80a840ab6401120ad89801b60800059080006b06c27d02be0294c001262192dc0050050324003c0804bd9000e2c800c0800ad9007abc80342607cc009e6144a0005a4f2e14003004445c000c79db64000c5953640066080bdd1000dd08018152da00006080283d0a5c7c803a2d0f60001aa7a1b400400f9da4002002e03c0060080018d022484801c14cdcc000c080303b03d4dc803203aa4800c00815bed002bd883121c745c00220814ebb001dd0806c080086904d148800e080864d012be4800608092cb0019f082280800d3f064040832a021d6400600800d79038ec4803410002ab0107ac800e052e880006080214100521c803a,
  0x800283007e2c801c1da8340048080006d08000710db81d002a020f70003e08051790065bc804e08036e90088a88034083506f0003f0801208004690cb484805c07a6bc001c0802c93000aa4808a0800f07003d6880500475b80022094a04008a17319000122b8f5400200803b390003dc801633ed60007808000c5053130801808008f90d1e808002080003bc0209c8034773dcc000cb816ac004ed5c2a000120805ae501a61c802005fd8c002e07956000060800167080784800616b7c800aa0f3ebc002a08032cf0846e0803a08002ef00d1c4800e5e9a3000600803c350596f0822eda128c062e70f2d8000c0800089080020b02e441002a0800233007a64800e080005908001b705a89100049d55b80026c335fc001c1f752c007a48283000220810795003fe4804a084bc7d000098804606f6cc0018023844000c08013370036cc804a0c24d00036,
  0xa1dbe4001008005ad03300c802001e9ec00160800119d55e68802013784804ce2c122400120217d8001601c7940006080008301f590804808001df0a1a0080740802c770061b8804608000b303ef4c81827c2ea801da0c9fd4004683eb78002a0524f4000c081b905000f6c8084090f54001a0803d3300abe080a2081f67500007c804cb669dc0018080003d080c4c804408000f120119c800408001a50b963480361f666800ce0524bc025c968ab4013a03799001c8661e40007c08000df0151688084080017f0ce4c0801a01f9dc0130076ac40026078ca0006001c060000a0c6204001e06d7100002080b1f1004ccc8034433fbc0006c5f0e8000c0800aab0cf6c080ea0302c40012087e1ed000048807e0819955000b1c80ce05549000303104f0020a08002cf022d2c84c80806d390056d482a0,
  0xde9000038160db0003c1ae9e80010108d0800c60c9bc4002c08043eb0072ac803c0807fb500629c819008000610341c480c808059c0034039084006e132ed800baab7afc01360801c550019c88104080033749264081c00816a9f001d40800204bd840022c00fd800120671ac0048084378700026480140cd89df0000048024403e040064020b5c006254050800fa9afc1401040800959001e7c818c080187706311c825603c1f8005c08052c3003e90800a0d3764001263f9180002a40d3400360320d8002e02fdfc0008080511700a6ac80160800d2b001f508036a5759c000c03fbc4001e01a8b000320837397000424804608008e90bc52082120b0cd4017a080de7700024882860802c2304122c8068082fa050000ec801e08006b930f490800a0802b6f0375cc8078b10ad40002b59c58002a,
  0x80944500051080480803ba7060780800696d23c008c07e25c00e4236d3400e8094f5c00cc08009890089ac80781fe0fc001a03d838000a07a544000e0800067080043f05ea69003c096f4cf0000208030371000001e0803bcb02cb8481ba080015b03a8f08114082ceab00016881ca1f187c00fa0275a001046f9fb800420800af300facc805a11902000309d5b00002838cb5001200366f000a4132f98007c08000a7019770805c2ac4e800285f953800480906d8002408001393339308038080388f057aa08058029b5000980802b8d00e800806c0806929008f3881000805c801d00f143800b20e97b4004a0808015000a908024080157d0e8c88826e071e2c00d80ab8340048080076107c9d480080825caf00012480040800d8b0ec49c80a208004c18c7e108014080457704f9a88018080b639000598804008000430e5668827c,
  0x30af800c608057d10003e48008080025f00611c80120802ac50079d880466dbbc4002a24b8c800c6082711f00006c80605d1bfc008c0804e4f021ed480ea0804c8d000d3080d608000c103576c813e08017630b6f58804808045e3049ba8805c1d5300002e08000a708001cd027ccd005a08074e700ad7080f00395d0006e080067f10999c817e10c15803aa08036cd00f17c802808cd0c0002697910000c092fa80054080006d080044504537100105ccdf0009601d6ac003214b2e0001c081b27100022880f2080099b02328480d80912bc009438112c0002080082707a5a880b408019a30008c08046080048194de1480020801349058190803c0800dff015e0880281f6488001a02602400662acda8001818f1e8000408d14fd000030802aa4586c010e024cc0021c03847800840eec80002004ea400100080025f4c6bc0830e08009350147ec800a,
  0x8388090001e4806608009350498e0816c080feb30001f8805a259d04019e0201d801bc1e5b20002a08005956800f4800e080289f0c7850805408034d3004c28804e240c340016542e80003005442001160807c19001dbc803401cf5c00e6080043f48b840803a0800b2377d3cc806829fa14003c0802d4904ebfc807e0809bcb006b18825e08026530295ac804c08022db0099fc807808004255d977480c2088f8df000040829a08062dd01aaf480cc15227c0012080962f001fd080160d3ee4005a67c770007808007790eb0808030cdf1a00002080be8b00095c80040800e6b003894801805ea1c000c603e04004e0800313356f70815c0802a4f0ab97880d40804c570006b0800a0800bfb001404802601a090002a0be624000a081bb69000228805008220810008c8806c66931004c80800355014600804e081631f0000a4801c080003b080049d04bce5002a0837add0002e88002164b4c0046,
  0x800b0317cba4802a060f60000c08179f5002a18802c0800f172f13d0800a678294000608164750001b0803613b0fc0068080105100a09c80a2080b4c1000770803a080058f00a5cc804e49b6000050081a1a90000a0800c0a88b570000088028081f26d0006a88044032b900052080808d0001d480061ea740001e080346305ed3480180800653080067900237d0062bfce30001c080a29100022881220cb38c003c081553f0013f48432456178000606211c00ae373850003a2b5a5c002c268754027c01b9f4005a0b790800a20815f3d0000d480161d2cc8005408016db0e2140809c0800b9b2293c880562d90c4001c77d5f4001831cfec00a808001e7140d84804a08024af09601080240808fef00228880040692400012098394004208e938002c080235108eac08034080d27f00328880182ba44800a20802ba300549c804e080006ba2bf88806e,
  0x8001390dbc908008060700009c0801fff146cf8803c0802a5f003670803c4dac280018080010f4305988066080365900b3ec80045be18c006208218890004f0811408f608009c080079d1a03f0801c7b61080368044888000a4d58cc00600802e5b06a554812c080009509e8a4803c23f15402d008027b30d2dd4804ab9d190004208005d500ccec80040777b4004a05c510003c0808837000b98800c8fa020005808b62730000308020226eb000700801087013f5080b4080575f00cbb8805a06fd14003c08021e9006f3c8056080107317b630800c080274d007dc8801e080660101d704800c08907d300001c80123e7880003408000670edc48802601a1940048080baa30060148060070c1c004208002e30148d8807c3fae00005046222001b0026200008e080220f022a34864a08019a9005470801c08000e3040998802064aa6800a8084155d0000c8800a,
  0x802da10005c480960803be305c460800608008690022ec8014083db25000064801673c5000002080040f014e94800a081ba070016988096080fd6f000414803c08001c102eefc80300812f4f003dbc805c1af65c001e080205f007c30802408007cf011eb880160810421000ccc8030080c9cb00542480260815647001190802408000b3036118806a7b8bbc013408119c06d2080fc37000268801202ca44004e08010f300b798806496fd20005a08001510137f4806808035a107d914803a080116f060828803e084bb400120805d95004048802e2428bc0048057f6c001e1fe9600018080377f0009308036384aa4001a2fb8b0009033a3f0002e080028702cdfc8030080299b03fe4c803c080810d00039c804408001755f4bb480be081a07b001ab8831e0803fd30009cc849e5ee0c000ae03410400361f1e080072080434f007cbc803e0e7128005808273f10000a880140800a630023c08058,
  0x80663b007950801a08e78c00ae0800713027080804c040bd800b403d08001fa09f0319000014801e12f2f00130080021d014430800608000d33e0274804aaf5c10001208012af004654801c08001fd0160bc801e081e3ad00061880660806f0d00eafc8116043e40015c0800f070488a8801608005ad00ee5c804aca2ce8022002dd6800540830c8500036081be08005ab044d8c807ea2545801d4080402502b7c0810c08015c100e088800c08002e7a518f0805c0719d8001e0800f59051ed48022081937b000d3880240800dcd025050802c431cd800280800be1001f0880660800611599124802a01c338001e08c724004208008270628f8802c10267000169fc5dc0026b53418000c26bfa00238080668900099087460270bc0006080158f030ea8808a08e5c4b00004480240c3301b000004802e0826e00050080520901a5408082080006b080010d77bf1500020252980016,
  0x912480098565e58004c0802363001fe080201a7fe0001c080c3c7007ff8806e08001850167ec8016080b52d0025e080240494b8048208326402040803637001a1480460801003048fc080140803dab016b28815002630801b6a04d6400122b5368004608017d5005514800e7ec2c000283e631000120816a51000f54802408016e10206c480061c3e48002401b7b000360802b3300129c801ab191d000cc251f680088147828002c02309000b208089fb0004a4807ea0b15002040737280026029fd4002e3ae900003c0803c65006ee8804808000b5080049d0227b900028fe7a40052108ed00096084e75b000204839e6cfa48003608002d7080058f00b1ad004c0811bd500099c805008021b30a4b648126081e7b5001378801008017e10069788008131c480024b79b800022028e6c00783131f4000c08008290040ec8012,
  0x8db46c006007847400fc08005110092ac803ca0007400b00809299007fcc824a12ab30008c0806f8301ba78801e43fa2c008208212a1000648810a08002ef0a4164822e56525800ba080985100bb9c806a0808249002580803c0bbc38004808020c30207a8803808151b50000f8802808003291b71e8802a0801c8b0718a4805401fe9c001808002e7014ebc80548fa1a4005a03c030005009f9b0003c03ef68026a08219130005b4800a228b70000c08169570000a880381541d8004c0d7df0003208045af007a9c80120aea2e50000088016081a533000abc8024c9f93c000c02a21c0026080044f014a50801c1e52c8000c08006854b7da080020801cb5000bec80a8080038f08004fd00c22500fa1000011b9dc7880aa3283f400b802b22400541aab6400749a1c9c00580a406400120800a63010d10803e3be2ac001c600b1c002a,
  0x801433002610800eaccaa40004043644008a08060d90025088098080121d36a8c88256080006b07112481f2036f48035c074fc0005a052384004208008e124def880580923593000048803c080277f005ee080f2080b609001cb4800a04f8d80050080097107a6688010044e08004e080044301824c802408009594a03ac80140806df70105ac8040080e89300156c80060810639000cf08014080c3ad0005d8804202d7e400ca08001390210308012048fe4005040f9840066080772d013ac0800a08015490066248218080180726c7d482320800fd90caff880202071d80088c25ba800562fd9ac001008001af0196a480f201c5b8000c2c558000540480b800360800761a9241c8066089c7e10000208300286b2000a8080fd6700587080700800f311c55d08002d629d400220800f5b00676880200db8f8001c1a811000600800359065a308018086ac00006,
  0x41b7c0064080071f004ac480320801b55002878808e042b34000801d68c00660800397012ad08232081fa470001bc82a8967004002e9810c000180801b37001a708038080504500bea08030a6654000b4080024b007f188052080020b021ffc80b608b9d8000c1025500024152c780034080006b08000a7039181018c08004a305c568811408260c900054080ea0800db70178ec802a2b84c80068d283480010083942b0000788050080019103563880de0800d8b104044802408000d30800469014375004c080038f027da480b404385403b46a9ee400380800977108d3c800608000a708000d308b0a1006a08afda100003c803043dc64008c0808c470124dc801e08002cf0b102880480d70c8004008003d7028458816436d940031e080763d001f24810897f894001c0805c75001be4805a080040f00d368800808003a112b198800a08004930e205c805608008c3004e58803c080157f000a40801c0800c73189f18800c,
  0x47be94003c053914001608018fd004710800e0800565003b84800c0801025006554803c08012df00736480c60b45b4b000008809a2615ac00c80bb4b402bc05f75403a80806d2700354c801401b9ec002a08003a10163f0801c047e98004208044c900035480088a5ef400100806f790029c48042080325900c1e0818c081437b0019c880200800f4d0068a880d808083650008a88046093702100000c80360800fa30079208030080017502ae40800808026530010708004080493d002028807a028bac00180822cdf0002548028134784005a0801dd7000900805c16bd180018932648001201e54400d20824d910001108292080010f080021d09a68d01200801d3500a434801408007cf036f8c809c0ccfac015c080074500b07481ea08083e7000900800c08130e1000198801a0800fa1004f4c807c08d46dd000024805a0800119080065500f589005a51210c001208044230052b08050080042d027110802e0806e9f000ad48020,
  0x8380830000f480222dc048003e08005cb006eb4801c08071330009e4802407e864002408024a10047f48036080018d08002dd043c69035c0297d0001008949000a8083681b0000c0802408095bd0107b880081faf38004c08001bb05e2f0815802b6a003000802ecd004f60819e5245dc00121baf40001e0be9221000004805a2d2d700034080254f037c98804208003b905481c800c0a34dc00060819009000240801a0199ac006c4d2eec003a080b6570012c0801208013df003d8c80141360c4001012f15c00544cc7ac00600803eff026184805652d14001180804db30127508386609c7c02e603244800bad3098c0120aed89c001808004c10380c4805a080183b004fe080201da02000180800251080026b01043100b40802047000908801639876c000208021e50103a880303d0fb80028080036d005c5880267bfcbc004c0804a81001a348008,
  0x8019b1000ca8804e080a993000714800c080747b000d5c805a080229f001c2080480802b8d0007508060469950003260b32400d60800db74f3e008014080103d002398802e0802e330945b480a4080d021002da480340801c2b00105c801a01e02800040807fcd0084f080060800565014ba480140805b190051f4801e080006703a66081c60800acf00432c80086c022c0084080079d01d41480060801d4b02a49080a2084e3c00160800841133b0080180800fd1009c308014081ca030000b8802e030b7c0162080420700073880ec22ff3005eec1abac00420800853001f10800699851c000402eb9c000e089469100002080466159b4003008028df04bec4805004c39c003a028860000c080003d080032b099b89001208038710036fc801e05cad80042080119b013f448062080096b24c6208030385900000a08000e32b401c800c0b019c002a0800ffd0646808014080193305f9a881c00a29d8003e,
  0x66c3840024adf12400020a040c5000010804c08017f3001c6880500826b9900050880062f2804006043de9c009608099e5006d6080180800047080004925bd71005a46a5f4001e0800fa10061408040080d9250033c080320801cb706599c80041c13c40014136a2c00e802766c006808008832d0c4c81e40868615000084863e4d4ab8005801fed8002c080026b00d9c080108ca8a000240801a17040848801808000e500fd68802408001f73592e0802620c4bc00460800151080028101b7090026083e96b0005b48018030f8c000a080229d000b8880543f8010001e40a28c00140802d4300055480e217fec8001e0900201000054800eb54530003c12bdb8001e08a23d10000748084080017f21ddec80160b88d800e408000e30d002080fe08001cf00f31485aa0800e8730ef1080c208026f5000a24807e080254300c6d080180800043080017f16fe21002a0800a930361b4804608000c5115440803c,
  0x100000b2d3840808a0800b150742bc8024080100f0604a480300be8cc00121d89e0000c08e9c801be08bf34020e6b829000180800b2303798081500803f6500a0e08116080041900efa480660aa47510000088186025a1400780800d81179b9c8040080019105682c80840816df3000a1480120802d710005408038b8d09001980802cff01f4e080340800cf1029ad8802c080ae0000407c698003802a628000a08005ab004b24800e0801a05056cd8800c080181d0148a080040802e5b02ce088020080079d0185d8807008a38a70000488066bc952c00900e71a401082b2144000602ac3007080801421002d60803e0801e0b0286cc801808013bb00d2c480121585d0006408000a308000c1bbc27900ce088ca8300004c801e0800fbb01bcd0802a23972c002a8d270800460932dc0014081849f0001c480127ee690001c080007f08001150817c9007e0800a49073074803c08099cd00d37480b4,
  0x8006fd011a0082f60802ba304f3b4801008022bd0027b480142eaf740078081848d00182c8010081846f000abc801a0800ffb00ed58806c03cd9000f422f7880002288fdc001808015d701d7148046080029300e508801808004ff01cd8880780800d69008cb88026080be930033f480ee18cb4000141071b800240821d4900149080100c34b002fc080279b014558802e9dd3ac0014080eab30045c480a0c09aa4001e162948000204ef4400821d9df00024080b4770015a88108080337f03ab788008a68a88003408003c70d3da08050080015b0433c0810e1bdabc031e0203c800280209b8001e080074f192bac80123c11b800320803b03010dd480c0080061f6d3ae48016114ca8004408065710006e0801c08173e3001a8881040806a910005e0811e0887c4002403564c00140800ceb00292c800c0d3ebc008a5590d8004e0806c05008b648016,
  0x8003350469b080180802fdd008dc08080080006d08000df184f41003461e3a8001244817c003c08015111fa484806e2296a00006085bb2900007480480800d130272a480527a7960007e09da340096046bd800184702080044080690b00fdc08012022f340078d5f97400041dd5dc00320804e95000940805a085d0fd0000ac8118190f740008080cd3100116c800a080022d0d8a6882ac08015170fd560814469571801100801e01000b6880780809f9100138882b20801e13000d3481200807b170066dc805262ac0000c20813d9300269c8012080500300134880061282c4000484abe40012080015ba7fb20805a08e83c002c921034004008021f50a6314801808004d50171e4806e0812c1f000ff8802808067cd000468804e2c26bc000e080dc3900128081023b065c003a088c9800d441f02001ae3c1b9c00a82e0fa4009008001cd0142d4814a,
  0x8000c707fa0c8046082148d001038806e069484000409e7fc006e08032a705cba88006091602900004c804608018131e94508032024d54001e08910f10001108042059cd400541b6e2400169d2d08003c08001e73a16a080ae04227c0030561d44015208000c108003c7054c41019211dd24011408063c10004f4852c0c08c400f2080060d00a748811e247e6c00080ff964000c0317cc000c1d75bc001c49212c00660806ceb004608804e6377340008081aec1000fac80225a66d8002a073efc000e325958002a06bddc003036558400100801445040f8c804e080007f11dd6880065bc20c003c080ecad0056dc80180800dd300a7c4802a0802329001da080920800509002bfc813601d1f001100835ac700043082140801c2d01b978804a086c31700014c8142080020b9cc570805008006f11094b08076082badd00015c82e4081dec100020c8016,
  0x8000e5029ac0801a0803e5700869c801c0800a7f006d148006046b48002c08031a90572f0800a0800665028c748038459acc002e032af0004a0803bff00121c804608ff40300003080120689c400bc81ff4c00041d0f3400505ac03400120800c6d4a84d8801ca122f000120818bdd0000fc807413bf04001e08008cb3ece2881e6080246b00123481660801b9d03eaf0802a08000890283d48582685b78005c080a1b70054e0800c170878009a021b04001408825fd000034803408010b116be94803c08016db0038048026080003d07b44080540800053073598801c08000a7257a608018080e8ed0041d08012084c66d0000fc8026080022d012d40800408000970f175880260212d400e8081297f000c0c805a16b55800ce08bdbc00366fa4e0002808042430027f081460801693000b5480960802755000a2880180813b0b0000e881d201be0403560fae08000a080804700deb48068,
  0x7ebd9c0104055acc005a08027c5089d08804006bbf8005008137c9000998800a13ae8c008408012971dc694800c087e1bd0000cc801e07da4800064d16fc002a08009f718c4c8800c0808ba3009db0802a6e1c6c001a27936800300800d13058fb880360ce86400601c9fdc007883348c004634ed80039e08022670025c4846610141800020e047400b4080a4d5000aac801e0809793000fd081020803847003fac800417a47400362750e800020802f7d00e07480040801741124a4c806e08007cd006650804c0925680008bf9498002208210c7000084803c0800295051f84801e31c7d00026127f3c000408016ed07188c8104080014b29798c80784538cc00100836eb300029480120800059080042d056ac100480800d870946b081740800c31009378817008002a508005bf007919047208003a16f8fac81e20521c0000c0809a55008a588006126e74002e,
  0x801529005150801c15a9380006238824002a0803b80090986e98000e0198f40006080263b0481f0802820d900002648d694004804c5ac002e1270c8005c0800fb5019f3080100800355020610822a4f5d04043e246d6000f40263e80020080cb09000818802e081f2f5000384802a080d0810001c8801a0800f17007034800a080671f00030080027bac3c004608000170800089250ad14036080065301a274801e080031d2475d8800601d9ac00780a3584000e01e530007c034a88003ea6a4dc01c607971001040810b9b0001788042080035f0de8b48046bdb5c800500800fe901088883e2080010701fa1c8012080015d01ad308332be6d740054080302302db748012080031d011ce080102082c000480803b1b0013b0805408000710800161036ac9001a5a0974001c4ceb6400060804a89003e70800868d100000c4b9a18000a,
  0x800f4326ba608018080065b12d07080100870a0f0000f0803208142bb000c448030080067f002dac805e047b50005a2e5dd400de089277d000060802c080489700abc88642198764001c0801e7104e98480780803f5f01512c801e152fa000360255cc00060ba1c800240514e000423b1ec400f0082e895000294812e08020b100256080060800cb501169c80180bb834002a08011c502bc90800608003b3037ec4805a0dbbf0001e29e4ec005209207001025256fc00360800049052b0080060801517038f04800c03db0c002408000430800829052735004a0aa200000c09dc2800d01b958800c608005270032dc813a08319310000e8816608003cb110484803e080059f056f0080f40800185102e2880c202d184000a0800025081180805c0a64a8018c08134ff00145081d408012410035388016080094f0bee24801808bbb65000054805a08b9bc100001882540806539000af08090,
  0x283e800120328240046090968d00001880a208000590591b4807208000e508001a301137100126bebb40008082eeef00071c80520987903000018809e0d8b4400c61bf7d004ba0801e3d00887481e204a21801e008007570027888036080078b963c7480282bd0c4001a176218000a06a98c00122f025000660800fbb01ad9c80260806a2b003988802a0ed3dc0082080007f70ddc0804e06b7fc0038081f159000b84801208105f50003d0808a1fcd540048089f5cb0000348016085c663000240802408027d1000f78813a0806dc100394c8010d85f04003c031d1c000c596cf40140050a7400b40542fc0238080009701f02c806c08070ed00024c80d20800025080016718870101620800be9010e6c817408004550f8d9c831403bf8400120858855000028800408002a51c5900805403ab4800020800161012a34803016c03c00240b4f1c000409078c0002,
  0x54114009008000e508a81c81460800107013ab0807608001eb019cec8356081612700044880280800425d67538800cb9e1d0004e080e657000f24803ed45c78002802c868000608039fb0040ec806c0b6c6400025972c0001c68d01800ce0804d6b005f9c8076080015b010080809e48001c001875cdb4004008188830000cc803808034f10006bc80e20db420000e0804297000d6c80060802fe7069ed88202080051700b814804a2d7e2000520800089061a1c805c0801aff01ad3481540801e95001fd4855a08017ff04596880240888a000286cc330000c03004800268c2ccc00be0803bb7000ed0800c08014d50206e8800c080490d03d440806c080164f001e78804a0836fef00022c817802b94400fc16e0b4001208020e704576880080800a1306507880480804645000578802254cf84000e09263800280856ab5000048807a080078d1478b4801874c9740006,
  0x80017b089430800808000df08000ef07cd610016705174003002ecec00060800757399768802c0830271000650801e4bb98400820d0b30001a080121f0012c48016981570011c082a02f00018880282a3d3800608a6588003c08001c9218e508018146760003208054f70016c4803608045ad003290808208012b92b344c800e080e0f90040d0802e080049d00402c802a0800d850012c080020824bc000c08445c90002ec8006081a543001a68800408218ab001170809608003e50a317c80b008016c300501480ac200000771561480a80800239045d4484c20800d0f001ae880d8030cd800083a9ee8001e0d579c000a08003f1080074500427900d408011e70593208088084c3610000f08008080139f0557008040844080005a26cc4c0098081e67f00137c806a0800737319bd881ee31eb44003c08461050002d4805e08004271047d880140b53d0005a2a57940022aa5c98006e085a1f100023c81c0,
  0xd1feb8005409f3645000010802e0421d40012080002f097ad080140800d3f0025888052082697700006c80421618e000de041db4001a0811221001c908006a11eec0010080232f004c2c80440800ffd06bc3c80480bdc2c00300855e3b0000ec8150026bb4077a01b0b800a208014bd01ce1c800c064504002e08000ef08000fb06ad41000c08000c511578880720825e370002c4801208121d9004620805c0e8df800300edd48003c319fd00096080e951001d84800a0221d0000cbb8018004203e63400480800ce3025e6c8014080281b0008cc806c08053f5000604801c0805149025c14800c0802737000d5c80900862a97000024803c210d74001a0df5e8003a338bd4000c080046908523c800c0800089080029506e91d00260800f4f017ea880e809449b9000018801208145130024cc824e01c3180004080009502460086780345300018025fe000260a58a40052,
  0x80013d08003a102d695001e08405c5000088802ed6d5bc007a0813b1f0016b8800c7d5790001212769c001e0801b3700be9080466eb40400c8080222100473c805a0809e2d000ca0801c25bc7800080802fcf001738802234460400c80d2f0400fa22845000aa0866637000074817809a2e9b00000c811a3dc818003e08056f3003844801c0d10c400681014ac00107c7d9c00080804e9b000fa4805a0ee55000065bd40400220800b570ba2a08032355e34008e080010f08001bb04272100440800dff0010a88016080006b08001cf07dfdd00364605c00006c928a4002608031030034e8803c0a6b657000010801e080483102e09480ba08001b755e440808808002d71851f08386232c6c00dcd76c4c002a033cd8001e0f4be4003cac92e403ce08012b302a118800408023c506f6c0803e08127850011a48046118cc800244591b00002080159700130c802a,
  0x801aff004d7c801a0800db712b9788036088f4bb0000a4802408065a50004fc80820801c330074108014080007f2661f8806c024b500006080127d0c62ec80840c7c040096919e70002876df4000540849d800080800751040fe880705c38c800440818200006242104000c080096b008fd48090083835900005c837e58f0a001a4080166900f0e8803c080248502c3608070080009508002770b6941004408003fd23ec5880480807a0f016fa88040080048b7f939880560803a51041e2480043b0bec00301d24c4000c715be4002c40742c00400307ec000c08009d90024fc8006080018d736e0080320800061080020b02667500b4080b467001dec8028080001f0f4c2c803005d03c003e08001670a5898808e0800fa10064bc82dc0800e21284a6c80ea080002b080011933b5e1015008000ad01d34080260819345000d64811801d1cc027c080305b00162c80c209d9880006080013308003d104861d0006080cb29000c10801e,
  0x8165010001248054042a3c014e080010d080022d024dc9029c2571a0005e082950100009c803c080b9a700414c80123529c800020800fd1046bac800429e50c0038035c8400820840c790000a8806001de980036080db1d0006fc8360080044310590c807a070e680054080451101f940801c0c8e98004ed99914009e085b8230000708064080015d08001a3015ee9006602063400140493040072080030514b9908022375ccc007a0cc2680120c111380054081fedf0002f0802a0a4b04001208068990002d8808e8011bc01ee08021d70c920080340800d691745588054100001fabb5b0804e08014d5000e9480ba76a0a00426d3ab44016228adf0004221f62400020800f25001d18806655c1140028083febf00006c8024080012508001c100c595000e080ba290002488040080b6800a412d00000480803167019450802408035bf004e98804e0942340028,
  0x804531000e548004080af09007d7c80140800d2b00e42c80881c7dcc021e2fa96801f604262404a608001b7363f2081146247580010c04cf8001a0800cb301627480640803f65013ac4802a08098410006488014080069dc8d6a080600801e8f0009e080160806ac90035ac8002080217d0151f080840800757002278802204125c00420801cb7000f60804408091d90004a880a6080035b05d57c810e0813711000330805c080074f00336880040800301080091d004c51005a0828907000234802c2e9f0400242eae9400a608864590000f0812e08003a9027d2483a0080177702a864806c5ae91c0002080008303cc588012080a7d700b9748034080018d080028d0115450152950278024663775c008208000a70800161025879002c0805ffb011380800406ebf8005a115c5c00141838d4000c06ed5c00042339c4003c082c20f0008048026a3878801060a1d6c00900805fd5002574803208001cf00f5388006,
  0x800f4d623e2c8030100764007e080043f06f7e080ced6e7c40010129e040014080743901bf1c809008013270b0aec8018019a74006608002d701aea080180800443080059300b411025e080024b38136483b80801ad505e22480020807efb01750080040800c310850c8804a255a34008a080dcb500703080340809a2500280880200805083002b58802203cad40024afe41401d0081846700023c80820810e1d001c08802a08018c7022614803e0801639007f28801c03ac50006c0800949153c78802c0800dc97eefc0801c042a68002627875c003406165c00680804be500061c817808007e10bf43c819a08134ef000460803c0811de500020880a03ce8f800b60763e4011a6c668800a63a6f740008035e3c004649176000540802bcd00790881340801ba70039d080160802e1f000c9c80122de4c0002a08008410129b48002025d380006080b9e700a244801cd7f0ac00c8,
  0x80588d000438801208058ff01bf0c800289d190002208015250b5bfc8012080033b08008330050b9003008003f108005cf0067990026081fefb000464801025ae14001e55788000600369c0001e080026900bf04809e07fa18004808bdd0700002880ca0e6c4c00f86dd7c401480301d40014097e44000c0804aed02df6480ac0199d4000c0b706c00c202c05000709d9b300030085ca4300009080b408007eb3a396885541f88e00016080477100a65c800617f0e8002a0e340c002008038e30101ec803024d5a4004e557558000a07cc2c0062080134500128080240827d6100026880420b372c00ee05770802404aee48000e3b8f3c005a2d15c8000a0806295014a6c80560802f4b00e4b8802435f980003008008cb0249208034295ba801b008013bb0040688002085617d00002c801cb6da5c00e6067c7000ca,
  0x276f0001e08374e300038480bc0880eb500014c803ca3649c03600800fa7042dfc804e0800af300c7d8803a649a1c0066080005303ed78804808000e322a2f8803e082bcfd00007c803a0240a800060805efd005b448002a886f8006608013810f2adc803a0aea3800180d555803ba081fa3500036c822207b09000060f29f400260b67f800160802351006aa4801e44c370002c0800dab07ebc880300a21d7d0000088012080111500ae74800a080050b1f7e808102966474002a080124101c4588018059b0800440201b0004c08001a500a0f8801808026c90006788014246b80007e080010f04caec802abdcb3000de088a29f0000f4800c54755c005a08061cd01e7b8804619515c01580807e61018464806004f9cc015c2b42b400580811ccf00189c828a08004cd8b4cf0815c080103f00113880d801c058030c080ac09003f5080224d43cc002a,
  0x802f0b008e4c801005505c0032019e80004c08db84d000078802c08000c1080016102357100360800eb107fbbc806608068bd0031d8816608133bb000594803e079a9000120d58ec03900828a1100053c8406080041909984080c21127ec004c092166100003c8020774a7c003c9eedfc000a0804417005358801408002d70f1c90801603e7cc004208045e300a50080086ca1900010041790006c08001eb00cb28808c08297190003a08094053a48003c08004077182c0802c08231af00008880720806997001c04800a08001b70124b0800e080298304c804801e5623d80060080094f279ec8807208001990095b4800a1dc16000e60800c6d6dda4c800a080050900a800809c0802c3500055880c20eae3c059408000e501a374805808005bf00f87c8018083a5af00005480120800c2f81a8a8800201ad64000ac47d00000808010fd006a90800a376af400305ae3c4000232c9680064,
  0x87c52b00008c803408002a51ad4bc8002082c70d0009c88030080078b05e828802a2672ec000604ac680054292a00009c599c780172020bd400fe0a8c3f700000886a808028df04721880280477d8000e083f85f000214801006d5fc004208001b101a6e8805633b864001808001a5080044f025d5d001026988c001e080002508000b5c2f3d1003c080810d0018d880080800955001fd88036082231500040480ba080013701e8088028031d28005606e7d4004c2bd61c000808042f100040c808208007370f0e40802401ed0800360f97ec00fcc803ac02a611a3d802167f2864044a08006cd0412f88018055b48001a08006b9060ff4800c080421f001264802403d094000408000491519448030080141b000ce48020d7542c004e080092b0732808030086ef93000020804208078d30003a4801208007eb08e298801ed4dd04001e0800223080071f00850100340fc258004a,
  0x131a2800760ff80400860800209052400800a17f1840012080016703adb88026904484002e01e060003c0806e9f006c788006081ce050004748012060048003c08039dd022e00807e0807f13004a64801a080cfc5008ed088283ef98000240d3fd8000403a5f000867a6f8c003a0800a61001590802c024148012a0803db5010ecc8006080273500076880489beb78001e08000b308000f10af71d0014080007f01d1dc8012081143d0017608018b602700034070cf8001a0800a630078dc80545bd4f4014e0323100086080337f000d1c80a808001df0373fc80182a35540024087f6a9000104859808261110002f4803c0aa3cfb00000c815c52128c001808021c7000c3c807819092c00ba032b68006c0839edd000090803e080758b0005148022083a0c7000210800891efa000287b59100020208990000a083111b0000e48068080603700c554800c,
  0x80002b08001af38bd7100968ed7540008077074000a0800959006900800c080a32b006bb8801e0909295000054801e0802b330105f080420807c07004ee4805a081dcab000828807a7d6734001c1f3cbc01e6080002b16a7c0800e081348d000e2c8016024e28008616c1bc004c080013907f38c803e0b7328000a751614004e080003d3bebd8802608bff990000a482284379fc0246080363b003a0080e4263798016c04afa0008a080092f008e2c801e01e99000e6292c0c005a08011150087d0801c080a55b000438804a080021d0683b48004080010d31c65c80ba0801307002f28808c0803d750029f0807649b69c007e0800b0368bf38801e08076c3002244800c080380b004ac4803608017f327fcd8801a080019905ad84808a7507c002bc0f0b58025a08021d7002b84801808015d70db0a480060853180016023634005c087fddd00001c80185a3b8c003c46af54002a,
  0x95928000208000650a951c806008b9ac012408082490002dc804208a2011000018808c0267d00040080008b049410807408000e301c16880b8c2d2b800840804613040f50809208e0e510000148174080130700121c8124080099b04f7c4803c08000b3155454805008001990488848046036f18000e2f1de4006a08346f300028880080b994801c00354a800ae072cb4004e08013c3003900804e0a062c00de09301801049911e0012a080122310cd048036200000318000079304a100380800083290ef080300801f01037330803cd19708004208276bf00061c80280800cb30f3ec4800608028bd000ac880e635076402be0800eb10020b080060806caf0138ac80c4080017f023fc4808c16b464004604d5c80008c950380046022af4001e08000e5014760803cc5bcf8003021ee6800da08049df000bfc825e0800b290080d88330c1b8a800180800649004558801c,
  0x4e5d3000b40859680014080c97d00484080061c9f1c008a19b9e00010039d8000540821bd50002e8801e080913d0008dc8018080f86f0003b4814ac0d6c8011ac7ca340032080010108002e7031541004265c7640112080032b010b7882062ae494020899b45401461f3cf0000a0a5832300000c80420803d91001098805608000ef0200448046080006b07d0a0802c080480100047880580802ff902806880128d4adc00303a95fc001a85e6a0006a080029500648c808c01b79c003c080d52300247c803414ba34003e04c67800c616d13404bc080279d05b63c801082dd54004e0803d9d002c28801e080297507944c803c08000e3077ae48002080b80f000320800c0206d8003c0298f0005201e174000e0c061000220802fc307d754806608008db010bc080b48ad0380012080a0d900045c820602ae6801bab99afc001e,
  0x820b69000f54809008259df00006c80080ee8040018080b4f7000364802e0800e3b3f9b7080b408001f7034e18800214605c003a080130d00f690804408001b7148f2880a277243c003608011fb001aa880420800c411e687480820811da70000f080020806a9100064482080800ae70079bc806e080289f096740820e019ee403620630e000cc080540d001448805a080b92f000c7480283f45840108080078d01df64801e0338b800120879fcd00003c80ea080008b075f008074082c6cf0001b8800a0801181049d7c806e0800043056e2880726191cc00040800611002ab4800c232fbc0026771ae800340803463002a30800814eca0002842975000b608e5a69000014805e0801e2f0588a8804e96327c003073035c0086080079d06d660826808000490800167900331008c08010030097b880340827c1f0005d08032051a6c00120813379000e38812608080c90118c480100801f4b00137480e423520c0042,
  0x843865000048801208006a3002a5480060801ca3000d68802408048a10012608050691d0000960beffb900000481da08003d7030b20800a04c1ac001e01e03000a4080074b00ba58801e33c0ec002e03c15000c2028cc4002a080cb6300918880100801c8b0822a88176080074508d39480ba15263800460813b25003d2c832002afbc0036080263f070a20806a115cec00440ebe64002224384000480802a6d0160b0802608002ef1b37f4800a08033ad01f710803c0da2980012883074005a080004909c18080302896e0007e08033cb050b8c804e0801d3f00634880f60743ac01b268ed78000608013690195bc804c08f874004e19ad78003e07be5c002408003a1003cdc80a035aa5c006e080045d1a82b8805854d0c8005c0313d000482553e002a60803ca70035d482880802635005ffc8088081704100015c803c080c81d0019a48018,
  0x80010703b154807e275f5800260821ae5000164803a08001b7014d48800e0896529000034816c04436400860808c470018988088078eb800fe6c9e2401f60818b990005108176081c2dd000614804091464c007a08007f7005890812a57c234001a6e549801e408211b100090081460d37a4000a403b600006080dd5f00018c801e09b6f050000188006675cb4003e025bb0000a08001cf067ca4800c766f5c00561c8fb8008a08005030366748028020a3c003e02efb8001682494c001408008830023248048082e5b9000094803008358b10005448154080033527663c806608003290962a080ec0c2768012a08007d30d77fc8014080026508006fd00734d00e208004eb0055f8803602505c001e08018550224a0800613943400380873b2b000154804e0804a2300837886000aa0767000008801c0801fb5059e50800636bc34000c258c6c003c0803b2d06084c80ae,
  0x4d0b6000d808059e300bcb0804604a6f401b20800aa9004dc0800402aca8005a06a1dc00980800f53001c548076080220f141948813e080038b0a51a48008080015b08003370268dd00100447fc001408032f3000db480b409e0e4007c0a7d0c003e08b6801000028805a453314007c17da8c003c0802a6b0108cc80560db998009008032090016b8803636e5640010051b04000608000350473108068024ee0000608016af00715c804e039c28002808016150d6b18802008080cb00098885d408000bf01c380800c08000fb01a988802c08046030488b08004027c48001e03342c00247e5ed4009c0757bc015e334a90004208043c700044c82d00801b9d0072c4804e0802e250012b0802a082365700053c800c0ce3b4004808180e5000344802e081190b0001688012038f6400183961a400120801a4d05af008018080a7d70007b0800851a1c0002e,
  0x802d490685c4803608126a70005988076c25464001208036530016f8807209d23c700000c8024086bb9f00003c80080800281140c8c804008005cf0ff63c807e081095d0019808038030af0005808000650c5be08044086df8004608000350f387c800c0807ebb002ed4800c08091db00e64c804e08000df019080811a0800337080039701bfcd003875029c019c08021c1087e6481e87181e403600a903c009008023bf0dfa9c808208007c300a950801408019c700bf488022080fb93000fe4801208001d30794a08026080c4c9009ebc80280800e871e64bc8074080877f00147481fc080051116bf248006544fc8003e100015106b774801608042070014d0804e1a7e1c00bc6dd2fc00840dca3c0064080015d08001cf010f2d0030080009d08000b31b8a25011003cc1c00646bdc6c02ca080078b08b3b0805008000499383b0807208000e3080017506ec0d003c0805df10007cc80c4424ecc004e080285100723080020802fa50477648012033a580024,
  0x804ec1000e708018080095f002e2080068f016c003847d9ac0064080051709ad1c80360549f0002c08006b9004f48801064a53800062a501c005c06874400ac080094d08964c801203f0a800200804f7500189880060818e4b000154804e0804b770013f0836008000c508a710817e114bdc00aa0800d03014380822208001fd1ae65480820807a110004388066088e5af0000548050019a6c003a6dfe480002082063b0008a48042080823f01087080466cef34005608098dd001048806a2faf6c00180802b3100180c801e0805fbd0016988006155f040026080049d024a00803408012530bac48801e080016f06d2cc8002082030900099880ee08046d300210c80320800a21418b38800a080015103ab9c801805e0a40086080d2fb0002688330080658d00684881980800cbb00374882a6080015b02d424810c07d484004208000c74626908018033ba00036d4cc6400560804a7d000728802a,
  0x800a390218d0802c10ed88003a0801d99000fb4801483971c00041884b40062080637d01b890801c080064d47eb18806c02ece000740802f09009d48804208000490652fcc00a08e2600050080033d024f4082c4080020b18a8b883c00476d8022208003f5011924802201c0b0002a046f8c00180800bb91b34148012080b8f9000b58803e4958fc002e08000470a8750803e080035b02465c805a08001b70800a310083010028152a9000265426bc007005da2c006611e0c8000e0802ae301966c8024076cfc002e076548008408000c7080042703f9f100b008004cf007070804646832400549edb7c00120800757009678805a081423700021c8048aa39dc00480812adf0000fc801808051f5026e5c801e360708005408029690bead0808a080068500855c839208a358005808032170670f881e80b0a68037c029a600032081b0d700023c800a08005cb014178800c,
  0x820a250001208030080762d003d8080140804fff000568808808004252546288006309f9c003615a1100042080094f202f44801a02a1e80030080568d002f3880e20d115400085dec0c011802d4a405e20806faf00d5908018099240006e13352c002a3f7070003608048a1000664807c118eb401a001d6cc00282886b40032023158002408b750000408012b90c2b9880560801b31000ae4801c08117f700018c8030532d340014081a6b300035c803052bd0c00240848d850001848022079cb0003205b33400660245e0000c98e628009408000711294e0805c0804eb3021f2880820801b2f02cacc832c24c25c00640800e8f00206484a4080038b01c98c80b602fb300006051f2c001643dc2800421d12dc000608756d3000108800e0802db30005fc800c02f7c4000c0806ac901262c8078225d0c002e,
  0x804fa9000ef88010080c5a70018d8800c0425a000480805597000f9080bc0805437000e18807034c4280008445b98003408001af174c00805408000a3021978801a27127c00e22000005cedf608050d6a240005e08007c9101e8c80a80801381043ca4801a6ba280002a081506100017c80180802185022fac802e080011562d36080c2080972b0023748132b44b280504066a7000ee02a87c002408000c7011de48048080015108002770142bd00ae0814707001920800602f6ac008008033b90013e4801612b35800440809aff00146080220c91a4006e0802a4f00aac0801206f16c00400fbc64001e0805713000f60800e0809215001c4c802a621010009a080f2690004a4801a080002f4c28188096201bec017e080a5290007e083d40808957001688800608003e53dee8c802808012c106441c8006080030501d610800e080010f061b74800602b74800280b4eb8001a2398e40022,
  0x403e400762bfda000020858e29000104800c0ecf6c004c097a1af00000c80a2080166d00a848817aa075ec00902e9704017c0810ff700038c857a7fa7a80026077d040046cb96100020080206900143080283f6180004208001bb097cd48008081466b002a7480400c7cec002a0804d9500049880148451b000a608005fb00e8bc8026085fc930002688006022ba40024080738100166c806c3518fc001601d100005a50006400129f8ef8000c08029f30c0030800806640000468c2b5400389e71dc004c06642c021201ecf8008e02af9c00560800e170d07808042080ada500b74c813e0804ecd006280810008003f100eb8080cc7738f80002080031d0164bc80580864c8700002480e4038b44003c3800003be0a6480449b5c340070a4a09c04143cfaec00925ede40003c09d9b80018,
  0x802beb00487c807205c050003472e3b801160d27c401800ccf9405d008034c9082a3c817408085b70001fc802808001070652448098080015b11c5048004086a8cb00002480420ab52800680801837108b48807808001df990dd8800a0823b79000f2480183302dc0006a5fd08002a0815b15002094804a0307d0000a08011393faeb4804a0802b3f000a58806008000c10800599015119001c01d7300006d2d08c000608010210027a8806208008f51c149480ee0800ae500d90880860628b400b208974290000d8800c6fbb500114641fb800260803c5b00096480f408075d100db6c80a21da750047408004b173033880140812715001de080780803103019d50804003171000664ac7fc008409cd81b00000c80320802e37024718803c080015106bd8080c0080151f013900800a056424004a0807673001cd8803c0319a000960808a0b000a7c80ba103fc0004c0806e81007788806e,
  0x8000c7150cac8036271e40003a0805bf30009b480783f27540008094e193000014800a08000e918373880500800bc329b9b880400800259040398802625832c001c08021c712e8148026073c78000408004a3051840804808027a7067b3080360bd6cc00200dcc940022103a4000060fa6a40062080098501a290800a080033d01100480de08003b93e076082d208004c71120b480ac0816e7300051c81140801931220434808602d170047809af80003c629808000eb12b84001208053830129f8801c0803533066810800601e27c000e0801d0900fc9880160801d39002f1c801408012730105a4801808009070200cc802408005a70076ac801c081136b0000fc8018081b99b00105c80140800dc70010e4803408016db003e7c80380829b5b000064801e2e7ae8005e080682d00027c801e080002508000c5107401401a08003fb08007cd00628500340800241007464802603dec8001e08006bb31f3e4802208007bb01e0a88032,
  0x3186dc002e0800e6b009ff080500813c97000850800c08087470006b8801e080008b0af1a480045b6b5401341ef52400282e68fc002608000c7080026b01c2510030080a3db008ad0800a0f5b440006064c50004202261400121d51e8004228d1b40018184824000e0806aa3006b7880120800455005974801e086aa87000208803a0800493006ef481b20804a81001fa082a601afa400400bf72400da07eb60002e080a6ab001b24807208004b108007730052e100fc099a080234080039702310080a288629c00260c6df00006085099b0000ac803c034a54001008014a11dd0e480021a1b08001008016f70d65188074677ec0011e080340f0047f4802061ce64000aa6c9b000080816ba90000a0805e08020e30033b481525c92400064023fb800780893eed0000a880620814e4900350c81800800b9304517c83420800119d1fe4081ea0823fc90000fc8020,
  0x80368f0012e0802a08002a50406b4804e08104090003b080ac0cdc08003201fedc00ee08001910145f8802a20e0a40032a79ea00012088806100010c800a0800b570018a880604028b8007e080028d00783c80480800b9306bfdc80a22f3aa800320800dc900f4e4807c080163901f584860608004190496b082c608006cd01acfc8048083578900011c801299e5d000340de2580024037bc0000c0254b800022cae2c00a0115e8400480800283005e2c806c0811de500264c80025bdba800300893bb9000068806c0801e7100604080040803761002da880aa08018430334ac80964327280078106f4800100620e800800804db1002b1880060804bf7001d0c800a9130f80026359f2c000608146a10001d080601a5cd00018080214f0174408154080020b00e86881147362900128b8ff6002e80292d003460a66140030080146f03429c805c,
  0xfa474005a09378800280800e7d0037c8800208009551d677c804208001a50180a0805408006110039c8800c1ae660002e080011b10a4b4800e100001d5572588076080544100c41480e6101090004c14e818000205dbec001c320934008c0800fa10126dc800a0ea9f0003cd5a0c8023001f89804d8080017f097b78804a082248100064c813e080010d00d9a8800aba59dc003c080094dc17c1c8036080038b003f608012070254000208241970006988006080127d08d5cc8054080045d0928fc800408089db0092ac80184cec8400023002a8009ca92130005e0a1244013e0d78f800600802b270141a8807e0bde0400447fd9d4009405cf94000e4fe7700112a0392c0132083e10100010882300644c801da080161b040244807008002514ebb1480020816f9f00137082102479300016255a7400620659000030,
  0x8052930002f4809c1d4abc00960cb6e8000898b258000a20258400a20801a51001290804208012712f62148032080006702d7588066405c4c006008036f7004154802436f1ac001e0810505003d5880b4044030016e02973401624421b0003611d64c00041e870c002a090bb800b4077580003c13a3e8005a64fc5c00360800a49001cf880185fb188009e0908c0d000014801c01ef0c00b65ff2a80136080022d006cfc809020d81c01da08031b1000888818616b74400320828ea900071880241290200012084cbf70000348048080095f01f864800a59a1f800260809d610012f480100803ee10017f480380a0024000608005030180b080282657a000360a1d54070e080023b02c268805c489e2000120807d75000604801e08000970800151268041000a0800c0726765480320801d9f02f8788022080bbf700105c80ec,
  0x3d1dc00d40800d8700206c804808002a1009afc801c08002233c4614805408007d30a81a480380800bf50205e482320801583039cc080b408000670a18f8808a0f5d0c00120800b510e6a60800c08001a374f568802c08002c505be108036080029530e3748006024e08002409155000c008006f10765b080300320f000180801ba7001ba0803c080763301b8d8801208d843d000034807e0355b800161f2714007a03af58009408055ed00258080e6493bbc00d61cc908036e080e80f00209c809408000a308001e7019e25008a130770001e080041902a7448002082f6dd0000508012080153d001cb480240800905022e1c80f444795400c008001cd0521348126085af2b0001b080ba02bb24005c08e416d000034804e080059f5704b8801208026530210a4802a080560f00e5108036227aac000608001f706a9788004080029305f6d0804e08016330def8481280801afb061a2482f206e10000320807121008f3c8010,
  0x1de8c000808006ad8273b480160299d0003c028c38000608024f5003bdc802a080107b49dbf8800e01fe34002808001f7080045d00b76d00fe080366102c63081ba080312100111c80d207960800660800815018d5c800c080c8b7002cac802cd97fa4000a08005d1026f28803e0812fd700067c80460800a75025260803c08001072ed44881e8028df8027c0800679002a20822251ac840058080087108f004802c08032ad057fdc807836e4340012ba3ec000220804c1b031374807802f84400060800463d38600800808012710137f0800a0312e4005ac48108000e08019fd023f9c80160800419024de0805422b318004a08009a93f2204805808d8b4100003c804e0bc898007808009a3001a8880329d390400068c7898001c0800b23127740804219130400deb3088001880e6f9001ae08003a10065c4824c080134f051fcc803e08002930a9d00802e1b65c4003c,
  0x8002f57689cc80382fea5c00060805453029188806421297000187097a0000e9e181400341fc17c0008080268f007c7c806a080fb750019988048038b0800aa6f205c000a08000c728e9c0815c02e03801380684480002543d5400060a91d8005402a2200016dab9140008080392f0050cc806008006fd013f0482ee0801d8900695881ea586dc4001808005cf007efc803c4da8f4001a081875d001ee8802e080b47700a2cc8062147e08008808007bb008208818c080033b0090308008080603700ea80800a127af4007a080259d003038802208067450002ac803208086d10093108066059b6400a25a7f40004602a7bc0030094ee400aa08002d7080037301dd8102e8418d3002101b115001c8081667b001f00801e22b2ec0004700f8c0002062bb800100ee818004487bfb0001008042610346b08012,
  0x8086d7002340800208007730035d480040800cf70233c4804a35d8e0010608d6e400720800281008550810aa90024001e0564a0000a10fe3c005006fcac001610000b506f0008012080653f007314806808020510006ec806a08005cf0faa288062023734008240a550003c080003520fcb8c46a080015b00c6bc828e5431d8005a04ad74009416d2bc0084c1f71c00243c824400060801da50497708032082956f00019c80cc06031c004008030590071c4801e0804180030080007fd00ea880c2080002b1d06cc80a00205140086107858006007c378007c08000a30e83b0803608003fb004d6481527431a00066080146f00fe6c80deda5768003c25d060004e65989c01780d914c0048a7b58400980a3e0401b40808927002cf4808c080002981434c818c40b7640054047b4c00101e64a40030,
  0x823bcf0009bc8060080a52900017c804e088d54100008883160ad574005608002b38f1d90801e08007c99fac34803a08010e7206fa0803011760000120803833002eec80028a432800ac2ad380014a085f657000054844a08c208000e0800e4b272564802808012b9000d8c80180539c4000e08046130237e0802a395914003626d0a000660820a410000dc80180800f25000ebc801c02571c0006080010da4b3e080924f277c0024080074b543cc480640689ac00980800b7b00d4a4805a0f849801b40868e000f2111d7c002a08005810101d880be24ddac00300802f050021848072090433f00001880240800935006ea0801209341400cc1dc13c000208000610321a0807226f1dc00840f6c5c003c080116900a1a4825208002e729f0c8825c083f4c7000060815e051ecc00ae0805fa1000808804e07d654000a0616980066080478700066c8006,
  0x800b9300ef58805a08667a900002480060806cc7001f0880da080edf5002e9480a0cff39c001e080005909dd5880060de78c005608004070037608036080353b00534480640204fc008408002dd021e1c8176d660a800182b3288000a080150505432480360804969027b888062082666b000c1c807204bd6000580826e6900027080380805b490002c0805e0801e01001254813e0800b991f411880cc0801d750f1710835a0800059080045503912d00140812ae700020c80122019d000760801e2f0062dc80182378c400020584b000720833b9300022c8042145a18003a0800bcb00c87c80f24708f0024a74cb740018020b8c000e106910004c08010c1001c6880720808f4b00d7f4803e335018004e080399101a5e4803c080169301f30c805e0536e80026080170f0dc42480c60800ed1001e10800c08000a308000c5b696f9004608001cf071cdc800c0800773009a8c808a42a2c0006211f714009c,
  0x80016700d728801803127800c20bfe7c01cc05f6ac01e208090c50048f881260804253001a7481021a94e802762cd17c0064a51f140020080092b001ffc800a08009d904a760802c08012970085a8800a081dd5b001224802a080003d1384e080480800e5d011bb08044080035501f0b8800a0802a89002454803605a768001e083974900009c8008080047f00f394801c080485501c674800c293e44006266555800d601dba400a40381f403342502e400780399b4019a081d8390001588052084a3d10000b4801808058f90020ac8036d6885801ecb2449000143372c80030019a08001608244bb00012c8026080570b004210800608009431f504c802408000df527eac803a081228004208020690666b4800608032b70091c882e4161390001219f40c000650bc00003c611608002e080aa3500209481e20810e8b000bd881c80c68f80028,
  0x844248005c162590017a0800277080039700f8d5000a32e8a8000209f20c002801ce84002408001f308005f30077650054490b6c000cdac3940036080014b016ce08036495324000204145000047e5e68000c4346d000360800a390c504c805a55c3b0003c3b2c080006080174100524480c60801279034ce0805408006ad4d99b8804e13a57400780800295080033b0330cd00980c292c05885728240040080028d043494802a0806dcf015b28801a0804e0b015ff480280801e250020948026117a58001608007cd0b2ee4809608000590b5ef0801403437800d6c0da7c00740808491001bbc808e08000d30160c8802408053ff01e39080500800ab5188db08016080008902a3b480140801d4114a71c800a421b48000c08291c70006f080380b7b00002e08004430386ac80ec62c104001e1d3b7000483dfa0000c00808c6f00688080d008425e9000360806c,
  0x814665000310802e6f49a400360881b80018089f82d0000188008080017b0101f8800a08f188f00003c807a0805387002380803a08004cf02f45480185eb00c00869f4c100016036aec057c23e26c0060299c94006c08002dd0800355009c6d00680802cad01733c803408032cf00051c8036080549100f330805c08007eb00872880dc08042cb00d200815e182f2c001204e9e0000a1d8074005002314c003c080028320f7448048080e6c5002bfc805208005db472ec0806007d400003208005d50766e4800618d3300036082dc8b00010c80420d3e20004c08f3b800140803edb002c608016080015b03006c804e2aa1e8040a0801139316324827c06d63c003a08002779a0548805408003013433b0805c6b5b58006a08019cf0487ec80840367bc0024080199908b98c80060801f97000d6880600807aed0070f8802608a664300001c8084c2f6b400280800c918edf64801e,
  0x81f25b000ddc80ae0802ba500a1b08048b25ee0001c40f0980038080035508005a700de39000408006b928fa10803c082a6d70000a88006080150b2476a4800e0801ad7166130806a324174001e036900002008001b73b6b4081a8114cf0020c1e830800ba08000f102c1bc827008001070800373012b5d002e080d9810006788014069e8000d8080009508001f3035a7100040d033800360e40e4000e399640001c080274d00061880960805afb003624802a0800ffd011ad880600800b6538d1388002084aea50002bc81b608033eb0055b8805208022750825b4801e24bd78000205b53400160355c800065306c400a21f2378035c08ab7f300004081b0080033d032fe08028101610004e086262f0001ec8188084fc0100023c81f855e34c005e08002873f1818806e10526c00100800fef001044803c01ed8c005c37e4ac000c088c66500007480a20f517000820d518c000e,
  0x84e6910000c080d81b05d001bc080041900d69880420802ee7093d8c804a0b16800030084937f00022082fa08097f7001ce4803a080007f05b2d8800210b7dc000a3ab12000300807c070068408116080045d710c3c801608008bfd2844880f008caa3300001880bc080c7f90030708270080224f07fdb080ae32ce4c01ecbf9d5c00361b63100022081dd400240804d8d00aaac801806de6c005402f1b4001e08000ad080012503bdf1000c0801795023f88809c080058138eaa080085f82d00042080a40f00a6dc802803b0f4001a080631d00525880be0801da501eb0480fe0807507001f70811e0801d6900288c825808064c700092480c80804751026444801809a334001208013572746c0803c0803dc1002c1880c00801ca500a14880be08005bf003c0c81bc666b0400484070f403d222512000023bda6c002a081c79f00059880100800683008538800e0fe69c00120800fa1390058804e,
  0x800af3a0a11880780801d890225d8801e100009d0ddd9c801e7c88a0001208030d100249c8078084aed300006c80060a0f800006080343702ca2480020808333011b90801e05248c004c080121d0089c4803e0280a0001e08011d7161b9c80223844e00006080017b080025900e8bd001e1cc66800a403f290006c082c699000638806a64c2e4000e08007cd473978802e0802f2702237480060319e0000e0820d0100074c802e080033d08005cb0094f900268a45f4002e080064d0039c0810a0802c2300119c80f009721c0178073c44000c618d2c004804db44004408046d302732c8028080015b366ef48042080228500991881aa080b04100035480ae025fc8011a080074f00a44c80da355e4001ec42c0e80066136bbc000c668b9c002408005cb062fd480400800e2701e504803808003c70089bc8076197460001e080030500f66c80e070d2c40006022288004c,
  0xa237c003a085aa0004e08011f5040164802a080201106c5d0803008091bb0031b08050326f90001602388c0062082926f00028080be0f22ec027084f264013a05e4b0052008002cf01c4d08014037e880016495a440042028968000208004934edff480044a5014002408005b37bb66480080cffd4001e02e6b800540806f85011a1080e408225b90001b8809a08006cd00228c803216c9d0003a080d085002b14800c16aa0c00600bea6400cc08013df017d6c805602dfa0005408006df04f88880cc08005930360208660080535d034c6080220801115003aec80920800f0b08cca880047cbab00008031960000a081082f0002dc802a0efc2800620574940028039cb4006e080a83b002428808e0220bc001e080015101bbd08012080022d14d2f48012547ab80012080428300222c800c03dc5c005433cc0c007e,
  0x805c8902b64080160800c6108124c80240802e19014514806c04893c0038080071f271f248616029538004408023bf01d150806408003f103ff48800238bf04009408001c900e0c48002078058003c0a59a0005208009430122348024080202702ddd4800207e85000ca0802c0f0008948018023994000208002a52df758808e1661ac0026080016f01fcc08034bad15800480800e710036788116870fac0046080148d2be0f0801e0800c5f0036cc809801affc00b8081d25d001a94801408005c900ca4c805e080443f00081080980236200348080121d0f0fb082e20a127c006c08040f7016454802808001cd01ed5c800e0429980018354898002ec281940036094c863000030804208004e1299acc80140492ac008a0802f0900d8d0804698cc4c003c083cb930004a480601c521c00fe0800c61001a50805203a9d4001a0800313029428801e08028d90018c48054,
  0x31cba8006e0d0f84019c083390d00006c81e20802c09004d908280085196100003080da080366101d0bc802e02f880000c91480800186325f8006803c83800180805f2700eab881027c34a40124c554ac001e080013d08001fd0355b1006e085db0f00007c80340800a970023c480e603652000180f4a30007008005654ca310804e08004a906d41c801e01ab9800140801bc5000e908040071910005c08016131a6248802e0805fc501a0f48014080127100508c809608001cf10ca9880300803ba501d468808e0800425003d2c80b608021e9109940813e080049d00c5e4826a9b021000fc080b6830006b880ee0800b5100a944801e08009fd13f4a0801808012fd0056d08042081544f000b648084084bac021208003b3106580803437be88005c0346a00028080002b0e9af08026114f8c010208248e1000140805e0828e40042080007f0985808008082e9b5000ad0801608001bb080028300e7550002,
  0x801aad039c58805408062dd000c2080422455e40046019e900026080f7eb0001fc80dc0808a0b000e948048080690101d8d4803c02985c00061b9d3800140804b0b0032f080180801c270426e08036080260b0009048006134338007e080123105873c8054080022d7d0594803608209b700018880600800bcb73bf5880305f8b08006c080cb3b000460806c086c7930000b8803408004a903426080a8080ed2f00303080380800371267ca08030090bc000780802753077a50804e737c9c007c097136b00000c80680813b8b00217c814a08037f1002c1880ca083c40300003c80b650d7d8013c02e260020a08009352a9aa4819a08007e1734998803c08077f3000be08018098a16b0000108030080277f006f50803c08018070035c880160809b7700b10c807e08000a70c23d080140537c80058635ec8000ecbcf24008402338c002208005e70145b08018080000d586e0080ba08001fd046164816403e444002e,
  0x800f430014388076080d48100012c81e20f0ec800700800c91001cc8801e5161bc0056080094d020120803c08006f705bdd8801208140fb0000c48018145a5c0010b231f4008c13f874002e17e2c0002c0801ebb001fd8808e08000b548cc5480e49b3e5c009c15b8a4002c08006cd2206f480b4080016100e7dc80de0809cf100055080cc07cf18022e080150b004094802e01ea80006008040df01fbc08092080df0100152c8082080076d0124088050223eb801f20808c1d001dbc805e080015b00d2a8803c316b60003e1802e40024099da6500001480646e1aa4006e080048b247d688136080026908091c804e08053f50003f080680801a6b0045a08066026dac018402229c00246310740066463458002a055314003e0800455024fc880428093b4003c080001732b66c801608091030009c0858e6245dc000808002c500e3b4804e080051700f1b88018,
  0x804855001ffc80a8081139500026c8046080019901e4b0803601985400260800e5d00209880a80cb5e8014eb986bc004a0800dc70566d880be0807d4d0009cc818c5fdc240006080118d1f43e88066023bbc001208337d50003488002088ea39000044800a0e043000620800265057a1c804e03551000184d6260003a080454900fa14823a08002a50b0928835408004a305c8b080d408000c508000e501acf9004c08001394008308008322b40001808005091d5cd0808408b3f7b000088804e0f000401020260980226085e17b00012c800e2a0a000054378ab8003c0800fe91529e080040800185080027702b5a9001a0498d40052a35c000018080028705a75080362b0c5c000260bda00066087928300002c808408004bd36985c80880805d4100344480440ba6a0f000004800427ae6c0080452e3c030a03b7780018d5bd48005a97f25401200801807046adc830e,
  0x67f3401121babf000aa0800989014edc80463f123000140a7511d00000881d4019760004c0dc72800324a2ec4014e0a1f580002080151f01286c8088080b91d002c4c8018080011500cf9c803802227c000aa4178000a80805c750085b0810811b92000ec0708b8010e068354026208006a30fbe08800208002f5096fdc80462e0c98004a030cf400060800c0b00165880460800ac101c764801408004ff009fc4813608202a5000ac880c208030a300275c807e0289880036aa4584005e08009ef002cd0807408003a103e258809c0563b001f80803b2d000520801c08276ad000108801411ec00000a08007c9002f64806c65b6d4002a5d7a4000480800167079b90801417bf78000a09877a500002481800c063c00661316b8045e080224b046ad48036899300000c08006830114c8803a01c92c002408002ef00b4fc80e0,
  0x106f1c01ec08002ef08003fd014a1d001e08163f70000d0803a5eca04000c03de6c000601a7a8001e080009d019d0480244863fc00060b10a8000c835410003008001c90130b080363a81ec005640ee08003408003ad0082b080324cf1cc000c0788cc002808002d72f5adc808a0800c110074d080140801b6b1800c880244edb20007008000111baf80806c3642a802642419e0000808007eb00ebd080ac0c38e8000e64ce5c001c25a34c001a2098d0015a0a1cc402180710fc00ac0801bd10b72f48032083bf110000708084025298003c02443000880800053040740811c0800d8d823bc88150030598005a0807d8d0023148012088e93d00011080221d153400660800035080011980b2010062214bdc0166080013d119a90802ab96364003e0816ba10004a0804e5ebc74003a08000b5662f10805a7648140014,
  0x801a8704bf788012080050b5705c4802a02bd400026080591b00031c8004082987f00084c80080ae6140126099ff270000108126085b39900002c80420806fcd012640804c0800e590b2278800c0bff10006608006f1020f4c801e0802af1000948804215237c004a0802419017c90816e080401b054b3c8028080004756f694800c24498c000c08000e9012684801e02b1b8001a588964001e08002830646b8801c0811f870003f080060814603001d048078080017f1a1504828a4b1f60010008022e5025620806c0415080084080151f08f340818e08008efc1e76480b4085bfe100011c81780ecd84005408001b7090edc803e0d89c800400800cfb001458800606a734007a08005659223888012080279d01025c807608000c1080016101efd900140f697000a60dce6c001830af8c003236aed00022080244d006a1480781c8954018e1598c001ec0865a4d00003880e4cd96a003de,
  0x7cc42000100800853cd590080540801b25005aa880200851319000088802408002f50800455015311000a08010f3183fe480260800527015e90807e08014e30977b4809a0e5d4000c20801a2d03ba2c8178081454500087c812e08006df0081b0809408c478006879a278001012f468003201dc8400529aab50001808004a304cf2080e60853e1f0000ec806c082e349000844802a0800eb70a6e98803a080042d014c048024b76ec4002c0800b5d072c4c808e01a028008c01b52002b008007130022808192080114701e7ec813e0800f2918c4e0805008009430074c080a80827851000910805a08040df00786480048f6bbc0012080135d001fb0802646ab7c000408020c30126b48096030690002c0804d27027238812408009070022b081e80801c19001b2080363d6cb403ac339174005a084d4e9000048803e01ac14022e0a4603d000010807008005c9056670803cd12ff800440847d230000b0801c,
  0x80035f167310828a020bf4006a08000530c00a880320806443004dbc80940802acd034f8c804803d7ac022a0f70e800100804f2d0006188062093f74000428c3bc0012080148d0018d88020080b0b100059880f66fb17c008e5c5080008408019150043c880b00da578005e0949323000024819a0454a802923445a4004e205938000204ea84008a080057712d930803603dc240070080089b010e8480b41ba71c00560c3050004004bb10003808001c901f9008052079f14003e09ae0d500002080a80800af10048b080762517b4006e421508016c9f59d0015e0800a9f004264803608294dd0006f8808228b4bc00180a43b2700000c804808026810134c48050080017b0a5d0480540800223080051100f135009a0807c8b000558801e08010c9007dc4800808001995362cc805e6a72800038077bf000be034f440422080689900dab08018,
  0x41ef8001e080137b0932048050a7c8c402a4046f2c000608000b507cb7880143d301000640841035000258807a0266cc00700817b99002afc800e08137350017d880669cd40c001c04b51c0032126ef000460805c6f0022a4801e0803437007038802c0800d0100ea5083a00800c9585a610822a131b2400e2080448f001158804a080b2a90009d4800606d588008e23e674004208034c9007848812ca2bf4000203671800030049ba0007808008e90071b0800601c424001c3c5a9c00a8080128f00201c80900804c57004b6c80d2080059300ac68801808175730013c8803804d128002279b75c008c28a504000a030078000c080280d0595b080fe081a65f000a9c80180802eb106487480640800d8501e06c80c8080a4230004fc81260817d0b000ca0804e0800d0f15836c806c1ef9f400400eddec001a483b080082201d440042,
  0x8010511f46588006089496300008480c2035308005e08015d700942c80600a818c00140804a6b001abc80c008026d501ab6c83a01bdc5c01ec080060d00db9c82580800337044d54813e1c6710003c08016970050e8803827f4a8003a0800e350040d4804408075d9003c6480160aab800006080163d01d0ac8002081069f000190801808041bf000c408018080774b00f6b0809008002f91487b0801c34aaa8004a5598d4006a08118a90004b08152080884301157c801ec536500036080393d05504c801e050f08006c758b9000d6324ad401448b7c4c000e0803dc90005608024080006b080031d041889003c029260019230b72c032408574ed00009481f209613e9000010801e36fdfc008e08013ed00b208805608040610032b480340d8d44003c0803cdd029124803008049b503fb4c801802778c0024080410b00362480140800eb9121024805406b75c000a08b0500054,
  0x8017cb0b9c208010080c83f000240802008000a73a4a80801613d19c007a6ebe20016c0800e7d033588823008003ad00bed8801602e0a4004a081662b002ea880a89f6a1800060a64ec018007bb4402da08000ef035fb8801a0801cb70c2b7c802a0800239049d9080d6ca0d94001a0800281283250802214295c0050083b5cd0005ec803608001cd026060802808024cd00b1f0800c10dad8000e8135140006053390000c0a4039b00000880344aeb90009e3971fc008e30b11801020804a81000804803208004a9008990800a9a788c005c08005090058c480ba0827c0500023082f208466c0006019aa0000e15e50400cc051c2c004608024d700dda080140818c65000098808e080033503be5c82e405f80c00220f71d00026080201101ab4c806006c6f400069fb0f8004e63b404001e3609a0002e5a2f04001e,
  0x1ab59c0042033888024694e05400140348bc001e080146f031ce88048080041b019fb8801e0803b9f00046c80060800ddb001b8080180800f5b01d930807e0664f400547ef1840024438ba4003c080051116bc8c80180800a93004b9483101229340278081574900150480120801f1b0016d88004086bfff0001808006772b3c000c021f0c005008006d9005654805e080006167c800806c0803c890515e8815e08018c10088fc801e08004ff3e24b080161fd9f40006088b997000078802c4de1e001c00801e2f02142082d209b608500001c800608020510d9d50804003e43000060800977038c34803e080163d0029a8801008008690055f880140801f390261a08370080187d002c4080f025cc20003209538c003c0a697c00167cd9b800660800c2f0014f480660804bcb00b3408038193f70006603176c0012080025f01b9e0807008002a5007380801a0f821c0036,
  0x8006470f21188014045bc000220803445002bbc8068091f1c001003c60c002a08001c1080025f01eac90048080067f19e8b880121b9f5400441ce7dc001e081ab55001fc0801608116bf00012c803008025d9006e7c803e022268005a08002a108339c800a0636f000c228708c000a08030370134b880f808010f1003aa880100804b0d0007c880ce080094300958481ea080ed650005e881bc318ba003c2080b5d50024f4802a022928001208020890b9ec4807813522c000a08001a300aaa0800c080101f00cbb880302067780026675f2c00180818f2500082c80060807d09000220807e02b36400040800df3181374805408008e10204b48066097224700001880a461b9e0008408010930e2478802208003df06cb94801e08a0853000018806803b61801362614ec02fa2b2ac80062080118d294c7c8034080089f1f5a2c80d40800ae702613480a02bbe4c005a0bb4a0002a,
  0x17c278001c080061f0721508012d025c4001408004fd2666d4807c0805fcf0010bc80660800043462000800e099754002408017b90019048028080046300929480300803f67001e248038173ce401a8080033d1fd55c815e08007db016bb0852805eca0006602dd94002216f890001a0704bc001c0ff00c000c08012290039848024080059f0551f480862a59f8011404e110005e08006fb029244803c08d5eab000054802602cb10008e080014b00b55c80061356780002bc56340016153bb8001e0800cb9003ccc8050123b9c000608007c9d3a3b0803607f9ac00401469c40090081a9530000fc80d2a7f82000b654acb4000a9266a0004a1c8a24006412ef3400249b5584005a08005810043388108080de9d001308801a0805cbd003ea4844a08001a5080049d01dad102aa0804faf01d58c80124fa0b800300802c81025a588018,
  0x58ae5c00960f4f5003f2082e4cb000124844e0800853d6eff0801a02ecfc00360801b73000b308004082f680002080b2010016e48012082c6710002c08016080a98500120c802a08002590ae3c0802608008e91d2784805e080405d000f48804a0801ce1004e4c800408eb79500005480061e1ad0000c08134090027d88050084238005204a9dc0030080123134e39c8014080019903ee048064271a64001e082bc0300034880620804de10172e480840a1504005e162660001808000a7028bf08056088f2e700001c810002dec4004808011f512203480260814c390001b88226080010f26ae94800e080016f08001f300d401004c0803707006e2880020ddd8c00a6d0e888005cda246000122dc0640048d047ec00f06680b4030c0800529022b8c80a00302640008023234000430d9d4003808126710005248052080c181005e38817002d50800707cc6080020,
  0xd417005760884b0f00007c80d24841c00060080029502290080720871c3900002c8028080043f02148c801a08068ef0007e8807208005095daccc801008245bf0001ec80c8075cf4003059d2cc00e222caa0000c05e6c8001e08001614a3814801402b26400220800ae500ace08024080a03f000ac8803608099910050ac80060758a0005408108050001088120080076d004878800c0800d030071a08012,
]

theorem S0 : RSFrame.seg 52065420000000 52065420998444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000410414400104514014510504504000414510410514514104100010414510114514514114414514510510514514514514504514504114514414515455514514545504554514554514515555554555455514514555514554514554514511555554555554515554515511554554554514514115555555514515554555515514550554555554515455555551555555555555555555555555554555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065419991808 0x0 D0 7471 = true := by decide +kernel

theorem F : RSFrame.finOK 52065420000000 52065421000000 52065420998444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000410414400104514014510504504000414510410514514104100010414510114514514114414514510510514514514514504514504114514414515455514514545504554514554514515555554555455514514555514554514554514511555554555554515554515511554554554514514115555555514515554555515514550554555554515455555551555555555555555555555555554555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065420 * 1000000 ≤ n → n < 52065421 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065420000000 52065419991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065420 <= b) (hhi : b < 52065421) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065420 52065421 RSData.cov b hb hlo hhi
