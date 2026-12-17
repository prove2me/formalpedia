-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065346
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:58.362493+00:00
-- url     : https://prove2.me/submissions/ab9f20d6-81ca-4718-bb49-e9c4fb5920b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065346. Every even n in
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
  0x23924000165b3be4006230dc70001e0806439013a74805a05a32000780800c0b5a3e308004558c480014026bc0004e0801de107cfdc809403f00c00860806c9701477081a8053ee0001e0311ac00f208008e101dd80801edb6a3c00480cb14cf000004800637d3c800460809bf90006848002080032b011fa880040fbd9000261720cc008a0805897001a908072833aa40058080016f1c026c804408477550001048192080275300fa7084360800a8b05922c810401b4cc001606ae30001e080009d70bdbc80660b2a88001408020ff0198e080580800f6b0eeb9080509b97b000063d045c0018bf324c0048080207d000bfc806001ff54002a10ffd0001c0c091800660807a5f0005f4805a101ce8004e0801d71000bf4800c087254100008480a20800ed502604080060803a7900f834800c082bcfd00024c809826740c15ba,
  0x80100f03a10c801223b9a0000c0822d0900036880280801ff30024a8801a0815a690005cc802e0775980014080e2870005c080d20cd866f00000480040803b5f003d5c801405a304002a081689d00039880d20803cf10021348096080062f237d28830c0802a8b0d3130815408013df013f388066080044509d77c806e08010a5000fe080d002e2c00032522704014413387c01120aad90000e080fd0f00020c802a0801f9903c5c080900805d95001520800a08096c1002e8c800602da80003c04a748001208001f733aa4c801208001cf196a40806250419c00160e3df0001e49c97400080801e6d0074b4831c08004a9069894802c0800ce52fa98c801008047c30275dc801e5e93c800720a3e84002a02292000cc0806a2b00814880420804d5902367c800208032b7000ac08006080b855000344808488d6b40082080b813004b788366085691b00003c815c0811e730002f480ea8c7ed00008,
  0x82a23f00010880241b9180003011f0a0002a03cfb400c8369fd4022e0a486000420838eb70000c481c60db2d0006e08007b505f6ec80480800d8d001f048028219c24005a08000490800089060ae1005007db400022080036d022f2c8024080017b08003e5012175007a0818b290013c0801008039dd01116081820c57f49000004807c0817eff00048c82ea080685d002ed080101b8cd000180800923a01a0080140ad6fb5000008809c08002230dab6080ca080023b1e8814803842215c001071ca9c00ba080077300cdc88014034b20000a2b53cc00080800551515f74807208048e501df08804608004b1012c9c81e608000e50a4280825a0805e07009f748036098af1b000020802e082401f00120c8018265ecc0012029190001e111e34006008006550a4d24803e928d08004602ac9c016808013af39a29c8108425d54018080b11c0032080014b020638802a398d5c0048,
  0x201b40122740bf000d008000b308001330daf110050992350003a4ab3d400b60f34f0001208090250001f4826275b4a8004a08062d700dc9c800a08001a3055380800e0803901002b9c804808001bb1fb2ec808208011d700195080967b7cbc000c06396c0092040b8800400800509002c58805608014e7001b8c844808048310003548032080db1d0009f8802e08008f55954ac80a80801169005f7c80360e2cb0012c0a5dc8000676c9bc001417d71c00360804021000ab8801e12fbe4001e087346300004080100800a1f00f2a080382338f000400801115001b9080ea0873da500018c803c0802ea3006bf480424fab2000206ea82000a8162910016c8a68e80006481ac4003e080035b011ad0811208002a100e34c808a080e9ef0004c880260800515012494805898dd44037a22c31800904bdbb8001c080206900b6d0800208001af0af18c8052,
  0x8062170025bc801431a614002a8f19c800a2084285d00016c80180808ad700129480ae084c8850000e8800c032810000649a5fc00220800ae50262e0806208248ff000a548006031550005e080028300bdfc8002080a2890010108058936c60003e805784000611e56800346488d000ba08000c702c52c843e01d700014a081022900216c83b4080049d26e17c800c049a4c004a0b51e8100000880400757f800120800dc918e3f480020800ce5001a30803008d310001803ef60001808010e70031d080ba1d4694000650d25000160801a2d07797c801a537dd000780800a6f0021a0802408002ab0bb028802408000bf09bff080042a9e5800500800dd300d708805a0833d81000544801c0807835003b1c801a08006790985e880180800d876b2078801e08005fb06242c8048080067f009be4803a01b3a80282406ac400380800db70fda0c800c0805b87000b8c80ac,
  0x80e5a3000a948018080009d05f20480160423d8003c0809a9100438081022ca17400020ff028007c031980003808065570016d08046081704100047480900ff8c400366a3fc8005404c9b00156080e9b900531c8008bfc51c001e1c65b8000c055f4000ba0f7ef400960951a0017208001010265d4800e0802027031ea081f80af490018a08027370774cc8290083ce9b0000ec8088089fa7f000054801408012af047abc801c557f34003e080121f001a50806a19844400840821b9f00006c8002061cf00004080c349006c7880680836a69000068801c0800185023be080327cdecc001608009f51a50508084081b4f7001098805a02dda40056080015d2c6438800402b1a003c00803c890073208074080041901e028801e0803865000c44805408011a700fbd481e04fd49401fc081000f0019bc80a817fa0c0012081a6800021881d40028,
  0x4800002cdc028c00408001250423188032078904007c080119b0030b4802a020178002c04edd0002e258d740036086e1650000a8806601ae8c000e02a5c000f4080006d08001190213a9015001bc78000808001cf00afd880521d41bc00080801aad0014bc800624296800420a162c05760ba6c801aa080b1dd00052c800a0801e3d04ce9080c2080955f004a5480120ba24800700866c230000a8801e08026cb0141fc801202e15800785e6668001407e95000340803af30051d880780814bf3000138802605080c00180805a1f0019f4813208011a50705088034080020b03ef7080a80800b8d4b5fa0804e082785900071480360e0d1800c0080c77f0030d8806002eba800aa080d31500409c80660aeb6e900000883b8688d8802ba5fb4fc000a062dc0001208000df08002390204cd00120a5138002a080b9d1000c6c80080d4504005aca1fe00006,
  0x801387086ba0801e2356cc0012080017541864080480804c2101dbf0802a08004a325ce4c802e01e18000422682240008080dd23000634806c06d54c00a8029d2c003608005cb095488802e08e7f40098161584001e0807ce50180b0800a080006b1031dc802c084515d0003a480be08025d9006be8808603d624020808009f5003dbc82000800b89087cbc8018080bb6100013c80120804ce10032f880700a5be80050081b9f7000a18800a08331b50007748014259384004603ee50004a06ae1c012603757001e694b23c00520804b3b0005a0803c0828261000348803e180001d10a864802e0800bfb022d10803c230a480042080513500264c801e080052900c40880240804e5f0348f0802a09fabb500000c8026080e58b00019084c2080280d0b670481c2084d61d0000b88052147e7c002a080016101a0d0800208001a3093334801c01c56c004e0805c4d00bdd8800c08199930000c08020,
  0x801ead005d28802408636000225b24d4010a080139109f848803a08005fb1a4ccc803c0801237431db48032087b73f0000f88076088b20d00003c8086080b8b7003a4086640800a9730f7c8801e08002cf047bbc804408002a101d15c8016080d513000258803002089800065b3dc4002608001cd080023b011111006a543534003c080159b003dec801808002dd35e17c800836a024004808077e900034c8066089ba8006a8a2d8401bc0f1c1400567e4ff000662f9bf4001c97bf6c00083e467c004608005030abf308038080085d00716080220803be300c504801e2ac720002c0af221100000880820b45f400420f15000036082c83d00006c81980823ac50002948210080cde500018c824608002510091c88008021c9800540802e6f05fe00808408016db03ca1880121e8d14002a0818e83001880804c0803dbb000bb8808c085064d0000508052a03f14013e09b73000c8,
  0x1ca05400ac0803c97000474802608004cf0cfb388028080009d19beb8803ec941cc005a0806b230003e8808a039bb400040805e9f0010bc801e2384a000a860a59000f01a26b0004e0818cfb000324808c080307d01307c82a40806ee3002a0c8168025c8c02ee01b4f8006c0802d6504d7f0802044f0f0005e262fbc001a08018550cb8c0801c08031ed0042488042bf87c4003208051970324a080ae037d6c00120841ef7000460803c0800125115eb880b4080618b01a54080e415eba80016228c9c004ac71b88004208022f703091c80b201d2b002d008006790899708290956950000a1bb0dc00543dbb64012e0802329040ad880a00800cbb00c918806c03222000a4081b059000098813e18ab14000c0c35b2d00000480120847c350004608028080095f00ed308048085380009e0800f530252c480160529f80020548f180018,
  0x159c380078080dd170074d8803408001010800209043051017c080028d08002f9009639003603cc7400ea080507100a88882f8a5b4a8008c01ac50001c964218003c08064f1006720805a0fb9dc001815a3a40038080bf5d0029a4807808011d72d067c827a080002b08002391261990006048684006c342dec007a0809f950009b080fa0806d27002c4c806809724c0012a7d6f8001008578ad000138802a08204490000b480540800d5500501c8024093fe4000c080da5d0003b4800c053ed40012080033b0064b08030080008b2c673080140278a8005a080046911c8e4804e0a384570000088070081ee80108981918026c0800751016270806a6a5054000c08025e1063dec8002ab02e000540801525003d78800403c6f001a40800da3002118802408eb60000e31f0dc008a04f97000a8c7efa000900cdf4000ee02259c01c436821c0060,
  0xd28ac0002297c88001002b03800240811a25000f30804a0298ac00280e8a4c00020802dd3022ee88028082d4610000788008577658003c32d71000f408007e134b078800808006bb2270688004198990004acb8b2c00be148860006008003051d47208012080013708001d3034ee5008c0800529047d34817208008690806408384081a3cb0002888558080e3d1000168804e3c75fc001a083444b000358805819de68001e07956c001a08004bd040d68800c97018000125f30b40022080098500b418803008001250800133244579002c212fe000060945dbf0000148004751344001808759fb000084802aaf5d9800200800a390074988006080b569001d148004081963900215480303ee98c003608236410000a88042080e60900012c8014080430f01daec801e04cf40009a08007b515fc6c801a158038003c1e8020008a5ae3d4015a080074b02533880f8,
  0x8041ef001ca0802a0818ead000194803a0b1c18000c08000531a178080140807e290017a8807202f05c005465a1ac00240802fb3000544802e08649a90000488012031e5401380c27b4034e0800685049188823a0800f7f3413f4828a0cafd00028081da9d0001e0805c0b5ad37000008800a0ab96c000c0802d8901500c80064c79d0008c0802e01034be880529fea6c00200b711ef00000480960ee3d8000a775c44006208002f9066a90800c080402b019a48803cc5bd600004285b8800020802eb102989c804e0800eb100590880060801085016e34804e08fe9000280801421058e00801a0d070c006408034ff04c434800e27dad8003c0803bad003c70848609653c0426037ef8002467249000348a35b800302ea118005c08000890c5030801c0c25f8000c080004731dd00802a0820ce1000cfc801404e5bc002808003d1004aac806c,
  0x853cd0005e08006793133d480060800dd5435d68800e05143400340a2354002402691c00e0080042502a1c4807c07e264016a080036d03f2f0847e080098500a53c801e08013d539a0088102083e0110001d48098080325900116c80220801b9105d420803208016af00338c803008006b90561d4802e3c2880008403946800440819a3b000110802a08009079a0dbc801806d9f400300806b95001264801638000035b9520808a080afbb002a248062080aac5000938800a080439304329c8014081140b000794800408004490122ac80080825b370004f480340801343001944807e080446f01347080c60806f1f00048c801a01c5b0001e080e363001cdc803c080178d223694802808020ff00ce4c827245846802bc9979b0006808014cb014c2080045efbd8001ea8027c00240892029000084800e080365904d6a880840800f290019f080a208006df10a12c811e0800e87021210803206920c003408715010000b48002,
  0x37ce3000bc0a0ef1f00000880580803aa903c7f8805408002bd080036d02c221003636a8cc001a08001bb080078d00c681006a14328c0446083be450002e080a0475920004e0722340012080074b008520801217706c00600812ff500354c801e08000e903db0080180f8730003e05f7bc003458d10c0032080c989009458802408002390086c08066120c14004608a31800021787cc01540b63340032081c4ab0005f88042d4aefc0018080085f0111dc8006084a0350000588096085b37f0000bc826e1ee01000140802beb0345088076080788b00294c801e080af8b0006c0800608004431c62b4801808003f5080050300735d007e08042850019f880a4040940018c08003052fcc98822608015d704b9fc805606c6100082080962f00128481a606f0a0002a24b2ac004c08000ad01b15c808c080a340076080092503fff0801e08027950bf1fc80680824a490004348012080129703854080a8,
  0xe2814016e0d719801aa080401b00bc848040080283f011694800608005110064c880260c0d04005e087c87300006080060c2d3c002a41ab4000021f579400ca081262b00475880060800d1f002ae4801e08005bf010c208054ba96d80018081012f0004f880c8283bc800ba08058ff0002a4800a08000c106963080b0080121d3275308030019d9001c608003471540d480300802fd10034bc81687bae6c012608002d70069a88026178114002408f3f4700002c807202f75000460d5744006018321c0032080009d110980804c0831ac30000d880d22bf68c015e4b0ab800a60800e8f1d71bc8026021e90000407c7e8023c0b0e300076641c7c0164321afc00845ea72c001808001f7080037301379d0054db8144008208074410015d8804807b6d800260deb740048080000b17d784819208026dd001768807e086aa5f000134802e,
  0x3f748008408113b70002b0840c01d9e80410080083300fd488018080562f0037888004068700003808001610800223020cf100282250c00014059758001e0800f4300275c801c080040f5cc184800c0fccb4003202b2b800640802e79004b6080122cbaf4001208237c50009d88062d1bd2c0010080686300c12c804e0801795000d688014023f90007eb4f554010e080028300d61882d49214b0004808059db0034e080446e2a380012193da40004080b16500014480240845b0b0000b4801808026290c4e548036135cd8002a14d4bc015c99db3c001408021af04c4d4800a08390890000c0807e0f53f40074082580700006484140803e41001814800408096a7001fd4802a033e2800480969e4f00001880961bdc5c0012080015d08001a5028579002006ba68004e0808207000a64801208000ad134ed8801e0b80eed0000048034bae7e400aa85bb00004e,
  0x810f69000540802a0fdd340014082fba500009480426b3b400036024fd4001c1c071c008c08070ed000914804208071c900328080060800bfb00272c8040578784005c0bba6c00940ac46cb00000c802c080003d2fb604821058ce4c02a608021490015d08048080069d00b2c0853a07a194002204fcf800440830e41000280805e0800359011a2480240800a8101d5ec80086d5094001e080015b015fb080046bebd8000c0855300054100004f9c7ab8c018080155f02890880424e66240056085d91d0002388022098210500000c800c01d31c000e563a70001012edf000960800b65010194809608008e9001c98801810a6e800a8022878002a1173b40018080085f005e148066269b98003008018670015788060332178009008003f10800551007189001408038e3057820802e89343c007878b124000808024fb010aec8076080008b072b288110,
  0x801997003360802c0335a8000c03133000160802197025074802a0a1190003012f270001e0c7644007a025ba0000404a6e800f63f839400a808010fd003d5c8102081cded00016880bc08001251a2220800c080038f03a4a880720800bcf00e51c84020800d85082d2083ea086bcc002e0804a5701497080360f09fc0008bbceac00224e6690003c0809395000c4880080800869187dc8801c08018df0c0b7080502c8850006608005fb00d9f4800a08024670533708084080010f08001190113b9000e080314b00064c80e831d364002002f2fc00760908d0000808039910551c08046a0184400180800ec300504c800c080658d0018b4802c08016eb07228c805403ae4c01201fe10402020800c9d11b2d884d62b363400e808be5400725d8538000208000e5041a8c8058245574003605c6b80060100003d0d07b8801a0c2a1c003a,
  0x807051001c34800405f40c003c08000b301875c802c080a04f00023c803ca2ce6c000a08002a1027990805608005513c1cf480060807e9d00dc7880e4080068500367080be5ea94c001406826c00ca0800e870e8a5880da08af27300007485040807577000e148300084e6af00006480160800c950063f0807e08001cd0342fc800208000173dbcb0803608019db000e6c8004080170f00c17480380389740004080009d473124800c01ab440050080051b3c2e048046080002f08001256f0cc1005a7d2fbc004a080142f112b38800a08157990006848012a9c440009c083066b000108803c1c239000180cfa20002a0800511008154800e091a97f0000108006063a8400f60800de5006ce881c608003e5007b24807808179290005c480863feb30022801ca20021c1e4358019e4b7b2c0058586b240032052e98002a08001a500c3d4803a193ad000d81e8d60003c083b980024,
  0x8031c3045c5480142c12e400280801c73001a04802006ac5400588301e400f0080ab89007ddc831a08090af0007b88018558d480064080401b05916080360e2a94001a079600004816567001201043900222080023b53245481e4054c24000c06d524000c2131d4009e077b2800524b4e9c001e080051100c2e880140802e1f008bf0803401b8b8000e081a9510001ac800c0803f3b025b34805803d164000e01e8680046080669b00474c8060089acc005c080553d00fba48076036a68005608009230186c4801c300f3c0078080008b5e9734803e6134f800187e9bf800d60805b67002604808002d1cc019c080263500228c8594080002f04d1fc80480aaf940002080040f08005a7008559003a0802275002c3480140a4324007009c1af700000c80bc080ae67000184804e0800049080025f085f49002a085c5ab0002a48012057e90001e,
  0x3f5a2000180836e650000d08006b157c400b208043c704350080140800355298fa8801e08307400160800883007cb080f2084be8f0002cc80460b8e00002a0801e71003ce4801a0ad7c8001602937c002a083233b0000d880e4d04070008406a6680104080243d0010a0805ea71e4c0024551484000608000e508007eb014911001408001b124a3d8801601aea40198694e84012e6a249000340807c37000f48809c080148d0539d083ba74e11c000808021d70e381c801cbd098400360819cc30005b880560800c7762139480ea0801433000e088054080134f0013c080a0710d0000740eb6d80012082a6d700022c801e080170f001e3880a0a77528036e0800d0f0078dc8070571284001a08132f7001dc88046080122302a9e4804885c17c00360800bf544df0080080802333000650800c4242b8000a0cb6ac0054081a5af00039c806865389c001c,
  0x48d74c000801d77c001e01bd0000300800ceb02b12080180803749000770802e2c7eac00ae09e22030000188056080096b00ef54802423fc5c0522043880001008002f909a9e0803007410000020803d3f00055c800aa7461800cc0803d73025230802a851754005c0801c19003db48024aeab1c01ae08586001fa08016ed00299c801c055df4001e07e1980044080413500d75080481416a000120226dc010c08020b1014d6c80200da4bc01540810b95002b5c801809eeec00daa90fa8003ac744e400480800ab5040be480260800ef900926880300800427010378829e0800821003f5484026e75e8001a08067790011e4806c01e0ac003c082051f000bd4802a100000d9184d0806c0818659000178803c080094900760080240800ed1002ba8801ca1c880009e0800a49014e24801210cea000224d00ac006208096cb00edf8803c,
  0x14b344002a12eda8003008ce2c3000018805a080fb8f0008c4822405493400cc0801e9500235c82ac313a3c001814ad6c001008016750118ec801e0ee95000060a71f1300000c8074080709101b72480a00800dd51375a4803004d58c0092517b080010080c6b3000ac880360802231025e24800823413400100baf84000e0800bdd01bac080a0027c0000600800607bd9b4080a208000891d183480ae08d639d00006081e80800355080044500a0d104d808001c101dca08026782404000a08c640001808013071180b0809c08001853b47c8802a2ac9cc000603d4b8002008003ad0687688046080750701494c80084e9ebc001e05206000286d61d000060800fa107f05c800602faa800500800a3d1d21f88082080051503a5fc832ac51480003e71378c002808009c7002a0c800c08200b1000234800e0f0e800060144bc00036080954b0074fc8004,
  0x7f6f80026082703700011c809608845830000408006080a0f1000dcc8054080009718916c8006080181d007280800c5555c80036080127d003c448022118c68000e08039af0328b48012080002f16cfd88094321ab0005c0d6f8800640801979246d50819a08013d9004844801c9c37ec04620800251018060804a0800445078aac807608005e7d22fa0809c01de38001a0805b0f015a2480b2136e30005a0a2c840078080227f0011c4806208172630003988048080143b03bb48806cbc7c80004e0801c3d002d94806003e9bc001cc2d2f400240815745001a1c80180806fe901752c801208000a376d8b0802001d11000661a3f2c0006080f50b0001b8800a45ac2c00360801511043d588018080615500dfc8801e404ff40054951bdc00200802c09000fac80942bf11c00120bca4800840801aa700d77080020caa35b00000482b21d1ff802160225340040,
  0x3f03fc000202d058004c04c2c000140805707001798801e080568d0033f4800408001cf01788c80420806449015bd080120941e4d00000c80560803235003c80800a08000c507f8cc803c0819517000534808608021e5136fe880f401a70001320854de500006c80f008001d3080023b047d8501402625ac007c04065c0062080729b002f808018080170910c63080460800313b68fa4802c30fe5c01420800c9500589880020809b9f003a94800a080928d008970800c08fca7f0000188092845a1c019e09e245500000881e402a450005408000a7029a4880560800c250463e480340801c33004614806e08030b900fa7881d827091803ccbc8050002408003cb309648804e01a1fc000216410800040801e4d00234080141d49b8003c0805deb000b20806c08012b317eb38801e4ff004001608104890001208014ba94a8007e08005e700475480ae6c7ee000f40801fe1006828805c080033702fe408004,
  0x811a730017448006bd6380001e080263b0708ac805e01b228001e080279d00068480140827ac30000ec80100808cf300162c8002200000733e000807c2b714800bc556190001008003cb0cac50822a080017b080084100af5500d2086c60500003881cc5a996000e40800107080041b011b99003cdba1a00026948f6400be914478014c0817533000140801211502400100800a75024114803208110e1000688804c0474000270080025f119fa081260801021008424800c1cc8fc00da08c7dff000068804c0394b00050080016f055ab0801e0800ae500241c8004080f583000fe4801878f09c0026083671f000050810e0800aa982cf1c800a08000c7210660800e01db8402da08001a508003050170d1025e08091f900021c80021937300012091744001e72c950004813756000303ba100001208022f700066480ba4d0818003009db5800242df1c0022808030790144b080ca,
  0x41c500006175da400c6080020b09b768809c31dd40001e081f2130001248772080136903d4a08050080037100a780800a03c4ec001208fe291000018800e8620b4006a1c8738001e194bbc000e080022d007400806a098a0c003218b7c800ae24f9ec00240801c8d002354807c2df2c4000c0c843c00420800ac1002490800c08001f30148f88060232068000c080040701cb60801e0813a59002cc480120806367002040807a025364016208161fb002758800608051110143fc801608001bb171d50801a08043cf0086e4801608002ef0dad90800c075b58004e31c55400fe0a3c40066408000e908f868802660da8c000a1864680042080229101086c800e04a7c80024080064d0300b0805e090c2400420802b1300ebb0803c039e5800300814017000d388060080085f02716880360a1fc4007808422530002648132110d480086,
  0x80572300404c80180519bc003a0821559001500800639acd400361ff9f80050af7f18000608002e308005650093ad00403b20bc0156080116f00489080140802ecd0009088030485ac8005a025a3c004608010690b77988032038c14007e82b628000c0504b000160c95ac00200816ae300021480462c22a800500802ba500182880941e7e30076808004eb0058e080240800761009558801a48614c000a080068511a7b0800203fde400300db6dc00220d0b1800140801c4b012080808a0801bef034ad480420800dcd004dd8804808361b5000118800a080e1ef00684c8096064a2800201081a8003c11fb60003472fe2800324035d4001e0802db5006c88800a080098900d86c803829e1cc005e0744a8001497ded00010080120d079ef0804a081f7e900013c801c0948fc000808037a3001f7c805a14d5c00018,
  0x20f970000c0800e9b23b398801808008c313054880fe01f91c001001a06400147faf1400400800d0322298480120fae60000e0801777001fb480288dd3ec001808000df0364ec80840d6614000e0800ef92fd9e0804601ee94002473008c004a02c548052861d6d8006c08a1700034080f96d0001c8802c0807fcd011330800c080063d008ea8803a0800af300510c80064608d8006202320c003c880b74004e08012fd04b82080280366f0002008008dd011750801c08306610008e8800c17e680001e04b54c0012080448f0005a080120801945018abc807e08007279990008050904820005e01b204002408000df028d4c830c82ad2403c00803ea1001a34801a08027e3047db080340807ba100da28806e4e21d4000a26f3580026080d4690001cc80960808eaf003ac080ca08000e300f954801402d61c001008000a33db12c8020,
  0x81354d000280800a080035f40f0ec8018211eb4004e08028d501b2a08024b5c788009c08023350e74208210080123703bd00843a0c523c008a0800c77001d7880304a6398003a0480fc00240803aeb001dac80440800d79018184807e080003b052e3880060800653008d7480061b74c00072080055d0da524800a080033500e508803c080011b021c30802408036f70008e8803e2b69e4006c0a990c0048080334700c43481140867e31000034805a0807385001f78802208053990027fc8030088731d0000b4803c2b884c000c080090500c62480020803ff10013f0800a3b1d8c00240264e4005c080091d031cac81f2080094d05d4a8803c08001cf1d61e0873213e43c00241f86bc001608003c71c801880120803ffd03d344804a080025109de50806abcbeb4006631d2b00026b1dffc004c0764c400a808000e51850f48012080113901c458802a080268103228c80060e12e80054,
  0x8075d90001f0813608005e74045bc82120978200012031a74000a08000e963643880443f2920002e02232c00d8080632f005eec80680800e8f00653c802e8f3748000808008830c9a58800a0416dc003801af8c00041e8e2c003e08005510e5790803605fbe40042056ae00004080071f3cdc6881141a955000a40ec76800d60b0cc401765d4e500462049a740022108708000208509530001f48084080113934f934824008032d10035ec80840d14ac000c0800ab500d694801c0800745064bcc8008080098f034dbc8004080014b00f2dc807e093f90000c05c1480018247428000603ca8c0036080007124b970808a0800f953edb4c804408006cd08a8a480660806511003f38803008000bf8b292880e8081792d0001f8805a0801085000fe4800608006fd0a8e28805c08001a300dfc0801c0800e7d350328808408000ef0800313079e01001e4232040122,
  0x80110b0285988018ca9be8001c08002ab0d7820800c0259f800303902880002148144006c0229fc00660226c000dc0d03c80426080bd5f00036c8060085f39b00003c802c0802605000d54804e080b3810007d8803008046c70004d8800408000c502a06080080802197006910803c080006d0800269026759000c08002f908003d1006b01001c01b7f8001a200654004814387c00a824f484001e022c48003408000610f46508366080042d0238d4803e0806bbd0079e8801c062f700036082f21b00053480080800c111ee534806c0803b11006dc4805e227280000e1a6fec002a08093b3000190803c090b637000028800a080359b028adc800e082091b0000b8800a02016c007e08000fb08002cf00e53901c208001990249b480145b633c00302c86c4001e080017f195350802a0800e57062ad4808a0ec858001008005294778e88026081056b00020c82e608008bf00ac5082160e86bc004a,
  0x800097027b40803608020270249e480081bc04c00340800b3f11130c811603c05000040392b800a838d1f8015608000c7080071301e865021c08002f9004d7c83b408003b90071dc809601ba200008080c81d0093d0805a054c7c00965164900084362578001c104cd0002c0800a7b082ef880103a25280020a24d18004c02c3a0003e08019970180ec800c29ebbc002a0550b8002e07aa6c00780803f5f019bcc80aa043aa80012080953500069480dc0817bc0038493844007e080403f0403308048080076d005200800c0802029000b08802e02925c012e054cb002560802ae30034448068086f4401c035084401042a2be400483120d400287c77cc0042a03ea8002ada31840092080baa3003f1080220233c400262b82c000340809b59000288801e08009890171e480240823dfd0007d482c6,
  0x81307f000180801a080bc5d000d6c8028080006d040674804a029be800341d6a00000204f424000a0800281008bc8803e08178cd000ae4800608002b3080041900d521005208004bd185c1c80060826677000210804208001eb2aec7c802470fa1c004e0d4178002a08000a3080042502fae50014b6a92c00543775b4002204a1600002c9917c001e080116f01a4a08078080177b0b68f0828008006fd730050801408015650016a8805a098cfd7000014801e0802f1107c088800408011f500531080b0bf6cb001ae0801f99110a6c802a0801ec70b1d80804209071400d208021f504d2f88236675d1c01a8080010702fe8c803e0802947003520804e080047f00bbb48036084958b000388802441df50002408004d52a6f88800a03d62c000e081743700032880a6027d8c003808366a30002bc80547d3bac000a08009f503e8e080420c79d4001204cf380014080040f3dae70802408023f900ad188004,
  0x41d8c00700a3a9400360805449000360803e01d344002231de2000541ec078000e0805d4f00120480460801a2d001a10801a037aa4000409f946300000c802403a53c0024092c11500000c807ed60f3800a86e7e88001408009ad01313080e808077ad0099c0800e4c099c00360802c590007488042136f24002e0800c73007c3881881c3a7800760894f910000b4818e080446f0028c081080808ddf00103082fe08003d700d2e48150080123701a0ac801e0a9368000802e6d8003c2117f00048080296504d8408040bfcdc000380256300042048a940034c613a400301bc90c00260800859005588800c02bca000e80800a8109c3308006085ff890001ec801485f34c002408003e525e3d4801008001c90a7724801408d5f550000148030b89ec4008208000ef00f138807e69a6bc01400802eb100119c831e0355900538,
  0x80008b08003e502a0bd00540801d4b02074480181474c4000608000c1080016f03d989005408008c362b3c0802402835800360813a2d000e5c80a208b84e900002881a20806f8f001bb4801a08000fb13ab9080408b04d000500cd8500042080169700296c802e0841f8f0000f0811631435c007e080552b000298801e08a056100005c802801ca4c018208037f30004d8855003ce88002a080336b01b6b4803c0800949023994800c287a54000e08001cf0306088024080605f01bbf0800a08049ab00fbc48008060764006003acfc002e08000ad0cfe10807e0e41ec002608075fb014ae880161d0844010808001a500d4c48086081173100092080b408635b90000e880240a62961000010813208001b108006a101250d0034126084003808011c30077b4801608008e101ccc880bc01a5f0015652f24c01061360980012080064703206482705a46a404a60801837000dd8801208024cb005fbc80240809725000b148018,
  0x2d59300024080048b00bf6880540800397006f20811e06e334014c08754c10001ac80a6100001708000251e6481000c0800bb703bbc8801e22caf4006e080013d080016f061991001e0800bf5083144805ebf1f7803f00800c0b00d758807e1c8bf400501d588c016808001a508002ef02824d0018b85004011a023738003616bdc400062c34100006080033b02d6a48034022a1c003e080247f000ac0803a036f0c001e0829ac1000b1080ec0800b2306b48880422149e4002e08005655304a8802002b858000c0804f67016780801e052ccc000a08007ebb9cbb0801a08091f100bd748004080016108001a318ecc500080c3c34002a09c7e39000010801e082d72d000274833a08016e50699608008031f3000280803b11005880805008363250000e080460801faf0b3a0c802a080000724ea00800e080023b11f1dc800a35a2700014080059309e37880ea0525f4002408062d50032cc8040082425f0008dc8020,
  0x800067080013d25b1c10006080146f10c0c48024080024b061c0480cc02681c002e0800c2f5ff4a88026080010107b8bc800a8c49d8001208016c300155480d208008e90c963080362b45a403383a6ef400b8080232f02e74c83cc09846c002c0800c07007fc480160800313944f588020080730d00d6b8804e22fc540012080a30100035880100523f80062c3691c0016083b2990001388024080013900da70802008019db00269080c0196670003c35a518014808087b30001c8806c080f99d0004b080c6080021d0849fc80201c6ed4005208003fd043380806208000c53e885c8112080ba0d0003d883a208002871484ac802c90c0c4000660719000584feb40007e0808fef00771c80500301f400240800e9504ca248018080151f101df4804c0dd1fc000e0e150800c4090f6f1000030810204d8bc00060801a7b0094e0800208007eb03d75c800c9e362c010208d7c00018,
  0x1222e800280aed68012c08ab7e7000030833e08001330c248c8052022470023403d4e8002601aa8c0010080d34b00024c800c0d776c005c16f7a4001608015672972408038080119b0036b0802abcedbc003aa1db2800aa07bbec003403705c001208024dd001ba8803e11a0140006cc07a00010080007f2cc100800e672584002408015412419fc803003856c00a24aaa580616080051108d56480240991d4005c138ae4006c0821b450001dc804608005d55b1bc8802a08004430a1b4480260801655000da88006083a2e300049480b8080003b1e5724802a08008530022388084080014b02b9b080320800283012e3c80b427a364002e0895bed000048803c08014b72e3b30806808002950800313007281001cce84e8005404dca000600800043080069d0841210020671ae0001080fb800036317afc0038394bac00280814c650000cc804a,
  0x20c7c0006051c30002cad5aa800248645f0001c08050e3004e1880960804d29000414861a0ac498016e080d99f0005b48076039270002c080138b00e0a8807004f878002c0800f470042a0800a082124d0000e4802a08012df1304e8800c1d6a60004e08031030008ac800c045e04005c4a309c001202b490007e080046301292c80720d28f0009c0800a67001a988028034728017608056710006d480160800f4d0878d0807e1e1fa40086080051712d0a880642bd64003d208000fb01cfa4810e08000c70ba78080c60d587c00146da54c003c1d32c4003614de18007e09482c00041d24f4001801db74003c080013d080077300f805015e76a08000180800599407fb0802a97ca6c008a080b54b008a3880b40800355015980802e0800397004884802a080022d3437d0800208032a70072dc801e08023c5000b30803008001cd483370806c,
  0x80c547006440800aac6efc00260800aab011a20801208182ed000c948012080122b00f958804613c884000c080194501ef3c803c080cf890003fc815e08001751a11c080a80800761185110810808000e32855608238660f30000c0810f7b001cc880081e7dc800300805261001fa88016080411500111c808a080a80b007a88801e5bec9c001a08009c710c238822277ce3c018608003ad466c4881c24b8e1c011a080cabb0007908010085abb10000908078080009d1b0f6080546534180014080110b3977f080880849f3d00024081580d92500006032edc002808064150017f48048277a7c001203d380005408053f301d5c88008021b38003a08004fd020e14801815e634000208604810000e0800a08015c100744c80060a2300009099f7e00024032a78001809aa6f50000188018028068004a4090cc000a03cb1000420804bf7035eec80e02960240088,
  0x6381f4000608001d3040760801e32734400700808a2300b34c807a0803bd1030850803c0800b9b0029a8804281259c01500810c5b0002cc805e080004f06016882d008160f70019f8852e0800071663c3c800602af300014084da370000c8801e085fc3b00008c805224bef8003808014d5030bf880480697a8005a03280c0022080010708001a5102db10008278f600096080074b0b698c80240800e870014548024080078d022e7c803a08000710c4110806e080cf3b0022348024028fc4004608000fb0dc3808032ba143c00242500dc003a080052f005220800c024f480014cb2de0005408001f70386d8804c087c47d00006081520904d7900001c800608001a31af230812c08007579453c8823e08835c00aa080036d022af8819c0aafd000123a35840026080154900f820800a080099b018f24808c03c80c000a38eaa0003208046cf010cfc8078080436901d7f48232080305b002a4880d4,
  0x80060706757c804e1b0b2000460803eef00cb3480260f4b6800363d860400700829b4b0000cc8108087f499000024812816a20401ea07cb1801580801517002398804c0801ead068e80808001a080001003df20000e0807e2900278c806c08029ed0615bc804008021d7004c4480421065a8008064b7b8002a07e98c00ea08000b5085540804c080425b0007f8801806a038001a0802ba30255bc803a08005930268b0804808002b300dd408036b7693c003c9ca50c007e1b22e000e0080067f2bf9a0807602492402ba0440c0048c0823d59000098802401f5e000280800ed50011d0800201eff4001601e060002c6ceb580036080125f052dbc800a1c8fa8000608101f50011ac80180cdf74005a08169970006d880503575a80010021fa800fc8c9a60000c072e2800421d474400240eb5240008,
  0x22af6c005e0801faf014b98824e07dcd40006080189b1e7060802851f3f0001a26d74c00040bc40c004207aeb000ea08001610800373052f8d00720987480050087cc8002e0804ed700f90c803c0806227002c1c801a1a2c7000640806b230021a88024139b600014395468003008132af0003588010066c7800080323a802e00695e800f22207a400a2080071f084a40800c37c53800960803a31008cbc809a0826b1900019880900800a3900706880ce08001852e111482d40801c27002ed48062177aa000660837b1f0002cc80160800233013ba880060814fab001914806832aecc003a0801fa50200888044080a3db002d5080120808d230022fc8018080031d04612480ca6c9c180026cacd5c000c6dcc1c004c0800067150c0c802c08055d9000d9c80ee080608500037880149b59f0005253f25c021602bbc00074082742d0004a8804e,
  0x845653000058817a081fa69000104800404ad0c006c08006a302c79c80020802443043a60808a05e2ec0012085d18009609d60ef00001480220800905098da8809c080242907d280804e0800c9d001b3c80721d9400004401b238000a2b1484002a08007cf11dcf0828a4963c4000a32b998003208004c700955480121e19a00064144498004a08061cd00729480100800e7110bc9c80ea25083002e413407802680808717000bb880a204bc8400fc0a457df00000c8038080033b0141f4800c0802dd3018b2480342f8d1c000e080055701b5f0804c01c608003808020ab01c408803c08004090326908016080077989951480260806371000578807211582c001014a4ec00aa0800047153a6080ae080184d000f4c801c0d21ec001e0813e1f00093080aa0d1f44002a0801e250013a8831c080a3b700069080980800d850cac00808e0801e2f007d04809e08002d709e8888132,
  0xf6990001808000f18b3b0080180801517291bd08006083d5fb0000cc8042d629c00006080189d00263480200800f2516dbc48058b82aa4002a063570003008547b70002d0825a08000610ddbf481d4080085d75001c8072b92ab000060801a3f0015a4807c0800d2b04e05480060800ae717fac0802a75e9f4004209d4f1d0000188054bebfc00030209d6000da070b04005402dd5400281745ac0044080586f0098e480dc400d1c006277d550034c045bb8001294355400264812f8003c0c6c70000a08004eb1b3aa4810e08000350800047060301007a1d36fc01f2197ab8013c08c6049000090819856988000080810ad70036b080900801639005110801cbe34b800800e18980004089e4f50000908006263e8c0002080047f008800800c01c43800420802ff9001a54803008058f10093a480a0080089b0e36dc81b208759910001608294,
  0x32154005a080229d03cf78804e4745f4022a080032908003550045c903cc119e4000420800df30064b4801801d8c400100803cdf030804806613242000aa04886c021065ee74008ab84df800960c8d0850000048022082e1db000318802a085f51300009c804e1330c8003e08028c10016cc803a0f17280044100001f2191c0800409370e900001880540817a59001290801a9d8a5400060812c13002f30801c02ef98001e0800fd100504c803c0412ec00a204cc20003c16366801b208009854a3bcc82e805e21c000c1453840052545a7800a208002dd04299c8060088a15500003c816a021e200240080327b003920800c04efe8000a080277f0f33cc804e0800a7b0fc25880202a4928006c0cb80000a2272e3c0022080cc8b001b48806c05dba00042735b34002401c68c001a038720005e590694005a,
  0x1b7c8002408000df080013302d781000c5a574800b608002e702bab4800a05626800ea081d8570001d483ec03c844003a08025190009d88026439dd4002e2c9d6000800800761193820801656594400a8589764005008b277100002c80be64d1a800840803aa5003d80808c0804325002ba8803c08089b90008308024080082702fff881743a2a40002e080187d0cb4848126a4326800ec432d40002a3934c4005a04d788001c080ff1d000600853c56838800100802635005e688038069de80016080d8f500138c800c03efc400a4088cdd10000ac807008011fb00173480323cc8c8000c080890b00061080120804cfd005cbc80340954e4008408003131b117c80080805eb701c77480760800851026e8080262540bc002a019fa0001e68acf400180f27040006080016f08005db01cb89001c6141f0006e022ff400660a4e480046,
  0x8076b70029b480a02c2ee40012080001f08000291be0b900a4081ccd9000290810205a9d401980801d7b110404803006858404f608000e502199080660800313009e34804e046998000e0283cc0006157880002e0824b650000fc8080911774002e080048b05eea88054080042db2d76080080855955000230801c0a4988000e0575b4005208000a3088728802c08005810e5cc0802e3e7f6c00500d0064005e0830a2700010880240800fd3000e40800e0a1074000a0f8a3000ae080a3550022d480080805083006644806c0bc34c700000480e80801db710faf482300800cb30015a48016080051744c010808008000e3037190c0046b78e800a4d87f60004c0805df10115c8803008345c5000108804801c428002c080009709184080108204a0001a0800a57005384806c080210d00d0c481c842af3c009a0cbf10008c0672f800e8047928008c082a2590002308004,
  0x7103b0000609713c00ae0809241000e98809c08005994229508066019fb400d608003770284b8808601c8dc002a08278d7000118805808006d9004458808608021e508531c803030a0fc0016080016f036b10809204d09c002a0814e490003e8800a08001f75b370480260804c3300206880be08011d1009654800608003a10530d082b81809c0003e081cd6f00124c80240bd9013000004802802eca4001e060cf0001a081ac2900009480a801bb740042080ac1b00050880f40800f4701e48084080ce37000e408000a301cb18804e0800f7f036dbc80200803d2100b33c8006080015b140840800608026cb00302c808a08000251000083162521004608146870019ec8002059cf000580802905001aa0801408005bf005038804e0805b67000eec800a08001251b41588062080a079001a8c801e0e5b08001e5a277c00600258c4004e02051000240800a312ef1c8800601e25c00220803fbf0158b8800e,
  0x80094396e62880020801ac90097c4803a0800e21115bc0802cb081680030d93a980166d87fd40158077ad400060800013080033d0bd1010030208160004867c2d0004608000250800295450a75001801f4940018080009509ba84803609a03b7000018801e07278c008c01b67400ba0826c7b0006b0804c080042d0858d880442ce91004ce170644017a0801381001f40801e021304007c69df8c004a08023bf0017c88024360ad0002e2247b4001408010f1001234800429e0bc00140802a65003e54801014f76c000c080010d08b74c80781abac40030080188f20d384801e03fe58001e0878fe500003c800e08497590002e080541f329800340802285000870800c0800557002fe8807ea941e400c016eaa4019e08000a308001d306c78102d079aca0017a080f70900011481aa226998000208b63c001e81ca18000c080064104fdc08078,
  0x8001f789b818800c03123000620a72c401b008002cf009c74825e09b4da5000010808e080032b0b688c800c080164f0c1194801e0801115243180805608294110000d4804208007570024b0801012b3d0001e08000c11ae014806c098334023c068d4401bc645ebc012c0803fe90016ac803c080057729f38480220802acd001a888066080055700a80c8032080085301c868805e0800e7570e3b4801a0802921028e888040080089f1ca11880124023cc006e0533f8001c0800083080020909204100300802e7f001da080b46c14b800b41042b0000e07ce4400520809cc100f570806c08001af32b788809cb745c002340819ad5000468804408003df0bc890804823e3c0001008009491880a0805c196ec80004814c2000123b87dc003e3150400064080049d44a1c8805010b3580586024354015e08015f706c0d0801873e760000a080061f00624c80804b93bc000a,
  0x8026f50a4580803008061930005a080184091d00032080708d012a248004080118349a3dc80e6381388001e0809b1d00102480360801e2b0012b080a608008e9b93664801a05d8500144129608001e080095513f66c8054387ed40052080013908002b3089281005433cf780002082f51300033481061ea54801e003484801f4080644f014fe0813c080022d02b7b88138080004308001a30bbff9003e06f604002e0802d65000a208024080097100ea488014044c300022080305b0293ac801a8e9438002e080002b0b3f4c800c081fbe5000a74801a070cf0009c084277900005881fe8d6f3401300800b03058a7c800e0914e0004808011c50252d08004080010f75e8088014080002b1934e0801e080035f0078348096080075506836880183692680118093258006015955803360801b2f042c0c806608064ab006a208044097007d000028804802e1c800060e01d4003c08039af00ac7c808e,
  0x815fa10013188240c5d1a800100804c07000438800e080092b244754801c1ed4ac002409eff40068030d9c002a1406480022095ec2700000c801a080170f024e90801c021168003c0803275068ac080420848eb7000084807208008cb0031f88002080655300537481624541300052197274030606c12001200803bd70046e08014189f08000a39de54002608001b702a0f88078080183b0152488004d55d6000141aed3800400f2178026408001c9080028704ecf1020a0802e0d01e774818808001a308001c90abc150018080686900d2f480060800277008e70803c0803ea10021f8800a0800d81114e948014080397d00106c803609ce65b000010803608025b1039164800c080026b02565480400805c0f01c65c80327e56d8000a461f9400322320f00034031d58004a0c96711000004804050f78402b20ad910018c080143325606880da080033500496480120800d2b03e3008340,
  0x80006b085a8c803c08014750c99ec80340800419009eac801208f734f00006080ea042f84025a22d21800ba195f8c00460873d4b000078814c363380000a30c7d400020c4a48001e03d9c400880800f29004ac4801205d73800720800b7b009924802a08000c1080044f05034100361f4b74000c080010d300bc48054071acc038c01db94007008001b7080021d02f37d00061aabd0000c408d9800085446d80046080143b011634804e080ab110018c0813209f954001a08016e50bea78802204779c00380800943004664802202a090002c847c88000c08012290616c0804e03db0400fc08000ef01543c81f80807669000e2c805a0a487800300360f800dc0806697001e30804808018370889208032080412101e8a4800408134b7000444800c0800d3f06363c802a2de6b800440803e57005500815408001010116e8809e080188500bb64813c086f2fb00009c81ee,
  0x259cac00220801517007bd8801208000b50800883016ac50066029a7800a40800f2900614080be0f8bd40050080bae30004cc8016952338008c08015b504c360801808005272ba0f080ae09ed44001808182150003a480a6042d08011c038320000c02b94800587f7ce8001a0dbe54002206d26000320802c57036f5c84900801069145a6482eeb36280002a1ad084001e08065390145b0809808049030009408030023360001609417c003002ca3c00920801f9109e2908028080175d004c20800ca429c800660800b290022d4801a0800e571ae7c880220800115080029302472d001a08027190198b0800c2720680136427494002a0247c8000c1d3fa000080803a2700ee30803495f868000608000df01e4748002077c08006c0801597294c8080180800e214782b080603ad770002a0800c9184cea48102080adf500084881ce68c0d4027c,
  0x1a9dc003e259e68001c080040900f870800c03f0180056197704004c081b27100071480300854dc010e144f78005a08029a700258c817408034a502ebcc816e36ab00007a089789500004c80100802d43077b44803c315b4c003201979000360802a2f000d1c802a08597000f0247bd001b60587fc0016080246b008ce8804a080008b01c9f48072202b2000e294d7e4009c07953c0168367f5c004a02390000242484b800040800329065010802413f18800085e6ad80012080124701b54480700b4b9400380804fd900f37c809c0827d7900014c8022084c18005a0875c6d0000cc810418c164000c0da0fc0360424b3400100801951015a2c80140803833002e048040080007109a3d4818c08020fb0219e480c2080451100cdd082081c5d20001e086da4500009c800808009eb00613c8058080044501c3a48014,
  0x821e89000454801c5a0174000c080a90700194480620ed89001480800043080085304f1a100f80549d0003408003296cdd88802c0800dfd00953080180800bc306700080100808335000ae0803057978000081243f0000c229e9800786864f80016294c9c00f008f1f9700005480140800c5b0045d4802e08003d1190578805c1400e00088566f70001a08177a70021048072198e98004208001af080022d0452b500789962b40168080143b030ecc80dc0800d7901191c83f2080112d004ec8803a0908f4006253246000de04eb4400e21dd4200056056494002e0803dcf000438805a841d040012080002908000653ddb81009008003053f83a080ec08008210c4c88803408012cd00762080e60a80ac006c1e39dc00460808dc5002a90802c08000e5aa0198800a08001af01376480ba08005810077d0803808006d9122ae081986b96f003185f7a40010c0801bd100e6888012,
  0x800fef001c2080d408004c11249d880480800ce5014fd880180800db700645880dc084407b000300805602e8bc00040801511006a5c801808001a3124d4c83bc56b1cc002486d0c400820801f9d0462788060080004f08001df1c5049001231478400360824e3300037880b408002e7077ee080b608006170066ec81c60803ba5048618804a65dc8c0048080008b37ef948004080102501ec0c8002080269f0011f8801c0801669000cc08042c03354001a080035b007c88804067c2d80122080035f07c34c81186a332c0080080010d03b38c80343dfd1c00124716d80078d2d998004e0800a67055e9c808608056ff00085080ee0801ab900e7fc806e0801d090b009880a008000b308002931403b900140384b002080816b410000c083502373a0004e0b6ccc002a1ab3f0002204179c0026080f11b001de0804e10005d500aab4800a973bf000180800de70081c080b40802975020478807e029f04002c,
  0x212550006e08188cf000104801208a830002a350b4c001e17a8e0007c4827a8002401c7a00014093298300002880cc0322a00078131a1000ee4f23e4000c080008903039c802408046c7000bf480021c3fd0001202a6d4001c01cf4400420801a170071d0800e09668c0022021ff000de64f344059659ab98003a08014d51e066c800808131570002bc801c0b396400ba05d67800ce08208850003d4814e08763550000608044049bc8005801e258001e023c1c000c081b6cb00078c80600801b4102273480aa080004708000970e93010046082f3150000fc80180825e5f00008480925e3660007803c4d0008418f308000c080088301db90801c08005f302c178802007a618016e080006d0648ec82a452debc00081737ec0010096512700000c807808001010495b4803e08009c700179880120ab67400ca,
  0xf636c002c088ed59000034807e16092800241c8400001208015b502ef1c804c03237c001e08004b11c01e8800608001f3059e5c804a08007cd520d08801c02e0500096092842900000c8006080061f27ab4880180415f80024080b40b000480800c0b47f8000c0800a6705d4b080c695739c008c08001010c4a5481a20800fd900d488803c0800de50060f082de89c054001008046c9002afc81e00800b29008b5c80c008081b3000b7c80720bcd300008068620003c42674800066583840028038afc002a01a29800a4081cf69001ab0816c0828fc70005e880360802c23084f84801208011ab0171d8806e07858c00120810f690007e8801ed9082c000608001eb08dd4080280801bd700c87080385aaa000072036fac011808007731cb2c481640811e2b0015f485b2330ac0004011fc40003c08000610d8c18801a57bbb4002841d42c002a,
  0x809283011038800c01a2c0003c080075708007f7002559002a08028f7002d7c800a0803ba7000ba08050080a3af001240801c08005650281b8808605d0c4002e08093550009608552082fb490000fc80aa93a3a801f20940ba3000014802229f10000420cbe44002a08330c1000048801430000027d8b40c07e0815fe9000394802a56f95000180800fbb0551808018033bb0000a14df3c00d808003cb0054b480441d184400580803e29046a64805a08001bb033ea080625b6d5400a0db7a1c00140acfcc004001a8a4004403505c00040802a2501bf3c80140804a8f00199c80043cbdfc00480803d97007ecc80484501ec0062032ff00064224778004a0818bf3001364806018a40c005408189dd000c048144082e34300055488b20450a000120800e5905aa1c800a40f96800060801b0500ea0c801e05a12000061ef3b400120ad4f0002a,
  0x4437b800420d5724002423b874006608006fb04f550803c080010108003e50155790010c75b580054080ee6700021084d0d2259000101304700030080008b08541080960b7744001a0800fd100b330804208002ab01ecbc801e08002394cc070801e024874001c08005ad00315c802c040bf4004c540534002403534c012002688c006e2b2d58011e08348dd00051c820c080101f050bb4804208008710022f0802a02d9ec00463ea3f000620801b9d0b27cc8022081159d000948806202f83c000c1ee9a4000608001fd1341a080340801025020aa8809008006530024a880cc08013af01b1808042083191f00035480780800083272fc4835608010a300292080a689910c001a02242000160986ce500000c804e0801ff30038b880e40342f0004808000b5033cc08008c83e100010385c5000360df86c003c7a58fc001e08006a3005790808c,
  0x8023c9000b60801e0c0a34d000004801008006ad59aa14802404e9540030080164501251c806e08002d705680080de23e4ec01cc080aae9000204837a085c7f500024880368fa2fc00223316f80014080125f18f520804208203d100039480100807af501043480d20218280006080917b0051548458b08b0400120805c75001a1880040800223009210801202478c00063a2180000c080a46900034880140802a01000640801c0f8118002a080051b0f7a94802008003a1c5eef4804e080003d03c0c8801c0800eef003ae0808c08410d100012880060800923002aec80d8080cf9b00259480360829d890000e08220080074f00e52080840800335210a9882240e46d000343d0518002a080a8c700aeb480260b71880036cb9e34004c0fcfe40120080ad5f00327c8072080069d135a2080020800151080044f00bbcd0280088cfad000024809e0803dab003e2080580816f690017708008080d42f001f60800408f58fd0000188038,
  0x4e6800046080015d33a1c48048080194900dc14804408005db078f1c801e080130710be20807208002cf8c51b481b68c875000de08002f908004ff00766d005208001df080068500e071002c020588003c08000c508003b905d32100040806719009708810402453000100801acf01aa30807e0ab684001a25fe40000c0dbd78002e22368c00207cce64001608085ff00036080025bbc6400600807c93004d6c80640800f4d0015cc806e7e0f68008407de300154354ac802762b077c016e40bc0000e020354002501916a0007e2c595c009e080fe41003e988048c60ae80028080001f080075108a409002c08001d30995b0803a0801e130019ec8042080150500b028804a0800665013064802a0800281132fd08004080803f000678803e08002770a4b3c821009d55c003c64cc0c035e083587300016880480802fed000af8801a08001af080033b00877d000a2c442000840de378005c,
  0x8fcddf000038812c08007377e15408078080eb07003950834e084779100039483246b257c003a0800fb30323e8801e0802ba90b016c8002080024bcc2678801008000651ab8488018080757700253880260888ec0022d77498004208005ab052224800e42eee8003a080082900543c804808010a507305c80362de5c8001e0a9146700000c80600853fe700006c801e08009250d2db0800e080037108dc44801608022bd040e48806e0850ac10003ac8046ca0620020c083baaf0001e8801e12e1740040060d8c0024080252700aecc802415efdc0048527e14009ea9c4f001cc06817800500810bbf001928800a080025143f92c8012080625f00e1c0801408004d5171608804c0800025258d80803c028068000806f218000a643614000c76ff8c00060800287080032902f1c1003c0806e89002aa8802a082949700078c805a0282c00456080358d001434802498dffc004262d85800a4,
  0x679b6c00187c1d6c008a08002a10081608032080548f01fa2c80e40840cff0003dc807c080002f08000c11274ad00440825127000154805815738c00a20a488000540d05d8001e0a2599100000c800808b689f00002c82a40842571000114815e1582d8003c0226d00018073b2001980802d65039cb0805408053f3024ff88064100006105ed40803c8b0c38001e08f8ec003008027b300e4cc80080808e0101061c801c080030100516c8024081c92d0006e4800605a4b00062080458f0088c48084080042501048c802204f980006e080312d00074c823e034db8048c0802cb702e9b0800c073878005006d5280012081782500052c8024080268f04b1fc802a1f434800940901f09000030802c3cae080012082b7c5000104806469f3fc000c79ce9c0012080026576f8908054aae8d800541734600006080083301ae4480501170040090080621d00374c819e,
  0x48b9400060803bcb0036d8800c11f640003c080366b00fd688050100008b17bf58806a1d3fac00ae033a08021208025f706d6548114250934005a08052c302e8f880180800a9f99e75881480f77880050080160f0ff75880521f8f3c003808007f71e9c5c804c353f64002408007cd4219a4813a0919f002700a5f7000de0325b4001c0830e8900009c80182b874400064391a0001e08007d310d694801a0691d0001c04534800140d9730003a079cd4004a08050830043e882b808001f7080028701d1290234090e82700001080047c37e80018080067910e0d8802008348790002d880124c9cac002808001b101c6a48012080243d04cfe0800c24cc480006080721700138c8054080a3f1005b74809e51c77801da081513300016480540800b2d2e17acc0107096d4007e0801541005be0804408698dd0000588006083adab00004c80b8819b1c003c,
  0x800bf508964c802a11d678001808002f904f9c8800c0b1120001414282800180800ddb0f5188800a6a7e2c0042032af005462732c400660803c710012d8818c05d3c000320800ceb00c0d4800c080425b044c148016196b1800e60cfa0401000329f400b41000049158ebc800e71f918006408009ad113e808002082ff5700009480600877daf000104805e0803707000600802c080630d000428801e288d94000c08019ed049dcc8034027c6c001408cffa900004c804e037f28001808269b10001a8802e0644c4007a0363e800a20819ec500112c8132080010f0800175052d010016080cf4d004f448026081a17d0002f880181c4b88001209509770000348066080a86d002638809017733800c40800fd9007ec080a408000ef027de88004124bf000300803be10482108002080130d022ce4802a0802e030566788550590fe800080801183013c88802808038ff071568802a,
  0x804bf7002018807e08fa96100002c82048eb0d400ea080007f16768082d01806e0012c0800089173648803a080009d021e64804808068c50003cc802408000ad2aa13480085f73ac008e1111b0001228257c00180800eb900b064803801a714021c7c3484004802905400640802c9f003534804802202c0012080051b0053e880481081080014289db0005a0a62bc001c78b43c003c081cb9b00120c80f20800fa300236880280d6158001e080277300171c804e08007271955a0801e062f340002028ea000160800f31014a9c80964d4ca8021208001b710f90481e608001c117f04882ca0801115001f6480ba080052f8372f0801608037df064614805c01d91400be01afd000120803a8700696c80140bcea5f000004807608015670019c8802a080184307c26c80620803745002da080120b8a9c500000481620803acd00054880ac081fdd10002a08006a7dbf4000c,
  0x301b0001408001f3011be880160809991001794803c6566f40048082317100006c801808012df13b0e4803208000a3080013d098c01000c0801c3d169c4883480982d80078086d35b00002880540ee040004e9e9e94000a080085106b190802a02a714004208008f9009fd880080800fb30041988016885b94002c0803e81000854800a0490b0002408009890a318880ae0808281002304803868a5ec005209641a10000188024d96830007e09df1400440ca324300000481380835b430000ac80400b2314028e08003d1009f008120080260f002940803652163402ca2e47c0001a0809185008e4c80540801c1311e9548042080181d016520806c09a9180028080024104def880242544300002349acc00ee07c9b0013815dce0007a08001cd03b8c480100801d99006e7c800208a0e800180800815025e9880360800edb0d619c80707e0cfc00ae0914d0002c,
  0x800151080040900fa950010080008b1f7c7c80a42f8624000cd033c400120800a97001a08804663758400060d6230002408003d76b2a88800e080580300047c805e26c790002a0804bad0010a4802a08197bf000d68801208001cf7a1444806c09caafd00000c8066080399b000d2080660803afd0048b4802a080089f01470080604fca40001245d86c0032030a1800a60800b1b01f44c8072d38e58000608020fb0032f480066d17300078026e8000f2d180340136080028d00d1d082cc0d0c88024008586130000e8800a08035ef0020f48068233fbc005e1519980012704bbc00300886e210000248050080012501b82c80060ccc88006a0800b9902475c800ebbf9d800be080028100df74801862574c00380235fc003a0802063026da880c60687cc0018080ae2b0001d4809c0839640002d36ab0002a0800d870015c485f80801ba70016ec804e,
  0x8002951684c481020803661072b08807c08000fb02b0e080021dcfb4005e0bb320002a03d374004409cf6400520488a00002080c301001bf4804e080132d191cc080040800649003018801e080380b00ec4c80240317f402a808046df0148ac80040767f4005a08ec9db00001880140805c29000b0080c608001c900e51c83ac08005d100717c81ac12410c003a150c30004a44e0c4002a06e8d800ee080b04b00a20c800625f38000240857b9b00004880060800355006b1c800802699c003c06afdc0042080ae13000520805408002cf018a48803c080028d0095008016080112d0250bc803608002e3111d98802c185890008e03044401100fa9540468080b5a300076c82100805419000d9c803c0803b5300a634800a080128f00a8d880240233d000300805689000510800885dae0000a08009fd00a53c80a80800aab076e9c814c08000710478248120024094003c,
  0x82e3cf000060802c08001af038ee881c846e7a80208c7fe78000831a878001c0800de50032a08002086d9c900004c804608063f5004d10801441efe8001caf25d004e608006c5002f4c815c0800ed5004c8c80421bac0800a40803b110075e0800a0210e40002025e28000ab8f734003c04e324003808348c0076080017b1407608024a7fcb800746e85700048080f2770008e0800a1e97ec007a0476c8003a662e740012023640000207195c005208b4d3f000018801a077f74000c0802a010081d480960a6fa0003008066cd0035c0807203643c005a036b68001e0bb58c007808004d583d634806a080018509a6c880c002ede8006690326400aa5fb408009a01f6d4006e07065801a80800b3f98c0b88116031c0403520520f8004a05741c003c065dd400d8,
  0x89d58005a0804faf016d5c8024070aa40004080157d001e6c800808062fb0215d4800c0c4e74002e023b5000320bf4a400340801e4d128acc800e1a7968004c043530000c034de8013e0245f4000808ce17d000044810608007db009060826608402430002a48030080387d01245481680800ffb00a77482b00744b4000808113bd0018dc804808006df0d325c8016c39a08003c08008cb003900800601ac94004209bc1003420823135000234803633e58000140b4ab8007608152e1000ce4800e080013d04aa5080180800d69046e208048080178d00181080825ed2ec03e00857a2700023c806a080042d026ce88054091a7a900003080260804fa900292c806c309df40040039c0c007e1ca0d00002100004322d7748016080065b70158080b602251400780801d63013ae480046a9ecc001408154010002fc802226aab0001e081466900234c802a,
  0xb44980024080009508009c7018cc1000204fcf4002208037a3002f28801402cd70001e08189b300013480040d0524002c9ed1b4000a4101600048080375d077190800675fe04007262ece0001235f52c001223b608019e081c1170000fc8176080501b000c5082160803c11003f2c808a08113ad0009b082d40800a6702b968803c18bdf0002c6cde380010080127d00685880e657c52c006a080150b018d08802c06ffa00036024ddc004608193450011b8802c1b3e500064bbe82800a8045fd8000c08009eb0463e080624813f40028080013d080038b021bc50002032c18007e08227f50000a4800c0801e3d01b724803008007b50215e4802818b63400720800d030016e085a62bf02c010e08012b505de288150080015d080025702a1f90014090890005a16e0c4004e3db820013c16bee800020805e7302a2748048080b4e30012f4801e,
  0x824f9b000afc80645b87ec04880800fe94b532c8016227658001808001b700b328801e08003c701143c80322294c8001c04aa3000203785f00010080bd5f000c30802c0801b59001b68803613fc6400cc08424810000d48064080189b043af4801e0d2bd00030080010fa1bcb0808641e6c40010080013908005bf00dfd500360801d09001848801e0800a810035f4803c08019ed000fcc8026025c28002a421fcc000a8f235000240cbef800140800071093d00807c0803fe90004f8804e0800443026e8c80060801d71000de080901896c0006c123108001e8291dc006e0800959002030800411d2e8002c080281b01dc508060080059f1a3cf0804c080cd1f0084a880e608f3c0b00001484d20636180074064dc002be8f8f84003cabba8c00820829d4d0008888006158274000c0440ac000e1a5508015c0214f00058119d60000c,
  0x80fe9f000ad880540823f59000b008016080025908004fd0115ed00503c36940018080b5af009a0480047a6694000844d7fc00760816bcd000300800e01e0340076ac3488000e0801a230a1204802e080115f00e8808032268054000a1e96780032080059f03ce9c800a0dc410001208003a919dba480860800b1b0072e0803a080083301d04c82c007823c02b8798ed4042608029ab09bb3080283c80a0001440e518001008000a31d1558809203ca240040080230300cad480500800935da3bc4800c09455ef000014800420390400240839a6100012c8002080ed1f003938803a1b4824001e080337f009768800c04e96000560800a210033748088042ef400240800d8d1d1fb4800c03abe400060801ec700e74881580800107013a4880a60800ffb21ce34800c0e426400360801393019ea88038d69318003a080029300d59c80361f7d7800e60297140420,
  0x1f56c000208001a508efd880765825ac00480800a85002a548122036188010c189540009c01c038037408052190008e0840606d3d4001e080004f08db888002080017f01815480100800443137a54808c080130700503c800c081f1ab00086c804808002412930e480040eb9a4000c08003c700efc4801e55b798002a0802ab9009bf480144371a4001c0800859001eb480800410ec00840983b40046080064d0040b0801408005930d4ff8805404a18000c62d3ac40006034fd8000a08001f30181a4802a0800089611e80800808013eb0d89d0806608009d964899480120822ab7000080801674d5c40020057c34001c080268f009a74806c0808a5f002c1c805a0800c2f37ab50801e080544100432c81140822b710000cc801e08036d105e11080360803929001c7482e8080112700ab0c85e4081a6930002bc803601994000284099500006080510b02dec48096124d280008,
  0x80013d00d35c800e0858100048080cc1d005ae0804e08005d53edf4c80460b14f800c623706c0020061b9400ba080017500989881ea0805c2900086480a4b5195c021008045ef00b75c82b0084974d00045c823c091a14001608012410218588020049448004c080038b126f6080081074b0005202d4ec00a20803e410010988020080173300bc78801e4ef2d4005a307b880006633184001621d2000008080352d0005508004080094d565cf8808c081937b000670802e18306c000ed30ca800be08003cb085dac839c2ece24005001de1c03ba077b3001cc035058002008013f900a838805808025d900532880140800fef0032e0802e080042d4c7454806808080d7000aac800c0edcf40022736938002c0241000010155be0006008009fd014e2080920800d010335a48036129f10001808019490042a08016d4ff94000c,
  0x95d70b00000c8006080833f011a78803c080299b00ac20804ace9f44002a27fbc800d267b6dc000a0800da306f540804808073e7000330800c0802185006e58802c08002ab0f7ac080102087a000ce037fb400040685bc004208092ad0036d88008083259d0000f8801e189ed4007010000133dad24813a95144803700e3da8001e080ff5b001cec800e08140830005608048023c3000ac080009515c1f8805c08000b336ee008024040e9800220802b990bdb4c8060080a8d7003d2c807808024cd0008ac800803605c005403233c001c0a7814003008043cf00b2bc802446043400180800443ab518480e6a98c5000ae243194001c0804a5d00099c809e315aa000d25e80a4010001af9403020801e6d0b819882521d335c00de080958f0037788022084a74001e01e198006008018f5028848801808009eb00379880300472c8007e,
  0x800cb501173080546b67180018117eb800420362c4002c01e4dc026a0800e95001ec883ae11567c00a203f2d80060080f1a5000b68805a0802d9d001d9c800a069000000c08007bb0032e880660544a401202b359c00323a7f1801ce08001fd02d0bc801c080275f02b26c80322e9040000c01b748001208ac26700001c802e138ac8001e080017f958104800c6f0c0c001813afac00067bbad8003e32b85c003a08044bd043e18804a08137e100014c803617abc8001601a784001e0e8440007808002f90121b08030b84550009c18cfd8016e8cd714036e17d880002225cf440060027fcc0024060bac003202a3700036040dcc004008003cb05f5a484e211b1e000760802fab0273e4800808001b12784348042918e6000426579440004bcd9e40018,
  0x8009d901813480de49cb40037e0800bc3106ad4802208050ed0042008014029488004008006d30031c8800c080005908000c506a141001e0a6b24003008a97110000248006afbaf8009008025f9037a58803008005770260e8801e80be8400140960ab10000148016084c480020023ee80060080127100278880cc4144f000760802d4d0009b4802608005c900ed0881742d3970051a0a7964007402bef40004499cbc002436e70c002c0820ab30009f4804608000b308001b720c581001e14c3c4000208065ff00c440805209dfec00029b33f800be0801ad5000f2481161210f00102080363700d264803a01ef18000c0800bb90286e08036816d14001ebece4800500807c81000d18814a04990c0150080006108001011c50ad0018080bd1d004564801c0800b1b01cd1c800cc1d2140012080003d08000fb065dc10024029a78000c080035f0e9520801209e5740006,
  0xc0ea90009808286e1000380803c080035b048e3880240803f3d0005c0805a087be6b00011c801008007b500222c800e08012bf42caf080160801b550d49048020a0d8e4000c03f244008a08001b10b1028806613d3cc0010036984004e08017b3019590803e08ba32b00001480d6d39158014a090bc400d20800223007dd081081bf0c000cc080a24700019883f06fc9a8003c0800a970020d0807a3e6e6400483d39640010080103f31ac7c8026ba21200004080434f00202880440804e53019550803c080064d002c3880120c319c00060b04d89000008800479c320003c08003df080058f0093d9003e8e7a4c001c08003551498d4804811943c002008149d50001ac801e07bc880076080778100047480125660e80098bb92e8001e0806d0d004c54800cbc407c00880815145001974805c0800f1700100481c208003a108b6788174080364d06812082ec035d180026,
  0xd828800261c4b34000a080069d281bf8806e080194900330480dc1ba92c010809cb04000e4d0678000c08017a500a190800a2d0ce4000c08001d308004eb008bbd005a49eab000980cb540001008000ad01806080204050a0003c0234e8004210bdfc013c01f50c01700622c401b001f8dc008808003a104b30c80360660f000fe330d9400820885127000030807a03346400c65e7cf0005a0a286c01e4080006508000a304e51d0038085bf070001dc8004080012500e304804808025ab031224801208f4d8d000018802003aa38000601ec1c004608000b308001cd0579910008080c96b0010a080fc07b86800360e71ac0054357b6c002e080007f20ed58803608018fd001c8c81920802f0b0019c88078080a87d007a5884820570a40004a2873c00020800d2b195d48808a0800a132a4e3480220a9c5001641f809800ac,
  0xc885000422462f4002479c8cc001e08052db001248804e08007d300c4d48032734068003429d60001029a4eec000e4f7f2000240c9cf800280d8b2800860801505001294803411118c00080803f3700eaf480820fda40004408001c108001cd01d1c9002a080751f006b0c801608d4c0f000018808a08148c00bc06ecbc001808025f706f2248046055770007408a59800662d4cb402d610bdd000640801bf70cbe38800c08000618d5a908144083d10b0000a8819a080085f26dc9481360802b3d00544880380800233007a08803c0726a000181787900060084df7d0001908238080421f00084080920800ddb12e8f4801009f8940026c7b5b0001808000d3110000801c08001fdc71898800808059f3008828800408141af0012908026afc27400040d0c74009c5befb401b00c53c4027875c644011e0800c77001ab88048,
  0x1acd7c001c19d3ac00240af194005008010bb0046c4800a051648002602168c025608000532635e080c2abbe3c001c111ec40002080006508db6080b208156f50001ec800c4426ec0026195f68002808012bf018d988014080582b01e2e08016086304001e08010fd058f3880c2220ab4050e1f963800500536a8001c092f400008081e9000063b80ac00460800d8b42d60880ce080f6df0008848124088c14300005480bc0236540012d27fe8000a08002f9027054800e76c01800160800377020034800603bd300012080b17f000ef48056080023311efa080280803e2f001bf0802618398c00d25ae260008808018ad00201080960807edf0005ac800e713dc80024080074f566680807808210dd0010308090c5243000940801a210182b880d40800751073c60838208099f1008e448314034f9c002803af44005a,
  0x802a5f0108788176084dac00e8080136d002b8c809c080018d079c5c81d6080031d008f4880540800257014e40814408031a90173f8837c2d3fc0001408003b9007378803a0d0704003e17306800160813d8300023480926b789800040d91d0000208111830000d48042080016f229a4880c626210c00de7c35800052b3bac40002338a58005e080236b00d4ac8006080098500dbf0804e09c0fc001208020e30a6ef08048085b6ab0000c08002080395b0009d4803a08005993eca1880f608001c90bfeec80fe53f06000de31b37c000a080268f014d3080300803ae5068a908066458c7c006c037764002007ed7c001257e4f8003a07dc1c000c08d8dc003806d6340040280b6c007a593bd801ea08000b50b68a4800e080fdeb004868820802530800f203857c00ac13a3ac007a080077902e498807edb88dc01e0,
  0x180000508000e3d4ea5d405201bf1802f0080019100dca8801001fc98003e54f10c003004892c0064092bbc009e0803f59011c18800c0806f3d0049c0801c0850f3900004880600803bb9000738807e0800dd5018b64801e0829b000fe080154100343c801c08005290201e4806e01ac00004608a57c0002080c019000250813e08000ad080021d03338d002e08000e500fcd880140df010001e080959f00a7ec80160ab1f8003206c3f4017e08009892f3bc881dc11473000f401d05801dc080033700b8f0828c0800e4b012c7880c008003b3010098802a062b440026065db8002e08004e118b544800208045bb0041c880400843d9f00004880080800151235e98800a080036d03282c81140800047232c2c801e060c90001e083cad9000054801a08033c1001c408028106c500062d3bd84003404d91c0014081a5e700061c801e0801d53000b60807e0800c25124e2c806c08f71c0082,
  0x2baa0800761fea8c01740800a21014fc4823c6ee3540166874890007adb4c0c0012a353c8001c080018d028e6080680399b000400800d0f013b3081dc077698004c08002231e8700804a0800301080065300c04d000a03c978000e4e2a5c006abaeec800080878a80084044dd000040802da9038e38800c08ba1000aa091924005a180000b1ed688805808001c93be9c88318b472d8001403bf6000d615c5dc001e0609d800080821f8002e08005ad0038c48066054600002608a28c900001c805a0e2f0000c40801ebb001a2882847069f001902001f0005a08010a52d3ce4801404654c0036daf378004c1689f000a4080026b0af6a8803c08ec81b000010802a080afa30013dc8004080042700dfa480067950d8003806501800a808011ef005918800c080366d01739080a0080036d00429080aa,
  0x80db230003c880f008036b900c548802801ada8001823fcb80044082357500041081ce0800b57002c6c8084043a540004080299b085434803c1a6a840042095d78002408006ad199560801e689cdc00a8079df4001a0fdb20000a03ea0c00060f0780002a4d640c005608000bf08000fb2813810028028590001e841eb4000608003970107b880720800b8d004be484500800bb9002cdc8074ac559c000a08001855a3fd88066080139f00af8c800e0800097067780800667918400780800eef01142c804803afc40058080479900fa14846a021250001c080c72d0001388024033750002c07fee8004c08000674e000080260803cb500055c800c02d6dc000608029e90190f080360803afd0006ec8010080ec6f00012c80620803ff10077c080480851ef9000050802208002ef066444801a0801445000cf880b8080065500616880860800d693d092480160800773103a1081c4,
  0x801eef0bd0dc80120802b27081bf0801802a1a0002e080005327ff24804806c984005c59a0640004095124000ecac6e800ca99d434038008011f500193c800a0801159335a908002085b1bd00005c804e0800eed002030807c370bd80042080283f0de6fc800e0800b8d5f0db8804c08006d901fc2080c60816e1700024c802008005fb01f2ac8450c1fc6c003a0800e9b0ebbc0801a0820fc00ba05979800060805a1f0082dc8046080033dbbb48080322c40d4005a220678002a04e70c0028080063d01f23c80140dd2dc001c0801f0d001a7c8090024e04001808009f70b11bc808c592b64004607f230001e09a64bf00000c801a08005d1127600800a031adc00140815f53000d9c809401d25c001401beec00640818f4900032480f8027a9c007251df58006090a44801f20e924c0018085d2400e43e498c0102,
  0x800fa30010bc80064944600530080044f003d008042096aef100001c80060a4917b00001080121a4664001001acc400740c0afc001c0aa184002661b5c000280e529000080365e00016095a24001e080017f061008800208038a70094948010765e7c00060801da5000af880688695a8002408035ef0083f0801244fe34005204a2f8002408000430c8820809e0832acb00005c802aa60810010c429ee8002a08005ab00369c801e081678002a080189d15c72c801a224560002491d51800dc080657d0038a080a4080715f001f28804808077c5014fc881a8073818015e0801a2f022f7c843c03bba4000608007570890e8803c0804bb3000600801a0800eb100152c80840806803002e84806c08001c102b37c8016503f4001c2080406d0007a48012c8b06800300c5478004a080aaef001dbc8012039d00004e08ac4fb0000c48018,
  0x801e2f0020d0801216305c00ec3626fc002e03d158004e083e1a900005480201d4bec006c08011a500365c807012807c01440805aa102501480261093d0001008004ff0e6430806608004190079a481e20297a0011a583a6c00280814a2b0001bc80422f05f8002608011450011b48046081e5b700060080546ffdc8000808020290b56a8803c0800e7500c2b080c608133bb000904848408034c900060c800848e4a400a004d5d40066080028d06fba0801e04cddc004e5715d8003e11755400b40600d4000a0800e1d0123f080e408042830013088026080006710cdcc803a0803d7500094880141151600006080014b0a316c802e080015d00e268800c080649f00246080089294b000165939c40012088a4000c6169efc000e5140d800580804393000ca8809008060bf000dc88050080ed8b0025b8805e08075eb00b1cc808608051a101ada0833a,
  0x806caf00183081b6075204068c047bf400180a097c001c07fcec004a082142d0012b0807808000e908001cf066981001c085ceaf0000a8803808009d9023f18802e0220d40042890148006e080002b091244805a08063410015b8800c081d8b50002f0802a08008cb05d74c8058080010708448c80122ca1c8004808008291043588008080a651000b18801c0800b1100aef0816a0800af13dc96c8016080514700d9508198080062bb643608168080010105ca30804a01f2dc012ab261e8005a08030a3005b14826c065abc02a408006d31d6c64801a2ac46000360801b83000efc80280d56e4000298a9e000180638b0001808078d30005c0802431fa0800100800a1f615af8804a0802a83001ea4806c0800d1f126064801c080436900bf04801e084bc1300007880d2301e0c0032080028d72047080400800eb90086d080380c4400022e081263b002624825c080539f03476480060abf600048,
  0x42028009401c7a0003e02cc5c00be08085e1004578800208005ad15f6dc800a19b870000e08004eb8c0e348004041afc00260802d61001360800411ed2800920800f430032b480a80800f53000ee4802410e29c001e08115e7003da0802803f1500026083a9150000ac801c06f23400aa155608003c021980016012c24001c80800b890a48b086a408106c9000b088042b07a1c0010084bf7100003c800e080124703bf188004a947600014643d38002aa89f1c004e4295d80004abd5000006080fc6d0036fc80020f5d70004e08001bb0080548010080294700098480680f9f8c0018092f5f9000034801c080051701101c80360800b5100c8d0806c08052bb003a38801208001152cbd3480ae080065b0034c8803808024cd001108801608000f124126c803e07d8a0002208003a909e454804a33e5a8002a0800125022bac80106dead40072,
  0x22390000408285c50003d880ba14df9c0020080759d00bedc800a0802033156300803e09ee8400644ad66c001a9fb7c800780800c258c84d8807e745b7c021a47437800d2210bdc00a20802ba9000d808014239618018a056c1c02ee17ae88002402aea00062080f7cf00352c8024080dd8900086c80960806efb012c88802408001bb13e2e08036080006d08000ad0497550016705558000808100e100054880540225d000840806037000c888030529d78002abfcf14007e0800277080079d006ce900f0080138101aab8800a0807d4d0004ec8014080263f0172b4805409d30c002e026778003e02410c0058739efc004403db14000a62ea10001a0800b7b35525c806408011451fed448062a0a3b000a8080002f08002091b99a10004080b54b0003a8806c5bdac0007e08000110da58c8546080950900079882dc080af43000780800222b7cc005a,
  0x8004450076e8814a062d04000a080048b028c80813a08283e7000094821c0b3ee40378080135d00598c8048080065b004a2c809490500400480801147001e84800e080004904b080800444f2f8001402c630003408559d50000d880860800f1701459c803408005ad007cec803e080035f016a38806ab0c0040066240108000c0806fd30045c0805ad56e04001443e1540010080b61b0048fc80240d590c00180802d070563048108939f2400060488d0000e734fb400460809d550008288026086ee070001f48018077f54003a08522130000a880aa4f70b4003a08005290f2fd0802c08014e704226881120800095905874823c5f71340124050b5c01c442c68c00a6080e7d70003c0800e08016cf00184480be08e3ee7000018800e02b15400781b7ae40054d5eaa40088080086901b1bc80660800f0b0131288090080746b001cf880060a1004018e,
  0xf00d8004808008bd0c3d98800c080010f02a2708024dbd938000c0886a4f0000f0800c08012310079f8803c0801a2102ade0806619d484005a0801357006c608024084584d000078800808011d11f5628800a082554100078c800c095fc400120819919000948801e093636300000c80180810a030014ac802608001cd0e4e8080ac0a2df8002014b588000a081ab8b0000fc801a08473a70000a0804608015b5326ff4801e146b080036080042500e0dc803209155805d681fb6c0010080015b080033d050db50072080457d000e5880420635f40054080172701b1a48086080a91b00ab2080161573440054080474d00048c819e25dc1000de05c4fc003202dbb0004e0800355055a74803ab34a20009e85511c005e08003df0096488042080036d010e24800208059570060e0801e0801837000a648046427548005008085630001b8805808019510015a8800ea98a8400b2028c080050,
  0x8001cd58b120801e0827b6f0000fc8012080038b1b144080020802b3100118c807ecd7e4000a00b8380003c080024b080029300b389000817c558002a593bac005a4bee70003a0801b65000b9480060803aeb005c1082720801ee300170c824608001f312d000800c03cb98001008001b702dbb8805a0801e0700477c804a0802627000980838808c2f3f000030805a080a0f30013148032081df81000308807c048d20002a31245c000e08124cf0009d08028a86120003608006a1002d84807808001b1014b4480501044a400240817fc0004080097102d96c801e080058f06c588801e89eee40078086ac270000248030080002b083a548054303f6c001a08028810403d0804019395000381985c0004e23d1b400342d855c002008016af29010483a2080411101040884f2978f4400660875e390000c8800c080298f0074508084080149900365880062027a40070080804b0053c48042,
  0x7aa8800062c73140036082aa910007c080125eec6400040809c35000414800e0a32321000008800cc49be0002a027e24009c101f3c007208167b3002390802e084b84500020480500809841001ba48040080521f00174c8006081818100019880506c2fd80046080050b213a8c801a080037300ec788028369528002c148ba0002e0800a7501676480320800301045160804cc99168001e080150b0094d4805429a26400260805dd7002cf882c80805d470290e882e4081bf730004008028080018d08001e7027c3100060464c40036080612d01a5f8801a05899400d0042a8c023002197c00400800ed1004aac80143bb90c001257fff8000408008ad022f50801a08018ad0f5adc800c46c3040096aca09800460800cb902756480240850bc00fc02351400de0801e13026490801a978cbc000608193db000e50809007921003180800557004ba08040,
  0xbb09c00120eac880046cfc774000808010f300530c802803168c00140800b5718748c806605c7f8003c080c03b0061c080240c2cc800062064140088425f7c004a080017f08002390a8d29001c0813a59002010803e0801ebb0061f4800aa76a0000081de4b0004608bf8c001a0801843005fb08070027330007803fde0003c08016db0cfaf881f4080010d080040900eb01036a08415d90003e4810407e42400a8080063d72d93c81e00292640024080c88d008f3c8006080016119fc40801208b0fc00760818e630000f080444af8d80046084c88500009c80ea0cb74800120803d1f000b0480120367800002806aec001e080130716a440801c022968004290eacc001e08023c501162880a40e4e0000100800641030ba0809601a27400ce4cbc3806340801cf306fb1081b008046df005cd080ae08040b1010f74801208018a7009b70808c,
  0x239e8009c0e0a000062080092f007f64809408003ad0195b4802c080078b535c0c802201fc68001401bd90000408040450006d880260800c91035c14804eb93420000a082824f000114801a080a5e3001a788012082f9a10002cc8070081a82b000d8c8072033ab0003c08008db002cb881aa08034570015b4803608010910076c880060e1414001a168b1800220b238c009c62c514053401b02401a6106978000a07b324002c08020ed05d62c80647ba0ec00aa40ca0000180846b170000708060080cbb90002b0800616df5c00948340e4001a0806601000b4880340802abb0021c0801408a0cb5000028800c0800665025900801208008f50030ac801e08020b10047e080b803b910011408000e307f5a881a4080003d03cb40851c0800a9901b94880980802c69043af8801c0800f31682560803e08a94400ea0801ae3000ad080184e5920007c01ac8800b6,
  0x3e9c8012a0808bf70108fc803e08011271fa398801008000d3019a2880fe080da9f00025c81082e29dc00340803edb0003fc805a0800949051540803231892c003ccbd1e402a6620cf8020a0803ae100382c80580810d0f0000fc809003471c000c0346bc00800cbaf31000004806008058730012bc801861b364001608007c9002e8080b4080042505bdb880600800bfb0039a8804e0800b5715addc80f2c9f47801b6076f64000608000e904cfa0801e08008db0019cc807e4e1bc800220800aa92959448078080084103f66c801a0800223015a40800408001bba4bb4880540802b8d058d70800c0bcef8000c040aa0002a021f6c00181a87c400a25a8e08011c080013308001e70a8861003a080a4b90001d4805a14da6801ec0374a001e818947000ba131bc403d8080365901ac2c804e080002b08000bf41839100700801b6b01179080660a167c00060804c0d000f788030,
  0x29bfc005a537e200028081289b0029d0802a08350a500018c80565771f001860eec3c00780802c9f00bc84802201cef000420800a1302ed4c804a0845d1900047880820805d650022bc803808024cb00c6ac8040080676f002afc806cbdbdcc001ecd3650001209ff9c004a080a597002e4880303c1eb8003008064490005c880221c3f44000865f434006c0800dff075ae481f8d1c1c400d00807079000954826a080003508003970444a9008a0800c9d01f41c803275d2b0006602704c01980800c8900425c81740800cbb62d554816c0801f670008f48006340968002c08002930c9710802e26c334001e080183505c6e8805004a3a800465687f4005408002651424c4800e0a2bbad00000880240c6740000a54444c0090080095f0b288481440801a35000dec8006b3eb48006805bee8001e4839d400d235a9980084085bf1b00004080b4,
  0x8065ad00a9ec801862016c00440802ecd0005a480240801fe709508481da754d5000c6080013d01d45c828e0800a810039e880d21404440132080052914d52080580922e69000030801868c64000261f03c4002a0801ca50222a0803c0824731000188808806bcb8000208001f342cfd480ca0810799001c80801a1c018c000a983058000c039c600018092eac7000030808c08056150008388004080150b01abb080182800003cc2660802a08003d701989c801a08025cf001e288034038070008a115ecc0030275a3c001807c4c4019208004b100991882e2080020b01652484106714040034080175d034584806010be7c008c08020ef011bfc801808443ff00036480303656e4004e080008308397880540800463019c9080280475200038042c70005403f928004608008bd3b64b48054072c24003c02775c001843b4a4000226abf8008a,
  0x800bcf00c49883da035174003008344dd000044807227c07001d8080098f0057c0803604a034002c08012730025c4806689cdb0005a08009fd026c84809a08068870021d88056080004f08002a103c61d00120ca6d8000a0800287044f7c80120801127047040808608007c91e886c807813e4dc003c08006793a6e4480120802a2f0008f8803c6c57700094080475d004218801e0801d6300120c81bc0305c40162080260f0052b0803ccf2a18006eb9e85c001e08069b3000400801608428ed00003c855e0800d8d01b1c880ae080110b0c813c802a08008510307c8804a14f9e400242e645400280812c2500119480260976df1000010800403e7a800200800f290e86d88018080e2bb0006e8801e445c9c0010048ccc00740802047002ef4805a306380004012090000a4428a0801fe08c81c009c0ab5ec0004051e0400b4080396b00051c800c08000673381b4803c,
  0xe8c2c005c08703b70001e4804008001cf00897c80ba08009430b60a080260b7e14003408172390005c48012080af09003528805608006170e542480040d79640032021a90000c080033b007e08803a080567100488480140951ac000684a19000460800d1300a38c803c08002f900759c808c72cc9400de082631500057880c05cf30806f447db7000248e80a80020080006d046028803a0a4274003801e3f4003cbce58c007c023e8c0006091968001408d76000221ead9400480800f670062ac800801b25400345f65a40014027ac400120805623001348806006f2d8005e080e80100377480480800f170d1a24802a073b78000c3311d0006255eba400460c8d0000740800a7f0cd6888036083514300061c8016080a057000180802c0c7568006408068d70002a0804217e32c00ea0826a230001088150,
  0x80161300ca78801008013af022d28809008c8d0b0000488030246dc8008408000c101a70081520ef204013e0803edb0121a080180814e13002bd08010122d3000720762fc007ea9053000422e71cc00920804d41009628822008000bf5a0048817c01f0d0001e0210dc001e0a4f4c700000880826c0edc006c54f834001a08789d9000098805e0e2e0c001e08078dd00063080446f00b800700801bc5002568844a0801d891a1864801408002090221b480520dbc48005008049d3000628804220ff74005e0432a800200a139dd000008804609afd400b006f4dc0004720edc000e080be21002108800608024b5045f2c8024be80ac0082080089b845d0080860801afb00b18c8004303384002c3df5bc0006021148021c080640900c290829a08003b3013a0c82c20800fad00115880a20800c1101be64813803b3ac00121137c0005a,
  0x34e10c0010095e44300002480aa080004f080055709bcc1000402cc28003c080298307efc080600800161080055101b601006e083b891000544802408000491695a48028bddf44002a080e819002298803c01cec0000605c5a400900801b55002c7c80a20209d0009e08c8dc00640c33b40032026b18017e08000ef080051702bddd02762331000218038950024401aa1800500804bb50277b8800a0806251004b3c80e00806f8500023c80580ee404001a8b84f000480800a5705a46080ea1abf9c008a0b37f8001e048884000a100004f0f99d8802008021d70017c88004088b60000cd020780078080010f024a68803e04457c0042026d08002e0801813012c5480180b5adc02f0080071f9481e480fc0809aff00a274801c080f8c900012c802a0800f53187a2880240803c85003d2080860c850c00ba08006d9377ea080880800119051990804a080468100652480ea,
  0x80008b0a518c8066096b400230089829f0000a0844a080008908008f501de550010081d03b00027c801e08012cd000cf0801a0800e17770614803408080210021248006057ca800320abdcc0082ba7c20002a08034810007bc801830dbcc007e46b36000f203152c0076591e10006c0807bfd005e6880240829b3100015080440813b3d0003688016080165507599c80360b8170000e0800c73030314801c080033b09d7c4805a1dc9280062080c7e10071ec80cc0b1f740048c91afc009608006bb00b0f0803c01ca78000490c9300018adfa00000c0800d6901c5d88018081fa8004208005db05471480aa7013600040177720007e06618c0054080008308001bb0a4dfd003c0806ee900105c8078080160900479480980811cc5002d8c8280080018d03aaac811c56338c00c408003cb5470a481c401970c007e08d520003c105c3800180290380042,
  0x80e045001278800c100001f0856b0805a08000fb0b778c800e0800c91014620805e260fc4003208006f14ace40807008003a949fb6080545ba6e80006080629b00486c80207a9584004601c920005c01df68006a0801b830d5da4805a080178d0f32a08018080430f002370801a153de400280806085007b8480540307ec00140800d8d010aec8060084d02d00008c8054080164f2a74ec800a35a72000381f603001026436fc01a83c70d402c6080564b000350833c0800821004768806c08035810134008034080010103e0588012087affb000054806849475c000a028fb00098080016708002e30144a1000a80ae7c00061d7cc0002c2403b800365adc84002494ccac006a1fda600036080062388119c802408083ed000ce480328306f8009a080134f09be2c8078082eead00075c801e08003cb029b68800620d6540066080335f0037b080301841100012,
  0x80017b00ee20809e0800d1f01b2d4802a0800607011710801c35b06800240846f000a8c786000122282cdc00ac080455500107480960333a800506bb8980042080147100e59c803404622400020c13480030080832d002158809c0cf9b0062e0800425006edc8054080336700de84804e19e9f00014073538001601a2a4005415ad1c01fe304ae80020080028d00e4e8801c0802543002100800e15ddd4002e08dd9ad00001880060801421005b4480124320a8001a08017bf00556c807208af45f00004080522daeb4005a6130f8003243177c0030081040b000a4c80520810ae90001808026080109d02f09c800a03b460002a080258d004adc8050c392440030080af570054dc80e408000d30800989010f7d00cc0803b9b003f648040080e8bd0002ac8050020e34003c0800b1b001ec483705fa68403a40846fcf000424809a08001b101d8c88018,
  0x8006110033f0801aad9b8400ae028360014e05dc8400360800b23003d38803008000490522d88050082e75900011880b808014d5086418818c8469300590080005308005a707aff1001e080636700031c801c10803c002a0803a6d00aba88018080078d67687880501f90880084080022303a3908004080402b02c1d88038080131901f1f8803c08008cb176ba08004080013908e7288062ac9544002e96d78800a4080080500697080121ef67c007605c520002008039a7007ee080520829ce1000084812c080785900161480260800347080058f00566900540272f00090117070019c07b048002a080014b00f09c8050087d0400060b5d82700000880a607a55c0038080215f0e9ee480ee40800001f43956f8000a06ab24007a6788b00156110cbc011e0a465800920d54f400b803bcc40042080abfd001650802c9cafe8004604c14c0066,
  0x804a0f029a3c80180335ac001a0803a4b000b98801c080019108001fd0091b1002a080061f0bc9c4805408008ef004dc4800ebbc298000c0422e0001e02887c002808298730001bc801e0800af1075048802c2ea5c000403cfcc0009c0808d2900a458805c08001b70a28508018080566b00092080360800cb38c005485fa0801aff008bc080d20801003014b34800a08050c9000498800e2615cc003402313c00120456600012080048b0150cc8054cf9744006c080c27700024c8066080009501d610801a0c3c44000a081f8670000788012080038b006654800c080031300fb048048a8ae24003c08056e700f84c803c08011473ca6bc803e08001cd080028701d9b1000a4679dc00ae08002b30123008054081451b000c188026082053300008c801e0801eef00cdf080340804cfd0115c88008080a37b0001b880040800a8101fa70803c0ef298002c080015108003a9027b8100100ae96000301dd600002a0803f0b0003cc801e,
  0x3c5c00010080051b0101a080320c17e4002e0806d7f01cf2080ea0806817014124801e0805b790003f0806e0f298c002808009eb2266d480300802bf30137c4804e0800053080032b05c239008c0800c9d0cd4b081022a499400043f789c00120800eed683ee0801208019c71dd714802a06a6f801027a7b1c04e8023d8c0028080003d062e8c801a0801f91002cb080480800a3dc75980815a08005930171b4804808001a503f804801e080004faaa000802c080366d00a328801e08005db00464c803a080708d0079388032196bec00a01c5834002a080438b04d10080380804d2f005b90800c445f28004205c20c00180693ec0082080eccf000fc080a8080110502be3081760bd04fb000004801e2cbfe8003608042970006348034376b6c00080805eaf000674808408000fb2f35b4803c08074b90026fc8084082e16b0000a483de0810d93004960814801bb700018081d7910002a080261681640034,
  0x8079250021a8803001c3c802780d515802581f4a5800fa8f8b0c0186080c9370007c882a208f957700001c802a233d40000c08010c13853a8801c0803325000c30801e0af08c00540800185035dfc807209a758003601e15c0002031dd80024080b82b000190801cb25ac8002a42174c004e084e6d7000138803208502bd000074808e08028df031d588002080033b00d6cc80240803d6f00083c800a0b188800380800d7900141881fc080033d010500804808070390009908038c0260002320224f4001408000a70179ec80246dd78c000a0800371009d388084081d7f1000ff08062186824000c5bf9b4005a080061109718081a41dee580300138c0800160802717092b4480ae0800b110437d0801a080042502fecc803a02a618000c83e230006694b0b4005c08166c1000214801c3be794019821c03c0054080037301e75c800e,
  0x800029197ef480960848865000190801c314148002c0800097080025f0992810030089260003a080e1430001ec801401c544006408010e700e16c80180288e4001e0811dad002eb08032130dd401a2370938012c0399900030025110010420f188002202d51c00a808003975db484808a877ec00002080034735e90480120824e7100006880461db58402d20b7ae8002231f80c0008080690d0057d48100080649f0009e4805c2b514c0126080892300ed50810203e2cc004c01b504005403fb1c02f6081758d00082080e40818aff001c888018080daf50068788082080051b01c64480120800a1300c6c0800804f0d0005408006b9002db8801c02ffd000020c06afb00000480243228440016082f32f000528802a0a5da5900000c801a07a690009a0834e1f0000cc80240800e1d0e4bac802401d6940024080001d0c6ffc8002094dc00034,
  0x8084770005c8800c01fa600010080015d0278408042081abeb00036c805408034c90439bc80361b2118003c05b410007e0a83f6300000c800c08e3c8700003c80c05f21dc0140081ebbf0002a48168080191b1ed664802e08002a500fe708024083833b00013880060447b4004810f83c003c0800175009c3c8012080156500b6d080360801ca30b15ac80420800a31003480801e080035f17d5f4800e0805b0100063880040804cf3007e60800cad7ac800b4080010d089760802a02b074001a08008bd001a08800c08008db736900821608093c700104c82348639ec00460356a0011a080d177000bf4807a34ebc800287226280056080f4ed00091c8042080006508000b50309e9005414b730004608001990a095c801411183c0070081ed13000294802a7215a800064ca6640006085b9d30000308024caf0f800500801e2f021ea880c00652d8050808011a523d4f880661c5fe40008,
  0x8009fd0075e4808c0800d79003fac8040080116300e3348006080020b011aa8801e0800abd054e3480780800067060b1c801482e524009402a6e4001a0800d871a3918801c08019db0393908038c0ebc00024681b38021c081cab700134086e435394800226acdc4000c08010b102dbc4804208003c78728c8803c04c0e00086084b51d00007c802408010bb39272c8046118140000c0800f7f0124688006080748900444c804a085266d0002d88030123068005a02137c004808067bd005bc480100802e0d00108c8024049b3c0042977c28001408001190c82d080f408013ff001188801e1c21ec002403e094001e0800709006f18803c080013904a970800c08029ed09a51880300801f9d0043f8800e080433300172c80400810d23000144800608259e1000f90805a080c4c900942c80560805a5b000550800a3c2f1c001e082af4300096080901e324000540800d035d8328805c123c200474,
  0x2082b400c008003350e840480660232e000800800fad0164e0808a08003a10ec54c80220803b11006e5880300809fb300070880a8052848043802830802402b95d8003861956800180c3958007851023800060800cf1008584800c05b364001e0b0076d000008800c0800b1b017e608030897940001c24376800203a59980042080079d07a6e4800609a2e800c60f11fc003a74f74800080801391077eb88022bbb65400380823bd5000bd48010080dded000e6480680d157c00040802ccf000594816a0a8d480186d9db34004608004491587f080e00642b0008208001e72459f4804a0807c690023f8801c24978000b408001151d44f883d459ad30005e0805cd70118d4805a08001c1080027702520101340732280016a8ce040036055b00003e0632a4002a0224900010cd8c30001808000971d36a08012,
  0x801df50027c08074080a0db00864888923bf97c0002080016f0129108010080001d154f5080080afd80002a08002230e1ab4801ec4b490002808003d103642080301000029d9f1408072080e76700420c80062a8790001e217e84003e0802351005fc880780226780016080b8d500015c802608002a1031510807801b1c000480800e75026d70804e0803d1903b25480400800bcb19281c801ecdf09800600800557002aa8802c08013f3000d408300029e4005824da9ec0010019a4c000e080006b0473008064080035508be7880600948943000018800c080068501e96080a80800a7b011f10801423ada80016080472f00128480480887061000084801408001616785248006080179514ca8880042afab000060fbd3c000c21f17400ae179f70003c0822e7d0000a8800e19678c0036080319f003010808e0800883003a14801403fd34002e080ec510000f0808c08014d50197088166,
  0x800761001e60809008002231452008020080303b00f34080180830545000830809ca5986800049375f000540831b850002b8807401abc0025e59378c001208001850b0ce0800c53843800460803455001254808a100001776b708801218d224000e6683380028021858004e0803ec90030b4805c0800b890368b48022080070905ee00805c0cdf7800640814b5b00168080de0800d8b01bd4480e6080028d09d178803c0801bd70236808538b8ae500018080189d0296a0802a0daa3c001e01d49000063e3e740126032508005008036d1004d988010080e879003f4880260a411c006608001b10b752080480800a490035f080880801021001380801e0822cc00d4345cc40030c86b3c0006110630002808024670029a0806c02d558005c0d32100028080045d052500806008002f50074408008081fce70012508070020a30003e0f3dc4000a,
  0x11afa8002008046f900fae8804619cadc0062082635f000118802808000a7080064d0166990098044a3800120804409029414805e08007db0adfb88026098edc00303d8a4c001c080016f40fd7c801e08003e5004e18802002cd58005e08017b3002cf480d2080006d080042502bc39001a02bafc009a0845883000060830004ef6003f0080002923988080680942d5300001080040c16080006049ca4000608002dd025ad0800e01f3fc00600801aa70040248040bb05cc00ea16dca0001a0814099001534803035e5dc005a0801d690a2c08802a125554006c080a79500764c803003a5d4014a0855b7900020880be0832c45000294801215922800e00467d8002e08ff6f7000054802a100000bbcc988801e0801343023d8480500800851a0f2bc807c0802861019c8c802676f11800c00800d8153195880ea0806e45000ca4814401b334025e047750019c01dcb8006c,
  0x503ad0000c1252b800e4080028303c610807e0803e050007ac8052023cd001160e63140154081cac3001c44808608005fb0561b080120a9f4c002808010393c5fdc80aa080959f00c96880940806f11004680817c0804c6103413883f4080374f00f5a0801808008dd004ad08030080122b0205b080440800ed5001388803408001a551b160804208458f500006c801e0806d31008d60800c0802b8d00160880fe02d7fc002e08000c1146c7080fc0800257162f4880aa08005bf020dec801c05e59c000e08079cf000350803006b110009608020a100fe5c815008028d50490f48028080329f01205480060800c250013f8803808000490e96d8801e08028c100454c8016081ad8900009080440877653000028803a0801a89022c748032080187103c2f0872a08001bb08002d70354cd003c083438d00072c800c08064ab00adc48042080007f080046908cd4900360809cfd00ed0c80ba3f2028002c2b6a90001c08a6ec7000018802609c7bff000014805408019fd004c9c80a6,
  0x8002810800283041221001a0812adb0003c480d80828caf0007e480341782240026080274d013718805417dda00046101c7c0050080b03f00056c806a04aa60002a33cc840038081c0490000c4800401adcc000c06e3dc0078080cd1f0041348024080eadf000474802a080094f320430801a08f621d000034800a088308d000048802a0801b47000f3c80300538ec008401b6fc000e0800755079fd0801e68d33401fc0dc04406840ce07c01ce049668001e12d62c00209dac8c00640803235000684806208007bb013210801c0807c1900d098803220000059b981c8018030004001e02934800100803e1d0028c880083956c8001808002d73528f880307a0fa8001c0802ea3036cf08002081387300010480180e625400060800bdd01027080121e00940010080041b8704d48024080064701548c803608004ff016818801428d8d0008803c0000098,
  0x8055fd0111d481ae080c7e100052880860800f17047c3c80ccce09fc00220ac020005a0801d9900249c80240800a9700678c803e0197a800280d38d800200821617000508801e01d7c4000c491b7c0010080031d0192e4800208b0e49000020804c080337f048c7880ae02445c0050230a94002801e6e4004e4b1fe000bc362f480162080103d07f47482d65f5358015408000670800071194911029608042cb01deac8046080664d001248804e17ad74000608529000b409a9f5300001880061f4ab400200800d7901508c802812b4b4005a08004271adfa8808405b9b00012080b7d1000d7480021c0988001e1848ec001c08001eb2bb35480320802635002230800c024ef8000608000e5392d44808a080108530893880049933f0003008029bf096a50804a08007cd148db480540801a2101b9c481f80800dab00587c83f008000a303b07482881ef5ec000a,
  0xc86ec0042781298003a080077315680480060800d01276a98807408004e1004f10805e080055d00339c82ea08004d5014b40811a080010708001eb00e6250010080071f02cd9c8036080008985c9808012081f5c10007bc800e08734270000408024080134500ef3880ae019bbc0018080518900d94c80d66bbbc0002a080048b08006790035dd0270080793f0054e4825e0815065001e30808a4333a4002a08003fb30a668806208311cb00004c801c12753c005c8eabcc0016080079f582138802608073e7000a5480880825fc003e54097000b4302668000408029050207c080266d69b4000a08038c903816080440b9438006c0800511013e8080e2080551b028c5c800e4575a0008808ea775000030801408000fb06d2588042030d7c001808018b900241480ae052768000c08000c70373c0801c4051f8002c20c9b00354082af2f0003b8820208002e300c0fc801e0800f5906fa98808c34b6700066,
  0x800cb9034f9480340808c990015e48020147a0c000411abdc002a0809bc50009d88054080036d1542f080360a95ebf00000c803202ac2000040805e13000a9880120763a4000e1e7d3800f407f4d000201612f0003064e250000c08001c900c3c880480813991003068806a086d0c009008396cb0000fc8444083c2ed000054822e02109002d60821ecf000b1c80380800de505b4748006080406d026f48800c0800053210e908012065284002a0829057000088800c080024b144c80807208002bd05f63c802256bb18002482b150007211d06c002019af440030080337900a504802a0b71180004080125f0094b0800c08018710127c8805a08019c71dcbbc803204330000300800139034ca0805a08390d300037c802a08003f164aac8801e0c09f40160093bcd900000c821208051b9003cb8800608019cf00567480241679bc000608ea80f0000288054129070005a,
  0xd48590000c080003b0800043615919002c90a340004e08008a530589c801618e65800380802c57000a28803a22839c000e080201100b5a880300e643800221def8c001a080018d3d342080f008013910026c080d00803a510055e0813238628c015c3525540218c2ef940276879d78022629a36c00600846bcd00009c8006495570002008007ed0742f080120800ffd449954805a03bc180046090e18d00003c806c0805a01003564800e0c9118002e08001e701152c805ccf4414000c2069d4004e06bd50005829e5c00020a34a80000a1190f400ae080002b0f02708024080007107e1f880d206255c002c09f89c0012088dfaf000058802809e4225000018808008004cd004538846c17c58001d60802ce3006dcc801c0801bc5006b9480200f93a4001208003590427e88066082830f0000d480580491c40044080eb6100448c800c,
  0x238f800620801d95018934822608004c701696880a808018c1002e38801808021c1064f088038080c9eb0060e8800c051c700046080067900461480020f634000b4854548001c51d920000808002dd0187308016080009708002a506d68d00540805c6f02096480a819d6ac04e00a6dc4002c0800761022dd480100805b1f000b04802008021e500090480240800ceb02b4d4805e062850002a080a459000a2c80560800985001bd08016b36ff40014b6ee44007801e5d400069a5fa0002a0800233080083f008df5002808001af1069a4803e0801fff005200802e261414004a0835c390005b0807e080074f02665c8054c715cc006c355624009a0802e0d06ae6081a499d9f8019e02a12c04a6022fd0005e080059f3155dc802a08008ef0b5c808036081df5f00036c8002080163903a1b0801808005659124a0803c2be17800220edd5c0084178194018e0599000028,
  0x383538006e01afa40016080510d00a98080080800be9003d9080700800a3d00255080080800b038fe58080a8080004308001eb053a510004081cd1500010881ac08001a305d430802a0859a170000d4800c084f22f00009480043cd28400b40803d0d04f1ac80f606997801800800199009528824e01c1a400a009b8ec01643f5f2c006a08000b302607080080803f37000380801005fd6000380800685159b908028097c20008a66401401be01fab0013c1269480036081f4ad000864803608006d91debc0800208086390054ec803628fc900012024ae400de0652f0000a237714005608007c906f6d0805a29e03c00041adc0c02240816e730003dc82f808007450032c48038029d64000c0d6c0400d6082278001808003590b18e880f208251a1000064805230d6b000080807217001cc0802208069b5000c9c801208077c5008ad880420807cdb0004148036,
  0xbd580011e0804cfd00624c80900800e8f039e94828209a860006221a74400d20800d870be388803008007b5005848805808001c9009108814022bf88002e73b0fc004a01d368000c08373eb0000a0800a128d9c000e080005308003cb0fa8d10082080033b034eb4801408005ab004784804c080152512a674809835c17401600481ec00183857dc002a08058ab006f1880aa02029c00120860bab000040807008005d15cdd208014084a1d30003988004080074b0091b08060080f4750000f08002080277300437c80060804c7f0063e0801808004d5003df080480801a21162d608196301a4c04501f6cbc033c0852d8d0001d480145e9144001c0823d400320ffe38000c2d6f800066080006b08001bb3ab47d00408352b4003808016f70014e48012080236307f060800c07ea780004080046302b68080180800c9d6689708002045ddc00ae080006d08003a90420b10018080aa4d0004c0801c,
  0x8003b31516d4815207ae00002a0800a81002e54800a0ff258002c063bc0003622af14000a084717f000240801a7250bc00120800905133858800658445c006a080009705e75880180807b0100ffa88042081a005001e5480080806f1101532c80061299e800180b1de800160800cfb0448bc810e08000ef06f3c08026d42384011a07f3c00622080010700ed3c80800800d8b003a9c80480818e290002a4810c08002a52fa4d480120800d3f00b6d0805a0814ea300021c801e0800047080004f05ba41001e080127d04cd4c802605051800161b095400180800265080038b016bcd005a08005f3065e68804a0df7d4003605f948012408000e5047fa0800815c6700006080154300235c802208003a9007980805608008710e48d4805408002f501af3c80c00848c3b000074801c0804b0d00561c80241f446c00020800c8300b3d880580249a8007e0801d750029dc81460804261008ed08034080076d007cf88104,
  0xeaed0001a080a98b001edc80e4c55ec40028080759d0011dc800210001151270a08046109794001e1d4f48004a1466740096066928018a0800b1145c45c815e0545c802446db60002f00f7c6000f40b5998000e02ca7c002a04cec8001607d39400741d816c00040809fe50002f4805a0800fbb001cf8806e02a5d4000a0d6a2800e408056830012c0800e46912c0028322d7c001e081b7cd00163880141365d000961097d4001c0eca0c001208008ef002328801410cac0001605e6ec00020800d850017f08082080017b01b81c8096080058f08ef2080920800d3d004e5c828e080125f01642080180800fd30021d084064e291c005abc42700056087be4002e0800f25014f288044601fa0001e04a8dc00100800115016b2480e6a10828000408052c30016508054080014ba6ea688012,
  0x801cf30010ec802408ad4400fe072c2002440845280024080007f080032b023c7100d22cb4dc0014765dac0022082bd0f0001808006062244001a08108cd0008c0804608000a73be3a4801450f35c003011fdf400f01a52ec002e08090af0021908038080badd0002808022086d3c001e08057e500060080560800be11eaec4800a47a540003e080062f0084dc8012080009d08003a9018ce1005e7c821c00c8080af9900034c809a58d3a002c65ad01c00280e3e7400683ea5d404a40800277009b8c8052035bc8006c2c6550000c080f193000198802008008ad004e88803a030c6c003c08001cf007d4c80200b40a400a815181c003c02657c008208251e7000ae0801408588a1000128803c0809f8f0001c080ee0800065080038b12dfa500303525e4002415468c002c080067982721c80b807a1e400080ae074001c08010af06969c807e,
  0x27eca8000657742400220803b39000cd8809808069710143a880d80803d0d0013d88004cda8e00006080961f007b84802c080220900e71c8006080307d07463080160d20fc003c0639e40062100004939a91880b20a005c00c2214ea0004608003c71fb4448006031ba80048080151716c7b880f202d9f4006a0b628000b0786a6002ac08001150302488150080300d0029a882d00801efd004fa8801844b97800462059d400240800b510014f4804e08000b50ab918806c728a300018504a200038080002f05dd90807008b9b000125ca3b4001230b0280002080539900076c8052080e46d0002a080a8b76ab0003e080179b01562c8046810e580066c996fc009208014b10069c88082081db3d000474800c272ea4001e034200007437e68800be039384032608011810093b0801c081b803000318802a209a240090,
  0x800161136d08831284c614014a6c7ff001cc080022d022d58810226238c0032180ad0000657b6fc002208001a3019260812e080057704757c81e008112f90006048018059f5c0046240a08003c8e1010001408093dd0001d880220804291003ccc806e080015d042178800402a54000300a302000180814275000ab08042204c84004807b30c007a8008280022081c8f5000234803801a86c022e513b080028080e54b0017b8805609ca23d00001c8010c7440c003879b6d400d608b0e0005a4f4cac009c0d21a400123e6790000c08011a12192888012080260b00f45c801a0223a0000a082266100024c807e08004930096f0809e02cec40042083329f000770802808004ff009e408090085560014608504850002ec80180836bc50006ec8042030c2001262657fc053e0807a69008fe8801e92c91c0002,
  0x802ccb053218801e0804f75003b2c802e0800bb91b2f1080025c22bc001608006d3019c20801202a93c0002384fe80018bffb78004019c0980038046568000a066d44001a080f8a100013080240801499143db8807251de8c004204312000ae034de4006c0846e5f00005c80646700740020067244025206aa80031853dd100340087f15100009080300e0b50004a0800e1733716c803608033c10016f08048048da000700800a1f07c5008014080124104d2e8804e32b7d4002208023b1005b9880141276d0003a191a0c001204765800180800c9d09b838805008014750071a8806c0802717010d90804608001c113d4e4804e08001d3080063d0080e9001208168f100276c80380800259080035b006bd5003a080057710c620800808129b5000410801c08001a511f6b8800e06904c003408024b5008b2c810435585c0010082e9750000b4803e2359900084,
  0x9e3ac003c0800d69001c7480200808495000e8c80060801b41005398800408028210052e0804e04c35c0006080cbc3009228807e0d89cc00b0066d3c0018112a5c000608001a317642080040802e9d055ba880900573d80156080080f053e448558080010f46b12c82401451dc000eb42380008402fff800343773d0007a0ab59c00360800f590027d080042ba02800060802735001764803e41a320000a601cec000c080a58b00bb74803e03e2e80010080094300c28880140812ec5002ad080482bd4e0000c030508004e029b3c00600be9fc003408011a50298ec80620800ce5008000801e0379fc00106a0f4400f80801567001fac806016523c00d608006551509d882060801ab102d49c83a608000ad22a310804e036e04002604c38800041ff50000a80807ed3009db0824008012df01c41081620800dcd1328dc8002,
  0x800f670057008048137310000804b5e0000a7f94f400240800409179a0c806c01b6cc0012080a3c7000bb880cc0c46b0016e080135703df2c84bc083514100005482941ecbf4004208768790000908002082f89300008c806c04b31c00060809145000338802408020e3012340808e080bb2d00093c80140e4e9c0030081cbc50011bc8004080033b01b6b48006080001d08002ab1734790032080099b682b44801201ac00000a082f1790000fc801a0800b930097d880360ab754007e0801d7b0639508012080570b00679480960823b0f00010080420803a2b01ae6c8052080047f338ad880320801e95090e84809a1869c000140821211000d7884e68e1f8c03cc705274001c08012530784a48048057a44005a043ff8001e242d540026080085f001c90814a0857461000034801008640b100015c8042119658000e2bb2e40028337a7c00140802921004f04800425de140018,
  0x80556302b4c480600800b510645b48002133958000660e584004009e6f400a20208680036aff734002a080da770015188012089bbf1000024802a080207703f3908050080035f778c108190080035b08ab1080ae136bfc003008003590066fc801e080028103f0d880fcb501a0004e08011a100fc54801e0b77f80056080025901825c801808003730143a4802808475570000cc800208010fd378cb8802e0802e0d007404801e023640002006e180002a051cf4001c4c59cc01dc080015108001750352e5064e9237a0002e0801d9909852c8002cdbf40003608022400060df868007850f2a8000a04257c00440800e5700e82480484251bc005236a098005a0800455d6839c802421b3c400200800359006af4800408001af08003b3027a5d004e080006d0800199035da90044080ff9d003ca080700805d0b000840802493ab780018080d565001b788020022aa80004,
  0xc296000f40800e35053f8881381ef5280044080044f7595c080101c40a00008080016108006a300c43100244775f8002408003a9833800807208012730d180482fa0800641344ab8805a080144d0128a48036080496d030d78801c0809c5f0062108032083ec6300045481667472a000680801367008470801c080069d015cd880320811617000ac480580810ec500012c80180806d7f0157ec8036080c6410013c8802c081dbfd001010816e04f7ec02b808000a70a09ac80300801163037ff480820ae4e0002408002936bcbf8803c080122b0086a0800c080003b0403f88090080064d008d788078080224f04b828801e080108719428c80268e8cb0002e08043930011dc804208441c500027080120800dc90015e48026080293f08a8e0803a08f6940014080193112a36c801617d3d80066081d2c014c08245b9000b44804208002410090b083240a067800a8080928d006a788034080010f080013d0763b1007828bd80006c0d12f80066,
  0x82a24b000510800608008db05ae4c80fc1b0e94005a01cc38005a0868d11000174801e080031309d458800c1498b000900800b3f0028b0801e02d08400481d676c00482924dc001a0801a2d00376080161b4f2c004401f63c007008068bd018a748048047574000c05c3c4001202ca00000c080c9790002b880240800acf028aa0803001d640003c0800d2b2fc02880600bf41800120825dc900009c8030121254001e0810e1700124880122e9404006e981398000c05429001803686b000786bfec00010080004333a0e0802a08017271fd79c8012080007f08000e51070e90248094b580010080078d588c4880364980fc009c080008b0ab9b4800e0802329002b288046269d5400543bd12c01c4aed2ec00a0080fa2100074481d40c938400020800061080014b057fd100401dab70000608018d702871c8110080185500227c80a2,
  0x80a0c9001d588050065a3800460801c9900b58c818804555c004016d7cc004a08126190003f8816617ad2c020c69e47401f807208c0010742b5402fc080496303c76480160804b65006270805408016e1167958801a0802b27000d0c80160803f7900595880263a4fe4000a300000308000659d8489400c0801b9d001d708026118e4c002808003354037c4808a096120005c139868003cbade7000124e4214002a0800c070155188022080069d025e2480420a4010005c430ca800880801ba701d6b880380800f53010df88076082738b00036c806608018d10cc7808126a8d4c4003e0d2de8010e76e38c002a08025f9022b58801008856390000d8802a04662c001e0800b8d032b68805a07425c00360800425030e28806c08001fd4964a0806e068b1c026a088e50024608010bb00331480520814add001740802c080c6cd000188802a08085fd0030ac8022,
  0x8029c302360480660e3928021208002bd05dcc481f60240d800180800dc9002da8808c6527c001aa04ef1c009a08000a7080015b10ea39002a617c7c0008080022d0800517007515007008d1440078080093503ecc4805a080007108001a50402910030172ad0007a0807957000c44806408001fd00d3a480441a383400fa02da980084b819100026030f7c007e0822ce70004588010080025901baf8800e08b140700001c8042080035900a898801c08175330001b0803c042e580050080107300a0e8803c080009517bb208172080116310e24c8200080030100ad5c816c0c6fcc03200e4704000acbd9300054710748003224ca4c00700801a7b049584801208000df080017b043a4101620800aed0601ec8012a5e268003e089770f00002c804c1edcd40020081381f000424802a0d243000240801ea1001618802a08021af0185ec801e0800fbb1a0ba8803601cb7c001c08000d3049a4c801e,
  0x229c40006055b4001660830a7900005480960a720800426b3d6c005a088fc2700003080740800c9d02c3088040080b3810004f8806c080089f1f0bf080c0080c42d0001b080080801237001c40808208019b5011fc48002080184906ec78800a0801f3901b714808a0803dcf00fdb08002081f0f300022480f008005950f173c801c03fccc003c7a5374008a0809a7f000ca88002080d7b3000cc4872c0c9597700000480960805aef001d208028080c56b000150805002c1700040080042500f99080140801bd1005008801c1576b00014647b48001e087e740030038e4c001e027a9000040800617002e38807e0801df90066fc8020080ac5b00017c807808002a508008cb005fb5003008e90ab00002c802863f87c0006749a60007e6d509c005c121414001e0800565155cf0800cbb13f800182b0568004208008ad01ba3c80060800737436f48805208005d50173c4806c08017e10cb73c803c,
  0x800241a31b78800c08177df000170801c3eaeb8003e7c466c00164dff70000e08180110027348018085e5610000d48028094f989000024803e0800b47001b8881d408071210183508606427cfc01982341ac00060801a230d64f880ca0800623b01c24800c08217ed00018c801203a45800a2885ce4000c1f1c1c000608002ab3d0770803205a8d40016080d09f000120802008b5d230000208024b64c98002a660b24002853490c0012081624f0000f0803008001010215d080240fe688003c08006c5a1bb3080240801f99000e88800808006471477588010082c89f000888804408008210522d080460817945000abc804e080f93700052880960875b330000b4815c757af4011a1fdf10010e080ed2f00021c802a08087470003008030048120000e02154400283544d4006203ac1002941d88e802284fb0980024311d700064080a5a900b478800e,
  0x8010a54ec94c806408004c746b05480080800aa900f3bc80900806b27000524802a923a400010bb76a0001e0213cc004402e1b4002a1000095118bb880280828e11000348803c08a84000080800b5d0060708016080eb630019148036080021d020958807e898b54001e02dd2000fc08023350009a88062084224005208268000fc08003cb073638803808009fd04e7288028089aa8000e080cfc5001424807c02a2f4013804491c009608001c109ba78800e9d668406e408002c510b014802e0fd968001a0802717032e24803a08010b10093f080060c639c001e08cf3d9000048804e0ae68400200833d45000044801e083bd1f0004f0806408043a902d3d8801a0619f40012065d5000467ba104002408104210006848018021abc0098080125f06bd8c80c001ae9c000a0801d1b001968802408002f922b7e08018bf03d0002a03f984001a,
  0x2c44f800c6080052f225d5c801a0aae6e300000880be08007ed001ecc8054082079500147c8098080035900c2748018080048100613c800614f348000408017b90222c0800e0802add0025fc801e08335390000b880488bf6280018080aa59000928807e08611400120800b7b0041d8800c0a1d100004080018d6ef7d8801a0803ae501070c8004a52784002c3e8b8c0024080090502b634800643b200041818a9b002280c9180001415fab80018080b9a7006cf88076080258d006c24803e0801f85009ac0800408196d30004988002039fbc01ae33fc48005c197de0000616e41c001008002a500c1ec8038080fda90054c48052a2bee0004808044830094508044044c9800e20801327007efc809808023530037dc81b62ef9a8003408005a724018080aa080368f01cf3481240808e7300144c81fa08051790019d0815a080033b06210c81c2080f48500400880320800935001e5c8024,
  0x8000531219ec800e0825e530000f8803001cfe8001cbdc150001abff53c009c06f34c007008048a10010748030080061700a014803e187648000c020c90003c39c8c80006080864d008534801e08000e30318d0804e080d1690028e483ea115d00008408000ad050428836c080009d0c446080828907cc001408053b9000ee4805e080039710e858802a08009ef001d1c8042786ae00036080064d068f04801e170f880054202050000c080078b370cf8803c034080005408959800080800f5b0018c8802a094184005808002a1017f4c8062152c00000c084177900003880120817a8b000c4480160d6728001e08002870b3dfc8060080095f5a52148092c2fea80010080102b0f1e78802a08003fb02c7fc823a080061102aab08354080006104a328802c0316300088080678500558081500803b110079e0802c08000a708000ad0b9369008286088c00860800f47001b688070,
  0x2d761c0042080a83b0012b08022b60994000c314b74000e0800c4106b7e880109f75180048080028d080092b006f7900bc08004d51a6ad0812a0800949071b5c80b01ad58c0484080006108000d313bfb500aa09a0600046080022d047f7c814001d074002810ad9c00120805efd01d3a0806e080051507a614800c080835d0002e48028023c94003c08001af6ad2a4804e2ec788005c08060850007d08012021c44009a0802b6f00055880381674b80042080d82b0016b480040800b931d6934800e86f26000240ceb18005e02d57c012808110d70004cc801e0801acf0017908040c6ec70050a7062fc02f442ad64000e0350f8002a08052eb00f7848012080c7d500034080160741b4003c0807211000c84803247bd38000408009d90072308014080037722401880840805341019a00801c08193fd0000d8801e082f2a5000054800c08000f103c03c809008010f100240c8018,
  0x198cc0294080016fa5e2bc805a7cc9080008155218005a080878f0071cc8030080030100ad0c801e080205f0049e8801c120000001a080109110607c81a2c8d6a80204080036d0049808180180000d7f42808060080006d08006bb04d7c100020800a9f036a9c80040611940008080094f0073f480480801f0f0093ac805e080025906c7088168080015b1026a8801408021c70027208084917558004609c57c003e1ff1b000100803cf10352b0801a0804f7b000784801828ef44000c080092f00364c802208008830800955001dd1009e1c753400240da6a4002a08047230174f8806c03dfc001d801f590044c0800e57053bd880e408003a102e8d080480800a3100226080700800241080062300a741000c904068004e33702c00d44fa5cc013e080181d000cc8806409fea0000c08034970032e88006080026b2fa86480260802c57001b7080ac70f4b80048067e780006081534d0004d48014,
  0x80007108004a3034e61025a0806607000494802804f8cc0038325604002208000654a749880500a4618002e79ad24044c0800d8b010d9c8082080f01d001d10802c3e0f7800060801e8f001b4480040800b5707392c806c08016eb007f5c806208000676cae5880a808030550015f880662298f4004e0805a770002f08070058a700018081a34b0017408030089849b0000608060082a23b000420821e08134b70021d48168080a17500044c800a1678800020088e6010000408078080047f02461080160801ead00177c801e3ce6e8007882e8b80006081268b0008ac806608005d507db20801408022e109018884de0802c35000abc805c24960400720808d0d003860805a6759f4005a094dc8001c080cc41000c0080120563c400147085b4003cb0b0e4004608027b301b99080482bab20000808000950925908070986730006008000d312b13080180802f0b0059408062080010108001371d1b2d0004,
  0x2ed6801cc080512300fe40800e0801139338134803a0800035115e90801ea800fc002cbf9abc00c49c7f5c000208002f92f42b08060047050002a0803c8900562c807008003970071c4805c0c7834012a08006fd0153f0814c94713800a004ef18001e080e71f0030b480bc02f164001212fca0002808000d303efd0800c0800ed104e46880240802acd0037b0800608001a3013f8c801825406400ce3521f8004e37f504016808010fd0525ac84200804091005d1c820a080021d3518f8803c47306000040800d5523cef8801e0344340030020f3400440729d4001608001f79b14f880c8082379b000268804c08003cb0329a0800661284c0024082482700012c8018d73c1c001e01bde0003229f1ec000608048b90028f080180800035042d40809a23c84400420802d1f0097c880120800a39002afc8030080428900d23c804e0290e80144,
  0x80157f0bf96880240800be953209080160803979040f74804e5e7bc800140b1f20002803aa10001a08000b5037954802e0805c3901b300808a12bfac00240800a859ea60c809659fdd80042080011b1f4c1c80480197f400060800199017ce880180ad6e80038c83308000a08108c10022a4807208002d700a5c0803008002810088e0805008000c12c4ac0802808003d7041eb0804808013bb0073e080240ef92800420807bf100249c800e08016eb000d18804c058260002c080102b02e7388142041154000c92c97c002608003ad25846080782170f000283c2760003e08006f70b990c80160800a7f77c688801e0807e2b0028a4818605d5d000ec03cc08001c08d0a410000608036456e34001a09544000d81b4e100060c9c070058212c7e4004008001cd11a66c80607f254c000e0801f7b000790800a08004e100338480420308b80080,
  0x1e574039604aa8800c0,
]

theorem S0 : RSFrame.seg 52065346000000 52065346997222 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000404414414500014504500010514410514414104114510404414514445544514515554115515555510514555555555555554555505555555555555555555554555550514555555555555554555555515455555515555155555555555555555555551515555555555555555555555555555551555455555555555555555555555555555555555555555555551555555555555555455555555555455555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065345991808 0x0 D0 7696 = true := by decide +kernel

theorem F : RSFrame.finOK 52065346000000 52065347000000 52065346997222 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000404414414500014504500010514410514414104114510404414514445544514515554115515555510514555555555555554555505555555555555555555554555550514555555555555554555555515455555515555155555555555555555555551515555555555555555555555555555551555455555555555555555555555555555555555555555555551555555555555555455555555555455555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065346 * 1000000 ≤ n → n < 52065347 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065346000000 52065345991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065346 <= b) (hhi : b < 52065347) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065346 52065347 RSData.cov b hb hlo hhi
