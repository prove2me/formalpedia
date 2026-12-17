-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065395
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:04.87179+00:00
-- url     : https://prove2.me/submissions/136a8c98-8cdf-4275-83d7-0f84708ca8d6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065395. Every even n in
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
  0x80115f16b454805e028cb0003808000716120208040080326f0408608026b13b54000a0800edb023dc0804ab9e42c00060801c73152de0806493d93800541afbb0001808001e70800313032e81005c04cb58004e081381d000704806a0817437000fd88030030b58008c08004cf4a40e0802e072ad4002a080618b00ba90809808000c103fe008124081573d0006d88092080004904ca2c80f40800dab0d9734820c080129708935c81a80834c3f00027c834402837c0036d35d90004208470b700025480ea080312d013658800a0800f07002d8480027aaa60005e080147100aee4805408016bd0173c4801a01f7f8000642416c002211ec08001863a848001408013871598e0801017aa8000060801f1b026b448012ad8290003e124da4004608146290004c8808a418d4c00300faadc003e0375e8001022f2a8000e08480250000c480521d20381600,
  0x5b134005a080dfab000858801401c4e0002a0800e2f03118c807808005bf0cde4c802a0807dbd000688805208008cb00195c80a418e56402200800b65002d24800808005c9003fd4803408009eb001b0c8038080285d0ca83480280800db701077c802a080001308001072dc211003608003a152b38482d8081191b000374827c649354023a08009e30029c8800a08015050125c4805a08001c162acc0802c05bcb8003aad05d4004e1ddca8000e08038c003a0802c8108ea58808008089090019a8802801a9b8001808022730cfbb880121f5c840008080d2590004e480460562680038080a0c9006958802e0800287187644805421d23c02b20ff270002608052150003648052048cc000600430800086080b93b007a548592080cd15000c3080980800df30048a080064146040016080dd7d00034880260800c89002084806402b0a40020728e04000a3eb980006e081148900413c806c,
  0x37ec70000a097a1c00120b51e8001a43981c005e09fd38007e0a7185f00000c8038027a1c007e2800002aa0000c7ba80accc0060082e9c9000a5c806e574670002404a7b8003a2859e4001a08004cd016a008022afea14000608039ef00d290800e01f484002e08172670008b880360816d7b00084c802432172c0012564de000265957a4007208011fb029cf0804208000e58b5cf4800a08006df012228800c07cc80001a08028070e38cc80a60801ab1203d00800e0800151b531d4800a08c130000e01a1ac0058080051500675c807a08122270008f0821a080089b00998480e00a45ac012620acd0049224a1cc004803f3a400b808020e300078c800602bf2000c80800d69005c30800a08004bd0800655005b2d003c0804a390112ec803c1effb400121da4c8002c09b1f2d000010800a128c040048080546d027b1c8018,
  0x6fc09c017a0803c1701a1a880cc01f4d0004e34e1a4000208392ff000530800a081159300081c801e080044302556081ac0b2ae7d00000880120810a7b000b2c803a961470003e0802e33002ecc806c04d20400364179d0001c08018d90506b8806867e7e800a80800af304f688829a08002c5069a34800608004c7003b78804208162110000dc8016172698003c0839c61000330800c0800cbb0074e880a80c34980044080012500c080806608b48c02d008017bf00def4804e08007edc83ae880b8027cd800300800517954fa880481afda8000608001b71ad6b48018b8b594009008003f5080049d006445004a02945800100800e5901b0d8809c081bf8b0001508050d311b000824744140056084fa090002808028796170000e080d3550033148022088cb000781652a0000c082ee1d00007880660897cab000024804402eff4001c08058f100d2fc802a032a78002c,
  0x81d43d0006b8862a08005c904eb3c8006d39c280004080a649004950801e06b67c0024c3b6340044093171900002c800a05883000300bdc90000e0800359025b8c804c02bb240030048654002a08322f100007880080ddeb8004c08022a30ce940803038a1200006b6edf4000e080422f001118800a0662f40012250f800054081ccc7000288801808dfa8d000018806808f97800760800eb90b690480180800065080051704bf6d009208141c50000c880a009d96800d40808f2d002f90813c050c28002a08002e3041514809e3f85e8005e087bdc04b0028fa4014605a2000010080023315d7a08008b12c5000120a22ec001808d3fb500004c804608010a301dfd0807808002ab10ec00801e045da40050039874002e7b27a800ae3be6bc00082d8194004e08004bd0580c0800c036508001e08007550022ac8208,
  0xf44a4001cc539dc001a161ee80028080034700e508806608000df0800233010fa50098081836d000934804e08008dd0080c080b22b3d0400cc0800493006c9c80e608015c112938880280800869cc43088002080dd5300065c80240806157014104801c08235130010bc8090075d5c001408020e703c91c8070065e2c008085772c014a01f7d8000c09b390005e080003b08000e909507d0050080b1d30006bc804c33e3c4001a1a0c9803d65b878c01bed3a7800046080008308002e70a1215000c038e14000808008f90534d48022081872100136880440800049080004f063b0100121bfcd4002e145080003208c81c003a080285d000c78800208006070114dc809a08015370014d08038080038b26620081c8035e300030048550000a057aa400140ed074001617d2e8002a834b94009c4241c400060dc4d0000e0801387003dac800a08000ad0685e080d4,
  0x802a1d018b84801c080010f0bc8a480de080bd1700048080148046680066940a54010c08062650002c480600801e3d0012b4802c89a20c019008015650cf4d4813808053ef030c9c807e08001c1080033d039d51012c049cc80032080a3ff001acc80900fc3ec0006080166d00110880048dd7a0005a080c0110075fc83a208011f50532688162080183709e27480020800ceb001d60802a080813b00029c806c0805945000c9480120808a5f00c730800c080a7b90001b88018081489f002908801e08598ed0000c4803008000df080064d0127f5003c5dd72c00420725500034058548021203bd94005408013df01234480a60838ed50000f0806601ce3c00020b6920001c0804465000a98808408000c1080011502af61005004c0c000f402cd78001a03eb1c003c78f34c00428d7c78001e08051d30006a4802a464d9800fa6fcec4006c254b440078080059509c93c8462082252b0008588002,
  0x40f38000c0800c6d142b0080240800e4b0060d8815004174801da0438cc002416ff140008080cee3000e6c806408002dd00decc80140200d4008a1e0e38000a08034a500d3a484560806fbb00061881b008001c1182f88801e15cc8400080800cc700b9b4803c3553cc008a08178af001030800c091385b000028800c20da600078080036d08003a1004c31003a08000830f44ac80260800db70014b0816e0804c210014ec8088080001f3bb26c803e01faa800160800c730266948164019fdc000c05f764001e08003730bde80805a3ef80c00280801b370039848006080f4ed001ad0803c082a1450001c8803810c1f800fa0751a400321c4d100022584d6c001e0803991001dd08020022e70014a1a3eac036402322c00b6328c7800545e40000030083fbe1000160800a080246700aca48024835014001e14161800360800b2901c7c48014,
  0x8000df080013301b5f100720bb8a400e208afd7100001880aa081c6bb00054481860b612800a0080696b006eb88084066a8000267dc1ec001608005270070f8803208363a100008c804608008e1040998825a0800f2900326c8210090ab7900001481020c1dc0001608031c307a10c80da045b60000c106148007008006072a2e3880f2078f7c000a02e0b0001e080096b0022bc8038034724001c0bf28c002408169fd000b34801a1847f0001602ae34008a7db770001e080619300198c80540cb9c401f423e8a4013e08026270c9aa885700a7ec0b000008803a1b8e4400260801a1100b6a8801c198c30006808001a308001b112c0e100427eb97400107ca6ac001a0be168000a08033eb00128480125162d0004808003df0533408002080029508007b5008d95002e080011b080040f00ff610042167cdc0012666fd800da08026c307141c80303592040106,
  0x8016e100f7848004041814003e040208004c13ec00002a07bbdc000c0800a9f013d4c800e0800a7f06fcb880d8024b18004e976d7400640801b2300501c8032080006b197000801c247f98006208024cd098cfc8072080045d004460808a08004bd2104e481e083857400480829b390000d4800a1c372800b00b9e280034631e60002a06fec4003cc47f04004e080011b00e2688020481b68002a080fbb1000b7480300815ac300022c834017d86400ea08024af0038d0801a0bd20f500000480780803f7902ad5480546b1d6c0052065040001e0806845000654805455974c014a0801e25016608834e080069d076df4802a08001990776e880080800b0308aea88078080e6ef005ca880300800277010bc8804008018c1032958804408109c9001130804801b8e0003008005935cbc008058088fdd9000090805610b32c002408003d7007094806608002590373d08060,
  0x8016d9009098800c769cf001d210b42c00080802141030754813c080052901bffc80920800115013c40805a03c01400161d2020009208039af000be482320804a5d00f8e881861cfe6c00cc057fcc000e06ac58004c080bae3001200800808046c90007108006080e2190003f48028080251300c3e4816e08abc47000018807e230ba401704fe284004016a64c0228068994002608076df000440800c0707a800300aee0c5000008800c080043f1f4f30806c0816c0f000968808a11a9a4004608c3e8006e080402b0016e480340806d7b0003b4807acca28000dc4730e803bc02df50003a080079f003fb4805a1befe8001808004c1005238800608031ed0020f4802a08001f303478880440801aa700d13080060800bfb106c94804208000a30800107511a810030080092598146080461acb140006bd763800500800c6121abb88112c8712c038a0800199020310804a,
  0x55f1e4022208079cf000208808277ef5c004e31fba8001448ee10000a7a582400322f5bc8002e690114005a6140e8003c7bba90019408ad8801a8080e2fd00103882420961fff00001480a26f72b001180a9f80000c0801039001638801206360c0032080398300aae0802a08021c700b1d4802451bb34003614d308000a48480c00140801e3d000c6480184076d4006012e00c00120375980016209ea4001290c46800b4a704f0002a0dd1b400060800a7f002850806c0803c53009e28800e0801cf90b9d9486b8080163d0a9284816a025d38003c080013908002330edac1009a27a29c000c01d13c0002034250001c0444a80030080017508001cd04c909002a08168e30000b4800c4c7094000208006d91de8388006080594d00710c80540801bd711f5dc804009fb3fd00000c8020080057757e9b48066,
  0x80230312fa6480d84c7cfc00240800e6b004a2483d60827adf0001f880c60800277037f14804e08006a1ba675080023a4a1c006601b5e000280800833092c1080501c7750002e080351d014c6480680249c400840232b40028080f0c500027c802c04d8cc007208019a3006430801e13ba34008a0801633005320801e0878fc004e0819169000e48804c080817f00075080360b5adc006e22f6480016021da4000e2259a00060080c1bd000aa08172c0bafc0200087eeb70000ec81f20c58280294080026b010450813636b58c000c0801aa700b6c4800cd750d4001e08006f73aa7a880444f90f00006972b44002208039dd003a80805605a7dc001608008add5be98805001dd0800ccb353f0002e08008db00434480180cb88c0038080e37d000c1c804008008050078548006080386f00958880ae041acc00382420d40090,
  0x60570c00140440fc0046080467900096080ea646584000608025bd0e3d00800c0808c2700efb8806c08012793039f080c223fa7c00720801867004b8880a208018850169cc801c097d47f00000c800e02ac50001c08008690cdcf880180801a9302725880180199f80048073758003608011a50064a480900802a1d00168c803608022030139b0800266e3e400180801537007f3c805205e6c800c00801ff300ec8881746a3ef000d20807cd500044481d42b0efc00380801307016b2c8028080f94f000684801808002810247bc8062083f44f00023080ac08000490800139108d99002408028f704b3308036082835d00006c80e4080044f0128f481d0080581500029c807c9fa3a4000e1a370800480805dd70028d8803a080198100240c807808008f577e80c8102080fd7b0000f080029a0a14000601cfa000069b39d4004e08032b7009fb8801008000e9b47f38801a12cac40024080894d003c648030,
  0x955fb100001080a8076700001208962f9000074807e0278e0000a080211313b5c4806208019db000dd880240800fd1009040801e0803ec300050c80060b6cf800187ca9a8000c086a98d00019080120802acd0007ac80820209e8006808051490007d8800c068860001e08b627300002c806a08009c71619d081e8081a3090002c0809c0507b800060b5f5400280708b4006c0801d751616ac802a080275f00528080a8192e1000060806fb5005bd480e05d7b4c02ee080040900a1f880ca080521f000e4c804e875298012e087d39900008c800408050350074c4800854c86c001008055e70012b4800633f8580050080b087002668801c5ed2e0002608042c501304c8072080006b08000fb1a12f10010083d93f0000f080320800a1f6a0acc80d60804a0f0130808014080f653000e9880284ae788000e03809c04ec19bdcc01ce0875fb30000288156080cab50004e48016080149f0970208006,
  0x803ab701554080fe100003590c74c806a0800053080043f06045100782580000018463bf000a45bac18053218119400e01bf934004601b3a80026080040702fbac800a08044bd0006188044084e3af00007080a6020b74001a080004f0ea5b08022080548f01d3dc800e57f610000a080013d015cb4815e0808771002240807202b3940006298c30004c4f26480014382c70006a1d5d94001e0813c6900348080fc08002a5008a78801a721c5400540c6f1f300000480520800e9b1166b8814488fc8005340803eb9007ff880680848e5d0000688022080cf9b00645c80d8d5a554018008985a500006c8032783830000c0801b7f0012e8800a080009d080012506f7d5000e0805a110034e8804e080202d005b6c800c5c60a400427fb890007001eed0001262b61400507716a4010614bd40013808009070669f080380802c69011c60800c0809917000358803c,
  0x8004d503f0d48034080070900921c801a080184305cc0080de080060707795c805401f04c006a08017b30061f8802a082157d000714807801d634001e0810ae90007988050080003b08000f106d259001c0800287036510809003da100054201a08004808000e90e7d38807a0801a51216ba48124077c64001e0801e4f003c60803008001911995c080200ce000001c9840d8002408000e37bd080808c083a901000218802a0ba0f40076081af65000288814604e9ec005421f9d400de2cf94804e6082545f0000bc81f808012b9088bc48034081bc3b000dd4804415326c002e41dab0001e08017e902825480120810631000210801208007e102745c801208026810016988018822d08001407aff00006080599900029c804c0800d3f09c684802408002a50069b48020433894005208001cf6de960803808000c10831d080460800139032244801208005fb01f5c0800607398c0030163434008a,
  0x800503192ccc80082b77a4000a6232e0000808026c90cfad080960800853015dc4801208016c30e578080f008052ab00092080426ca94c05560801f49031bf0802025eeb000a81749e0004e084f72d0000d48064080097102507480240801223191cf480305df324002a08345b3000480803208040eb000fa480540898def00001c80460800925048a38804a0800a7f27c4fc8034082314700059480ce082f55b000050804e0802d1d0006c4803408002dd7191848002081aac50006388120038b58002a08007e100415c80060d0388007046c4b8000c080006147ae1080b40800fd10028f880661515cc009071e0140140462ee404f2636dd800220801565048edc804208000c10cc9308072a47fe4003c0d3bfc000c08169e700012c8020080045511532480ee080003d0699608050455600007c08000b508002f508263900145ced2000a0080005308000953dae2100ba0801e2b0f4e84801e08022850e763080aa,
  0x8024cd00766080ee08008bf2de1b4804808003cb1e1f74800c080138b001524802c01b35c0016133c38002a0808f69001cec803c0a755c00080800905071d04802a0802d3b003668800a07aacc00086e40c4003602322800541088f0007008007b5010ef0805408502b5000228805a08003e5069edc80080802b6f004a5c808408009073557e4811ea9632000c02aea60003c15415800020805a0d001ab480067c1ac8007021f9d8005043d428007e088d6d100001c81b44bd26c036612aff800ae0802f11001b84814a23fb08008c0831f4500022080600806d5d009460804e88adf4004208004a94e2800800a681084001a0800293055fb880040800059080008b150d5100141ef45800100800e2703076880320667e4002e0800805009fd880180800b2d033918803035c5080104060530008a7153f4000c05ce24004e08006110245688022,
  0x861cdf000090802a0800a7bc1179c809c045a7400300207b400141052cc005408aacc001c03e45400b608004c70f5ef080480802b3f00d8a0803c0800f29180208804e081825f0025b480641ab10400620ded000078037ff0009458f1e8006e36e144014403e6440076089e31b00007882280800295005bf880ba08006650042e4806e05132800a604a0ac014a1ebe3802ca080cff70022d4800c080034703d5548008080006d08001c9043175001608002698f4030804ec5ab1c001a3e39e000407ff7a0009208004b1007ba480720a4de8000c080df5b0001408066229aa400640800d8509bcac80022dde9800124679d400780200ec007e0800cfb28df188028251b68001a02983c002e080ed5b0057a8802a0803bf5009da48056081c495000178818c11ff6000406b8f20015803cd9002ee3c12f4023a,
  0x9ce4540020080457d0487b48036026cf80004198600007e08000431988ac800299e30000c60a54540040083067300063c802a080011b0133208134080155f002f78801c06900000b6080c3a70009bc800a080011508001991d47810048d205d0001e08075a100246c80500800d0104927480c408027a706282c82a608022f707884083bc03ee88000608116f50001cc80402f39f400500804c3300550c80a6080422300e5b0805452798801340783400012335cfc001c08000a706e3dc802a0814be70000f0807224ffe4001a08002f90293d8803602fa14006c0808f59002234801e039d18011e1ebc4c002008003770232948016b72c70001408798370000f8801c080006b029e508012080013905e7ac8002087d33300002880d60801c13000b948182080193300336884c6081b97f000234802a0801c0905596880720823d9100035480de0800dd5358068801808000df0e2098801a1098340052,
  0x1000047952ba880080800c6101bec8807208abb9300001c804808013f900bb6480360807771004ef8801809fa28002e29abac0056081574900020080901effe0000638941400583acca4059c5a2ffc0474080628300c0f4801808010f32402bc803a0804f490320a08012238cbc006008001b7050ebc804a080025f0093b88016080150b03d02c800208942710000b8800c0802c5906812080100801241160f80800209423400340d54d4003c218e2c0006080f8270017708072080c8e300192c80248515ec00140814e430016e4803c85f46c000a080c83f004bf0803008031a902949080ae08142bb0000cc802008010bb0196fc805409a2bc00fc08000b3080010f1d52f501da068620025e04126c0502080013305fd608056080065b0067648016080051501ace8800c0809cd9000b10804e0801e95000d5c80080800cbb1a302c80363702c80034080e1d10018f080aa080037101d0a480641f16dc0030,
  0x800c61001a7c80b408016a91a89d4802682f59800180801aa70037a880060822937000074804c080521900eff480440800d81002ee4823a08005e7004dd880fc5421a0034208010f1001b648006080119b01cc1080280801d1b173640804e01c3140006080af7f002a18803e0ebb7c002831f164004844220c0066080ad5f000f3080600802a6500c3f0802608009fd09d49c80b41933c4001028ec0c00180809ac300051c805c06ce6c00400975ba700000c80382f263c007007a664008008224a100008c80b20801ca5070d40819e0802ed3000d2c80440800b030042f480a20808621000ae881de0802f0900065483000ffd4400200801d6300215c80640c680400c80800ed1001b1c80580809f770009b480020800b47a1419080a80800dbd21f9e08016068f4c00180465fc006c08007f7025adc8014080b06900884c800620b5b800400800b5d2a1f6880320803b71000ff4803c080007f08000a70e7fc5003a,
  0x84ae9f000038803408002f508742081fa33bd640036734a80001008170350001e080080818f050000b080700800bb9546e10800c080add50006a88060083c5650003188018080bcb90031f88014773a40008408024850041a88042029a0400ac080009703ef4c805679b5b000820360fc031a1708480124028dd0000844f42000109c0000019a0806697008aec82ee0813711000ad08006080c15b00142c801002475c00b60866577000158800607206400420a5f68009c082d2ed000050800a696fcc005a0800c0b157db8801e52e75c007a08011c301554880160841bb50000e48074bb321c004608000b3080022d02c179003c11aa80001e087ea4900003c800c853c1400780800c2f0028ec80060800e350095d080848c9f88005c7cb01000e2118cec0020d4bb4c01fc08095f90040a481380800fd300288c8018080004905088c806c52d7cc0030,
  0x1195b0006808017ff000bc0804e0800241302c6c8034080011908005ad026b2d0006080602f001e90806e080569b0004e480340801a2d08a53480660803347006420804408018c11737e8800a083909500012c8030080029567fbe480021efe6000960801f51013f24806410a8740168080017b0198848020100ae400a608901001c808392b70000c080ce08043f900710c8426080668b00cde8801e06185c004210d82800d2080eb8500079c8070080002f080013706318d006ebf6b48012608003df0058b4802208058d5009ac8802a08003d708004270051cd000c03254400060870b23000030805012e9f0007c0b24280014a3f190001608045af00633c805018aeec00102934840012080100f0397e081c808002a501b51083aa080028701feac803a08007eb0797e8804408001cf0800347008f8100280401d000140804d590005a8807c080894d004ef080601034d0002a080119b013fec802a08145df002028802608c13f7000014820a,
  0x8000fb012ed0800208183cd0002b4808a08008ad00f938801c08002b388098080aa08018fd0122fc8016080007f2fb2008032086caa900008c800c2a304c003a080534b011a30801452037800661058fc013c0812ea50000cc815808006d9008b6482da62364002dc080ddbf003be8808a292cbc000261d3b00024080027708003470267290030080281b0011d8800c1928f000be080013d00d85480320801c8d018f108028080005903a9808048b50ad0004408014a10064288052080006508000ad20712d00602ac66c00140804223001bec807c080015b080017b01bfcd002008877c700005c802e1c82e8001e08008bd002724806e083db0004886a0e000300800125014b40805202f04c003c10c7f4002a0927b7d00003080ba06eeec002c08039830004848384118e0402e8550bbc005408037ab00041c80641e4c44004201c6980032060884020208bd70001a04dce40046,
  0x80509f0004d4801474503c007807afa4005a0800be1001cb880ac4998f000d4080c763000c98819879a2e80190356da80102d7bd7c010a059680011ebf1a4400120801505001ce0803c5f34d8001e0801e4d0f0c0c809008025b101431c80aa0802069005ee880245afa7000420802f29000814807c1ea914004243a9d0002c0a4d47d00000880660216740016083744d000060803c0801fff01702880204d3698005e061644000233bcd8002808013430065b8803c0802da1008520806c080335f0566b8803c034fb0023602a0dc050a08119e1000130801e0949fc500001c802e080006d1aaf188018a650d8001e4321d4002408072a30005648048773e5c000c01a18400900b23bc0236039890001295a53c00588eeb9400020375080012080016101d8948076c41b68000602b65c0006,
  0x806d4f0194548016080b855000168800c08005d517da50805c0806fcd0004b880280802eeb05e3388006080005304cbe4807208001af0aca8880540801421005d908002080074b34fd1480c00807dcb016604816008002510e4c6c803007cf2c00242813f4000c0803feb0168b4800cc4a544000208000b3141f70805808018c709af20801201ca34001402d9ec001e0680d8003a08029c30591e4802403d61400420800fd93a888880c8080747b001fb8803a368a24010e07369805a6869a9c009e08107950005b0802e0800a93001b9c805a089a02700006080200803a31012520806c080051500503880420804b430070648028086bec002c3df3f4000a14af18005c0800301080033d004ab10064d4d34800780524b800a216b60c0012080f2a7005370802c0804b3103c538807c08029830856e0800c0800067080007f2d45d9004ac1549c000a0803cbf0034e08038080091d002cb081181c1c4000c6,
  0x800449076364801cc54a2c00120a761000780825349000060803e080a63d003cdc8004080152b082e6c80120801a890015d880020800dd3005d94806003cd8400ca0802ba30044a08012d2e40c001408060ad00823c802a02c2c00060080164500340080402aee80001a0d40540016080202900a3208080219ce0005402876801561bf0d40216021da000846afdd8007808003fb00a528805810a238004203bdcc00120a73d0006e1068ac00c6080477d005398831e8a710c008e13d67000301230f0004a0cc5d40168080204d02d7cc801c04ba8c00480803dc904cc2c802a1402b00018080510b003d808020080008b1214c0803a08591c10001bc8024757dac004e7ab0380006093dcbd0000248072080580301d238801e0800761012654808a080005946cb48802c1f91f002ca7f292c002a0800f070021e8808a,
  0x7b9180048080064d006e28800c0805a9d0008a0801a080290506133480360800af308dd40800c0dc85800640801c8b000c60805a01b924004e080042d01ebd0812808015110326c0807e08000c701f49c801c080003508006230803c500446dccac0094021504029a08617750000a8830001f728015208002d71ef80c8046043e18002c033ce00010080064989058080cc08029ab0006d880323b339c0006080521900b2e8803c08480000121a00b400de08012fd0028a0801c0800137022878801a07e85c001e0800a75002858806a8ac1a4009e075fc8000a08015b5005afc803802071400060803e57004d088054080016708003e501055100a8081ad89000520803a08000c5357c6c80120800f2901f6c8802a7816bc011032ce3400a2219f1002f8080002946f260850a0510fc001a0800dc70067e880900b0408d000008801808500c90000388042188cb4000a0f6c300062,
  0x8032b3000458800a06b7cc00120805ced0079e0800815c2b000280800d13048900801a03d6ac00107d3cdc00800800a990329b480060801d7500b7e080360806475009f64804c08fa7ef000024805a080121d0323888044a8922002b806bb90013c0f23e800060800fe904b21c804e0804453007830803808273970001a0807e1fe2440078080017b014bcc803c08000a7539e7c8034080074502ac3c834a08005d10ab100818608014a101eed4804009e5bc00140800209009d3c802208c8cf500001880240801ad7008c4080480d68300014275588001208015430014cc807843cafc0022080365300e910802a080b381009e948072282fd8029408001afcbcd3080720285540002080098f075a18801c081360700033080440800727019bb880c608079af00194c802a1fcb380094355ce00194652bf80042104204020e055d88003c0edea00206080018d3c944c80a6,
  0x8bd85f000060820a43e9b4011a0801a2101174880323470bc004e08070cf0002088022080d247000804801e1704d80062105ae400100b5ecc003e38835800300818e630000b8804c0800b9340a1c08032031f7c01c00801505036da483ea48fd38000808017630102c8806c080ddab000320807808022f7025b7080300800a93035350800608013070065848036080b8cd000f88801e0800c076e6e84803c08085a5004c848034763d4c008a0892fe10000a88068c3d708006004b448000a0800fd9019e6c807403d8dc006c01b67c015a07d4f0001408399f5000568805e080044336fb048060080759100b94c801e08010930925b0802c025108002a05674400120802e390103a0802808476b30001b0805c9dd878000a04785c00cc08034970051b480381afe6c008a08001bb0086688010130de8003c57a59001dc080010d2cc308847e080026b080096b006ce50062,
  0x101db00016d121dc005002c57c00580809cc100b424807a08000e908007cf0194210130234180001416a4080036080154900103c801008000f1080016108d8f503cc080184d03492c804426422c002e0800a1f01cdd08068031480002257483c0048080018508002f90282fd0032080e3690025d880180800293080032b010059002a031fc4000408001df04e27c801e043c8000243e70d803a223cc4c002a0d68600038080042d004390806602cb64006c08041ab0033d4802e1004d0003808001d30d304080546111680012080014b080060d018f45005a08004550352408012150a0401260432d0005a080898100154481980559b401c26347f800a8080038f00c5a88016080092b028a348012080064100ade880184bb41800429db87c002a080032b01c44080300b09a0001203c9fc005c0209a4018a2e43d0009c01d538002602f3cc0046,
  0x707e7400785ef3d4006e080207700150882bc08025010128d0801e054e1c001e442e180038d0754800a608073570056f48002080115931a4c8831213cd440084080023300a99c80c001cd0c00b40865cb300005c817a60923000169afa04000608fc2b1000018801e6d737c0020080b76d000154800408018c707c6bc80560800c6d01f79880520800871005cdc8030080038f00a62c803008001075b3b6c800c08035710005dc802001c63c001c080002908001bb0635c5008a08004451e9b4080fc080b249000258800c08000b3079e90803c0805d5b00b5c88044080509f01261081ec058e8800d0038748001e2e1f94003c080031d0a8a5c80020812671000100803402d0a800b4080050b3326d08062231f6400a6225ea0007e0800bdd00536480ec091db2100001481544e8004003c0801885005fdc804e0800d2d00531080f229c08400520800509064338823617293c0126,
  0x1aaf8014a0807d5300032c800a0897f00020040f10005a026e1c019e0801529000ee080c4080004f1ce738807203363c003c6dc5e4003c0fcbc40012080044f007b60806208000c10a904c81c008001cd080032901694500d408001b70100cc8070080015d2426f480f0080051b01e414800c196344001a08002c50c695880120800955009f2c8028094917f00000c80ba0809929000240826ca2d5680012080019100e4ec804808216170002ec803c926b3c008a08f51790000588028195b58006608000a30c0b1c80260801bd10403c0810e06e8dc0052152580001807e930000e09247d100001c800a70632000120a2864000e080010112416080ba080041901417c80d20876f09000028822e2cb33c01967e9240018c0800035123e2880122f3e2c0048082235b0000b4808ccb89dc000c22eb3c00100800097080023302b92d00140800fb50020a4804cb2812c0018,
  0x80008308000c71ca0e90032080206300814c800c08002870077b480640800fd10030b4804223c340018808097d30106d081200800883050990802a9e947c000a46fde8008408003d106b700802a0800cc77b921c80240800e1d01c05c803e0825ce10002988030080553d032f7882640806ae70182c0820a02624c0136080134503b1c0803008049ab03e460804e0800c412d111c802010000831e082c8006119648007c318c0000ecc5b9b800be1cdbec002a0804787002f58800804b0b80042080294700275c8004815d540090598fa4000c080010700d88481040801675015cec8024080045507966c81240800f2503786c8120078a8c001e18d170032c0f4b58017e23592c008c3af49c005e094fb3f0000188020084db6f000398801e70879400d005a8c400480803dc10070bc802c0802acd00191c80060ff898001c08004c1446700801a0802ddf0ad26c801e0814fe70030d080cc,
  0x800c893ac8d4801e08015cd18fd30801608000ef03a6d4808a0812ea70002d08084080a35500022880261d356c001c075f0c0002083e33f0000a0808a063b7400100800f6b002d5480240800313026d548012080058101e30080424080b4001e08006ad0084c0803808005fb09ac90823e080042d00749480060817851001428805069bf68000408041ef01fda08068085853b000170803c080148d0b37f88084080f0670041f08342080007f093b448010080ad050002948008080475101001c802a12bb7800408f9838002608006652445d480462458500042289ddc00f2081ee950007a880300196e8007c0cf8d0000ca9e888017608023a7054be48016080d27f000f00832a0803d9d03168c80bc09d31c0006080772d000a88801c03b8b0004408000c5037d98805e08000830cec4c80a408002510135bc8004080161b00ca14807408002ab045b8480520b6490010813d34000742840380028,
  0x800b2901c0a8800a080142f005904803c0833cc100005480021993b8001e082d90500052c8076082276900039080200800053030350802801f440005608070c7007f6c8018080136931fc94801004f07400209d0b6400100827c0500015c800e08009ad0919a8804c3c4f500056b42744011809780c0438084e25100005480069caba80180091f0801b60c7b84001e09244cf000030806e334e6400120800cfb019c308028529c2000d2080478300873c801e04d580000e08062dd01003c80060800281033dd8806408003a1006f9080500800b2d003070801221c394002a080007f02a96880721e859c002e04ec78000c2a2820004e080064d32094c8032771e60004e08000c105fb948042080017b01fa00800a0800293080041b00c69d00322cfa58001e08000b5094b5c802808004070662648062076cb8032a0f43cc01a42105e4036c093cf4000c,
  0x9b920c002e080aea700ade880d208000c159ce14800e6c2f4800585873880014072e00001e500734004c092cf40086cb82a0004e0a8d7c00a8080463d00059c802e08033fd00127880740801de100b9f080e40800e87347108807e0dec1c018408003732f666483a201bf6001aa080e9ef00017480024d23a800283da748002c080095f0358a0808a0242540058090db6d00003c8054639dbc001e49b31800320c19f93000004801e08754c1000188809c080166f0024e080d02e9d40004208030e500d7c480060800095ce3010800c0800e7d00e7a88098529498002e08004b1663b7c804a0800827086188800a080149f00609c802c01b5540018d3ce8c003a02992800aa7190bc07bc3dcb4c00ea192518002e12fb4c003c02b944002c0d3ae4003a08001a3018cd8803008000a308000df08f6890012085192f000054800e,
  0x800d551ea14c80380b7d64000a080148d0045c08012be593c00080803eb9024af48078852c1c0022034668001e0847b8d0003b4803808006d300413c801e080051b09e750807608012bf00a344806e080a187001f78802808066eb0179e88060080021d01477880620349dc019c080076d00582c80ae7e294000f0080003508002690a1ee1001a080b599006c1c8030080089f00655c80060808b91006d408066083db970002bc80ea0802f7d001820805a2fd59c0042080035517af98815602315c02461b63b0002808004eb0109e0801843641000180801a6912ab008044085b60f000118801e0800611005d5c80040825e410007ec8012407d90000261352c00b809339c00420d765800140dbe5000107eab30066c0803277000af8805a082f53100053480380801633002774800a0800685ca6d408012c57e940054281e5c0032080018d0d9550803a20e02c004a022598014a,
  0x479750011a391c3c00660802da100313080c408047b10004c880380800cc7005c9880420eeffc000462e1c400140802605000dcc801e52ead8005408023c503472080040c2ce8004e081173100021c80aa08009f7029e7880284da648000808004d505ffa8805a649a8c003c080694f0004348054c35e1c007e0800abd004988800c080001d08001b70a56e10070029580001a0875e9b0000ec80520801807002e68821e08021e50089a484bc621ddc00109b3c6400a2656af000062013e40048080059f0251ac801e254748003208006b900de9480480bb8fd3000004816e09506800480f93f8008a356654007c1e456c001a080004f035248802e14610c0006c692100018745380004e080038f62a2348038ca79cc002a04d620003407714800e408010250089d0800c080055d04462882942b9830048013eb700036,
  0x8000a308000ef17443d001c080c59f0004ec800e046888001c1b82e0002a084364f000054802c08007271f3edc805e08085a50009a880740803c5b02069082a40ae7c80012080058f003dd48030080116f0c588c829408098b100030c80140809b770002e4803c08050b701a6bc803008af2d90000bc8018080263f03b29480640800cf1084edc805cb2e40c0226080042d006a2081d608066e30031dc800408024b5001404807431184c00220817dc1001b00802a3cb004006206699800040801bf70056a0805a080015b03f1d480ce08006d38218d08040166590000808003010a2d0080480800bfb002050805208001df4330d4805a01f45800c8080016108001a511ca29001808696b9000058801801ef38006a0801a3f18860482306e95dc0100080143b00110484e00800f9500221480260345580016080170916b684800809dbc81000014800a082b1210003488014082135b00019080300e4d300052080113900416480660806fb50031e08038,
  0x1111dc007e0813e31003250806c02b0b800f408047ed000f30820a5dc24c019ad0191800041484a0000e080abaf003bd4801201df600036080575f0063448082080040f01a6708024023118006c038a30003e08016090ce5cc800c0808819000c5c802eafa5e0004203056400180864ef50001ec8020080006b08000ad0303a5004809b8dc001e06f6e0002a087ea6f00004c815a08015c501fc98812c080001d0b2200867e09bbf5900000c802667176800ee051a8c000e9c7540002409cfc75000008800618eabc0022083ea8b0000488002475bbc00ae080012508003cb02e469000608b6d85000014800c2a352c002a081520b000a308028080001f270c008026074e4c005a08001a5080026b08630100521458540006080235903e2b0800c08000590800685065179001a087b33700002c802a0804fbb004970805e0801cb7003b7c802c080329f01bc2c8048132f2c0190091804300003c8020,
  0x4687fc0012021e98001e0367dc000a0800071080009d56de590012ad6c7c00a4080028108002ef019b950042091754b00002880b80443e8007e08314270002948014083a4750002e48046083f2ad000078851808280c700009882ee0334340012080164f004798802801a50800609bd37800d40801a3f002d508046100006519bb9480020802e7f01fe4080700641a000240838e7b0000788012080115919f64480420800edb4d62b08030080f1a50003308006080770301a2a4802a080010f080016700f871000801bfa0005a0e66d40048027b14001c55425c000206c020001208003f109e4c480400802ba50a3f1480060800c117ca310803634cdf400560801381061958810809ed98003a0802dc7000a8c8044080094f0049dc80340b30c4003635d318001e08009a911e2b4817a2a2ec80048c86508011408006c5003750835ccd5a2800163b3214001e08023290010b08002,
  0x1baadc006e08000e320c57880460758040036236670000c0800515039a088048086b245000138800c0800b514819b0804a080cf3b0001e480a005b1c4014c37051402aa081830b000450822e08072fd01bc9c83000800e8701158c802c53bdd4001008024f7011ed480320988a800060803ec3000d64800401e66c0038080ed3d000d24804608008c3003eb8c05008005bf00e2488060080c71b001928801e08006411117dc801c0541ec001a1ff1c000180802903004fd0801e08164390004ac8040092a9c00120807eb90002d0805a0801c4f003354802008049e7019ed4807e1b4340023e0862297000204806e08005cf574a98800603b39c00ae08001df012400813eb7a4bc02ce08001a3012588802c1eeb7000be08005f3012d748060354dec00fe107768002e087cadb00009c800c146ff400aa282a30001e0820b40064080157f19fb54802a08018f5044da8803e,
  0x80025103a4d480cc081179100220c80a601c0c80018080adff007ab88092260a74001c063c6c0032068e780048080b28b0002c880d20802cdb000c34829408004bd224cec8078040f9402a608019b1001b7081e60ac8f4009a081afa7000150802a08077e9000444809620c490001208003cb0d89fc8006067c200018080089b3e36d080560971a400401c3df4000805a244000c0885eb500002c806a080085f3b6a48802487630000060803b7b004bb4802a080065b8e2c6080620824a87000adc801c04983c00248ab58c001a0934213000028801c068130005c080ad5d00c1488258d1e958010c110c70012e080003d08003f1142f1d00400800161668d9c80681403440108080100305b79c81860804b43003ed8807008000ef5b8e58801808004a30046988140080109d006268803c085eea90000e080180800511006610800a08257a700069c80500801ac900f23c801e076280008e,
  0x15a6f8004408005cf00c190801004c6b00074058b880012080061f00799480820e136000143a36b800360800097080010704eddd01a40809ac3002194801212caa006843a9b8800de0800a7500157c80dc08021f500120c8012080035b080040f004e01000c08002cf0153d8802c0803c110004f0801002643000260806faf00b0748096adaed8001008013ff028ba8805407e150003c02e8780036093c105000024802608002652de6008004080ef4d0002e8809610536c0012096b66d000018805c0804f49000b508082080010d0829d4801a057f580028080136d0246a8800e456a84002e0800139017610800e07b4cc005e050e08007202ada4005a081941b00018082284cd61003c608008bd00371481c2080037700b220803241b70c000a82f66800020800b4703ba2c806a1a07f0003c0da508003239ff14004c4c2414002608001250a25f0802a,
  0x8002410b8568800a0803341018f0c801e1cb1f8000e04589c006403c45c001402f69c001608001bb088fe0801ed9722c005c0804bdf006f1c80ee080008b09033081a60802e330011548244081542b0009e48002080026505544881000809007000258800e08068590014cc803a02aca80002080079f50b4d4804c07bb4c000c01da6c000208000d30250f080180fac00000a08e734001e17cdf0005608070390040f480ba080010d016c10815c08002cf00f3388016dc2f6c00300803841002bec801e0823ab3000450802408019db07bfd88074024220003408000e505a468855204188c00500800949008d3480a60f9df800303cd4e8006816b668002e08011a540a064805009aa6c000a083fe800180801efd1685b8801e2dd3ec00961d1b10004408028df035d688082c72fcc002a04e210005c485ca800040800049202950800c,
  0x8030ef006b688046080addb000a2c8006080071f022e60812c0812cf10001c880a803f1980006080152b03fc848140428fbc006a081de79000228804a0817d0d00013480100807bef00af2c80365b057800a4316090000a7184f4004e065b80000e2062f400d801daec02744e0144006e0821d91000890804208020ab001b5c8024080142100ac948022080045d42d620801a5789ec001e1bc0b0008a5b8c74001008007eb00c12c800808052a5000afc80520244f8003208003fd080052700dcf500720197c0001008035c30535e08090080018d023400803608130eb000a5c805a2470e0008c08018c103a14880960788bc0244080399103714c818808886bd0000348010080811d000b7c801e292ae800440800dd5019a6082760815703000de482581cd90c000608007d30da8e8804c080051b032fa0804e0852d0b0000cc80423df44000120800d6961c9ec801e0877b2b000060805c,
  0x8002f9038110802208006fb01a7b48012040998009625be1c000208002dd0096e880582479f8005c5226700070080024155d91080380801f9905b36080a00800239051ae080981f2650002a4669c400040800ddb0b6afc8302080069d0025f082acc69ad8000c0850d910000e0801008000b51707008032080c28f0007e480702959d400bc08030bf065b6c8034085778100011481dc05743400f008011690046c4800c1e431c0016188a0000e40801f7b04e31880481913e8000821c2f800160800a490a382480660e6b20000601cc140030180001f0f2a3c80020800295438730801601aa6c001e08026ad0e5ba8807a0a3b44001002ad140036026148009208030fd00337c80700800281080033701c65d00440802b2707d44c81080800b230185cc806a08043af0016088032080109d09784c803008008bf23534c8040080061f003f54803c08133bd003144826a0800af30017e88008,
  0x5c3aac001808010a501761480160800b1505433080363fa92c0012080d8910006c0802005d8800012080362300d954800608e09a10000108052087ffff00012c801e084d5810000f0801406eb18004e26b59400de02693000400801693001c50819a080115f0708f4822c281b4400d229cac00174080061110ae0884020813ccd0001748006080031d00fa9880ec13e250002aa695a4001c0800c257cae5c800208000612d03e08024c794680016080001f08000b5be2e05000208012bf003788802a0b68040088080037703906c806608090af002b08801a08279b500013c8054080022d02c864802a0800fa10044c8803635bd2c000a116118001a5cc14c004ea3bff80034080139f08f4f0813208006071891ec81040800d6900256c81ea2bc41000c801a18001981e4210004c080015d01ed6880fe2ba46400f4081610b00096c80384731bc002e080470f029328802c,
  0x1d7970005208009ef540f54802c1382e4004c0800abd003294802c080041900548c80060415e8001c08109930009c080240801459002fe8802a053fac002a08009c701f170800c04d5c8000e08083e90061f480400804a57000f848032080127901581880601aa4180070083a98700061880a85741b800b02878e805c40810229000820818a02523c000e13a2700018187c00002a04b14c0010080177b00416480b4080191b001194800e38f90800040800337007e00800c080802101303880120808153000954807846089c003e080002f08004b109797900280800ed10e57b8806c0d2570005ab514e40074080aac90005bc801208005650046d0801e08017e1194d34801008000890ed4bc8042085b22b000030800e085b6d300012480d2080161308b73083160837559000264813228000039895c0c1620800b93036a14800208005fb05dea880d0035ec803a8080419300af988056080019900aba48018,
  0x11b4280048080013901273880140804c9302a91080180800c9d001960800c08007f7036da8801e0812d9d000a64800a080261500070881200803805000b88840a078bbc01546737f4002008085ff00109c804212bfd8005e080010703b55c804208001c108de28800208831f700001c815608030fb037478801c1251f000ba080428300108c802a08036e90004388026080259d04a9148034284b8c00a801cb84002037418c0030160ad400542635fc00280800371012b348012067908001408c04b70000a0800a289524000808004253f6224805408018eb206dbc803a081468d0001e08036080121d009b94800e96bae8004c080224b0ebe0081e81ab15000fc081f7ad00081880ae08079730003c4833020b754027c080089f002b0c80d008029d7004b24806ece4698001023065800060809d6100d50c801205104800240808b210001b08018080002f0c1440800c080161b002058805c,
  0x80f8b7000a4c82260802987003d08803c0800239346c8081500806b9f003ba0820c08001e714b778801004dd18005625a8dc001e147440000c836a38012a08002a500639c8008db12140048019ab400040804cf300345c8042080d5c100313880c60832ad10001448002080125f012368801e080023b11588c8004021204002601a4680084080103f0575008006290c84003406b07c00d80377f400920203a802b60801d9506c0cc808408000df0e9dcc804e203dd8014ca2f710021c08061870003e8804608002c5052044826a08b5a930000188014b2fff0000a080073700a1c480420803635002448800e01bd84002a0cc6c800040800dc9419ac0801a0800eb10b2ad4802a0813649000728800c0803ab70035e0800408000131e89e8808c080b1b90003808010082e609000060800e93932c0010080048113244480a80835cc5000174806c09a86c0116124d9003c4,
  0x1817a403cc59218c001209a39000120800af1b5c1ec801c8d85bc000c0812017000bf4806c02b20c00368fd078000c06624000ea081898b0000cc8098080d95100161c801c7705d4000603763800920801139002c24801208023030058f0800c080011502f5588030870218002250b9bc00960802cad001db8801208086d70043bc87b21129c00016080833500036c801408007ed0261dc80286604d4002008589eb000214806c08001b1009b848010a0575c006e0801693012ed8807005bf68000e0c5d5c002408031db00067c802808006ad7aff1c8012080111500b7908018021d20002a080055d027384809e081199b0021d080121262cc009a080078b03802880a401d090000a0815e3b0007ec800c08005d501712480c00ffbdc00020f07c0001e0814e9d0000c4801e0f4e68004208086210018ec802a08005ad153eb080280804f670074a082ae,
  0x800e1d11d594803c080010d12d44c81ac0805d6500139c809020b1b4001ca1e9140060195bc4002c08026150e8e4c81140df184001004b42c001e084694f0000a880060809c4d000924803608001af0c5d30809c2e91b8023c024da001ae05757c009e6ff428000a0800a631ed50c801e07c9980054080253d0547b0801a0801c1300b734800408011a507944c81583a81f4000408000d361ab44804e08000470b0b808012137c7c002c0801faf01c204801c080031d4393ec821e08030230008b080e469aa780064080003d0af5008032076124006405f0dc003e0809cf1002e888028080341b006918801ec68dfc0012081ad43000ac8800e09152c00780cb90c001e0800cb943a72080cc080024b009bf880c405844000ba08022b70223bc805c0803e23003c5c80fa04c26002ea080478900200c809a08006df00c6d8800210ecf4003a5086e000aa,
  0xcee30004c01dcb8000209b4acf00001c8058080010703a3a4803008003b300cd5c805413f104002608004d54a82b0802a088fda30000d48016080f1fd000bd0801a08008ad00862480221cc1880114080194500f2d0818601feb404dc51e86c00040d37f40006a2cf48004e0846fb10000548102067db800c00801583001b18812067ca28000e080068304b7f480240801ba7015964803a08000ad0241e081620801885009c3c8014080075500cac4804e0763b8001e3b306c0012360b18001091b82800080af2b8001e0800ffd00af1c800c080f21b000e0c8022078270000e08013ed1428ec80d0080069d00567c804402e034018a5fd55801340801b730048d083040809c3500544880c0080033b00ff48800608003f50358a48044081ebe7000374801e0ce438000c08133c7000a00803654df34001e0b6c16300000880b2080030100bea480aa6117e0000a,
  0xade340005e1302e400a2080037100d5c080480588f000d4a57fb80054025ae0000c08002f5026c788138726da802aa0800493017ae4818c08186d900012c805402c91c018c02727c01ee080172716a4d08054080e1fd000518807008a8b800080b1848004608006c51e9444800204cce80018adb6b80024032a5000400801091108cf08054080b73500235880320803ebd000394800c0648d4003c0800059386b84803a0800373011be0802c08008a50dca0880463c77ac008008042f101b79c80300c208c00a608012c10032d0843e080026b0b8f7481b2019d5000cc080ac8b0009088024080061f046490803c07403800540803bc3000e30800a0817ba300033c803c04eedc00020800233013e20803a0808dc500024c802c0471c4004608017f3257fe880b4080001708000bf6d2c6100bc1906b801206f2ff800b40814a4f0002c0819e080be93001f3c802a,
  0x81292f000ebc80a00825c2b000f848236080351d001fd0840c482088005c0245c0002e080357100ad64801a0800209080025700bad100820824bf5000cfc805a080045d0c7c3880620816903000ed4801059085c005462ab1c000808001750098e48082026b38005a080048b032e74804434f754004210d248007e08151bd000d848034c8430c009e08096e500435880040831e6d0001508038d3810000a03c7440003008106430004e080241d33880018081411f0002b88056081186d0021dc803608001f35496d08054341e8800340800d3d00264082160801343034af481c211f3d004700d1630001808002ab00e00080341df17800540811b15001bf080e0080028701cab080720800dc700281c802808005f3002f34801e081370f0000c08030080016f00b9a0802c3db928003602477c0036036cb0001e0a4fbc0042033df000040801b3b018078808a081f84100012c804a,
  0x8006f101cd90800409712b100001880080e10e8001c08002f90063608014080061f03c98882ca092d6070000448010080484700de6c8036080010f08001f7136519009608014e300116480d208005a7027e8880d20801159000ccc81220800d790909e080224ce24c00cc2d5bbc019a03d550000a080f517005f948020080ae4f00bd8c800626a8900108235ba000720808c5d0003948040082bc9d000054801408c0f9100002c804208004eb0a3c108016080433701e21c80620806109001820805e53f66400b067106c01ae687fd8001e1a033403cc112efc0078080011508001af120265000802db24005e0c6918000c080035b60f0c080e0084aa35000380804c0800e1d004458801a05b87400b8080033503072c8008080010d16a5dc80309d414400541f8cec00d008024c5001fec801417638c000608000e908a1588034080067f40d0d0805c03f158004c08043a9002160800222ecdc0030,
  0x800065080013d1686ed0072080881b000bc08048080032b031150802208000fb0114e4802608003f106026080c431306801ee0800a9901c34c81ce0802ccf000560800601e014001208090c1000350801808010c12e00c08064082df790000a8816eafdacc0038080452b000d94801001c94400081649cc00060a8830002801fce0006c197988001a08284e10008bc8100080007106a4ac8006082decb00007880682e56c800780827c790002c880fa080bb6d0002648042080102b18a2908122477674009a742038028e083927700027c80fc046c44013803684c0026080017b019ac8805e029d54001a08012c1341818803604fa6c00720800bdd0551488096080906d000b5c809c3f8ac400540804f670005a481424db278002c0804ac300142080363ab8240048080e3230003d480728ab780007c08000c1046d58803608006f7002a24803e04b520010c081174f00157881ac,
  0x8008330720a0802e1000025c136bc804e1ec1c8000e083d8af0002fc80300de7c400120811db50000f880040800095022980803008004c1080068300726100f20824db70002a4811eb06a000480080000b080042517bb0100720801a2f003564808608044c900f710804c0af728003223089c005a08007bb044ba080180800685232ed08004090f5c5000018800247d8b40024080067f00ad5c80480800d8500f7fc80a808383810000dc806ca9b7dc021c0c8cb6f0000048004080044308005810060e5005088612c00be0803c29002d4880140832bd90002208030080642b00b2c080165d0c540006767718001e08008710241d48006196140001a080038b005d5c8030080061f00446c80660717a0034c08020ab00109880c6080625300045c82ae0801b9d000ca0802208000ef08005a701ce85005a0800239180bb8802402046000481012b0000227e6d4004e1542d0000432c658005ad281fc00120801dc508379080b6,
  0x4b80ac00080805e07028dbc806403f4d4007e1d9040002c08006d904d438828208000b5d4c6b48348238f0c019848fbb400280a3c84f00000c80740811ecd0006948076080009d5e6800807e23c1e4003208000df014020800456b0c800504c4fd80046080fae70006fc805a1a0778000c08a2ec500006080d821fcf00050082e4b30007d080b8080064d01c0e0805008002832167c0802e0800a6109d314802a0800481019ad080060800bcb00168c8036084f32d0001c8802a655074006821eec4002e08005d101d928801e2119ec000ed73440002e080620900ef1c804e31a9880030210b88006e08008e94a14c4821a0825b01000378817c0801697001a6080280801ee3017c7085a60800191094d34809c08000c10466a480087cbaac005408005d1017114806c08051c101fff480280821b810000b4801818f0fc000608046430069f0800e08007e10d28cc804c04086c000e,
  0x8000e308001e70210bd006a080050952bf00803208000953255a48006023bf00054bbe86800221c2534002608000df05b1f880480231080048080404301b8d8800a080029502efbc805401e2ac02162ffeb001c4080061101ef58800a08133330000cc8024ada354005c2ac32c0030211f24003c0896fc00040805d6700f0e4801e1bc4c800a40800cb300167080a608000e500fef48018080037100735c807a0808a190003208094080014b00f378817c19e440006637981c02ce08e48bf000048800e0800fa7001364804c081ae990018e480207db4b4004008007f700ad94800e08101810032f880848e1fc0000c08005a73117e882323d8fe4013401a4bc00de080551b00556080460800101080035b01de7500443d3cdc002808000d363a374801e0800cb9010c80804e680e5c005c023b64006008324df00009480043fa4c4007e08070bb0007688018060ee80012,
  0x6371e8001a1d9944004e0239a800d83d0498002e0826f8f00056480660c6ab0009608013930020dc835a671010014a0801d230232bc80440292e400480802add000dac80042a9ccc000e4fc4800034080003d254298801814452800680800599431f68806a080138b000bac801e0801df900bf5880b008008212bcd98802204b7ec00860830b1d0000988024944a50003009dccd5000010803008017630d5e3083ea0800115080064901c7a500823f6e88008450a030004e06155401380802b690012b480180802fb309a11c801406b32c008e080fc370004b080301df7f0002c0825c91000148803c0800f0b0af7c080480802ec100745080600800f95031d308126082f77f0001e48004080187f004374800c0800a7b43a88c801408001a58e6fac806608015d704e8f0803a083c1b100003c8062077c48001e028a0c008e0800067421f8080a4080119b0010888472432d8c0140,
  0x2f2140038d28d74009c0b8a74003408005ab00599480c6080035521bbc8800c080062b0128a08002080043f00bbc4802e0803d2d00ce4080a20803bad011004801e080044500e7c08008c59d100004080743f001ed8801a080f44b00058c809004ce74001c080202d06b8748020080224b0213d4802e6df38000142e15a80144080694f0006b080d8080038b003f2080340fdf38003c023ac0001208003474c1724802c144dfc000a08031ff00ad108006080119b0062ac8014081a123000514801c26b53c0006248e3800186d9ed80014037f6000245be698006a3bec1401080803217001f4481ac08033eb0011ec80e809ba84019a080398b003e4880941a5bf000d4aad7480082080493d007ca4800608007f702eba8809808016690117c8802e08041090116f48060086233f0000248120022b9c01700804b0700132480309f9ac4000627ab200064,
  0x3dfec000605a5e80026a04ce4001e0848f430001a0804e08005150800a49002bad00300800a1f1976b4808808010250069fc81e8247dfc001c08277f30000b4800e09e5ddf0000108024080082918fe988054080127d004a00803c0e9e1800100829773000618803e080087102b5dc81b4080eacb00171c83620803ec9005a4081500800035080011956cf21007641c58c005408079c002606be400058853710004a080179500108480580801d5d0044ac803250b888008208623b700012c802a04dd30002008000590800595043b110088028140009e7522b4007e081002b0021c88076080bedb00054c802a0bf238003c08445df00009080781105e0004a080032b04505c804c02105400304243ec001e0814083000888800c3cb280000877e210005204f9ec0062039e0800f003ba2800c4080015b080028100ebe1015801c310056a080010110f4fc801013a3640054,
  0x8227dd0011b88020020f180120a8fd28002e08001af01509c800ec222800010020d60000c0818af3001158805408017cb0334e0801a4c2bec000c0801afb00958c804610fc380038080570b003178804647b95c01620e93e8002a0802329000abc80241af43c066008095890001d480b00800b3f00523c8066093f80006659776c000ab2f26000242565a80066080025f080026900c33d003605a06000687f1c300016081a993001644800208522d10000e08046073704000608001df0e20c88104985880001e4f6bc400160679f8007a080101f04783c80700800f470070ec80b008001a30ab11c8072080031d892400814a08f63c00ae32d8b0020a0803209007a6c83400828157000114805a9a9ab8005a0800aed001674801e02db88004802a348003c261d50007e46b414010217613000429b405400cc,
  0x80149f01aa988016080061f0027b480680800de5002f84800c080efb3000d0c80220800101011dc08078080009d08002cf023131005008000473556d0834e08236a70001f482b608614800620803e4102482c80700805a670040a4806008201400200807f3d002a5c80ac0260c400069a75e000680d12f000cc0922d8008252c4dc005001acec00160800209231c4880360d3c7400ea08001fd073f3880060ccce4001a08004a9226a7880482fb018004608001510d04f4805c26a66400a665d2b800780804c1b0017e8804401bd30001808013ff0023e0802e0d57d40036081cd2d000d0881ac08003f166ff80803c0801c7300cc88878a08000c701863c804808086a700f90c80420800185024de08068080013300bd50800c08008cb00a4488058283c38002a0a0c30f00000c800e080008308000c709f8790018a262980084080021d40ee20800a036b34000e23a3d00070080033d004dd0800c,
  0x800e590014fc807e0f935801d40448100010030f30013e080098f0343bc80ba08000a3026b208018080a7c9000150803e080277300272c8058080023b03738c83bc080128f00628c807209f5553000008801613ee64005002980c005e08b816b0000608042080067f0cd9a4801a0800133031e98805a0801b230046dc801631579800f808001f721090880a008005fb00f2588048acd8f8001a4cf0e400ba0f39e0001008000bf75120080300802ba90037e08042082800d000dbc809e06316000b2081cb8b0000b4807a0818b4d000628800c347b30065a417a6c003a0a4b08002a080136d00369c80ded05fa8003c0800d3f00144080122b256400660800c73006cf080200803a51000a90804c0855255000078803008001f3007cc880320e4c5c00240809ebd000c4c80b80800c2f820e5480b008007db47cefc80220800cb904c9f8800c08a0c00048c042f0000808003df80c5a08084,
  0x7743a0001e438ee4003c0810c9f00013c80ae092bacd00001080c404d95800a2085381500003c8120080090500233480aa0b5f3000600b4d90010c08000350800043ca3189006e0802b3d034ab4801c08154ed00164480ae0738d800143879400150080138108fa2082c808032b3013c50801a08024f500617c80700848209000294800208732c500003880103854b8006e094a94900001c802808008ef01ef9c80360d61400014080121d0f25d880420e1b440060080045d06292c80b20802615056670813e08040a3044bec813408016d901c5c4813c08005d513968c82060801a89006b3880be08096e50078e4803e090a9b300001080580800d2d0288608044080707900156880120800b9b0053cc800c080049d039634803c080029501a504806436791400121e4a580090080602f0087d881020800bb70048e480bc0ed04c004603c7b00020080029300a2d080540a53f01000008807e080011b178f04800a08008bf007c3880c2,
  0x84b2930002dc8006019e6000200802db5017ae0800c081cc0d0000e88072025eec001808086b7005b9c801c0800481006c0c801802424c002608024d7000880801002b320003601a55c001ebacf18005a0a62cb500000c80d4aa44c4009c0800d3d048c4c802208000b50800989015661001808010fd06ec70800c0804b4900dbd8802008010c900155880a801fd38007209056c004003ddf401fa0861ebf0001d0818a0969b4009252cd98008203947403b6841a38001c080906d000270806e04fedc000608001f7080033d00a769005e080106900278480120801a0300b56881680804be301ace8804810000a7028f98803c08064090009f0805c080092316a248801208004fd002fb480122bf1b000300a8a90000c1463d80030253af800be08002c500fbdc829a057df800440603a001601300e00030913b000008080006102ef90805e25a16c004a,
  0xb4b74020408017f5000d0480841801b4005401cc6c003c08000b3c66644806c08017c90021748088157074000c08001b102880c80122c13a8001a0801ec10050ec80040805e85009a148024080103d02d624801e082be730004c880080af6e8001003193800680375f800460f5e440320211e74000c082174004c0863de700012c80721edb18008c080031318002084960800b6f039a2c80562ec738003c1f5a700058080084100b820801a025a9c00160800043080005330c001002a1bf1ec0006081485b00012080020955f4d00001480be27bbe0008c080062b00de08802a09ac240028089c4e500006c801255a640001808003470045f080300800e7d368d308014669d58003046f2f8005208026ef05e1c48074080d4ab001e348070993d7400ae0811d7700102080420f209400260800d79004c10836005c69003e4080050b006938802e,
  0x80728f009b70801e11067c0014084a38900013c80ac084428b00021c8030080e4eb001674803c080013d041ae480920469e80004080c7f90005d080240801ec70009188008080063d006a288028c4bb2800120800b9b002ae4806205a6a001180800287016d1080d8080014b055ec0819e0801e17001344861a080062302c6f080340801e2f000d6880081cbf8800180800371006cb880120809995003d0c803a0800577031fb0801408010b1008c7880160bc574005a380c880002081497b000134804208002b37c2e0080664f523c0046080bfdd0033d88020084ae270000888028086898001a0800c9d058f84806c09547400420a202800a603cfb400501e0bcc00180801b7f0405d4802208001612dad58800e080092f03d0e4803a0814e750034f8805c6880a000840803d9100a148800a080035900efdc8042080009708004630378c1010e10d2a4003605b3f801585ea828004008003a1053f58824e,
  0x800095050fb480b29727b0001e0802ae30008dc83bc03fbcc020408005510042a480040258e400240800c2f00a26c807228fb0000ba0786540026022840003408002dd0bd768800e0256b4013c2d4ca4005c02adac00520802fdb0125b8804e08002a50fa914802404e324000235a200001609d6c2d00000c807a59bca000d008047b102c7c0800c0800883023178803c121350000e0814f470022cc800402e0d400aa27dfd80078080977f006488800a0800ab505d45c801a360800009a080072701a6f4800c05172c00f05f211c00e00804ad501ff1c815008007c903b8c484a4080219702fc8c820a81a0e8001c0800295018ae080660800481023a6c806cdb58740050081c8fd00010c804617b710001e08016d900e21480120339f000142d58e800124a2a8400461b4db8006608009f501386c803e081568b0001f08010,
  0x1c025803ee080004f080006d28e2f500140800935003f348036376c580018080240b004738800a0803095026e2c80382a5d94007c0802cff014a248060043b6c0024080052707272c813a1ce820001808136790000d080d25ae00c0016020760001408870170000c8803a077604001e080037100505880420826f8100006c800608005a70b75e8806c08000471ced2080020800577003ebc80821fbdc80084933030001e0801ae31ec89480261047f8009a8e36bc01200803c6b0590dc822e0800e6b6507488062055e8c00102b566c000866508c0012c153e0012a08006a340dbec81aa08069f70114d8802408001615c85f080b608003b301832c8006040e8800ca4b8e4400c0c34824008c0800af1031a2c813211f2280028080040f0459d88018080be5d00031880500803a27004b6880666d33940036080077900713080422a53e4001e08038dd01b910807e,
  0x804e9b00064c806a01a910025a080085d005ec4801c057144004208000f1010920800e08d244005a080063d0ebb50802808002b3146dc081ce080008923c90481041c1ac4003008246a70002a4805e08000e308003b304980100260807aa5005974801208c10270000708004080095900253880320800161080058f00fdc5001c200000508000b34e779500980806f17002b3c8070093447700000c80500801b2f000cd480180212e400160805c89004ce08158083df370003d081a2080080508652c83680800b5d00176c801208011ab00a5f88024080013d080022300bc51001004fb90001208007cd009f8480200b4c3400220216a803262239b4018a081689d0001088020090bc80012080079f04bd64800a0358b0007e08000e508003370213fd0032080486d00a79080600ceb30001e1874140004047844002401b4a4001e0978d80044ac0f60007e0803623000f04801c083034d0001d480385674c4007e0800551011e0081a4,
  0x800cb926ad8c8014197f54008a0800067041960823415a20802b8080026976e32882da080260b01460480020830bb10002f08046068d24001a080123100a510801807906000827f1c4c001421388c003a0801c4f007f808008b7f3b00004043ab8000208b054003a6dc890001e080103f0076bc80020805c7d0003b0801c0801733000c18804e8524ec008008027b90016dc815a01bf480018030a3800a26243b4005a0805e27019500804a9a25ec01960800043080008949c14100129a09bc030808005b30088348118035a6c023007104400120801e6d001c588046020ebc00260935800040080001308001a32e0501003069b8e000500800d0f2e2400804802d7100040080045d84759080140ad57d70000088064080378d004e008032081a16b0000c4805221a3680062081e9df001804804c0814bf300042c80860802ecd03391080040800da3019e488032,
  0x8004c7664638819a048bec02040800a93184dcc803a081168002a0800bc3001eb4800807507c000ab97330003c080116f00109880b0028ef8002408461170000508040080139323f250801801f08000a20800c25001914802a0802acd001a28801468f2c000942385480110062fc8004805f0680030087ae9d000148821439c9600288122790007a0864a1d00009480580b77bc000c08001eb02249480069020b8005c083f8ad0001d080700800419005b5080540c46980066043cec016a2cd9f8005808001150252d88096080019903b93480fc0844b4f000054801a0801f67002720802a0800fd1006a7c8082079158013e0800ed5016f7480141b3f340042180000b4147a0800a09d00e900000c801e080585b00a290800670559400080800d1f0020fc802a080010701aea0800c183b68000608003fb1e89a4805e0807597002280803808016a9003d30809a,
  0x8ebddd00001881201f9548001e0813dc5000444802608006b9009ce081d40d0108001002d198006c0800061036780803e08084e300359c820406fb6c014e069ae000183a413000028007dc00ee08000670aa610800c08059db004128805a051c0c039608017f30021d8805c0800be902e9a08018d8e290001e0803afd015b2c801e080bf7100317880280800067080031d05257900140f5d80003a1c40ac002005ff54006a080477100115880c8080029500b8d880ae033ecc009008021a109ff5c812c03822400722240b00114080045500e1888052080028700756c80361edd2800d80804a8700fbb8800c08061cd0045908002082bac9000a04800a554f2800140577f000cc085d1270000b883fc080037313b560802222e15c00320803be3000da880340714f0001808001675b34a080420821b170005c48006080144d000c308078081db150005a0802a0801f5100e85c802a,
  0x1a334008a08043330018488084080042d04a1c0817008000e95e1060815408000650566b8815c08005151d4c00802c080076111ce888058086b380056080177b08d2bc800408005e77c488c841a080037147b830806c070788002609529c00a64f21200038080082700ea108036117a94004e0800599007718805a5bfcf400c40803bc300516c8108096eafd00000c805c04f2340042080006503322080180800b5116aab08030113ef0006c290888003608611c300004c802e0801b23003b108014080184d000b18809a3f69b40018080c989001fec8066080181d2689c880200800dbd0016d880a80803457010ec8801c0800065031050800608235750006b4802c0801319001ec480840801c1901250c80721ad80000360803b9f00064484140b317400160809bb10006c0801a08363250001cc8004080677900824480120881721000060805655cf7c00223ee530000c8eef78006808009230090088010,
  0x800a75001b188092080059908008bf00275d00365966a800280418080188440368002a08008bd01a3e4806c028c1c00180800c5b03f4dc80b45cc8fc01a4080653f000b9c800a01d298008c6bbab001f803a5a0005e08128cb0001d4801208000ef1baf80800c08141110002b88008ad2168003c0217a000400bca6000060f6e640048081413d000cb4810a06e81005be0ec5fc00540800d13026344801007baec000c08013ed0015cc803608001bb04d388807209368f100000c800c11270400500806ca100233c80160810e1f001ce0803015e640002606379c004821fd7c0016bb2378004e080b9ef0031ec80360322b00044043f1800160d27d400240819d17000924801e0c3f7800540807057014a9080ae0ab69c00660800283058bd88008d6ceb8007e0805323006afc805e1fe360003e041f8c0004,
  0x80003d1c72a480800f6e14000408007bb772cec80b00804bdd0217b480f008001fd106abc826a0d4f90009a01e18c00022d0748009a0800095038ab480560a342530000088090611888002a1e698c000a070ad0005a2460e4004e0800833026820808c2341b800400761580002089abc5000034805808003470155ac801a0800f7f004a2080181f4e90004619fa1c008460fe7c009e09e0e001f208171b9000154818a0827e990000d8823a080121f1bc7ec800e082f879000158801e080195b0162048016080025710ea50800c6c3be80366988374001408043070004dc801e2e800800780c0758002e0808e73003bf48018080c8dd003abc80380c2bfc002e080023b01d8e080260800f0b02642c802e11662800d28f7cfc021c080156708fd8480021c1998002a08024b51107948006055cb800520800bfb0065f4802c080312d00848c8022,
  0x475380050081d13b000088800a0aa9dc001a02bb100034339468011a01caf401da08001377086c081a40801b3b003fa88006083dcb500008480320807d33001e68804c0806629001b30805c08030fd0081b8800c0922a00022080545f0025a4806e08100a5000580801808025d9001150800639b6d400b88e044c000c0807c1b0062048050080136900595c802e0459c0000208011fb189934807005a51c013e080123101476081506060c0033ed396e40042071b40002e0308f4006e5b4258001e220b6400900802b550173bc801e03dd5000f006b29000120800e9b01036480d0083ab7d00030c800c43c3a400200816a890000ac802805c22c000e0b1344700000880a6080025f0112a48018080928300d26c802c1deb2c011a08000b53c3280801c12fcd800d80816589000af881740acad001f8080050308005090039c100620954a40028,
  0x8046810097a08010026e80000808019150037908010038250002c08011451160d8801610a1e400360806dcf0064e080541e61c8000609e701b00000c80600804d0f000ec4815208016bd04ec6880ba5645d403c4081240700015c806808a90670000ac8046080005308003a90659d100380801d63027b8080701da7e0001e4394dc004e0529c8000c0802eb7088b3080720807121000c0c807e081556f0004b0800c33cd0800de16c53c00ea5edd48010419052000c008002871b3aa0801e84574c00280828715000564802c08017c9001dfc806a20dd9800d40807eb90001c0807602439c000e080c8ef001fa8801c080458f005d0080440803c97027178803002a9f8003c0800f250276e080de02be9401fe0802e01019118808a581c7400ac08008ad02045480985096440168080195101c594803a08000d3080012520a829007202f00400300800c7302f784803008039cd00ed6c8036,
  0x80014b022d94800c1b519c002a0800463b4b910804e219a140006080704f009eb880380804e0b000e18801e080103d000dc4802e0801de1000b40800e080688700a27c80120801aa7019d00807603d5cc00360800397104388804e080835100048c835cc0ceec0034080030101cc5c8042bd3648008c081c433000cd08018081b4d90002e0802e08377e700056480300811953000abc8074082a08900010c82800801ab90055bc8008025f6400120881a8008a08001858fdc04802208005cb005130804e39024c001e02fc880036019ecc0068436544000a1d80c8002a182acc00c806a6e40022308520005408005170cd518801408022bd00b7108028080025908002f5005e81007408086d1000e4887a408003b307873080fc089523f000038802e0350c400aa08092030001e88022026a9c0014100b64001c0803eff00ae2481201a6244004a08070ed00ab70801c080259d000e88802c,
  0x80035b18c99c801e0806073003f30803cc2a2e800261c21e400a208001b799f51880b2080026baaeecc821e081dcb100071880602ffe1805be0800455006644801c080008908006cd029fad00140f2d44001608022f700aaa08014080003d09ddc88070084b529000048801208000e90369fc8020080016701b484800c084fa40028020694006c082362d0003e48014052cb4004c0800bf586b8b4800c65dbdc003c0800b1b54351c802a080038f007bf0807a08009594dde44800408000b308005e7014455004a080075108d100813c062a180086076d840024086e6c00a28c5e1003be023f7c0036d241b8002a0ffedc000e2562e8002208000ad080015d016fed000608047fb00f1988086080033d00ec148016080aa39004b30801a080022302d35c804e08002ef055c4081ec08030b9005fc8829408001bb054c40803c081e1490002f880a008760a3000078802ab7db0c001e0861487000138800c0d69e00042,
  0x25b54c003003b4cc0024213ad400240715ec003602d51002540ce3180112707dfc0018913e9c002608016f7002dc880580754f8002408005f30cc3f0804e08003730470ac80060800d210068b880a4026cc0004e080021d0131b4803c0ce02c001ed0291000460bf9dc0020107a14002e08008cb00a368801408000fb26d26080602c422000720804b85001c3c80a6082d763000090801a0802f81002b0c86a608000c508003350147f101469a47a400281027bc000e08051a3007d68801e08011a1012424800c0809cbf00870480100829f110001a4801e2e8b28000e0800dab07395480120dd1c8002e0cc6e400480800a610b71748086062f30003ccbb2c8001e0807cf70120648012087bdc10000f8801208116510006a4804e080044f209368805208021e9079734803009029400024175300040022b300042080161904ef0c8090,
  0x800509003e7c800e080a02100044080281388d0007e08b134000801cef4001608009eb016188805a069d44004e08015911d326885760801b310017348192080dee30064988188672ea80028b59698002c0527e000820806ac00200800e75134444800a0800cfb0143e880320801b73000b2c806c40604c00600805d1700338c80540a86bc00460279a8000e080178d000f448094080092b031b3c802005fbac0006053978000c081cbfd000f5080841dc408002a0afe1403340800a39001c8c812c19e39c00260b577130000088010104da8005405724000620418340156124eb0006a080028d94b44480183800003aff4e4c002080be8b000478800a1f299c002c0800e6b0020ecc04208021d700af48807202a49c017e080036d03c4388008152af8000611618c012a0328f8005c22d75001320800e5d00f2bc8310,
  0x258b0011e84770406420806f2f00603080800803a03051e508004080078b2bc8d88008080103d0019a8801e0801e71047a94800a08101bf000c18803001a29800a20820275000084803e08000f1142f4880820805ea50004bc80ae06fbe8002404c0200008911ad0000a083eb210003cc803e080159b000d40801808000d308001990c9e910006080aa950003ec80fa0806dc10009908026080003d08005d105701500100537cc000e03efc8001e088ccbd000034802a6eb318001c6617400008084490010222952c00a6081aa530002a080441aa2f800600802fd100858884120eb35c02f64ca1c8009a08653a5000024800208005cb008b30803c4daa28002e080005337f794806e0814f1500032080540802a0102bc5881120803c97012dec80c20800f6b466a3080061096e40040087a6cb0001748098080c8390001648012085182f00029080522222c4001e704eb0001a61330c0040,
  0x8c63d700006080960804603005004851c08005110041c48258080044f0116048012080ced7007ff88020415858002401ba60001608011c51056e4800e08000fb01f8f88006b98e4400d608001370f08a0808601c75c00480808f8d00a24480d008003a90290dc805aaa99100038080153d005e40805e080d2e900020480740d596400720b0718f000008801608007e1002d3c80028a19b800100800a850458b88086020714001e08000a708002950685a100b40803b2300eb4886ba080239500392c804c080085d3cd0d4803608021af00a2c080140804f63000a18804e15ba7c0064768ad4001208024d900159080080800eb74a24808004080043f0088f88042080240b001b3c80180800ac16f9d2c8008080068301afa4801c084ca2100033c800265f6a800dc14244000c008000352cacc080061e3d14001e0806e030018788024779df00018087efc100018080020f4a2400720801813000b9880ae0c7fe400f6,
  0x8004691bb76c805606db40001002b3e000120800b99001f148054080427d00c9e48014080245f052cfc816626aa2001a416735801e0174738002a080074f04470c80a2080b8750002408024080045d08ea58805c080d5ef001640802a64631c00186e066c00520805f5700b478801e08002f509888c808c080e65700556480400800e9503453c8080080094f592d0c8024081361300052c800665a010001c1ce618001a08019a301c7cc800408000fb080016f02aa2d01ca05cff802a008029bf07c47883160802d4300051c80600800209080050300bdfd0006d806f000960803cc701086c806e0206a8007e0800f672e09b4801e0800cb9190e10804e08006b900352c8090080766f00f394803c079984003403c3b4000e0a25380052069744005a5a6ea0000c100003db0ab888008081a61d0007588054032ed00010c9ced0000c080015b00e2c8807a081c50d0001e480780817b4f0000c4800a,
  0x813cdf001fc0801cbf1468003e084122d00029c8052080067f0799f8804408020110cd7608096b2ed84000a08074a70028e08006080b9f90018e4802401effc003c02517c001e2aee68004e56580c00200800b2d03a054805a072e18004e03e35400300728bc0004b09e1400241ef29400264f66f000c008001d302d050807c025368006808078590031b88004080124707c860806619d58c033c5c6e5c01b608016ed041eb080c8080026b0cbb60800a103f7400200dab3c0048028a6c022e08026cb004520812a08000972ab7b48116080337f001a20808e080007f08006df0212650068080f791005cb4802208000d3078210800201a23400406cb904004408013ff12f65c80127786c0007c08069170002b881d002b3780022587d24007a088df000640810229000b588014343880004c080062b004c6880ea08006ad16908c8054,
  0x8011d1013578803c0801c4b118dd0808cc5b4c800ee08ec7401da02962800c2047894000c0800f4700cf1c809408047ed00888c808c0a8ab400520813f870014288050080060d00d4a880520801349040e548050080015b030be4835e0808c9f000738801208005030271d48044db3724001c080259700b2748002086b0c3000140806c080919d0023a8800a0a66e8b00000c81920800e5d5de0d080b67823fc004c116754000e0800a75004a5080780c1b200078080006d212c5080285ab3a00116080452b0270748048080e40100713c822808022b702446c8024080028700a564803a3bfe38000c0d3e00004408005bf04bf88806acb205c0018080148d000c2480a408003cb3aeb54804c080051100ddc48090080291104857c800c01c5b4002408000674ac78480141c35f4000a08000fb00ef88800c7878c00044032bb804920243c403b808006790286ec803008029750041dc8002,
  0x850a2400a0176c4c002608125c9003a588058080e17f000bb8802c1f7d80000a1126a4004210d08801c2080031365a75c808c09a58710000148016082980700036080200c65e0003007b38000b2080044f1013dc82a20805b2b00210880640803bc3012db080260471dc003a6d065000d40800eed00128882c808009899fd09880c60887089000024803208007bb01bf38801211de9c003008003c7023f9c80360827cf70002788016c68c040054080025100887480024ea16002640800fa100d478800a080877f00c81c803c08335650003b48038080075501b89c801e080a3db003c20802464e9580154368550009008000830965d0800c0215e80008b57c680004080854f004e6080481d3190002c087509b000038837201cbec000c049064001c0800617059f4c803603cc48001203db5400d208000b53b9c7080483ed24000424df814002a,
  0x2bdebc02ea09200d70000288034080207d000930803e15f5d400400831c9100059480502ae15c0034080babf002094814a08008f5037fc88002081dc6b0001fc8024206b1c0006b8fb400036081f90d0000c480b4141ee400820790080138080035bb84a4880f8080179f0016e88036080153d004a0c8064080094d001efc80020801471001990804e0801feb002144801e8b4798000a1c6f2c001e08007575fab28808c08025e1009350807e3bb06c005208498790002d0817c0337e8035e0800dc90699e480d80dbf6c002c080904f0004b480c608005e70a0bb8802a091771f00002c801e0c3748001e27f7ac008208015cd24dd288050019d08002a070b64006a15261000120b855400360800047080018d2baa01000c1b02e800361f017c01aa08076f1019218803077aa0800a808002f900c46880805e2fc800840800b1100c0d0806408a90a5000078804a,
  0xb0c70032ab35b3c0072420d98028a934cdc00121a2600004c08ae737000018800217276c00d010923c002c080383501876c801c0806d4f01755c806e0890f710000c8801872228800048684a000420800923001a1c803208162070001788022081a7af001344802c080166f179cd4808a11bc78001277dee40036080036d03f428800a080358f00cf9c802a080072741ce50803c08002e728a62880c20c9134013c082bb2b00008482300cf26c012c04cc24004e20f0680060062e48009608040b70035b4813213d138001c070ec0003e080cee7003d6c8046171408000e0800557003c74801808002410b9abc800a0850d230000d8805a0800e71001dac80780a45a400301a21c4006cb24f3402a2080af13005588800c08ebe000820804243006b348060080201d0635c4801ec586e0000c0801c2d003678803808019971547188196,
  0x800a3dd0d38881a60807dbf0001e480c01da064001e080013908003fb019271028648ee140062026a80000a05280c000e08004691448b080060820ed9000434800439249c00060824acd000570807e080aa57000fcc8054057084001e08005bf1362f0800ec2107c00a24d4a10009008004b1142730805e0c495c00e60ef5180064235380009209e3bc019c0804bd90010a481345d065c04b084a27c000a30d128002a220e0c001e814cc8001208003ad1c536c802a080139302f1c0807a08025f90018ac801208390890000c880d262968400de2fbe3800820800a93003e4c801a5a90500028267e4000360802a83000a5c80480803ec5000a2c80a808778db0000fc801a08008f579b7c0802e027a5c00320898e55000100800a080035904a7e4803808075eb0003348016085ff15000150808c03f038003a0800ef9001284803c08042dd00281482ee,
  0x802a2501353480288ca05400a2273648000c09db000042080044539a4c480ae3d0f20000c08005e70a1d4880140803c5b0003e0804e0826b5700005c80bea5a7e8007e0970bc000e0803cdf0017f0800c0b092ef000008808808012b30e4228803e0817ce7000094815c0540ec00542ab0bc0006080b2b700a0a081240800a31003fa8830c08005adc396c080a8080033d016530812c75c2b8004808eec850000188026080017f08001df0a274d00189a5094004e0802821009710801e080762d000d4c80060800427007f28804c0807f39016dd08038327b2000940810567001098821887b2b8007e065d74000a05e998003e77528c00c6056f9000520819c1f00113480c00800fb51b6b948042c9b5f80012080503f0258cc805613077800244bf9b0000480b5a801fa0800cc707bdf480b801bb1c022a088af000280208e0001e093b15500000c8066,
  0x4a4ebc0040080008b08001cd09e81500600814a470006cc800e657d88004008093010004c880b608008dd17893c80cc0801e4f054a648306806af8001e080017f01a69c8022080438d0004c880660ddae40036080050b2c5a70807a0800d850d25b48324268ce4001c080ffa9001cbc809601f0b0000c25105800240ab9f0000c0fa068009c0801d0911d540811a04bbf400e0080b23f004d9c806c08046cf01b94c804207faf0004c70f8a80030073878004e2c23ec0002080030102273882bc0803373003960801408047ed022b98802e080009708000f109c87d005c56ca5c00120807a69001c00803c0808015002ac8800a087c4db000054801a0815c0003a08884cf000054802a08022730028088006080f8350012fc801203a84800d2086181d0001bc8006081b0590004c8803808068c50010b880041900e00114080193300ddb8858401caf0000608000ad039f8c80dc080024101158c8140,
  0x80035b0047ac810e12ca08002a08b14a50000248078080065501f77c807240ef9000141f2aa80036080312700211480660a5830003608035b7000ff4808e0800dab0251e880a4025fa00004ba7068001451ddb00022bd2a9c001208008e908b218829620e33c055230f0b80004080df0003808001af777700803a080002508000e9074e2d001e080024105d87080380800e170088a08034203c58000e084644001c19f38c005a0800ef90ab2d080c0034b90002cd5a7180018209d08005878ef88008c08005172d87a0801e0863df9000064801c2b5744003c081bc7700087c80142cea2c004803dd24001e6a3c4000a20802fe70a091c808a084058006608aaa790000a481960800eb10014708108094260005602656c00160815b29000f78805a083e0c300021c809808014990ab85482500b60640122ade9c00006,
  0x56eef0004e08006230a2e34802403c9e4007835031c05b810000bf0196d480440329740030083bf3900014c808e0801307000bb8800809a6b8000608002f5080041b00641d001e465c50002e0816da70003fc800c082a23b0009b480aa0324e800102da8d800320801e0700f2ec804608000650800101031969009808020510299c8802a05ce3c002a75f46000300862ad10001008070060d200050585c80003c080064707a998801c0dfd10000601ea7400020800d8d704a40802a0383840070c076bc00c8023714001035a9e401f40800053071fd48082082db8d0000f083201685f00460080580d009ab0802a08483bf000174801408004d5003ddc80247f843c0060d0b58c00245b70d400280801bbf015aa480020804969004a3080240837d8f0003c880042e96800038229030001e08031db00949c80044bb81400269792800016,
  0x811339000ef08036063ff40028080006704f2e4803c080340f00ad4c801a0806d310050388018080017508001fd031e89000609a4540076040e6000c0080cd6700066081340801459001f788102073c1c007c05ddbc004299865800086dccb800668c46dc018a08000a345514880d2092baad00000c851e0800a616f0278807294a68c00105b02cc00249ddba400020acda800100e7048008c081545d0004a080400801115001620801208034af00af8c8002084a8ff0000688012083a0d5000064801c0801c27088e0c80420805f3b00eb68801208048ef002a0c80140d3e7400a20800bf55c0d5880300804ded033868805a0ddf2400c408006fb26ddd480fe080bb4f00853080120800067029a04800a08008c3dc336880620849f490000948040083ffbf000054818808028d901bd0c815c09f62c0024080935500586c80c408006a101b6cc80300800b1b31a5d48014080aac5000f2c8006080033d0beda8804c,
  0x46bc400ac0801591000aec8060080125f118d3480084cde7c001e080003b08000a314e941004c0806d5d005ad88032080139f00abd4801208001b102bf6080286f891003e00800095041a708222c3017c007608000d30c3ae080240800d8781de48806052ae6800320527ec00220807ce5003c3080560ee78c00b4080090533b06c8090866c3c000a0273d8003c05d270005408089d10005b880eab2d15400120800e3504605080621c67bc001696cc6000200803cbf00196080d808020b90007f08046081a8ff00054c80144c7cd40066038f90030c0903bd9000028801c0877807000060805608000fbd1e25c8028081d12b0002c4800608000d308003b9018c1900300803bcb000a38801e17165402dc0800f67029ff4837a96e8d000640800ffb42f3d8804a08044ad004e04801008008690c374480260800bb9046c78801893c068000a1fc20c013808012cd023ebc801467ad5c001e,
  0x81f9bd0006ec8166080080567df10801a080b7c1007ff4801ea7b10000240478e8003a02a2f4011608004bd5b6dc8801208005e7176324806a031f20001e2fc07c003608c4db90000188056080116f0022348004108a44000c398b2c001801e6e4005008251c005e68232002662312b4004208167cf001370809c081ab2d00041880be0800067045294800608000e93e4f90805a08004b10d481480d40a64bc005208584ff0000308224ca6ca80030362888003a0802e93011c7c8084d2adac006e08017e905dc5080b2321e0400480801aad00576c805008008e9017a5c80660263b0006416ff680024080606b0073e0800ec85dbc001e3e68d800a8080f5b100011880f0025288007c0c16e001a00803509000aa081e4094ba800320559540076080030503f918805a03d164006c080015b21d20c803c083053b00012c8110,
  0x2db3400ce0fd1f00006145e440012080585b00e78080100e52600020080013954952080d20802573001cac80e808000d308005cb016345002408071630019a4800e08006c5004b98801e0801bc50216648006080009d9bc6008022080082900cc0c803e085310d000340800a08005e7a007dc801a0803055075788803408008bd914850800c0835380008081e3a9000628802806a488016e48b6ac00360800359585e10801e08014b100759c80120843f003360800fb5001aac8192041b2001e0080dc9f007e608150100002908b3808020082734f000940803c04ee68001c08015cd14e470800e1079d40090519b8c00480800191067b4c805e07e6d800cc04b9f0004a07ad5c003065b2c400ea0801f75000b38801e050d04005a080be090017a880125cbf04000aa21f8000562daedc000408005ad08008bf002dfd0020333734001808021f5006c748046080033501155084ca,
  0x8000e901fa1c801208032f90040b081042936c8003a032f1c005a0800241080049d0098a1002408051c1020e088042a703dc00262625e8003c048430005293d794006608002bd014520800840b050002a0802d89028a9c810208b902100002880a80dec2800c4080017f08004ff00c1e101ac0802f7d0005a8812c08dd46700001081c809172000720fda2402920800043190848801408004b15991108054704dc800042c3e80000e08002a1080038b00c82d0042091f3ed000020802808087c500033080ae14736c005a0818dcf000180800808002c55e7bd080160807d1d015aec801a8b1810008e080135d01c7dc802a08031f7000ae080247283b8000c040ec0000803bbd000163212ac004e08023a70227588042080019108001b700a2fd00c6021348010208000e330690c82840805f5d00569c811e08001c1015f90801e0815c410003fc82fc0800a6307332480903e49440054101a340064,
  0x8000b5080015131ff8100900801d411c2660804474e02800041c473000360803d73024e94801a13c210013cd7b7e800e603947c003a37e468000c0a7ee000c608003a902c34c801e8f8758004a2f2f1c0042080050b0035808018043390000a08013ff0688d4802a0803ba703ade8807e7f6674004a894758001c08007450181208008085f7000e815dbc00024080033b02d0d8803c08004e101578081d649bc34032e1b05280048182e680038081cde7001b5880283e6598004e0b0574006057d164009218a5380018c72728000a08011c500216c80f808001af008bfc808a0801dd70722e0806408030a30146b8804e0800aa90c38c480320800b3f51f80880340885900018293d00005002ac20007c080dac3000b28800c2271300032d38b1401fe0801ca3061670801207999c032e1aecb0001e,
  0x4554c001e08015d706bc88800c08023bf014c70800c4513c8004208016330148d480084f3f6400160800029080003b29a4c900bc0805a7f000400800a1bf05400a2080316d004d58831408001b7008f80801e19ff0c03d608021a106d6c880b608a8bef0000d480a608161b3000720809c0800dff00a5188078080020b01e228803c08000d3038ac080124259f4002611db9000120fe3b400160800d3d0034808002080363507807480240802479006434803c080649f003b2c801e0800833001d808010137ca0001e080416500f24c80140801c13001f3480820802b3d003ee8802602c684004810f87c008a0418a80024217f400042103ab4007e1c8f4001e002828002dc0be0e8003c080024b02fe10802807c200004e080696500783c80300214a4002a080b3930002d0804401e718002e3cf894003066b9dc003e080170901add080102717d000a8,
  0x36750001e0800265026a3c80062b0a8800900800305017bf8802a0802b6d06327c8302080077301c07080d2080a033003dcc80dc080118d0d7334800887f3640088080002f07b99c806008526af00003c814408003df101a3c80442122340010191afc003c080042d713a84801a08003c70045988054082941f000170805208005cf07bf84826641dce00006080008305e9ac80220801a3f00cab080a408095e90025e8804c0f2190000808afcd90000208058080050b038c70802a01a46c001e0800751058ce0800602046c00060801b3b00493880e6080241900309481442b0ae401bcd1191c006c080035901b79c82fa08008290022d0802e083856900018c80200800a396198c480d208000491238b0805e06ee14010208007cf02019080240dd4a80006060d5c0090029bec001e0447c0000eb5f99400600811cc5000314802808122b300270c801e0800503a47d0880a45e0c300076,
  0x80bdbb001c388036080062b03a80c800623e1d00026224dd4008206dd40005a08024b500096c812208538f1000088804e15eec4003a081ff0100019880240801f1b00567080120eacb4024c081490f0001a483b65370c80036c4bca400220804807006fa880420a717ab00000c801403746c00a0342b3400aa9e0b4800580e7a0800a80800f251024088002a95f6400d2051af0001caf0de8000c195420001e080010d08001fd01439500503b927c00de0ad68870000088054a1f7e0002e080ded70003cc80a808008cb003c6c800803a804000a043170005008044ab00055081260804d41007acc80f60b1b98020a0800f4d3ab20c803c08000591047ec80300800dc735de3c80ea0800a21001b9880cc13e3a0006004f8200022080359901965c803608002c5357390802a08150c100042c8026080386f006bf0803a03186c008a8004d8003c,
  0x2936f4035608203e70015e8836cb686000018080f94f0013d08016d460ac000208001d300b060800a080033d28fb3c800c080364d00953480060823b49000078803c051270006608006a1118434801208000290b7c0080180800fa1004c50800e039bb400e208003d101ee7080540803775003738800275623c002a081306d001570800609e07400240800eef0189dc800408a8ca30000cc802a080070901fa40801e080667d0059c4805c0801a7d000b44802a1a8e8800a008004810090488114080026b023730803c08016750115f8807a0cd377d00000481c80800d8d0087448582aecfd0000608020a1001954801c0800445005634805a08000df60b3e8800636a8840072070cf8003c080296f016890803c1481e800bc1d2cc0002a7b9734002e080003b08001a51fb6f1005005003000600801aab06fc50800641e54c00c608002f50800301010a99001e0813919000374804602cbb00006080c767000174801e,
  0x803dc10073ac80520800ae5001a288050080038f081ec8803a2635ec00780803037012864801e0a780800020816e410000c480100800337005c1c800c080014b398bd48030080058f01b9cc801208054110014e8802a07ae2c002c08000d302e1248030080d99f0037f480fa01c78800f20801d4b17f1bc809410b7bc0150835944013829d18c03240800a57005ea482a80867037000124804c08001f7080048b015505002a081016b0031f8801e04173c0030080d97900030c8014080364f00116c802a0800035080076106f081001c0800281007878801408125b9001360802a2a584c002e080016708003a9045871007a080be6f008174804e0807f6300332080220aca86b00000c801a0801b31049d78803c0503b00034080a03900034881a40814f45001a408054080051557c7f880eadbb664000ec2b018002a0b14e4003a0804d9b00066080149ee89800300800a6704cdd8805a0805e1b00044c81a208012b90586e0802008013190e38a0814e,
  0x2e3f68001e08093970005ac809608047e1001c80802c08002cf0800679006549004c45d7700090041310005a0a2839700000c803c0dc0ec0036080c7bd001f988026cd0ab4000a39cd08001e0804b0b0003848080081c693000674808edb8760000cb8ace80096080042d982e54802006c154001008000b5c5cc7c803c826eb40032c0a7600034081412f00178880500e6788044208012d10150b48026080032b02ed38801808ac98000408004a9047490809203ed5c004c01d84400140b19f4000a08061ff0003488036541194000691faa000300240c0009201a38c0060080083f0289248052b668f800060801da50007ec8054479ebc00c60801c7302cf8883aa082b2d100037c80ae08011a70078388402080692f0108148064086094006e0803c97000560801e5dbf8c007c9cce3400a2091d9910000188014166a000012,
  0x8008db0176b88060058e48003c0801e950043e08038123bf000a6080079f05fdfc8020080074f07c0ac801c084ee0f00021c805a08000ef02fe68805c0803e7700e44080a808f9aa9000050801c080091d003a38812e3e491403040800ffb09c7ec8056196a38005208006b919349480c60800373042258800ecfa7bc00783389b4002a0dea78001c080391d063d208008080374907d410802824d38001c4cd1a880172080089f0042fc81020801a69087e108110cd2010005a11362400781d2a3c00a2036ea8000a08005933338348018080003d080023903f8ad00c80f29d4002208012b50021f0807a0800b6f001bc482ee08022a3000f20801809688530000108034027ee8003c081309900159080360e02d400360807d1b0177a8801e090444008c08000ef8ca52c8204080080f04c85c80360801e49002ed080340891ff7000078800e0800a97252884801c02c91c00560719180010,
  0x531540024118b2400420804285000690806c0800b7b002fb8800e0351640034080042d0095dc802691ff4800641deb00004e0aaf64007809072c00120804bd90076b0802a080729b0013ec802c6f7a1400360b2e67f000008806408bc8ed000030802c5fe618010650fe44003038c8d400080804c21002d14801e08025010006e0803adac8a40060089cc7300008480e47a30f40050080028304b3a4809477291400180804e1700a8248086035d20000402350800f00800419010f3884e008012bf0056b8800e0801297004144805e10e8a0016a2a8f3c002808316c00320800bfb3e3348808e019aac003256c878001208008290b7c64800c01986400c0b04544001208006cd0026c88070080e08f000c188224092c68f00001080240837f210000988052141cfc003e0802ac5025a9880160800c07003204800e080004908001cd2898e10004,
  0x80028304c51881b808092710005c88040080db55000198803c08242b900009080083fb120000a055b84001208ed280014183940005884b790000e05158400700800c4156af9c80380807db70014148094080048b00f1d48042b79528001235838c00381212ac002e080092b0bd22880f00802e5b00577882600801a05020608801e080040900628c801c080d3150004ec804a0e55e003ba146a94003c081d9510000ac80e2a8b430015e0800cb5001abc800424f6fc002035fa34000c08028610042ec80be083a303000138801e0f888c00600804bad0012cc805a08005270041b8804809da58000e51c3140006907630005a080025f05f744804008001bb9ad1cc809c08006f741148c805a939f90000e080035b04f4e4802207b5100068054ca0000a08003e5003e04803e08074b1003ef084740803707011c68841aa2f0dc0006acacd80076,
  0x80006d0648c080843993a800020801025092a94807608122530000d8801e080078d06687c8044083e81500035c800a0800ab50c3a50802a0523740080042cd40082081ce65000528831808000f1025728838a0207540054542b740006080015b0ef46080500876807000080805a4594f40034351894001ed7f3e800260ae0f400360800a610023308006026dec002e08001750268c88092150ff400e8025bb400981ea3f40018087ac400220800133044b5080243f16f8002c10dff00058080009d0535208054079ed800540be1d0000e08093a7000c4c82820805a170002f08018543b800084879b78006605ff9c02220801c0900d1988240109088002452b8e0000a02646c004e0800823705330803c08008536018d8800c0212a0000c435108009e060374002808005930231cc80a2323a780030,
  0x8003298476c082500800e170be4a0804a0802273035aec80040288e4000808d94ab0000148040084ff13000234808a3fa9200026828e440072c5e330002e082993b0006cc80787955f4001e0896e2d000078800c0876b95000150801e08432ef0001d4802a080013303ae0081163d56a4004c4eeb2c001808039a700087c8002025838003aac9e9c007408037f700466c80400a7b8df00000c80020802717001d988004080017f0419a080386c6170003c08009ef0cd64880b40800443006f5083a008001250db69081a61d2444003a064bf00030080392901617080148b74280036091d54006408000b508001070bbd950006082ab530002588008142f78004c0800283006d208042100003590a16480f219de4800a80914d45000028806408012d10010e0803e116b0c006c08000a3080028d033825010243434800040800641031c8080300800dd5002b20800e74b69c007c080f27700078c8066,
  0x800119294e9c82440810d9b002ea480c6081b49700130880540800c410f6420807e14d3b40014140ad400060874e8d0001308058080f9b9001ec0804e8cd78c000e08002e707689880a8025a48004608001b108001f30b42f5008cb63c84004c091074000c080090706741c8030bf274c00380800dab00259c803c1e089c009a08007d305cda88002cc5c2c003a0329d0001e0800b99016974800e08024af0006e8801e518f8c021008006df00de94807cbd587404880800617b91224801e03809800f008003fd130058804c080f7bb000f00809808003d71660f0804c21c7c800560c6ba0d000004801c08101ab00032480120803a310179d0804e080006b08000a332fafd014c23062c00a205ebb8001c10000250ceb80801e08005d100aa64800c1b6aec006e09cf500012019e74006c08283df000184806408004d51664048020080416500152c81ae3d1670030e01d674014a,
  0x298330001808002bd0197e0802e0800b2309b7e4804a080ff7f0006d080c40f09d8006229e60c001608025730cbef88186083ea9500021c817c2780bc00fa0800035080013d0eda8100ea0805b2500107481ac068a1c00be08000ad0b81e8802a08039bf0199d481dc08526e700008c80120f98c80024086ae0001c080326f006ca88048080032b00d7e8801e08018c104dd24803208005f300f1a8801e0812dd30012a4800632f2300052080fa3f00501c8042066708007808017f50351a880500803f8b006e48802808000b305a1c880960805fb300273c83920800293abdd6882d6080082303ca84800608069d30004a08132437bb4005815894c0020026534005808001c1019a7c800e080010d02e280800608003fd0b56ac805ebbd29800e40348f00012294aa4003c0f834c000c08001cf014f64803c01b42c003208000ef14e420803408001b7013758801a0851ce9000124809a08034a5002250849a,
  0x1dd100442080448f001a948036a240200006084f07b0000e4801e1ecf18003061efd8002a0893fb3000024800804db54004c08000e50a5144806e08b0a83000020803cd35a48004208023e300a114800a08b4d0000608084af0004748002ca13c001480805585007350804450bef8002408083a7000220806a08011ef021804803c08020a1001a04800818fafc0016025d28001e0800829d787dc800c4a6fac012829ad34001815cde4001c08203b3000ce4803001995c00500809ba10017a480821d53c8015e07b3140226080555b002340804a0802ce300223480dc0bc6dc00b008008272cd704803406714c00a822e84c0050080031d09dd0c801808127fd0012c480883428dc00ae08006a332fd60812c089349300001880aa06bc440006080c6cd001288802a080118100193c801e0449f8007014b3f800240597f00110,
  0x3000003db78c8802010aeb800961268b404ae0801709006e10804408155d70000c8802220000132c03f4802408000c111d8ac80261b1190000a071eec003e0266600118080015d021930c02a12414c00203e48140078080019105c014811408e06c00160801c27002e088060100002f08000430a6489004acb88ac000a01bdb000260803c1701fb4480461406b800841085d0001405483800662fa44c00c4080a2290001a481bc8f26bc048e5b6e4000480800fe90026b08010b7bc70002402db5800f608014cb03bed4817003416c0024080de610003ec805a01d30000040801d71004cc8802008202c10000c8805a080029300dd2c807802c52400360803ec5000f388018082888b00030880241fe1f000222d4d04001a7141a8000a08004cf027054802408fdcc008a08006fd03e2088078114198013a0801fb506235c820a,
  0x6e2740084627aa401e80801093020f8c8010081eb5f00020483f808068ed008b0c80be080031d009e28813a3bcefc009a0801e1701bb10801a087734001e0800cb303b7a0800a080090708c28c801e0800727079cb080680800bcf04af0080840801aa70211b88040599bf80014306350004008017630820b08024bf9c880048080047f020f5880f8020c08001605006400e628fc30001e616b4c002a08003b3db5a80801e6a228400c0779c2c00e2080245f02940084c44512580016085853d00024c804802694c003c0941fcd00002480262ed69801c2080161b0e85ec807e2160c800dc080011b08002ef015fc1000c08002f526482880484f4fb8002002f5e8002817263800500302680004080078d0053a08036080433700174c81100806a7500046c80ae0802bfd0005d8806a14fcf40014273e74001e8d04c000722ab5b40202,
  0x67974c005008069470074cc803608b468900003884381f1168001208332330003ec8012080008908003730913c100ee08166a30005c4800e09c358006c2fbbb0000a0842abb00003c8018083544001e7b9b100038080015d00af00802808022e1069e10800cb05db80014080f4990002f0802e080059300caec80240800a3d02ef1483e6080008b080009d390401001075d9e000740804cf1000718801c0800ce50129c0802408004d517f058858e080112d014c1c803008003290048248048080009513b0b4803002085c004a0836139000238803c0800db70c9d008006177bec0016021408000e842854004e08001a30e7cb0807608031910684fc8008080006b0d19548096085a74f0000e8803c0800c731f8230802a08c418700008c80722c5e3800460792cc0036080236b000fc080961a8e240002d2aeb000ae455f1400180800c11003d94802a0800427008e30801e08000ad2d88f480820803a87000a50802a,
  0x8007ed3da5988032082076b001024802408066b50037f480a0130404005408de340044166e1c000a080ba6500043880960800649004bb481a4675264008c03b7a4019809fc74000a0800a7f0026b88042080060d12d2e480080800125080017b00d185004c08042d30294cc804a080fa25000818802a08028db014a34807c08353e30000e48140041c8c00ca0800f0d29a018804a06a2bc014e0801f1b046a58837402d3b00088580b00001e080015b00a83c8048080044f309e7c805a08079b100078080485c187000260807877001edc803402fdcc008a08001cd36c5b88102084e4c0072315b40001408018c7007048801c094f2000780800eed08c190800854626000040821fa1000a98805c08640e7000220801808a2b0000608005cf0289dc8036081f4ad001178801e972ae40016080001127a830809843bd6002ec088499b00007881860899b950000b4802c44317c0010,
  0xae254037c080a39f0001d4815e081627d000328801e080327503d7cc802a0800925012e488004084274b0000c0807a080492b0003ac804e7c90d0000608236e10000ac8010168384006c17682c0072082c039000b58801a080cd090050bc8078622eac001608006230062e8809e02674400e208391c30000d88042280f8c0044080028703643c800c080079f00512c804e8c5298000a08001011532dc80ec03fdb4003a10c338001e09254400504bbb9c01ba0800a630031c8836008005990098b882ae8fe114005808020ef045324801205e7b8000e1260340006084a9e7000050801e0802b1303e6d48084080ce510009dc809c08003d1008dbc80ca058f2000a843acd0000e1d547400421feb30005a0bf940f000004801808002656ae214800a081b22700013880200beef8003a080102101b1a480b40806b750150e4809c3916d4003e0804d2700db888430,
  0x80022d04e498800675a85402be0756c001020800f4f009c6c801428383400723124d000102741d000ba080689901b84c8038d413f40096080078d02f08081307a57a003de0802e7f01347c80080562e4001e0802e010488d880420800de707361c809a0804bcb000420802008170e1001ee08012185b7c002ed7f5e0003808004a300431080121cf2ec006008054eb003434801e0819ba3000770801e080236304dcbc80360d33e800880803bb700ec5880140800b150f7e10801630b844019808013c3005bec800208015bb0138d0802a084fce10001dc803c280d14000a080156b002610803e3313f4004c08023dd069ce4804403f07c004808007d30135c4803099e01400060394880022080a3b700d6bc804a77c380008408002bd007b0880be080ce65005f3480303dd5d40030087f0eb00003c8026080ad5d002fb080b808001c90e23808096080374f000dec8224,
  0x803055003d30802422ac18009a08049450004bc80088cbdfc00123d0f40003a47ccac001a163cb8006a086794f00003c80086e0684000a0445e0002a080072700dfd4805428c8e40062c7dea000120845a070001f4800a01dda800026f2e2400340899b7100005480060800de7001b30800808000ad08000c7030d61006602c63c003001b66401186a793400663d9cf801a6080308500088c8174058e5c016c0275dc00200634ac010caeddac005c0803feb00042484320801f0d00b19880361265bc001802f92400286399fc001e026cd0001e3869dc000c080419300246c80f050f0040012080f79f0047e880300801237006f18800808141a30000b8800c080008b019e10805e0800b0317148c801208020c30440d0805a0beeb40032080041b09c4e880a80804e2b010c48800a08005650304bc800c0804177004f5c805a,
  0x80041b021700804608ac3c0476abbc98001e05b2a4007008001df0347dc804208005d5154fc880080620f8002808002650653288018070428009c0473a00002b9b5a40018080795d002c848072349e0800240583c0002e084cbd90001a4800208002b33d4ce0800a0802e1f00d8fc806002c9c401760801bbf021aa084ce3a08c4014208011ab01a5808006082999900012c804a08012310620e080040800cc739fca8803608006f1005874805c20b34c005808bb84000c0808ebd0037a4802c0800eb101480480420805fc5006610802408aae800340803a2b015d20806e1ae9e4001208004e19cb9e080ac081b15500010880300817fd1000168803608065e3015e4c802c02719c0052308f40003240ca540048bace74000c02017c00c608009ad6dc898804c081556b00033080380800eef086860807c023da805b80801d8901093883983d88d8000c,
  0x8023b1005cac800eb7c388007097a6e8000608001f72aabfc803005f994005407f0a400062537e800200e6078005214d984009e2d1bf8034225633401f2080015b070db080fc0a6fe8006a08315c70000b48008080011906594480a64bc4980008094e28001c080001708000e343bc01404a080d48d000ed480a625602000f00801b251d574080122bec54001a30e308005a0827e270000d480be080042d0ae16880420800773691be48062081cc51000310800a7be6f40042069fd8003c08005032a25e0803c08079ab002028800e086038b000134804608007c92b4040802a7e6fe4002c11b4140004086f75b000024800c084a3ff00003c801e058458000e080073701d99c801c923d3c015c0e3814032059dcec00041293e400d802637c003c030d2c009e080064d008d8080483fd8b000160e7cb40062,
  0x80895100075880e801c57800022a070c001073934400bc2ae0bc00dc08015b51e372c801838748c006008011fb01559480020801981000d70801c0a0f0800420800e75049e5480788e545c01700806053000c4c81720812a000ce03db4c0010031b0c007e0803091004b78800e1721740010026cdc00800812d5100168480c00800f0d05bd7480820804f7b0117d882120800e8700e164800a0807211002490802c8ab0a800460853d400620825513000428801c08013bb06cb1080c84edb8002520875af70000ac80cc0800fd90aa504806ac3369000243108a8004e02b7f40084080038b007d648096261d08005c088be0001078198000140802e5b03abc8800641c4bc00be0800065080031d064ad1005a01989c001e39912000ba08d230100003c80620850df1000328820a080017505bb94819c080101f01767c801e080229f0244208006,
  0x800d13017ab4803002583c003211102000049816a8008ab4a8b400980800a3d022624805e38c62800360800be1001f5c8006133ce000ae0802a6500ecac80240803a31006d8c80c8080129707d414828608005d5870120801e03e16c00500806113011af4801c08009c700e4b48062080015b08001c1069119002a0814057000284805a08004c711cf008028080528100039080a8080cd310032a080b402aa0800481cbdc8014c0ef2d00006080448f002bfc80580b9bec002a0801381199ec0805c0803745000788801008397db000048809801d58800340825a2d000150804208020b10169d480140802b3d0036ac804808242e900049c802a0886e8700004081141cbb0803600d5f8800760806cb300b52c8012542718001a08072e3000b14815cc2feb40010080ac9300018c80783a25340036086b63b000060807a0802531000f1c811e080635f0059108090529ad0001a0801c4b0026d4805a,
  0x1c17340006080319f015a40801c06bf28005c0aa410009408001251aa0788002055a8c009a080004718e130815c0800de5001848834e04f104001808002a100dbb480020800511005d88800602362c0078203e240046054f6000140800a990386a88030651fe80036171d8400060d81600042081de2100082c80120894d530000b880fc0803be100074080dc080122b14e0c8806e7da43c022608004553044a0801824d3b002781cafc0000a1f2ad4000e614f30004603b124002c08003e5d2d564805e080299b0190b080242907a800320c12a6f000004805208002b33ef3a08020080004f033e60806c0802a5f005bb8803c080003b08000ef08edf1000a08000ad0dfdf4804e0801f0d000c60800e217c24000c8cc984006a5575f800ae080abfb0070a480aa0d73f8006013a6c802160b91f0100000482a6561610003a083c76300003c800c,
  0x269050039c02d78800160802c8700558c80080801d39005114806408001b1b98bb48038082426f000364800a0808095009e1080126df82400625e26f80004080358f004500801402480800100807051001c98801e1b4eb4002c05a12400240803eff0058fc807608497ef000030802a064b54001803420c000e064090004008001a3017af08006080033b03ab0c81860f55980066080016704b5dc808002448403de080023900c7d080ca08003b914f94c800e023180000a080078b0238a480ae0800107453db080247d5f38001408000950399a081da081fd2700009480520800b2d74b2d880c008003d764540881040800bcb0263c0806a541be4002c23702c002a0805bf30005c080240804e53017bd8800a0800125080024b04059d00260806f1f0002188028080060711ae28803601b924002408000b5017f7c804a668c00009408012fd00250881fe3e0b5c020a04b198003e,
  0x801c8d01d6f48014080161907ae9480880817c5d0001bc80149e1724002808b524f00002480320800cb33ffaf080cc23609800a602b6bc003c16d19c0114080007f080033701f6bd006608000e3020a60801e0800493080078d004cd500ba8a1cb006ea14163c001e1ab0e0002008007c905a0a0801e7c6334003c100003565ca5c80541d2ae400d80802ba30009ec807212f05000180293c0000419c398004e01f4dc00203be4ec004e08021a1001540800a081eac70000b4807aa91a88001e0f09bc000a0802e9d00199880020570ec001e080015b03f6288010054678000c08027af0a5630801a0806d2b001ab4801803233c0012085c1cb000028801e080144d0c41e4800a080c7d50037c8803c082cda10001e080180809f770003f08014080052900b218809020f8a8004008003d108d7088014077f80019635fea401ee0873b0500003881ce0801541003e3c8096,
  0x801237072840800e28bde400ca6911d0002607316c0018090508f00002c806a08544df0000c0814c08087f7000f2880720467cc00300800c830018bc803420799c000e08276830001a0801608000715f57948050143b24027a051de00074730e38003a084411100009c80e0081e76300013c802a0adf90009408006d947dca88116080040f01aaa481f89012d400a815f254004608002c510b2708006395d24004808aac8700003c8036a263a800f815d778001c9dc1a0001e08111e5004c2c80ea0a1a3000cc0800a7b963198803e032a8c004809562c00e20805e39002c58800201ac840034099aa4001e0801b910527408042080026b064df4803e0801b41002440808e4db28400f208a2dd3000040815a03a50c008c080a7d700463c802a408ce0010239dc9401b0085f2bb0000bc8012080079f008ae88126080023b05ef548004,
  0x2f2734006208058bd009b988096782c44012a589a5800c6080d415000bdc8258080040f05c73c818c0970fa100002480143446a400540800dcd0023ec80280ce9f400020803c6b00497080280209400084080f86f000cd880b002d42800dc080f6350013e0800e197b54001208000490bbb20808e0800eef005964807eae39a8002c080007f080013d02083100488097e001ea3945b400aa02c758009c084080007808009590e6a5081180800115185a608306c45b4c001408005fb005044803a08033fd0333188078080045d15b2c880300800c0b138fa88030706f08000e27420400483f737c00760800443945a508044521f48001c08004eb902f10802c08019db00cb18800618d8c40016080102b009ba0800e1d35c4001c115ee4017a08019fd01321882a60800ffd23a69c8186028380002c05bcd8001e1a72d4000c0801a2300aacc800a,
  0x53c280048080062b00b0588030085a5650002588014080275f02f620803a0a3a4c000604b8a00032080c575002d94800a1e3dc8000e78356c00660800043080035f0d520100342c0ef8003e0804f07003554801203ec18001608000e993f444814a337e780036080edd7005ea4804a081d4e900137880880800641088d58815e232e4c0042038678004236be9c000c7de48c0010080351d0039cc80b608007570076c0801e080067f00256c8016083de61000048809c0801feb107a60810a63af7c040c047acc0116479378000c08017d5007b70801e0f14b4005208000bf08000c51c48b100120803143000b7c8018442554001208003b3004788803004b9d8003008003df067968803e021d5400360803ad50038f0802408714af000028807005c8680170080479904355880541e610000a8025610008a9f6f1400220806553001818812844f728005e,
  0x596bec000c31f47c00724819500048024ea0000c8b27080012130fec003292360002be0807fc30156f480fa080f88d005b5081c251f1d4004804b72c005449b774004a08cce270000408010439e60000c0800bb70143e88054046020002c071888002408008330021408006b920e400be080003b08004fd0e29c9004a080468d00037c8546173998004c08014a11f3380808a0800329007bb4807a420f680022052af400600802285003cb4803c080006108002dd0d63bd002c0809ce3009e6c801c4e188400260805b4b0155e0806608032ad00212c8030cde7f4006608008a50138e8800a0826ec000c9f56c4000e083c51d0005e0805e080568300a0d4800ca84c8c00620820d2b0007488006080166f001dbc8016098c10002a2b281c004e08006c5002ee080140832f3b0002a880480802fab002818803c08000f1016b1083c008ad8390000b085bc,
  0x1a114002e080010f1a8b78800c2f55f0001221a32c0188037bd400e8080636d00051c807408001eb165e54817a01c5b0011a02e3240016080283d00213080ba26ca0c00ba243af8001881a338002a080666100083480120cdf80001a0806ae100eddc806a080637f000258803c0800011080006b113a01002c01ba48008a2516bc01b608a1639000028819c055cb00056069434002e08008f900343880080806241002b2880a008000e516c0f88048080085f00916880e00802bf901241880a0052f6800e032a2d8019808011a51b0b488090080025f008678804008002c505bc68800608022730020648044080059901185480280c4794002001b99402bc080060d461e5c801a31eea8000c6ce4700100080064d006e1080ec08005810f2e8881b6ba613c00b40ab6ec000c0d5694000a08039ef0095e8801808004cd0936a8808608015290017bc8028,
  0x8009c70034448020029e6c000c080009d0cc25c80280809b270003cc800e75bca8000a08000f100f114801a0a1af3100001080460712bc00240802d49013434801808077a70012b480300c0bf4009206caa800640800af1025140800e080fe930001dc801c8f3d9c007208076df001908812808003fd2e00b885f20800445038c94802a078c000054080011b080016f0105d9001a08014e7058c2480240920aaf00001482c4081ed190001dc801e0801ba7060f58802a0800581002ddc80182c83240046083f2a10000d880240803299000b408020213880000a08059e300027c802a199818006008000ef269c88802a12d5b400262c7f6800341e5970000608004ff272064800c081dd5b0001a4810861356c00920818011000fc8819eb0621c00220800cf7001b488024084ed7b000090803c08a44d1000018806e080d199003f1c822008004a9198fe4808c08002bd00c34c801608090fd004f38803c1e3660000e,
  0x8018070540f0807e080b21f0031148072821d3005e8080cef50004e080081a7cb000300804e950324108034310ff8001a71a004000408005cf008844805c0801f75000ff4800a0800097066000800608008bf56322c800808663cb0001c48022086ee6d00006080028aac9c0030089b08d00003480b41687fc00b208005db39c15082ba04792c00240800fa100419c80040800061080006504961500680802eeb003484801e07c820001e08007c36ace34813e08001f32f21c8805228b8dc002015de1c0064c03c54006204f738001c080a12f0003c0805a0bf52c01521a48f800040b3b20003008a480005404f15800140800f430017b0822c0800611038dd884a008002c504fa488004080ede3000ab0802c080177b001da8802e08029e9000c3c801a0809ac7000508800a08009853a5564803031d8ec006e0800fd1009aa8801208003b30539e480b8080082300b8a480ec08000250bed5c8028,
  0x7ac70008407618800d41523200274080004704a538826c13fba0000a218d2400080ccbbf9000004802215d458002a0bd0b4007808001c9080032905325d000e08004190040488010027af8001e0819e230014ac811c3877e4004208003010254c0801208225eb00022480de080c02f000b20800408020c30020e8800608025f7000d8c8044080004908000e3556205020e0286f8004208737bd0000fc80a42d487c008e080004f0ea24080140801c090a232881360800c95003174803e080ab5b000ad080ac0847f8f0001988338080055dd19c0880dc01fa10018202a644001808004098dcde4800408004a902193c80320801b83093470801008008830b5dd0800c08121eb00304880320f73b400160433980026297674003408026c901afac802a08000171056c0809e06d9f4001c02844c02a8123c34009408000c1298f1480b00848a750000f4801c02d2c40026080042d7f49f08070,
  0x47f544007e08020b9025d10804a0e67ac0052080443f002e688066444d4400fc05d60c0008022804004208002392833608024109678006408000e306a2f08032080013708004cd014ded000608016e50e9f20802a0800e1d0011a48030b755840144080d3b1000d3c80068849d8004e4146a40766039930000c080064103a608802408016d9002490801208022f7008acc8002c5cc18001c08000e9015ab080a208000352ca18c80080800f3100703c80100f93240018d0d3f4001e09f27000960800cb9001944801a0577300006080625f012b74803a53301000c208349bb0001b480fc8b960c000a0c3ba0001a08004bd00588480480a6d8400c6635bf000a8a984c00054080084100702880341deb90006808013ff06bea0808e12429c011022073c00a0024fb40132080011b0378008038023510002e0806fcb00099c8012,
  0x4e99000320808cad000664803408001b15f246480060bddf8000c0800bf5403c20800208000b301de54800608017a5033b308070094230000208a91e70000c4801e08007e1005cf0800408004cf0146e8803c080161b037170802a080363700387c80080800209044024801608060e900b9a08048080015d080037102c0d1001e08038e300948c80260803d750004d880401d22d8005a0815a4b0010d480ba080150b364f208122080015d08bcf481c608468e9000090831a08004c18f9d3481a47554ac00ea32bd80009608009d91829fc802a46e400001c0800527005568800648a194001a3743980030030c38002e588c3c0018048e34004ecf4e00006c08009a3487908800c080001f08002590aa551002a484764008008000ef1583bc80a0080033b1fa87480900de5c4021075ee4404fe0b6940000c1eaff80020024f08003641a22c000c081a7850002bc8012080092300d4c0800a,
  0x80ea5f006e4480582e3164003c080011b080018d01f11d00020801b7304c50880101c8078001e080c9eb00606c801a08160570004e88064080017b120b70804a1f873c003c3b7a3400040800f47000ef480780800d850022bc803208000ef01d2a8808445eea0007c08008411f44a880cc0802851004350813e22967402de1610a8003c08004b108004cf005b61002489375800789f4408002a087b93b00003481660e65c80168086da93000168800805e5e8009c044650026208003df86231480300800a4900e30480442e70d4001601e738000260632c0012280f300010056550000604494c005008005bf0ada748022c50a60000e78b74c00160825631000738803683c94c001e0808e910003f080d808002390089408006030f84002008016d9005a7c80c0aa3894018c0607ac035e08001cf04ce6082a801ff10000c0206180094,
  0x8000c72234e4805404601c007608001df026700803e72073c000607413800288fba2800e00801edd0128f8806c080046903d9f0801c0815bef0001988002080aaef0003d480ca1a58c001020801a8900524480081608c4000407bfe4002a0800fb305229080240a2828000e080266f059dec804e080063d00a0108064081085f000c7881c4080004908001b70a7c01016608b185100009c83da0831cb100008080de080021d03dd9c80484101ec004c10d5bc0078093082500000c800c088f2c00620e2f1000ba08010c9002d4480d20754e800a6020094001e375ff0000c3f46c8002a080628d002ebc801a0800f6b035b10800a080007f08000d357957d002c08003592005548154080007106bbec830202a38800640800bfb0127b0800e038474000a080035f06138080c2c52ce400640e358c01a006b68c02080800047080008b97be65002a08003478218b08002080155f002534803c,
  0x367d6800e208008dd2673fc81da080ba2b000b10803085cd10008c0809953007df880640e5950001a080076164444c8006080023b011290806c080164f0015988006617bac000a08334d30008888002080c8db00885480180800aab0c226480220800ae500228084d008001f715176083240801d7d000ae8801c08004070091e080200800925058a6080040800151080023b05e6f9000208251590001548016080083315f6188060063288000e89f3e4003a08000351fb918803e113f2c00160800209039ab0801808001fd0423c0802c15503800520800265595a34804265e140003208000b3aaac9480820896e8011008036d1007a78802a09c2a4002e220e480012052674002a0826ecd000e10807ad545ec003a0803ae50036d880120831f2b00084c8032081b0110010a08004080285b00808880b6642bcc00360d51c0038808015290d4f7084086286e000380803fad0005508046a7ddd40008,
  0x83f8e90001a080244039e80010080159105b0688032080397d0013c480729f677000405b72b00060021870007e04dc4c001408009fd065054818a080010f10d9b88144080e80f0001508020299c30007008000d30aba5085e4046118000401b54000060c9f54003c09180c00123d4b38005c6054a0002a08015831b16cc80600ac334000426ecd400480ec58c001818f954001408017bf002924801e08064750005e0805a0803929000ee480709df92c00e4080188f0e0e2c8020175f0c00be08005bf004b78802c0814e13001e108004083178d0000d880140800257124f0080061a393c00ae080184d004eb8804812bc68003008017d512e5e880ca30267c00ea080f2bf0006c081e00838ec9000180810a70e964005a0802069032348802a0a7f2400100803e77052c148014080c69100074c80dc0812973000c3c813808043b504e78c8086,
  0x8eeac000408003b31550dc801a0801a2107d900811808257090001508398038c60005e29751c00500808dd300dbdc801e0de368001c0800a7b23e830805402a2e8001e0800fe92b572c807e08000896689108026080035b00c07480280803b53021b1c80060804fcf00f678808c05e390005a0725fc016e0e3c600052100404020002094401daa34db800fc041ff0003408006f71a0058803e12c3ec000a0800bb70692b880ba08007c901d84481201566b400d802b7040026bf9188004219c12c00160800dd50018d8808c0876e00028044f7002a608003fb0229a4813a071830011808000c7130860802008009f53eb460801203c6ac002a080074501b7a880540238400024080f06700392880243b993000cc0e181802383f4638003001cdb8005003dfb80054080033b013c00807c1ad2580014,
  0x804c7900534c81860800d3d003d0880061aaf54004a62f7e8001e2fa5a4011e08039cd04c770802608004490854b4807208425d500004080247ba3780078827ab800ae0f7d5c024608285530005208006180000d3b4b74801c0816781001bb480060808cdd000d5080601254300096165ef400da081141f0001108060b469b0009a0898d31000024805c07a7ec006c592ad401ba08001c1080035f00a0c9029641aa34001603d260001e0875e6500005480d2033300003608059bd0066cc801e083262f0000a8801e0800083026c34807a08008f901dc188048080588d00861881965bce9c019a080b0b1008168808e0802f11092694801807404c005608119e700014080460800fb303177c805c08817a3000094804e08001612c8b2080341b50880044bf7bb00018026bc000ae080ae6b0002cc80e8080c1030005dc812e2554a8033406f870006208004a92a2efc80a8,
  0x67624000c1f0fe4003408018a7008844805a08002092760d880328bf964005a218510002808005a79d11c081b80715d000120874ef70001c4801208005ad00d31880300800ddb002588800402dde000080801639032a5080760800883003c6c805608016a917c30880060801b3701174c80a20800b99003f88804e023a8c000c0814c2d0000d48088080013d00d794800c08007099c10bc82240b9e3c02d008037a90007cc8060067114002208011450047a08020080501d0064a08028074a90003008013930014d081500805c7700135081dc525a58001e08021dd108efc802808aa5c003e0802ec1008230803008185cb00127080c0080031d0b3a70802e082da810005f4801a0800251080062f00b8a10010a983000036080145926139c82a609ce58018608608b300018c801e080003d1728008012080025100c774805a084138700025881a40801ca31528e0802a0809fe500147c801a092b43b00003880ae185dd40034,
  0x14a568052802d24804800801b6b03fa48803408011054a6100800808092030027108034d6e3780006084831300018c803c0800bb9005d9c802c1551140010083787d000054801e295b900056081b49700019c8042080251300a1e0800c3c678800280fbfe80012080f06b000b7c803c08011831156d4801e0800f532ef860803e08003fd005624800c08ca91900005c80120855b53000038802ebe596c0060081365b00075c8090987b04002008001f30544ac801656118000087ff3f0003a0422dc0042123eb8002408000c10800665013dd1003061ae50011c08013f30036e88076278db401920479b806d2442fbc00200bb60c002808005e700a5b4805a1a0d6000084d1650003c08004cf0757788036080b0e10014ec804e08001750203f0803072145000040800cb95d27488026,
]

theorem S0 : RSFrame.seg 52065395000000 52065395997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504414414014110500114400114500104514410014510104104414000110504114004104010504114014114510000404404110510004114000114410500504400010510100414414114510104510410104510104414014014110504500410014500504514404010500004514014100500504110414114410500010410114510400504404114510404514000104110500414414514110514555554514115550551555515515555555555515555551555555155555555515455554555554515455554555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065394991808 0x0 D0 7542 = true := by decide +kernel

theorem F : RSFrame.finOK 52065395000000 52065396000000 52065395997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504414414014110500114400114500104514410014510104104414000110504114004104010504114014114510000404404110510004114000114410500504400010510100414414114510104510410104510104414014014110504500410014500504514404010500004514014100500504110414114410500010410114510400504404114510404514000104110500414414514110514555554514115550551555515515555555555515555551555555155555555515455554555554515455554555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065395 * 1000000 ≤ n → n < 52065396 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065395000000 52065394991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065395 <= b) (hhi : b < 52065396) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065395 52065396 RSData.cov b hb hlo hhi
