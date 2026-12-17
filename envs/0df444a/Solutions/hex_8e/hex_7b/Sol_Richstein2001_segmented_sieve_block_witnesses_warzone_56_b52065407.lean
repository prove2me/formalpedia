-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065407
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:08.548762+00:00
-- url     : https://prove2.me/submissions/6362a32b-e882-4e6b-b1d1-8eba609f1212

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065407. Every even n in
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
  0xdb058000aae588c005608000a308003f1063269008e3b94cc0038080136d01f924802819f224002c081268b00010c8030080035f0d7a648018085942b000194802e080026900994880200800821009f08807e15d4bc000a0839c530006a8805408005c9033930807a0cdba6900000480584b1fd40012080914500b478801e080206304b99c80801c619c02620802303000a9880605b9ea805827afe1400601aef140050080132d049a84803c9350bc00542f642c000a0d87b000e40621a80008080ea4d000f28805808020c306a9f8806e08032b70046c480420daac8001e5837bc00100800013080017566e43d003c080197906f39c8014101cec001208003770064d8801e0805bf100091c80460ca980005c1c2f28005a080052f00dd2c801608000b5080014b375e29000687131400020db8f80028080078d0056b8805c07cdb00024080265900092880a012b2c815e8,
  0x4f777c0162083e9a7000268803a080b7d30034bc80720801efd000ae080b40310c800eab0c79c000618fe58000608156c700021c800261af68006408001c903b640800608006530b4a4480a206b0d000981deb40004c687e5800380258f8009a080091d004c8c80a4042854003a60b148000e1b8f0c001e27a870010c0804193001f38810ac0732404bc0800aab01a48c807c08001c902f0c480ba62f520005c0807e2b0002388016080187100ea5480060802c0902b6b080a29496a4004804a27400360d27b001b808000bf7b28408066080015b080028d063e8500300801a2f0dc9f4800409ba0c001e08006ad654450802005783000940ed1f80006080ed790016ec802a08027a7009768806c174c9000387a204000780805411000a30805a08005db090b7485f4081410700019c804c0806c9b00cd74802c08002f50050e480640b658c001a,
  0x800c250076f880380805683001a98802203702c001208000292e2480807a080f02b000484806c26645c002a0800c310020e0800626cca400462517a800722849f401ce080c655000888818c184890007208001250762cc801a0211d80022082bc0300060c801405f75c001e080363b00ac908028080064d0382e08042080006503e544802c08022e5085b7c80fad3863000da083c4401b626bd3000f408024d9001e188042080011502996481d008bcc8300001c8054082ea40018080285b00488c80a20861f800400461e8001e0804efb00174c800c046adc00a808071210003248032080139300cc80802e089af1900002480aa0811a91002890804cb999e8006c080010d0800251053d61003c080002918f258807a0801d690033f4800c3cdd2403660804aef01edf0822e0801aad001dec801e109b680064080005308d27080360800557220e9c800e279ad8007008113170031388026,
  0x10e8bc003645b170001ed4f41c00340801247182afc8026080467f044c60804e0da5fc00120808ac100b320802208001c9080028301d8ed00c6080739f006810823081d5d0014408004ff005128801c08000972065b0803c18691800440802ff5005a508186081f55b00008c853e10ff3800061b85ec0006044a300054081b011000108802c569450002a99c5cc001e080a985000700800a96f51c000e0816ed90001d08018080003d040de0801c0803acd01bdc880186c24a80018080055d9dd088802a08155b100021c801e9783a8008008012b505f5e882706dd70800c40a7d90002a0800989003e1c800e0858f310001a0803004f940001c07a328003c080002f08000470de5d10062212ad4003408011a7065e14837a0830521000050806c188d9800dc080040f005b20800e080f80b0000ec80820663c000060800a7f02d36c80240e8aac00360808a350006008054,
  0x800313030c9c826008210350002ec81ea080017f03f43880ba01f0bc004820b32c001404937c001e54aab00022a56f9c00920f011800720280cc001c0983acd000024800839cefc003408129dd00104480025b52f0003a083490d00063c80ec136e8c001008002f5a158b480440803ba7002ee4803c0800209b61b2c803c0801169025084804c0801ba700f35480f2030070000a151c7400720390d8012810fd380064064c80044603967c03641246ec0006080cb17000120805a08001f701623c800e125b70001e080013d07172c804c08be71d00009c802a0d49b80014080b263000a00800a57725400720805b4b01cf388008080049d008f08800a671f64006e081780d000878801c06f8100026080205100874c803608006cd0355d88010651c78003c08003730b3b80800c08001e700b92880f214222c001606e748000e,
  0xd30cc003421407400120228a80066081a197000b948006080075110c1a080061202340014420a0c001c080afcf00b934805a5a8940003808012b90389b080546ec1c800c60807879000c4481ea0804e2b000438800808012cd039cc8800c0804b6d00136083a2165ae4032a072178001e080059900283c800a08049e50017e8804808000a30800293019b79001e063c24000c184cec001208008bf3a9d7080320813ef1000c8c801e081178b0005b0805209c279d00000c805a08000df5a17b880860808d41006994803c038cb400600907dc00f06689a4019e0800b03015b38802e0804229013f448006081e2410000f0800c1354f8003202527c0058081808b000bf4803c080696500a79480300800067080038f033cb5005a081500d000c18800c0803a51000960802a080025f049fa480240805747004674806608001af30ec8880360eee240030080e8e500048c801e23f0d0006e11be7c0034,
  0x818b9f0007d0801c08415e5000138802c08168bb000a408124025d5803de0800305037b8483e4649344001208005adc45c90805408057c5006b8880780801bd1022d2880264c8d1c0094063e64001a0801ee30097f0801803b4a00066d74394000c080352d00d48480a8080008902de74800a147af8002c080148d0a43c0807e080189d005ce4802808019b5101d3c80623da8700018080258d00b50080280800fad0308d0801401d758004e0802eb10012ac801c0800bcf97dd9c805a058500000e059f6c0024080618b00a1848018080341900047c800c0813a2d001684800412d314007a081468d000ed880ae08061e100248c800a08006cd04e61880ec08957790000508138080b467008ae082bc08025b1000fd8854894c318002e042c0c006e0d4c60001c1ffc380002037d0c003008016d9001a9c800608001a500cf88803a0812f9b001c8c8006040de8000c080003b08005a70956a1006e,
  0x80c07d0007f8800c08023e30007e082f69701e4020a5b26a0000a08007c91ea4ac80482e383c001e08002770066c08036020c94000208000e90d52f08030243f50013cce3748001808001fd328c0880aa04e4fc0064071bd400140800c95769c0c802e09563290000188074080457f0382c0807c0825aef0000d8815008006df016b4880020800af3002a7c80240801565032944807e043de0001e081b4fd0014248012080015b042580804239c554002e37dee0004e08000f193897c81d4047f04051c080067f00471c803e03da680028080022d434b08801e08018d90012fc806e0805da300244080a2195844000613edf0000a080170f0bb1c480241f242c0074080a4ff0001f480660800f530f26e08030107480004e080044900e054802a08001991842508030c31b700046080074b364794804a0802629000d308064191f28003e0c9331b000004806003d6e4001e,
  0x2e7da0002ea91724004e18f918000808333800400c8e68006008008e1002f58800c080026b01adc0809e080055702056c80ac0803841008f7c805608000e508001df061c0100d203aa2403e87cb414007a3ddc68002808007132fbcc8809016fa28010836610800ce19da8c00a01bdb6c006c0843a3b00011480fc0a05bbf00000c801e080b6e100237080560f5d5c00480800eef003e5c801e08036e30207e8801c080045d08004810043810032082da7b00008c80180803c17008d448012080103d3037d8805a0802c350082ac81324cd0f0001e081c4a50000bc80161c7e38008a08005f30dcfec801e080083f166068826608acb8b00002c812404b69c00b002cf74007849ae1c02440e32ec008a0802c410b43a8801e0268d4001408009710381f48024081411f000a048054080069d00d61c805a03f370004c098a24900001880f81609280046086d840012,
  0x8000e912950c802a08009fd0045208030080f877002cc080280803eff0032d0811408059b3001ae8805a080174102e3a48014081fadd00013c80660802a6d010ea080164a5134012804627c0216046ce801321e520c00d601be28007408002510be700806a02c5bc001a08000ef080033d0133a9007664cb2401b00800985991614806e080002b0f221080660814ef700010c80100801ec10e21c4807e4e403800080807f150002d8800608797c00520800da304b7f88026d61c84004803875c010601efc000600ed18001ec083923b000078802a08007eb00417c809e080015b08001cf152d69003c08005bf00e56080a008005776dea2081c408066eb01cf7881860800f4700139481ea08004a9013a58802008380ab000148800a05fea4002608021c705aad8801c01b4e00008080fa07000d10803628451c002408086c300bd2c803428701c010e08003731da2b8815806fb98010205a7fc0042,
  0x807741004380806239a75c046e08007c3c7906083fa8060c4001e020670001808319e10004808018080020b018210806e2ddc240034083c34005008002f91a3bdc80c6080314b01bfe0800408007f701861880240809841000f3080380456e0005408026d5000f0880100304c8001a080123700277480640c61ec001e08074a7012de0801408014bd0016a8801611105400980929d4018a080f7eb0015a8805a08000bf2d53f480506232cc002a25cf60000a08008290a4754803206e9d8009631138400040800ddb00108c804a36b4e0002e0801d9502c07c804208008830021c0805a085dc710000b4801808036f701e324807805a2f4009002f46c020c6071d4000c01e66400a80802627080a8c802e7eb9d0005c171178009a0801d5d000bc4827e0904a800b208000df08000ef018f25001e080094fb8daa8802a080008b5592848038080a855000b8c8018,
  0x29b48012a080026b7f2e64803808059f5001a8c8010080077901b20480380804d2700033480480800b4794b52c801e095528006a08056e70063b480146ab80c000a08d8079000018801e0800185080023304758d0002087cae30000c8800a0835b1b00021c800c08011a727ae24805a080020b007cc8805c9542e0004608018b900168c806808013bb00391480463bb4e8001e0802267035cc48024a9c3bc005a0803daf000d80814a08022310007a48468021b9400a208000fb034c98828808003a90175c8805002dad8003a03ca8c0020247d14002808001cf00c264801a08002410a30f0800c50930800b408002bd343a508036080654b001024800621e008000a032d0c000e0804b650055e88006080052730e83c8018100008b045bbc809040bfd4005a0805aa10083c88004080035b08003d100eaf1002618077c008402606c003a0801d7b013998800204363c00124cc84000461e2904005a,
  0x80871d011c64801a08003ad01a4f88034080319901ec3080180490800038080dbaf000d7080120801e2f004654804c0802a010006fc801a0823a9d000320806408006fd0ff078805a08028610555b48002080023900a3a0803a02bb9c002608030b900296080545464e80010023b98002a080003506dd1c80c20800557002fc0816c0ff01803f80807d33006ea884143e4290000a08ccbd100002480140818df1000224800c080086903721c805a080384b001888800a1e29f4001e08018d10066a88002080089bd4b1e480a00800b2d03ebec801e33f04800488f4498000e0c8f547000004800c08004c718a31c802803690c0002bc3ce00076806664000ec2195800040800e5762925080a4088ea450000988006081fc4900007c807006fe64002a0802d61001e18803c080403104e0f080120c0bac0032100002508000710f2be900220800151aeab8480b008004fd63842c846c2e0adc00e409322ab00003c81ee,
  0x469a4001a0800c8320c5a0803412dab8008c0800059080008b04b321001c080011b02890880c88849080498d65ab802ee08001f36d4e4c802e878d900032032a8c001208cb28000c0801a2306f590800c080312d009658804c1009e0009615fccc00b60801f0d00aca8803a0851dc0054080ba4100285c80960800409008400808408001cd12e178800809e348002e080142f2ef0ec800608003ad5248808006111714005a080e6f30003c08018082e5d9000150803808008bd09dc60810c0800851003ca8801e2389140024058e840030144804000808079690001f480a808011fb002174801e055228006408015bb011040801a08003d1053104804c08001f3007d64840416d47c04ba08001b108b0f8800e0801c090044ec802808004fd0a9c7480020801b730043d88022080026901b96c805c080063d00f44c8028045f9c002c080023b0800445022c95001e08006c50524c8803017841800be,
  0x8013ed005484801e04d5b000fc08003a900a21880920a043cd0000148256410a48001a080012501150c802e0800551176da88102080033d04206c804a08093ef00a480802a08051970037e4801e081b557000170800406a6c80018080645d002838806292e604000a067020008608011d1006c74801208113b700193080dc01fe18005a080134303c93c801227dda0003c08016e103964880120709d400ae080038f03d698802608006d9139b4c80400800c5f003e7c84200800599004b3c826a52687800740800251006a60802208027c1001d948020c562b4003608007db006790802225a8ec00ae0802c57022230803e1ce3740078025a74001808118fd0012748024087c53700016c8064053ae4001a0443900054089062f000038805808007bbc27348802608045bb048c4c80340800bb903c324805c0b6fb4006c0807885009584800a066fc000568914040036080489b000c68800a,
  0x802cb7005818805808000ef068808803002c68800240800d87005c108036c72684001a0821fbf00029080120baf7400280b0c94001a4a7988002a0304940012bc6d5000a60c93cc00085c1a7c002a080091d00b660802231ca1c002c9916fc00c408094e700b48483a80274a400a41127bc00041b11f400960e1ab000ec0f6b1800ac253c80001e12519c02de08088850002188018081963d0000e88024080011b4252f080120801d95000acc80482c357c000a14afa8004229fd24008c08007cf0032b4801c08025b104625480860ff3880058080481303cac88002d5ac94004e080031300da48800a03d284000e08017d50035788004080019108002c500972100e00d6ea0000a62474400080800773053c14807201ab7802342e3070013014a990003e08001af720a34801e1e4fe80076,
  0x30f7c000c9a978c000a022a88006e08540950001cc801c3efff4014008c9fc00900800a930016dc818c02cef401746af0f400e8095e1e900000c800c08000ad08000bf91467d00300f0abc00120800ad90b6b98801e09351c002a0881cd30000488020055eb8002e08017bf00c8dc800215ed38005808019b108b99880327162f401980824acf0002fc81f8036cac014208000c102f9708030416df001ec0c5f8800247219b0002602c9140006084309f0000f880cc0805fbd00e72080b873f650005a2bd5440026082220b000230801208045ef00beac807e08dda8500001080061444fc001808018d7045fa4802e4bb38800c603054c000c085a3ad00012c82a82a7f9c01120803a0003008000c73534c08152080008b08001330cd385004e0801949036080802e0fe8ec02d015e2a401446910ec0014033a640036,
  0x80000d162d8c80020819f7f000518802402440003d6088e84002003de7c00541549340004080ba0d003fe48024086b1170000548006174c300044998cf800708562d80060045678003601a304002c0801f99002c6c802a026890004e0f943c00400800137080013902c7fd005608007132dfc6880f60800359081ee480a8023b0c01000800683011064827c09d119d00000c806c26e884005c09a55c003c0606d40040085f3e100027c800c0800059080055702d0b5005c0828d2d0002d4814a0804327022ce8837829a1a8001608148a900126c801208004070800745004d59002ac365640008080133707d8fc811807b96c0012080013d236190c02c080107b001d4880123876c400ca0812aff000360801e0e2e0c003e08005030ea968831c08003add678b08026068174008208408f500006080601563600018080179f001470803c08006f173c72880662674ec0134,
  0x800655336468811615bb2400dc08051df0006fc80020830ddf0000a08078021070000408131dd000138801208df4510000548048716bbc01d0080028301209481300801d7d02730c814c522e6c009a264048002033c728012ab537dc000c01cc8c000804a4c40070080036d25d244804e342db000b00283d0019e05ac340040036bc400ba080033d7c1ca0802c055b88033a3f651c000ec0c81800160802309001c8c80064511400014080079f53acc8801292dbfc0034080467b03995480e6373ac0010214da1c000a408d68000c0803f0d028b9080328195d40028bdea0c00aa0804937000b68825c01b270008a01efe400380432ac00220801e4f01edf880d408a0b910000208184081b6c70001388056299e3c00220801147018828802a085554005a0801bd7007560803c08034e1013e18804e,
  0x15fbc4004e0800b290268c880a808005d50c5f58805a0805e0d000a14838c0240ec000c0823d1f00008c805808000c70ad604800e0811731002938801008004c10fb7d8804208031d50013a4800e083122300015880662267e400220a82b8000e02faec001e124be000880800abd21e7f081ca0e7c14028c0808d2300525c815e08000ad08000ef203639005e4a3304005a0800239011a7880cc0cc360000818aab0005a080048b1b92fc801e055d2000640801ac900241880020810ca300113c80962c2f78017209a86fd00000c80603859d4005c08082090006f480120800aab001bc881720800cc703ec94803e4da788003c922f7000040800409019bd88008080587b001a78801e081c6c70002cc8010019a1c0032084c2d7000098806a080091d001f1480f60ec7480356053bf4004c23fb2c00301000011879bac80200801b2309b0b48012359570002a082218d0000dc800a,
  0x80001f080004f21fde1005a080e01d00021c808a01cf68001a0826e690004cc80420800acf0811a081625791cc01f8083019f00007c800c080467f00d5d4805808001995da1ac800cd3ece4005408d6fc00240812e41002cc4804e080d1d7002e808032081cf5d000094834e032380003a0eb83c000c02322c00920296300016063b34002a08024f5010110802401d9e80008057e98001608002e303ea6c80ea080015b08002870ab4f9010e761fac004a080697100140883de08035d5045104807208039a703d46880b408014d50a0e40800a08000b32ceb84801414dc2c00160801f39001b48804a3c59fc00dc42623400240800de700c5f480180803ad500059480060800b2d03f70880e6080a2b30002248030034754004c6fd94403840800d0175a59c80200843e6b000154800c080b9a7001f94803a7b97b00008058ba00052082c79700099c80321751d800465cfc4c0054,
  0xb553280024026e30007801b3a0001608000a71f2864803e2fb6b8002285f59c00141fb9bc005e133b3000d80563a000666e97cc0014094c1bf000014800a0810c5b000168809e63e51c00b4080016701d2b481fe08003e509c058814204cdc40008083cf470000c480540800c9d00e134800a080041b747b28800608055a90003cc80180801c7300e46c804401ea64001e01cef80012080775f003dc480282ef434002c07816c013201fbb8055e7e405400160804efb0288908030080076100bf708026080031d0dc3ac801e0a3fe8005e10f50c000603462000a208019cf04181481a406a4c400c6080178d208848800c080f8ab003c3080243e233800b60e39cc0070d701b4005008025b109f17c800a134ad800020305a400222303a0003e080010f039724806c080eedf0007f4800c02fcec000a,
  0x228c8000408003c70326d08068080078d095b40803008001913b36208004be23a8003808013eb004268800c080028302d0d0800cb47dd8002808002dd0094f880d808002ab0d7b688018056a4800a80809f91000858804ebe323c002c0874b4003027151c03c00801517129f74812c080016f0e03a48198204824004031938c0012200118005a0800ce3002d6c80060811d5300010880368fcb5c003808093c700254c80fa088548010e0b21f401680884149000084800608019fd0009f0807e04d814000292c990001236d9f40046161e80004a080394d025894807e080003d0800065094571003c0801e0700cb988034080008b12909081520801843243074826228570801e2bf197400340802897006bac800608000e9080038b03c0f1006208031db0775348010d4f70c004a06531800720805ba30005fc800c8695f400f42380a4038a080075700ea008014,
  0x80d2b300033c8084071214001420abfc00120803cdd000cb0803406619800300801993003ac880200801dd701e11880340856f1100018080741fd93800527251b4008c080e44700463c802a080ada5000a888030118898003c08008830108b0807c2b4d480060080062b002e68863e0801cc9003b6c8180b1365c00160da4f00074c055a8001202279c00405012f400380800acf0076e48028c34c740048c2c0f4007208001af021db0806e08003050425b4801e9d8338002e081b911001eb480200c50eb7000004800a0944365000018805c0800bc310db10815a0800bb7a6089c80020801bd9000bd8801e096ff2700001c800a080159b004d88803c080010d00ddd0805a9f25d40030cbd9b405184d7c5c00d608009f51ddd20802c081aa55000278801608006d9023e8c8054079e0c0048080009726b7f4800c08000f1110874803c080235313302c811408000950c972c810a,
  0x8029f301b69c805a080026527f3f080421dc78400c87fac7400300a7eb4005208000a71e07f8806c08019a9009000805c027bc801cc18ef70028408006df0028d882e0080264b000d9880300800fd1004608801a0825e190007548072080158f109f10806a0a5afd700000c8012037d28005a080132d291744807811cdfc003808001c985bd548006207d780148a967e80024761b8000501b0d600048af825000640fa9380026cfb89400660803551002710803c03b7b8008408006f1005950804e01a6e40012080045500df90807201ec3400589293ac007a0ab4e80010033dc800140805f27000b2080541ff6b8005808174f70003488266069ecc058c080a9b100027c805008004b107edac804cd13e2c013e08006651a6eb0802c1269b8001e2cfef400165dc6f0001225a6dc0014080020901b35c8010,
  0x807edf00d7d0801a080015d018c7c803012f75400220800935182d4880740805aa901313080a20800fd112abec850a0800335164978804e0800ddb1127ec803c0800419005c2c804c080069d01cd4c807808000e9057c848008081f9090002ec801c080074500f0b4802a0800e5d02ec808056071fa40024c8223400180c88c51000004804212caa8001c75b760002471692800180804bd9000fa88012842a9c000e0800649006cb880220d989c000656f718003c035b20011608067ab004ab483a802eb7c0330080008b0b2f4c806008000251ab01c800a3c1770001808000ad01b540801208011592d62f48006d89cf0007e0803ec901743c800e0b04880016080076d67b6b48090095904008a04e52801700802e79034508805408002a10140308012080085d055f5480302a004400460800925014a008030080cbb9000a20800c98b278003222568c00181d911c0028,
  0x9b4da500000c80240805bb10149948054103eb4001a2c49e0007e080019101636c80dc08089510011c4801408002390138c4829a0801471000b9081e4080015d08002810849a90054147f600014052928008208005ad00561c80020802c7700d93080e4082efcf00023880cc024fb003162f5c5c00261ca318003a080084100f90c801a078310001210b5cc0016433560001208000714eb0948056080325d000530801812a5e0002a0802f4100626c801c080019101ef84807e5ffce800840801d5300cd50808608070ed0003a480a602aaf802880804ce7018918807208019991fbdbc809e080025f2002d8801208092d500674c80660fe5d8000a6b1e94000e080042700c2c88072303184000408001e70e48c4800c0805afd0002f4802c80d6ec005e080159104fad0804407bdb8032e7895f4002c0981ec006008045e3000994802e085d841000168802a183cfc002a,
  0x8000f121852c801e8fd6a8000202c7ec001208000b3b67830801e134534001c01ce240114804a14000e080d12d0065788018080c06500180880a20800b1500bb3c80882295fc005c080244d009cc48382027858000c08005d105f220813408022e5009218800a080283f00198c80140803c9701546480121976d8001660f93c00140800a9f008ee4802a08016b500205080b2089fc5b00003c800c35324400743184e4000603b000000a0f1f14002408076c30006cc8062080052902c4e0805e080051700960c802612dec801660809d9700018c80d808002410201b48290162f4c01c608000c5032a30800e080281b0064fc806001a3a4001838a3f4008e99d068019454292000ea04aeb4002e080064103a530810e08007130bc2ec801a40f7e000162cdf2400140a7374000a08001cd0089b8801e15acec000232bb28003a,
  0x803865017e4c804c0800709004c8c811c08002f5012ca4803c02d7fc0016080001f0a4100806620a474006e0800bc3076c8881ea0802e3f008c94804237ad00001e080069d05f8bc80e022a20c0288083adab0002e484ba08002938bb78080020800355005984801008002ab005844801852554c0014963de4002410b68c003408000d3019f8c801206b1f000020c3ba4001c19c02c002a2a35a0008c0838d2f0002f88064025bc0004402bec800161870a400080360d40006653e30005a60d03400246c7e4c003008003fb00c3d480ca08000c105cd00815c05cda804b008001c95f0a188270080060d007a88806ca75cb0003c0403f80014080109d057cb0803008001fd00b1708006080064722ac0c801e0800133080044501568900068b036c001c080bb3d002214805c08030d1004b8c80de0800db70123b0803c02e5c8000a0800aed008c7c80a8,
  0xd286000420803ffd00fa7c800ac085f8007e08000f10a51a4806e21aed0005402418800a8dba25800300940b8d00002880280804339011d7883d2080788b00125480320c9bc00018528470003c11bf880166080044306741c801ebf6df0017008027c10007f080cc080045d0085a8803409aef001ee31429c00100873dfb0001148008070c8400a8080402100067c809a0801723207720804e080491900e43c8056080194500ac88805a080157f001e9481a8a89ec40242083721d000050807c0ba5e80006080035b00d2b4802c0804ea100dcf4801c04e59400060925b00078080002b11fac080740800d8d001fd8801e0828c7f000184806c08016451b32ec81006b154c02f0080042700f6a480de081e64d0000e8802a11d68c00361b4e5800c0057f58000a08e490500003c809036078c002408006a1029f04805415b22c002c0800233009554803c,
  0x80156500b424800c08001c9d8206480140c67ced000004800a0d5720003849bbf0003a0800fbb001044800c06b2740002080016f128de080a2080b7d30002cc805826ae7c007a059398006a08005cb005ab4809608005c90065b880b408028810037508158080142f0124a0805e0a8c42300000c80d208a540001a08017090a7564804c08005f300c42c800c4498bc01fa0800cf7004a188040067cf800d201df64000259aa400028080003d180f908044080ab190001d88010080070903c2b8805402f1600062080002f04d47c811a6b6588035e56e4640072080e1bb0004c8801a038f84001e08049730016b880041dacf0000208000fb2eb4f4807209261800b41703c000100800cb5886620803208000710eb76c82bc080022d2219c480a80800871015ad480ba5cc2800054146b680072140094002a0347a0008616850c000a0800dd305e9808050,
  0x802773000b7480a07eea0c003608009fd02c610804817cc4000a8041c1000aa080275f008fec868408002f94b14b48012081413d000110800a0aaed400360815b230004508002433a5400820801e07000cd8800608015f70030848048029d3c000c080166900678c8038080374900a514804e8a51e8000408001750800199017761002a08503ef000054803c03f92400181baf2c008c0820a4d0005cc80060800a970f9e00804c035a48003663279c00122e08480060034b78002418d3b0001202f34c0012080009d0d0908805a08009ef03375c80120800053702f908068023ba0002a080e6f300013c80420805c1d0050788036077804004e080007105e40080a609adb4500000c844c4a443c044e080fa9d00258080f84112f0002808001fd027b4080140810079003658802808007cd001e188038bf50e8003a0800b6f03c66c8032080675b006c8080066026e40040,
  0x13974c00260813feb003b388138080e4d30001488190080026504bc48836e27013c000c0805999000a04801c08025b100ae9c808004ac6c000a08001a502c748806608000c108005950129e50096080016708004a300b40100cc08001010593b8800608000974ed98c806208202390008a880520a6d4c005a2e7ac0003c0801ddb0017e88084200ac00008082cf1700005080d281dc9c003a082342b001188803c080467900d920802c1ef628001c04f47000480800a81379500803e0800a9902933c801e22edd800040800b7b001bc081220583b401a8109044014c080d685001cc480300800bb9045b5c80665a3c58009c0853deb00005082fa08003f5061ccc801c080293f0088a4806c08004cf005ed4802c0825aa50000948174169564001e045d10006a08000e508004b1014c9500784b5244001e3ad6d0006627a4c40006820608002a080098514616c800c25958400020a07680036,
  0x8001994c83b0800a08e64c70000248056080def1000250802239503400504d8a5401d8080041b64e6cc85cc05b06c00ac083b2df000564813e08562df000090805428285800084c92f8003c0800043c98600802808001c1072ab0800c283f68003c08000c512c1208030180002f1055408062725c8c0022176b080038080015b326fc880ae0800d87001d14802a1b3f88005408004c7005dd080341271b8008c62f570003c0803623001ec8802a08014e7116edc803008008512e9fdc802a01f570017a08004c1012b9c816208000b37fe72882169165d401da04b0b8013e09cb93d000014804e080026b00814080460812dd3000fcc8042080725501179080560800bdd1854ac803a196290000208012bf2eeab4805408009f503125c801c022dc4005a08cb3800fc080543700c4808006083c67d00012c806c080158f25ddcc8084084c7f500021c803c08013190021fc80686d2dac001c,
  0x62e8003180803ffd000930849408307c10001e88018019ad8005208067850003fc8036044238001a04be9c0064896dcc004403622400dc0f986400540805e73018c24802ac1b990002c03a91800160774fc002048710c001008001b11ddfcc80020c48880036080450500f27480ae83fc0001060800125143ebc804808000ef08001370788f5002018ee64003c1e03dc0018040e1c0154090084003c5f838c000e08030fb001dc081d4080157f07686883c00800f470597b881ea4480a400800551bc00042ae31c000c080042745747c808608015c5052a38807208007eb02d694803c4a57b4004cd96ac4001e0812707000288801a0807703001c9480720801c33005a10801e32e9e4004c4eccb4000608033a300ab90808a0802e5709399c803c080044fa9746c804808001cd08c514806608009f7004518805ac86c1c0032,
  0x16cac400180b43cc0030080006b08000f1592b9d005a080006d26a1f88188080cb170052d8852601a0340246379e0000060813c250008ac8020064954006a08030590554a0801808012b5024ff08006080010d0800551022bcd003e4ed9780028080003508001a51daee9002008004c702e9b880480800e1d3cc48880188d3ed8000c057440005a080153d001c34808a06d9b8004c46c1a0004e0800d3d00429c806204c900005e03de24018004c95c026c08001eb0ebc7c82260800043057ea0814c2ba5e800821cabec000208022a310f880802809133b700003080967bc24c004408479c00be08000ef0951008008080755f001010802207601400023aa42800540800125906e00802a08482b100008c80220804ac500373880680817375001498800c046780001608005db0029c4803ec80d6800880352c80078080246b04a088808c08000650350c0803a98e1ac0066,
  0x287760009e02d04c001028bef400800802c770096f482ce2413c801c408017bf00f7a0801c08003df00f618801e08045e3014ab4803608000f1592080801808004190800565008e510020499030003c0800281334f28803a09915c008608004ff006628800608075910002a480060800257121000806a644b14005c10f6f4003409c42cf00000c80cc0ea954012e853568038208003053cafbc8038043ce40010041334002608059d10007d88006028e94005a0801bef000ec8803c08001af00cb00803c0565e8006401d640014608184c7001a54810e080014b39389880a8080374f046f18802a08041590003d4803a08006491c710080c2d7f8f4002e0800d550248a080020800dab76d824800403600c00262a81c800286e96e8001e93138c007a15e99800100803023010e7880a4030d60008a081a915000bfc80060542c0008803bcd00042,
  0x8001b1017bd8801e020c2400280805a7701782c800e086b84f000040802e1b4a7c004e080e43b000888806008005e7002dd8800ea3674400040800b999ace84802611ef1800160800cf75fb05c806c080e56d0016bc80660800c89002298803e08016c3072ecc80464ea14000301f9560004203d61400904eb07c00084ee954001c082243f000684803c080017f0800239024d5d0174080751f00047480e00c3d6e100000480100800b9b20196c80121319d000361368240060080059f003dec800e02448800061983d400fc0805975000adc80160806f830006d880300800a63514fc8806e080010104e41c80b2080d8bf0059588090095be2b000018833608000832dfd44822e08001512a8bb08008080da7b0032008040136380002c080563f0025d88042048af4001e15dd480006080026b067dcc800a01add80014085b5350000a080180801edd0031f0801c08742af0001088050055558001c,
  0x80055d004f08802430c4b0004e08042610036cc823c080078d0023b48244054d4400023f0b30005804998000a27d4534002a082714f00037880080822c550000f88030080071f0955888072080139d20cbe4806008024bb00a3ac80180837f930001dc8234080ba61001444801063dd7c00060800029080008b28fb910008080e287000100802e04b02400242e467c00480800b2d76b1a4806608001fd00990080540833e801b80802c23001e58828c0800f29003cf0801e02484c002c2d6b54007c08003e54aee24802408012530a8d5c801472e5c400060d7b1800ae0804bf10041e4805e080b3870007b0801435fed8027a080018502eecc800c01dc1c0036200000d133410c0680d7840001c08001c9017778807a080038f043504800a0802c3907b000801e0800061080078b02fe8d007e04d808000e1db8a4008230925800f23fc2ec0456080605301e328804608011ef0fd53c8092,
  0x25b17800340800d8d003ae08176080028d28f57c82b2778af0019208f9aff00001480700801ddb00627c803c4a5494002a05bd40006e08004a30308d48088080bb6100468c800e626d28003ad10acc0024082e4fb00066c804a4e51f800280804601000e588008080187d043b9880940802239054d20809c080015d08002a1019459003c05a39000544d7f48007a080024b030e44825808007ed0082b48160080281f0147848060a65c54000c0800301004f74803608215f300012080620b785c001008000fb08001072469fd004a080102100392880ac0454b000264bfbe4001e08dea8000c3c871000040800017080044f12e7a90078042678000c7d712001800807d770006608038045d3000a80800a810410208046b27acc001a080004f080006d06d66100a8089390003c02279800a20801633013cdc810c3c833400f20801cb7011f48804008001bb080021d00f379004808000b504e1388018,
  0xbc0c400002075574008808243b30001a4802a080003d0800053063b5900020825a2d00109c8060032e4c005408021d70f52f480102c9a840078080075704b834802c2cc70401c836f13c012a0800a8b016aa08138745b3000fe04259c001e080050325ad888076080016f6877bc805ad8a03800561cb15400640803c110007ec802a01ca7004d008005650297d08006083e5b5000164802e0316f800800a5051f000008800638acdc00060814363000e90802e095c7c003211a530000a08006410916a4804808e0e990000248030080cb9f00549c80480800b1b001d04800824d394003c080a40f005dac802a080159b00d54082a60a1c84020a0802149005da0800a08013eb195b64803c0801f7b0040a480600828aa7000084801a0808b91000220800a080127904ff1480120801ae30041b88006080025708c4cc8002080017b014b18807008022750021a8801e8fb944006008043f1015d44813a,
  0x25146c001e0220b000028c054c00164f54e0004e0800af30d8384801e080125f003ca88236080a7b10022fc8040851d540164089d37900004c81c8080019106ddcc807e995bd8039a141834003e177508002e080266901674c803e08174970016008058080011b080012536e7f100120801f490ae21c801809f630300000c805c0800f0b00295c802208000d3080031d091801000eb9d1fc003a0800dff019f5080300800095080018d02d57100c2080743f0004dc8088080032b01565480b40800b8d00a8b48072082d5c50001b0800c080089b0036a8801408207e900061080640801b5903bfb88008260ba8001c08002bd008520801e1b033c001e08000e904819880f8291a48026e08009a903726c80fe511d20002e08014211e297c802c086818f00002c80780800a7f00b354810807c91c025239dc180024080dc2700130080220800ef900384c80420800035122718807a0801147000e2480de0cebb8004c08001eb015b708018,
  0x8034d30005348024080013d01ad9c801808037f300051c812c1ce47403a208092410013e0828e0800c6103f6e4812c0f52d40020aef3bc0012431f08000a08013bb0561fc804a08000fb9ce1a0801e29d82c000c0800617008e84809c045934001802e58c00540c53eb900000480360808c5300025080580c7560003c048a080084080dc3f0016e08020080224b0813a0803a0803b9b00131480081a67c4004e038740000c080013d00c69880480800b1114f5a8806cc79340003408007db0346688150080051b0041e880200802a73000e3882be035eac01c008002e704f1dc82a80800e351b59cc801604c08000b6024c44001808002871faac4804294a72000e4080103f027cc88034080266f000630802408000c5cff738800ccfed9000242dbe3800060800d3d16e4d48008a56f44004808028bd031e14807c0fb0dc002408006a300638480a408039bb0009bc8124,
  0x803b3901b34880429108e401b24661c00082025c2c021e08037a3010400801808005934a62708006b0f48c0016030108000208009490c202c8088c4e12c00ae0801acf00fc488162087f6670000cc80ba05b050016e08737bd00003c800e080cbd7001648803008002dd0082b8800ca5418000360800bcf7fda9480520801051024bd0810408002bd1fbaa8803407e600005c024a880024063b00000a0800dc7092bbc800c10322400140800b15020c5c80d8083d3310000bc802a0bccc8027a172254001a069c80001208023a703829480721af5e800d208012b51624dc80300802b3d0072ec80226041d0000808006f70069208064080813b00aae8800275460400d8080aa830001cc80c0080326301a10480a80c21dc003a2dc1e0000c0803071004998804403f1c0000c08009e348c4e8816008003fb0c5538802a3db0fc00807984240070,
  0x8017b90052f48028d3d16c00262a77e0007602a5c4005a0ae0c000320a7fec00040829140020080bf8700055c8004533e5c00ae0805c75001bf080240807f610003d8801a0800cb300226c800a080052f006de080300800133080064100e7c10024080618b000288807408051a1019b1080048f90280014080402100c3e0805401a7c801b052563801fc38ac6001d40800095080013d0e26f9000e080a98b00022c80820821a2b0010c8805018bf18004065b9f801a008003fd019e28833a08006c5003f8480080809215001afc802a346660001c080059f09d188805402a4800024a9ec48001e0800d81001944800e080050b1d28a080660804739001204809c0800329191f548034082016700054c800809c9dc004804549401b6080018503f688810808898801de1be3dc00506654ec00280815a5b000a4480120800161182fb8801408014753178608016080bbed0010148006,
  0x12b61c00120810133000288802608217f10011bc805e0811d830010b0800608010af00d32c8018121974008c0628dc000408000c501932c8006080207d004c98803c080033d0192f0802602393c001008002bd0a30a4802c080403f00c06488e60800287005dc080200810c1f000380802e0804be9001854803e0812ab7000b1880763981e4001a03a79800183654b8001608011831684ec80b6111940005a081715f00043c8048037ffc004c097fa4003609586800780800649003d98806c0800ce501317080120800cb5515004802c08cc2c001e056f08001c0801bf7023c40809e08003f50a7ef4802808003710382d480364116d8000e0800175019b94802e0800269074c10802cbb4908019c0800fe9017ac08446cdb04c00d804d42c00b208002a502046081f401a4680066080452b0012d4800c0f467c0070025434007e5594e8001e08000b5080026b01836d0020,
  0x28740004e0800ce313545c80c25564e0000403b9880090065f580080029d88000ac98b14004808002d700540c80260800067069578800c6628100094080014b08001d309b029003608008cb00365480680844527000434804608001cf58a5808018080061f0230108038a7dce000403b766000261190cc027a0800b2d0239a08026080481903c9f4801601d41800060808b09001a04804812b34c000608015910021008024ce11680006080061701557c80320da408008260741c0464024afc039c038fd40016080007108001c11601e900200828d1d00009880069c4aec000a65a288000c0800503026520805408023a70038288044081c5ad000a90803a0801b2f007bfc801e0774c0003e1a8e4c001208004452df6e0802a01980400780958f4008e08002d7c9ad40804e0800527003c9c809208072110002008124284cb80030267888007e,
  0x800133018b64800c01b0b4004e080205f07bf4880360a5046900000c80240af9ec003c080e52100030c80800807b170038e4806a080020900b5988012081c69d001c14832019f114012c269fec004808034130325248046067f8000b4ae39a800bc08307f70003a080fc080cad9000a5882ac3ae3d0002808031c7000c00802a059484001202e728001896154800607bb4d8000e080396b004a14801c257de4000e09c65c50000088018080165500c3988004080086900b7f0802a7227540096080230b060c3080360429e400245c86440006a3557000e00764500054081f49f000808806a0801247031dc4801a081cba90006408076080b8190005c482c6080189d009e38800605f8e40010080a17d00c60c80a40313dc006a080934300ac80807a154954020408038cf002ec4834e0801fe70007d8800a081f54100015c80240dcf8c00142923040052,
  0xd64fc000900800bcb05bc60813608017cb02e26c827e04574801a20800b1106570c831e08008e9004c3880140824fdd0001d0802408027c100ed288010034788000808006850457e88004cdb1b00026080038b8573d4803cb0584c008408004810296cc800608013270012088036080933b0007fc800c5b1aac001cc11fac003209ea67300000880460806e3b01a634803208021fb00081880420801fa50024d48024a748fc001e4bc560004c080149f1c0db8802a0806ef9003024806009873c00320804c5703a690800608bff1500002c8030079e9400a808000a308000e50e232500d0105b340266082439d0002188156053734001e0803871005600810208004eb0ad0cc81e00c24ee3000004815c083758300008c800c0802753002c2c80460800745149fa080300a3980004808070c700363080600815a0d000630802a08006f101109480861ea250003602f03c003408054e90140dc8014080181d030a0c8064,
  0xa851c002402256c00200806da50190dc84ec01c44401f80814c5f001cc480720800d3d01bc28801e089e923000044804056c364002a08060bb0038e8801e080003b080086905834500060863ce90000f0800e1c6da4005e21e088002408003371f6f50809c08196990007f880203fbf9800a20816b3b001c4c80580f15b4000604f5780084080422301a6d0805a06bd3c00260800841007af0800a03009c00420801b4f002cb880120820bbd00041480964a971800140802ff500346080e41699280004080219500525080500803feb010b708004080eb0700055880060800be1003bf4804e02f700008a080110b01692c805463f24c00ea1d0df000ec0804faf009658804c0802a83028500801808013670b1c30801e01e804000e0ccb98006a080004374ccf480320801369047b40802404ba28003a18075c016217db4000060803c29067c5c80483c747c0032,
  0x802669001b18801e082fbc00f8080103d1f129c8022041fb8003c8782800038080017b207fb08040080005308000710778510044080543b00224880ca02300400062350c80050080159b09cba880520800ae501cd1c801a01baf0008808003350154e080c6080055d05439c803c075edc003008005e737800c801408001990280b4808e08000b50658c880800800971a962f8814a028a3c03a00811a3d003504810a0d4e30001e0801039001f3481da08003fd04a5a0811e0a2eaa300000c802c0800455004cc4806ab992c8001208013270efdcc801408079930024bc80d00800083a91154802a080090709c25880600800493080059300aa59007808355550000d880240800599461340801a09d6fc002814d2dc002a08016db00a098804808010af002448810401c030004e0804a1d0043b4803407faac001808005290c6b1c80602af96c0024080792b007a94804e081c71b000648810a08481bd00007c81800af7140004,
  0x8e7f400240812fa3001adc8024d00fd40012026fd000501094f00052b56b8400180806ceb00318c80140804453003e24805e0800db73456188090080145900a3c8803e41153c00ee08019cf0016e08092081294700037480160372300020751ab00070080254f0171f0804203f2dc011608003590e608081a404c4a8027a081b7c1000594805008001a508004a900c68d0154083825d000054803e65f98001d408003051239088060080203300c568801608002ab28b84c80180819b910008dc8006080032b2c12d0805a607f5c000206a37800a00800943007218802a0308c4010870983c00a2081e8ff0000f080140809ac70015b8800c09de6d5000010801208005db0241e48052080052900838881860d9d340066045b7000420804e1903573c804404938401da2c117001740806983003ba881ae03fa7402240801ae30011ec806001b2bc00422d5ba0001c,
  0x80039709cb6c805a083dbd70000a0805808e8d9300003080422730fc0158081447f0000c4816c0800c8906294c818e1b492800be2da2e4004405a9f4000408003d701266c801e080177b01368080080803367004970804084645000260c6b5c3000004826a04f1f001ce7057340016093f0450000188006101b5c00a808007bb5ad59c800c0290f400320800c07217370801620568c007e0c31380068080208911f99880460aa7b4700000c801406b6b4000c08353d50007fc8046080059f081720801208004494ef8ac806008020e300809481ee081c4390001a0822814a17002c41ee00801d4080073703872080589f8eb0001e294ad4016408015830020fc8010080aaef00021c802a0f4ae800120567fc00a208001fd03603080060332c40036024df80006100004f03ebec80200801e890012348022277938002c08008c3a0ab10803408003a10e92c88012,
  0x344bac00c068fd44001c0820851000d74806e81557000240804bbf01a618811408000c581bb408064086b0ff000078802608436130000c480880a547af00000c8038079504002a1d54f800882ef128003208020a10009bc810808010730918c48186080194500c18881ec18a43000220a682fd00000c802c5ee1cc001c080493d013254800c080ddab001b9c80de22e34800720801efd0152c480786e763c01e208683db00005080700800cf7653bb08006b59b9c0048ad163c002c02ac94001c080103d00791480140801c4f075664802406f59c0022080110b0090908084143898005a4a1864009689e848008c08005ad077cb0803608007db002714802e08009f7027b5880f0916cf80104087701700004080b40800d3f061868801c08323870000608120230820017c1653c8008408011a10801e0803ca2d018004e05a2e4001c08000f1080017b0559d50020,
  0x8041ef00380c805808026c3006dec804808000fb6dea2c80560809025000458800c17ffc00036cad9d4000aba21c0004a0802231000bb4800c3a8be4001e19aa28001e080040f019154802808035bd00083481d00f0c8c00400804ded001224827208045f500c578806c01aa5000c0026e1000e4120dd8002808000c1025db8809801ec98003c514cf0001c1dad3800fc08002775520008096080012521d8e4809e0801b41067dc8816e8eb5e4001843ba04000a3ac0f800065ab72400a243c8a8004e0806737002d5482de08006df0059f080067c0afc001e035ab800340ff1e0000c068d18000203d924000a08000ad16c5f0800804f1200024080509f004c788244080025713f23082163bbc8c00f64a4198003c0808329000480801a019a9c002e3a2c3000d2087ee7b00003c803c080006d1a86148008,
  0x80024b00cf44800c06790c011e08000c11369988086198ca40016579f0001a40800c7700fd08821056e068006e080274d03496c80280800833422ff480020808a5b0002d88046080007f03daac801e2929e0007408058f1000488806c080013770ace080ea08008711db57c8076196c2001100800aa90191008238080040910f59080185ad6e000260806a930056e48042080039716ddd08016080406d008ebc800e0bfa38005428b46000d808010854f61f0806008000c701ecd0801e0800dbd39879480180800463004bac807e0805245009a8880280430f8003c771000004808009892d21908078300000351948080f00809c35002a6082400800b8d60b2208092083096d0002a4801c08894a100002480120809f05002760803009e64000140357e801ea080472f033b4c808c0b9a0a90000048466081663f001da080a808004c70693308008080276b0c8500801e0800827719d8c809632eb28000ab1042c0020,
  0x80ad450040b0805008003b31b0df080660b9194002ecdc7e800cc080009d0776d0803e06dd74010012b1b4002c37da4c0018080ef7100688c801616d82000320804d9b0038548070030fe4004413ed7c002a02f0c000ac08202af0001988116c12074005269739801b20804ce700d0b4825808001393a222c818a082f90300027080320801bf70054ac800c04048c007204715000224c6e84001e0800259010fb0804408008bf002c3880281127b8000e0801f4b00264480060802ae300343080460801f4911e4dc8036080b5010001f880ae080017b08002830130a5014008019510009448106080006112fed0800208157190002fc80707e28bc003608006a310d8e080680800fd90051b0816608006bb0022748122080120d020f808364080007f08000c5301369010e054ad400920275f800280802a73000d08800e70fdbc00060800b6500b000800608038e3019c94808e0805d650046988026,
  0x1f4ac00060800cfb02a018802608013d90026548078c000040016080253101092080366166bc002a141ae0000c080240b00121880668b986c00a8573bdc008c4846dc001e0808fad000238801e0822573000afc80a80800eef0053fc8078081e4eb0015f480a808001cd0502cc804c080279502805c837a0800301032600803c8b9a68001e25fe1404f62488e0001a10552c001c0803eef00be2c80aa0800175109ba0801808093c7006b908010080836f012990806e66127c00781be18c002208175f3002340802a080041900933c803008008690d6e3c803c080001708003970fb76d003c080667d00035480260c49f0000c085cfd100005880600800283015538803429121000360336b4000e08025e102aba880c419ce00007808009a9003f30865a0ce0f400300802b3f00fc0c804a388b8800ba32bce400340801733004704801e08007cd33d6508062080f5c9003814808e,
  0x1bdfc00420800e3500a438801871451800be3be26c0012078858003e15e90c001c3c8b2c004408000e5020fbc802a025bf8002eb6b95c00fe0801ad51e6ca080a80805a7f0126b08180021dd004d41c6678000a080081500a80c80080a0d3c0004080093506caa4807e67e24000420800ffd07a37c804e08000950e436080440974c800d007801800860808e6900027480fc1ee17400180804e350183f4809a332190000c1ba3f80086048644000a049c68000c080033b0120c080120322a4000608074dd00dbf0803c0801bd9000888808a080099b01530c802a080135d398430801e080024b0800371019c75007e08000250f92b880aa08002e702f7ec80b408000f11816048138d0c52c026208050b7028d2881a60802e79003314802807af4c0054029d3c014408004430b99dc800c080060701676480e0b9b4fc002408008c3072e748004,
  0xc9b4a8008c08006fd01e1d080700802beb0a4eb080d808002a58208c080da1b869c00180402440030095ecc300001480fc08005b33a0f7c812c0805c890007848460874fbc0002080149903c86880040801c3d0016e0805008041e70055c0802a080003d08dbe4c08208003a9006798823a252024001404cb44001c080222b04a16c800e07b4480028080150b0fb328806c0801e2b00555080180803d33005220807e3f6bdc005483355c005408047cb016d1c8002140d70001e0830ad300008c806c512bf400ca0823ec1000078800e0851083000344805811436c003c25941c0008b76b1400220806785000390802c076d78000c08000a7080040f02882101ba079f8c0060678ffc029a0918f8d0000188006080019904374c80b60800d3f21cf4080e80803023000630815e0c13b2d000004803008002930207ac802e2341f8000c0c4fe0005a08001df19ff8c8246080105109ba608002,
  0x4482c004e0801ddb001db880cc8292c0006c0805c09001ba8802a0961740032080092f003d30808a01ce44000c080160f003c44802e080179501fa28802c225910003011201000160ab92400300805507007bfc805c11392c02bc1996440024080dda100078c80b608002cf03f700800c8526e800460800ce5006c548056080046900341080425922c4000608000ad45db2080be2c13fc006c08009c700360c802455707c00ce0801999000d4884f00804ea100dd28805408000431a7c60806807399000060edb9c000408000a7069894805007cdcc001e0803f0b003fe0802808253450003908074071248004208010030029bc806a080066508006d900339100680800139080024101294100060803379003ebc8034128c4c003c1a613c000808150a3000d0c80b81323e400363e84e8004a024adc009408028bb0882fc802c9f529400540887d7300005c8022,
  0x800dcd03c8f881b408000ef0578a0808408006c50af63880080529b8001208012c100131c813008013ed23cebc83a808000f10cf204802a05a5a0001e250044001208630c50000c0802014d980006c0800ae5023bd8801808011a50015e8803008010391195b8801e082388700008c800a1307b80026080446500050c8082638ce8010a0808eb100056c803a06b5500032b266fc00fa080015d024fd8807e021e7c003e01d1a000465cb32c006208010f3003a1080180872d57000160802a08043f10008248012022aa80078b6c158003a71945400a494fb7c03647659b400f6080eaad00028880c8080048b075278803602995c001c080013708001a50657fd00025af97000340804285001d588068c6f848001808001510107a8801e098035b00001c801c080042d06abe480c804810c00ae63fcf802a6080c55f004a5c81662786700018122e800006,
  0x7e98401160801bef07c17885980804ac3006a3881b608001af11108480121747f800140801bd9006fa0800a08013671899fc805401eb4c00440583f4001208026690017d88054080c92f0065f08006a0dca400160801a6b038ce880c01d09b8000201c49c001e0801e2f00f068802208020b10adb1480782eb48c001e08cd6b500004880380800fa7001e98807e03262c048602131000e80801f7b0cf4e081e20800eb70c28fc80481820140018724ce40024080a8c100077c806a403800008608011692c1d94805e080051500850880980800bc3002cd8813e0802f7500421c802e080038b0d72b0800e0804b7700923c800c049034004652a670000c0803a6d002ce8807e082593700075c805a01a058000c0f0c30002a4f4634001208004ff00598880360804c7300894c8054080aced0002c480e0080d4150086e480880955cf300000c805608016e5155d6880720802fa5005da4816e,
  0xfb55c002008003f5449c748112080028301e1b08042080049314af3c80d2044688003e0802359127d2c80960804bad00b8c08006080006508004b1047d9500360805d67001aa8810e1a5a6c00600ba175300000481da080b3e3003128807011ad680060080001d087f7880301738680038080107b0037a8807c085c73b00003080061ce66c002c08008530080ec801e1606f000060800f4f2f94bc80ae08046f900cf6880e20800a1f133d7c84640804f6301736c807c08016d900a92c803c08000ef0800125023b8d01e20ff1280154080102b24b9a080240800035062e088026080179f004274802a472fe80028081ee57000078808cbefa50002a315ebc012009289fb000014800c02992c003a08002a1057f308002080165506be0c80642be7140008081110b0049ac8034080069d0a55f4802a0800be10427f8805ab01bf400380810cd30003ac80640456b4003e080011b015890800a08048e50009e4806c08002b303ff848048,
  0x8003fb13c73080060832f3900068c80cc0800a130039dc825608001fd043620803208022db1098d4834208018df004aa8819e231e7400d80802abb0006c4802208003593d2498803e0823bcd0001cc801e31f8d000ac080032b1a0b38802a08010a30bf04c80420809d970001e0801e08036b900189c808a0807bd30016b08078080a9870008a0804a08003a9007a7480a008fc1c000c0853a410002f4802608005cf00ad6880c608014d52fb174808a0813c0f00030880340800fbb0014a0803c07ed3800720812bd50017dc80780802b69051774803c0b5bcc000e0b51c0000a0800bfb007734800e0801d9f16ced0800a0800a219913d481f40800125080045501747501fc080b21f004164804e08001258b9500803c080065b007d58800208002a112bc548004080035b07c134807e0800a13047b80803208025430bb68480580ac1abd00000c82821ab1e8007206cb340042080006bcf8a00801408022e10253288030116c98002a0802bf30043e4805408506c0004,
  0x80063d1a5ba480106ecacc001a08092410057f880a20806809000cd4821c080bde3007a2c83520812547004818802008002ef06fcb880c6080279d00208c801211a8c800a008003f502ccb8803c8e062000903293400062084016f00004c80340296c4003806bbfc00361a219800040a9770003e0800199024a54805808022a3001014800208f980001208000ef0800223016c35004c0805d5502b3bc80081859e4001c06f7d4001839e19c009008035dd0247a481da08029a1010d58836c08000a307c0e0811c08009efd2df888012090496b000014804e08aad0100003880420e6494000a08004cf00633080241302180014080008b0bbb208028080099b2a6570805a34c95c004a2c6288001c0800acf003db08026044c3c0046080862f00304880a40801c2d003b908024023c080018133b88004ca226a0002c6d4738002208004d50198e4802a08002cfb116b08020,
  0x8005ad002d84800608015910fd05080246e70a80018083358002c5e406000780801a6b17413081360849b0700020480320f00e0023e2a918c05d26e4f80001e91ef8c0012086ea290000a0807008005570cffc0803008079ab0050a0801808005c90e30108012080098906fb348024080016104e4d4802a08b470005008002c5294370800a08081df0097a48026110bd0006605f6cc002a04d27000160800449047a9c801a08000355708f0803ca42f18009408007d3d7bcb080e60844df5000034801605ef38017c026de000fa080022d04743c81b856368c0012441a1800100807243006618801e023d3c0026080010701c870802ea0991400020802c93013b50803408003d7130f0880300802cad0798d88048a1611800980816d530007e8813c0a947003420f77f40008080099b0031fc80125c8ca8002a080e663003874801c0843d4500003c8008,
  0xff0a4001601fb30003205f29400a0039f6c0050080059500e86c8048359494019808001b101947483dc0800e2700531c83ba0cac8000120831ac500021c800204a968002808515290001988006028ddc006803a1b40024080060d007f2480b803120c000c04bc84001404e9ac003a0806fcb0027c0801a0805f7b0097dc80a648dd400096086fac0038080018508003a102f6fd001608004cf017b68800208077d5014b9480041c0d640068081a2f30000d48024080badd0077cc80ea027c80007808001e70221908192080594b00fbbc8684dad85c011a080017599613080060590ec001604291800140800851004d9080060fb584000428cadc001ebc65800048093e239000030801808001cd15dd40807e08018f5045b34802c151fdc0016080bf8d0012c08054564fd800120800641002d24807ea53b28001a080363b002c148004,
  0x8000c709f24080300803367037c20800c08017a5006888804e0802291019fd480660800cb9006360800208192e500235c80482df6dc004050943c000c08078bf000654805a0800335396480801e62d6e400500551cc001e0805dd3000a28809a0802fab0007d4801a08000676f68008016517efc002408aecc100002480ae71481000029b299400760802fcf046d4080420801dd7000ccc8020063cf40016081c47d00009080024913d4006c1140dc001e0267e801e00800a7f003668801208002870068ec865e08006a1081498800804d8b800be0800283009c8480060fe70000b4466ed800300805999000318804208017e90025a4803c080033d130644807803c6e40002080166d0c8ed8800c080a04f0050b0804608004432b5bdc80260800b891ec418806408000ad080010f1218310008080b2d300538080780289900018697d20000c080872f0033f88004168e40002c08003f100ec988006,
  0x8a9a2d00001880480c4b48008a0800065080008926c13d003e63e968001208003fb052b14800a1f887000201370300036888814005e080024b8530c8804809f0780090080a6cf00079880380805ea500038880763a506c00121603c800360891283000054804208008f5092fb8800808001eb0eb318807008001fd01993882160800dc70044f4810819d58c005008b1e400600800989008edc800608011a101cb108048022a8000600801499004e4081e45e3818014a0808fe100921c827e0800a1f054038801e0800277230384800a034968003c046aa0003c01beb8005a080baaf00111c803c075ef400200253240024a1a5b4002e043068000e24dabc00180801387002eb480105797ec002c080be7f0001948016080116900c4c8808c6fab100078035fe001020838ce900004c822e0800301080031d008841001c2cf1a8060867e838001c,
  0x5dade4026a08f0e000de91c5c4015a0dc0500062090e9f500004483c01b97e400280800175052f8c80320805135000928804808002b3024b08800c080135d062ef0800a2f8ac400320803119001618803a080004936ed54801e08004c700a398804e0802a8b0081e48002d2fa78000401a700004e52db44010408006d383addc8046080353b006d50803e080014b038f5c80580801c8d0028ec80d410999402580807dd5000454809008004098ac8e4800a08000ef08001c90e005900180806f7d005658801e080017f12f93c803c0802027005c64802a0802581010260802402faa8002a080134900168c800c06e2d4001e03c6f000540359e80038080309504e478819895e018001c0800c9d0013b0803e44fac4006a080009d050e208018bb8ab000260800e871f313c8094031c5c01b20801241420fc8802eb19474005c0814cfb003674842c07f534007cc474b40096,
  0x801c8b0402c0818208021af00247c841e08018d902e50080b03e7a600036045f1c000405f19c00060801a4d0062a080ba41ebb40048af4c6400c6486390000e081827b0001fc801c080febd002f0480140800f4d0010fc80485ed48c00c408002f90156e48026080bdb300169080340801c4504c9c8801408003730384a0803c1093480234028c4000120800f5b0586e48010b90c34002098ad64000aa832e80030080af430003188150965ec8031a20e82c003442cad4003c0813c1b0004ec810261557001ee0528a4003a08000c103a5c0803e16511c006a080028d521730805c0800e4b003e088012081db1f00034c802e080079f78e2c880067cfe0c0084a10b8c003009458400962a83e8002c1d21c0002808012292f1f308012840a5c0026023000003c08093b3002738801871d4580042080008b080009d3f41d50090,
  0x8040310007808036081263b0002c4808610000255937c8808e10cd04004a037828008201e1bc00860432b80028037878000208005d505210c8052030e1000120860aff00003c802007025c001c080008b080013706cc3d0020081801300010c8262055830007a96f55c0030081e38f0000f48016080415900b670803612cd140024088018b0000848006203af001020d77fc019208016bd168bb8802a080118100377483020800611b256708006610504000c14968c001e08000c1057fd0802202ff64004e0801bd11ef5d0803e0bb45c00be08ed58001a53db6c002208012c10027c08078080f8c900033081940801f0d000ad8800c08003b93b4f7080580809c01004e608098080011507c51080c001bc70010c0804cf101e8e8800c0802a9705928080204081400004132dc8011c082a23f00010080fc08020290015c88006020b0c001c02badc0042,
  0x80984000180806faf0086908084080008908001010ecd09000616c8bc043cc4224c002408023c5004704801e08000a3b8128080d408035c30184b88100084325f0002b8805417fa3000b0ac97f0034e06a0ac002807bb7c00120e6f4000240ef298003c0800bdd5c7c0080369878ac000823b6e4003c0229fc0036081544f00116080460800d3d013c5c808008051a300827c80700801a11000f6c800e08588800542f1e50017a29500401180802ae302c664800c0c21cc0032080321d016eb0801c0800061259ba8804e1000071a4610c80d418932c00e88f6b74001426d4cc0028b722d4000c02eb84001a1b904000340800eef0132d8805c72d1e000280803f7d0048f0804a0800e2f0011fc800a7fdb08002403636000240801c3d0044e8800219478c00880b013c00d40b624c007206c26804fc,
  0x805723011e94847e112350004e0eae94000c080254b009b948042080002959dcd8806608002b3139bb480321522d80012080201b002d14800a19f5f0003e080f11b000d4c80240804d1b00040480047d14d4008c3be83400c4080044905859c804a023fb0005204865400805fb88c001602052000180814dcd000f90802c16440800760410dc01d60801505001b80802808005170c4b3080184e2400003c0808fef004368804e080bb6d001df4805c35c4dc006a23712000b40824995000ca8800c0b42a000082ff8f0003408054190003a88024acaa60004a33226c01de08139f10000f08140080094d1920d081980801741000e2081720e2404008608c1b0000a0582cc00200cbb04004008005a7003234807281d9f800b6042334003a0aae6800620804a8903302c800c081075300011c803a07af580044,
  0x81a6390008f4805c073dfc003c080a74d000334803404d8d4000608007c3005388801a0800b4700194c806408085cd00acd4801e08036ad000660808c3e77e80028021a68005a09dd18100000c800637fb1800b408015b507ebd080300fb3d0001a0e69d4001c057ccc001e0ce9e8004e08000c108003c70487ed03003b300400f6080c595000d80803c080c41f0001c88032084d94b00010c803008025cf040744802e19df88001a081fe490000ac806a090f60014008035410357a0837c082387b0001f880562dc974000a1d78280036081480f000f84800208a53800462ea10c002c08210f1000b0c80280fc384000e0651e8006a08009e31b67d480e60818a87002048801e0807c1b017d6481fe08015110075708246080032b06278c8022081e99b0000c080302699a00048049410001e0808c9f0029c480240802903004ca4802c2c86c4001e0803aa9032ae88096,
  0x806ddb0003488026028ebc002e08000c103b640802c0839997000518800c083916d000230808e08000d352a43c80ec0800c5f00f89c807e080b0fb00062080d0080298f0234c0816a080843b00059c82860a7b200108082452f0008108006080013900d50c80020801393004fc0805a08010a50de9dc80240285d400e20805fbd002100834808e1937000030804201f55400120800593048e58806808002830b4db8802401bef0002a0800d1305d3f4808414145400128c89300018080063d010100802437557800d0090e28007208026ad003ccc803208000c5249830801008009ef0068d0801a0800481027e6c80060807a0f00e2908012040c9c0016128d60008a08041770004a480cc2d3f5400bc08000f102600c8012080cf370016e8800a3b2e6c009608012bf004a58801e080553d008394825a0800c95005ac881ce080035b5a15d480ac080539f002ed4806205011001aa08013df09079c8144080040f013e7c804c,
  0x801a870931cc80902c8b440184080018d02c22c81080800301c93f3c8014a3e12400060b1ee00046080c7cf000744803008062fb00624c80a40802443011a4c815c080971500341c8324080011903a27c824c08052ff006c4c80420809e23002290802e0801a1701c38c800808086d7001114802808250090000cc801e0839e6b0001388008b132a80004080025f00f9c0802408016a9000f78800e063b5c001009a70400080805ca700040c805e063a5000560e9bfc0016023028002a0860dc0024213d44002a082f0b90009d8806c0862ebb00009080240e6148004e03ae8401aa02902802660b41c400b408066730004b482fe128c88016801dbf8009208039cd00149c802e0d3428001e0f1a7c0096082d70008c08016f9001b588034563fd0002a01eda40006152f70003208039e501a3248018089d07300005c805a0800fb50036288010,
  0x8cdb88000e0801eef00859480940800955002dcc82a807cd84001e09efe9300000880100320e8002a080222506a6448102080102b00495080320d1abc000608003e513e500800a04587c007402d9ec004009364f5000024801894b8040042541770006208001a55d5b54801008001f701502480140480ac00be080061f7e9af8804a01a23c002a019ae000ba02c4d4002808002c5073884837e0800685012f60801e4bdf1400260800ce30a8ff8807608019930732e4802608d3a0007c080730d00217880fc02e830042c08001cd03e29880f008000e50476e8803e2ecfcc0012c9f038006a080a9fd00548480020800a2100ba4080300802ccf05caa080064d50840006049f48000a08017092898e4804a2bbb20002401ecf8001214d4cc000608145cf0015f88040080103f000dc8808408000f1080013901b4e100bc040be800840803bb7000820808a,
  0x1c09801d00800265046f8881141900f0005e0806c35000bc480602c8b84000c0803dc902858480480ac89e700000c80080816ac300092c80120800b29006ce8827408002090102908056080026b0bcc6c80244ecd8400161050f0001e0801fe700831c8044080321500ebdc800a0801c4b143688801e033414002008003e504724c83a2080603700d358802808002a100b8c88006080134904e14480360800fbb05d6f080144acc3800a043930801401615b8006a79cf2c000c160134002a080020b0aafb8802a080016f035f6480c60715080006347184003e08256ff0003208028080760f000690804408008db0042c8807808016af0038f88018abd0a8000a3b367c00080831b950006f4801cbfb9bc003608143230038a080ce0314b4000c04eb9c00644fc82404a60800d7900abb8801219b2ec0040087b28900006c800c0800c310c138c801e467a6002f4,
  0x3edc18003006ac9800140800043080004913f6a10018085c7000640823da10001f880365fa3cc000e08001070237a0810008310c7000120801a08001b108002090146b500c4669f5400200808209000ac48070080161b023e1480082f08e400ac121b5400fe0800581083ba080966155b4049e0511a800fa0800ab5026bec8032080279b000fa080d20bc7dc00404ec6fc00082a68e4000c08009f5004e8c8004080b6db0002dc807808032b700e64c80429e10480008080033705760880060805ced00205480340a7f1c000e01a948000408008e1014670803e080341901933480580806179002154801a12c6d0005e01cd4c00cc0800161a8597c809608000e50950d0803808000c1080032b04a8a10006115dcc007e0d6e98001cd4172000a2182e14013a0804b77025c48804e080055d474ecc80e201f1e800f0055a88009208004490ab13c824c2dcbb4003a,
  0x1a23ec00260834d6f0007a8803a90549c00363f5dd8002a083be150004448006533748006c08000ad0a5840800e4af75c003a310dd000a80800f2941eaa0800c1398180020080069d191d6880284072680032080532300065c801e0801541045778800a2fafcc004e080a0b500331880023b2ccc004c08008f900591c8038af3ae400220800d03549738802403eb5000060804d8d003e9480f0219e0400200603f40034028ee4000808cd74001e08044ab006af08078083861100008080580c6ed00048080961f00684080080809bcb0083908040080011b06a5308018070380006603960c003202107000b824bd6001a013d120055c83bcf80014080050300bbc0806008007db3de80080220800a1301a6ac81c405dc34001c0805cd70065ac80b608d55000040802fa505bc0880500804289001cb88022080227509264c801e,
  0x8003133c3704824012de8c005e0802d490039f080180bfe800020082640001c0801d750013c880240800b6f9963c0807eb8662c00cc080064706e274838c08013f9033a34809c6625ac00f6cdcf9000040800d3f02bd28803e0930c87000014800a6b4f18003608354a70002ac80964848c0000608d6ecb00003c801e080012511acd8c00e080b91b0004b4801008000df0800107016b8500120804787022788814c706e8000040800eb70c6f18806c080002508008cb068ee100443b9f48003a03cc0c006e04497800700de19800120800287080031d01b0b50032d2416000e8080037108005b300d4d1003606f3b400181401b4002a05e560000c36016800380802e6f0042588016080013302ca24801408010e7380dc48022694c800008097b1a700001080fa27dadc0002ab5ee8050a17c93c0312082d57b000140802804e5700026081a1070008e480220802921001f20801e,
  0x80013d0800469024bf9015c02f5c000ac05b15800080818d80046080019102b3748060085e9c0182174c880256080035b02df54800254e45800126d68ec00040800f31001b84805c08000e3080018501f5bd000a0800dfd052320806c080006b080015b1a87e90048080002b0bf3b881580800b1baf24e88022088bfc000608004a30117a880060800955001e54809e0801253000d9080d208001e702bc1c803a08020ed0b0dd8800e8a41e4014a080079f168728810008007c302c80881880808243005d68861e08356e90001248016b9a4b0000e63bbdc00061d1f2800160efafc003e08003b90044e0801c0811705002cb8803e0bca9a9000004802202f2f8001e0a75ec004a1e4c28004608022f702ab04800c0800c2f003b6480184b9ffc00024d8780003a080e32900039c802021587c0028085853b00003c808624ea10002204377c000205309800540803b59027680814a,
  0x8030a3000c38802e0806593001f4480260800eb9015d4080305bf22000ca94a70c00420800b5777380880780e5ba8000e15104c0214080637d012d8c819a0800a7bb38360803625f55c001eb0af580268118998039c08022db012f9080181e79800012039d8c001e080986f00096080140bb7d8000c87f3e0002e08194bd0015fc806808000c701a9fc80420800a93615b50800408016f9003858805c0800b3f044e1080d808005fb00dfc080340adce803d4082050900013080342ba4d80014081212b000160801e0676e4002408000c108002cf01ab1d00760802527000750806880d9e0003a08000832082e48248575c6c019e0800b47046720809c027058006a01e7440012023430005a0800751024924802a08021c700115880800197c8001004f7280036080396b00798c80365656b0005a08029e3001c74800801d2540040117444001a,
  0xf4dfc0058ba40d400d29d329002e208027e3002454802c150424050803273c001e0803bf5009b88803e59101c008a0801ec5008b28801e03f1ac00120800239a096788040080052907012880420800e7d043fbc8044080169f000fac802e06783000440804429047a0880580801127047ce880260e6cd4002804062c00320800be9002ca88016080033b00d05c809e08005d50067108006024e9c0018c9efa40006128618005a19759c001808000a3246b3c800c1e3ebc00fa080375d0066a8809e350bac03580837dbf0001ec8038060ff4001c083b47700006c80aa081862900017080360800ae52a936480640801c9900258c823a0827e410000a8800c17a270001ed77b6400260800241301978802408282050009e080180801051004910801c9dc4e800440800cbb10cc70800608001b123d2e4808a4512b0008e080aa6b003054801a071d40006c,
  0x55528002202cc34001e086b60f0000a880180800ce304a3b8800601ccbc00e005cb6c00700c3c6c001805dccc000608024050011d08018080009d54a020806008001610180608044644c0800ca03096c025a08003b925bef0800a08009495c4a14802a080018d00bfe8802c08085cd001490809c080176308fcf8801c07ffe000fc6e58180086080069d00774484de08044bd003ba0802608189ef00056c80300813dc5000334803aa23cc0001a0810da700010c80040800d3d00264c800c082f7430001a4808408001331ae434805c08041ef0087f480e2080007108000b507aaa9009e08055b10014fc819208038c5030ef8809009fde8003c0805e390008f0805e11417400380801e170037c48006022268004007f6c80054080037310edb0802008005db9e2eb0800406361800060811c77000bf4804e080092b411a208036080bd9d0078fc804808008f9076e24800e03b7580028375468001a,
  0x8001a5014630801e08060bb00108480220b21d0001a0800e7d36005c800a0800a61007578802c084220b0002508046351cb4007a062ed0000c0869cd90000b880d22256f4001008005d510ed44801a08011ef0064c0801c18c6480078080248500448886c808017c91a6758801e0801ec7000a4c80222120e800bc0838c3300019080485800002c10ab4c0160802e07021294800e08009251eb8b8802e0579b400180800e3b010434805408002d70c654c807a1b6c70006a08000138dc96cc008080510d0031cc802853655c0006080dea1002250801acfab5c00960801db30014f080780805ba3013600805a0800dc7022dbc805808002699b62ec8138080788b0008ac803010dcac039003062400c608006831045e080480802d1f018c9080aa0800097023014808408002a100d85c822208001914fd7d0802401b2f800542ab9000018073a30003c0800bdd0020488030080fa0d001f18805a083a38d000064810e,
  0x8078530001ec803622c44000020d5d8400301b87c4000608002e3007f9080161fa00400260801073030a28805ab55a340108234c1c004608008ef00b2f8806c080016fd59990815807d200022c080028108003fb00bbf9015264a23401ea0f0d50001e080036d011a84805609ca88004070b3d8008603c454006a08003ad0148f880b008241e1001238802e080239500c864802c0802773000ae4801e08005030047f88006082782f000104803408000e381615c803208fd3f7000040803c01c268001008114dd0006d88032080792b00264480ac099b4c00200806cf50065b480b2d630f800300e9a1808ca08018e503d8cc8036080010f1237f8805608020e70009ac800c080028300d91c800a080019951063080a22b85dc001a0803bff000448800a1c61f400900800515573dec801a08006790276708004081ba0f000a98800267f094003c1b1c2400120837e5f000188800c,
  0x54c54000e080037103e60080120805777000a4c814a0800c310017f8803008007bb0d05e8800406cc600044086708046c0816307000180801e080a76f007c4480120e6a60002009830a1000020802e31f9d4003e080b33f00024880100804e350003a88002035714001802889400c60805b9700473881c8280ce800662d5014007808001d30742348004080121d022d7c800eb68928005e050db4003209d300f00000880940823471000a5080f24ab4b401b4c2751c00960800283121db8800e080019907920480a6af3b300078c8022000d8149cd0000eacd00c002223fa90000808003df00b68080a00801cb7028140812003180000ec1f454800b20821997000144827c0800821002b8c8036d9d16000023c7d840012080f7eb000f98806008b9a80036ab459400d805acf4000608015bb001970809a03b64c0078,
  0xca65ec031e01f928005e0d062c002c0802bbd00269c80220fc870000806e320000a0806c5b006b94804812abfc000208a5cd3000038803602d9940016aa96a0004e0808b130030e4802c080031d00617c80820809ef9004db880240803d1b038ee0800e080003b080004706e87d000a08fada1000030801212456c008c0800683014adc819c08031f7014e148354028ecc0008656504009c08001eb08003d7024c1d00ba737ea8000a08001b10498fc803848d49c00d2083882700023080d00800a7f01f9b0825a08012fd0db7548048080026b0074b4810c81269400120803a6d00ab30801a0800f29003b5c801c080a67300027c800c080065b2a5a0c801865c94c002a0807a59007698801408014b1001ae0801c098b8f9000018803e04504c0012080139d019d3880d24d9f2400066b3648002802590800500802527012248818a08008a52e7e2c803273817000ac080018504864881fe,
  0xa94581000008800a08313690000cc8042081600000808004ff003290803c4014c800100809737000a9880440804a03000970801208004c7048f94803001ed04002a080224b005c08802a5c210c00240801a7b0ae3dc80d20800da3002488806008012af022b988012032edc00100800035054714809c07152c0044082e4270000f4801613cde800060347c400260bfc3000108c0b5000502fbf30002402b8680334020d00007208002cf33000c806208075b5000fe88016042e7c0042084039f00025880083a06a80028080016108003fd00a3f9000e080dbcd0007cc80780817eff00037c8114084e0cb00007c8088768c3c032608011c331ba7880fa08004fd25d58c8054145a1c00540a2a3e700000c800e029b48004e7f8d0c00543c7fb4000408000f1043e24803c08001f308006f100c0fd000608677110000d8803c01d550001208064270147fc807e0800a8b03e4f08176,
  0x809e87000ab0801e080b79100a32c806c051aec000c8f6e140024080de1900012c802645b5700034d31508004a0e599c010c080091d007d1c805cdc27cc004e08005ab1a0ee880306ff74800220b153400142213ec008208064150085388050080025908005a7007799009003413800340800713002490802a08d72c0168c1d10c003208009c7087db8804c301b90032408908410000d880143722c000060803bb7005f6c800a04c6e0020cd0c1d8022e0800a7b002684805a08012530099e880280800cb3631de8802c7f2df00024080062b61f418800408000350c0f00809c1c34280032081e7af0009ec8054076744002e08000a3057c60803043e600006e03c01c00880de87c008c0814c8100282480760250b0003c093c48003e08002dd00c22c815a08004c100aed881c2080823f00747c80180800bb900a16485e208000f10b9eb0802c,
  0x8042070017c080160202a4010e080955f0004f8807808001a51054388024080038f185f4081b00800ad91b93608096080002508000b51d568d000c075c3c002608000a7046690800c08280800580800053080035507186900980803d43000ff882f416c3f0028208002392a9e8c814e08e0cfb00003080fe0800fbb0094e480600e11b40022080061f00c0908086080023b00650c8042080359b0050c0802801a670006008003cb08005cf0062d10054080023908003a1008c59001e080236300bc7c8036080a93100072080aa083c1ff0003bc80608bcef4000408053e9016d948024708cfc000c08505cf00003c801208000b50162c0800e0804c7f0010e480281068fc00c00800a3d05717480120800a132d83108012025bfc000808022a3036554801008012b900357c800608000ef010ef0806c504018005c08000f101d740800aa04d6c006e2c5f1005623d61dc015e081bc3500017080eaa93754003c0be7e59000004809c080144d01bc94802e,
  0x68bf4c00d0080137b00201c826c0803feb0033f480ca080011567b4088012084a18300021c802613cd7800040800dff33e8b0804805c2200014d52e280040080031300c5b880989dcbc80118083319300070881a6080b76d000574835e0801e011413f08042100001108000677349ad002a025f68001a08069df0044cc80180800ed5001c648010b7bbd4001a0804133018c808018ae7150002408000f1688a18809a087a6cb000054806808014d500466c802e081848d00172880060a63140150080032902d5dc81d003ff8c004e080443f00034080100815c950002a08038620f500018080258100ac008078150370018a080123701d60480120d7e38003c080004708000610a9ce100a4339098000608010c90141f48162080493d0139d88154080008908000ef0505e1027205e31c000c1ea124000a08060ad002370803808000df37d6e08010080559700090080a408005bf005e28808e8ccae4001e08040a90045608050,
  0x801345004b2080de080006b037a3c80486ddb54006c1328ec00180fae34000a2cf1d80030030768000c08003010298808080080337f02308080660805cd70002cc803a08000ef080013d17c041014c01b3f8003006f41804060801cf303108c80f00b40cc00420a6188007e08017f302766c801a045da800488499e8002808011f5001de880126c186c0012080457f031f80800605b6a4001e03313800780821c950001388018084d9a10001c88050081219300117880ae042104003a076ea800862e234c023ebe4d60009208047170039c4803605a6b0002a080102500da0c804003b424048e7e932000b408001fd4b6bf8800a08000d3080011504dcc5005c81a0fc009610ba40009c086a457000128802408000b308000b5017741001c399f780024080007f0653408036112eb4000c4c15d4000604e75000128dcc9c002c,
  0xa0a0800de08689b700002c80880800de500378c800c0a04640024083621700009c805a215aa8001e2ec3bc00860800ab500368080f6095194002e0800af300f4f8807e0812289001464800808000950c4bf48010080024b01077c803603132000e00803bd700052086840800373008228801c0801e2f0b1ae08048080011508007d30116710008081263b003500805a276b3c00043e16cc000c0256bc004e081919b000570803008001cd016e90802a5559cc0030080279b0151bc808609c215d00001081f8866d80000a1221fc002a0800049b00bf880500800f95003548801c081b4000201000017080004f143c01400a08f7b400480d33a40092032d08000c08007db0065e0800a08000c50fa35c802c0805e2d00eb7c80225ba2b0009008002870800751005e510042628a34000608002ef0204c08074080236300c8c88082092f7c008a8ff94000023d1b3401900fcf6c009e,
  0x80684b0002e0806c08001d3080035f01c1f9001e0807fcd00b074807e19f7500028744cc0000204a7f4001c0802fc30305dc812608004a904b6a880fc080144502b140814a0981d9500000c80300800b93004d048096926ca00012080022d00c774802a08002ef06f768805ca47470004c0ad1d800f020a7380014080a97f0001908388554340002608037f7052d848028264a7400b00b4a0c0028072da40002080006508001670550f100184bfa400060c8168000722ce0f400ee033fc000200801079007280836008021fb001e40806008000ef08001510b1a01008202cd0c00180823d5900063c801e33e010002c080658d00959880be2dfeac0048051654000e080f763005630800a0838eb500027c80060803d7900ab30803c093528004226febc00a208001370800665014a9100480801c33093f60801208003b913bb348038083a8530003748040080fca70003e4801208c7a80020,
  0x8009a90019c8800804484800240800305011bf080b8623760007408049b500063880a044857805186ccb0800b41314a00060080e257000b2080580800337215f10805a08006a1b71f5c8134080507700035c806c5a7a14003408017410169a4802a0802db504620080c81f8250001c080002b08002092396290020080340f00c568801c080035f0111c0800c07e1c800243d5ba0005408004490294a88030082e7590000788096093f6c00660801c550064e0801a08027370ebcfc80de04fb5000480480a0001053c1c0000207441400180725d40082022ed800d2407db4009608b7b8f000048829408028db05a45080320e92cc001e69f49000422cf1dc005a0800acf1cf95880d2471b84001611bd280276080063d03d65c8002088d7af000088803c08438000400800295080030500ed01003203cfac00183c7da4001e12c0100048,
  0x80195b041fd8833cbce58002b008083350007e0801e0812235000e9480720801af300a200804808023c503c9308024080001f077f88801408067ab02030080400800d853364808026080224f08561c801c1d022c00b624115000940803455004128800e08045af00078480ae090fd0001802d940000c0803ad5014f38800620a6d4001608945e90000308056096410100002c8004096e94003e886fc0016e080f0bb00076c82d001e10404440806b390072a4800a08014cb00310880501257b8001c01c890001e03384c005a635a6000f20800f1721f92c80b40801565007b94804c08009e30036fc8032361e58001004cbd800120679ec001a08039dd048d608040080184d000de0801e08317830000cc801e08526810001f8808a08021af006c84808004cfe4002208029d5000f908038123b200004080013d07b978804208871c000c08000b501613480ea08030e5001c388060,
  0x80a7c900020881841000011a25be0800e476b9400281ed53c003203e2d0010008001df016fb083a80808eab0015008080080199704fc00801201f70c0076027f900002080089f1c5aac80040800185080040f011cdd000805060c0046080055128834881e00808ba9006c18814c1aa1700036080314302fa6480340801e89000e4c800e08002930800503012b01007e08028bd020c2480340817e870000cc8042080377500f7c8802c08004c1080063d0067410012127c6c005a0fdfe8009a08005cf00fbdc80c608881d1000048801201ded400620804d830106c08024033ff805743d3a1000180801c8101122080540913071000048801a080189d00269c8028080031301d70c8008080091d002914801208006df0020808004080033d1b6fd88012080a24d00195c801e9f6eb8001a296d5c001e5a17a80022080164502e854801e022e78000cc381f0004427f2980012080136906ae1480480801d9f00095c82ee,
  0x9a07d7000020803c082f62d00038880123137ec005e08010a53b7b8880f007de980006196a7c002c0b966c0036083bf3b000068807008246b5000168822a08052bb0057148466080183504e0488224195490008e0802c8100b964800c080058100333c8084080253d0041348018ab315c00140801d8700121c8018094c84002408003a900c0c4802a08036530133d080580800013080002512210100061a3eec001a04d4400052080649f001d6480240800a9700512480320508900006080045d0186c4804c08071ef0029f4800c08000f10ea96c80e6103ef80084089148900002082da01bf3c035c0933c400183822a4004008015bb0236c480b601c41800d208092410002d48024080008b10d114805e0807d1b001650801a080090790b71c801c06a80c003e72fa88002808045d9031a88804e4773e400180824209000114802608631270000a080ee4024ec00ec04409c0042,
  0x80594b006ac8803808011fb0a773880167abd1c00426c97f80090aa45e80014078f200060272120007e080026b00da7480782bf09c00420800b8d01531080ae51f7540528219824027c8deb04003c08007270191548036080f5b7001e38806a08003b3017f3480de032f880012710e44000203607000100807a65000210802c08f10800160811cc5004bcc802c01f97c0004d29774002431db140006080815f0133688024080016f0375f08062073b640088081604b000f0c800608003e5015db080b6080060d08824c801c0803ee1008214801203d4b8006008004491327f880260800529002e0c8352080022d0381d881980800fbb0964388366080085dd60e84811c0b032c00220800af30ae300800253866c00164137300020080635f0002f080ae06b3a4002a293560000ab2bd44002a1961e80008077a880084,
  0x80410b00054080066d4364002408019ab02ccf48012193d880056ad9e4c00180a3064005412d96c00dc02282400140c617c000a080020b01ca10806e027ae400820820489000210811608000e5080025109057500960803bcb0007588198067ca8026842328801080800dfd1b4cc8815008399730004f880680800d3f10eae88010081ec3d000138803893a2380034081be5300126080123e3064007808007cd4d547c802c080120d05de0c8088081121300378c80a2083bc33000120801a03d18400361e07c000123af8f4000a08006b9015888800207594c006c0801edd09374c80220804a0300079880f80824c3b00018886be08025bd00603c8018080042d00f51c80140800f430010c4800a08001eb0194d08032080188500194c802e0810e770033308074080003d060548808814e12800180800337008d48803c0378900036080e25b0018fc804835ea94000e87f0b80028,
  0x80177700273480660266c001ae0284ac049a08006a31792f080a21d6e1c00126dcbc80208089b3800780801c1300103880842f6dc0000e4a636c00060802f6f000d18801e065cbc001008575110001a4803c020ae4005c08008230c8f54803a7b7848004a0cec54007608049ab0033488006080059f4d7dd480024f81480048085d8230000f8800c163760004208099cb005924800a081eb75001518801808004cd8d47888050080188f00470880cc633fe000b808d01b900003080080806a4b00032081dabe141c002208296806f608002a105c97c800c53775c00142181ac003a080032b02d708803e0804d050096ec801c08000bf030a5c8012084cd570000908020206390005e0800581004cec801e0800a990ad928800e11e274001808315730000c48010080d0e70001748096081dd37000360806812b1b00024033c5800241073c00040,
  0x28b88004609c5b2700000c806008893d10000cc805408000610800071046bfd0104081b5c30007f480428b70f802f2547aac01d60805e070044c883c6058d3c0030081f12700014c8010082cb7f0002c4802a080cb0900859880360467f4003874930c00300800b8d00336480100818e4b00062480560f3e800034685668001e080102500b85c803e080080f004760803a86ccc40060080018508003fd01b57d000c02358c002a08001c10800335024b41003208b51c0016082011d000ab08018b1c300001e33f81c00ea0803f6500063081b00803ec5022590804a080059500315481542ad38c051e08855cd000058802a0360ec001c01cb3c00207524d4001c086496100006c8036080009d126f18801408072e3000b8080300802f410272e0800c0409a80058080047faf4088809e30af3c001608008bfd2645080360803b7100321c800e0802987005cc880160800223080056500e935000809e2c40090,
  0x19a604002a080146f0c1f50800c08003df015c1880ce250ae400b48a79c40028080138103dfa4821608000a70f8da880e00821ca7000328804808091610002a88016080992900318c806e2fd1c0000612526c0034080049d060e648050083bae90001cc80040800e71075294805a7a29b000680803a150090e080400380a000ba0699cc017608068d10009408006080262901ff64800c0808c6f00080c802a086398004e08000b50800191034595005a0801ab9001e28815601b40c03280800c891470e480480605340164049604004c081dfd7000234801203baa8006605a984004e028b00004850eef000740804963000b18800c08013f900aa9081840801273002aa88144339ea0003801ccf0001c029538005c0800c95023780801e08043f900125c8048027424001c080085101c32c801208244d500121880ce0606f400f00800ec337031c806a7b8ec80008,
  0x8002a500aad4804e04641800d2ae7c24029275b340027608004071a5dc48144084b1ab0000cc80320800095047e18800421ae6000320830c2900010c804608d558700003080a40814e8b0023388012080060702623c800c0800679032344800a080add1002b68807e1b7f5c001e080044307d2e080020822f03000244807208015170b6098801e080132701ffdc800a1a2d58006008000c7080037701ef79005a607584000858ad1c00a00b08a400140203bc00fa2e396803802c276802027144740122080170f003dc0807808089fb00107081560b30ec0028270c540050353c84005a0805d3d001b80807c0801f6702b1b8800604f59c001808005170590ac801a080028d01493880186b567800961bbfec00540735a400221b4c50003c080095f065178815c6cd86000f2084c0f300023c82fac025580004080c2a7000540800c205c3800d2,
  0x80958f001e248026276350001c080069d032e38802c40f640000602218c009a052c80006e080041b0382cc800a080008ba09f50809c08dc7290000788036689a9c00180800d2b005e5c8024086bbaf00006c800e0a7c695000008802201dab40002054a3000049502c8004a1380ec00420800971222f1080100800e210010b08042160a1c006608011a134428080c60809e95001464828208004a901c7d081203ede100522080232700ecc480d808d9f6d00003c800e08001f303842080460800209028c74801255f890006e080ae130001b4800a080003d08000e310bc01001a08058270041cc800c082436b0002e4801c0800a6f00d374802c08cd13f00007c802e080022d093948800eb97bec000c7a5424003c1aeae400360803f4102e610803c066b18009a12d44c00620802593000640808a090334008e20ffd000142619e80036080968f00f50c803c0800de70244e480f0,
  0x8003c7006204803001e1d4003c080076d016af480120406c800540642c0003809af1000ca01cb6c0020083d0c900010c80120e7218002a2bf594007202f06003ba2ad2c400600801acf002a5c825008000e99fb1548002cfb28800460da48400301cf85400a20800d010dcd2880322deda401ec08ba6c001e080c3d30001a08004080035f009bb8803603494400244a34b4005a080c3b5000390801808003fb008880809208018a700130c802e080022d32670080060400ec004e0829f8002a0801a691fb60c800e0c8a38003c08059b300731080181a4440001807f79001060800139061c4480c6031668005a6fb964007a084cffd00017084e60a289c00060800fd900a748802e0376a40048082665f000d14800608001bb281100800c050118000c0803929028ef08050080055706f91080660420ac0064,
  0x80244d08ec20800c080031d0530e880fcd7bf50001408012c10019b88184080006d080040f05b4a10194084d987000038800408006230247b080180ee8c0038408003c7004b488398b4cd880064c89ac000380800ffd00473080600808dd90027d0801e0767d400180b62fc00700819b0d0000b48080080063d025a8c801059eeb400085dddbc00100806a910032ac80cc7db92c004e0800f292b5fc080500eaa6000167896cc0006080925700079880500857d5100017880b408000df0670a0801602ca2400c208304870001d0804208b2771000014800434fd940014080283f0306dc80e2030f48016a067c4c03d640306803623aa174001208002d701c490804608001c101f53c80060838a07000048803866c5d80022083621b0004a480260533f8013e0415640054086b81300002c801c080575f00411c80b00865f5700009480400806f1100243c80020803c89048338800a,
  0x47b440014080016741977c80520800373015c3081280924f3300004080a6080148d006ec486201b10b4004c1452b4002c080a12f003394800c08b6425000044805808000830a0d048008080014b6c2474803452f46400c01c1e2c00080800fad0059cc800601dcc800f60833ba500055c80046b6874000e0800449012b68801c08001151b44a080180321f0007450edf8011808002870062e8800c14f1c000020ea6d4007e080103f004c40800a08007db2692ec80680800d69004c9480d00836c350001d482d239476801a20938ca300000c800608014e7160e4880500801a6900701880165ef704007a045b480094080060d1a23e080c80defd0016008000f101641080da0808c7b001f7c818a090e6a300004880800800f4f090328801208005adba9424804eb348a80072029b4c0012081b4fd000280802208b2e1f00008480128978b8002a0801003189cfc80141e0af4005e,
  0x8030fd0028f0804008006a3002d308078080017b016c80806008001390b3c40806c080495500dd28803808d009900003880460813711000444802c0801ff302540c802e045798020416cbf00390120e70002601ac840016084338b000048804208003b92379e4801408959c00fc081b9c10015f480120800e590273b080722fa9ac003a080008308001751f8a3902121f8614007808095cf004204800c0d557400c00f87bc000a08011f500f3a8806e01d4740076080015b02c55080080803cf70015e0801e134df400040447840014bd3f04002e019ed8000c080008b080a00806201f57c003a0807bf1001188806e0801d4100388c81f8ba6e8c008218d818008403969000a408010a5003cf88106119d9c003c7cef0c004a08020e3045d70801e06ff5c0006ccaa380046080155f0012fc800803c6ec009a08006ad003a3880200804409000698802e,
  0x8009c70040f880a4080caed004cf0863c266bb8005a0416740096082543f00009880760805897000504802a01c0080006047d2400501c6ed400222c5d88001ec55fa4001268cf580056974e34001620000074bbe508296080e1d1003c04801e0800d0f7b8ca880125d4ae400301838ec00100584f40030080172701743c8084407b1400601944fc002c086ee6d0001b4816608004cd407da880304ecd98008614c1dc002e080189d00cb70808a18f87c03e02ee94c001c080009d02931c80206b5b3400b40806a7b007634807c3fcb6400080813caf0018dc803403cb94009e0e1a7000284627800038a6a870000c0800c5b3cc008803408078d30006f080c004293000ec080094f014348801e83539c00120800e3501587880182af088000a08007371414d4807e0809b5100b4d8809608063c50007a4803e,
  0x25a70003c195978002a0804efb0056dc800ecc0ae8000a0800511005f7c8014068af4006a07f1b8006c0e95e0002a01b35400f8080fa6d00091c804c0800f071587e4802a169b3000b6087c6a3000074804608024cd037ae8802a76ded4001e080f02f001ed880380801df50269f8811843c3f800260b7b84001008009a9012684801e036a2000560800251083914803a08008411d5440805624102404f611c56800240800b11053ca08020080015100f260801208005d500319c8018080035f2f6974802835d92400b408001b101c98c800e080044f0109b880dc116f40004acfa23400a2080037104bf88802201e18c01bc08799850000e4805c08000b5080026b035a7d00100805411002b5c801e058db8008a08017f51e17f480fc04680c006608000fb6189c0806e21ac24001e0bc488002408110d70000e08054080a4210013e880300480f80040,
  0x8001e70148c8809031c188005ca07990001608001b100d80c80980800a7f0016c480060801d35074518809408023d50008a080aa08225c5000fc4807c080d1570003b4803e087a449000098800415c8d0004a080a625009d2480064d2810008e080cab5007ecc802c08003d701157c849c080281f0c009c83f808000e315ac8480160808dad00e688800c05cb50009c027df800a2080135700804c80300812e05000dd4800822f5d4000a0803ee70104d0800208005ab84f1348070080139300375c8056080172723428080360819db30002748030080f6dd0008fc801c0672e4000c08006470e4da480b6547d18006634096c01bc0800683980aec81ec084429300017c8022081773b001c6880e61edb14022204c97800ea0800be1099c4c80a60802b4b000d988012080003d09d3bc806002a8ac001263e5e0005601c93c004008005956855e4811081857c004e01cec80052080064d00a38c8012,
  0x643698005c0800fb30622a0802a080062f23680480700869e410000fc803008006fb73f0d48050083e05900004481180f0e940042a440a8002a080b08d0039e4809e03f9e80042385a5c007e08e19801f2275764027c02ded404180800a9f01e51c8024080406d0003e4801a08001af00f0e0801008002dd01f6808068189d700010272e5000120802717016b6c800c0384b4002a0800125184800801a080153d0b2dec808e1e1ef0000c08041b700a3c8808c310b80001e02e65400462fb6c80048169f98001a08001a302c434803a05ef80000c260778003e080bb27000254804e22aab0002a0a0aa4050a0801bef000958829e08019b509864c821e080100f00d2b0802208001f7071ab480020800e27053a9880220802f0b07fb6c8042080207704452080140b23b8002804b258003c08000e50390308030080089f033ff0800c08000c1080015d08e9690018,
  0x4596800160800c890086948050080266f008e3c801c1eb67c000c0f7614006201be98001e0814ec700331c817a66ec48022e08335e3000664819e080139d069e90801c47e848003c075300008040000029abcd4c324b53828012001d948005a0807dfb0039448022080050b0790808036080059f0058ec80ea08022670017408002080ae59002c6c801c080142111130c8006080e6d500046880140800ad916525080181765a0000a08027af0030b4800c78e3c400c6082d7070007988012080015d17e1ac804e02b84800ead8149400800bc14c004008011d701b96c832a080061700318081340d1b5800241970f0007e0807bc700191c802206417000366b250c0056088d1ff0000888022080086922b2c4833208006a3023050802aacbcd4002808018b9001014806202e6a8003a335e2c0038080348b004bf4803c61422400287017cc0072,
  0x81a1650011c883662d6bfc01cc0d34c400ae0801ec102e0c88006c479c400780802ea300302480060817a3b002a30800207a674009c08380d500032c8018080b0fb000394802e300588009676aba400060800a750094b0806008013ff0f681080ea05400c01040801b3b1836ec80401b276c00560800151080034700aec9004608021f107bedc801865328c00020800f7f001568805408031ed000860801208040f90516ac801e080033d08004e100b20100282e0170000808002a508007cd008661001e08001cf01401480160808ca7000918801204ab8c002008002d702347c8070082eb3100039c807208073e7000f3084f8080002551c66085400809b770002a0801e0264fc000e08039cd00d6188004080069dbf6ac0801ab2d344000608003b9006a00803c083740300018880100b03880048091b82f000048803e3992a4002e0800281227400800e080f68900147480040800a4979bd2c80020800bc33bf21880a86c73780018,
  0x426a180034025b6000120e08ec001402927c002e8d0bb8000c08000e367002080b4080006d088f688048082d2ef0000a880140915901000040806a2c9874000e08004ff239d1080100d4eb00024080010f080016100feb9005408000c55ddbc0805008038a704516081260800d130057c482c8080535d006e4c803212be60004c041b680072080160906d8b4801808c49d3000024800208013c3001a908036080f2bf001e74801c0800821005c4c80da080136700e67881565d41540100080169314c3c480e00816ab90021bc804e08023a7000af08048031b4000160217a4005641b56800700843793000048803c7f1730009e08030a3000b2c800a0b8740003614bf5c00c8083674900070c838208037f7001bc0801a08004c100a2c480c475219c00b40b3a840038039c4c0012080538701d60880340800cf11847a080020f6ed4000a083a74700049880800296a80018,
  0x98ea1c002a08010215208788026650f7400040952d4008408065fb0047ac800e081cfdb000f70802e0b41ec003816f42c0082081325b0005a080bc0e4dd80022c6f18c00de08001df016ed88044080244303ad20800c98fa680004080023b2f8980802a16245c012208001cf080031d0101f901380ffc28005206ed9c00cc080e683006bdc800629415000c8a847e0000402d4f8020c08a3f7900008080a00801639000e4081680800335109dd08038685f000006b16e5c000a0209a0006008000c716eae0801e0801ad501622480261315d802da19e474002c0ba6dc003a0800137027a38802c08011a50023c0805408007ed2b9c18807c06af2000080800821007a3082e80809f73002140802846c7d0004e0803dbb00438c807408044bf00103c80b80800f5b0022bc803e080039704f280817a0802e7f000c74819808098b10007e4800a1241e80020,
  0x8653f50001c0801804ac30000a080c41f0012e4808c430e44001c080031d0092f4803e08003fd1d5090803a01a8ec003e087605100004080700241e0005a0aa8a4001e0802ddf001b9080120800dc70b759481040801697075584803ca90d84007001d6ac0012080280d000e58815c08022bd00ad7080680800151160c4080300f6ca0008a0800c771b7a74834c0800f6b0018cc80ce080048b025cd8817e08001f702904c804e08002d77bc780802008005f3003c40800c06950800220800a3928fcd4802008000b3014744801c0800779004284804a01c658011a23ba84023a08028bb0035b080280800fd911fe20802c0804dcf0004b8804c080191b000f90806008004bd2fdff0802a08eb9c000c0809d5b0036cc800602acd80008cd3e38000c506d100148155100032c085c57f00002883286b923800200800035319d68801808504e300003880600806ac90003e8806408010510041a08012,
  0xda964001a02501000e20804739009a748032080118d01c8b8801c418350000e08019cf0128fc8028023fac003235b5e008dc08002690db3f880161320e40006086c10005408007570433f8800808025310007588048032df8002a080088300a0ac80d6a8ef28002a08008a5cdab2c804e08001dfcb1828805a08008291e6894802c080b48b001484800608006f701eee0800408007131a5038802a080095f02be9c80440801ecb022e9480821989780002d9b44c00123f083000dc037068002a08002690063fc826608898d90000588018082136b0002d88060318098006ad328c40042081610b0004b08026033614017408016a912500c832408007ed00245c8240080044500d5d4806608004d50117f88016080022d00cbf48036081a68100027080060800d6900239480502d92fc001206e18000103920a0002a02d12c0002d1d848001c0800b9306f6308008,
  0x800907002a2880280800e87003bb88074080026500e420801e3a8b4401120801da7018480803008000c101b1e082423cb4dc047e1b5ee0002a16710c0056080019100922080463ad73c006690c01800680808893002908803a08000a722d40c801a080e23d0001d0802408053150126b88046050d6c002c0800a21010ec480a064b95400480800d3d01c32c80120800aed01ec9080360846ad100042c801e02bfc80002080690b00030480045b64940038082c5a50001c480540715e400781c9b7400b42b33f4005408103db00109c8048d631cc010208000e3080013702d8b100701dcb500456080151100285c82e20800029056100805c05e56801c00829b930000d8800208008cb006e54800408227110000e4803c08641ad00005480380985fe900001c801cd8087c003008018e5001cd4802608012312192508048081c4410000a0805a0800a396ba1ac8078403e04000c40d03c0010,
  0x800dab3716f4830c084f66d00006c802c0800067141e5c8052080112d3bb320800801ef10001608007e104a8bc801e0800107018ee880080800935003e1880169e68bc001e3a1f1000680fd7e0005408044db0003c880541b13100016080002f0ec394801a08001f318a3d080180804297000380801e08003d708003fd0049550012a246a0002427cf5800340801e2f001d1080182f91c00104080006b06c98880d8080597b014848800a08f124005402058c00da07e1480246d7f764030c08007bb002fcc8294043bc4010808097c300190c802885da9c001e080556f00c3908014d366b800280800d4f004518802a0800e570103748036080040f06bf28801e0955d6d00000c800603813000120803d0d002664801e02781000180806fbf001e608056cb40dc00460a2768001808047710003a880300800ceb00511880480801835042048804445e0c000520802573001c8c8002,
  0x76920005a85725c0006080033b7507e08026081514f00047c803a08001670c17a0803c028fc800a8080015b03ddb880240804b59037dd080269de5e400125a03200076080889100d53c80a20e9610001e08009ef0175d480120816843001470802449c0f8005617c80c001608a81b10000308008080399b026b60802a0801327001934803a29380800540810f690001b080300384300008d906c0001c080337303dfc8820a01f2fc03d42cf3bc019208001012ab128800cc94e50003a080265300252c800608000f101c4708002411d4c00046ccf6c001a1024d00028080001f12a9808084082e7b30000d8802a09f2dc900000c800e22d03800c40800ddb005580801207b5f40032080663b0172d88024080605f001a30818c025c18000a6a2aa400600817aa30006cc805408009ad023ff48072023c2800900843c610003d8835408049e7009990801e,
  0x800c9d002604804e093a380122762d3c032808070910112ec804e0801b91003a0880840800fa10c387080021ffda4001c12bc7c002c4227f4000a01a0e8004e02e40400080830581000a3c8046128e500066406e3c0042081239d003b40815e080aec50001fc806a0206d0006808020e70036e080066243a40006032a28005806ca68009c080035500fba0802c1994c80498128c7800420385cc004608001cf03a728806e1206c40052b0de8801b808396e90004b880820c9b04007a081d177000920802e03bed4000c0a66ec900000c8050080029312f19480ee03c4b0003608005d500687c80120801e17000a20804408000e902ed38801e143b24005408093d7003ddc803c771c14000adb68b800360804bcb009a8c805a796ed8001a0a5ca4041413c81c03e4080040f4c5a4c8004080dcc70005c4801e,
  0x805147002bb4802808cad7100006c802a08011392bc05080482ebf0003f84c127002802c60700014080095f0a69a8802408127a30003e0801e342604001e3da1c8003a1bf6cc000208144130006b0800a0800347247824806808030a900124c800a08072fd003e28801e08052970043d4801e06e3400038191c90004c040e48011008002090080a88042080132d004d548028b94b0400ae0807d6300091880021ed04c002808b02c002603aaa8008a080051150209480e408428b300050c8088080015142ba9c80b408002090800445028b2500b008033f100107c82ca0800a57021100821054142000e4031948000a1bffe4000e09a5e800100800a81007c38805c0800bcb007370806a08054530007d480cc0805fe3003a748038081111700038c80100802513014874800603d428000ca7769000500800fd1001570802a056e7c005e53e74000782db1f00006,
  0x809b270046d4804e080eac5000240801407056800ba1fa35400060a01c3d00000880a80800cb500251880160820555000594807e08020650355208020c271a000480801b0500d0d0800abf4dbc0024023f640080073a5c000c472afc003c51877c00e40800565135d04804c080129702ed7c804208006fd06b5808014825578004008006a300fa98816408008dd00b2708040600cf003fc080127d005658802c080475100374080ac4fc1580014080038b05f3c0800a06039c0044a1743400060801609036ef8802408120f5001450801c03d0f800cc080001133000080261e3f34000c08000c50990ec802869315c00020794d8004e08041f3000c7c80420fb648003418f240001e0507e40002a62f80001608012af00f2f4802c080f7e70000f480904f334c00661347b000283eacc003c80802eb103b0f0802a08095b100073c8054,
  0x800955001ba880140aae10000404a688003826874800160818929001014802008089b3004db48042080a58b0091788018022ef8001e08598f900003480220803dc100046880020800f4d02b0348058076dc4005061689400160802fe700106880140800bb7003a7080661db84c008808026dd005544844c0806aa3010354809c0800e6b0166e481300801391004974804a10f51000247c6688004c0807879007050802408004eb0070f880807978e8000625fe1c0064453744004e0801e250ef928806e3b01940066080422f02d8308004046158004a38992c002a0375e0006483ccb8002408007550467d0803c0807f7900052881760801c8d0f03a48028080055106f44480d88128ec000208025e10df418803a08002510800293031525006e080974900ad48809a14483401260813ddb0001c885520800751001eb4802612f9380036056024004e0806811003f208022,
  0xa88bac00c608006550026d88136108354008408077b9009d8c82c408002dd00c38480021027880042080103f09130c80360811d310031a880180800fef001358801605ba04001e08017b30115808116040a3c00220800e5969b0d08012905484008c08006bb07ae04805e0808a6d00b8c880143a9630007c080055d284a48800c046e600054080402b000d08800e0871e4000c1dd8b4012608001a51c6ec8835a08028750b0944800a238770004e08001370167c482e20f1bf0003e21201400040801541001bcc80420800f310082c8800c08015c101a070809608000e301db7480c808206470000748006080042d247c1880343cbf4000e0bd3980004edb3de4004602fdd800fc139860004a28d88400060802e370367c0800a17feec000617a6600032086ab910000dc8030025dbc00d608000c74e0e1082c40800097436278809e08ab8c02aa,
  0x841d1d0000fc8038080010d015b44805438977c00360bce600082044eec000e0802ccb0014c080423becc400a008012cd00fffc80ae08002950800427015061018e02ae2c001e080075100723880540800bfb06e120801008002cf47d6008032176074002a080152b002db8801c08000b33437d080361903ec015e080f77300021882ce08054410153fc80600815e59002afc83085e924c012008006f100832480122947a8003a080778100fa2c8024605394003c080280d0006fc802c0ed22c0180562c2400ac2358e4000e0801c81004f78800a0800fa303a6bc803804758400d0080427d01436480260803307034cd8800a0800a3901c4948002080045500331080280cb640002007060000040825ae30001c880f601d604003088f314002608002ef0618a0832808007c31d1930805c96a7a800224e585c008c086dc5d00004c802e0801a030009608036084c16b00036c8050,
  0x81d41700036c80421821a800300be2180020080005334fa0880a22626640082041df001e24cad4401b60800e71016ac0807811fa50000a08232a50012b4802a08a86230000a8807208008bd004f8c800208000e97c600080400803c53002e8080380bc57000b808039fb006ba080ba041b2c006e0f7d5000400802e5b00189080eabc0004003c080aea70001d4803208e989900002080b480c6f8000c080089ba1d2e080a0a3c6e0000e07bb0c01860836595000068809c0803e2300410080f40508f8018e0b0a6400e808020c300494480061942e000140896247000028801c08002d7036b40803c23c208000208011a11214fc802808003972f4d748072291ab0002c0a1b7800226a0764003270ef700046074ba4044c083ef81000044801c080025f1fd664809808012b505ad6c80340802da100126c8108080e915000b94803238a30800e2,
  0x43ed400940800d81002a5480420800a99024858805418000290c0d2080780802359003690812008004cd07bed080360807a9f0039cc8018080134500131480cc0800355040944806008138010018e484bc080059f37e7a4800e01e6580012080078b043fb480060e4898000cd4fda0003403265800060981e4000208451010000c880ae6dc90c0042382048004eb4c94400700801fa50025bc811608011390752e082f834c8f00072080067f02d48c8008352ba4001c080a5c1009e64800208003fd28be0080286236d0002a10fecc0038335ecc002808030e5003564803e0312e0000c0800abd36bd588006084b52f00031c806a08000df1c02d88062084faa50000c480d002135401a62b6f4801380802c570031788210d61e280012080450501f504801e08006f100426880160802e3902895c806008010af013fa480360e62b00006081dcad000d2c80200f625c0004,
  0x8333fd00010080420a01bc00720a8f5800dc02e6e001e64f805400020802e3f002b70800c025e0800120da2b4007c0829c0f00087c800808033ad00307c80240bb144002a080001fa3b65080281a94600084c16b180038450928004001daa8005c0912055000010802408053990067e880340814791000180801205b284003c2fe2840026080065b60e4b881500436a80202080052f40e504812e0800577005348864c426c000008080019101e7d080126aebb4005e0800955007a10806c0840cb7000168801e02fea4006e01e4600082165c240002080042d15dd68807e0802047003454800a0800233080030102dc4900200d3c48000408001df9c9fc0800803a8b0003a0804b3b004d94807a01a09800586eec6801760807b8b019274801c0a06f6f00000c803008433f70000b4802615fc3800ea03fe84005808000d30222548068,
  0x8b0a1700001c803c866f6c001c08005151b1134800274254000300801567001a60802408c97f10000588024035050001c02f89800305f50c800a808099ad00556882d0039bb804023eeb3c002c05fe040006080063d005020800602b6c4001c53ab7c00560804bb50172d080ae0805dd30020a4805a2fc6e00024401bd8000408036530556508018036d2000742d1b98001e0800e8f0021ec802e2ece60001a5ad0fc0018080010d080065501961d00b8080a9c008c0800b29020524806008004a90062548028127fa4009201f7c00054123e48005e081254700078c800608003ad00fbd08024080028d81b9888018d50108000806f21800704d4318001e080094d64011c823a083c1390000488518066998000a08044bd0012b48006080193307c728804e3a83e4001e080002525cf50800201fa8c00640818fc1000f548062,
  0xa86fd800140443e0000404baf80018082e1230002e880426771b400120804dc90003008066080044300e70c804e081c80b0000a88030145fc800080816f0f000268803c081eba70002f0801e080997d0005a4806a08ee600072560e5c002a0800017121128802c55421003965a747401cc0803bcb0456848012080075701f608800c0800445080045d008a31006601eeac003c027294004408007130133b4821a080043f004a1080cc203b38009601a64c002c02f7dc002a080080514b720805e17b194000e7fa0c800240800aa901fa80803c03eba8001008111350028c8808c16e6d0001279f2a4008208034af0897a8800608000f188ac6480ae032c40003e080033d07abac829812be740128136bf40280080084103d02c802a082649700015080260b316400a808058a900908c8010026d6c014408007ed003e04814408014b709af5c8098,
  0x8006c500e6f0821602f89c0004080009d15d3ec8536080a6ab001870800a23880c000c0833733000054804a022090000a081a0e7000a2c80140800bc30ce3d4800a0800053066cc0800c080563900fca8801208009231edfa4801a080ab0500079080b80801aa7021ba0801e08003f12dcd7480d2080c6a9000c00801808006bb002130801e168684000640bd3800021ebe640066074c18000a08002dd014ebc802ab801d0005a0807721004194802c4606b4001608001330802c8806208003555f2624801009410400620800f6b0035f0804e096e125000014804008009a900612c8036083966d00004880de0800a7f3bfa9c803009246c002408000610537cc8096187368001266ffcc033c081316f00030c80f008004a3021e9480da0808df7002408801e08006df03713c80065c366000ae19465c005a080229100629082ac0808db5000da880fc046e80001e05262400f6080041b008e588028,
  0xbf0448000804c29800ae07ba6c009a08004eb1466b8803608002b3080038b00dcd5006c0803109077f4c80080814ce70019c480a2021bb000a04f3170002a08009f50033e480020335c8000a08014e3309c6c8024092f67300003c8026a5f010015a0803afd00474c80369dab50000e7f00b4001018903c002401f9bc0042942078004a081387f0003dc80941618bc01ce08001e759499080c605318400bc0800d134d074c82b20810a330006688058087fb0d00004880420805c6f029e74800e080013308001c10b6109003408004cf03edf0806605013c00200800b0300f1b4808208002dd063900800e08a7593000034805439904400422cf39800247815d000d222661c002e080b0cf008610801e0ac4f40026082afb50004b8800c3214f0009005bcf00186088bab700007481da08001eb03de108004069588000c0806bff002af080960801669061efc801a,
  0x3339c000260a1ccc000c080a6c100024480282b8fcc01560812a01000de0807808002cf17a33080e408001f7007ff8800c0603f000080806c35001b8080660802983000a04800a08008232ae160802414170800180800977a92438805608900050001248138080227f00835484d80802f830a710c80620d038800226583140008080444501282c805e08005f31f0848800804c7780028080295d004ed8803008f868000208060e901cae4804c03695400841df31c00027a61e000300800419090740801c080010d4bbfe8804a0804e0b0022548124080673100039c80260800d8119d5a080060319e4022008023a706fc9c8026080064d005de880480802345000ef880a60803023001f44804a08000a3026b4880280263580024080671f000e4080c20399d4007608003e516341080fe080742d0014ec80460807b1d0100c884e6080b2d300438c8060163e540038080d5910016e4800c03db5c0046,
  0x800097080026503a141001208010fd0be97481520770f800340b4a50005c1dd088001e02ede400a008003df1d64cc80de080079d007020804408047dd00b4e880a008089b3003a08810a0dd71c002204b180053a084f74d00003c800c069204002608004d5033bf8800c080bfad009c1080063c2dec00c00458e4002a0801741082670802e01c014005c0806ac1003304802a0800f950013a8801c0bc61000a808056710018c080480805db90013b0801208020b100926480980800dd5005dac80040f8f94000e08007730081688040080017b5a5ad8801e3d1ed4003c08017bf02f2bc802008125b90004ac802403758c00b40800a631a6cec800c08033a1015604804c0800cbb4103c4807408009350b1a34816c0a0457500000c82a8084c040216033bd80106083eb21000084801a080e77f00057880662a8284003ab60e680062bd4a54003408015cd00945c800e030ce00010,
  0x67a200144080477d028408803c038f60067219894c00420800047201728801214432c0010520d4c00380802065001b94801203a7e0001008005b3009b4080729be2e4007e153c600042084d0a70000b4803e71f4a0000a0809ff5009774801e08010c11150508012024234001e0800209c12e10800c93844800480800b5d0736f8804a1c67d400823bfd9000902659b0004e0801f0f005ba480980808131012d24804e2000005c0c8f8803a0216fc000e0800d8b003cb880060800427014d4c804015cf6c00bc07cde40172080cf3b0004b0804e7d56ec01087c053c0278080008b080017f033fad029408009c709c0448252080a39700ada880220cf0240048151d34005a08004c701440080180212d0001a63a6f4000616ad5000540af4a43000008802803d4b80008485248001e0800259023284802e0800371018d508018,
  0x116acc002c0802b8d0160c4801e08006a155187080300855103000050801207180c00060d3ac00012080dff10017cc802a08017f30042c88112080018d0315cc8186208188000c08000c7cc2b80800808006d90020f0801808009fd0890c0805a0bc71f50000048016080743f0191a0807e0801e4d03f0fc804a019d300036080018508004550331c500fa5e54b000064d82fc0038080c9b5003d7c809a64fa4002900800c5b0cf9e0802824bdf0007a08abe40012b0d5d800c02e6958001e03a70c005221b38803bc1b4d6000fa257f4c00260b7fe0000a03309c00600802bcd004b54803808398570003ac80840800335014314803a150720000e0800f0d002dac80220824a5b0003008036081d7bb00027c801a4050e0002e1201a4009c080092300cbac803e08045e301cb5080240a8a1290000088036080b66f00262480341da144009c2257a4006e,
  0x576840003c2ae74800080802fdb0025b880060c15f4007e08059750124d08012080031d00509c8036080035b0162e0806636a5ac00240ab3c400305a112c0078020c1400240800071080009702e44500e207dcd00026080553d003e0c80280800ae5003234819a02c02000ae0b73c40148085152f00003c81ee0804d33004a08801c01a0a00348755e5001d42a2268000805118800360807b2b00664c801008003fd00540c801808030a90093cc805008002f9154fac804e080baaf00032080f40830a79000228802c544360002a08176ad00094c807608001390368a080920c6314001208172390000b8802e0823dfd000114804208002e3019ae8805632d50c010643734000060c890403f601b3a800142e6ba0004e161c14001204a4e0001e080052fca050480102e875c0068080013d0375ec800c0801e710cf45480180297640004,
  0x80110b1a8fa0807e080179b0190dc80660802267004b68803408000970c1d70800e0c917c003413e0fc005018275c0036089e1cb000020807e5265d40034084e55d00039c80c07182cc00500aeab4013e2ffe6000700a158001d003c6a00204081231f000d788082085814b0000e48044040fe403fc08024b500629c800a08019db00f840801a02869400040ede94005a08058ff01d2508008133e40000408006df0ec1d8801a040f24000a714030004a08006ad101c0c802e0804bcb003c008066ba7704003e080298702879880040863103000210802a08000b31b9b1c8026087fc4500013080bec10f7400200804a3902a6ac812a01e60002640800ef906baa880e408001cd0d91d085d6085496500005480660800c950225a8800602367c001420bffc00044fbf84002608113590004f0802a0805fb3009a848010080468104905c8008087b47900005c8016,
  0xc4daf402f401b7fc007e080026905ca58803c1039700040080146f026790808c08b538500003880061f8f4c003c0809e3b0028b4801e071278002a05d8740006081143d0001e880be153444001e080002905a66080548699b8001e28617c000801bd64009a0562f80006080504703a9bc80728e7bf800cc08254c900009080021912ac0046169c2000900b010000ae080299b014bec809c3b9ab4001e4dc7f0002608003d108004a3006ee5004e0800d1f33330881ea0803feb0043bc821e08714d900003880c40ad2b0001a02a52c0006080011908002ef01e051000a080425b04ac0480020609680024099040300001080223e544c0066080004708000613fae0100240d996803ae08088670014f480420a0bd8006e080092301051c801008000c522dff4802c09db140042208c000078087a291000170801c08016d90099d8802608000c103daa48036,
  0xa0383800ac0c594002822bf4c4015c06aa7c0192080003d0534608032428b4c012001bdb4006608252af0000b080340804973004398803808001cf1bc218800c12f800004806517000720803109015e0c809a08010790e84e880b40cd530008a08017272374a48014080028d0cd1a4800c0707cc002e080b9cb0009c0805a250df400143862f4000ca5c36400360e31e0003c08035b7004708804e2864ec006608006fd06f500825e06b864012001d94402980802a5f009264809e025f5801c608aaf9f000024806008000430407f48030100000b080003d9257c50078081c77100024c8006080006505a750800608006a3734cf480208cc4bc000c080481302da4c80180bcb7c004206d288001c08dd4f7000060802408d378002c080478302aa0080880804297004ef0802408004c103dc68801808017bf0023888020040498000c08008bd0063a0847a,
  0x801bc50009a8800c0b7660000208188ab0004cc80060800455003f50800a03d6ec000c0cd884003008010393955a4803e080cfb300291880366135c40076080004f080036d044311006059b89000f0080088374ba10800c08002c50260e8800805aec8001008013450196388074081b79f00032080961942cc00180800d2d0026bc810c60575402060834cfd000820814808017a5009b1084b2080514901af548034080038b342c6c801401f114003a08015bb000d98800c08028bb02a4b0800204da14002e0801aab000a5080aa080094300df0c80220b3d78001808024d70b1258805608021b300448c80460801bef048e1080905fb050005c24ef78003c081fa350000a08030122080001008000ef974a60818eb98dec005208616090000608060080002f08005170875a1006e96cdb4002a049450008429a758004208011ab0bfeb4800a080023900f4b0804a15a5ec0036108530003c,
  0x1bd38003008013eb031308801e0800095026afc804809a75d500000c800c08009c700261c8152040ae00016080091d009c848042314f7001a40832333000438833608089950017dc8114c539dc02640a6af400a2080061f0242888024080201b00ccc0800c22af88003208005db02600c803006ae34000c021214002a080094f006328803c7e4600004602b89c0002116510008841e56000080800b3f195ad08066080244d05a3ac804e08001cf00e108801e0801d63005314801608001bb010680806e0808d290005b4805854f8340056d2f088004e0c1aab7000004810e09541002f808079730107a080b008098050032c0800658b2b4002e06da880050784da80012083143f0001fc8016080601100d728800201b62c00a2020c20000a0300e40014080078b0044a4803a08009e300f270816408050c900e0f884a24ff47c00320884800004,
  0x725a4007804f154003a03bcd004b003c51003cc080add50084188032040a0c00a0080371b057fb481160c84e8002a67fdfc0036080353300ca2880480197f800460807d3f00189c80260828caf0002e0802a84d3fc00160386a00002057d9c002e080040f1368c0800208018eb00d8bc8010048f24003808017c90c241c802807fe6c001a08026350006b8801e07d744002840e0840012080223108a2e8800e0f409400420870ad100009880ae280cfc001e0819400024080043f005c38804c0806421004da08344021b38052822f71800280800133080032b037489009603cfb4001e080323505c490800eac2d240010080092b0085d4804a029980003c9467380064035c40000e153e4400360800bfb017af880340800a970673b0801a07b304004608127df0000f0800c0429d800441349300034,
  0x811221001f28802e30ede400180fb79c0488080036db9f46484bc0803b9f0188448070cb658c00122165100026cf975400460800805009fa8800608001b12d46d48006080569b0021c0800e4c664c00060811bf1000d48801c086102d000060800e55eab400788bbcac00300e1974000a0800727004ce0803e08005e7004e148028080501b00a58480440800edb09761c805408048010024348004080e8e1000174805c027e5c00461579f8024624528c001207825800fe0819e1d00022c802e08001df8c9010830c0c87a800cc08001f700dce0803808607c10000508018890140003c2101780076080351d002004806e6752800012080319900373c8018089216b00009480100800c6d0034bc80843231fc001a08028610008908066d63ae4003c08001d308003e5007ae5001209efd80034069f00002007fdc0001e670c94003c147ebc000c,
  0x8003d704344080020c1c339000004804604ca10008c3a56980010080016f01b58881140be65001ca04027401840ce87404b8080e1cb00400c805e6c4f98005006f1e80064029460000208027b3001dfc800a0d68480050085793700005880a85f672800760802a8b005514802c080765500dff480180e9134002a0805a0d0055f080180fdba00010080566b01a40080120efe2c000c152f34004e0768480074080009703af40825c08186d9000e288036080025f08d864804208004fd008ce8803e0809aeb00f67c800c04d1dc028813732402ac0802f4d00961c814ace01980040080022308002b3008d79007e080266900b154801408002590800265009c75006c4981cc00120854a8001604fc5c001a02b628001008000f10a06c8803008001fd0800233027f19006608001150180e48042080118d2edbc88054080082700327080720811da70044dc802a08004450552a88008,
  0x84c309000150803c080a8d70037f88086082102b0002fc809a0801df502f298c22e04293c00720800acf00dc98801a080023b01299480660315e8006602ac6400241525fc001e08003a90056688048597028002e01ca7c003e068600000c083b4ef000088802a048e1400100801df90f5d84803201f9f0003c08000713b94f8801e1d44940072080159100a678803603faf40024080427d001924820e0800c5f0630d8800c0cf8d00020080aa6b00797080ea080594b01ad448010080006da2276c800e08015411a5340802e5ecf44002c08020b900529c814a0805a2f0006c880dc653ac0016e0800de701b89480540800b5703264c801408017f503394c802a02d8c000c005f4400084081e08000408017270045f08006081caff000114800e354a48002a0501f4001e0929c8000c08017e1007960800c0800a570016188004080041b0813c080a4488518001c,
  0x801faf0040c8804e08004ff004f2c801e16a34000067441740002078b90001204378c011a040da800040800329080032b01f53100180481e0003e43c04c002a24331000fa2611bc003e080d1d7000f2084a40806c2900026881ec08000d308001392465c1002e082af770003fc806c064164007a080159b1f371880640801fd301347080724afb74006e0800611025c3080ba08b032d000014801c08098f90002ac800e0366b80088224bf8002a080010703af5c80500cd294001608004250a0638805a2c48ac0006028f68000c080236b001a40801e080a1c50007bc8036084c48006c0801db3016140801408018c7005ab8800a7bbdcc0030080486d02574c8014082a9f70001f4800a080015b019c08800c0cbd30001a08001c12bb1cc80163cf2d0001e08002b305508cc00e080136d000cb88012080571f00a72c8082080010d1c8930855211984400ea50adc80024,
  0xb4418001507cf2e00012080038b0140cc803408000970800593031c2d002a080051100480080aa4a0fe400060824a4b000260857a08033670013ec80e00bc14c500000480240817071002d64801c0814813001944800604f6200018084c72d00003080180800fbb02790080560b8dd4000a08007610d5e408014064498008e058fd40026a79230000608005ad00e03c81200812f3500016c8132080b683007a008070080065512dc2080ae0d020c00387f1764001c08004bd1093148050080097794bb84800a0801669001638801e023b8c000e024670001008041770153f080060800f95008b8c80a8062d0c00260637b8047e041f64008a08036f7010908802c080062f058c6080880800af300a6b0806808020c5040000806a1edc44005608004cd009e80804e6dbbec00ee08046f90019c880f857002800ea08000650d388c800a080033b008550800c,
]

theorem S0 : RSFrame.seg 52065407000000 52065407997380 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410410514514515045514104555454550515450515505155554155155451515545514554514144515514515514514510151554511515555554554554405515145555514515555554514540555554555555515415555515554451454454514555514514554155515515554550554555415555514514551514555554454415551555554554555455514505555554514155545514555514554515554511414545510554555154515515505515554554554450515505515514555514555515454551554515115554514555555554515554555415555555554555515555515555550555055555555555515510554555554515555555415555555555555555555555555555554555555555555555555555555555555555555554555555555555555555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065406991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065407000000 52065408000000 52065407997380 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410410514514515045514104555454550515450515505155554155155451515545514554514144515514515514514510151554511515555554554554405515145555514515555554514540555554555555515415555515554451454454514555514514554155515515554550554555415555514514551514555554454415551555554554555455514505555554514155545514555514554515554511414545510554555154515515505515554554554450515505515514555514555515454551554515115554514555555554515554555415555555554555515555515555550555055555555555515510554555554515555555415555555555555555555555555555554555555555555555555555555555555555555554555555555555555555555555455555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065407 * 1000000 ≤ n → n < 52065408 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065407000000 52065406991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065407 <= b) (hhi : b < 52065408) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065407 52065408 RSData.cov b hb hlo hhi
