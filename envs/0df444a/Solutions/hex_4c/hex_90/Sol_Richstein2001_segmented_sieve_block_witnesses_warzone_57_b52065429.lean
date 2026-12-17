-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065429
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:05.315615+00:00
-- url     : https://prove2.me/submissions/4d788f9e-1479-457e-b1c8-5d76b08314c8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065429. Every even n in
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
  0x80020b0112ec847c0800305080055700868d00061c2538001e080d1710041fc80280803517066a5c80269fefb0002408079c9016a488022080ca93000dec802ac96e7000442192c8007808993b5000098801c0800709028e608008080040f004b70800408162170000d8800203da6c001c080049d0698948060569214001e080282105cbb080542dfd380002872944041401f3f4030c0801d7b0a87cc800a05373000ba18636c007e076b600048084dca5000030812e080ebd5000b3c8088a89d8c001e0803aa5011f58800e08113e300023c80460f8400001411af9800c40800013847dd0802608044ad00118480220800ffb0333c0804408024410549e8803408004e101521080260806c6500832c807c11d48c000608038d700e88080cc081053d00280880120e843400a8080135d1db5b4806804abfc000a0800455930db0802608000c508000fb05a5fd0010084c339000174802ab0b530162c,
  0x4236c0001a0962a4001815ff1c0064080432702a38480484a973c004a076ab0001008000251d34908050080041b0b135080de08006c500d0cc8010083be45000174805412092400120800a9f00a4888044a30900003605212c004209cb90006408020b908ddf8803652eb34006002ea1c0018080059387a3a4804214851800180800f0d4397b8801202969404460804de1004e6882ec08000e508005cb022c51002a03ce9401760804645001ed0800608004690073fc8054083f13100005c80060800853d70fb080240677c800a808108c10030f8801692340c004e082655b000150802083e550000ca268f800280434e800120801675001194808a253b30000c044b38008c1ba6c000180726b0003a080033b682cbc804e08006f1b34c0080a218a6d400560d1bd0002808000470f90c080aa0800c2f6d87fc807c080059501a10c83b4,
  0xbe99000c40803e6300052880c60801a050019448096080025f01e51080144905880066080878f007904800c0871f3b000164804c7cbe94000208a08950000c880120854a8b00019c805403c65c00c4086b6a100018c818c08000a72ea454803c01f80c00300800c0b0117b48020039884005a0ce570007205c89c00ca12400800f20800ae7066b6c826a01bbc002b256525c0018080258d0409948024080944500044c805e01e2e800420800ac108bfec80ae2aa5180014acfbe0003a3bb0a4001e08fcd0003c0803cf7001e488044080166f081290800a01aacc0078080006d080015d1c33ed000e080da770028d0806c519e68000a080b8a5000bac803209340000b45a74f80118080b639000b588084080546b000420809c08001370f1ba881e00800c41007a5881ac080b5df001670807e1ed16c021c0927f1f000034810208003554146388016482fdc0036,
  0x8009236d3254800e09ae26d0000108052080010f4e5a0c800814114c00340611ac00480dfd1c0122080db8f000f4082d008002590171e0807008000a302c34085c408000971aa6a88026080052f02d7c4804008018b9002afc8002453a18002815de7800740805ae5003a7080300d177000100802b31087d50801a0800e570f08d4801c02c55c002cbbc534002a08236d500008880284e1d880012026e74006c08009ef00576c8018086ccd90001d48018080046300edb4802408006ad0049ec800e12183800040c4380007e01b56400ea025470027c089f79700001882049367b000380800f4302e7c08004080022300d6c8806008000c72ac3a8804a0ed70c00fa1e3c900224082406500021881c00800737019488804e4a84dc00360800cb905f5e0801a0818e03002254803c080152b27727c80180f77fc002e080009501f7588014080545f016cc0803c080075700eac8809c,
  0x80202d00488480140ba0bc002a08006557aa20080580807f4b000210802408005d106ea48802c2dd810008a0814f15000424801608256b5000750801203807c0044134c5c000c08129310003348036364e40006a080d015000474800e2226700040080135d0041108054080fcc5005bc88014080020b0a6c0082f4039ea800540be93000420d1c9c028e0815079001f7082fa080baa1006454800a0801b31000e5880067f51d400780818f6b0000b4806e0de53000181681c00082080263f001134800608004450c3ff08054081295b000468801e080026508002dd03e1b540b43fe5d4001e069978001a348b2c0016080203300f5e8800808019ab001888800a081ded30001a4800c26b92c003c5aff9c000c08001c90817748030080ba7f00072c8024081794d0000fc803c46b1ec0078b9447400240305dc00240800581073f8c803608981af000090800e5192b400c4,
  0x8211c100008c801c0802e3301ca64804208000e982f908801e0808af5001c4480120803121096468807e13454400c2080fd9f0003b880460800e3505f96480bc08670df00006480120800e7508c290804c080006b03295880180806db7000a3880200801511303248800c055d50003008022b7021bb0806608002090ef2fc801203cfa0005e0a0020f00000c800ebc17a800340800065039c60869c0800c950060488044196d6000d086f64000060813f690002ac804a0800eb72b9420808208035710424d480420804945020928803802b7c8003408064850033c0800808053ef02599080125b7e7c0018092c2c005a89781800120800617161c8c801e2248b80054081da0001e04defc001208024cd003bc0800a0803659000e1c809608002ef02d300803e0813dc500082c801052eedc0050027f4c015408033a3018f248350080134f02ad7c80f6080185501e3b0826808001cd00c6c0800c08001a305a8288096,
  0x121ab800300800b5100331882de088f84031608001bb073770802408001cf0764588002a2fdc4002a03e2d00040052d7000060b90c400060800fe9001518802a0800af100168c8080b3a86c001c09b0c4005021aa24009c08003354f3fb4810c080080f0307d4808408030e50008648092105e50000a08012231e51cc803e08001f35f1200806c0800089080018d1cf409000a080107301bbac804a08018d70ed88080541b3ea8000c081342d0008c0805a101abc002a141038004e08000b315ccdc823e18b3a00042080130d004ac48068080f04f00557c8010080017b272f0480e0c8db8c00b208090c1001308806c080bd59001590808c0800683034be88034080243d05e0508050081c06d0000b08028112a40002a521ff40014056dac00240800a670062fc80720800883312e18803a082c43700006c858208014cb10c92081be0c973c00360804261001828800608031090434ec800c,
  0x800b1b9358b4803a2e9128001808dbf95000048802a080016f00ecdc803206ffa000280800edb070110801808004fdbb78e0803e0809bb70006a480ea08200630005908028080f5b700444080120970bc002a08b75ad0000188036026d3c002a0807bf10012488008084a77d000418803c08000f106fc8080100802eeb094860806008005d1042720808c08001c14f7d3881a40801afb01cfc085046212c8018c08001bb40006080120801df500688c80222e771800421e33fc0042080ca5500657080120817e3300066c806e375a900076080279d005dfc8012040260000c08001d3052878805c08026c3000970801c080135701759880360823c050001bc80180800137010ac480200800c07007f1c80be0801871007440800c07b73800c80822d51000508803c08001010151a080102fd60000382a1f9000040737b8010e6ad634000653aae0000601b59400360804d0f02fec8809c084ac990002d080fc,
  0x8006b902ee2080769b814c0036080c0290063188050080279b007298805408b6285000040801008005ab1aa7e0801408021c700074881aebd29ac01980800e95000f848132080522700ac9880720766bc0104084b89b00010c802e1dacc0004a08353ff00005c8010080d57700017481322a1b18006c080156521a0b080386eb7e0003408e279b00007880c60804a870032ac800e77b5d0002808001eb029880803c0800503009b88801a9d02dc00240925ac01e6034e40000c080114700e4288010080006108000bf02806900b03e8ef80072082d2e100030481f80800f2956b87483300801669000d4c81ce08017bf00b1f88040430338001203aac4003c6f170400a208011271dc3e8801e155ed4005401d634000608448af0002e880600800ffb00f07880300800313004b48804808030d10853688014586010003a0807b010087fc800608032cf0316b08038080041939d640815c2141c80066,
  0x8003f56c54a8801e143e4400120801b7300259880240849f2b000030806208506d7000034808e080757700aef0801414b98800c418588000682c1790001c08000df051df880380aa998006408028f70006c0847608008bf005e9c801803af7c00420800053033c20800a080cfcd0012fc80d408000fb080030507e1c5002a6c0d300018029ba00154080201101747880360a81d400a208003550045a8806c08003ad22b330801a083923b0005fc80160800517a2df50802a3adfdc007446787c000c0803bb7001acc80a01a97e4005c02e0dc00dc287c1c02783aaf8c00ae2d9c80011a0800509002ecc815c0834eb900011c80de08040db011eb8817468a2500010089684700003080480800095b5644080260c3ea400162b84c8002a9eb53c00423a5990005a08003f505c2d48084080700f0123cc815208d79a50000708004080003d080017b4e5dd90008080032900a028800c,
  0x800745059e488034081d7a1000090800808041150006e0801c08003776a1a4880d40801f850bfcc080de08936cd00002c805208028bd0047a0808a08047b10027b481101f9a2c04324d26e80070080015d080044f01b199000c2677b000140274180124ba936000aaabff4c000a08001f7080042700b4a9002422cd10006c082d5a7000228805acaa0ac001e0c481800380ad588002e08021e500855c800c33b73c016a0b90900022081294003c08005d50a8edc802c26be8c00120800f67618028801c01e240002c0809d9f0064488010385998003e10f504003a080021d080026b015739005008058030047d88010269e38000601b3b40032038248036602455401ec080e7dd001654801008121d9000504804208000a3445ce08068ca8c70000613e9c400d608009a91ca418803207953400a22b4d5001981b32000016080009d080017b1a3485010e,
  0x805c4b008e9c805a0856a9d000040806a0fb4540020562804007c0a27a4018c2df7bc002c12001c00280800da309e69480440803f3b00086c803a08077cf00a848805c638b400030080024b02c42080e40801ec70aa9a880600803cbf0011c881783a9e1801c409910dd000020802e1a49b4002445f1d4004e0801993050ee08062af8bec01f817cc740204080014b00c3648040102b64001e0808333004278800604e78c002005150c001c0800107033cfc808608007cd3986c880b208005ad07bdbc823c0801241093eb4805e080d0a3000a80801a08a214900007c80060800445399a40801c08064c70007c8806e08040430008e4801008046cf04c9bc807e589710006c0801505095aa8804a082d9950000d4803408001fd04d604801ec5100000120806be1000624801202320800da080006d08001bb0c43b5004c1b41c4003c0805db90147cc81223c5ad000a808015bb0952a080e4,
  0x8003a96b8cd48026080096b040ba0801e0b831c008a2893f0005a0813f270003ec8006080157f016b1080640800ab5005868800e0801efd013c4c80042d5e8c00f6087aa0500004881880ce338001c08208a3000db0815008005ad026c70812011ff7003260349c4001e25dd0800a61782b40126080076101c710801a340a0c00040800dbd074a0c80020802c23074770804602709c0018080022d080083f008185006e068ab8004c080128f02c100809608007db01fa04803208287000120801345013ce480060843a0f0002c0807c08692c50000a880660302640104080138b00553c81721727d0005a08001af2003dc8018668c7c00a8427e84000805efc4003408002931506548020bd72bc002e08000590e5c68802c080a6d5000bb0810815ca60000603964c0004080002b08005770603e50036080982f000ba08078080391d04aeb08326083771500013480040800cb51365548014,
  0x8001f703ad60868e08001c90b697c824218cd40000caee36800349d26c0007a0bcffa300000480121756b800e49d7920001e08005fb0033a4809408101bd004fbc8036081975f0001b080441a11e8000408003f1217800803c080c013002fb880063aa3f40030080570b004b0c805008725c002408033a3000ea480040f3c84005c081afe3000b2c807c0801ddb0d494c801e3d53c000180803bd1019590800c378c78004822d5c800c8080b32d00488880280804919002a7880380800119071c98802e080156b0018cc806004266c0054086c6400260800cb9005198807e0805bc9000c5c8028080a24d0001d482c00800bcf232a2c803c080422f0033dc830a080007104cb3081b80801a11075bc0801208006fd0025cc80663b1af0000a08004090047f480626bbf2800701170d8001e080232701c764800e3dfdc0009406f73800240558f0003808088d3001420803a,
  0x80001f0800335404b75004e080042d0c0c1880780899e80006080007108001191c72a5002c080065353dfdc80a208001b1019960801209997c0096080441700121080460800509002ed4800ec3a658001c59835000c008000710444f0804e080917b003264810e0801105070ff8806606414c0062091c57f000028808a27962c0042080067f022af0801e06191c00220c13b0008c131e4800fa065dfc0006a0e528002c08003e50072208048267eb0002801e3c0013a244d24013c08b13290000b482ac16575c01b80800fb503301c818a3d8b88012e08013ed0015f4803a101358004a0a5d6c00c03ab8d400820aa6d000240851e9f000078800809c82d500000880466f8d3c00180802a4f0d44848002085eb80028081707b0001c8801a080025100808480b42bb754004e08000fb080011b00e1b1003611c38c000a8d6ff000840801e4f00fd688044,
  0x8039b3000ff4806403caec000203f688006c08000a30800119278e31004808150b50008c08034080017b01c9c880d408019510031f08058080174100a68080080801433028ff0805808036f700444080180929b0f00003082462a10ec016402ab8400168d43b000387132a0006408124cf0003d8827c10ea20012802cfb00244083d2d700061880142fdaa0000408019fd20bab8802c54de80000a080006d025974801408073c9003284803c02695c007008012310124bc804e08000492894d0801a0d3724009004d5b4007e0819727001f0080580800b15001470802a02b8b400381b1f84006c025de4004609f018010407a02000b4080684b00a978827c080538f0014c08040080279b001440800c15d998001e080011b02dc6c800c080059317d8f480020800b8d003d1080280800191080089f00c4810102080062f037a1c817c0802c77000c4c83c008011e7109ae4804e53f7c8000a,
  0x801ecb000ce481e8081041b0038848066837d4002500382e00008080015b0126b0808205ee84008c08044bf00742c80be080001d080008314d8b90012080c65900246c80fc0801025000ec4801808b0a400142a1d74007e08000430552f88018c93658006009591d9000028808e086f14f0001448002cd7fd8007609573c002a02e5a8013207aa6c01160414b800ac9939f001100277d0001e021ae400100816097001a1c805c060b6c0180083501d000164800418696c0020080028d080048b0082dd00220800167080017f0c47d1053008301ed0008508034080010da7f1788038080069d00381880164f1124004808000c7080037101f8b50032081b4d9000188802e828e9400144768b4001c080011b20c19c801814db040096066ea000420afdf4006e0800407008440800408075250022c8803803f26800460800c110075cc802c02356c02500867a590000248068,
  0x12b24000480800c3111b3d0801e0801229389d04807651eb68004e08368cf00015c8048153e340050080ce0b0003ac80460806fa3000a50800e08006f737ac14800a08000bf08001072c9d0100d808000ad78447083363eee9c00d49cc98c0088080035901e8ac8032080021d05c0a880a008016cf018498801208132cd0004bc80380800a490bd80c82382e0bcc00b6085ef430001a880ea080179b014b3c80180ef8540024276374001e0332f000461e087c0002b2250000220805a7f00a32c80060800265080033b00e0110012092816500000c802c08018c7000c6480940800a571ea97482e40800b5d0247ac80b80add3c000e0344380084080006b17cf50801c0802beb012b2881946b5010002e08886c300011480067f8af8004e08013f90cf024801208004bd03856880140c1c00005408006650302488028080083346ce48804408004ff009b8081e0080019101b5c080280800fd900ce1080620800095c179ec8028,
  0x171300002602c3fc001e080010107af78809c08002390286c080100800be100c420808a08058ff002a8480020801ef70ae9c8806a0871bed0001a4807a081495d001940801c080048101c278805c08006790f6a3080280dd100051e080793900580480340802a97001bcc805a08002e30186488032080018d2162b4802208005d11d6700830804a350001808000fb11c0c0806008000670d240080600800337058fc080e408038e3022e088004a8e610001e086b3530000248026750e1800460387840018080a80b0006fc800e0800f0d0c7f30801608599ab00003c806c0852d830001bc801a0800139050f38801003130800b608031030134e48010049f44002a08001eb013c68807a08009a9b2d224811a080cad900187080fa08001c12aae3c8302080585d0003b8822c080031302652081a608a394007e369f6800820801ba700216c8054136b0c0056080cff10043408028039bd0007203342c00242366340002,
  0xb747001380801c4f08da40820a2192d400464c95600042080033d08006a300804d001e0806901000ae0802a0801b83008f348018080371b06cd14801e09672000140800ceb73b12880420800959024cac801c040fa4001e0800853009f00820c123bd80102039b8401440822e13000a04805a52b33800580800f7f034c988084080430f04bab0806c08006df113dd880c6080ca7f00047480366967e0004208002090115bc802008036af00e744802408003cb004ec4800408000970402b480bc0846cff00017c801838141c00b20b5500000c08001150800161032749005a080d4a5006bc4817c12f59c000aa7cc28035a0817cb7001794800c0800e356f79d4806c08001af2370cc800608017090025c8802a081320b0038f48014080006d5364d4803a0800463080079d005b99000c0f8070024208149990001dc8064219ccc00fc088bc0300012c81a65a86e0003077e48000120825829000364800608011d148aed08028,
  0xc4403c006690f698001206e26c001801a854001003db6c00267bd118003608007db0052b480660820fcf0001308046081cded00018c8008050f240042081b99b0001f080060814d79000f94804e0468b800a0080085f794a188318081daeb0004f8801a05981c0034058a7c002608009c7001a90805a0a3444003a08011fb16cd28800c5d6ab0005c0411f800e20b208c041c08002bd0c0544803a086ebb7000138801a080017534e484806408001fd00ba3c8018c68b2c004a0aa1055000008801208007bb02739480280806ef90023dc8026049ec800228fc1b40014058fdc000c036c4400720acb80008e57e1e4000c080a7b9001efc801a080def50013b880cc40b88000eea5693c027e08001af08004c10092d900a001b4c8008608006fb01529c803a17c6b8009e35cad4002a08024af005e8880460855d4b00003c818e,
  0x473b08004a05fa7c000c08a45850000648016a874400012362e140078054d44004804ac1c00f28670c800580801a2f01a4a880840805d13002880800608062210053348258080010f08001cf03d285005008006cd0d85a480960804a0f004b2880160800233028254810adabd38006608001bb0131b4803401ce8401700800b0305d8cc801c46adcc005a200c58000e080199301cea4806c02158402200a6aac010e080d51f000e588008080ba55000478800605a88c002808004490089f4800e6569200048083c5a10000b0801008004252429d0806803f4a0000424d908003201f8dc006407646400146efcfc002a0b0f90004e0806cc7005b3481ea0843fa500024082ee0807af5000204821cb0bf74000c55e5c4002c0e2f9400ba0800647006dd8802a080416b02c35c80960802d9d027248801c5a7710001e0807fc3001e3c8050,
  0x800329023114805441479406ae296618007824cce800ba08383a5000124800a02d480001a0470cc004608000e9982740802c0800aab46a218803a080abfb00072c804eca1b38001e035a84002c0801505003af4801008044830005dc804e4f88e80020083aa03000118801eabfcd4005808010f10039848074080f3c1002be4803a0802a55001080800608e4e41000024807e080003b04759880a40fe7d001420800be9055d348048580ca4007a0801a4d118b58807879f1c802f2a3b44400a4157d3c00b2b813e800780800119014a7880a40820d590000708054059668000cbb89b0001e089295300008c800408006c500249c805441592c00061d722800f62e6a1c00da08017f5003788817407021000160b786400a889a6fc00140800281005e4c815c1940fc005e08012b91400b880300800209033a68801408036e302b7f0807c,
  0x8007c30add84809ca24af4000e0812adf0004b8809618b8dc005819da3c00262fd3200078168af00036080263504d1ec800a18f930000608002f901e56480080edc2c009684a6a8002a08ed845000014804608023dd00250881ca0807a4000608001b11777e8800416f7a00042055914009c25eedc0048045834003208008bd1639f0803408318470001388036b9fb74001e08016a913536080960801369000b9484f8080408702880c80660805383001e18801e0807591006e4c800660e490000210156c0004096f74b00000c80541830fc0006080c4330009f0807408008a508397880580aa388006e08008530c316c8024080545f000d6c801840786c00fc0825da70001048012987458000a0803a4b004eb48020bf4dac003c024f2c003c0800511002f6c800c0800fe9012a4c8010082ba5d00009c801a07d5a8001211fc84000c,
  0x8060bb00090c807408008ad0202048060080954b00094c81060941d0023a47021400b69bc330007817a9a000047fbac8001808011c30019988060032b3800140904000054020348005208c97c001a0802cad001180803604fad400060825280030080223900353880d8080017f0f80088130357558033e085dc0100005c81f6080164f043ad0806634428c00300eb2e401e0080067fc7824c800e08007ed0a5788809c0800359b4d430800c087acbd00003880425e83a4001e0800cb3002d68800408006ad00c750800808012cd00140080460800c6d63207c80140802263003c14804e2e319000220904740060080131900135c801e6383d0003208000a3080014b03319d00a24808c8008e0803a8700158480f280ec4800400824de50004c880ea08181f70002f483e629d6c802d00800ac1028d48801208088eb0112dc800a0822921000090807e08118a9002c04803c,
  0x262a0014408002dd080040f00a56900360800de50301348010082b303000414800e23c6500034080118109d1e8803201c2dc00400801b5503765c803608006bb02671880e00cce08000a06024c002409744c005c080062f014794808e0838701000048801e080022d168edc80a208021fb0080b88086d2784c00f408034af00048c8102080102b03813083a408008c300513881740804dd70005e080ba0b5d74002248ef28006008001376303a880aa081cdcb0002e4803a080007f080021d2177a1000608421cd00006c80389ba71c0012080093537ba0080220ef2d40038080f8050021448018d5ddd4008808044d7004ee480240801d2301365c8006080106954dc388054081c669000090802c0800bfb72f278800a5023a40002080065306dba0806416780800bc080010f05ace080164e690c009688b738001803c1980008019d3802a40801eef00798082b80b1c300006084953700021c8030,
  0x2e064010208009d90023508046cef8ec01fe91a208006c57b4f000c20800e2f013ab480826becf804b6080092b3162248060b51fdc000e0802287003bc08036082b85300016c800c080826f00817c80604218140030a47a64000a08715450000488092087b80b00003480407bcd2c001a081aad30011b0803c89fb8800a6081131d0010a4805c08020ff00121c8124080006508000e936f00d004232629800900801ad5001c088008668df8003c082cd9d0004c0801208016e5020b348022080099b007a88801a0eef840090080041902a40c803015848c00061e50f80078080ae61000388800611499400220800955001b1880680800b654c9f48803a080092f004fec8062195070000c188a0800723b6ffc0012076090002808091270070e080bc08051a300f988804e12b48c01f8080244100108481d2080010f18aa5880e00398a801140361d00138,
  0x93c81d000030801a09611c0028337bfc002c0800503736dbc807008000fb15a11c809e08000f1080013d01c419019c08010fd02670080726ed57c0012080004303c10880320802429004b04808454011c0114c4dccc00400800fa30695f48120081c91f0002f480fc038c940176092d75900004080060802ce106c3dc80460f394800080a50d8f00000880e408001af08003d7029b31007644880c0054120b34020a07c9680014080009d08000bf17f181007208097b1004a2c80180837777000284800a019a8800260bff54000c01c5dc0088080020b08004bd01341d028a0800d8b00b5f08004080040f0456488020080035b09f2088060080052fadf5e880840800bcf003740800a42a38c007408b96400060800d550177e880900804513000a488022055674001402adcc005a096518006405529000a208088510015fc800e4c56b000640853e6d0000d8802c0800e21026bd0801603ef640008,
  0x8063e900f93c8068c1b31400060864c79000040801e01d1ac0076542ad8008a10845c002a0ab1b0002a080531d0026048018080141b07af048060095c8e700002480181eeb2c0036080007f37b690802435ede8002c0800e2700317080603639b000526e085c0048082af5b00027c8020245dd401300822c550006248078096764d000024818803e5e4002209cee80068080e431005f38804c2a54f000420826e7300012c809608002c508003f101d4c1003c0800bb91897c8806e59f4ac009a0800b7b09f64880264cb2e40010097355700000c800e64559000be634f2c00c0080ff0700233482728ac9b0000c1e9a1800060208ac00220800407b60448804e08000df08000e904ceb50020099e14001638e8600014481ce8010c0800e8701512080d813c7d0006e0e70740220154c7400620801d5d023f50820a0bc04400a6,
  0x80035f008b888046080195100cbac81ec1a261401140aa01c0398081140b00061c8052d64fe800aa0800a75121aec80220304e0004a0805f09012d94801698e0e0000208017270ffe0c800c080022d31d39c8024080476f00116c807008000b308004bd059ff5007e36fc60000c080028d7acf888008cabc3800420377ec0042043df001f6080009708000df06b70d40560800c41002218805e0800f250950f480741ca044011a080258d028f00813008003b911b560808c08000c5065918801008000e927b7a8801e080069d003084800e08020ef0515f0801083dab0000c49e048000251cbe400ba080224b0ee160801208059ff0089b4800c621ed4003008118270009dc8046dadb88009c164700001408001fd017c48803a080563f0006e4801208013bb00384080d4080bd8b000368851c302aa0002812cff0009e0c930400b40839e0f00007c82167ef340003a0802683027a748018,
  0x82310d000d988012082d5890004bc801a0802e2d00a100800408106eb0004c8801a08001bb02b6b480360801d87170168801850a698004e080241905314c80840416b400300b386c000c080035f00bbcc80281b4b840062081b5f90004d8810e080009703b59c80e40b67d4004c490fec001221268800480800e9b1490e8807e0b45640084080750700674481980804d270013748302080094d0334f0828808b0023000080804208174d1000124801e06d7c0001208001f708005030079e5006a0897b3b000018805408002692bd160804e07fc7400180a05a8900000c800e046d380016080ea4d002ea48066080109d0063c08066094fbc002ca517e400cc07d6ec002a08d166b00007080d82ef180001608019a9001944802a2610000012080048b009324802a0806b27000a68805a0801181004aac802608107a100029880785d4228026e5460e4006c0800d3d0307bc80121d13c00014,
  0x8000d3104640818e068ee4019c0709a401a68ff360011e0801b911b230480740801625000ecc8012304678013c0814ce70007e0811424c4380056080b213000d0c800c8d29fc00c034ce8c002441c4a4005a0818e7100039880b2637e54002c0810b9b0030a48010aa3ba4005a08001d30118088020559358003a080378d0006fc80ae08000c708005ad02164900960b17d400f60231c0007208a769b00008482f0d40a7400540800be10035748024080161300121480120801feb0009c880a80800841001b08800419e810001208003ad003ec4800808129c700141480d002f8bc00422928d8003c082d2ed0000c0836c080071f0b47f8800e94097c00181be87c002a660c380048916ee8009411cf1001b60806fbb00039c818021cb4c017409de3c008a04c968003e56e1fc001e102f100036080138b0281148016,
  0x35670002ca9de78013e0801d9f0092cc80580807133004e9c80780800fb301922480561bf470002402ac38025208016190caeac80760801d5d001128805a05f5ec00020800595015ac08028080487901cd7080260b5dcc00160800b5d0022c8803c0739800042b33b5c000c033ce4008c186a94007009650400aa1613d801ea08024b50006e482420800067028340800a08000e555ed2c803802ae8c001022595400180814e2d0009b48006080025f0146a08060080014b018060805c059918012c0803e09005530810e080e45300052c827459d06c0008080c5fb0001c4800608037df029a1080280800fd90013e0807202343c0018084912f0000fc80261fe640001c0369a800c0080067f007b48800c2a0390008a080289f0169a4803208017d5026c788016080040f3123b480060849c0002008001fdd6a600805201ef9c001a0d80580034,
  0x80089b0282a082fe01989c000c08016eb1f21ec80320805a950016a8800a080006d2e926c802034c5140024080451100135483d816d46401de098b20017a46a6ac003e077fb0003c086411700011880040804a0f0193b0801a080015111e39c8016080029304473080488c4180005a34f26c00320800443080044500f219002408002a50065e08012085333500011c804006e70c0056072590002e272424003c04eef4002c08078830003c4801610204800726ec604001e08020a1000c78806e08812dd0000ac818a14de8804b208058ff003b74808405aa04003a0b6e68003c0800043080074b04a7910018080044f01206080301435800030083d6000440803533018a1881360800d0319607480e608001d3017fe0802a08753c006408040a30005dc800c1c9dc4007a08000c5024028809a0800abdb3006480182057dc012008001339f117c8002080011b047f308010,
  0x80031d02b018802408002ab02219081ce0f0cbc02164d1dd8000a38f214001e08043570011b8802c4c2ce000640806cfd00031880920823d3700038c805a080092b039a00807203157c00360801f39000950802e264894007837128c002a08005cb003b10801e0802fdb04acf4800c08043cf000c24800c024f0c002c076fe400181f40d4004c080a3e500c984802408001f3047f9480540802b31053bd4801808002e30098048012080052908a840800e0bef4c007808005db02c2648172080071f002d9081680807e91008280827043dee004ac0b170a5000008802e080036d06c87c8008080051b0285448028080d08100015c800c080011936c66c804a080f3190004a0804e163bdc004608001250d972880320802e79065764807890f38c004808002833845bc801c0800c61001f8c803801ab9c003c020ec400040309cc0006538620002c080a18d0007d8804e08e2ec0066,
  0x7e6e4004a0807dad001df0801c01eee800144cfd5000f60851dc300002c847a080010706361080c616b2a401f24674e0000c0653f8006408003131f59c080060ce904000c37c7c4002c0815e210019c48022151e0000840eaa3800a808016db003768801e093493900000c8006a8e5200068a9d1b000040800209080026b03c979000652a12400a2080223907e018804a130b4c0010080035500846c818e30b278005e08016bd000a2c80bc3c96dc03d81d99ec013c3f519c003e080878f0024d08070080002908001850f33f1000832bbe0006a08057a90023f48032080bb61000148804008004bd2a574881ce080033b2c7f848038080cdfd003ee4803415704400382b98a4001e0829b3d000c38802e08011590041c4807e08005090e7630807808000b301ba80805402fd4800720a5ef2b00000c800eb73938002a080e807000c8c80f42fe53c02a2,
  0x83e4dd000504810408013d504bc64804e08c47d700008081ce06b09c01260827abd00059883c4492db0001e0a2a5d500000c801406ed64003c080002908000b326eb15000a0800c0723a420807408196f3000658801008006fd002bc880720802231000a44807e11e3080054080089b002a908014080701f007d388072ca3f34002a51403000121e1744019208020c5070bc880760808225001c2c80264acf9000229a6f5c003008001c906ca8c80060801337021f008006080048b06f96c8008080026b00c3c4806a089d975000090809c623058070e08018710404ac802c08005fb0040cc800401a394005a08002810110e8800c0804937001590800e0380ec003009399400341824cc00060983a00026080017b0098cc802a0800869bdc400801862e270006c083ea310000888118080048106e5988020080c685001d7880b80865c80006080047f0800713006655003803640c00c65373500016,
  0x3d2640006080642b001130803605d5e4008208002510dd1c08018080028d007a70802077f15000400832e690003f083383230e00142081027d0005dc8036062490001801c44000780800d211cdc1080b65c2c04001208070c3002ec0801e08006f717f66c80fa07a01000480800751284880816a08b3063000044800c43573c00040805f1100129c800c08022e5004f7480360804d0500c768803213b254002403a73c001e08003130168a0800a083a9d90006548008080836f000f9484ba087a98033e0c3b0c00ae06d610005208261eb000f54800e08155b10009d0800401a358001210c5fc006c0388a4003611b380000808000492149908034025cc800120edd140102a7802000560809b950059cc801e0800b655fbf588004080007f1cd1f08066030d2c0014024734002a080cae500033880160800a6f4cb05480c808002512df16c8064,
  0x4a62bc006208002090686608006080179f05f1c4802408005ad0257ec8022097d24b000018815c080136700117082ae080715d00031480283fae54000e083f24d0002c88034080033b19fc20800808014cb0454f0801c4d5c3800aecde8c400c60b1450007a02e0e402da08106d9001128826a024c5400200f9d0c0006021598000a08002f50e9a84800c0815c310003e480081676b400120d3d78000c080017b01fdb080220802d1d0005ac80501d14fc00a60800b1b00348080660800c5f04a85c8044080944f000c44800a08009e30026e880a81458d8000216961c00dc4c6ddc01767c88e0019e080303b00119c81f8097267b00001c81cc08016f901301480b602e5d000120828aa1000194802801c71c00260800151080017f191271005aa50ab4003a05263800500800d03001d18800acc90e400420c82b0005a08008e1001d7c8030d4d4440200,
  0x28a4d8011a08030c7002fc480560800e75023858805425d900004c08279470002b8811a08008ad02522480fe12a0880474b251f000ea07c43c00d6bc7db00014196a080010080175d000c78800273803400a804c9e4000408009250158f4807e080004913af70800c087f619000078802c080b9cb0014c0805a19e1e4004008026270163d4803e08001cf22c27080d2aa2d1400d0080ab010004d4801e080010d81aad08006085b8cb0000e480240801549000c6c8002080118d3c611880640415b001b0521e5000ea3257dc00200800425239894800c080c1e100799c80ba0802a010345108202cf38940138080373f00503482e20e5d8800080800bb71399a8800c08008f97d4a90800c336338001021f048003e08001752fc2fc804208602ad00009880280801d7501249880b610c1740016081cac30001b08002080064118ab34807e54a33000180807925000ac0802e,
  0x80201b00f78080c838ecd0004e0802e9d0009dc803c084d0c0006019ab0006a080008b08001bb0eab65006608a7a01000030802a080002527263480420800ac10778f8812c404700006608004cf51f51c80386226e400180446e4001c080007108002a515cb4d007a08001d3017288800a08aff8b00009c801225aa30000808017b912f5e08066080005303201480720806607001690808a0b55d40046cda5b004880803cbf0004c082a408005150973f8801a080c5750007fc801ea27a48001e08008290fbe4c8006184340001e08001f329c0fc8076080d375005178802a1f845c003637baf8000e080006d0649f48036080353b004f30803a03294c0072080970f00628880440800fb500223080129bc314002808077ef000294800e0800aed002c20800608fd3c1000014802208000499211b080080db980001c0800a63008778807201f9bc00600adfac00680c99bc00280804c67002664807e,
  0x227c540010089c4c003e0800fe90b82e880240808eab000560801008062d70063c0801a18ac54004e0800593003ad080361fbeb400521208a0007408018d70b736880540800259080036d010eb100c408007bb0446888032080035f18680c8018b45e1c003a05cf40001a083819500012481380800815005294802295c8f802a829480801fe12d3fc02d0048f64004c08003590a63ec805a0394e000783cd89000020814b400120802b3f010978803a0800c9108267480140ca4ee7000004808e10bb70004408016a9001168802208002f5080048100b2150006319248000c0800f6b021a2080900824d6d0000c08072026664000c09244a500003c8014080094d0066bc802208016190052c880e40e997000260221b4007201b860012002f9200076080013700e13c806e0822b11000de881fc08005cfae3a2083bc0823623000dd88082080849100db84812c3da7b40006,
  0x64f2d800f008046b100049880ba080c1e7000d5c82fa0935a00218034db0007e0808a7900b92c800608001b1028e88809608d398500001480520556f8006008010f1001de8819406f3d000dc2420280098334628003003ec78007e08005d50d07e48006034ba0000a0802485034c8c801e08002a519161080260b884c00060801b9100105880640832a9d000510800c0ab5b800320800fd1003f348084083acfd000074804e2ac83000a00805f5700087080080801ad7012800806a4251b40038a8ccbc004008003e501cd648030036dd40042b4c6180002081302b00033480a255dd10007624fe640492080008306ae00803008002570082e0801a01d554009c0801ac900229c8046211998019e080127d0824648210023724000c08012b500147c803808000d302993c80300809ce90002ec800a0806cf5000ab080b408214870000d8803208206710013fc8060,
  0x990e4001208030bf02220080300801ca5008ca080e408ca8bb00001881ce08020270c66248002080487902894881ba327c6c03140800419080041b012dad003a0800329015b58806273f3240010080044984fdec8050080023b42a22c800a115d10001a080241700b48c818427dbb400202278c4001e0803c8900692880dc0800283080060d0097e100ea072b0400cc7ff17c007a080028d00c440806408000c501984880800808a850003388220080033b080047f007b79000c0b9ca000440619a802040ce830006603f64c00700800ac109347480bac9d710000e0800b2d3a388c803c1b7c0c00c003503c013e0802e39000560800c5fcd98003608013070064fc804c080046300b2a4804408210c001008006f7002694801e08009e3768420807808646750001508042080bfd5001e548072081019f0001388006093ce4001e07fec000440394e8002a080265300069480b8086dc550000248006,
  0x4abd40009c249d380030080010f02908881ca022ed403ba2d3c20024a08002f93215f4803608018b90b1060801a3d62c40022041c2800ec6266f000340f74e80006080052f2598fc80020a6478000a3e0814001e03d248006e080016f00f1f4800a080c8ef007c3880020800bcb0040dc800a080008908002e30b8801007a08003350046e4804608003716e5080801276772400082288b4000c032344000c08133e70028cc805408000e3080045d02344500100804511004674818608385b10000a887220800a6300742c803c08002b3009f7480040c5c1c00e607151800040800065080029502bf51004808020ed109aa0800e06336400280800c9532136c809c080033b55fdac808a3d04e8000e14929c001008551f5000114800e08360d10000d0804808216c1000380803a0803bff0006b48026cecfc0003a0800ffd0ef82c806e0801d690d0370806a08015d70410348032080008b599978800a,
  0x800059202c74801485b63400100808d4007209613800066b4d8c00420280c8002c1041d002e2080b52d000fa480b208000f108001250e17090032024e3c000c08f864002a037d08009c08002c5054100804e02d1940004080021d024e7c801e08000b508000c1019021006c507468006847c288002e0800c41454c8c806c5b5624005408011c3005e4481b6347b50003208043a90006f480361ee1e00096052de401d406ccac00d8129a7c002e0801087075780805a08068bd0016748030083a8bb0000cc802408024a104848c80968d75a800c208013930f9964820406806c00cc05160400a050cd0c0006080f3410041e8806808292c30005f882fa08002c5839254804e2f06a8004c08161830008d0800208076f1002a4480a06b6034001e180000b247c508030353fd00002039ae40040085d4d3000054800e080115f00deb08028,
  0x33590003c0a3fe800300805cc9002ed880169acd4c005a08060650005288030288eb800321500ec0034080006d08001fd04644d002c0801aad01cc4c80180800a4922ccb4801e0ee83800640800b0300240080480804be5000870804a3de90400240800503110bfc81680804d29001784833c0801e4d03a1bc80520800a7b1a0ec8801208010c1001884800c0804d5100542480360f1800002608260450000ac8064100001708000f11bc1ed403c02e1640012093030000c080006d0eff58802a0803209000c0c80321afd8000540802027001238802a08011ef02f5e482280507dc000a080069d005160803008015430fdd4080625c40c4002208023290073688084080801d005f70804e080562300180c802a4d64c0000608009d9003ad4803e0800db7055a38826a08008bd001c8483100e9a3c001201aee0001e082ff7d000714801a03a4b000340801a7b0020588044082c875000a40804c01abc80072,
  0x802dc701a3f4803808005150050b4813608001a503ce88803ed07c3c0124080a5430018fc808a0801951011910801e043b3c0062080035bd8abd080c0029890000c08008a50025b880720fdf9c00ac0805c330071ac8260170294014208779d700007880140835ca700019080ea05e93c009409b4cc0008681adc001c080013902ca54806e0800815007e5080060c68aab000004809c9e3c5c0016080128f1ecae0800609912c009002eca4007a0800a1f0699808018080385f033550805e89ed0401be080009d032e5881300c8598009608055510026c4808a0829af50003488014a7aa3000960663140004080048b107f6480060801fe10faf508014120a48010803cdd8006025ca38016c13f44003e60807885005a7c80303b14c40012087610000c62b538002256067c0036025a8800240801f9100e5e080300804f850244808008,
  0x29ebc0036080017f5a1740801e08378e90007d4800e07bf28002487e62000f4080022dcf53e881ca08026d500cea48684032ef4000a09e568001e0f0f84001e6c49500006081cf3700026480080a0e5c003c080019106615480d008034bb025e54801e0800071237c60800e0800cc710b6c480220800d8b006b40800208098090001f48030033a64001e0801ac9000d6080280816793001890800c08000972c887880864bb09c006a080274d0a4538801890af6800140802a73000d00803008053950031a0805a0f0db4004c2f71bc00a2080013306531081ce1462a40042080004faa5fb081b00800ab5629a30849ec5b77c008c08487d90003c480060800101030f1080244020c8001e08003fd8719e4800608003b901d7e0801e08002ab00b0a48046019a28005008e1953000028803420faf000380819a0000c1fbc38000c0803feb024bb080ba081e33b000184804c,
  0x243408003608010e700a02c821e080094f2e8f10800c0602d800124d0e5400461cac28002a0800c770106d4800608069bb005448800603207c00320805e690007d8800a11cc1c00080d3b7c007e08002a5953ba8814201b9cc0012080172700387080683bdf40002897e15000029b1bfc004008000df21948c800e80c1b0017808001df0c52e0806e1bd024006a0808a5b000ed081b808000890800115058c4100642eb4f8004e01a0ac01d4080017f032eec82de5014e8007e2496f400360802b27000dd0806c54c188003008044ad01d12880ee09b3ba100000c80068fbe30000851172000460803341002dcc8044039f4400b40f79040022aefea0001a0801df90e9b4c80cc049f94003c672ecc0042b4e9480048080a2f7009d4880101491a8000208027770b6fe4801808001b7080055d0093c5005e0a90080006,
  0x80003b080019104950100540c2a480008080018d06fa1880a80f5818007c0800f535b140080bc080033b026098806c3af2b000d2082f7430000c4805a4d44a8002e09ca02900000c8014080a72300c49c801e4ba178005408023c500499080482026a0004008001cf020520803c115c68001a09259c50000148028080003d06e3ac8012080046326cf40800c080035b080048b00c379000c14d210006c8692c800a2083ef9b0000cc81c80804459016c1482284b1b6c003002f37c00140705a4000a51364800200802add004448802a0947fc01c00800bdd0014648036080095900a36884100ac4db700000880060c8ec4003c470eb4008e08014bd003828802a01fe24001a0811087000f50800c08000a7041fa8801608006650051fc80084ceae400ba028b28007813c1d8001e3b9e84005e08000a36efb8080f630387c000e0806fe3002018801e0800e1d0a6dcc8052,
  0x3b753000400852ba300003080141f23c8001ed86b9c00060fed400012080397900151c800a080253d0424988096080157d00365481d4071a0c02840808e75000554800464be1c000e08004eb03f1b880120800f2900beb4807683c118001e080088300ca74803c080016f046b84804808003550a9704803e0800af3001a4880100800419028ba8801e164e74008608001750f7e10812a080eacb0001a4821012dd3401100803a6d00148c8034080a6b500a4f480921a15f0000a080f067000e1c80a401a6cc0006059818000c02e9f0001c0817aa30000a880200d2c58003408029e9011790803c080023908a8e88062080051b0049fc8084080092f012de4842a0297a8000216c0c40048080a793003adc8012080061f00848080780800841456d708012080132d001f0c807802293c001006159c00180803cb501e39c804808014e724df74802008005bf00386c800a0229f80024,
  0x80275f000c64804808134d700330480fa08018ad02a5d080180f4140000e0800095080049d028f05025853d9ec01e60800ec3352ce8800a08002690de00c801208000e508001850123f1004e6dd01c00540804bf7026934824209240802c259ff1c0048662a9c001201bdb000241ac8f800680800d4f0028d8809604c2a40072a2198800827e0e34000208378a9000040802e0203dc00320802573000a00800a080011528dafc801e08010215c20b0806e0800fd300422c802a080083f00658080d0041460004403a29802d03f1888020a0808fb70006a4800aa7a990002c01ddb8003a12d17c007e0812f770014b880922681fc02ac02210c000a63a188002a06228c000e15daa80040056028003c088110000c080718301d9e8801e04c89c00725e1ef800189002e8003608005ad00a11c8048080002f080009505c965015e,
  0x80102b04b0b880600e2978009a0b65a400780324840012247e90004e08d0cc013e0800e950050b8800e08dd50100001c800a08000bf95dc4880140800d871521a0801002bec0000c08000613d51f8800808020b903f848802408005ab08007e10038f1013e05d38c005808001850754a483540802ae300321c81ce099360000843add0008208010a300174c806608086c300108080ce0c16c4001e08085cd000398800c080020b3ac610802804be40000203ca7c016e080585b0272e0826405aad80058080214f0014288002218a14001608023830819a8800e2f2e8c0028080047f005bd480321ea2380010080490d00d8a8805a29eb9c0072081124f0003f081dc06a76802d60f7abc02625abfb800de08008f50ea69c8014080138105e8a4800608b298000c080014b132400800a080013304932c801803d71c00961931700008084f0db0000808006,
  0x801d21044d4880380ae1be500000880040807385015d2080d8049f50003c53bff8002401aaf0000620eeb4003e08011a7106fe8817ed90f8c003027378c005c29202400606856dc00160800fd900a968808402e3e0010408016d30071c882bc080005902af6080740807e6b002008808a0803eff0048148054d80d84008401a354016206fb50000408075fb000dc8803c08437e1000330802a1a44bc00060800049080044305db1100620805d050202cc805a14ed98002e17547c013ecca800015c080038f12b9e880e426238000020800f31026354809a08002230157c8800e0875dcf00007c800c0800aa9001dec800c0800859002cd48048080141b01d96c80420800527022ee8830c0d1bf002520801e010fc994809408012bf0024e4804208000e9013c80802008054a9006a4080400802c0f00edc080140800e750011c8801c0888c3300006080500806bff00a4c080c4069e5800b0,
  0xd2cf48000c292a7000120800407008cc4801a066db80058cc39a80020184e680118080062b0a73e8802625495401a20800905bb2588800e080085d5d9f04809a02d7c800020a1435100001480341fbb4c00a802ebe4008401a2a4004e0800de7254ce8801e0800137216f24822808121b7000b4c8006080189d05364080020558d40036b5319000cc080043f0038d880c0273878031e082b1110000748004080025f00fb3480140228ec002e0803d8500135080de8158bc006c0804fd901d994812c08038d501aab4800208000ad0188808022109b9c001203a4880096080448300540c80b002b0b40018580784000608161d7000130801808016ed0029608052b0a33c0080083d4b3000554807ebf7f80009c0820825001628813c2069d0027e08005abb8e1548258080b8070002a4807e088d29b0000e880c4b6bf20007a0806fd7016b74800a,
  0x22fd40056080042d01aae8817208016ed001b0c812608ec46500001880540761a0005c080028d0137f880420803347017d2c8030080191b01891c80280807b170023048390084eb5d00003c828e0807859003a38811c0800409006e80801811fb1000e408014bd0061a880540bbba0006a080044f016a94802a24cb28003c93c54000080800685030bb08048080011901a4e0804802d29000604c2070008e08053410005048020080023908002e70232fd007e0809409001658801603d224001e0237f00008024b800058080016f04eab0802c08005952a74f880b209da1c00020802419000a10802808778630000c081ec084f5e50000a882480a44f8022808c31730000288384ad2f00000465bf6800180821c47000fa880141a81200006030224007e043aa800cc08000d3012e0080580809ac7004e30801208038710023dc800c08518f500015c802a080006508000c11fe0c1005002f860007c,
  0x80f67f005fb88080085215f00011881b60800eb706797c80d20800b23077528800c08000952cab5080be0856efd0000b480182d68f4001802dc9c00180803cdd01abec8024725784001a0817acd0003388046080ca0100275480063e085000188625c000a436603800f6abb9d400ea143eb8000408992e900009080260922840016ce2308009c0800017080001d0c6001002008076c3000640805e583e240036066408003608000e972d14c80b40800a630077ac8078080056500f41481aa08008693bc58080064f863c001e1143a80062ae9b8400780b323c036408007730db5c4807808536b100003c804e077070004a08026dd00d864805a04e24800309d1cc8003c5162b000dc6cf228008c08000e323d5c0801e020bac001e027308000c1a70d0000a080004f03d614801a0886479000088804c08004d5124770801e71c8740018,
  0x808d5f00032080120803aa9000bfc8006785c900010022650001402ee28005e023f1c00442fae74003408023d500786c80263426d00034080016108001cd1157b90042080560b02e2fc80268b89e8004c084060005a04137c00620801d870879e88048252ae800124eba94058201c27001ec1146e800105cd8e800f21e3db400120800d8d296cb080180848c000be08040df021b1c805a2378100012080a715005034809c080657d023b74801e08012bf016458801e027f54000c0800b7b005a3c80500800a57007f94809a051ff0004266a044004a1ee348003a0d6e3c005a08d687f000030802608021f5019424807c08013ed001cec801e03ad10003c1f0ed80006039abc004e0800191080033505a1b102e44e4d380330a7bd38000606953c005832c13c001e028950000c08156d700070880c0,
  0x8046b1011e44803801ed3c002e35da08005a080a1c3001974801479f46c021a049fc8004e0804e9b009a7480cc1bcc2400060806539001ab88050080025f01aba880b808002f90364f8802c08f468500001080520807d4d004ac48026113de000be66953400b6036448001608001334e28148026027b00006c09bcecb00000880180800463004d98809c080034708005cf008bc1023208006cd01b8dc80840801c8d0131c4800808004270035d480220803ba501f50080380801709159230800c298888000ad2d914001208001eb01b6c08026080166d19e5bc801608004d55b38a88068043048009a08025e1094e24801a08003fb00a6d0801808072250009a080d6080064742266485d80806a070111dc80d6c1399800d80801a230045a881b0080ca07000258802c0e7550001c7dacd80032080aa350004dc80340805b2500033c801a080013305dfe8803a279a2c00b408016d920da2c801a08002ab00ef988024,
  0x72e70000c08002771d13d8802601a11c0034080029302acb480f2080008b01ad40800a08003fb00d31480260859855000260805808026690ce310806e08001610151e480d2066e9000700803bc30454b0801e0803d75000f84816a08003970e744082f2080044f080048100d7ad005c0779fc00126aab00002808006f13fbc70800208024dd07b494846008009add87df4800208040a90014d88010080021d06a1288024080e16100018080060800e57063d44807a0800097017d80806408085f901525880b02a96e800420803cb50503b4801c0dfd4c002408002f901ef24806e0801c4f0b71e8800c0801f49003b60801875673001800800e87002e3082460368bc004008003b910e8f4802606d648001608112f900020480180b4b1c00065bc350003033afb0000c01c8d800081ac7b80208080035b2437f88008080020b099bd8800c025310002a0800c5f00734c81964cd970030e08011c3000fc480a0,
  0x801bf7000aa080160801367004ecc807e0804783001a888048083c7d90000788020ac9f48009c08013191d5b108016080010f97799480660801f9107b858809c01d040001e0804d0f00552c809208cff5b00002080820806d0d001f4480080818dc900023c803c27616c01f089847c02760380e8004201ba14005641c008007608003c708008cb00474d0038686ad400e20806b870019c8826c75c560009646cb5c00ca0801fa5000f60801a8fc7140034083ce53000384801e0ce83800900807d630006a8808c1f8950003635bcac000a0800f0b047f70803608014990179dc800208006412136a08198080014b00b2108010080392f0005708020080aba70046f08028302dc000500804b1f00046081da2067a4050e08739000420341c40072ba2178002c01cb70002412dd08001619440c001208009a302eea88042080eedf000cb48026080631d013a68801c,
  0x8009fd003e4c805c04e37c000a08000b5048cd8802c01b7d000461c1ba4006e0958e8001201b68c000c1353f400400805fbd0007d4824e0800d794fa99082be080120d0019b481bc080c839000124819e08009eb02084080341522c8001e488154001e08009ef0243608054081497d000108805a120984008c0801c4b0d5e0c80047885ec00060800f3159d078804408035dd04fe10801e3558340076080050b009678805c0399b0006a080008b020ab4801e4f8660002c08015bb1f9058806a08027350310d480720a2ff0000c244188001208002ab06f9cc804e08001a3d46ef880260800a3902cfd481ba08083d500313880140800c61004510802a208eac002ed90ce0003c0805d4f0004988072080955f00e3c483c00800119080017f1c3a9501ca0800097023410802a080db17000a7c802449e1e4003c019dbc006401db44003c0801b05001f5c80240803ed702124c801a,
  0x8029830061a4801e027828002c0811b670030d080282b13400024080526d02f8388024080067903cff0803c080102b0083b880800800b9b00a148857a0803eef01a5a4828407ccdc00129f5e28000a08654ef00024c8002080006d126400802e0803835007b84808a0a57b00002d3f7d4004009f534004208173ff0006188002028d2c00c60cc998000408a4d59000030808a0801e89000d8c804408002ef112d6c801e0801b9d001388801201f00c000a080002f08001390852610032783a240004028df4003c080065b1b13bc81340802a8300878c814e01dd78045c08000d3080013d3a14c1012e080481d007e14804e7caee8003c0626b00022133bcc0038033694003a08041bd03fee880d2080091d03abfc802040d56c001c0817645001f148020978ca4008203667801200ce8f8000e18e2cc000c08a00bb0000448018028d6c001e080ad5f000658800a,
  0x19ea400280800e1700498c804a0800d550b7b9880427dbccc00063f0c28004e08082df000e0c83040bcc6404d6080058f01dab880ac03a1100030080034700b790800e01ef4c004608080f50086b880968c757c0074080022d020b6c8036080003d08003ad0a0e09000c0800fe90037d0802808030e50881a080320800d0f0015d4804008002930c66e480d8080033703a5e4801408024cb003dac8004088e4cb000054800e08011ab022580800a080015d00df8c802a249dc8001401abf0004e330e9c00585654dc006e150748004e0824ac90000748450080b9ef00034482ee0801efd000890811ad6708400060808ad70127f0805a947834007c1983840074080011501421c804608008270a1310801e0801511007a94800e0803cf1000b48809a0ba56400188943fc001202d690002a222a44001a01d6f800820342b4000c2752a4004e8b3c500006,
  0xd602800f6177b840006080a88f00a6f0806a0800067080026b07335d007827f024001e080009d0ae510800c080576d01ef18801e080074b016d34803008010e70e004c8036080037308007eb004ef1001e0808bdb012fcc80420591f000660810b25001494800c30f83400420800b5701a7488014080004f080010d07f941001c716c58008c0801bc50031d08226080468d034494821841ea0c000a0beb600008101810006a0f471c010e080041b080048b00966100de08215c90004ec804808006f163350480740804f2d0049f4804008133630002f4809e08042290421308072080486d000704808a08002810268888010426d98005c3abce0000a8894c40012080077964c338816203db0c03aa0801b2304ae70800c0e7d180060081068b000428800c08019ab0012208064081857d00034880fc0800449009ae0811a08003710068348026080327b038da0802408048cd00bd9880043398d0007a19852c005e08005e796d920801a,
  0x805f9501a0c4800608043930034e0806620ff9400800801f9d00c8cc805ed02ee80008084b2690000c8800a0800133080021d02565d002a04fda0001a053e24004c080c9bf004e9c804e0800d0339f3d8802a080ace700270c803c08ba64006e0ba230007c0800871093498801802bd5800142a8ec000e208000ef01196481e2080ea5f006bf8805402fb9003340807603001cf88258337ab800420801583004164800c080049d0cac448078080071f0385ec804201c2d8002008016f7001b08802808034d3000ca8801e0800a57015fcc8026555d90006602e004000c08001a303100c8046552ba00002080009708001c905de8d005e281fa000185844f00008080025900686080960706ac0030024bb4000c0839f3d00006481c27d697800de03f6f4038a0202b8000401b7200092021ac40090080044f18756481920fe698005843bac80050,
  0x8040bd002394801a128a88000697b65c004608026650695a08012080bacb00905480244a7bac0014080033d008b0c81cc098787d00000c813a080017f012dc0827a08089f500207c8020d3cb8c04b408006fb004224801a06bf900018083d999000040800c08244990001b88076080d7a7000684800c080013d08002810b9e750096080006d038748805a080305903b4fc80320d2320002a082c7b90001e4801215bbe8005408037d50158c08036080215b003f7c80160800acf509268803c08005a700f4b0800e0801b25000cd4804e080132700144880c4034230000608016090011c480ae21556800aac3f8a4001608004e142880880142db360000a0814bb70001a4805408060ad000ad482ba0289f004e00801ee30617b080720809df1003ddc802443501c00400264b400240800251014f6480da084cb3d0001488024082604b000380809002336000180800d2b228890804c08002a10147d880060800db72b40ac8030,
  0x800557008970801e051174001e080665b012558804208005cb002ea4802a0802ee7001560801e10392c0030080b24900558c808a08050b7001050800208044d70006f480280802e390033cc80800e4454000c0cb80400360801dc5000ab8804208000df19837c800408081a7016b3c80920801b91000cf880224cd2440024080024140473c80120801945005268805c0801639000a008078080d283000b90807608005514cd78481802388fc009c0bb35c001e0801d21013ef08002b5007c002aaddc080042080015b04408c8010080067904203c824808b6ed300004481a8080031301a06480e608280e700083881ce0800529071b64818410debc00ce080040f1ab988803679a6b400120c1a98000c6dd72000520834cff0003b48030080528101e45c800808025cf043634801c081040900162c809608000e3043ea8805c203d70000408017e9020bf88144080015d02e3208014080097701f3e8802a080025f1324b4801c,
  0x80031d0063248002096020003001aa400036080038b18dfac8006080ea19004cb88234080014b083f60809008008ddd35ec08048046ff0000c0f8398001c080002509bfa080480800949081270802008576190002f0805e080264b00183c8066080159b0053e8807a0801147006eec808a08017cb003e80801e08038e100053c801608061ff00049880482362f8002602fc4400ca083452500031880360809f91000264807e080050ba704c0801a0804a450290cc80222e9518070e043d640030080002f080013d057ce5000c0804de100a9748048082152100141c803008007bb15d34480440fc3ac000c152d2c0036a33c1800220802c1703ed9c800e081ccd50016e8801e080035b05b2a480600996940046080013900bc108084045df8001408074b10044208040082629f000060800e080775900241480060825ab30001d880101000053a1a1088036080070904c40480a40800dab0029d486720801c8b03724082520802db301fbf48016,
  0x821dbb00059480ba4f87c8049416bac001080603d000300803a1503eab083520800905002eec803e1d1b30002e089875300003c801208005fb005010800608050a101676480140444dc00225c6da80014065e7000240800bf5006b988036086668b0000a4803c0566b400460801247019818800c87b7c00018172dd000360802cad01076480320800e8f3649c08034019b18004a7818bc00220801c3300840081aa205eb400ce080032b462df081c660d53c03f6037f6800720861703000054801213a010002c0983a8006c0800427008f60801608046d50010ec80060800eb1006e288096080b91d0011948062080bd4f00612880c40800b1b00795081aa0800bb9006b94800e08004190e74c080364f204c0052055b90000e456b24004cd1e8cc004a080ab0d00a468801e139474001c080a32b00090c805608011e70bd578801e0282dc0034,
  0x800011080004910c201003204513c003a0292080036c15aa400ce5cb760004c080081515f948813423c7e001ce0c654c1000004819e076be8005408009a3501e20806a7156d4001e10000170c6630805c080682d0019288028080016701f428804825aa4801320806a870131f480f2080078d0a3430807808001a317fd40801e082a07d0000dc8076033dc8001e20757c0006028dd0008a08001fd00e34c80da080e93b007148804e08002dd08005ad00658d00220903b850000188024084720001e0869b53000054802a080020b09b7308072080024b12b2748168086dc9d0001448132154938001e08065ad002184801e03cb40000c080085352db08804e08000470c93248020022eec001c08005b300666c80200802f6f004a44804618cfd800300800529063948802a0802135000b4c80b00800c61005d1480060981b800180800cb5001bb8801e0480d4009a800658004402c6000052,
  0x80f605000664801011ab340014050e240028081cc9d0016bc803e08539e10002c0806608071ef001ebc80181b51a400847c90340004080005308000c10581ad008608002090196a8819608009eb00ec94820c02c6cc027026c29c00d208009770fd5e0808a080061f003afc827408034c9041b5c8032388f00000a080112d04f8248002080091d005618801c08001750a9890802408005f30032b8800608001f769ef4c8050029504003a08178d50022c8804226fa5400140807d8f00d16c802e08188ab0003c080120ea48c0066080002f080008b9d03510026572abc000608001a5008888801001c278008c080fe75000640802806dbf001f4088be2900002883ea06238400065d0f2800160800de7006234800c1d184c00ec107914001618d620001e08396400b408003e5080094900407500188adee402c60800bcf1a3800803c0801f910042c880422bb52400401295ac0042,
  0x8000671afd2c80a2080071f002d388012a25524005a0801039001e20803402ad6800a816fba800321157cc000603129800180800151013c78800682e544002802f124015ed8665002da563c1c001408341590003c48048030e6c001e019c580022712b6c000e09e7fa900000880346c9a80005c0800e6b12d138800606820c006a08002ef68bbd880680f5288005e021c2400c80bd124001208000650761d88036081fcc1000544809c08009a900355c8192050de0006c08033eb002a0881ba080037301b6cc80240801723003f54801e056c10000208015490029a4801e02cdd0007c04597800185ddde800180800989001db88026086574f0000dc80a201a668006608233a100076482980a1a99700000c809c080283d00482480d8085001b00021c80c0c61e9c000608003e500a51880060efa54003c08000b308000f110956d0050,
  0x802dd3000d0c8022026928000e8bf7bc0048074dec001603d9b0000208055e700072480360800883d72a208004080072702aca88026084a62f00008c802a0800eb1001a788028894df800480839b2d00049882ea06f8ec01605b4dcc001408010a51018948012151af800040802303134f10809e0821c95000194803a08000df2bb24080b40813e9b001428800225e1b40028080024b08002a500c0cd007808001cd007bcc8188155d6402b82f96bc016011f07c00560848180006149d640126359e30009c6a4908002e080052f563f4c808c080032b024964808e080398b0546d880d41f2460002208002ef2a23dc800c08003c7003b4c8030080a24300069c800c08002e3008b74808a01db6801a60312f4012408c581f0000248030086ae6b00012c80440810e6500074c802a063e9800041c01a001b60821b5f00009c82e28499f0002008000b5038170805a,
  0x8000b30d4900804e12311c00220800f0b011fa0801805ec500002080001108005c91785a5000a029fb800120800bb91349f4802a0802b3f01482080200800d790057208042081f921000284802e08001a308001d3027e410006080008b08000b30b070d00540800b0300186c8006c95b80008c223c88001e0959d31000014804008445a900026480300800b8911724c8008080ef63000244804608000ad051bd0801e08016f70b2854800c3041640024080012507c5cc8174080013308002cf09e6c5001e08421750000f0805404bd38001202609400260833ba10004d88046072ccc0036080003d0d086080921ec63400d60803d75023a3080060fce04001e0aa208006e1df45c016008018d9000f0c81fe0800e8f017eb081740800cb500c7f8803208001cd05daf480600800b2d00233c803a082a13f000390800c53239800020802d9d00118c803c08001a500a31c808a091438000aa0fd3404b002df3c0008023f6c000c,
  0x80258d00da40801e0800f0d305cac804a441610005e08012fd015dbc82360800e95001ac88064080ff7100048080060804e050089dc80906b616c00860800b151925d8845608a22bd00001c802a0f2638006408067510019808062080024b07676c809c47618c000c082da7b0001cc802808024c501da248026d85930002a2694f4004001b054007808017b9001344800602670000a40800c6d22b8088058075888000c08070390014d081622780f4007e0800be907e21080f808000ef01afc0801008000ad0232e08006086fd4f00008480ba0800abd002760802abb42bc00120b0ce8000e080dc4900319480180a8bb40042080061711c6f8801e081c8710000a4803c095599900002c854c080dc3f000dac80360837da50002e08076080106915375c803e202c58002222da54008605ace803c62a8134003467ad5400183cceac00420d32c0001e0cdcbc0002,
  0xc96870002c0802f11085658808240587c006e0804393002c18800c0800e5904a8a0801001e78000321b9eb4001c0801999001ca4804823b374004a0800647043fc080401a3940009c080070904ee888008101a6800b20801a23012b4c810e080108523dc7880e008183650001e885e2b59fdc00ca080151f03d7a0803856f7d0003408003d1007008802c080366100a8d0801c08001af00e598806c08006410754e0800208020a1000aac8016082920f00009080720a1274002a08002f501d26880720831b400c2626e900028080007f06f6008048088ef000620801ea10977548084080003508000670593bd013e19c4d8005208079f3000a8c800c0800a130156cc80126a5f18000c08003f10800517005c710008022f60005204d13c000c0800a6701dbbc802403078c00680a097c007c02fb8c0014085740d0000bc804208016070b492880400336180168080050b01fcc8818c,
  0x97c4cd000024802a038790000e08007ed320aa4807008023ad01200c80140826a9b000154803603c2e0002408005cf0a2008800c142780001c08003b30c9c4880962121cc00540afa34017a0809e2700228080f0cb1ea0022e0800649137f7c851e04e95800340804e9b0004e0804e21195c002003af24008e0998acd0000188008080100f00833880660801237006db480420802333000c5880302be448002e02a1140050257dac002808000c1019fbc801e0800edb01ce6080320802c77000694800a112bd8001a8caba4003042fc040046080107901459880061d16b4001e2d4680006c08001bb2c77f8802a08004699e41448018476d9c0006081e0d3000138815e0801f8500077c876608004bd427ef0800c01e3480032080178d000dfc800c107d7400343f57e4006808375ef0005a48016080004f080006509364901200801a17000dc8803808001af080064d009fe9007c,
  0x94c17c00780733d4000808012fd0ff5448042080016f080042501b48900220800b237446fc80ba08012230aad608024122988000c08004c71f32008066b9d15c002c04c3e4001601b210001e1df5ec002a0c3120008a98b05c000205cae800700800b93017178800e080e61500086c808208002c500889880cc080a5850014d081b808002ef023800808802f7f003a80880a3d000120803807733000220800301025cd4800e093c4ad00001080221a58b40012080009708002690a4ad9003c3c3cf0001459bf7800180804d6b005f18804c08012471095008002080021d02328480600f8efc0004174f0c0008508994003c0802ba500bb94800c112c6c001c080353300684c808408011830499ec83d4081b6cb00089c81f2035818002a08011fb006fd4819808003a1049cb4813e0540f801680811fcf004a688028104f88001e0800283005a0c8018b0d06c003c,
  0x8be8000242d6b48001e0f4d8c0060090467d000014802a083febf0000b880100800dc7004938808c08693a9000110819e08004a9035fbc82ec0801a6b0035ac81d4972c9c004a0d2560000c2cf97800762aecdc00240bf664004a1e368000e209aa7c02ca08015d702b3388020045fe8001c045f300012080010109a86c8054080091d004c7480120800359039240801a0800a310872a4800c025b34002a09e6e001060800757002ab48056080163321bd0881380800af105ac288174080130d09dc90800608005b307f6ac80a8080254b00079c8064224634000c93fa440036080009d03f1f8801a0ddeb4008a08005fb0035e0802a080081533960483b808014cb003ccc803e0809e33001f6081e4077fb8003c9ec2e0006e031a44002a066a30008e08cc9cb000054800c080574d0026f4806e0800d85002f20803c0d26c8000a1950fc009c,
  0xbf3ed1000004804605694000328624d4001e0198e000400a4fa000267e1774005e3d6518003c37092004a00800b03050ae080c4280000365eae8805661e2fc00360d6340001208000bf018bd480480809bb7005b4c81f20ddb48012066eab800842269a0004c08075b5007c988072080357101c8b4800208004cd081260801c080063d0047288012081348d000384802c08029a1042064807208004cf013198802e080041901545c800819748c004c080b9a10053f48018080027720b95c807e13132800740800047ab3fd080b808000a306bdc081d60444c4023a08003972f5f60819c08002dd055938819a165fbc0004080273502993480ba5f03e8008c5e8ee0005208001370b826c8030086cbf90000b4803008038ff0019a4802a0d987800780803b9b02a648800808603230001a880040800709007fe0801e0808be1001074803e138568000603d504004e,
  0x800bb91b40fc8024081564f0003bc80220251880060080148d054d98812620517c0198347ed4034208017ff01138880b40888fc900006080560858c15000104800c01e22c00482d681400040801ead0a6fbc800c2ffea400621b4e98003601fc1c003c080141b002adc8010080963b0002c4801a0803ec5005590811802c5800134259f880066677b3c000608098c900ba40808a08279d1000f2c808208012c1110b6880e00800851026678815a09f6cc00422b521000181c4400007208a5b6b0000cc803e0804ea1003320805a0bbc827000004801c1ee8a4008c08285c100095c821008c35c02c8080011b01ad0c804202eb1800320816f2d0005cc80427f5b800004b7622800022c692401240800a6329772c83141c62f4000a0489900020be4e90003a3fe4cc0018084309700009c801a0800779bce5f880b80800d8d003498800e,
  0x7c29ec00f0103c940046080006102ca00800e089187d00001c80728fdd00001c0801c3300f07880e4080002b832500823c080016f08001fd0f8cc900781aa478002a080097705f83c803c7ea87c00164fad60000e12daec000a035fd0008608009eb0074b4810e0b63d800460b2e0c00320803acd061a98806602af5c000a13bd08004e08000651165bc803c08065390004d4807e1122d800500805347000338849809cad8f00000881d20800059a5236480180f68dc000641e5d8002a080bc1d0052d4802a0800e713c74d080560800337ae22848048080121d003874800c08006170225d4803a116238007407316000460801c1306b7cc801862ad44007808566050001ec8008080013d0b08c4808e080a58b000c4880120803ffd01622480140c91e400521b7ba8009c0800e8700eb20802045e3e0004e7dda7c00c00802b9702353c81b67d55980162,
  0x227a3c00665968f8002c0db9a0009a057834002030f1340012080648500026880060a9e04000c08004cf004dbc800a42ba30002001a870007e0838340028085ec5500015c80f608014b7006df88006affe9c0032a75eb8033407710001c29476f40090080de4100042c80120445f80012091545700003c81ce08000c501f39881867ee994000208000ad296758801808004e111fc7880480803853038a68800c3b5130000608be04000a080067f021270808c0745e8008e9cc8f4000e26572000780816abd000130804e0366ac004e08410d1000118803c0804fdb007580802202ebfc0054080c25d00276c802c080553900a6c4807e8dcbc0000608466cd0004dc807e080017b080035501e0c9007208016250a810c800a0802239000e4080740806a0700818880461a47bc00a804085402b204b94800207d66a80036,
  0x80082700422882560f3ccc001e08059e90002a08050080007f024280807006666000a4080185502e7a88028945ca80084080003d08000bf046501008001a20000040803e2300c07880560ec24c04384e11a400d80f65440006080023b1085608018080658f000310805808001250b28c08006080120d00374480a20800013080013913f0b1001e080009d034b8480500800ae72ece44807c080025900c7d4804208019ab001e7880300bbfc8002a080234510fdc4815e08030fd02249880340800061067a4080020800305d81e94803a2a49f8001a080d34b00036480de08001850bd998809a38c0c4001e04bc18001e0806b410060e48018080976f009f84810808072fd00447c805c086dee50001e4805e087a38007a081cc3100015480640205bc03141ca1bc038a05fc0000d80e1910005e0812ec90000fc8042080101f01473080300802627001410800208143270001cc800c080139f0caa2c800a0800e6b012a80801e,
  0x51d6000ae0bc09c0078095b2400109b98bc009001f7dc00540800463006ad48104080187d01127c8004d2a95c00120800ddb2efd88801283baf4005a081f97b000de08020083ba170000a080160369cc0056080184d0015888010084d68004208012790d0aac803c37de4400fc0802ddf0028ec81fa3b7100011808005179a3890817408036cd008688802c080676f001f7082882d2480000a0802f4500051c80da160558004808253390001a8800c02c9b0004e023d8c022e08000df034738803a08003710049bc802a4df85000480803623003cc08012080035b04aed4804a93e578001e594f1c001c0bb554001208008db007530803eb5cf6400d20cc9b00376b579f400564beed800280803a31009618803649a07c0042062928001e0800a5725c89c80321a52f800e408002d70067108058080004708001512945a1002c,
  0x1cab8000e01a0d4000608002c5008e008024080e35100011880180849cdb0004588010080038f03bf88800229b70c002e0801093004f08801415d460005a06b12c002e069750003608534400500800e8f0025f4804c08007e100a2cc80387913b4004008000590461348126080531d023d908020080035902fd50849e0bed8c020a3102a0000a0800a8502aaec8014080098983afbc801e09ddaaf000008805a050354001c0801d631bc3cc80261501d0003401d0b80078080067f00649880240800f59021330809c02b1e800504e45c8004e028a6c010e0802cb3031a80815c08001af00efd8802235e32c0006066a08004e08020e302d90c800c20f9f4000c08003774104cc802a02a88800062e9a6400620864f570000f8804c7612b00036811614009008000df01563c80ce082a6ef000218814a33a06c01da0626800210,
  0x800a6f007ec0801408018d7007138806a08000e9080061f0248350008080972b00316c800c081869500159480b208002650800649007489001253567400180800cc700896480600883ec00300816b9500096c800e06bc78006c080033b0214d08630080033700ff10823a45539c001830a16c0034748524001208015370075c080780435900036190fa4000c21cad4009008000b304281c805a080293f08dcd8803608000ad02ef5c80b462f694001a0801bd1001570800c27abc80030094948000c0800115080019903f161000a947604003e09868bd000010802808116450013808026149dbc002231b810009c080392f008778800c08593f5000120802a0800f4d00642c80920809fdf000fc8803408079f700204080140800095039bd8805ad1af0401360811261005058864803cbb8004e05b3bc002c08008cb10c5f4802e080030502626880240818a750009f0801404ebf8007e080d3eb000f148202,
  0x80afbb000244815c08000c708001250acf3d0048b25a84017e6796080012080007f5bf89c801e056b08001eb3ff4c0008465bd4006408517150002f480e008023f3012c7484d40803cdf010264800608200950006a0800a01ebc401020806b11011688803204267c001c08013670010a480320802239002878800408000e308002691137010060295a4000668cd8c4002a200000bc666608012097a8b10000248002089f97700006880d2084395700007c801008013c300468c80182800003b58bacc0242f2ac4016a01b0b800c00801f9d00f008801008002a108a048801808087f700622880143710f0002837812000426beeb4003c08012bf0e946c806608186e500094880ce080393d035d1c800c080c0310073b48040080259d00216c8162028f2002e808000a308001af0f261100b608006fd0025fc80f60941d8008a2d1c4c00542b3bac001608001b1009630801e110334000608013ff0c4c9880e4,
  0x12a840044e019b2402b402d034003c0800f5b0c249480060828fb50000c88012da359c004c0e74d4001e08029ed0cc6c0801e01ef9c001814b6ec00780806caf018fe4806e0891bc10000688072080112717b544804ca2173400321011f8002e095694005a02f62800ba080aac5001284801409c2fc00160363f0000c080ed41000468802608057a9002204803c08052a50055e4804c028b9c0042091ab8000e019cb4001808001df01ce64807042ecdc00561a06800036082ba770004348712092610000e19025c0036082fd4f0005388094080058f0030c080200800a81028c00802a0820a01000a34800a08089ff0007c8801408002f904cd50800a86bb84001a080051531f7188022097e6a300000c8006081ddfb00007880120805c390021cc800608084f70002888024029d6000302eaa00014a08000973861e48056080020b05c0c080ba,
  0x8001a500b5f0800a01f14c0008080287500e71c801c0b6364001208016f7000f90800e0801c2707910c80e2085128100009080c008003a9015db08066081bb95000084805c080546100755c80360800dc712c520800608007db019394804266f0d000521f0a94009e0f27b001928f1acc006002a37c0006030080007c08001a500e3b8801e150bdc002a080b0e1000bb8800c0800b6f0d27e08030080711500168081ca0800e7549400c802809677400a408046c7000614837c080130700cfcc80180802a65005f94805008003b308003b9006fed00a6083cb330000c080e60a80f400820851115000030803235b5dc002802d0cc002c13fb94005e0800049b1af688008060068000a08018df03186c809e090221b0000588040080697100bad88038080b8210003588084026c50006408000290589f8c0c80801a6b00c0f8809a08009c700177c802408001f76a9d34805cc1cfcc001c08027b9000fb480e6,
  0x7e5edc005e0801d53002958803c080038f0163e08006081c80b0008ac800e083a85f0000e8804e08006f1064f5480280833b0f00060c808c080392f069d24809408020b1003d2c80a2081ea1f000e58818e04c84c009082b6f4005a29ff4802b2176da404b608003ad03a8b880160aa61c00424b3258000e0834b2300005c80340801e3d069abc800608009a90997c88036080616f001cec80242aa8b4002c080296f0009d4804c08398470000b48054080469d0038dc801e3be08000260808cf3001064803cc3367c004c08a77a300006c806e01d198001608025310006cc80180800e3b0027b4801e080014b08001af03f9f1003c0800a97185418801208013910ac524807801d88c0026559da801b608001a5029d1c8394082dc4f000abc80300ac70400600800049080016f09d075005408002c500858c801a0449c8007803e4c80016021f0c02dc3f5db4015208045050191908018081f11d000da08078,
  0x1984c002808d164500002480b00817c5700188c80a60802e7f09553882520800e752d9bf48270ccd62c00060800a1303c3d8805608028ed0d3504802a3940d8008408033f10322a080180802eb7080450802a0809e23000a64800c08bc6c0094ac3dac006208007db4743b8800c08002514006008040210d80001403ffc8006a080047f0925a4801208004cd0038a0800c0800071080048b0416b900e00804771012c5880369f751c0066080015d00ded0801e0800cb3007ea480160a8a3800028889140064cca1c400440267740028080f2db0021e4805c0802ea5001e7c831608008c37951e080aa028ae404de080e7670020d0806e29f48c003c76e3dc00120f7088005e5c307c0074080036d0156d48004087bac3000024803c0ff774005a0c2700003c18a0f800120803b810050648012141b40003218247c0024049a8c00420800d3f272450801e,
  0x8006850501a480300c5a0a500000482b8080732b004a8c81900a39a1300000c80cc0800f310092ac81141aaf0c00a8728dfc020611120001200807ba10070c08052c0399c002c083c80300005c805e08008210b7a08801a0803055046d4480c42f0d3c004e080249b000d508032080044f57346c801008006fd118614801a08007eb0042b8801c080f400042756024002608096a100089080c4080329f027798800eccbdc4000a063af8008a080076113d5bc803e08006a10153c880120800b7b2087e4805808005d100381c82660e276801240e9640012615aac400b0063e7400301f2814026e0802a8b04081880cec4697c00e80804f190003cc80080d22bc002a0800955444ab8800c080009501acb080220800c25014ea4802c04da7c002a080d2a7002900800a9103a4000e0805683004990802a4d227c00e80807c490029dc804208a2083000018803608126050003548344,
  0x1bf7ec031e9e47980066080022d0800305007c75000808001a303f70480a209388ad0000288028adeff8000e0fc9ac000a0289f8000e03afe4002a08000e5181a788030080eee1000178802a1ca534009608027770bd038800a043a1c005a08000a303bc40808c0806b9f000988804008006fb02f1d88032082107300025c803a031b900006080493d008b2c805a08003470075f0802c08138eb00348880d00808c6f001f68814c080033509d480809c431378022608084af0142148078cbced400200802851010dec806408019fd010c5c81400803c2906322c828e08009fd13e2f8818633e414007e080283d0df2a080160810903000d4480240800ad903c11480180fa14c002a0669a800300801d7104ad18801e02694c002a028b480036082e8770001bc801a0800cb500b78880121276b400be081b1ff00058880aa0800db7003154801e0800761001fd8801626580c00260806f9d01e6d08012,
  0x3ffb70006008001cf00c030802c028228009c08000650652c080220817ea90001148008740014001c080254f00120c80440801d6301874c80063efea0004247082400483891ec003c0bbc64006a0621c004aa61512c003e080015b0317b08078082725700010080245742e80052d840bc00241ca81400060561c0003c020da8004a081919b000434802a08040f9014320805e5d8e2c010808011810219fc808ca30a540006082a91f000250801e080727f0029b4805a94b9800076576eac0044080ed9500010480180a1b5400060800ffb001a90801c482658003208002cf016b7c80a00804b250008c4805008d44df00001c800c1bec84002a08063d90221f880949a4ac0000e11c0b40090080132d004d2c81120800095073f20803802ef7001c601fecc008c037bdc003c08013f93125bc80420802c23000610808e,
  0x803d3301427880180892b8002a0800cfb092aa4800a2f1930001e0800bb900c1d48036080015109a2a8800699d11c006608000bf080010f0268b1003008005f35abe5080b40806dc100d098812c08001c1009ab082e47b6d58016c0801d7d13e090802c08003e501caf8809a0822cdf00042c8002080025900cc8080288f673000089c48a000420ba353500000480400808d9100a1c4808a0800ceb0414d883f00838573000288800e0800f310067c480060800295088700803681f73c002e1e6a98003e0930897000014804808001e700a73c8006024920000a7a687400320800265009d1880041435e0003c080061705fb98807a025514001cbf3e8c009e0850c0008a0dd4bc046c04f0ec0144080458f000da4802c0394b4005e052f98000c08101bf001020805608013ff10133c80182d585400120802627065aa0803408b51800181700b80042c2df54023a,
  0x93f2b400220702c000cc08003d105c3e880e4225420002a0800af3002ab480784e6834001a17e1a805ce08003fb0373748062020b580006064b140006081fb6d0001d0800603f46c0070081006f000f9c8042080012501b18080208faac0000c9608c8001e081604f000724814a083962b000548810c0ecf4000020800c070293a4801c08003f100396c80960803bd100bdd8806608037d5001fd480420801eef00415880185fc898000c2ffdc000920b840c0058083b3f500024c8098080dd6f0005b4802808c5140080080594d0002b482f408240010007dc81c608010c908ede88018424b4800020800dfd0f19cc803c094e7c002e08002412116508068080013342e920812a145fec006c30915c00540803c5300255c80260801bef004a8080125887ac02e20801069037738804c080f17b005100801a22ea34001208009e3013798802207a5d4003e,
  0x87a7e300018c802a257358000c0821f7d001200804e3ddd6c001208017cb0efdc0801e080011508c70c801a0823743000070805808001d3080035b01b2a101fa28975c012c3a4e24002e08032150066d8801eb36afc00300803fe90024b4808408005930030248008080052f0065ec802e08213850000a880183b11080066080230b0058448330081260d000744807ab3f1e8001cd32de0002a1880c4004208071e1011f2880b607aa94000a27a0380084080328d00b88080240802af1051678806808193ff0016d8809c0e023000720800139340da4802808001330aa5bc801408097430021748006080004f080015d0f969900100800a6300bc58808c08003f51e25f080b80800f4d02ffa0815808000a3059950816e2d324401da8bd560001608012af0283bc8026080023301e8788034d3c5000014038228004608005cb88166481760802f810107e080be99525c003c238d1c003e01bcb00036,
  0x80016702b0ac80905f5a44001c08005b30768b480122c73d8007201e87c006e237338006a0800b2302ca2481b80800e2f302294849c08034af07f404801802e10400304cdc340026b97df0005215894c006c080044500d584802608001b106e738807e082e3a300088c805801c2e4013e080008356ec80806c376de8002c080030100df90803a0b98d40002080aeb900ab08801e080576d000a84806c0450ec000407497c006232487800dc08031ed00c9c08008080036d00a690803007b0d000a6083ec89000054801a071a700036087adbf00009480040f671404f808014a10031ec803e162e3000160810f510000e4800e60fb98003c08004430195d0808e08070c30093e48080051d9400de08003f1051bf880de08242e900013c80523e2188006e0800c1103700c8162199a18004808080a5000ed88078080195114c0f8800c5285c0006a,
  0x8c993d00006080569521b4003608023290760888460058ab8050c2e8530003a05bcbc000c04c7940014022084001c607344000608009a91814b8800c080004904ea2080663345fc00382826f4000c0800f4f001b44806601cb800042297d6c004029db7c002639dc30002808000ef014820806e08ba9c0036261208000a08000355170a4800e02b0b8004c080017f20ead080f608001df878afc833676bac800268a31940048088afb300001c806c0804e05001edc8004080c133001b3c802608040db016c30802a04d87c0040039a74017c080089b00334483ae080c3cb000a7880128101e4001808001b708003df026fbd006608007db55af9880642835600018080004f080047f0444f100360c9744000208a902d0000408022319d1c00320804ed1000548805401c8100010081336900015080d2081d7bf0008dc800221081800d2,
  0x310b30001ac3106c001e084de75000040803c083599b0000e880d6083e84f00044480120800dab0153d880481f3cf8003e08001cf014b3480c408000ef08003ad0457a5005a080010708002390c72910008024460001e08145c900186480844b673400ae03928001da0805a77007624804008022a3001224800608000e508004a9030241003e080ec51000d84803c72f13c000a06aba8008008005db00b66880400802c390b6e98801e080199300b0348038080055d099ecc84d40804681016894805e7bfa38003c080017b015ab0805a0800119080025104c52500420cc3480012139efc00300accec001e069708001e08047cb00837c80329a59e80022080510b001fbc8008080597b0006ac802e0d7658000202865400220810d27002a60802c30e2780010454d8800aa0805a17022624806002b8a4000a4fb000008a08016390043a4810e4332f00002690adc000417250c0012,
  0x800335006c0080201f3c4001260fde8c0024a5a49c0034080014b00af5c80243091a4001808001a504c584809208000df08000f1055089007c080c773000150801a08013450087ac80220c3be8002458aaf0000608023630032c480088f74cc011808233270004a480560879feb00003883ba028414000c08188ab000e54808808058ff001734801208004b17668d880ce5c62c4004e083b84b00008081201a2ac000c60b329c00340800ddb0166d4806c0801c810034ec819434ae9c0028080012502250c8026081060100113080be0800151080016700bbbd0012081eab1000090808c685c580016080035f00cb3480441fcc9c00100829299000174800e082c4950009c8800a26457c006607b138003e027874002e5753d0001a04d174003aa550e800389e730802e608043e70032dc80360801da719fe0083ba08007e1018624802c68c8f4002a092fbed0000208058,
  0x2b516000ac3ffee8015c08000a7080037704623103fc0801e8f05f118802c0800125252580805a9ec8cc00dc3316a4001a525260000c047ea8002a08008bd0af1b4804c080078d00c594802c082b01f00037c8024080003b0ea2a4808e12dce0006636f24c00ae08055f3000408800e08016b5048e9c80120801c9900395880180802b990021c8802e08033ad038f04808008008510f7c6c801e0801387000e9080067e799c00720801aff003800800408ae743000048800810c9a800300200480018032df80006a689bc000608004b10110c080d8083bbcf000190805a080184d05c134808e081a7fd000240800608016a90039248050082d2f50001dc80060800ef900170880400c25f8012876cd180064086719300003080b008029ed001630808a08050c9000434804808082bd00d124802a0800c7702a1588064080114701f410801a10245400ca083307d00007882100800c6d002568805a09330c005a,
  0x57723c00380802275021fd4801e080051b35b088802a081012700048480660800191080076d00a649000a08002f90800509005acd005659acb800820845b6300003c805c0819cff000ea4802e0818bdd000ab080c008005c9575c1080360a0722d00000c8170080026b0596bc801c7fa10c002c026194015c08005bf0140cc80d2080e6e9000ff8800a0800065974ff480380800d21004dcc8034080625f020f1c804a080290305429882ca1a151402160803871053bb8808e080f7550002f4801e080124105ebc0801a07993c0028083dbcd00030c80300215f4007e1e7e6000380205d0000aa47dec0090080087100348c807208d4680036080a5c500bae4801a0802861020138801827c098001008014d50d6cc881088da188015c263d6000c0080485b0106e08044027d580052083c940020965e7c006005d14c005a0dd2c0001e3622340066022558006a07ce240002,
  0x129c58007c08000b3159fc081b6168b7c000808002951e37c480042ee36c00260802bbd029b30800c080141b004a48804e080589700745480940808cc50027b480064e9c4800300801d3f045918800c080a94300021080540800a931e2ec8805c080015d060e508106208b6c00b603d20803a6080465d04401c813a080176301370881680802033002638801008080cb0015a8801e111b04000c080017f02817c80449fd304003608005e7010dc08048080118100ed5080782bc240002408008050dd6a880340801bd1006f30802a080056500386480ce0e16e0016c099fa800422b938c001e20000057e190880f00841ac100007883aa08a01c005a0804c9300cce080664b0f6400540800dbd15436480e209f67800300801f4b001f3881a408000e908002830627c1018801e550001c0bf988001e085197700027c810403b9240040080085100aaf4807e44140800365b24d4000c,
  0x8005b3006120817001cac0000a08007ed02ccf48012028c98001a04c27400ba08d0e0007008001393f3c0080ba080f44b0026f4800e08006a30066b0804808013d5260360802e0800e7500bd9c800e08082b10001d88024080029308003df0083e1001e15127400e8306c240084080393d006abc8150080295d02eaf480802784dc00183b8b1c073009dcc4100000c8012080018d01ba0880540800b93002010803208005fb0659a48006081216d0006e080181d0ef000c408004bd149088809e3d1cbc00220800dc747d6a8801e08037f700231c8014265e7c001203cbe0001614c7fc000c0800c9101eabc804e08005d11476008056382d440016080049d075dc8802a08145cf00348c80200801499002054802408002690111348064a97694000c1cb1a4003e07a4b0000a4fb2f4024c08000430e2a9480f208412310001a081fe44d14c0198080917b00dab48064080010f0183fc801a,
  0x1aa8400183c6f3c000e18f440002e08003a1005ff48056058528011205129406a404eefc000c08c2aaf000064807820ef04001e89fc380030058b68001e080a5df00028480100f5844001e080041b0074708030080177b017a30805a0d1c34005c089c5f300005c806408062fb0009e4803c080470f001d04807408002b302f0e4809004cad4003c21ce140006044318000c0800d2123bc608016025254004e080a1a5000678818c06150001821d4274001c08004bd00788480263ca5c8032ec9d41c0018080021d00fd2c80d80801073001d7c801a6996c8008289ea7c000c08002bd00849c80a81747ec00020b6f12b000008801c080326303eee0804a08020b900b0fc809009d608900001c803608393bf00004080582b89f0000839d58000060807c0700505c80420800a8b02fad08064080003d0800151115789014408170770001208300,
  0x814b850009a88018117228000c080141b0fa3b080ce08010f30048bc80661a0c78000c16b010001cce8b1800fc08032ad044b8081280c2e7000be081723d0005648044080028d02c404802a08004ff014ac88076081ccc7001aac80ec08cb44700001c801c080e1c1005994800208049d30006f8800403c45000380802cad004160800a08008510b0d84803830f3f40034561dec0008080014b084a948040080201b00b03480d805643c01e86ae524001608107b7002d78815e08024a100097485da05e3c8003e55fb040016087dee50000608110bfa500000a08012730025148006080015b1a2f20800807f2d00018529ca0001e3225a400660800f5b00491880100800e9504c428800208ec4a30000348016082cc8001e080460902b614803c0801835210dd48044380084003aa8946800b610c63c01ea08000a3069a6880260803b2101276480180253940028,
  0xc3e18c005a080060d094cf0801208000bf01b71c8022134418001a082258b0000d4804808006850433dc802a100004f2f15f08028082d4130009c0804e0545c400c070f89c002a080004908001cf1b2071003c08015bb00a9088024080032b53e1708126080040901a03481820224c003e204119c00080802f81006b84800a0816bb9000c18808c08020c301e040804608151c005008033eb000fbc8006191d9800049789000008080a0fd00019080b208014e7009d1480ae08002690800859005e5100568acddc000a08a9f0001e05c9640002b4c8f000044c52b8002617d50c008801efe4020c080ac4500244480520815bff000150804246d7b4008608003590ab98080542aae98001808001eb763f48815a028ecc00ce0800d2d0011d8833a08014d503a3a480bc262c6400464b46e00002078f64008225ec48001408000c7356dd0800401e6480018,
  0x2f358002008000c502c858801c080729b0132c080fc0224e80134081c08b0003a0844e080074502c9ac8398080015d01534c802208005d509fa50809051f4b00018080058f009780800c080092517f0b88014d40d400004093708002a143124000e08171df00083880300801223361238801680dce400620cdec8001608017ff02364c801408033fd007c6c805a080b8930001f08060080019918fa10801c0d96c8001808018eb002a488024029700000c0d144800b6650ca40094080052fdadb9480a80800259037d4c800608000ad08002b303e6b9002624c4ac0060080bd59000d9c83220c1cc80428096d78008808000533aad18804e241584000203c93800120800d7900313c80540800e216351c480a83ede24001e0801241004790800429008800385eaa880090080d32b003518800a047154001a080010d332cf08058100001360dd40802c06c6680012,
  0x1386d800240bee0000087846700006083a4a7000194803408014710049d480021496f80010089eaa90000488018080001111f65880a8404e08000e08000e308000f11091750004080406100036c807a096640001808004a3008d708018082fc7d0002e08078080ce510007708060565670004cb68668000c0dec00005005c3e0001e07e40c01fc08005c901c3a4802608038b7030820800694a5240040080003b100003d0cacd500180aaaccf00000c806c0679bc00980bea68500000482047560f4056408006470135bc802a423b78007208266f90000bc801c089afc00241d4d8c00240361ec00062b05c0002a0804c93001134801a0ca588000c019960001c0802f830037f8802c060bf00034070c08001208009d908b2b4802a04329000d803a980002a080bf71000e34803208001f701cfb8804c08035bd01b6308032625984000a,
  0x4dc2b40040080205f00080482ee0812a2d001218800c02bd4000020b1794006408030590117b48084080edc50001148090080325d0221f48048449bd400140c3e74008489a17c002425e9f400240279f4000a13d0280014041d40007e1c7924006c987c8c076c08016d902a71480360800233009318803808016451aa71880420d6a3c008811abac000c03db54001a17ba98005408015f7002d708058055c80000c08374950000a8806e2092e4001008002f504a37c801e08006ad00d290804203ff9c005609290000047e4458000833d7980048080b1a90057b8803a4d193c007a27775000360e1c5c0004080042505483480120807e67001428801408004a90324b080340800a1309178880420825fa50006b48024080228500255c80c80919f9b00001c813e0803659002f90868808002691cd0a08056047fa40076,
  0x8001150296a081200802a8b0007e080440802737044548802206ef34001a0800061b636e0c0c618ec84002a085c00002a0800c8900baac80b213c068003c222810003209dd3c003002e4d400c01e81ec005a0800eef03f868808a2c03d400ea01b43000ba08183070002fc801608010c1002c10802013f6d0010e02dc5c0034080a7d70019bc802408000b50da034802008007db019114801c0824dc30001a48140080017b08003f100cddd016c08d9fc00080802fc30090d4804c08008bd4069d4805c04011400e4027adc005407a99c003a080fd310000f0803e1a951c00060801d690007d880460e15ac0014080086903db04807808002ab042a6c8034479b2c003c08001cd01ae14800e0800f950d19f8803a08072d70017dc801e0bc238003005ff2800266ea6bc000ac08f58000e094450300002c80be8b4d00044c08026b30047f8811a,
  0x29589000247eb298003c080101f043d70800e102ecc00340800a57184b24805c080289f04d0cc80f608005ab0738888004080006b0d7b80801ec48f540030083bb9d00030c807808074b1007ddc804807c91400061196e80056100002b9de10480640408b40042080009d039c6080480803bff016110809c22a5c802c60805c77016624800c0819c5500123480908ede0400360800c6105ae4880045638e000da0800b574b26fc800402688c00420804b3100a6e0810e08142b50025bc81ca036d90007008000fb039210810408002390077d88184080013d0256808056152bcc002845a404001a0d1ab000160861b85000204803008f8bbd00003c807208000e301eae080ba42ce1c00fe0804483001d90800a0804eb50004d4801a08005bf4c30d8800c080017f5dc17080a010cef0031251867c00140811087002054802402b8940076080163d001050820a0805c0b000414810e,
  0x804807040f3c80183fd8ac000608006a11a87f08004080028d080037300622900240800013474c00803886a29000964351ac002808068ed0061448014028ba4000a0800a390878e88054435a50008c080019901fbb88042081c9d30000dc814a080055d011300860ccbaf68014202871c00442d8ac4008208001dfa031b8806638f6940072087588000802dc98000a650c94003e4501880040186c48000e08099d700070c8010040a1c00060e7840001e0805cbf00086480c208010bb029000801097cce0003c0ec5380080071948005808001750757388008080b66300164880480800f470f9808803a053db40066080819b0029b880fe08001eb04573484b0836374033c08099e500ba9480c01d797400224e3fc00020080032b228800803008002f900e020801608023590030fc80480801faf002a2480126f2ac000a219be4c0006,
  0x783478009608002f5096874806a080008908001bb103b190150080417b00eda881ce080588d00dc44802a02335800320800185018bcc80180b3f140018d40adc003005f474007203f4f00036080a4570071bc805208027d101d880808c12f09800a80800c8900876880f479c8f0005008017e90121f0805220d4440030080cae50055d4801a080004708001a30450b9034e080229f0017b4801e080399b005380801002d1e0001208001eb00c9e4806e09a60b10000208046080020908004c700a68d00200990f3900001480780800a1f04aaec807008001010725f480149ecb3c017409f6bc03460482e8002a16bdd4005a02d4e000540804bdd01df28805608005110147ec800608058c7006a4080365ea29400104e0264016208162550001b081be04df6c005808092c3005c0480ce1287280046a147a40012a9b2b80030080118338e668804a080642101b484802e1614a8000e,
  0x60dd5800361f8f84000808077e100e2fc806c0a43bc00220804283044a00800808034c901d2d0803008006850027b0800a080094309e91c8078084219100003c8012080035f008a788042080011508001af022f8d008c01ed3c009c08007cf043fe4800c080055111c9ec805a0b94280046045e1c00b60e5f90001e028a54002408044bd000d0c806608022ed02ac8080522a492c01c2a22838006e084464100032c80120806c7d009ae88042be5a9c00060800d8100653880240800191597b80801827e290005a080509f0072348040080348b004c148068086447500014c80420801843000cc8805408e6a000060800dc9001c6480a0c6e07c00b60824709000cf8821c08056ff0131f080de080152503466c80dc080094d00957c80660800445003810804a080096b0ecc9c8004080074bc1d124804e1404d8000808081bb000db8808e0800607080065300641501ec0990b400c6080070900e8088078080f8dd0014288008,
  0xb9c26c002808236ad00036c801e080676f0013808014b7c548002a4628e400104b7e540048080013306b124800608010af0178988024080008b0c8d0080ce08012b3006554801860466c02b608c8f8002c114c5000a2080259d0259c481bc08017c000c080477d02b53480700d09a4002608004eb45ec5080040800aa9005508801e080b2b7000c5480b40804223028fa48026147ba8000c479920001e020aec00060800e8f001f1880181c8968003a08005ad0029dc80a2034f50001e4407e4000608057e5000e88803c0bb350006608020330223a4808a08231a3000c30802c027cc80010ca0c38002a0812c7100033c82960db388029808219eb001548820a0245f40174080045da8f5f480020f1b6801507f479800041122c0006208003711187ec8052080191b05b968800e9ca8dc00361d101000060802e0d0697f48016,
  0x80082908781c8138080041906b874804e88dfd00048028b60000e0804b0b000e84803c080c7f90048ec806602c7400054d695b8002201c164000e14b528000c08001b712f22080e20cc114000c0802a2500636c822e080548f000f7884620807beb0019448080080946900193c800c0a1ccc0042071798006408003c79750c0800204ad1c003a029bc8003828c1a8001232969c0006085565b00027881ec0800f4f4221108004871728001a0804d9502cd94806670cef8000a08006659a0af48024080060d005bbc802c0800a672b85fc80100800a6101d244800e37dd3800dcab6960007e08169d3000174801e04def800b4093480003c0cd09800b60800185873d04808e06558000120803b7100722480087b6674004631e540001a08008a501d0cc80a80804c3300296c805a50edc8006408001f70a824081e609bb8c0374,
  0x20b6ec02d202dc10003a667efc015e0800095080016f3a3ae10052086dfc00201b5cb4000a04a658000e080f48b003364801608000b308000bf115261005a744a1401b81fdf9c0136097d1000f01441500014080005307041880ca74c1fc010403eeac00584ee79c006601c05000200803aa5001690803c61368800180669c800481a29580016ac7ff4002a1089a80014080021d00c290818a08006ad07a004814008001e709f50c800c54e9e4003c080729b000a64809008039bf0025348028d4d39c00380801c4f02a4f4807c07f89c00ec08001991583bc837e02240000d80801471013ab0800c080030503acd8803ad33bb400361894c8003c01d9a000f0080051708130080080802231007d90800c0803d0d01590880940800b15011d908012827db400bc080017b3d5604801608265fd00007880f020b4580066,
  0x800427008414809c0855b470001dc801e0d3d3001b4080051500df9884a408008330412e080380800277007c7080040812ca3003738805c3c0730003c08132830002f8801c085ec00056080acbd000c2c8028080010d07752c800608008594896a880b60801a2d03d78c801c08025190029f4802a4098c0001e0800c6102c154801a491e30018008007c900f8908160080cd00044080021d3c44f8803408092030004e0803618381c000e149548004e074be400cc0800ef90166948252617540045a080010d03fd8c80120800de7004e48800c0848af7000150805606f434000c080ca01000c94802808b6d790000b4800e0800f2501256080c408038ff000528802c08000590800515031541000a08006f101c1f4801208004810069a88044993400001e7f0f94003408001c141a87c802608011a5000d70800ab2faac004e08008f9b3cfa08072080833f00ccb48006cc47d00078163980000c08003710055c8805a,
  0xa540f001720803dab00062480d20a2c18002a080058f00936c8032b62b50001208018c1121d8c8006080036d7b9c408010080035f00cc60805c08050c900071880462f9574007a0883c5f000088805407dbc0000c080032b01a518818608051a30049848066c3f070001601b6e4007e08000bf6bec98800e080265900118c802208000df08004e103ed19000e027044004e2a4090002208098a7000ffc8024080008306596480260804111000b48800a049644007a08005e77b25f080de0800397007f5481420802719005670835008001a3045cd080c091f75000120bf44a5000004801c081b98300012c8008080e0f3004004802809a731100000c811a080e8a50005a0801e080060d04a8bc80180699e4001e08011f500bb6880860bf4e53000004826e0ca1700054071508001a85717c00160801bbf004068800614718c001811be24006e1e7bd0001008005cb11d510807408034a50773788072,
  0x1064b000d0cd0ef000080bbe400040080e537000840801219a52c00027981a800b208047dd046284807e08238330000a880360802d1d000e0480b66c1ea00004080184901dc5880500805ba3003a58808408819d100005084c20f9cbc0010320a8400547a706c000c08004c7011c4c80c6080e351001bc0802a08016d9002cc480320800b290014c8802a2430d400280800679010494801e08000fb0800805013669003e080144d000cac807c081be1100069c829a0c840000320800ed5004d2c80400802f6f00135c800208033cb003548801e404d2c008e082dc9b0006c0803008000673b60a0801e30573c000e080385706c218801c0805d0b027f308372083357b000054802608005ab08756080582ff67000123256d401a00801915000de480c4921fe400a804d16c002008203e70001548072081ac5f0013f0801804dea0000c08000f13c49e8801e3188140096235d200198,
  0x80340f07246880720800239019c14813a0366e000be0800eed046e0c8074024ab4002408073c90071448042046af0007c0800a990eb338803008005cbbd6588804808001b1013758809e178e7c0058080011912a7dc80180804133000f9c80aed5c39000380800d3d03cd60803a2283e4013e0805615002df0806e08baba5000014808a17dac0048a08036230007bc80660df9e00044080a43b000938800408013eb0317d0806e24d784001e46a8d800100800577011b98803608101ab000234801a03bf38003a1aff940018080fe93000b4c8056080a9eb000d588180083be8002a080d2e300041c810e08074b10071688112085612500006c80180c857401b88fd0740058081082f00074480621b5c80000408002f9022e78803e089f59b0000bc800a1298e8003c08766c30000308260085976500025081d2081d32700015c803813f4b4001c0815fcb00057c80326f55000048,
  0x80008b021a2081b66a4304019e080015b079008800802f96800282460a8002a0800607003f3c808a080103d00339080205889b0012a4333d402240801d210027f482e04dcd24007861e5dc001e0800b99012078804208015bb1287fc802002c444000c0802da10a06b4801208384a1000058807e0801f1b0bd8cc802a08048310004d880480803745006668802808159010004c88062b8a4d4002808005c900fa14806e080456103261880d00745f8014a08249b3000eac803e107db800b883b57800e6080017f0ba28c8022655c68005a0800823002ed48042080006b0288608204c0ae180002081b99b00055c80840802e5b030c348040080035905e9a4800c0800101029f7c802cac624c005e0803a5b00042080d40800a3d037e88819008002e3009d08800808ac8f1000038807e0800713012c748018080082900e7dc8222080302305cbb8800408000290f657080720b871c0098080018d039ebc8082,
  0xdfe0c003208062ad004148806c019c1000420800f071fea84800c049c6400a00803c97004fec823a0808a4f004920802c080b62900137880180801127004eb88072080258d0254fc802a6046a00028063db0029c1e66c8003c08016970040a081002175600020a4bfa000300d8c40000a08030df02130c805c62d644002a0800293189ce0811a079c2400ba08005d500d40882100832a670000f8802808018b9004398801e084fce100033c802a7c24c800fc0858315000300800c08000b3d1b1e8801a0e8f6c00760802737006a988098b8058800be08023d5040fec80f023634c024e866960017e080045501edec8014186874003c080025f5d65b48010031adc00480822a2f000ce480020810ca300239080a026b3b0001236809400360804fb702e98080c804cf30003087fb500006ca3ad400040801273001f5c80380800aab0030ec8016,
  0x37a474000a2c107801380800653018bb8802a0800f4f0977dc801e95eb18001a081b61900008c801ec9ab08000c0f4f90007e064d2c00480829101000064809408027730009b480320806cf5000218802a08000e97aa4cc803413f3ec00ba047f580188030db8014a0cf65c010e0801367012278806c08f521f000010800608160970024d48006021458000a080006708000c14441d5002a0eed10000c0b80c80078080044500d0c8804e052c5c004208003d1ae70f8800e4557c400660800199080020900b24101f21c4e3400580803b89003ad4801808009590075cc80120801eef1843c8802a08fcd57000024800e0800c2501275880160805f110095c480303c47ac007808087b3005ff4817408033a3008d54825a0854095000110801c0803c0d02b278823a0805527008afc800c08908b900005480663f21c0001a0722cc005edba110004e0800b47261f3c806e0802f6f004bf88016,
  0x8034f100b5c8803e080041900eeac80040cd74c00787ebe8c003008009fd01c6d4800616d268001808c98b7000018808a0803f5901cb24800208012b54441108016080029322b8f480a44b575c011a57dd98030a080392f00f57c805408021e900fabc80600800fa10044dc804876a8a400020800d8d3e4f088058080009509ee08811001c85800ee18c3240020080de8300075480a6085daab00006080d4887bd800ea04749400cc9c6844000a086fe750000a8800c0800e2f5092e0804e25e444001808005fb03f6fc804447237c0106080716900048080c80ceb10037026e4d0005c12375802742fdcf0002a080023900633c8056054010005e036474006c72972c005608000ef6746908010080022d080024b07d9d1001e5d345c005453cea40002059a38005208003f100612c8032080ec0b00536081fc08017ff1f9fc8800e08021e5000e0c8060,
  0x80096b649968801a2504cc00043641940086410f8000040882d830000d8805c080832100034080240800e7d02e0b8804008dd5d9000018800e07ae6c007012c0b400660455700060998190000c08001df831378800c08000f10273c08014bcfff80046081ab9f00041485ba1cdcf8002e0344dc0018d55484030284c248016e0829825000284800603bba0003408003b902491880120800eb700a08c80300800dc7008eec80200e42b4000a082e60001e1ce8dc0050057094000403cf840006080004304fdd080260800c610a60c480340800aab01d5ec80020800c9132f9f8801202aa9400460804783001158802a0b5efc015208015671957d080a008032a7004a1081b206677c004c080a42100074480aa0817fa500028081d46af7f800ba080033b01b7b481de08051a30008b8814008323ff0003f880de0800a9935afbc8042255ff80058,
  0x13f5a8003c084672f00006080201fbee00046080263f002b5c83600801aad000cb480320866faf0000708036080934300084483900801345328a848066041b78002a0800971001c3c804008012b3000edc802a08005ad01a4f080120370440036080136709d56080060a643400b0588904003608002ef02a278806a088d33b00009c801212a3500002050f0c005808018c1006e04801e08001912bef6080620804de1001b1c8048083a14004201d008006408007cd00318080140800517033f9880040800067077850801202dce4005a09c4c8000208028210367e4800c08034c900a79c802e080c11900690080022e36f4003a08b218013e520074014c0823bf10000dc819209b3ffd000010842c08252df0002f880ea70bb6c000a07ec300042080a91b00038480120801e4d056ad8802a080d95100495c803c0804f4900030c8020572d7c000a044928001a080290500209c80a6,
  0x8118e5001528813208aef59000064801c08116950001d481fa5e3dd800460806c8f000c8480920266d800a00f0bb8009e08001eb00e4ec816c090c3c00f0080005906173482d22f47d0004c854418004e0800097080064103042d000e1099c000d8105d30000a0801727002d0c80a2066af8000c080575f000360802608001d302b3cc80a0080085901728c80080807d8f003d94801008017a50ff954800e0840fed000058802e0804b250004d4806c268d940066a680780032064bdc02e2094f6000e808004bd00f150801a276a3c003a0806f8300037880240256e00068080afbb000590828208001a3080052f00c63500fa0805d79025878802c08011ab00454080cc080c49d001b2880d80a8fa8f000008801801b488000408006790147c0801e08003c7d5c144806c078474005007781c00b850befc001e081d63f0002a080ce14cbac004647182800120565bc001e,
  0x69ad4c000208034d3005428807e0809b35001004800a8bd238001803ebc8008c0800d213125c0805a5f206400dc1626fc002c13132c00160809bcb00c990803e08011d100362c80580806ee3015504801808036f700051c800e0dbf98001805d988003c08b4500048080155f020960806002b5200040080366b023e20800e04c9f401740809d5b00026c866008026cb0a7c3c8076080031d666390800e08009890c5804809608003d16a7488800a065c0400144a9b6c003a09ee9800500800dd302dd7880580800335058188812e08326050003bc8084080013da2884c806a080e39f007530802008002c5005ed0801608017b9001704801808068e100582c80180a5115f00000c804e0281b8001208001a508005db00e215000c08021d701d2a4800e0810a2d0012b0804c1a3178000c7ec3c0003245e4ec001039c264006e08c1db100002080220893c4000c0800c7700b4cc806e,
  0x1b25d800b20395c400e008029030406348052080aac90026a08024080020b41f98880bc080d36900016080e203f39c00d20801d3f008fb880146c19100024080003d08002e7109b6900d202ad3c006c084b33b0000ac8004080029327e2ec800601d9b80036848ebc005c032bb4039c9a4f74031c08bc32f00006c80f62e5a68006e08006bb0038cc801e9e2be00052088f72b000024805606b6b000100cc0f00092080c59b0084448022080045501e9788030c71f58003c77f9d0002a080010fc68064805a08005ad011ce8806c2a83d000241f5228002008016c3025aa8801801c378002e0eed0400260f0110002a08000b52c63d4801808084ef0004fc80060804807000fa0803a0807381011e7480680800de7158c3c822c066f0c021203cc20048a08001990800377013ca500a408093110002b480220800c6d039780800cc5bbd8000c0801f39047790805a,
  0x1af24003008045ef000994800c080479900c58c802e08001f735d1f8802008012bf0034e8801c083e46b0002d080180800269080051b009841001a4d8ce400840801915085b5c80a008052c30028ec80b63911080046074214005608ab60003a0800e5712567c8390080280d00549c80a835f454019e080181307f68082760800e27006c24802002bcc4006c0805e270241c48030040e5c000c08002e31d03fc806003b1bc00060d6388001c0df80000140805dad000748802a01df3c0040080189b00627c800e080122b02ecd880100f6fd800180813ccd003948806008004ff0800529002e99005408005cf013c50809ecb807c004e0800329785a688078081c4a70000b880cc082b0e5000070809c080c3170024e88066080348b0088048142103008018808083ed000c68803008015290057c880663ca04c00400800be1006bc480c0089d45f0000b4806c66390c004246449000aa71d97c00ba,
  0x80006d080010f2cc9b5000c3cf38c002a08005572669b0803c0a7338004c080092329dba0812208234b3000f64802a08021e50231088078080041b0108e880e40d4ad0011a30029c0246080258d011330800a180000d9b4c0c80067f5b70001803ba0000c20800e350419bc801e080014b1a744080240477f8001c0800371c915c0814608265810003c4814a081cc7b0015a080280803c5b015c90802408041f3000d08803c080b7470003f080d8080009508001510d6ce100368c4e4c0024081aadf00021c80fc08870c100002480380804fa5000fac818049dc8c00340801f1b000e1c803808259f100008c8072080115f00fb98800408000b309480080b608006f1004f9c8058a5fad402de43fe5803b4202240001c0800bb7003ac88024080154908a3c0801a24052c000a080008b026c28803c14f2800080337180000608001d3228514812a08010250110a08074b77df8004633588c000c080059900ae24802c,
  0x80018d032ee880163f717c00720803b9b000498801e080475d000f9c803209db88005a03d27c00580468b40012085608f0001e0801808338b9000510806c08007cf037f3880a2080178d0013d480900a9014043a08002d7961900819e080a64b000194811208007dba9f3e080740a27a8000608147b30021d4800a4cdf88007208e4dc0042080fbc50004b080180800683027f00800674232c0048080044508005bf0068ad005610d2780052afbb940048984e7c001a0800f31017990808203e3ac01220800ce500749880062647640042221f780036080c98f00032c80069d300000360800e1d00310481fe080e45500041881d208003590800469010eb500c85b052c00760618d800f00831b8500004880600213a80008080cb9f000fe88070080ff9d00163880f80524a800823352bc00a8080005304c374814a08013ff003390812065a510006608014b10054248014,
  0x68c5c015408001010aa2ec80fc0800b57034e6c8036137ad8002008718a5000028801807a608009a2a468c006808e436100002c8052c0e28000140809917002668810c01d1c001e2592444007619d97000420801d41027a5c807a04e0e801840c135000de359ea400180801da700096c800eadb2c8009608036d10248148018080092f52c0cc80120802e3f035f4880a808147a1000448818c2796e0004053aea0002a1da72c003c08033470007bc80da621ee002dc0298880064080335b007260804e02da74009c15ed3c00a4b9ece401f8080047f01d4bc80423abeb0000a0800b5d069bac8056084ffed0001f08006080326f00170c8120111274000a4900b000840800a31003b8880180802c410358f880180801df5000fd8800c0801aad177ff0803208088f300823c805e0801fd3003330803602df0c007208013810015008074,
  0x80116f110b848004080503f027774801a68c518003a01d85c002c08318e500005c801c0c62640012033c00001405e8e800541fc030009408002a1006978802c0443300030080048108005bf003f11000c0801733026f18809023b538000c01b800004609cb94002c08001f3014584804611f7f0000608005e700ba54800e0800199a771a880400801ca5003348803e080037313f18c802a04ed58001608004090b054480ba08010f102d34880fc0800503006a80817cb285d802f4152ea0019e084e7bb0003148024098e64002e03e640008c084db690002988042045c2c01420800ec330d6e080b6469c840010080002f080006d88cfd5009808012370135a480427c9820002201d9f4001e08183650011a0804408310df0000c8800a0802011008034805a549390002a14ab9400c00f5de40056080bae3000370825603b8140036a06d5800aa,
  0x2962a4008450b41c001e0803e11002088800e08f315d0000348022051dc8005c08000e94e73f0800408004270058f8805408002a5cc23a080142163e8000a0b6c7c00da0800d1f043d50800a080cd9700012c80a24da9a800f80804e7900b33880ea081041b00070c815a04722000da8fc23401121b8778000608007e1dbfbac8042080d4b100022880ce0800d3f01cda480760448b002220d28f400321403f801a208014e700222c802412e0dc003e0805e73012ac080180271d0008208012b31dfc94800802fc54005a081fef700009880583034c8001e0802d07012f0c808008023dd000a1c80109c819c0050080065b01f994808a3a7408006062b528027a080006b02cf1c80b465eb84001e69e9d000380ca64000280805cf9000e7080022bca14002a0802629080068801008060bb003fd8863c080052f61d10080c60806e4500ddac8008,
  0x1b91c00b20800edb12c52880f019bb58004408017770011c0802e080224f02f994802c041fd4007245c1b805320c40bc042244b880007678414c000e080b1dd0003f88016080f9fd001c2c80727d21880002a4c66c00120584c0000a0fdb5400c8377854002208028c10188b8800825b548003c08009ef09fa108030084a575000290800a1e1b2400240800da302ee2480260802ce3005c7880820804f7b00f3b4804408044db001aa4802a90a528002838eae800d20802239013194806608011a537a1d8801808013070e0e08801a11101c005e0396a8000e08069650002248012060dd8005814bcc8013a1d8aa401f208155b9001cc083b408001b11bffc88228080094d85a728801c0804133009210804218e4b400361f97a0001a08ec35700003480120800d4f0027b88066078c5c00be0800161044940807e08171df0001a4800c,
  0x81de4b0007e0802a08002810d133480740801105005a8c801c0808f690010d48042080ca8d002178804423c06000660804561006b0c800406c63c002a0821451000708802607930c00180235fc0120198b74001c0800ec3590fac803c08006f7010b24805c09e3ecf000014801808eb41100001c805801e41401ce0806ceb002988802648148c0012080015b04ca6880280804fa500b92880266e5f9400cab830f80554afb1f0001e0800bcf002914803a0803b7b00eee0801206c354000808019511e4b1c801e09ed700048089c9bf0000a0804604095c0036080276b001ae88044272ce001f604971c013e1a0718004e08002bd11b1c4801405ba54000c0856ae90002d4802a174448002408003fd056cc08012080132d00160c801624d830002c0ac461700000880240830deb000550801c08019a305b3c8803c08016f90029a0800e0802e7f0007b480100803f3b0004d4802c,
  0x1cc460001c02d108003c080042d00f6f0802c080116f004ce8813e0802ea309928c815c0800f7f074a4c80460801391004fc880480800de5188b988018967ae8001857d0080032034ffc00060812c53001058808a5e50440490080159102f5bc802c26d47c0004084215700009c80243d5744004e0800dd5368400805c028a38001e080148d001e4c801c08017d50043ec8006021d98002408003f51c5780806c03f2e800420a623c00ea080091d017a9083500800119018d30800a081c11d000dd4805c2240b4002a0800c1103a0d080123b8a3c001c080959f0010a480187addbc00180800d3d00b9948014c4022c002a83c63800120c3bfd300000480a62d6bb800601c39c8003608136c700078c804a24a0d800221c8b64009c0800a997528148036c18b40006618986401400213dc00ee57e148024208150f10000dc839a,
  0x8010f10044f8807e9a2e3c007c080229f001bb4803008001f30432b480020800527006610804e083695900010c802805745c001403444400240c72a7b00000480065c8c8800900b1d4800ba08006117a56dc82740800d3f0024fc806202bc78010e0800fa7015a7c81cc080134302ba34836607cc68000808008e114ed68800a097265500000c801e12be68007201d0f400262916e80058343c6800547810200056080254f002074805405f944000c084b19900013480180800949035ca4802a1300100016080019102e1dc802604b2080030080071304074880400800b890055f88204429450002a080008b02e284810e081247500096081c40801a1704cb88802a0800c9500164c8060080046962cf8c800a080036d00a410806203bf8c003627c980001608000a701c2cc804a07eac0002ecc2f4c00726a9f80005608021b50119d480548dfca40246,
  0xd3b40006608005db0092e4803a11f400008c08001b1023518800a35a75c004408171bb000104836606c98001020827c410001b481b0080214f041d3480160801ee303be5080300246300158080a795000fe0802408c799f0000288016438bc4004836e34c003008500c90002ac8044080061f1293dc803003be940078a21f940016027588000808064ab0007b8806a08575bf000054802ccfc67400040801fd306d01480240a343400560911c000cc61d22800be03ac5c002a023a78003008003f504276880243ce7f000300803cd1030f30806208021c70545ec80820800283018d0886e4019ec0001208002ab0cb724808c49a22400161ae728004e01b00c003c0809ab7008844801e0810cff002a48805614cf8c005a08007ed00bf7880c408017230062a0800608003b30bf004803208067ab005b90800c080062f0080388024080e8510019908024,
  0xaf4c0001c019758000263fe2c000c080e16d0067c48054052744003408004c7004704800e080024b05cb4080061023f4008a081a10700016080460a6b69700000c81a6282ff802f2148a64002415309c0030ba897c010408000e9077e9c808454effc03720809271006808801c0802735000e108008080043f02ba80801e08113cf000194800c0808c1d00076c80284f923c003c08013bb0032648030080012503039c80060835d9d000138802608009adb10dc4800c0a69c4007c080048100ff84801e0803d37001020806e080332b0018f48082080cdbb001f8081b8058690032abeca5c003408000c10a599c80360800ec3004ed880ae08020ed05c034807e083e9ed0001b080d80b45a000bc08218ab000808805e080007f0800277066e6500e40800e2f427e6c804408006f10052cc8046080008301ccb0801e0800af3191d5481b20803991019790800c536398000406e1f000561664540012,
  0x7122c00422307f0004405870800240804f85009a4080060800bb7001de4801c032b14002a08131990000d8802608361b50001dc800608fa2bf000010803c34461800540795d0029a08ef9f500004480ca0823687001338801204a9640072080084101b36080ec0800fbb0a86c880102d9318046408390d700056080a008001e7244860800c08007c3012e58802604a21c0016692df000200a23c2100001080280803cf700aec0801e08001af2f86bc801e243a08003e0f1fe4001c0803a67026f4c800607297800500968a8006691dffc0036019d900094065508005a04ad0c004808002dd0081fc803208003b90809e0828608000bf08000e938951500d4da800c000a118a88014a080521900255c834808003a1063e1c802408058d500135c809801ef14000c1477cc0024082266d000c2c80400806b5f001fec80060268b00060087a7850000308008,
  0xf999c00620800061080025104c6d101b602a59c00400a2df1500000c800c084e97700006c808004a6cc000c080021d670e4c8082080005908000d31e50d100120801795019914800610bde00006080095f002cac809c0704040008c543ac00400a2620b00000c804206892800421a2c7400c20800d8d004900805e082030900020480a20800db70015008194084ec1f00006881e4080013918fd5080980806809000860804c08bd355000078802a0800151026bbc80380499cc00040544ec00e62491700028080a0f30026a080c010000171045e0800e0802b13000b448034089b81300003c801436289c001c0800955044664802c081646500014c801e080051504d1b880a802447800fa1192d401c2080a805002ee080da0ec5dc037c0800e8f0229d4832c0801c4f11215c801e0ebf6000161407fc0012080035bd20750800801f400002a08006cd018e9c80100801d4b0dbc0c8006080014b07e7808036,
  0x80016f0342d880ea08569bf00009c81a0080028d080033d01bbd5013e026f080036080205f003c4c8058080003d080018d374665000c0802303047484801a1c5680006a08049ab00bb74806c080020b13272c80060dbfa80042477d14001e0834ab9000198801821bce8007208069d3000cb48020080a529002df4801c543dbc008a08008db5214a8804e03311400aa080177b00a1a880a608008bf08e3ec84040bbe8c001008022750bc81480420836913000480801808005e75719b0801e080047f01341c8036080011b01789880200a7ea3d00000880280800e2f00646880060ddd9c004a0f896800180810ccd0013b880ae6327f400de08001390777d082e248307c033a082166d00127880180810b55000318804408019db002bc080125e045400b8080051b37cc8c809608005f300be808024d92eb800020808dd30016e4808a8d1a2000040801fb5041fe880447ff2b00040080417b02a4508024080002f0800593057289002a,
  0x2c4d44001208008052638b080200801c5505ee1080306b8ff0004e190edc0352080042703d47080421721c4000e0803e11036e508010084be4d0000308038c5bca0003c01df38005e02f154007208362c30000a88014090150100002080160556a400140800101080015b02d2bd00120813ee5000bd880346e3340001408005178d6a5880b8064c6800600802b3d0054d8812004cea8002008000f119313880185dc088036c08001250bb4e080de08323870002b4801c3d4334003206a9780016080085f00a65c808408058a3001f8c80142c0e4c00be0875b03000090804208014e727da1c801208086410011e8801412fda0004c0801b4f1dfef880ec175930020a0817e450005d482280e09cc002e0805fcf028b9080620514340016080021d0800305015cc100301432200002034954001c24c1d4005487447c004e033ea000780b80b0003c,
  0x802b2707b418801204052c001e0b47ba900000881200800191089f08825c06708001522f660c009c08002d729d6ec80de074b58000a080060d00d23c805a313260001e080020b080042701ed5d000c0805f63026f0480141d1cf400420800acf01a9208034b158c8023a0800d8103a05c804e041838004a01c15c006c0807aed0002e4806608ddc590000108096080016106c88481901b0dbc007a08000c702ae50801c08032770009188056083c67d000094809cb30c8c00100800a7f22b99c8086371ff800040800277010920802c1ac468001006235800a408014992af7a08118039ab0015c0801b9d0968e8802c0800f95502960806469802800ce08085d5000244800c081567f0034cc8006358f880004091fb000f6080edd900039c800608004931f3a58824c080425500084083c035ab4000481ba2f00008bf56a000240b8378001e0805a670014448004,
  0x882c3c001e08001b7120228803c01e6900032081626b00017c80220486180026080013300c95c80e20815b8900010880b408000b303eeb0800201b544000a0813b49000708800c077160003839e39000f40802f4101cc3880e401cd40002617ba3c002ad57be0000a080002f080007f052ecd0014080201d00076c80a208016bd00eea0808a080002908006f105ee5d02a6080019903acc0811408008db041a58802808086c50012d880260204bc008208001bb077f5882e2080026b00d8cc800e0cb588000404f950005a08086990003b4801808045050056ac809c08002e708004e100a3bd006e080078b2227d88010080019908c3b8801a3616040094080563f0004a48092634658009c080546d0008c0802208173ff0004bc800890aff400b20801f910ac5a8804a080828100040c80220832ecf000090832473d8c8005608007cf0039348028080045d0155c4803e1b76f0003a2894dc000e08003df0978208084,
  0x8001f7072c0c801e852318006e08002510279dc802e0d2a8000d208212e900063c80061c33b0004a019f6c006c48950c00780cd69c00de01a968002208008f904e684801829b43400d818d3bc000c08001c908003b300a3d5001e08104cb005640804e080041912c2c48036080166d03bb68802a0800dff0035f48056081391500011880760801169000ffc82961e5d2003340eef980062809284014a080035fd4ec60805a08136e5002ca4808e08542690000f0804e080184901b804800c3d550400320806fcb000c5880160801a7b00212480020471e8015c08019c7001d5080fc12ef4800040802ccf0012f0802a0248c400cc09804b700002480082dc064006c0811b130011bc80040851f4001239b0d000068a13a4001e080299b00cf18800c2bcb90000c4b0138064a37fc6400ac4ecb1c00145dc98c000608002ab105b08800a,
  0x143c84004c0820aa900035480080802aeb006de4804608007c3003b2880320802e0700223c800c09613c00360801a931e1c10800609e6bc00120800f7f0c2bc0802a0c20840006080247d029360801208002b352e53c801e113f800016080055100f564800e08fd297000058807e08004c1d6593480ae2c3e60060c0862dcd00005882c408003b90085c0801210006cd01481c801e71c56000660806cf500e8e4802a7423c0000a0a389c000c2a108c0018080f07700018c8024080016f028ca48006080599f014550802095ec30005808007c9002760801e01f0a4006e080020908955880042a66000030080a7d700bee080120800223037e2480620dd0f8008e080d757006e6480188624ac0012080224b00f3a880a808001af0218b880802a1f88002824fdf8003c5dda7006320800067080013324eb9d00ae0256900078080160f000e808004080160721d488803e080094f001d2c8004,
  0x80051b8ffd00808c0832957000098807e080235900069480100cb34c000e09da3f700001080060802ff900e75c807ea4efe8002887b65800020805ae5000394801e01d648000a080002f08000e90667d50012131820000e0800e2f00c91c805a24ebf0001030efd0006c042ee800380801ce100107880ba08207410010f4803622e62800240e3f80000c08022390594f88048080110503048880780801253033418801e080227500fb8c8004021864007a08a27f70000508012,
]

theorem S0 : RSFrame.seg 52065429000000 52065429998212 0x410400000110500114000114100000414414114410105105001140111145010004144110554145145455555545545545155155555545555555515555545545555555555515555155555555555555555555555555555555545555145555555555555555555555555545555555555555555555555555555545555555555555555555155555555555555555555555555555155555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065428991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52065429000000 52065430000000 52065429998212 0x410400000110500114000114100000414414114410105105001140111145010004144110554145145455555545545545155155555545555555515555545545555555555515555155555555555555555555555555555555545555145555555555555555555555555545555555555555555555555555555545555555555555555555155555555555555555555555555555155555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065429 * 1000000 ≤ n → n < 52065430 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065429000000 52065428991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065429 <= b) (hhi : b < 52065430) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065429 52065430 RSData.cov b hb hlo hhi
