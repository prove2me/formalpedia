-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065257
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:23.67648+00:00
-- url     : https://prove2.me/submissions/75b3e2af-ba24-44ed-badb-62ea2531339f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065257. Every even n in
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
  0xba60000020801f0f19006480160802a9700081080149ceab8002a62332c0036080b6d7000428804c08010730393908012aba3140024080121d00159c800609fa98f0000188078082833700013880500801d09000d58815c08004bd915590802802c7c0007408001df168ad8800c084c7db000140804008002ab11c34080080e21b001600c9d50009c080002b13945880800804f7b00aeb880a008012310065e880600800da31dbff8805608010913fb4ac801c81a5fc0464091d0bb00002c83760800b230022e0802422bcd800140800fbb0c0c5080fa130ddc0042080006b19d3b880360805ed90033248012141fd8001e074154000809c7711000014800cafbeec004e1542f80028080624b01b288803208000ef04a43480ae955eb8000a08000ad0164c48006080002917f2c88072080f23b001ac4800e065438002a080312d000514808208003fd10482080020801021009b5c80240800377159784962e,
  0x13187402103e5ddc016204683000122032d40020080033b0902e480180240bc00341d3f1c002c080eb0900241c8006081228d0011308030023d1000040a6668001e096b4c000208028bb002948804208005650d573c801208005cf01486080160805a4d0068c4800e02a8a800c6080015d01cf6c801ea93a50007808006d901fbe0801e07b1340030080006d08002ef0ef72d019e083b5c100006880580804ac50197b8816a0803fd300683c837808249c10001ac80d8cbffe4003c0f8f3c009a080031d014088800c080102100126080380266b0001c080004f08000f1133bd900202f82580016080cd6300261c80a80867cc000c08025f9027354802a0800577080064d00657100307f719000ba1527cc0032a5a478003408007ed331e90807271ff6400ec08019db00493480ac080023b006f3c808c080d0ff0005cc822c0844d670002dc8066080002b0754e083a21a7804004e,
  0x267980016871f8c00260893e00028474510000c0951e4d000018803c3a938000540800a21144138805c275f6000181257d0007808000430a1000800a080f60d0033e480d208011fb0bfd1880320803661007034806008546ad000244816001a664009690acc8034808001f3095d48801e6c7ac4000808000df0221b480ae084cbef0001008028080321d01737080500c589000d819f46000780803637002350816c3e2a5800c8062888003608061c7004c4c807208000a315a44880100800fd3022ae88042087187300009c8006080019915aba8802c03aa900012081256500298c8034019c140024080008902ea7c800c08055ed0009b4801a034130006608004c1006bbc803002746c00360804b07003ff8813c064980012605c994031208006a100ddd0803e080002f118a3c802a08002e335144080120800971001e8c811808002dd008afc801e082ea330000f080de,
  0x8007bb0a61a080c60502d401ce082924b0004c880c608012b911919c806c08001b7057684800809982400f6080268100a3a8804c06d380007a163c3400284a177400142ab27c006c075ae4001801ebb40018080396b0005a481920d662802da05751c005c087c081000094802a071b1800060806a2b007c9c803603c680007c20ddc8001e0801727026e14801a939728006008016db029c988036080371b0019fc80be135ed001041e062800ae2220bc003601f82000280800043080006505cc7100800800db70019f0801c080cfcd0001388002356f24000a01a400003c9a7dd801560801565107634801208054df000348802009fd18005265e1dc00ce080f60b0004d8801c0f8a000104083e2b7000068814e1c44b4009c0df5e400680803161008d6480784c8bec027c0800f2500377c82980ad6940032,
  0x80013308a880803008002e70e632080a8377090010e0c7004006608135800b208012370b12ac81ec64001400980805563000b448012b2739800520536ac00b0054a54004c08094a500926480ea08000c1574638805a08282d90009b481140800097080064902dc0d00680a9a0c007e08002a1081040805e107bd400d218e760005c3a2898000408000f1080037305fa610170080138701c7c08024080be9f000e6880060805b67000afc804c080580d001644800205135000060490f40096080c473004d3880100800b6f56c208801a08001070c1f8484f808001e700cc5c800608017cb0294388016080079f02178c809809028c001208001a308001af009c6900342f0460007404f25800420800097080033508b68500120801697001030801208005a70039bc80160802443003000805c080a937000638804086b69800740901a13000020800608d811f000014800a053340000e080259d01316c800a090a62f0000308078,
  0x24c3400040d59b400060909c0005008836000160305f400080803571042d2480fa0801645003cf0801e32085c000e046498002202ef5c000c0800a631328c480962c10f000c208029690007dc80120800f6b0520288010080018d08001fd02c68900320caa7400405eb6fc002a0800c910d5bd0804a080229f00610c804c5384ac0018230d6c001e080046345b5688098088ae3b000028804008006cd03aed8845c0b06d000f00800071076a7083ea604e6c0014080058100fd24806c080169f003dcc8066081763b000430801c0225d800023085c4000642b5b8001641940c00b6081ce19001610801612f5f4005035ceac0040083672b00045c801e080003b11437880200800c6d038018801834bcb80006cd3624003609c8c0001e080922f002f84803c080127300f7ac801c080144d003bac803c08001cf01c53c80327b06f8003c,
  0x80077304b97880e608003df011c84804201f268000439c5d00012081bae7000924801eaa82f000080f22c000d60800853049fa4809c1bfa14001a0800f4f024e38804008c9d2d000018801e08000a301ed14802a097e78006608186cb0000cc80920802ae3017c38804802631800460800aa905a30c807a40cc78000612f0dc00160196e0002c08045ef0004a880400801fa5003618803c080011906b8b080480800139052f80800c0800a1300b9b88066340be401407344a4036c34f33c03424c514000b401dd38001e080037300ec14800a080cf3b001458801e044e5c00120800b4700bb9880240803d190017a0800205143c002a1f5bd800460801c8d003b04802408005cb00ffe480022f0210007c080be8b0049c88090030468003e08035a10063748034080076d284b5c800c080002f080026b1168ed00061ea7d000260a564400be1391b8007a,
  0x2e1a240018148f74005062ec1c005e0800a8b022ad0805c080107b0052e8801c1ff8c00038080044f9a483080360802291000fec804801996400060802beb000898800a0cb37c00f8080127d0be774804608005990040688032081233700216480160800065ccc1f880722139cc000e080043f09065880ac0804bf1011490800e0807a2700041c80220800a6700ab30803c01ad180162093a9c300000c804e0801529035ef8803646002c005408025d90005f483e408001370d2e1c80b48a7524027e0801e950be7c8812c080103902a400800c0800c2f022a688054087c87f0000408018080068502dd10804e15d024003a0813e7d003600800c6ba738009e08c05c0040052464001a0801835004f288016080020b02bd7c804806d83c00602ad4ac0014084fe5f00007480240841a5300007c802804221c006c08006df2a0414801a08002c50800455009171002a03bb3c005a0801499039c888610,
  0x38607000260801f8512c6ec802e0800355097668802c0800b3f00457080de0854ec90000ac80402ed4cc000e040e280016080478900c41480c81a891c003a0800823007bd881520a95c4000c54dd54003a327648001804af5800b0053e58000a08028bd053fac802c023194038e0800683054f008140080013d17a380801008006f7007260801e020724009823e56400be4a074801f408019ab00097080760ff294006e080079d0110f8801608009ad6d12ec8008896da4006650e840001e2686840030080122b008b24804617932800200803307000658803c08008150668608016080057702052c8024bb362c005c0d9754002a7033a00022081b7af00026480a4188554001c080159b003b4c802c080163d0040cc8006080116f027538800a0805cdd00a6a4808a080099b0ab930810808003fd15240081880684b001e6084bfef00006480f4,
  0x8010f10031e08042a0a424036e01de4001aa080056500a84480466124e000323c7b7c006c0bca640010271374007e0b0958001a08100e10032b4801edacca80034080ba07001650810ac2b78c000a0801ad500091880e007a998005808000530a309880263bbed40106080001312174081560804ccd03bba481b00800e570022a4814407de8c01ee080430701a69080d0080463903345080120299f4005c39388400220800e35040f5081040802d49001268805a07a504002849d184002608005d10050a8806a087074b0000cc8074080bcf30093a480101aa054006e080111500910080c001b380002408003b3ba67a8802a080142f035c3c801808021410049c48018080cfb30032e4802a0800f0b27ca90809a080150b02cab4803c0564fc008c084ce9d0002d481de0a37100044080082902f2888118080f697001c98835c5ba54000b4080002513f9488004,
  0x802735035bc080060807d1d0040b4801c097bb4000208189290002d880060800de7021f34824c14b88c006a9a7700006203d64c005808001671780a480680801c3d196b34804c061b0c00080800ed5005054808e08020650520f88054080800b00075080745c6bd8001610e354003c42a434029630549800540811e1b004870801e0fbd2c004c19347c001a08025d901970880160803e2f00cc54803e08016af006640847808007730145b0800c0807f63001f6880787cef4800020d6b5c005ab5a690000c080618b012e38805a08009f737d10480100e6ab4003e0e8e98001e13df74001c08af84700003c801808013ed00833480cc080094f01cf8c8002080159129aab8805208060e90005348218080019901348c80842f0d8c003005ab6c003608000c108001f7013b4100820801bd705d93c80060805a3b0027308032715754010008000e5079c2c801408257f50002548082,
  0x9cf900020b240f0007020ead0003c08002ef0b3b08818c19c44002a0080366d01410080800800cb360fe00800c37a338002829c8f800500bd248006a084a2a500006c806e08005c91a3ab880242a6b00002215fad400aa0211b80024081580f000b60801e08011c300703c834c039d74004a0fd02800461c253400d204423800205c86e8005a3056d4008201a49002f40a1dd800e40805f5d009ae080020802f4100409c8016080d01f0008d080320800c77019f6c804696b340004e08005c96a926c80aa0800335009fb080525f01fc0074031b94001e08003479eb418802406b0c000240801ec500cb48800c08c678b00002080d898bdf0004c0800067ae8bf88032081d3870010dc836a0802d0700786083060800175012dec8026039b4800640eb1400026411ed4000c080050b00341c80301137c4001e,
  0x8000bf294a5080e40c8328007e0817e970000fc802c080013701ab7c805208005d5003b10808a0805a2900b214807208f1a800de08045af00269480080802ea503368c804c019b9c002c080014b08002e707cb1d000c081123700025c80300839bd700020c804c080006708000710bc6950048080017b0120fc80023f287800060dacec0106080632f004380800c0801e4d00280880060804f810026f4800e08006f7181f408106080a6c00da080077300e980804201b85403600cf58c035a0f903800ae6aca3c006a03aea8003e08006a1227ec4801c0801d990066e4801e0d7f2800e64cb364000415375c0018143904000e01c568004c080ab0b0015308024080e1ad0001c8803208c47c0022060e40001a0fcb9c0022080061f0321a880a403c700000612bcec006608000710389c8804683a66c0066039e7001b80ce42001fc025ff8003c,
  0x80008308000e9087ce5003e0800665017a80801e081888d000afc800a08002cf0432f0803cb8f488003e63ed8c00460800977231f3080120840ec1000054806e0800c910182f0800c19b0f8000604748c009608850810000a0800c068d8800420367e4002404d08c007e0800cf709c680805a080735b0009c480165d37e0007a0800df32d218c8078080431f002dc4807e08001c900a3c0807208022db00065c82fe080079f7eb760807a0800ddb05414c8058082892d0003fc80800814b01001954800a0c4578000e4980c400c408051f50014ac807e03ea18028a0c293c000402b7c4007e237a500014080a6e70012c880421d90d4001608cbced00001882180ae190300000880780835807000068822201cbac0094080011b08002ab00f06d00060800cc7400200806008003e50462c08044b490b800a00803ec502137880120833c4004a08000ad08000b30c17c1000a6c5a3c000e2b64300070,
  0x1dcb8003208000f1080042d024005000c08009f72019dc806a08003fb31c638805408006a10038d080780800d3f0fee808006089af3f00006c805a164340003602d774002a080038f1d9d00802c9a0868018c329cf003f604fb04001008002d7419c64801208002770348608030080139d00ff0080a808022630108f08002080003d080007f74999d002a08031c7040d48830a0489cc009e0a4bacd000008808408000c5019f0080f00dc820003a03e24400500a22cc008e081374d0000f0800c03fdf8005005244800161b1dac0012080246b000d38801244cf64007a08007c30b1230804e0800fad02060c80a245f8b00016277c2c021046c73400c66accc8000e04682c000a08000a71ec1088038053548003c080446f000a0080ae04f28c014a0369d000a818cc400076080016785d4b48120081262b00248481a408000b508000f102eac501c2080bc6f0004088066,
  0x844cef00005080400870d330000308014594788002e01bf6c00f8080019100b8ac807e083afff000260819801f2d000ca0800d1f00122484020800287acb0488002080017b014af4803407c29c000e080de3d00067080a66cd08c000616c3f80188080004948ddc880d06b23f8010e05e0ec002ab56d580026080070902f9cc8028080100f0245f4800808029a70064e4802806527400240808365005124802c08bc4e300001c803602cbd0003023c7b001020805945027fdc804c0ec37c00782f748c000834a9bc011a043ea0034e080084124971c81f808044c900953c817204e6f0000e35b6ac00221d68500012080531d0077c4801808028f700084c80540800a210059348048081c3af0005dc80120d6da000500802cb30095c0801008022ed0007e08080080332f01f42080f6059d8c020a080d3b1000460801c0800047080008b0fa129000c080043f165b7080b4,
  0x80040f1e6208804604d874000e085e6570001708034b8ae98006608013d5002a3c80629442d800340857a6900003080200800dcd006b908040080006b08000a715891100660f14640084ba1b5400080800b51080354805a142918002a8ce63400581eed6c03901c641c003c08329ed00015c809808378670000c480a60801d8900c12082c4080457f047c28825e08018b3001ca48014080241700af94802402867c00a20800239041018800c047ed0008a080127d000e5480427baad8005a0800611080078d002645001008bb6c003208009f5006340801204d23c00580d4364002014a0a4004e080008930011080ae01bc7c012a0810f61002ca081a008043ed04eda08040080022d08002ab01062100384b1030000a7e4344002a7d15b8007217174400260270c8000c236c000064071478000624de0c000802057c002e08006fb02c9408038,
  0x3a898003c16a390000c3b6ca80040ca7658001a61b55c010608006531cf5a880fc0800ad93a4880801a08054b300512c80580800d81276dbc80601a853c0344af355c0012080007108001d3053f9100a008018ad026e50803c080496901e0d880061bbf1c002608263a10009e080160804f070029dc80500803841008cbc819666a1e803d40800241509d808016080080f00852c803208f4ec1000010800c01b958003a080b04b00015c803e0277d8000414eda00006081ca3b0000cc800608023270396488020749728000a080009508004d505e89d001408003d1023a4c805a4a9998001008291650002e880140c8470001e080564d0228148016028668003e033ab40042998668002801b858007e019dc4006008004491d8a1c805c0800139080013d01c775012cbd71fc06f00812a99003b148072c651c800a206859400043437ac009013d46c0002,
  0x807b5500020080b848b4f0011c08058c70002c8828c08002b3694a408080c8abc0000a1b61a4002469c2040018080534b00291c8030080730d000294802c080440b0049648054080546b00354481ce0800d210467a880c650eb2c01600800277008f34806c0802e07001b3c807e08001eb080033b009109001a08009591c730c800c080b0e9001e5c801608011c30029a080300a94400038474fd00082cbfc1c002a02a0a8002c4edfa0000a9b5c140036080103d2467e0803c08000c7c7d898800c1c6a1000aa35652400700801a7d009e7c80380800a8b00461c8088064644006808010870c9f3483ae0a00f0007608237e500081c8032081b60000462e4e80048080d1e30003788006176ed4001e080018d2d2580804a95e85c00ee08ff16100003083ea06015c0008083b935000044801c0800e7d112074801e02a738004a086f04100003480962360080018,
  0x3007000160a35c8d00000c8026080010f08001671f58d90028292458000808051a3005728805a080080f0046cc801608eb48003c543120002c0805683001868807c034b3000200800c251ab3f0804608006df004d1c805008028d90097f4805a9b81b00078080035f0053c0810e084b7a500008c80900d778c013038820c029004e2e403ee0806869000438807239099c004e08009ad034ab8800c0803af300057080560809b2f002224802a01b010004e180b14001227b1b000280800281009000802c337d98006a0805b4b00f4a48020d2691400049e1954008a08017f504ff68804e1ea17c010ed4ae40006608000e905273480080800557002d64800c1e3dc400a2080024b050ab880d208027af081d7c80dc7c893c0120080045d02dbac8048080139d015624802c082daa90007fc81ec080afb700026c803a080010d0707b8805c21d9000064080086900fca8811c,
  0x2397d80044333230002e0800fa74651d480540800d8b00762c80020540c80058080a4ef00157880140883291000110807008551dd00009081680f9660015010f2c002be0f612c000617959802120806a75002f2c81c20800dbd002a50803603394c00960d1d98000c1eb4e0003002ce00000a080038f15dcd4801e4578f0001e3586ec006001b78c006e19eae800460887eb70000548002080121f0020a8800a549a5c000e3d761800580803119000a088098052438007e0802ba30026d4801e08000ad11080080584da0f000840801e2f06691881080800287008dd8832408009f700255085dc09dd01300001880f008029ed046158800e0dc1740012048b48000a46fe2400200a621c0006974dc8003cbe15c000422f58ac001e034780001e0801e3d00626c802e080011501d628808608002f50061cc8006,
  0x80016f080049d021d8900360809fe5007e64806aa9f9c800e6082ebeb0002a480ee080279500ac5081a4080017b228138807a087252f00016c809a0bcd60014c080135d004a3880480805cc90204988046080227f13227c800c08004e1006f0c81460800a3da931988102d15b440142660e40008608212db0008a4801c08000f1012b9480506ecf5c00882b99ec0162308d78012e08fa0400460328e000242f36b800121f69ec0020080509f012ebc803660aeb8006a080007107dd848030080078b06437480fe08098f5002768804c0800443625140828216fd64019a9b6b58001c141510000e0807e29009824802e08002f9123c7880020800d85003b248016080305b0057488044059060002808002b317e35080f008063d9025350802c0828ed900018881e60240a400962e68a00066033c74001608334cf00013880c201ffdc00b408013930058b480c499cc0c001e,
  0x2e5d54001e08000ad08001b109d0c10016034974003808008ef1ab10c80400800a130280d480360850c80024089752b000090802603fd0c006a2ae370002408016bd0106688120080007f080028113db09003209f584003408006850048cc808c2a7274007c0804c7900098480ba080175d02cb68804e0800049080033d0afd7d00120802185009948801e17028c006e2414e000780801607059e708046080e417002d3c80200801e8f0065d4805aabf290001604541400420802cad01ef00803c01add8031e12cb4c000e080008b080009506a4910084d1f1e80018bffd58003c023480000c080033d019e3880b808017950170588008080b54b002f78805a0800dfd275c24805a12f080049026c0a001c20800a9f7da4ec805c0800655565a8c800a080474b000b10805a0368ac002003485c003cd91c74001eaa483800220819f43001224800215b4e0004008344dd0002a08014,
  0x8302fb000080801c898ab8007e3ffbf4006810e554001c085776300003c8008080463d000764803422340400120801d87004de8809c19f650007e0856c71000294801205c550008c09fe91d00000880ac3b376000980823867000ef08052b24f4c007e08025730af41082f621c3dc04c61e9a3800a20800a6f02541c80140ba33d9000004801c082e11d00012c800c20409c001a567ce800241eec600028081826f00051080561b01ac000a03c2d0002c550fb8003a080a723001fec803e0803fbf010528804c0800833249a5080500a9f10001e02fc9c000c033c4c000a0800c9d053f88801e039d44000c0aecb400b0166c3c00dc0628a400620877159000038826e021ffc002002effc007e08005ad055520810603339c035c082162300058c80544030cc00ba28e7400028080001d2c5290807a,
  0x26e9c00be3cfb58002408202af0000908044080352d000cb8800aad775c00300257c400260815dfd000188807c0dcd10003c080226705bf0880261e4c7c00fa080808d0029b8801208016e500270c833e0974a8005418a430004608001cd0129b48024115c2c00060800617124dd0805a08082070001bc80a432f0d4002e0800883002b08807208018430053dc80a212def0028a10001fd0396ac8136118f50002a5aa4ac001401d1740012083467b0000508076586944001a0800ed13b8310800a080ffc700156c80686db2840052081177f0009d8800e0801d230020b480121406a8000c0e5d50006408091990003a880440803b5f00eb408046080017508003cb010fbd005c08f82400be1e8a0001e80802665032bf0830008012af032b90810c5ffd180254046250001208008832f02dc803092746c00180801e2500130c8012475418000c,
  0x4069ec002a788ec800d213dafc000c01a214000e080524b010660806408281350000a883900802b8d0047b882162d4b0c008c081aa9b0000a4801c01cb6c001408002cf0066148006169d68006608039410415b4802a08017b3004ce8801c08030d7001ef080080800d030077e08042080076d0d147c81000800e5d005a3c802a0800d0f07bfd880960800b5d01a9f48056084f50007e080888500020c804e08613cf00009880120809f7d003584804008095890003b48026080092f00b4e8803a0805d65012da4803213ec50004e08026f5006394800c04abb4004008001e70c1a4c806c1d7024005a45a77002cc04ebc800b4269290014e03392400b6040208001208d8d4f00001c801003303c000268c180002a092803f00002c806a7e63480014080a4cb000170804808007c900226080280801d35050eb08050b0bc10025208029e30056b4807808117df001da48144,
  0x73c84000c17b0c400040801c2d000f6c80c818109c00060800737002fa88180089db803b40cd8a000a0080118d06b8208044163348006423e650000e08003d7870c2c803a0806409001380801a0800b1b020354802a0807f13000898801c62d84000c0080004920b5c0811c040ec8009a0c864c005a048f60002c080009d02c7e88012040574000a0808563000ff080080800a3d035180800c024bf8003a060d8c00540801931003f3c809e01abd00058080006d080010112a6e10020080063d004060807c0802b6d095658802611c96c03a0080014b1338b481d64c0450019e08014211bbf14805e0800c0741ea2880680801fa5001918802e08090c10001ec814a080121f06d9f88168372888000e2cb714001208700db0000c8801e9a67e400180800cf104a86480242cda1c0070084f7ff0000e480080b3bdc002808061930167c4802008007610164148094,
  0x56ac04004e4827d00034080467901a59880a49306e001960804e8b00cb94853008335e70004fc80ca08001e708004270127810050080052f0525e0804c08003b900d818807a08001b708006a1013f7d0030083f39b0000dc80b41fa57c002a080006b08000a718174900061077d400b82bc4f400087a119c00520567a800600818c35000d38806e13b7fc00287e39b4005a0810bf5003618802a080055700792c802608005b30128d8800cd06d300058c0240000200e81c00034023fb8010e0566c4018c0d7574016207fce0001201e294005c232654001208eb20002a02b6f4000c08002e307e36480c601fcd8002ec63dd403840ae96c0020080259f0ba3ec80040812c7100123c80189c1b54007e393630008008001670dfbd080f00b6ab00034080079d00391880904f6bd8000e024fac000a0800ae75ae5f8801a,
  0x80044f00bdc480a80304840054080004f08000530489ad000a080299b037638805c1000017996cd0804e7cbe2c001c080007108000f115f57d001474d4ac00b201d4900006187224003005ccdc00320801a7d003e6080120589e40070020fc4003e0573e0016208016d90b431c80540431cc01321e841000be0807b5500489c816e080034701c428806e2dcd0400ba08e78b300002880580800eef0011288006082ff7d0006b480120809167000c48805608009eb18603480be33f5a0037208004fd01b24c803208023590023c88082080181d012e1c80125d4e30000e0800d8d0030748012122050009a88e6fc003624e3d00020a3151000360d2b74011806738c0032080141b00f25080040800e7d0bde288024657540001408002ab320a88800a090af050000248008046cac001c0800dbd0038f4801402e07c001e577cb8001e0801537000e748018,
  0x804bf7000a9480100803f9100117c8092080092f00f410803c08259d9000a28802a06f77c043e080036d23a42880828d59f400186918cc000208f1d00028080066565a00080380825d2f000eb0811a2b9cb4017408007eb027c4c806a080477d009060803c0801c9900232880e63fdc34021656d6d000be080046300b19c8038080ed3700116c800a080015b05a0f0801808033730183008012080055100abb4801e036ae0000c0808ac7006eb8801e0e3e8c002407fbfc003e0803335001588815008d43890000588046080017b01fa1c80840800ae500198c8014a1857402340809df1001e5c805e1aabe8001a03506c007e08027170f1a688070080015108005cb00dfc900a808000a3658d588020080161503d7f880105d250800060803b5f00041480800804ea10040dc800a02bde8001e08001b7080025703e0350062036d5801120803f6705a72c80d208255e300006081f80804165027b70812c080310908c4788002,
  0x89799300006480b208058a3000de0800c03829800a2069204012810112c05aa080359b04662081a0045fa0001008007db02d00080541cff38003204744c0024080013d0800241017c1500365905c0001e08b4b2f00001c8046080067906487880360803bad006cb4805a0800f0d008ce8801a0f047c001008621f500003c805c8aa8d4009c2bbc64004608008bd00af38800e080c0b50042d4800a0803c5300562880c0080585d000ee8802602d2fc00f60802a1d02cc60808e3f735c002a08003b300615085a0bf1a50015e08087dd00068c803c680f4400e4519dac000c1ced1c0052196578003c08077cf002ac0802408001fd0236b880145ff230006c080386f000f88800c02eae0008e1ae7040050085884900029c801c080178d078ec48030052ee40078770c64004a3d4c78001c050cd00062038bb4002a1559780012,
  0x2c9bf002e8b3f5a000de08003474c7a3482a01e0904003a081d1430006908012029bec009c080bb6d002a9c8012d57ad00006124c2c002a080101f011df080480800209018b40801e08004a92c2584802a080574d00141080082fbd2000a019f560003c0801a0500f31880300787f8005c7b8750003a08830a700003c800c080007f0253448008c990dc00be082ebe5000168802a071ae4002008029d7011374801e556a48006011d84801cc08006bb06207080180800137062a60808c320d880058d27d5800740800d8d001550819c0802f8301f06880c008040f7000cd883de33db0c0008081d1850003ac80120fb2a8003608015c1027724800c15af8400460800d2b0044288032251434004e0801e2500365880120c351400dc0822a890012fc806608007f7005250818801c6c000280543f0002c0801c4f001898801e0810edd00473c800c,
  0x8006cd1c59cc80300dee7c00123c3d20003e769e2c005408011810e1d7c801c08032f3001aac80b6080315d002e588010035778005c2f76800006082f2df0001b480100800f95013c748026064b080012032924000c0801f49002d94806a0831ddb000138803c17a780034203e06406000910ec0006080b0e9000210801a0800b6f037c948054080052902f4148030085aeed000164801608002ab0209e8804208004c1161ebc8014080121d00fd0c80480e8c540006a3f9c0000605f4d400120803a13000a708010c165900014bd4bc8004c0804e17002bb0807808184f90006c080420800d2d003ad48036081ff0001808014d50152a08098ba6350005a0e8e04002a0a1384d000008800c033d7000122273540016080006d08002231cff8100140aaa6800ba080055d3a2dfc817a05a8300066080045d08006d300411501b008067e50092848006216e380024,
  0x307fc005ad04830001c0cbfe8012e479e3c0066755c50001e04148c00600cfddc003c11f47c00180b22940096087f4330000208004038aa8002a0800dd302c57480620801733029fc08066080024b0800445007c2501540f542405960812e4700122080a270efdc00de04c8a0009c9b9948000a085a61f0000b4801403d05400c006cc94012405f55c001208001615c7840800608112250008f4807408028510057ec8022083226f000198802403ccc0000e08c704003c0800fa709404c805e080006b0e9af0800808015110083e0801c080a9850030a880180dd718002a082c071000594849aab7a90033c080036d03ced88028080c29f001ba8800208076df00b10480942ea784004e0800f25028920801a64b38c0042867338001e080004904987c800408005c90143948108080229f009b94800c08480a900012c8008080ca7500248c8004,
  0x900ab7000018804208004c758911c802c01fed400720835851000628865a08a64570000a4800a22e6f000960d286400060491e8002408001617eeeb08012bf550c00861baf400048c69f700072c49b3402580826c470000bc800c08000b5080032b017e95001c50be240074080139d08d2ec8006031178001208006a3003a648004080033b010044805a0fc5880060051b880006080181308c4fc800e04c57000160801c130202ec805a03c69000120800551017f94807e0801d4b00bbb0801e0803e1d00230480500803ae505579c806a12fa20006c08007db0032b8801e080149907b5f483c639444000ae26309400aa08009d9015fd0813608002a50239f480b48070cc001e02220000ec0800e1d245168801c802ef0001208e333900003c801e214710000c08002a1007068803262218c00420cc55000c0180000b261b5080120800ad901355c8054,
  0x338190002a0800bc3247dc4800808001190acc3c80420803b21005f0880543fd4e000a0042ba0005008034a500160084c00833fe9000480831a0803c5b0115c4804e05c8f000187e1780000a081b343000204803804e41c005a0926f800b408051f7010720805a5f05dc001c02e41c003208006df003cb0801008007792a81308024082df8b0002588018bc755800a820d7c8002408008e115fba080060856957000114802c0692fc002208353e10000d88042120e6400840800f1703da7c801e0800e711a1f3080a832b9e000061a1204003c1fdbbc00420803be10006188260029b88014401f870015608032cf06d03c8238081b42500024c801a08057a1001000803608029a70031cc800a0800fbb085f808014507ad800281df5680012080003504e7148030808cbc008418cdec0030080033d3add0c802a081039f000ca880328758340076,
  0xaa420400621185b801ba05373c03684a974c003c0b8a8c002879a73c003e0578600036080022d00f694801008001cd031464800e0803635000a5880160b91cc000258ae8800c67e726400f088dc54004e08010e703f740800408021590021188062040b6400124ef29002b60d3fd40014aaa4340028080634f0009e4803008287e100012c80120800923004e18800208004c700f17c800a0800f9507ca10803c08007eb003b8880180802c410047e880140811221005180802408109b7000a7880a0bf2ea80590c0b21800c63357dc003a20e8d800500800805090da880640800493096ff0800e082a3ef000c4c801008004a940482c803224fef0003c113c08001e098d8c007804d404001e080014b10b8f0801c0801615028a5881880804ce700a2f880b228ae8c002a070350005408008ad0f7068805a0666b40012,
  0x8f0f6500001880749be880000a0818f6b000474801e08012bf1b8190808a0815091000264802c3074fc0042080122b07514080dc053c8800320800049a8166c803407fecc004a790328006490852000960807e6b002c94801a0800779456500801865a850005418aca801740800665433b408370080007f6fafe0808c5635d8003a080071f0188c4801a02cf2000760daa54005a0800577265b008038080804b000790802410d57800c6080017f01bc04812c0f1aec010008cef0500006c81400c1424000a33d9b00006116874007808001a30e6bec803208001b10a9a508006479f3c019e0800e7d0041a8814844de880026080309500049c80ac08001f3020c7c83360bd828004e01dcc4003cca9d7c0174c3e634006297ea58001e08047dd00104c8012080188f0011a88018076af8000a14946c003c0800cb5301e248060,
  0x830c970000608014084bc290000f8800695ba2c0034080421900c1d4804e081ce730005e8807e0800ffb008cc48026058be0035a0405c400223b45580030082afb30002e8803008002770063d8802c081876f001df0802e080063d2d8ebc80180800f5b00195c808c57a9fc04200c35b4020a02a3580058a32e8800120800283133d9480500e7584000621bd880028080f11b002bc8800607aea4007208019cf084c78801e08f77ed0000248030083664005c060e74000a08e40ef00003081440800209167b9880f60802afb00393c800e080081500af60801e080002f21a9fc805a1ce1f0000c083ed110000c880163fcd8c0066080015b050160805031e80000100b2020003e067bf401860819675000bd881f65f08bc027008001e700c30c820c5edb24005801a3c4003e080127d2d04e88012080025f1f5e3c800a8027d000140dc3e80040,
  0xe177000ac08005b300f8b881280802e79052328806605482400f60800d0f00e3f0801808004090108e08046080236301632c803c08001511e714c803078837c005009338c00720853e8002208083290018b4801e074598001a08127bb00031c81360975a9900001880ae08013190e3e5c80b017764402c4308cec01d2224910007a0f34e4000a080009508003290397390048080732b002b38806e08279f5000b8c800a08085cd000768804e080ca9d000564803218873800220800b11233b5c8092080202d007300818018340000dc2352780050080043f0066e8806c355a30001c0801eef000ca880e62d948400820803bf500c918802a56efd4001e081675d000e58801a080010700e05c80160fd278007a0803dc90311fc85460822d0f00029880280800ab5008c88803e080e1c10042dc80100845a630000b48036080001d08003fb33c001003612234c0002065d10001802356001c0,
  0x80c2e30050dc800c08011fb00a4dc800204f558002206f264000208000e3053660801c1e9af8001e08020b100d044821e08008db0f8890808408132ad002bd8807008afa8002c3e5e1000523f1524001806144c003c080010f022d64809616e3a801804292e8003e873d7c00300808df5001984816008064f7000f3c802a0800f5300a098834e51fb0400b0080cd810016b4800a080e92d004fc880084b23a800760801a210196a48062c97a780016080061701f3ec802a08000f10288188002823ccc007c04e18c007208000a3586a58805a097036f00000c808a08013272013908020690650000608004cd005fe4806608080d70002a8802a080032b0111ec804803ad5c01205f51b4030a08017e10012c082de080024101f5bc801c072c6c001a02bf780010080016f18f078800e08383ef00068c80040800653013be4802001ceec00040800829242fc4800e,
  0x8064ab0037e0812c080035904c668800c081541f0013b0800e080039704d39c801015de8400080b97bd100000480820802027001ce0801e08000b50878dc80020800107020da0806408040eb00430880266d111400100801d75001494800e02723000880804f3f000fc080306a93e00078069e70001408018d70026a8802e27633c017c0800313007334870c03e5a4010409506c000a1689c00020937300002208012b53732248020080033b5c56ac80189e4704000408008150211448048080151108190c800e52e6680040d6ec4800ea08207af000d44800608008f5284418800608036e90186e480180800eed1a0e7480180800f3101e0848002101c78004c0805d5b0004b080fe0805c2f00570480242cb58c0012080006508000d30460d90174080131941032080de01c57c002e08001cd3dab6880de08059030005648086080d6c3005e00823a1401dc01f80801ee300367c808e0802c3901ba80801e,
  0x81c8f500026880280800125218c88803608003e50074dc801e0892d350000c080480800251b04a508080083a2e9000610815a0800e574a000480da080147100452881ba08001390a7334835608003350c0c9880b4085ea1d00004080660a26345000014801208004b118df90802e080020913f02c8018080083f00e3c4802a0cee50005a46da840068094094001c081844500216c8002080032b10f4b0802e0834d350000b4802a0800283018a80804e0800371010fa4800e1f0bc8003a08a4f11000084801443cd8400100b4a7401923c9858000218f88c00480819649001da480100800977014c9480360800259080049300ea49006208016bd00119c8006080384700a3a8800a1a2b0c005408005cf005cac8114080164500b2ec80663798a8019a01fcac0552080f3fb004f9080f611d5e4000a08075a101ba50800613125c00080804a8900a57c80060805aa3001eb880060806e9f019994802e69d3e000ea080b2150002c48036,
  0x68284c00180802e9d002b1c804c031f740014080004f08000d34aa4fd0058b3ebe40072087c8af00010880562d582400421cf768005408000fb4277b081680257e0001e0802a830005fc8016220308003c080002f0585c0802c0802d1d018f28803a0800a750164ac805a01a6400030080005908000ad091e61000c08046b10175f8803e041edc004e200000b424b7080580fca800096080a0c9000474801e0800581abd308805408000bfbf7f90816e073c44035c1bd2bc00460805e75002a308044080205f0695688028080159b007db880ea0803e2300411c80f202764002b808037f70016d0800c05c078001c1fb300001201f3bc000e080a0b500284080068909e4006a080364f00afe080420803daf018bdc803008035810011c48050078eb4002a08023ef010f18801c0809f2f003450800c08070e50038b88030070518002a0800649039fe4814c08001cd028d6c81000800a9300dbb4801a,
  0x8013df001838821a080db550007ec80180801327000e7c800c31a09400a408011c30bbfdc80780aa82400040255b400c008008bd38b344807e02a3f0002c02e1480018555e18008201cc2c002408000df08003d105a86500420800239080040f0125e90030080220f02287880d2c1707c0014080116f030f64803408013d500120c800e08d857100003880220800301289d6480060807c8101012880620814bb10000bc82c40830cfb00010481b001de1c00fa53ebd801a069c638004808001b1130d08808408004e108006c5004dc10046a5315c003001d66400360800f6b5c64d8800608009ad00ae9c81680802d610010a480c6080711500150080b60800305812be4803c080972b0001f480520640f8001a05fedc000ac428700024097cfbf0000188026128b3400b408001fd08003d101432d00ca0800dc90028e080380800071256cf0809a18734401ca080002f588808809c080139300f070815a08052bb00fe348218,
  0x527a40040080032b0054cc800e8701f000a0d9f590003e0802773047bdc801c2d0444009e0802b5505a6e0802808016f9020fd08032a5a94c005a093269d00002880162181cc005c08479510000bc809008067df00037480960804cf1007d188028082116d000978805c69e600004e08007370585bc80820803ab7004da080b00853cdd00010080f01181200384080e159000328809c3aade000484185500028026400008408000bf016db880ce080510b01142c82fa0819bfb0000f880340813fcd000900801e3e57340030081c9e70000848006019b48001808002e31c3ea880060245ac00de1fe5a0002a080127d45b13c801e080004708001bb1ffe310024080c4990002e880480afc080018da1f18005408007733ac560801446ca980004080903b00d410804e080007f08ea1c80721b55b00054055d28000e08cced500007480480617bc016802bacc0042,
  0x803acd040b5c8016a24ba80054063a5000420800a494bc864815209f6fff000008800c08001078f15b0c04867b22005be0818809000764820a039e500024080007f1717b8801c08008db3eb5308066019d340018c3cd5c00c608002f908003a901c519004408007551b69808058080d1b10017d0801e080ae61000abc801802775c00200800851004c6c8042082ae8f0000a0801872fb3000100800101080011b0ba9f1002aaedd1c003e25a780004e041ac4003408031a906d44c800610b210002a080010f056ea4804402d49c0004032ea400a408080c90052cc801808023f30071ec801e08273d3000bc880100800125013cf8801a02dc6400100d320c00188e5aec0096080002f0a4a788024080003d08003351c9bc1005a08033cb03294c80840b36f4008a930d50036604068c0342089da5f00006080780800a21029c10808c08025d9003758800a124e24001208006a104afa0807a,
  0x80017f02faf4800a080d655003e4080f608020e300399c828408013d507601c81380800f0b010804809c09eaf0d00001481da05c0f002f8026100004ab9203c00521ac5980012090b04000c080071f00b4b48026080040900f34080d2080109112448c800408006d900620480300800eb9024c0c80209776a4000c1d35fc00060f73f00076080013308003fb0171b5003208011a5001580807c0bd4f8001e10000472e9b24801a124c58001608006a108613c807a0808fad000cb8807610278c004e0831f001920805675002f1c8032080442300039884600812f5b0015188324080025f3feca0806c103878000608004fd02325c80322fbec8001e08016e10b869c80ba080619d01f6d8800a085e561000054801e080067f0b3a1880080a2338001e082819b0000ac80760802b6d00366080300800ddb12ae008038080222b02d5b0805a080bbf900190480420800175028a78804008001a3149fb88014712b700036,
  0x8012b50834e0812608002ef038524805a0827a5500026080a0aeb160006e0856beb00003480125a2620003a080019903f7bc801e0800c831811708024080020b039b2880306682380008614f1800d607cdc4001e085d2590002708008055f4000660818ba700025c807e063f88002810000110800013228af9003c080006739b070806e080160706133c81680655f4000408156470002dc807808002f907758c8102126048001e141bdc061a08011f510d55880240803701013790809008000a7016bb0801e080109d002d4c8010080005908fdcc80720803d37001fb080568915d4001808012bf23e7fc8046087b1750000a8801201b984003e55a0d80024482060000c25f5c8000c082a0bf00007080960801bd902d40c802e45bd480020080010108003a1010679006408029e30d6260806c080026592623880e4080023b8b92c080ea0800f6b04574480260803b39036e20802a150e5c001e02d790001e,
  0x6be08000e0802fe7001484801e1752e0004ea3a6740028080007f03d644800ea375a800100801faf0079688014b75c50002206ae0c002408bb20d00003c801411fb84002208007610bb36880141680b0006408010fd012d08801e0800223080029300f715002c082e2190002d48052080011932fcd0808c0800d5511f738803629199400463f8fa0004a4ae93c00cc086c06500009484120854685000090854c019a28002a08005fb0068ac80060421c8000c3b17800032045ca40016080051ba14bd080261e4b640034080022d00e18480a8064adc0002c7d6d8000608024a1001a3c802a06d0d80016081e5bd0002f4803803f01c00060450a000400801da70436e0800e080263506c7e480660fb1e8001c4494c0003ebf52a40054080083f00a844805e080bef900192082d80800727010e5080cc08006110e964882083730080194,
  0xc51e340056083f209000050802232618400c606e9400020034880000ad2285c000e08091bb000d90800a72c45c001421b1ec00280818a49000984804208001a30c6b40800608002230830f4800c080099b3f47dc80300800329284394803c08006ad008a8480300801997000ffc801a08072e300149080120801c8d07d284803ab9aac80012080d8cd000234800eaa3b78003408000895acc308012080070902ce74824608007450032408114080041900d548814c41380001ea0800527493764825ece9c700002080334105c9cc801e08008cb0074908016080017f080032b03854500060800265030588801e66d8cc004a0a7e167000008801e08067030003f4802a03de0800c65821c401780821c9500018c80201e13c4006c0ab6d400160255a8000c4fdf40001a0afdcc000c0916f4000c080074f12e8f48006122cb0002208008ad6854dc82a60802be70288c08684,
  0x80062f008be880340800095502f80810e04ac7c01b008058a30033b48044080025701bdb4803a08000496427f880020d4e5400400803ebf004cd4801411d20c0018080038f13607c801e74a290002a0d3a2c00dc62b59c00c628000036d1b88817608ed20f00004480ac02ad7400380e728400ee1b3a08033e419c7400ae024890006c080006508001392e3d09001c1ffaa000240843a0f0001f8804269e31c00323c5f50000a4300bc003e080b50f0003a0802408891c70000388028080d469003858802c0837a1d000070804c020fb800600806f79000be88042d6d3640030c40d7c001810000293421ec806c08385ab00012c809e080013d1661508010382e9000308a639000120804fcf0032dc800c08167b3002fc480ec080004724a2f480a2518d58021601b04c00ba08012cd0159c88580080aced004a58802a08370f900021c8002080060d0c40a08052,
  0xb49ee00064080024b0f604880020c6ee1d00000480127662d0002e080002b080015127e2ed001a2af52001500861219000280848007a9800016080a27900167480ae4c0bd8000c08000b308002dd0eb6e10138b4f6f001160210340012063ee0002a02d53c00181234fc001c3e8d4c00c0080086900672c80121000035066fc080320805f4701c5ec8024080696500b8948022080616f00213080060820cc500147c80322c1d6002e69345cc00720801ca5043a10811634670c0012080676f000460802a9bf0e4001298b0e80018139208002218093c00ba5c250002240804bbb00053883ea080051b0155d480222d0360001e0c3804003e049b38002851cd6800260805419028dbc8018960a0c004644bd70004238bd34013208002e7012768803680ef8c001e49b9000078080b3ed001fb0800c08051250151088008,
  0x1b2094002c0800b5114c50c800a08011d72bef00800218e7ec00406545f4005c6da34400220800d2d00198083080800e5d0c3cd0850808004cd3b78a08002082104900008c802a05ae08000a08019a901f74c806605c3e8001e080040903453c8012350e98005a36267c004e080b40b001c9880302b97e80108083e761000048805a02364c0038080224f007dd4801e080015112dc8880282141280002095344008a0e1ac0003c08008db00314880160c600c005a080230b000bb8800c0800bcf01d130800221cb840040db7e6c000ec5f87000120838a730006f4803018759400d60800a1f1371008344173af80100081a68014408001c10ad730809808001b70724c081ec08019fd02bc58802a080507700073c803a081551b000ea0809808000bf0141508004080416b000d68803c31f7d000029525a4003a504288002a080afc0002,
  0x8058f100ae408010084d07d00006080d20832a9700006c800e0802d4304d96080e4b2d0180064041910003c78967801168cdecc032e0802c5900105081d67b5fec003a0803bcb02ba70803e8e2ee4006c080189b000c94805a0886677000028800408876a700012080aa0a3aec0006a1edc000463a0d7c00440daa1400400800481033d8c80840d99ec02a805ef9400040f8934002c080063d007d8480a602da68001408001f35fc6008052080003d38f16c8054080035f09ea3c81402572fc000a0801f990074a0806e09602c02560802e850091f881d45c89b000c6024f9c000e080025f013b38801e080c38300070480423bc9d800280800d4f0015d8803808fcf8000689b46c0004096b47300002480180802bcd00075c803c28545c0014080234500074c80601f8bcc018008006530280ac808e041c58002a6efe5c0024,
  0x80577d0007008042080471700329c809a0836dc70002b88012080003d17316c8144080085f007e9c81160800c610449b0812a02f1fc00189cf72c00065bcb6000d20802629010374840a08049e50023d882440ec8200038aca3500048080017b02a5e0803a59c43c004a08d218000a08016eb170ff4800e0471b8000c08000e5048ad0800c081b2a70015f8800a28fcd40006c1b798007e08060e9000f84800608017c902085080020802f41023f4480a25cc5e800d80f5ca8005408008bf008770805e081cdc300033c807208020110009f081d40802851022998805a080305b00f5dc806e81cf680310080a05b001998813a03fd6c0004080f2f90001bc800608021c10172b0805c0801ce105dd188154048990003603da34003c0800e095af93c802607bda0002e62bee4009020ca0c00440818ad90008d4803608021490997708054080368b00335880f69170d4004e,
  0xb1ab400405bf1c40032023c90017408001cd2c9c48848601b284004614f070001450de3800a61fa514003c0357240086080538f0024e882263fc8f4001294c2a8003e088f84002e080008908c6108042080064100372c80600800ab51999d480620801945005408801608018c701a4b4804408001f3012d6c80600805bc90031fc801e0e79b800545c4cd00010080dbf70010508056084b7150003ac806c080180700ad6c801008002ef08004ff00f45d00360811923003ea08002b2b7540016080098f00c570809e098eff500001482260842ba100007880bc0800e9b335dd080046914b8009c2f6c10018208f80b700004481360357c0029008625810000a0822e971d4400060566d8001cb4f480000808004a93506b08070084197500027080140803037014428803a080629b00279c803608103990002e8800825452800162e842c000608011811163408020,
  0x8028d900a05480783225ac003a2d0c30001e08044c90238d480a4080543b00036480064bd8e000042653c8005a0300e403d408001150850e4818c0800d79003c14803408000df080027702a99d00c808005ab07310c80a2080d3eb0017d88162287bcc00f6036458004e01afbc0070080348b0363cc806808019a316474c808e01d1f000720800b5d062574801208015c511f3e8800661e9e4001e080009d025680802a0805197011544802a08002f50b13a880300b0a18005a0c489c00da045df001f608009f5062e4480a28377e0019a0800679002714804601d52000240800b2d00823880960a637a300000c8038a8add401ea080226700df388042147bac0032482d80005a080259d0093948126080328d0008808004080062301090880360805e4500b2a480840800859197c9480061153c800c6035904003208063c1001b2880040800a8b02040080320800aab00299c8024,
  0x801f990ea2c880720800737009a9480482b508c019836220403a0265674000c88bbc4001404904c000a080009507e8708020084a36f0000d08088080be15008520800c080016707ad1880063a75ec00420800c9d30b4a881d408064f10012908032210b3c004e081484f00023080c627753401da1153d000de08130e1000494808208036e30027f08086036554004c080e0f9002c1c803c08053ff00411c8036100006503265880069be554030808002e3102c14801e080195104c450804614a6cc005a0807415016530801e0814b330006cc808408002d746290c809c04224c00f2080006d08003df042771023208150f700066c802486e4c4022a0800071080008b0305f1002808001cf098f40802008040bd0004008064247608007208d54ff0000248024082706d0002f48014696aac000a889ad0000801ce40001c3510d8000208005091f8afc802803cabc00481178dc0008,
  0x80c3a7000c90802008016f90a9cf0806018000079da7b0801c025c680164080263f00061081720dfa940036505260003c08398150000a880500800067080030105f3690082080004303a6d4801802dc54002408067c101f05c805008003fd0cb47c801002b644008a0800fe9002028803e032ecc0024080006d16fbd48034167fdc00802ee80c003c22e14c01860ca23801180828dab000348805092f1f80072087313900002c816e08001af08003970361290144080138700191080281055a00030080154305ce80806c0800305080048b00a669009633a6440044080d20d002c3c80be08001153bea5880de06d86c00e4592974000e0802fdd001c28802e08009eb0468b4805c080e3e1001ff4814e0997ae5000018801e9a302c002c02b09402e00800577007fa4800e084c44d00003880280801b23008bf88002080058f00db4c8018084da2300005c804c0246e4002c0800b15004f34808808002ab080032b025d650026,
  0x8009eb0026b480160804e3d0006488056898dd4003008066f50018148016066f300050080183b0034d0806cc81e180016080000d08000bf1634c500204654dc004219053800900801cf3013928801c080061f44ead0801808013af0c58808038081077d000af0802a0800e573fbc3c801e0802849000e80800a0845d3100014480200803f41001b4c8054083a187000094801e0804577010f88800c058430000c100a98004ccd7e80010418770800ac41ffa001b20800ceb008254815c0800ef9063e9c80520810e650002a08042029c3400d4241fcc00640338940314080f91d003cdc803038f26c0048050564007008021f5030384800208018b91e89b08054c7d438002a08106d9002e7c80220800265076230800e083e0c30000f4808208063ef00045080240b5db8003043cf08003c08008e170707080e408028c100151883c8086168006a0c4e540072080169f0d9e608018,
  0x80083f001df4803261c618000408005d592da20805c08004630a48d8806a081bb2d0000b4801e8f8f680176080d44b0001ac804608078bf000de080080b6cf0006a080006508dc3c80320800a6f0571b880540802afb030a10803a8644bc00620800b6f28c688825cb6874004b0081d9ef000ea080801800005080006576652100340312a800140801181001850805208000a3181fa4801a2cdf58006408201230006908020080013706d810803a12861c0018111c54005608012730065e0800c9a81d80024080095501afc0804808013490695f0803610ced400180841eeb0002a4802a08004fd24464080a80af130007802ae00002a08052270002bc801865704400460802add0c45308168080335f0011a084aa0572040078080458f00333c80385a3ab4003004085c002a03192800e4080244300ca90800c080078b0142b8802e08000ef201cb4802c18e3b4003606e9180072,
  0x4c6100054148d48001602cd6c004e04f260001808011d133f8d0801e3e289c001e080036d021d088042080bd4f0008dc804810e924006608129610005b880ce63313c00be083dea70000c0828e4a1cb4043a080289700133080906c13f0008401c0e8001c0803509001a7080361fb0cc00140800dbd0344fc80160800509006ab0805408009770095e880540802ccb006840801e813ffc0006d303c8002a6dd274006e02d39800480362a80010080004f0800305042529000608065fb004644800e080020b080028102825100a2089e14100008c8030080420700052c80221cdad8003208062e9002164800c08016ed001064800a080017500b088801e0801127033e34801208000a708001330ae6a905e40800abd0645508106050afc00020c1b4000543bbad8002e08cbbdb000024802c08023d500088c80882aaefc001a0802d61004a6080820800c31008e44803e084c007000160806a,
  0x2d73c007e08016070172908004025218000c08001cda844d080621c83a402640800bfb268b2c81ea08000471b4c5080f00847f750003f081b2323b1c013035a74401986907bc001e3af5c00062080016701f934805a02f2b8000a080132d02dbc48018080043f2e8ffc8024080f9110011f4804a9f65180046080c3d300441c8008089c9c00a259312800301f6378001c888630002a0302dc015208000e5024fe8800a0802dd303dcbc800208006fd14d3e0807609af8c005a166680007e17b50c00504cfcb4000604e86800cc022cc002c43d409804ec2aaba0020405bfd8000a1688c40050877b7c001601bdc800300af908002030306800543406d0004603f8dc001a080175d144650804608006a1007cec802c08003b915a42c800a0801f510058388006080072700f4ec800e,
  0x257f4015c1f7dcc004a20c02000240800199080036d01a51900720804e79001a8485e608122350011b8801208169b1002bbc8026484b58003c0804273001cc0804008006ad4e36c0808c0800a570046b8804e09217c012a03bbc80012080183701173c800206a45000540801997008108802e2f7dbc0044415f0c00b8080019100f09c8020103a14001208127c90004d0803a087ac4d0000b48140080083f020fbc800a0405d800121e85a4002052420c026e06c198003e0641b405be02b310001810b4c00048080044f39ab7080041076580008080b8f7000ef8802e022df40042083390d00004880060801229008994805a080189b038ec8806608079910014ac801459294c004608005114fc308803221b6740028080204d05fcf480560803e11001ca88010a145b800500b11d8004e0806caf002b1c805808003555398148014080a6ff00670c800c,
  0x82e27300019880a8371bc8002008000890a0e08802e080ac09001374801eae8760052808001f3012930811c572b5800180312c8011e08001df00a32c80c60830a000060801b6b00ccb480420800a752711108018080006b072a20801a01a41c0054092adc001e06756800600800b5708e028809621e6a4003015ace4001208047fb02258880ac0802b3d0147c0809608069490004d480260800cb9007a088052080008b08000c7023a9d0042452a60005c6983680084080ab0b005260802a56933c00ee080125304d97081461ac864016c080050308a48c81cad26dd8017408153b900059081a2080b7f500909c808a04339800a408008dd040370800a088bb40006080d8a100027080d443014800300841b80004056580001207d33400145bb74c000c27a3dc0010080031d0275348074080050b028cfc801012adf4002008001252a42a48064,
  0x8009ad03a05c808608000350e471880309067780024080030101cc40800c0801a2f00ba6880367f9a8c00040c7314004a07c1e000482668f000042dcf48002009e40800540800c0b015ee082d00802ae3001280813005b6e0026c08039dd0063b8800a21720c0018b5e96c000c055b6c001801c11c0024080c4eb000a2c800e726598000a192a74007e12d4e800380f61a8000408011ab00ed9080680802bbd00440080a607bc0c028a0804177001760805e0ef5440020080161300c7c4803c1ba1d4001c159e7c006009fbc1900000c8068080147500214c80dc23369400202e07d4003a67b2280078080078d10a8f880fe7fffac009c4fdfcc006a2ba10000b0080008308001a50730a10138606f700034080a4d5000678801408006490649a0802208025930022bc803204b868012c0ace20004c,
  0x800985219a4883f60e82dc0258080049300b2f4824c0800443072254803403c6e40024080010108003df02b74d000620db580018ca21680038a0f598001807f8680004312b10001a9115e4000cc288dc002208001f30889e08018080032908004a9008c7100562814ac002e81b6b8000c08000b35b9cb0803008003372c4ed0800e0802bcd03b32c8058085294b000054803e18b648003602593401b0053fd4000a095628003013a1d8000c06351000361beb8c030008002570231b48186085cdcb000108833630d9ec000e20537000be236fac000e0801093030628801008005e70204a8800e47b0b4000c033ba40010080030104b99c806e0803703010568802a08005c9007d74800c08004c10034dc802e3931e0001e08001c9027eac8014081fa8700175c803c20e43c00a0080102b1b4f2c812c08103e50039e48032299fc801ea,
  0x8000ef08001a3226b01005c3f8fd801d20800191014dfc823009cdf65000014808208003d10074408030080023bda5e608090089f400056080df990011748016ab3d08000c5f1210001403c748006008004c7083c1880a0032a48003c955170010a10b76c00100c2cf4002a174c1800628095e401601139ac00740802513006e0c804c041e8c008c08086870001c48402081da230001188082067ee401ca080597b00413080f0080008902edf08018d993a000467eba9c0012080051b05ca3080441be7b8000a0800be10042e4805a0801949009de0809027dd4000120806f3d00030c8012080049d005b38800208013d910753480040728ac010a0800043080005354b579001c080d415000120807e08018c703d014801208002ef1aca00806608125cb00078c80a80802ba30188c4800c080127900213c8062084b0c50001a8802a08000e903269c800612158800b4049ac000e4,
  0x81d42b00097c81e40832aa3000264802045331400780982e670000148084080041900ce3c803a080019901ed98809eb9e4b4029e0807f63001f80805a0c1c5c000e0800107014470801608047a501b414801e08001a30ca81880380800bc30b6f08801202c85400e813806c031e65c088002c029cb0006011cd700006cca3dc00463aa208000662514c005a1b76c80032366604005a08099410019a0800a218ff4003e59d6b000a608282f70000848192376c2001ee0d14dc009a08015cd000c9080240800e5d0021a8806e0838cdd00007c800a09bb455000018801a0827f3b000e9c8028081317b000654803208000ef4a2630802a0d333c00420e3ed80174080b579005e10819808003df00e300813c080045dd5cf488074130e2000180800277041950808808015b5012a20806e0eb94c002202a9c0000619404c00b401bc9c0066,
  0x2676080024c529d000180813dc9002920807e080266f001ef4804608030370527b880540800d0007e0800445024864802c0882d03000074803a080afa30028c8823c85b19003ca08009ef064be4803008033b900099c80080814db5000394803606898000ca0d065c02845682ec001002fa24006008003cb32940c806608112a9000498802614d82c00220800923c853c8806008001df0209b8800e019ea40090080b66300041c80a008003d70118bc80020801ab90022888004080093504dfa08012080094300d6bc8008ae084400660807fcd003620804e0800407006784803002522c01f608001f30c0eb88122992c6c00760801d7b108cd88024080003b1af10080920817cb3000dfc80300803119000544800a10e048005a080fa9d000414830e81ed680004137f7000440a02757000008801646c50c00c8081228d00100c803a2b81c8001205805c008a01eae0001a,
  0x804b1f00b158801e37d3540022621048008608004930e2d6c801678b7c0010e2e9e24002c028eac001c01bb1c00440829ec7000334804e08011c5001010804608011630fe61c803c08031f70034d482642cdb34017c4534f4016c081362500015c819ebc2d280248080de97000248800a0805563004bfc80200902b400043b92d40018083c0cb00018c80082d508c00126e664800900804bad000388809c080078b014db080a608003d111f9c480324925c000040817afd002598802408007550260d0800e7e7f4c002a1d8a8001e0080027700c940815c01b208001e080629b018bd480828d0948009c0806a93019e9084021aba1c004a08001c9274c8880101efca8002a080543b02ee24801e0801a8701ccf88050080153d108748800c081ea01000130802e08000717b01ec800e081916b001b38801e0efa34003009e32400c60228d0000c,
  0x801763002350802ad53a640010075114001a210e78001ca49790003e08029ab015afc80d208000ad0d11d083d01745d0003c04369800082d3da80022061e3c003809d61c00220c4e3000320491cc006c08000d31840fc83e2081fd0300081080540828acb000318803c089af0003c35e458002a0ab57c005a0800ffb0b31f080261a7c340046080088308008a5001e1900a208006490050dc800808039ef000e6c800c08018eb01b29c8012080127d00605880460800d79009dec80a40b8321b000004801e080d643000368801c080047f012660800208088370006c480060800139014c90800c080715101bc8880160805ba300c4d48038080358f01dbfc83100828ed9000174807a0800017173ff880102dc918004e0d46040074080055d01738c841a0800b150019d080048f629800060e961c0006080025901e6908036a6ecb40036080028107dce8800208010af55fa14801e,
  0x9756f4005a2607e0003a0f5a0c000806bf6c001208013eb02b6b88036080157d008f9c800a0800ceb004f98809c025a40000e0305ec004e1d1a780142074bd40492080009708e920803e08059b1002b94800a0fb610004a0805071002384800c0800313042bbc80b20c48c0000c08007eb1502e88014192d0000300cdba000180dcfd00012096d0c006c076ce4008208942890000308002020404004808074fb00c1b4805a0833fa700021880061bdc9c006008022e508d77c801c08022db07bb7c803208007ed0101c0800a080006d08002c50db74500200803e290034f48006080065b0065e080540809c3500030883e203677400900800067029484802608003730d0408804e037f34000a08002b34f14a880020805d310002e480120883a9d000110807e08018df01e314802405cddc00300803577005fa4808808178cd00023480080716b40042080569b000628800c,
  0x125080001008037f3004aa0802a080010d04059c812e020750000a08010c92a1eb480080801d6900312480221f1f28002408005bf514500806c0800377070818801e021d4403bc0f90040024080157f08de14804808006ad6284fc818608015c5001f10813e1566ac033c08003a108007570055e5000408003050139ec802a14034000120824d3f000e34808408aef400360802fdd0005888042080cfa90037448018081b3890000e48050d95a4c002e3521e8004e080421f02b1ac8008080022d043f1c80343a4e140002080028d010c6080960831301000074802e0801aa72134c880020800821aca08c804811d4cc00580800287008ba4827e08002ef3c548880ae0819bad00073c800a0804d6b000858806c08002bd015c908024642978064eaa78f400420801813043de8800602d7ec002c080095f0022fc80163f9288000ec51a1c001e08008290050808028080084100a350801a0800a8117b6648054,
  0x8007138d42788056080cbc3000424803a0800dd327b1788042080032901b57c819a07eaa0043cafb49800680800347004598806cc1a0c000520801a1100360c80020800851011368808208001cf0568a4805a08003a942dfe0804a085b7c001008072f500054c80180850d5b00018c80f6afbff00074080024102cb788072080036da0589c80040800b57001e548078080357b01fddc802c0806449000314802e221748002079cc28000c1319c0002a4d73a4000a08004430a55588102094ca2f0000248008080155f034544800a0591f0011a080025f080083300851500800805381026624811a08967800340800185080019900a3e1000e0801f7b04681c81da1d519000fc34c1180360086abe3000058802e080d5b900219c804208008f50370c8805c0cdf400028b5be10000c03808800121061c40030080003d043bfc8044240ae4001695fe20002a375024008408202670002648062,
  0x801529047880809608009071a83a4827808002b300f764824a1c4df00012080307102022c802c080349704acb4802e083956f0004f8802413017000188ef3800018419bb00042bb4afc005c080125f09c004808e8aeef8001e080015d0c2e2c814c080686901207480420c18e0006c0809e3b00ec48800c03c91000a8084b08b0000e0807e08054e900124481980805b4b000c4c80a80fcd640028080019101da2480180410c4007208005a74c278080240b2ba800363c9b1c000c080002508000ef0f7fbd004a080044f003c20825808019490f4810808808006df01626080140800061080007102be5902b20dfdcc00ae0338a800ea04999c0064080d5b50029ac804208001751a2998801208022390093fc808a0808f9f0005a08012275e2c00241390a4001e58eb280030080444500091880e69ac76c003a0814765003048800c7bd440004e49f05c00140800de7272fa48022,
  0x2304bc00e8080201100218481f8081ba0f00090c80da080451300df10817a08005ad64af3c821a0841197000138812609eac1b00000c803e08002a500dd20808a059be40048504244001c080c1c30003248038080058126579c800a833ac00020119900000a11144400a81988940056081e3a90008b08042080037106c76480160800c2f4299c080303e8e60002c110e7800460872c3d000054801808029e30006248014091354001802771c004808012d101d5fc84b45fdf6c0018655d04001e6b5230005ab12acc001e080023b08006ad00a1a100c80800dc7005d1082d00804ed1000950816e51bdc400b408073570173d4803408066f5001464801209eb200024100001f1eaf98800608001f75de904803c03e10c0008080c4c9008cfc802a080fc4f001810802a035114002e08014bd008c4080025fbaa4007c08002e30086648068082704300007c81f0435f24008a,
  0x294eb800060804b130205bc806e4ab1900028962b2000900800029100004f202c81008a03e6c400200802e7f011264803008017bf157e34804c08000a719421480540800cf100eb2c801470e8e4004c082e525000b1c80606c71ac002604c4c0001c0852f27000168818e05c57c00c036ec8c002208363c500010880307a1e2800c8084a8d30000388010080044900b8988024080215b045c308018c6a4a0000c08001b7010248823c08140530001f0820a05f984023e01cb00001a5de1440010080ba250030fc800808083cb0013948010d9e534001a080546d0075088022080112d091b6c8024080055d0049d4810e01c7a0005a0808639004ca480184cbf84006e0805945001460800a080036d0c15e480182b03bc007447276c0090088c00b00007c80700807faf00038480bc0800257016c6c800a0800e3b0142988068080463300f778810c080001f16a94080540991c8004a,
  0x1d4aac0016173760001e080111501223480669511c8001208128110002c4800886491c0028080017f08004a9027c55000e080032b51a82881fe080394d008c8482d433c15c017c1767dc008e0abcc0002608046f900ca04800a0805e2d00306080060801d69031cd4809c0801387001464803009bb14012202b2b8000408002098d1470800208294dd0000d48010080006b022254802a085ab8000c080083f0204608030080024105d0008014082a523000088802e2cff7c007e0802b13008880810a03c53c0102267818002e080012501662c8014088959f00002c802409ad9b900001483907328740016070e300032080745d001ebc84fe080006508000710737b1006a080085d068a0c802a08021b3003408803008000e50c2b088038037588001c5828400006080079d064d948006648b28007207d9dc001815ba0c004201af1000180801565025aa0805005bac00034,
  0x5b41bc00040237b4000808028670316dc80cc080094305bcc4800408008bf007644802c080496900c50c80120800a21008a20800a08000471fedd4802c080052901a5dc81d204cef001a68d568400940ca1ac01d06bb5ec016208157e5001438801616a45400020b81f800520800827008784807e080035f00e8f8803008002770cdc988014024020007004efc0001408000ef09dcd8820216914c004a04ec80001e08003c7010a6c805a06599000ac192828002606691c0118080a32b002bbc8014106994003408009ef00189c803608019151b384080308d4920004e05616c002a0875ccb000030805c08006cd019a1880600812b11000938805448365000f4236c5800e00801e4f00189881180231a802780b5d1a50000088054227e60002236aa64004e08001617a5800805c08000650c06f8803008030a9000de880be0805f1101e6548050,
  0x80a49b00034c8010315984003608122110004e0801808025f9007110810a080a0e500361c8036059a50000adaf5ec0056568d90001c23da6800a80801087000f78804a3576440018080037702a3c480420801acf0050e080a808009f500c1f0803a0801d99091b54802c02d2b4027408000a701b804802a0800283014238805608000ef031d6c804039a4ac00501e272c00b4556cb4015c081af170007dc80122a3ed8005e080095902085c80240802e2500b43c802a7784a0014a556314005c0801cf30023a480946313a4012e6f41b0000608004c71d47b4805401e48400408b11e401400800b890037c480ca046ed8013e3868740168081183d00426c8020538bbc0046281e50003e090bbc002e75595801aa4a91b4027e0801b6b0315588012085c21900008c802208005118326208038024a90000c08004430cc5488042,
  0x8000e3213400807c0844153000138802c0e531000f4024cd8001e08004cf037bb48092025e080004306d20000c0800e7d11aa38801e818c1c0038744bcc000a083e50f00025880e00806d61008488805409872000100800095024c00801205bd7c0026080015157ef90801c3a5cd8005a0444cc000c080a23100495c80800803551015c44802a892bc80052080f0f70018b480aa0803ab7003740820a074f9c001212267800060a0b5c0004080202d00723c80120801b3100e5b0805408003050d8078803c08020ed00981080a40801ce10060e8800a0803a13000b4c806608001e7007ff880484f70e8003c35b680007e0801073105e1c801a17be10018094ef10005e199f4405a80800a3d059f24816608115630001c8800608110c50001d4801e08002a5008730801a04e3f40082536ad8000208008330aef8c80300806e8100f97480460803865006978800e,
  0x80018504d84880640800bdd0028b0800e080232f04d78c8082239f70001808005ad01164080140800cb5004a78801c0800c4115ac20811626590c04380517b4046c080081505ebb4800208017f30021b880160ffc0c0026080103904cdf080100800049080090503d2310002080804700b1bc800c0806b0500782c8028bcbf2c000608002bd0d5c18802408000a301e3f0800808d1195000080800c84404800be08001c904d43c808614b1200052080026b009b64802a08005031c477880128b07f40044080023306dfcc800a080010d010f08800209235f300001480160a94b800c808006bb005f98802833de78000808047b1009268809a608d24027e089090500003882a01a0f38018008005f34883d88222080179b295924800411b3ec002a0f53e8001e080063d0065f480540a2aa40062080041b03ac90801c160ff8001e096a14002a080010101c968801a0804c790004e4802808014990a182c8002,
  0xa06af8001205cb0400700d986c0108080262703401480de11afa8002606f6dc0202080099b03bf58807401d0f0000c03aa4800180b94b8002e08046d303753c803208005ad5681c8809408000c104fe0080f203979c006408030404a008007275fcac4800604de18001208f75c0028080007f08000e30810e5003e0802ab903329880125b072c00540800e87006704802e081603d0003f080380800455a2ae80805815d5900026080077342c49480280800f4700369c8002275cf0000a0801e2f001d1c803e24ac600004080063d005c28802408001bb020e5083bc080bedb0003988064081b6d3000ff080360a4a6c00fe09eac4f000008810003b508037402bb4000820807f87004944801a246848005a08098dd004bd480400801b250147cc8002080a475003430800c08021a10c7918803c080015108001f700d4c1000a7de02c00060800305013c20815008146870018008014,
  0x8005510062b88024084b5b7000090800608002330146dc804e063258003021f8b8001406ff40000a0824d870000b4804a02aa78005801b708002a0e35ec00060801885000bb88090080085f006dc88014226ac00040080006b0800347037bc10014080d15d0002c8840008026cb00a5d8804208033a3004dc4800608001c9013428800e0368fc000c08024af0027c4800a5328c00054024ca800380297e800281f81c8002a61274400440800e6b05c0e480b2080082100a188820c08082cf000200801c080004347c4a880141e00a0005e0808b9100c48c800e08003290f9f68803608002cf083c3c800608002511063d0802453912800280800871136c988038080614b008ea88040091c15b000018804e0a472400a2080e8a5000138808ab969c404ec08002f99664d48044199b8c005e3929880008aa99680042080e80f0050bc801e080008908003c701d6d900a612f9b40032,
  0x836f550005f4807a8057f0011808004d510158080480237900050042e90010e080e2af00400c80a8038fcc01f808076730003dc82d608004c1075b48820a1a419c001208045f5006d10800408051c1029238801e080281301056c8012489dc800320e794c00765535480012028fa40042dac1f0001a0b2084000a0fcdc8003c085ffc90000f0805c080c59f0011d880e21800007834e94803c081f5d900011480060800463005c10805608011d70062d480ae08131390014a881a40636e005460800c5b00608c8054080091d06a204802a08104990003988040080042d01ae08805a08062dd0013d48056080013301a8888016080031d28146c802a0a22e8003808959f500002880042f70c0003c080006b0f04f8801224bff40078080496d01c29c8008080052900535c80ae421ad80028090828004a084dafb00036480180cd91c006a08005b3002d6080420800c071ce39c8012,
  0x3afb0002c0800b9b056468801e0857ad90000ac8048163d0c0066b7fe0000060c278c003c080b047002c2c805a8d9dd800480831e9b000118802821c43800aa0d780c011ad833a003b4092ffc100002880280830023000168801e37a424004804d214005a0800b7b1e9d6880840811e730019e0803c0801993098a488008a8aaa800125ddc0c002a080329f00452080880800b650056d080141c34380018738bc800a208017950071e4821c0b3edc00221d203800200800269024428810c18342000600802225022aa0805008017b90011c0800408032b7026b68808408003d1106cb0801208d54d9000024866008000a302259c803c2ab4e400264baf58000408013d5001c80801a03b3d4000c080004f537d848004054f840026082c5690000e0802808000c1204e708008025a8000220645e4002c0800f310d45f4801e03c6f80082,
  0x79c4bc01b001dcec00a878fbcc0078052a44001c080007108002ef1229050002a54f60000c0803ca7001208803a080015b1a2df4806e34e1a80048080071f1c9178800608196b70001ac80181ba234002803860400e41c7ab4003008056e70003b4804808008cb034a9480900a40ba100000c813434271c00a61a29b00216af75a4009608a5b8051c0800d8b035ac0800e0801bc500f92c80060801367003868802a2d94cc001208001371cba60801c08000710b1a3880920800bb7002be48006080cde70036388028044958005408000fb080062f00f9c1003208701e100002c803008275c500025c80240801c3302834c800c096bf7d00001480165526f00008080050b3161e0801e01f144002808065570003fc806c08007c30195e4800e08000e308002a5040b21003460ea180014080489702b99080186b23a0002e080ad050049ec828e0800c1109f7988006094aa6d000024805a08030290204a8803c,
  0x802acd0018f0800608036ad01deec801a080095f7aacb0807804eac00030080146f03196080180801885010b5080064d3dc40024080006d24e0ec805a0f6f08002e17b95c00320b0428004e2012a4001e080006108000f12485d1000a059acc004a08005290086f880dcae5070002a09e7fa900000c8026081731700017080060806401001fc4859a438d30003a0856f7b0000b480120802ec1000af8820008001a308003550186290160080009703bbf8801204ba1400720806d31000210807808034d3004c808030020ca00008080055d2b70508012232c3400180801a6b00623c8034080041b042f0c809012702c004a09894730000208024080031300a498802808001eb84c5b8802c124af00034080017b0321488050a611b8003008026290008c8808208002a50800305009b7d002a08002ab0bd39085720800de508ef2480c0064154001c05267400960d393800063f75fc00240859cfb0000b4808c,
  0x805b670049948024a0933c018a1483200122080158300298c80040803cd100762c8042091b71d00003080480800527160080808c0800c91253a78801c085864500003080365e52c4001a046e70000a0a33e0100000c8006080036d58d0d0802c0800905001f288024094b500102080d39300719c846608005d1010b0081ee080091d0cd894800a91aa90003ea3108c0040530d9c014a080023b006d8080e00801b37037840806a0800b7b0017c4801a08492cb000478801008019b513b528800e0e6b24006408208c70004448062049db00006080042700739480340800059027ccc80480bb1940044093469b000014800c080290502faac800650d640004c08057070058f880c609c89400d42c67340010329b140008081f2f50007dc8040080486d021fcc82a60801a89000bb884bc080208904020080422756c4000c08084770056f480d208000532673c08012080b2a90009fc805008d3940046,
  0x808b090048608002080009d2c4b748148d842cc000671f4c000060800b5700b52c80cc081179100060c8006036c900032080011508002ef00f425009a08012af0258d880a870a95800de08009770a2f84813a08004c71cede881bc14db0001380804945002c908010080044f015090801e0807183000564803c080061127da1c80260800e5714baf0828204be74002a0805b1f00b188808808002f93ca4e8819a08001750924348034080001f080002b33bcc5000c03abfc00086a615c003c98fe540012056258009a080a7ab0051b4800ca425840012a44b5801ce0209ac0114080103d008034801e07168800441f40b000ac42376800900801709000d0880f8080159b002ee8821008030d10032c880ac026e5000d416fa48004c0c981000626e560c00180804b07005c2c806a08001674d4be8803808000e31735788198082c82500024880520800eed00dc2c80621a41c00042,
  0x3b57c00c408000e503db54817c080d12f000ea485d602368000c408003d118a158806807b008003a06a6440020031dcc00244fae3c002a660aa800340800305ae00f0800cae772800ba08000955214e4801e0800cfb3ce358801e08013811340ac80680ad66c002420d44c00040801acf092b8c803806ad24001e0997a00004bca678007206531c0024080022d02d204807208005f301c6c880060801e01000e048012080c9e3005fb88056081740100023c80100896cf70000fc806805d0dc002a08001b10800655015519000a080444500056481260912d0f000048815008003010115f880088d1da8019e08040610027a480a6080ad650019b080660800e9b0015cc801208165ef00036082cc08003ad0987c8801c0e39d0017008002230535708054080721900380881620803e09008684804008000fb08c8a4801e3fa5d8004408008cb035980808a34d264001e04b4700028,
  0x8005cf01b8fc803aa8ea18002608021e50026d48034080a5a7000e948048097122900000c806e0e5a48000408003e598676080681fd230000a08003f5006eac801a08014bd0722c88072058f3c00b20800593013380804e777c5400060800af30067688036103e9c000ed71b50002408024790d14c88022026f6400e40808aa300af8c821076fdc406c2127dc8004008150c100085880060807361009d1480380291f4000a255798001a08133bd0003348090024cec00121d5c30004e0aca44001e080004f0efe48800c0805d3d00976080a6080b3450004148020095cc710000148028080000b175c14c036af4418008c082f04b0000808028080067f0064b080965d1f14007403f4e400040800043071c1c800643cc68000e08009ef006a3c8004700dc40074080130d014a34803a08006111f3578802a080188f0ac44c8012080a5e9000810800c9571980026,
  0x502800018080258d00111080260800be1001724811a32a35003b2080448300198c82a6081a200020080be9f000820801eb8a344000c0803c6500096480120801b55139688808a080118d02335480c409821400800825f3300040480fa7d28d8006c080001f44e80080c602793c00560ab09bd000008801e0af3cc000a080319906dab8803808003e5025eb8807c0804db1026a308074b4b6a80094c37e00000c0800fad00115880fe08005ad0143e480b802f5a4000c08038a704fd1c800c49c854002608b60000b40b8358001e080037100b98c800c0e36140048019dcc0054039c44002408001a501ba34805a0800e3b3e2390803008002837f0090801e08012fd0174dc80b208002ab01f590844c045c6801923122e400480800551017f74803a13251000480800f7f014f40801a3d3c7c0040080055d51347480360997e000723f36540020,
  0x80002b7ec23882bc080149f027270806808000a744d8c08054080015b081728801c0247200170081085f00038080ca08004cd08b614816a080166f007df882740800511237d50804a0800fad0016ac8054084ef310001ac80060800a8b0018f8807608000971603d4801e1e2640003e09f6740012659f20001619dc4c001851f2c4003c0807ca3002dfc802c9e917c00100803145005e2c800e080189b23a21880760206ac0078080001f2e4d8481d0080958f001814802808001fd08003fd00897d01be080015100df7081ba080686b003294823606503000c4089d415000048804e083acf3000174809643ac400056046c7c00181aa4f400c4080015d0701dc804a3c75e800282efc38002a01ed8c001a080188f0029908018b91dc000121d86940048cf21bc00880801537209cac80081b84a4002406be0c002e0ca5a8004e1b906c0056080dcd50018808100,
  0x801ef7000864804e080b9f9002fd0803e0800ffb15be24805a0804549009d60803c08001a56d8808803062031801ae0801c090397ec800203b248001c08008db01ca70803e4c87b400d80801f99004f7c81c2092c8c9000040807e043cfc00dc070fa40090080134905d48c8024080181d00144c80080810259002254808401973c0006152200000c08099af0009c880120c4324001608693e50000a8805005d32800a2080316102bd84807c0b658c01c808138950035c4808c1997d4016208b2a710000708106cf4b6c0066080063db87c5880a808003d1034b4881b608011a50050f480b008005152d91ac829a0800fa102186880400b6f8800060de06c00080802bfd0061ac800601b68000180803e3301d6908004080179b17b728801408004cd22922080820800b890a05fc80620804e8b00e3a880283ed16800502d453800ca03b61c009608011390045a880a80b28180068,
  0xa1ca8000c0b707005e808001850569c080be08030fb01c4648002072940002e080040f8f945480180874ec100002480060801e250d91e8808c504290005a08008510073b480180253fc0082080025f81ed48801a080052f00c9f480ac11e14c00120800455004998800808004e115efd88054080008908000df3692c1003a2fdec400300801a6b1c3524801e02c3700042083bc4d00018c80da0800653008f08800ac04cec001e057f4800482ff2f800e0080455303047880220ba27c01b8544a2c001621d698001822d8380006080074b034e6c80300815e3b0004d4800c0508ec017601cac8023e08004d50b26d4837828959c006c51942c00143d4234002a080ce7b0001b8801662985c002a08009ef0022c880385fda48005e037ca400080800655004a8c8052647ce8000805d3f80066ab919c0042211df80016,
  0x1d5d400ae03477000081543c00022413d0c0032080afbb0001e8824c1df9000120a990c001f6bb5ffc00065e795800320800eb90231c4802a02ae9001980d7a20001e07aefc009a08200470003308002207994004c08216050000b4801816a6dc004208002e32e13a0806e087ec8b00008c80f4080169701242c8036068910000e0831ee50004fc801608039eb02cec8801e0800e4b00708c80802ee2140048081a1070000ec813c0816d8d0000b4803008069a301a22c826408024dd000b7c82ac080227500168c8074080060d035b4c813608016bd00a230800208312c005a096878001608090df00923480082fa874001e025f600024040118000a0801d7102424c806e0802b69001d78800a08049190008dc802c08c54c01ea093a98003c073110000808003a10be0a08054044128005e0ecb5c007e20c700002c,
  0x809cc100f0ec805e0818cfb00015082720876195000124816c17efa400060801a7d133608800e08000f1013ef480ba05a8a800b40801cb500c1908022cbfba4039e08017a5002b30801208000c508001850745c5004208010b1035d088004040c200008155db0001633f2f4002a080156519f83080560803aa9000d848004085c3e700006c80380500b400480ba10d100000480f62e7e900004080121d07fab8802a0806a6900635480060d9698000202c3b4001c0804735006edc80b64f0ca0004e08001cf00878c83900801da50150c4803a0800ed124f9f0801e125a0c003eb680e8001e0aa50c003a08001c90800287048cd9000c677c7000120375b4003c033d740012081d5e50002108018a31b80009e701cb4016c0800d0111e17c815898e2bc005e08018df001500803c0baac800241a39400066092dbb300003c8050080152900193c803c15020c0058,
  0x80b8bd0014148016034818004e08091c00026df648000608023bf00f01c80424b54b8007e080794b0003ac801c45cbf4007408008f9003b148046080130d3030008024053e08003e01c3b401d81f3674002cb0c6bc019c08004c701449c811015157c01ea06526802124e79ac006c0800191a8a1ec80040801039014724801243f6e00008331f3000761dac0c005c3dcafc00e81b363c006c08024fb00c1d480c0080075170601480080800e2700b324803008000ad026404811a080337f000460802203f48c004aacf9a8003c8b3f10001e080158f06a12480487d7e5400300281fc003c080300d0039a48010084f16f00009c803865020c000c0802795001a24805805b98c007242855000e603538400060802173002a58801608077f9007eb480480864e4001e08003b906b2e0800e2582ec009c,
  0x802773013ccc805a07889800460ccd44004a1b46b80072022d9c02b60800b6f00b208828a080009508001010236bd010026a38401ce0460c8004e081237f000984806e080004714c2a0801003db000018028cb000660800af362bd1c80545fbbfc00445b2b44004e0801139013ee8801805654801440842961000080801008001c10337e08024080011b018d08804ab4655c000608006f7003778801207a8fc00460807e2b002bf8819208001c90b39ac80624992200010050340001a08086ef00925480846646ac00fa071f10001a0802113000f5c8006136d30000608078dd00364c8066445ca800ba107b340034040e840020080768b0037548034cba81c009e080552700036880c4065f10016e3d4f7c006222bd900084437938009a19677c021608006a300d7e88110080275f00083881ea08007f702ec448218,
  0x8025f700acb0823a02de04002c0801a7b00518c80100802fe704c9d4805608002d7011b288330080154900426880180b0ea7f0000088180d4fde8011a08057ef00c10c802808003b90113dc802005b5ec00420f7720006a08864b900002480500807c19000fd4801c091ee250000248024080031323dc6c802a0801a17003d68800801c25800dc080008908001b70403b1000c1bcc18002c0467e0001002490000480801273058a10800c08009f5004bd880440801e25012050832808004cf057a808018087ef07000030805408026f504d6288164090d50f000020801008000493dd4c081d4080032b005778829a080013310f224802608943ed0000f8801208020c300f35c80120806c830015d08064d87de8002a2a6d2c003c01997400120261a8006008007d30849d88054087d500014081171d0006e8804c0803cb5003f3080380800bcf04c40080186b4dd000060801e4f05f3d4803a08004b1005d308014080ecc90069e880de,
  0x10499c008e08004cd87885080140801993000e4880062b2254000a39c5e8002a0800bdd0084e480200f54340034079f5c000608000a708003a902bf21006208043a50268348006099a90009c278878024c0800851ba8840801e339ff4016808000b3052dcc800408012790046bc800808009eb334ec48022080b71d001cc880500820a25000b78808a0801a05000ae4826a63ee3002fa08008bf01a83c801608007373a3d70803c0801b55001b1880e46dbc90000608013ff001cec800641014800060800a9300f8ac80780805b0f002f1c801e467b20006808000e545785080fa081d27900054c801208018a701e3a8801401ac90007071d93000440e97f800ca0838b73000324804208035770004b08030163e300024ae63a8004a36216400040472440006080157d0015c08074125e880006341804000a08000670800095208c09008a080417700117c80660237a800e4,
  0x8001a50e70e880a00b3d7800063a13f4002401ecb400140fd544004c255bac001208012fd017760804808002ef005370801808c8e0001408081050125f880280800e5901b7f880120809f23000354813809a10af00000c82ae08005c91a36c8846208007db08485c80161bca0800240801b911c674080120802d1d0027e4802a08004091ec378800c08002dd0776108050da9cf0000c198a8800061c23d4008ea194300038091bac900002081120801aad0a1b5c8012b266c8002a0930fdb00000c8044173fa400762219d0001a080210d00097c800a0800059080042503f73900300293b8005c0774d000100d179000669c2d84000c0efc3400180812b110006e4807a0301d8009a0629c4006c5401bc0006054f3002ca08008dd02eb54803c6ff29401ce042558032a080003b1a35d4c02c080016702845c802476c0540024,
  0x803c17044898800eaa3ec4001e04b290002e0298bc00b07a01ac00040e10240032080560f01f2b8801e080041b004964800615662000120512bc00040800265189ef4803e0802653000e4880060802da10073dc809a0886d4300013880c2083e04004807e374002a08008ef02d3d08006948fdc003408001b7080062300c6850020080c61300257c804208002a170a528801001cc68007208023c903837c809208791650000b0803a098229700000c800608001cd040cb08068080fc730021a080584df490003c08002cf080039700cbe90002026734000603adf80006080010f2e4af4804208006490597b8803c08058bd012ca0800a08006b9002904807a0800a85004e58807e0802f5105e91c83e4082a33b00079c82400800e5d072434808a08003a104624082dc08aeec3000028802a080a28b002f3c803a0800017080035f21ad41001e080089b107b74801808afcc0012080132d036270801408af30d0000b8805808134b70013388020,
  0x801741001c2c800608007bb32898080300803c1f0043e08056c7432400420243b0001881604000763e331c0120d56f24003e08007eb02c4c8808801b168001e0809917007c5c801a08002510189b880100530e800bc684b0000de08f2c71000014805a08001c90b4910827a080010d2c0dfc83ec0bf164004008005fb042e7c801a08000c77fa6b08028080031d1d58c0800e0800cfb05bec48046512ec800620805bfd016634800c0800fd300115c80280800f592062d48012364188006e080092f4589cc801c02ada4005a080008b080010d092701000e080c767000d54800608007cf006b78803c0814c230000e080b408039290012f8806a08098f5000b1c80120e58000038030410000475f9480006082ff6500015c803e080019108001cd031101001e86da94001c34d99400562780e000040477a800320c8734002a08006bb19096080ca035fc4032a0ae9780408,
  0x8004b10053f48032090dd9d000038805a15376400360806949007a388016080064702ce7480140c777db000004800602cd08001c8e2030000e08009436d7b7c8024810a04007008230f90012fc82244bf6dc01120800185080021d028b0104d00800e7502a0e08010068c40000e08701c005811f664001a8332c0009c0813919000638804e08008690e5fb48010080027708002d7005e5d001a3ba488017208289ff00018c80e00808ff900287c800a1000011080005935aba1000c04ada8003c022fb0006c0fc9d800020825add00033480a20800e590d5d108102082aa570000dc803a14b9680002080046308005d500797d005e080003508000533fead9001808087bb000df8803e030ebc001631b060001408a3df300008880dc08002f5034d40828a3bf764014a08000530915f883642d4bf0000e4564cc003a0800293646ec080600815c95001500800c08145c9002e68806201f8f400460804f810004f88006,
  0xc79bc001413fc3400880809c01004884803e080d8670001b8802808006cd02f508804e23988c000647ade00018080024b0724508278083304100028081de0800bc3025f1481b273a72000600823d71000260801607b354000816bae401f0041d540032080092f016e208024951488002a76e164002813bf9c002403f9b4000e0800335008d1080060969440022080bf71000480801245cdec008c080e68d00035c802a0826b570008f0803008335b70007308058d29120000c080059902b458800c080044f045b7080140801e4d006878804608c824b00002480d408015f70072a481eaa9428005280805623001bf080627302a40046080015d080027700c661002a080076d015e9480a80e490c0050083b0770002a4802e080205106864080c0080002b2592c0805c080c3c7000188803a4409940086080134f0049d8801c064e900012080006b0c1e6c802624d9a0000a,
  0x31377c041c994e5c00468e33e000300800907134dc080063d488c005008003d10a10d48016035ef8002a01b21c006c08c2440048021bdc004808060370202d480125ee618004e080092b13f3bc805c7b5224004e081a747000118801e02a40400461278c000cc1b184801b85dc26801b6080494500320c80060870de70000408022a43b2c002a08000fb02e09880360809d27000d1480420826eed00037880620816105001e34801608006fd0025c880260831f27000074804e10000952319a0803004220004aaa609f40094080006108001a52d15cd0012080668b000c60800669cdd4001e0d9c68001a0809a5500114480e808024bb001e0c8042080444501371080140a5968000a131afc001a9bd0a00088080538101b030804e08698d700002480067d25180096025e2401580809fc10006ac81ecd7c8dc001e0ed7d80016,
  0x4d1980070027e58002608008270931848004450bac0056088ce57000028803008018491470e880a201aedc0048059224001c0e31fc003608adf3b000060801e0806d3f017d9c81704bbfd40006cba118005e080260b00df44826c09d0cc003a080335f032cd080e4b2f2a8016e0802a2500de9c80920801d690057f881d805cda8003245b54c00280d824c003e524d68006a08002ab00a08c801e08007cd236388801e0800035080016707fbfd001e083028d0003c08044080f44b002b78808e08005ab81b2bc800e08000e3080031d045e01000a0800a578cdfe480a828398c000204119800cc09af00002414f4e800d0b397a8003c1d29e000b00813dc50001c080480806899015950800c08000970800481064e990076080db6b00030c80ae0800d8500fc908060080007104da3080500801025008a70804e100001d0c508482b803179c01186bd54c001405d9140094,
  0x7c1e8019a0800a3d013dcc80060801c4f001118801e080134301d35c807205c36805a0092fc8002a08019ab000dac803c0800cb915287c80360805c8901c97080580800cfb0066c080080800071148430803a08001cf01e684800c0810d3f0004ec806208000c107bc2080220808fd5001efc802633f590000c03e54800280800bc3001ff8810202eeb400300a2a5b100000c8006034cc80024080008308000ef01c6b100020808cc500077c8058080051b0fe754801844d47400560801a11011c6080040804f0700112880060820a41000744802c037a440024080a09d00ab0480400800fd300a50c8122080114538f2b88238080acaf0032e88228080260f0375d88006080689f00c2c480020801b9d0060f8804c080139100fcc080663d6d64007a3f1f0000126a4104001201a64800727af894000c0801e490a22d4809c0801e8915142c80e8080a13500039c807418d00400dc025584021828f2040006,
  0xd137c00b00829b390006ac80700800cc72c67e4803c030ffc0258080249b00164480e408919c034208000595557e08042092d96d0000248024d6371c00bc3987ec0012080191b109d988072089dd400640800ae70083dc80c208009e3020c6880040806317000cc08032c277e4003c586c34004859851400300801af30397ac8076080016f0d86a880e608001d3080062f0080d500cc08127b700037480604cc69c002a0832fc5000290805208002330079148122085b5800540809f6d00040080b808501bf00009080e40800493316b18815e0800cf100bf2c801c080101f005d9c835408000590800137063f9d00f2080207d0fcae880100802b4b00a788801801b6d8008a080018d00d6ec80024765a000660801609021e7480220800c07047790804808000170800067bf07c1010209a4c400422eefd8006e080e0f300613c8028080877100036c801e08000c508001150cef7100501a443000180802327012f80803608128bf0000ec80a6,
  0x800757031c508008348aa0003c231068005a0801d4101534c805496f20c01500800047080006d3a361d00160806113002a0080b61e0d1c016c08001c13f9c84806e080ab7300272080246fd2f801f805dd8802200807a27002ec88032081f1bf0003dc800cd76954000a0861d80036080008904b894802408026cb0039fc8032029fc0016608000353e55b4819a4fff400094087ae4900016880663d254c000c08b83c008c02d004002e08003f10de6c0801e27cedc005a08153af0004b080e453b42800ec02de9000d8409700005a054f4c02a00256dc029408034ff003f1c800601dbd8006a08050ef008e14800e08001150108088022083d7c3000264801a558e50006a1283640032415c18001c207f000026b4350c00040a2654010208022b7041a4880300800f4f00aa288008080dc990005a8808e099b4c0084,
  0x8015650067a484e6080007113efa88132080bc3b00017480c2b3ba3000c6080c6a100391c803a08001a308001df0686d100022e8a4c0052030ee8002a04758c0006d3bbe80014157a20008208019c70013ec800e0b470000e2080220302d83480180c60b4001206e0580050089bad9000038800617803c002e1bc360009208418cd0002e480480821f6500007c80c4aafdb400480805b190005dc80eaa5c2400194293a08023a02eeec0228041a140052085c33500015080a808c460005008005574739c080040841e7b0000a8803c080501b0018c080cc08010a50090a880020b1a1c00340a56f2b00000c80080229340046080017f01a9a080440803d73001d988040a082e800ba0800071025cbc800c0801bef030624806e021110002a0800599005d2c801c0801073001194805c574c24001625a7c0018043fa4000f0080184d1bb2e08018,
  0x9d74c005c08014710156ec8016095bf8d00003080060800b99015324803c0800c9114dc3c803c0800e3b4039a480140800e21027bb4807808595bd0001f4800a0807fc9009a3880481d1fd800600800623035478811c4896e001900803367007740806004ef00004a080ad050029e480100802f4102174480c015606c0044080759d0065e4808e08071c30002588080080ae61001ca883844172e001cc02a5b8000e080ed650004ac801608005e700954080060f9dbc005c645704008208022db115b78802a07d874007408bb86500001480220802d1d02761880a812f198005c0806db1008950801808131570001c08042876224009008004e106abac80226dbe58001a169f1c001808ee44003a0800d3f08f700800c0800089059208803c0362d0015627bb4400aa318eb0004e036b5c00580800b510069b48084080312702094c8002080189d063f98815a0809ac300f4748030,
  0x65140000280802b4f0008d080020800cb308a854814a39c2680034080bd9500045080141d4878036c9672d0001602475c003208969ad0000a08070094740009802f950020891cb00001ad5df54004602d3c0012c023c58012208001f710ab94812a080044f0099f0805c08046df002558805459497000043417a8003608150f10019d4800206bb880072122ef4006008042550109e48030c24c44001c080009591e5c4800c39d41c00260800089b0f60881c60800151c3395480ae0bb89000b003ed7001140824e750000c8806408005fb005460801e2b35cc000c0806c5f0007d48014080143b07ed8484fe08024f701d7688198081ec4f0001e88004021e700024080001d08002330ac399005a080010130ef6480180805ddd00ef94800208015971235c080100837ab70001e08012080263500081c802a080025f013998800208032b3002ec4804c08008270042fc800c,
  0xc5308001e03b44c00481b93c4001e1b067000361620bc001e0e0ac8001801976800421aef6c0078080042d0800469006ed5004215eaa000b4080226305147881f608003fb0d473c8102390eb80008acd138001e081381f00067480ae054520000c0882835000148803a08049e100444c806c08000c1184aac80d4080321d007fcc803a04bd20002a4f0b8400780801ddb00174c802a08000650d28888014080023b3d9de0828e8a7204003c081479d000c7c8046247f80000c08003050143e8807235133c00181ad954000c1ba404005a080038b049188801808000c502e6c882ae0800eed0a1d4c803408001370e976c8084081c04900011480500800bdd1c7c2480124dde4802143572a000305cc04000480841657000090800808006fd0dbf2080289d1670007e0856e07000204801808005d103aa1c800c08043eb0008c480622024f80024,
  0xa62f000380245c0009a0801fa50e1c0c80560800ab50b75e08064025cf800aa468c04004202d6400028080804b0011d0800e03f81400760716280006081239d0017c4803c08020b1000984823009cb4db00001c809a2e7730009c0800e2f15e8c8808c187780003449f63800980805437007708812001a3d80270080479900c45881960800fd900eb8c8002100558000a0a8112500000c809c09554400aa17636800525c2b3c004a11824000042cb038002a080020b08002bd04b745000e0803f3d0033988040080094900d7e8802c0457d0004e0801981006f7c802a03c6800058080042575f210801808039af001b608242590c0c0148081cc5b000a8c80260a484000460bba7c00a24de1d0004e08012df0416dc80560807d9f0067b8800408004a300a92080f608003470d386c814a0805c29001920834216a9dc002444b674000e,
  0x1cc118003c0806fd300028080a817d5b0009c080127900e108802e2208e400180801ba7008064805608002930d5d40801e01b4cc000c080103d00e6e480760801549029b808090061560032001e02000100800025b61c0080660d1fdc01920a1af00114083013f00007880da60c33400060eadd8004c486ed000b408000c5506748804a08065ad0009dc803008008cb004ef480120800515009b50808e14f844001a0800de70036408046187794003cadf70c0032088a6b3000068800c08041ef0107c08016080099b026a9c80326aae70000c080de77003f288244818f10007418779802bc02f49001d60815eb7000c94809020017401c608044290181f8802c0802b6900fe008028080a3b700051080140830e95000628807824459800780801e01006b78804208005cf00778c800408133e700011480c0080010f14e02c8012080018d009dc8801e0bde640006,
  0x80252702dbd480ba08002cf0177a0802a14ce340046080011509f54081ca40ca2c0172081dcf30001688018080013703dcc8806c080440b0105c081200800053096000802004cc4000300800e5907daa082d40800fe900109881a40801a0301bc30802c080dfa3000968801e05c0ec0018081306d000124803ad799e80048c29088002a080149f004224804a080cb09001e408024080909500b408817280349c01702f4a9401de0800df30017e88014080082701f6d08022081718500185480329781d800ee0808ad100315c813208e493d000048802a0800a4900bacc805c491a1400061807f00036080015100fe14800a080076d9438f08024523b7800920894c5100007c8054183b2c0366082e1bf00013081b408038dd02f4a8801a0804a57006e14802208004c7007fb08014a0d218001c176fd00020078f1000220822ddb000084805c0bec1c013001dbec00ae080026b07cae88020,
  0x80ff2b0035bc80220800cf7001128805c1fdea00040080001f1792e0818008068ed01b5a0800c19ac2800b008002e703fb3880f4080019101710081760801877007b7c820851e46c004a08013ed0e3f5080b4081d387000148810208527c30000dc800a0816a9f001d10805c0800d4f046508804208004eb6c7cdc8016044688013408013eb0983e08034080003d1f28b880480800d551b6a68806c088b34f0000f0803225ff1c00040801069024fb48080080036d0041748030caa7c4021a03ed90008c0837f25000088801e0c17d4009a08014e301b498801e7b3e3400060815ee9000180805c2d78c80018080026b007b88851c08003df076fa080a608007b50099e480060800fb313a9888008080fb930024f8800a0d632c0042086d4510000608020c876200016080121d08a36c80da0803775015f40802202dedc001a1d6078000c08024cb00077080100800233105a50809808494a100046080d60800bb90014f48050,
  0x8084110023b880423188ac04d40800d6903ff84813e080085900e610801a03a95400280abab6700000c80420804f25000618803e4e353c007e0800b895bf610802a080722f001f5480720801345000c6881f074ddf8000e080ae5900226c8058080067f004c44800c03297c00444114f4000c0800de71df80c80820809c4d00a9508080080403f000bf0800c26d9e8001e36cd0c006c0d5d84002e08005cb28cba88192080170f003714800208149c50019608030a40380000c0800257080055d00800900420803feb0009148022080013308001670350a1005c08000e502ac0883a608001850b79fc80540805cd70030cc80f0079e24017008019cf1f23a4815c097807f00001c80fc080023b19b37480122b3ca000460830a5d0002ac8018561dbc000208df7bf000020802808005c9007770806c064188000801fe280028080107b01bcd8800c080010da6da00800602c3f400601cd5140024080062f07a9f48008,
  0x80011b08002f9080731000c4f3de8008008010af000da8805808000fb0f09d881ac057d30011e08004930f39fc80fe1c14b800660800b5100b75c80cc081ec7f00027481800803401020a74802e08d4b0d000048806cd314000048080b8670001b080140804a7d00aa1881c8080070900e12880343859b0005608ee340046043d58000c1000007080002b943e0100360803ba7001ca4804a082118700010080720820cbd00081480840805c05000c8c80580800bcf00858c80b632b9a8001023e998008aaf644c005a08004eb2ae910812608119230002348486060e280002089ddab00003480300809a910008d4803005a73400241fc0e400be06af50002c08000e510e2c881500805ddd00464880060858303000064801203bcf8000a0803c11007d7c80600811bf1002a0c803c24d01401e82437240094080f72d000a1480bc6830240022080f911000318808031733800048295000054,
  0x80150b040abc803c0800833027cd4800423147400141f6a8c00a20f7cd800a8081503500026880462fc19c00560803d79015cd0805408037070005f88160039fa8005c0c367001020801b4f00e7f48072080120d026438824c081736b000110829e166b54005c2b1e64001c0801d4b040b54806208006539538008016688f1400380804c1500030480160800061080017f6bbae90096080006705cf1c804a5b26b80028bab7a800240806caf01f0e080140b5b58001c2788800072025824016e46b3c002d2d3ea64005a080276b00c698801c08802d50000308050029ad0001e052064001e08c09c500009880460800b1527927c810a50fd08019e0800cf101822480041d2884011649991800d00279180054be0a4000560801c8b005a34804050637c001a049a60002a08025bd018a24800a08001330602e8805401e4500030,
  0x800a970f518080040853743000378800216c1440046092706700001881640801727063e20815608d0c4026455d6bc004c05d2dc046808005bf632db4800608003053344b880060816381000e4c805c081423d001dfc80580e039400d4aa525c008408041cb002b94801c08027af002cac801408a569d00005c80a8082d40f0009c4802a15d7500016097ace900000c8042080008b151da0800c19e4f80060306af8001aa55954001c080048b198f24803c0c555c005c080952d0067c480280802d3b0037a48012d1b728008a08002598e0224801e0802f5706a6f88054081910b000a80801a08007cd00670c80220320b800144dcf2000300eac80003c1b98a803ee080fc730009b482300806f11004f34801608008ef041820808a08ccac011a4c3c6800cc080138129eec0809621f564002420961c0002087bf85000098803008076db0049e8801c08005270413d08056,
  0xd0c5c01a61135a0034608419d50002c4802a06108000020a07cc001e0854c00046cc14ac01ca08003a9167ce081a202034c0254055db4005e080b7ef000b2880060800449008c7c800e123df00022080ace100036c800c0800acf04abec800e08022f7001a98802e080092b0034d4806cb46b7c009602e758001a0804b0700fb14805a0809ce3004f70802e0800b990574d4802608015c50033c880243195e00022074334005a2b9728008008000670a6ce8819208088f300220480de0801d990009088024243880005e08000b50fa0a481e808022b7071bac83f00800a1f00e5248076b58e58000c02dc30006c08000f1147978803e08021490b0374816208122f90007d8804c0230a0000c14c4480012039954001e08000133f24d88008080045d08008bf0032f9000611e37c000a08e179f0000188060a09038000c080013d01d22080a80676b00008,
  0xa174c002a080033730ae40800408001fd09253880a40276d00064697188001e22260c002608000b3080014b0353e100160d65fc009201f7f00010081de6d0003f080300805ebb00057080600805c090119d080b40800eb905a67880320801f8515260c807e0800dff002278804608004ff011ed4824202fcf8004601b8ac00440811a1d00312480940800d0f6c3e1c801a13ff28008a0802f510121048070088414900006c85ba076520001e0a4eac0052a99080000208006470074ec80101ad6b4002053729c002a0b7fc80022080d2790033248006080833f0030a880420800313006414800c0802fc300513c8074080006b19ef04805e08140090000d880080825033000668801232f7c4000610003a104bb98801c080001708005fb0c99c100322ca274009c080103d011744803608046450120b8800a08113bd00051c807e0804df90316f880b00800049746498801c0805f630114f080560f729400dc,
  0x639fcc0044082f8a900004c80c40802e5b00149480660cba48003081a158007a096eec004e0808335000c88803c08041770005b080360d1c1400280a43e8d00000c802410bc84008c0f554c0178080042561c20c8432052c8000e608004ff00c7ac804008008590133d4801402923c000c052384008a0382a00030080146f005c8080a00801c3d00924080861fd57c005a084521b00008080e2bd82ec003c080189d02a42c80a28c0400003203206c00160804c07000e70802c080025f00e548802808012cd039768800208021b51043d48004080006104395c804e0800bf5007b6080382cb570005402a8f8001008002ab048b28801a02a40c00b408030cb0051dc804e48d13000be080003b080008932e2e50170080032902cd948478080010108310c80ea02fbb000680800097017b40801e0c3acc0042218600000401fcc8001408091c1000650801e,
  0x539a002de080060d0ebbac81ea08e11000080800139018380801202907400700a8f0c001e080122b006cc0800e0803a27005434800608001516e2af88058080042d0d567880a408003b30072e0801048db00000c23fc58001e088554008a08039410079f8800e33f3dc007e7c5680003408003a10136c880320cc4ac000a080236b007da08012080064932811c801e0800d81615b40805c080033b040ad880820801247002904805a06b2b0005a155e8c015c08003f50b5b5480f20802b99070a80804608002e300bff4857c03054c00060800287080062f007531004808000350a0920803806e1b000ac0800dc9004d58801211cafc00200800f0d00eac4803a08536f5000240806e025e6400160d8b5800686a3928001e4af08400280800655007be480560e5c90004e8df3440078080622701f96c80100808e5100a0ec809e080246b004688805a2004640070,
  0x8000ad0172e0805608013910095d4807685c008002013227800d601c1ac0078080af13006bdc809806d4d4013e06544000fc3f8ab800781fca980076127a04005a08007cf00211880140800aab332cb080780800a8b0021e0807027eac001a6080012501873c840e0800b151ad30880460826b19000dd48066213d8000082c4110001c084ddc70001f880420521c4001e080ba790011e8804e0803623007b3c8026080038f17e0d0801641a5ac007e080022d333f788014483ec0000a08014450365f4801e15c8d000500803f0d001b10801e05fa0400281638e400060800a13031f088012092aad5000024803808045d9001a44802e0807d53004a588018361c68003212a96400a008009eb00a524811c34a3d40070080116318d7f4802416f38c0014080064d028fdc80d6099e4000681f53500052449f9400aa0801241000fc882ec,
  0xd48a2800120809ebf002d0c8092080108700dfd0801c0806fd70060488002080703301085c80180802cb701c45c80040339e4002a0800e870082988050415ec800541172800252a9d144022e0801c81019280807caaaa08001a01deac00340800d21103554804e080035b10617080f25a3bbc025608b740003c0c76c8003208005c000c24bd34003008006a102173c801c0bc58c001e155328007803d398000217618c003a0c1710001e080017f623ea4803e046a78003425ea5000420821c2b00006c8042080156b0035588078080a7ab0003d880a408011a500ca7080424c765c011807c1f40350089dc7f0000f4806a08034bb012018804208010c9004b0c8018027b4c00422e13d0003804d4e00028080010f0383108062080906d00d21c804608001cd0246c0805606904c004e084aa3700023880462d4d340006,
  0x508b78001428fe40000626d92c00cc0c65e40468080283100c04481cc08005511c5264822a08002650f146080460802fed045ef4805608201e9000848804008001990939d8801418f2000006080002f070ea4807208010f3002c30802208003fb06522c800608531a30000c080360807dfb000d8c8020035f84000c083c47b00020c802e08241e1000420803208a50d300004c802a03ab3800e8098a1a10000188228080079f0075d880860800df30084148036d95f100078250a20002e080096b3364d480c008b976b00003c801e0800089048828802a0800d8536e52c835415eae4007802a26400140800fd11220cc801802ebec0018028d44009c69371c002a467be800542474200028080358100489080380865ba50000a0807c08001330377e8800e7258cc004209e26ef00000881000800e59310d5882780902e1b00005880e422975000661a3734005808000e308001192bc71d001e,
  0x2b74900056080010f08009430103c5001e15795801a222acc400c0081f5890003fc8008b382a4001e171b180022203de40032080d34b004db084a2085271100006c80de218e50000e0250b4000a084301500006080680801b550266308004080085f001de880266d390400520b0bc8003e8b6e140036080068303e8d0809c0293c800c408009f75d1dd08068087de3700002080f00800fb32839008076080009714ff1c80440801edd001c348016085702f000120800654d944001ab6cc2002f8081f22900009080380ae4c000ee038f4c035c04198c002e080003b06dc5080243b8f08005c03929000700f56d000180ec940008c08025f7045d28800c01c9d0003608006bbd1ba5c8004352314001a08025bd067ec8802229cf9400180801d3f09b2ec801a080a0df0007c080100b0b20003004a040005a15650400d2,
  0x801709002da8801a11c264005e36079801680800257011a188180080cee3000a38801a0802f4d000b9c80b80801fd3003474805608000490457e8800402718002d06b226000b608008bd02245483760800c31155dd88030080307103c3d880320800a9f0072bc801016ba8c0044d3b28c005a080048b016ec88006080176300901c802a08006f737ac08804e415bd400340800b89003174802a080c7f9000210804416d84800dc080023901a13080300206d0000208001670bd3bc801e080ac0900451080300802069093cd0800608de0c008808003fb00b964802c17f5c400580822a2f000f54804416716401c6080296f031ba880900800059071928818868b02802bc080887b0055508014054bc8001201ecc4009a08154b5000210802008012c10af85080a00800101080028701317101940801307001ee88040af1958000808001192327d8809408001370800161011cd10006080003d047de48044019c840016,
  0x545ac003201b040001c0545e8003e0800191013f94805e09350c5000030801e08016bd0c078c8036084c7a10000488170080142114a118815601da6402820801c27007928802e7e27b402dc080ca9d000c9c816eaa6268003c0809af700051080480637e00008d6ca30003421ce8800020818233001b4c80700215c400802d52b400161b0c180056080006103c35c801207427800400800ceb0a35d8800c436590001208024cb083cf4800808b80370000148054088c28100003480d808008db001ff4801e0815d730015b880c6bb855c006a0815e450000a880bc0a24cc900001083b808003730550208050085100007e080365303127c8066373448022e080017534e11c80d004056c0002080cdc10001b8803608195d100012480105706fc004e08027af020f10802008000470384508004159018000608011d100300c80020b4128000645f8fc000a,
  0xa4e45002b208016d901227480fc2cac7c00e40808609005b0c802208010c1000d68801a0800e7d05303c800a2f970000184b6ff0001e4e47dc000c080097700abfc8062908888001008000c1015078801a088accb00002c806038d8e4007c0804205000dec801e277e300006d3be0400a2080002508001b707c861004208407e900008481e608000e3038df080ec091d2290000288084080031d01015080125ec1bc000408095b7008004800608003c70413e8801e1a56bc0084d5f8c40084080b1f100033c804e06c690001a0800ce30022fc802a08f906b0000288274c35e20028464df38000a0f1e9c00320803a31014360807801ee30001c23e4e8008403aef000380ca2400240b8234000120802911066bb4801c0283d400cc9bc07c001e08ad9150000308150080037701815080260427cc007c025974001a5eb638006a,
  0x8009f5090b7c804208026c90075a880300807edf000b8880060414cc003634f140000e08000c51347bc804608fd68b000048800c08006791b5b80808a0801597000bdc80302a8eec00da084d31d0001d88054516b3000600851425000110802e0988ec0014071d8c005a09ede6500000880580800119080033b047d49029608011fb03574c800a29e96807160800679012af4802e08002a119fbc0800696d5fc00200816bcb0002b4809c085c7050000ac801e080002f0800277069381000408013ed1e65e8804808991c300004880140800d2d003f4080240fa168001c08092470081c0802ac03f3c00120257e80006080357d00090c80262a8dd000300801e95047db0800acf0ef40026bc64d0004c08023e30f9978801e46e234002408023f30013ec800e0802e39001198802211b2240036b868780024080bdb3000180806808006f105f930804e17ecc40352080552b00267081ac0c377800b4,
  0xcf049800388f0fd80064080259705fa90802008054d100c0d0800a080045d0fbe14802a0395e80008080109d001388800a0800cfb0044ac804e083724300004880320801343135aac807008000670f2cc4800c0803bf5008cf480381746c40048080132713cc3480481a05fc01c80205ac008e0801bc50078f080622fec1c02260716a002f00451000018080051508cb308024af7af8000a080201b00111c804805c67c001e09a937d00001881be08057890313cc80704582740036459120004202619c000208004b101cb98801208e5ea90000148022081b425000f308032aedc64001c031f14002a081209b003900801856ead00042244a4c0014080062b00cb9c804e0801da700cc6884980ddb48038a086435500002c8028082b9a50003cc8044082793d0000d4801c0801c2700495c800e08125f5001648802808019ed0a5d38805a04812c00064ab4880036,
  0x80adf90006cc80801d5bd40040080ef270038c480fc0805d41005cdc80ea3c6a5000a27694f400263d6f40005e080fee9002c648008080016f08003a9010f7d001e080011b167c1880520807d8d0059ac80440816223000244803a0e17c800ec0dd9c00088080009d03327081d008009f7006970800a7f094400180801ce10157ec803608035ef006a2080b00800d850302808118080002b0b82f08104bdccb802140800043118e60821208054410338ec80180801051064e7c8006080007f08004090aba4100361c3a8c004202c290000c01a4b8001cc1f980007808003551ca7f0803c0800a619b49488066081fa11000444801e0800b4728b2d0809c08009070249d8803208031390015448016080016f08004070128b9002013dc980240080644f000278810008011d101bb88803c498ab0003821f8e0000a97c8cc0066080026b019d40805a3cc5ac0188080179b031f0c82bc1f45bc018e15285800a0,
  0x3be70008a28b49c003c464d140006673a78001208228b900031c80486a5c1c003a0e4e7000d20800f4d013284803008023510ce78480722d09a802480802bcd004c8882800801ad70034388068080009708001a310469900100349f8000608043e1022734801802fe8c001e029f70005c0801cb5000a78808a678afc019e0800f7f00f90881026b1b74001c415314000203833800be08008f9041dfc802a080025fbbdf88800c1d9a0000f006cd200008080700f0005b0801208000b308005950351ed000a2d214800540800cb9044a90805a10491c0036074af00002080115900d5ac80122439380004082147f0002a08012080224b05fd0c80fc1a9964002602e01800360800d017c119482884a6ddc01b070406c00300819c8d00149c801c1e15cc000c08004810035f480262bf8e0006408023a70da9588018080abf10002e88006,
  0x84460002415e1b800827a9004007214d270002c0803dc900159880220801567023f94802a4da3c000560805c0b0286f4801e059d080036096bd400ea64097800107bbd4801c2085e24700024c80300801499001ca481f421f80c000a080064dd2cc788062080065b003afc805a080149f002c608018aabab00006080013302e66c803c6b588c008e4367d0007e08003df00cf24802c032f9c0034080222b054b048012080007f08000a729ec51002a0803f7900318c81dc080249b00143c803a080156b0034b08032080a7c9001d848006275c00007c0eb4e80042080269b005cac8062a714c00526080081505ca6c822408ba10900001c803408098b900038480082caf2c001601e708006609a122300000c801e080035b0800397012d81007a057b2c000a0800a990055688024080010f0973b0804e080dc2700312c811c0915c40016056490007208004eb09b46c803e,
  0x7f1d8003c1a870000420804723014b04801608001df1127708006028e3c000c0204cc009008008cb009f54803602ee6002be08012711ca91c815e15aa18006c0892f000100800b15004b90804e0bda1400fc0801297101fac80860317500342081a561000e5c801608002e308004c700696100180201900018080121d089dc080080801c990bdbf0801208194400245c98e4000632aa78000a08045a3000564803c080fadf00254480120800853005c888068334468000c0800ae70648a0805e08437770000548072080906d00090080980806857007310833a0800025080031d155f7d008a08044170054188068080010f080024104e20900940800c4104a5b080440a8878002e019b2400140800d0f0022b48018080560b00050c800a08001fd024300805a03153c001a08005cf0114088024080084101699080460b241c015808301fd0000ac837008000df01b7a48074081b1670008848034080871f00222c8002,
  0x38dd7c004608002cf10a700816e096f80d00000c81260656880032080491f00368c8054080299b001184800a514068000cb1cd20005608002ab01bf9480545431cc000612afc000f408003c718424880684921a8001e080478700037c81e408004cd0539f480da0830aaf0002308102080a6ff0077cc812408064c101ff2c80681412e4000408003370047dc800e05dfb0000a088a56900009c805608026290058308084080106900a4388064219300006edba13c00707c620c0032be1b60005808000e501653080dac3956c003c6a36f4041a0831e95000070810008005e734ee10801e2a3864000802fdf40042080009d323900816e06b0fc00220800dcd2a33608072082ab450001bc80240e63dc009c12d62c008a024228003e0858a3300002c8004086b0c300009c8092080279d003a40810e080650b01bf7c8012915080002e08000bf03c3b48056,
  0x800233b0d768801e080ba0d0021fc806e037eb000d6080892300144c801808026530055a4800c08074e70023648048080572300174c821e08050ef02dfd0800a08019511bbe2c8026184550001c0700f8002a1215fc001e0845d61000048815e2ab774021a0800bc300688880120269dc004a08000adc233e08052030c0c003808007c3008624802a0800d8105897880469b4abc00422b7c280020058b88012a080030107983c826414e9d40062080dbaf000728801e0800c0b3d94e48006084a1e3000200806c1f2a58002404e2600022b4e184011611a85000347ae2a801aa080170f014afc805c09c70c000465f814002408001df008d548036082ea510006c080620800e2f001834815411b9a403c607de080006080021d0944dc80140cb19f9000004803008049e701263480420772300022053f94001a085f611000088802426fbf00072,
  0x80189d13c458804408039000220800da300e70c806809daec002208013ff008da884ec080d235000f608020092b60007801a47000040801b2f002bc880540462c0002608001390396348064080165502529c80c205dd48010c080038b02ca9081201cef300080080040f2ab8708016080d8910014dc8050115ae400120667a00036054794001c0811ff9001824801408005ad01866480be080013d52474881d60a1e75300001480120801ec7067508800a0800b8900adf4802008003a1052cc480640801e0b003804808c080481d0394f4812608a158005408005cb366c20801808085cd000310802e08021a10030cc804808001d301101c818e0800295007e0881c208059e301b7cc8010080434f036ec48120080d2fb00018c810ab5483001ce080013d204b448046080356f036fd8802a080079f073b3c8014086ef8f00005c800cc10bac004608001fd009e28805690070400702af1bc006e062540001c,
  0x2ae7c000208026cb000b988030080076d00f5c88052331f5c04440801db300707480420804dfb0009d88036634a1c0038025fe4001208075e501607880360816aff0001dc802820094c002008eeed300004c824c080028d006bd481b06ffe24002208001a59777c0805a080092f02060480c20801b590017a880a0023418006202d2e4000a080214f02c9708036080032b00870c800e0896f8005a02d814001e080277f008c48804c08002b30800515010aa100aa081711300029c83c0b6035c0022cd0d880036028464001e082f8fd00006080440800607005348805e080cb99000bdc801a080017b01ba58800c080560f003ad081a20805705001be48066080009d3c9000c29008009ad4677a0810e11f3840084080ab9d000a3c801e1d0d80001c07f6f8001a080247f016a2c802e08010e7060d38803c080011b03f8408014080fd850001b880480bf5d8004606da7c00c008005db517af48012,
  0x95a0fd000010802819c680004e0986331000024807e12be68000e080334107219c802408012df2ff71c806a086c6530001508054034608002a08000ef1562c4803611c5980086081313b0000bc802808008710035c480380859d9500011c807616581000921d6a74007c0800025093b7c805a50d54000320438f4003a0801b0500c0a8800e08a121f00002c801e0321b00096080059f0093c480180801d3514b09c801608001eb4da0a8800c081a4e30001b0804e089446900003c804e15dde8009609cd2c000c080051b0067d4800808009e3595684806a02e830001208190f3000c8480560f31c0002a56c50c00ee0800a8b009a5083cc089418001e080003d0a3f5c801208532610000d88036080065500c93c80aa080371b001628801c08010a301de20800208008bd8337dc802a24a8e80030080468d006b48800613330c00643743dc002a2e7ac000301d8b60002a,
  0x2d79b0004a7e8a8c031c08002e3508c5c8018080008908000b5034a3500140808717006f34801c038874004402d34c00dc01d37c040808004452a22a4800e080360500290880a008041b70033a8801a02b4440012218050000c082d8450003988078184a98006c043270001008000c708006df0221d1001e175a64002407220400147136e4004e080002b5c7488803c0acb10005a033c7c001858c594003c884414001e428488009402b2f000620801b7f0020148096ae6ca0006012bda0001e080154901925c803608e818f0000388048456a78001e5e110400e8085cabb00027c809c080438d05054480980806053004204803601ca6800120804ecd03641c808a0803a870045b08052080422f00045c826408004eb03bf3481be080027710c04882fa0912a4005839c63c008a0801a23024b10801a4b2c14005a08002332712b8803c,
  0x8060cd0077588072068094001202bc50005c08005d520ddb882ce44c6f4021602d8100240080058f191e50800c080988001e080144507a16c802637631000662550ac00280800f31000f54803e08007cd03c87880b8080b1b3001b78817408016c303a7a0800e080002f08001eb08c7f500460850abf00004880681d2e380022021c540092080a86d00020080a008000e505f4c080fe0877fc0042080094300c5c080540c4f8802c80801d7d00d5a880080369b8024608132f700016c81081326c4000408068d70013a4801aa7ebe0009a0805b4b000984801208029e903b62880260800aed035edc8084080006d080010f49622d009a40884000447bf2f800343a95f0006c08009250832f8804e080501d0183e480ae0800c9d016c80803008000ad08007c3024061008002de6000520e276400260800a7b003e3080280800ffb00b5e080f00b6d0000480800779002370801a08001a3080028102710d0046,
  0x4a00dc00320801f75077390800401e0a8002408007bb08b02080260800511725fcc803a080025908003f101662100b61f1a5c00c608011fb3c0b18800a2adadc000c0807a1500723c8008c26104001602ba40000608003b30049bc802a08000e90df3e08020080598901baa0801608002832122ec8024080127d10d40c801ec328500084414e5800080800c91013588801c080060d0103e080960809f7700c18c807211589001fe0803e3303962480a802b0d4001e2b207800ae2116bc00060803f0d00492080a4080c2cf005978812a0a949c700000c824e0827c17000908800a085eb7100006c80022491d000183252a0007226ea0c006c080015113a614803008032ad0387ec8052080002f3e2920802c0ad8a77000008806408004fd0096c0803c21d96800180dfb1800504368e8009c294ac0006c093bac70000388066085eee500012480be362520004a08038330009d4800a,
  0x80efc3004e58816608591cb00003c80124b7de8000c3d00e00030080006d08000df10a101000610fefc000808023bf000ecc800c5de204005e08be9000560802755032be4803a0807115002310818608030370023c480200808909005c3c824a080385f02cf1080a45f334800120803347003ab4802e0210a8002008058d50032c884f60805029020f94803c498b940030483a44006e3aad58000a080431f00042c807a03c32000ac0805bc900aa8880aa02492c002e1f4f88001a0c734c003a027e10001a08263ff000524801e199e40001e10d24c000a080c7a5000150803c080121d328c0880608c06e800360b3ea4007228eaf80048080049300772880180800277080046300646900c830c7b80036995ca4006401bdbc0038072f2c00167bbe9800da542c74014a080006723e70082d00800265413c60843e026a140028,
  0x60cd0400649a9f5c00200800ce501d99c806408001f308003370260c5002a080078d002ce880e608311cf00012485d0797bb4000c080993b002744802e0800c890f8fe880186d7a780080044968000a02898c004405431c000468f094000e08029ed00b168804c080476f047a6080420800eb9002a6c800ec57ac0000a08012d1000e34808053b744001c0801b9d0abc0c80540544ec000e080064107d350802a08033d3006f04803408057890005ac80a81c28ac001e0802ab90005288036b10ad4002408000c70a170c83ce0a49245000008821608005510230fc807ec778900060914dd000043730f800380804df9031df880040c1d10001220d3e40012080052707f5a88012080546b0031a48048026034006c08051350021e4800c08274310001a480200347840010168a5c0024080017f08001cd00c87d02365a81b0009a095cdc009297d2180138,
  0xa605ac006408001f708003e5012415020a08003d7019c0880f25c65c402a0080d7090001dc818c0800829083c8482faa1c00800060804061003d9c801807a884006408100b100039c800208000a701e310801c0ebbd800080800d1f125ae8806c0949e6300001080423726ec002808003d1047d6c8012080a7590023588024075e70000208001a39d5ea4803c08007510846ac8040b61a8c007e0808a350029b8803e080d9f1001fac8070080023b2345f480240885e890000b4813822989c01f208008e101c20080c60b5b240204081c447000d44846808005e715b2bc802a08013d511f778800808015910097488024080a6cf001870802453bd48008a081eb2f0000a4800c231f5c001225071800480804a450176788004035c40000c08007cf00a938804419d060000c080055d09d9188034c6a26000060229ec009c0804dd701634480c23ef25800160800cf18312c48008080015b18b3b48318,
  0x818e4b000d4c8448089d15d00005481947d0cd400167d04600012080325d000aa4804808086870013748048080d0bd00174c80a80807925001f2c805a0802513000bb8800c0dc740003e179374001e173cf8001c0a8270003e05aa0c00649e8524007e123f900032083250100008c801808478e50001fc80a8ab09ac0006134960001e,
]

theorem S0 : RSFrame.seg 52065257000000 52065257997446 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014041144110411054015404111414010445455011441010414500500515014415014510400050400414400555500050050501115410415041151545555415554111451555415555551555545451551511455455455555411514555451055551551454455415551555551451555451555555451455551554555555551555455555555515555555555555555555555555555555455555555451555555455555555555555555555555555555551555555551555555555555555555555555555555555551555555555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065256991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52065257000000 52065258000000 52065257997446 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014041144110411054015404111414010445455011441010414500500515014415014510400050400414400555500050050501115410415041151545555415554111451555415555551555545451551511455455455555411514555451055551551454455415551555551451555451555555451455551554555555551555455555555515555555555555555555555555555555455555555451555555455555555555555555555555555555551555555551555555555555555555555555555555555551555555555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065257 * 1000000 ≤ n → n < 52065258 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065257000000 52065256991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065257 <= b) (hhi : b < 52065258) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065257 52065258 RSData.cov b hb hlo hhi
