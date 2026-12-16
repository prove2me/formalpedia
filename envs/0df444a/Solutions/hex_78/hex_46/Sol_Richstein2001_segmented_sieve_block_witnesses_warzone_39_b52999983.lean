-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999983
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:04.322554+00:00
-- url     : https://prove2.me/submissions/4432816d-86a1-4937-bdac-c576a8cefcb8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999983. Every even n in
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
  0x8003472c39948012080015d017070805cb2e628005201b8c4001a08010fd01c8e0803008024190007408016080007108000ad02d0b5008c080018d010144808e082ebdd000060803c08066e300dde8806607058400260828adb0000b08010300810005c08016c300ce18816c080295d0029a0806e080e4cd00064c80460ad178000808000973214d8801601c95c0068080b1bf00128c804808182530000dc83220803f4100109880e40802ec1002df082f04a11f0001e0c4ef4008e080ebed0001f88006080509f000f3c80081ca5b4002208035b7001de880780803925002808801e088f27b00002480740dc55c00060800d21002d98803606f31c001e052d90006408040250005e88014087c40006008002c508be8080283307b0001e08009590061d4805a08015670282c080420a800c00a40802a01031f1c802e08000f1080010d04d329008c37d20000b40817a8b002a5880344efdb00074b001b815e8,
  0x8c7bc100006c82e208067df0009d88014080159113dda0803408000f108001cf0793c90008baa1f8003a4b11dc00660800971047568800808ce13700005880f008003010323c8802e23ddbc0032dbae280022023bbc001a08002a5021b00800a080c0d300923481ac0aebfc00c0080062b1b725c800a03b400004a171df4003408019b512ee2c80803a733c00a20801609018ec0867008007b5676aa0805408202810005b8806e0eaee4004216e6c8000a08108b300033c800608071330034c8800e083d5970005448022080009501b0488008080042d45aee88028080032906a518804a185884001208006bb00d9408042080024b01379c801e0801cc91d8780803616046c004608000c701f21880aa0800b99003acc802403c074002e080da29000bd080900374d0001424f7b800700208c80014059ec0020a12421401c0080017b124c74833208010bb0a1f3881f6080014b080033d02ca250084,
  0x803581000fe4800e3af53800ac863f400042080059f006fcc820608114f5000130861e0b5c3c00060800f2907d1b880400eb18800180801867008fb880180965e8002481fcc000540bd4380024849c90001460e978004204265c007209cdc0002e17ecbc00bc0800125061ccc80a6108d200006100002b07c9748062386050003408de78100004880b4031c80004e0439ec003853e2d4023a08021c102c300807283af5c017e080690d002a60801808a9d6b00009080780804177011a0082a00801b050102c081ee05dba4000412f18c0036b857b00026093b53b0000148016080ae4900a008803c17b08000a8080259d031fb0803e0801541000b9c800c080207d002dd4807c080df67000324803e3188c8008e186c0c0008080017508906c801e136b4000540802a5f005d38806c0f854001480d42b00372,
  0x1352a400360800c2500c8608102044dd400a8082f3d500049c805e0810ed90006f0802c0f7a18002272ab9c004208005c900f7b08060975f3000ea03c5ac001ad1dea800100800305015f1880ea0802c5701a97c80127e4830003014c0d00012080004906975c80502131cc02ee0414500072080f4af00103c8426173b6002040b5ec800540810dcb00151080040e047800a408003050486e080280803a670005d0807408026ad001378800408000d308002a5044221005a08002dd005634802a080e3d10006d88012d227b400140f703c006a0802a0101b9a88020080164f002a08803a03a68c00360800d2b001c08800c3b67c00056087bcc006414b5cc002a486d38000c080033517cb20809c52b31800140804ad5022100801608030d703129c800c080167500aa948030040e9c003c083e2c30000fc8066080e621001668805a78435c0018,
  0xe7460001811d3b0001808004c1008cc0801c1cb588000c480330006c08002bd742368805008008db00f02883ea49d3d40318081a95d000a34801e080032b0800529009fe9000a084a9e7000354802408000d308000df37b66d003208052090043a8804e3cbaec0070080e3c9000384807824237c00b4c8ffdc00d408008bf563c2480061495f0000445c55800260803e6500508c805e080092b014ca0803632b1ac0048087f41b00003c80b401bc9c0098084f937000034819c386a24001e08000650800151060f79000606eeec007808fe18300003c800e08576dd0000408058080a213000ab08024080065b01525880180801d990991c88014080121f001f708028080be150047a0804808052eb00b07084fa08023950010b4800c024824002808001c90e0ed4800806c85c00220824be7000ae0802408149530001c880d40805a1f00055080ca9fafbc012e0509000028baedf0000e0899240084,
  0x8003d100c95480140829a010001cc801c080d6af00081c801e643cb000020800e2f2f6f0c808a0687e8000c1b3aa0014a08021b50a1c0c831e080127d2dd3d083ea08000b587c044801c0cc66c000e0805ebb000818804214746c001618b118000c083e5f1000060803c377388003cca2ff00114028ff8001408001fd04b4a0801035cac0002608444b30003a48082080004912bfd0800c0800649023cb880440368f0003408296db0002e880781ff03800c2c14fcc028608053990222a8800608000c508000fb0446c500180820929000204802608009fd05c920806023f4e00054080242909d868801e117544001009e0dc015e23e460002205d41402d0ac71cc005605ef7001b4113f88001e08018370193bc8032080163d004828801208005d5708224806a080b04b000570805c2003c8016c4d2440000801ca90002877cfa00020,
  0x6bd8b000a827de4000541877c800220c6ccc0024077e4400ae0a419000b65c2eac0016dbff78003808063e9000358802a080019100f6f4807208131b3002d10805e05bf5c003208509210000d080400800d8b0010b08032a25bdc000c08047a5002f8c80183c61dc005412de1c00a8479bcc000a093cd8000e0c97b3d0000048078025b14001808029ed0784048006080015b017470800625786c008a0804a41025130801808327010002008060083c24700044081b401dec8000e0808a35000634800408036e300054c808c27fe8c00120fc2d8006608024bb00f41c819c080eab9000144801408017330013e4858223123800760800ed5033cb48006080122b170b50805434ab680026aa4cf4002a080a5cb003b18800a0867e8900006c800208032cf001430807c08006cd01d208801808000c108003ad027709002002c138001ca446900012,
  0x70c30c002e028500000e0f3bd400060259180046080149f02fd3c80780902df700003c800c08005571162ec8042080024b017f40806008006fb26400080680892d0005e02a444006008005ad18aadc802a080010d080044300d3e100020801c270c7f1c800608001e713a1b08028054300000c080f743002b98800808013270047d8803c0800a7f07afe0802a79e1f4007008002b3005e2c801a0800737007ee880040801d9f00183081b6080109d01098c806c1ae38c001e0800fa7001cb0802c49e8080066d81f9c001008016bd0080ac882e01b450004e080006744b32c80020960d0006a027bdc000807b13c00069b80400006684b24001208018b303c4908042b57ecc002e08037030159f080080bc120004206b35c001c0808c0b000d2c8026080e3c5003db8800c080326f000b00801e86bbc400120bd2e0002a64eddc0012cb9f08000c,
  0x83c101000124806c08000f103ec54800a01c26000aa0803c2900079c827408008f9005eec812e02b648015a1cbd1401b8080ce4d004514801e080187d02b5388018080285d00350880240800c0b0023b08010080d9d300045080d810a5e0001e0ea18c0066034d5800266159a4005e080015d1e24f0813e0802e3f001a34804e517ae801c402d290002a080721700406480180802ccb09f3048132034a98009a0800101073164820a0ba90001e001fa40000e0800cb300f77c80120800683007f00800a0818df10027e4807a01abd8003c081741d001a80801c3f67c800789285480006080026b01a724803e01e410003607f4d4003c0801cc9003e74803c08003cb1e095c80061dfc18001c0809733010c50807808284630000c080140805cd70008788034049c50005a08001cd0cd6a480020807b370013e88066322e4c003a080043f08005cf006ac9047c081439f0001408432,
  0x3929640056084d2810001a0815a080001f090dbc810443c934009a08007451faf1080ce0801e3d000c1c80520801ae30057f080ba08004d55ded0c800e0800101019b20803a08024d700fdd4803e0e6cb0010c0800ed50c9978821208005cb08760481568ccfd8019604bbac0018080a11b00044480500307f4001c01f5cc0020080170f054f34802a0800e2f0016c08018080346d007eb080820879e9500005480f02293bc01a403fa8c002c082ed4000c08084ef00844c804208021a10589d080460801e1300191480d20f30c001d64846e4002a294a40007008002515d14a080ba0e79b40014080c9af0001f480a80801d9514363c80e80801a7d1a6ae4804a082218d000070801c6835380030292bd8015c0801ca5001bc0801408c7b6500006880be0803ea100a02c816a08026cb00f2a880720800287530024801c0802a6d00080480061d9be00020019fa00082d5f96c0068,
  0x80049d07ced88012080076d0077f48060080341900c3cc802a0806697000ff080143d3c180034a556a0000608012292604cc8020081c1ad00123480480203cc001e0801d230dbb68800608281b7000314802208001190efb9880780801741003f18801e08000b3ba10ec803c080013908002c50156cd010a0804819001840813008002238ceb6080e428813800a208099490059ac816e0800de70040f8827675b0c400fec883d0001008ac735000090819e07cc7400980807faf00241c80420808e7f00050080220692dc004e08016190dc7a0800803949000120353e4001e09b39d9000010802e0899c3b0000248050ae4b440024080127d00cf44800a032b68003208030bf014384801849f01c00ea09749002dc0801d7103fa4880b806a818004208001df0a161c8030127ca400a2080066552896080ae08008ef698a6c80e008067df00227c80280ad094002c080b16500449c80480800e170028348040,
  0x30aac001c08a5ae70000248024080024100c474801a08002cf009d58800a04b474001207f5f0002a02b14c000e080051b1d41a080ea05c2e400be0db99003a8080035500720081164aabe4044807b1bc00020817065000140801219857400060800b893c02f0804609950400360800d1f3b87288038080079d0027e8804c1a8470000c08052ab001ae8803023b338000808171e5000ab8807008010bb001068800203d7bc001c5213f4002020c5f4000ccb3adc004e080a7ed005338801c0806b230003c0803603828c004a08001d302cbc0800c080013300d40880720800c2f0aa77c800a080009d0b0910800616164c009e239de805d608007e100415480be486e400012080015b05a21c80021c6048002408008c302b5b0804c0a82e8009025a2f80054d04010006c262938008c08054f7001900815c2077d80010,
  0x8050350002e480480c3694004601e240006c1f3c6800a806f1c8000e080176300827c801c0847d170001a4801e08006bb0106f8800808003fd37b938802a08190fd00067c800a703d70006e080796700114480f0043e0400a80449d407004f19c4017a08012af001d70800c2051e8004e068d5400060802485006390800e0262c4001841489c000a081827b00045080080831c61000820804e0801867031fb4802a057ad0002a12ca94003a01ef78002c08009f70a0b108004080025f2c31d8802408007790a3680800e074e34001028136400cc1c202400140806b950008748042080d103000d0081000fa5000020051940011808003fd008a308120669db005de3c29bc000608046c70004e8806a135fb4002c08172990003c4800c0801a2f011c74807c03b2d40054acd31c00500803517003424807e08002870062188006,
  0x2ed5802b80775f80282684da401d6045268007808001e7179f08800c8debd000340864cbb0001f8800e24b254007e080094f21eb1080100a5870006213477c006a036798003c082dd910002a0805a066cfc0032082b9630002d8803a7592c4006208006cd0f8110814408002b3a89a48807608009a9001a3480060812239000ed0802c1e0fb8009608022a300200c815c074a04014208853000480800989584400800608000830dd43c80260801e9515d298800a022a9400024bd610003c056d38004808021d70046d88118098a4630000188150a4e96803bc0800d0f0011c081a80805a770003f0802a0805413013ca4806ea24540007c0ab40800060803929000dd4804e7c6c200020080008b75cce08064080085f0160088036080159b000c24801a08015110021988030080349d07dab880720805ffb001e5c802e080230b0020b880143a9790002a,
  0x4bf488000406a1a00036080aa950014ac800e08002a108003470062a9007608d177d00003c803208001cf27f5d880641f2fc0014c029138012a08035a1000fb4800c70736400848f7b34004402000c0010080882100aefc803e19aff00102201a3c00360802e03034160802e0961b8100000c802010da7400180829f4007c01a274002a08064c1000438800e080035f0899e48036814a0000b4c333e80100080016f033b28802c08091330007c0802808041f9014df080d808007cdcc2ac081e608000bf08000ef10a07d03180801433307ca4807419cad40072026d88006a5d879c00aa41d770001808362f5000220812a083187d00012c806607a70000440800c2f004178803ad5e7e400141b6c4c000c5be76c00400801669002c348038080130d1e242c805a1b346000120e61ac00649a0a1c0020448c84009002056400ee,
  0x80036d006ab0802a080d825006a2c80029a7b4800940609f0000e06749c001008121f7000ec4800c07bf9c0006081ab09001050800204540c002208269800c8080078d0066c8802e080374f000564800808002ab00951480a00805fe300177c8042080236b026b68807208baf3500006c8126080089b00298880141b1790001208003fd01ab1c800404071c002c080034702b34c804608009eb00d6e080f2976ae400c62fd9d0025203e474024c5800ac006c08008cb17665c80603c0d2401c8080883d00ba0480040800a8b00219c802408067bd012f0c80ae807a200018b74fb000420865e610001ec803c0805cd700a02c8018078684000c348b7c007a0801273007868801c080016f08001e7026701000e233644002e8e35780096080015d0800199040d1d000ebf8f40002419b4780028376e7800360800313080056500599500ae0800fb51bd0e085ae0800445003e2c804e,
  0xc5afc300000480e4080001d08069c80300dc80400520806ff5001860803ed467ec0016041298005a07bf3c002c080f96d003e1481aa0815589000128801c08005810040e0802a70a1e4004e0da1900078a1c7c000302288a00062032624001e0800bf545aea0805e520494005a0941d000122659bc004a08006d909a6a88006080220f0109dc800a0808231003c7880aa080013701b0948054080093500648483fa1f1538009228dd9400cc08002f900568c80e808002390096e48018080148d027a44803c0802e2d0047ac8060c62f1c008a080042d01872080a808002f501c4d080140803901014578800a52b084001e080008916f0f880144a191000346571680008c143c800123bf734000c08017b904315c8108c77f74007608004c7011400817008000e961a62080a8080dd890055d080ba09b42df00001c85da080003d03ab1880120803e630057e4808a,
  0x35fa64004c132564001a450200000a08030bf04032c801ec1dd90006c080191510fc0880b008008f91b813880f420a6f000da08000fb066b848030cdc3cc002a2382c800c60528bc0048080792b00238c812a034d8800180831f0d0000a88002080451300043c808208004b100d38080080801fa50113308006092561b0000348018081857b0000f4801c08001ebd77594806c0322a403540800dc90292d48438080027714f2bc8032055118004654a68c003208001d325b68880180326980018080c2a7001d7880240804bdd0004d0809a080db910027b4802074b364002a048638002a0800bcf0013f4803a6c7380003e04c8dc005a05a95000240800f6b016af8809408009497b8fa080240800161080045d013cf9006c3584400032066ba4001c2f82e400500e644c004609eef8007a1c93ac00240805449007a5c8406080d721003b7080c2,
  0x4e0880004037ad00002096494001c7d5134003c0800fb50039fc803203102800060802bcd06ea7c808208018c7001b78803208023e30e326c805a8189b00036080179b01f094800a03d470007a991ab400c4d23f0c00fc1565dc062a6af06800d2712dac00621eee60000a081087300033c802c08fa04001e90e338001208120b30001cc804e6d43f8002a1a94ec006c35cb4c0004080134f2568b480aa223bd0001cb990880014080e9e70005f080309fdc700024a93ad8004608535c70002dc801a51e578003a08068ff000d2c80240802e030018fc80741ad7f400540802e5b00733480c60803ab70037308048080101f00cb008018d6cd3000540822f370002188010080648d0003788054460260004e0807d1b002e2c80300803fe900504c807e08000b511152884ca3945f400760801f67004278800e,
  0x136574000608010b1020eb88016425a24001e08b7d0000604e84c00480800683020274807a062960001c08051b9000708802608015bb00f8e4848cc739e4001e080036d04ec08800a9592ec00d4080c7cf0007fc80189e37940034029e1400181e24e4001e02a7c800420691a400440805bf10027ac805208004eb004d5880300800abd00fe2880cc0801ab1110e20813e01a16c00c20888f4900002080640803ae500a5188026087c6f700002c81c80806011002d44802e08001d3651d20801a0800fd3044b248012088618005e08016b52afc3c804403686c00220802681001800803c08004450e3da880120801e3d002e74803008007d3128bbc815e0808b802ca0244f4025e06b6980022080067f08e17c8008080a4400b2051540000c0800a7f002d4880300731b800d20802f0902db04803008529c00668d6af8013e080526d0304d48032,
  0x802abb00a4b0800ac9d0ec001e084da470003c0801e824b1400360806f1f0002e8814023ece802ca03c2d40324081bfd10000a480760d6fb0004e08006ad01be64803c4d55b400ae5f8320000c052cf800260225bc006a0813e97000288805c0897ab9000050800c0804f87001f5880060be1140034080049d09b6f4800c08071d1005274808c2c01ac003a08002ab3f5ac0802c08e932f000038801048325800180800e2f0e98c880ba0805125009114803c4acacc00500800df30ba374821014c1dc004c1405ec02d0b11a7c00683e71cc025808132cb003e3c81d208001331cb630802c07b038000a086d99f000024802a08030fb096e10803208018490fedbc80700807fcd0040148008080ff49002ecc801e2272c0005a08017d50108ec80580aa07a300000c80200804b310038cc804e080022316f48080221494540030c34614002002104404bc,
  0x102290006c0929ca3000028804008160970001f8806008009f501b738806e22298c00220801feb0010c88036080030100804c800e1f83100052080edc500183c80c64fa1c000b608019450044cc80600800397008a34800c08003d1006c048016062670002608000bf080040706ac1d010c08046c9041154801e0800fd9305d9080780800a750828c0802a080077301ac04800cbcaec40024080002b080015d058c8d00500801df500132480340800e952c105480c60a2be801b008001e7826458803c9e54a0001e088fbc009808035650005cc8042108fb00018080285b015a00800a0801aab001fbc815e0800a93003cb0832e08035c30011f481ec0fbd24001408013bb0e8594802a08007cf3c0980800c675d780004080061fa00da080142fe9d8002e0800c6177721c800e17efc001a40800a8b00699880040aef900060084aac5000330801e0801b8300246c800e0800665007268802e08007f7001e0c8068080092300386c804e,
  0x80e8bd00060c802a26f340009e028f7c006008056ad00192480f408008f5001bb485b8291cfc003208022b701bce880300802d8903464880b4080033700e9c0800408020b9002958807e74a504001e080006b03c000800c221e0800146f97c000160b04e4002c08015491d80cc81e41be31c00ba08000b506ba00807a0b570c00907502a4001e1fe110001808073c10077808052062e44002004de1c008a982768000c0d7750000619d7a4002e080ff1d000198806e08145f3001f94805408001bb009a3480780800fef14068c80100a23cc000e08000df026758800c083dfb70006408058837990001a082f7490009bc80ba04ba28000c08032ad01f930801c1f1c8802d89ea128002a08177350005b4801e080061fdda428801605172c008a93190800f808015c10026c8830c080015b047530804604712401a008064ab001a0c808a,
  0x90ba08004207b58c03a810133c00280474b4002c10bfd4000a0622f8004a0ec2940070028b5400b408015c1008c6480a20802395013ae8804e02c9ac0180080134919f644810a0808d7900200880763dda0c00380802e2d000ed4801016bb4c000e080031315c6a080b8080003508001b10570f100d40801b050029688102080017b2b929480669b511800640805f630116708036080062f07a00480541800025186e648066080728f0059108002135d0c000a080015b080018d0c7a29007808b3c9900001882c6082345f000aac83ee08192370019e08006080022d02f7fc80140dda940024217514003c7b3964003a0318480018080031333dba8805c0815e39000290801c08031f7093e28803c080018508001cf0ea661002a03e784018c10000830614f4800c080939500020480380fd5f4000c0800b9900413c80b20563d0000e06643400c0b6e81c001008005cf00d41c8030,
  0x800fbb453ccc80660945c6300001881da080010f067dc480147162ac00700fc42c0120085c31100020480360921f000f008009f7265bf084f20800af30014f48002abd80800cc71875000460816ec10019d48008080013701031c80100800c95016e2480240801df9000b4c803203e2e8000649daa4005410af74001eb9fe28003a080082300d254808a0800abd0ec130800e484a6c00d808001afc0f90480544d0bdc0006134570003c116f9800b41a95f000be037cbc0030080229d004ddc8228089f1c04a608001cd04035880360244240036052780007e080741b000e5480b2612ae000141252e800642298f000480839cb9000060804a0801723195454800a08191dd0002b8803e08004cd00c92c80121b12e8000c0800ce3003d4080ac08005510e39e880300803941035778801808002ef542f58804a08034e10009d480220cd9800074,
  0x800059080023b02c16101940800bcb031dc8800a08039a700ea6c808408d264012817986400fa08692f90000788032be1cd40016080275501d86880140804ffd0005e08046559b9c001e0274f8008c01ffc0002e036834015808360c011e083e08017408003df4434f0802c0803b9f015668801e080755f000214802e1a2b60001408afe8003c0800edb00af00805e08008f91eb304801814b884001a08017bf17a0a080882638b000e603136c01864a0b78011a080494500054483180886dcd00001c804c0806343004c2c8086080009508003f508a9b100220e588400ea0800e57001968802008038050004e88024040ab00058080169f13b4e08032a1fcbc00900432dc0060068aa40010d751ac003202c2480102149144001c048bac00180801b3100d3bc800808027a70450dc801611b410005a069ef4000e02b7e0005e,
  0x6a710001811e740002a080083f11610c80060bf5e0002603db7c007208075d10026508120744410001c0806c5f00e8388038080f6890001e88010080003508002ef14d409006e09e2267000014801e08013eb12b8d080d01350f0002008058ab00ded0801e9b8bc4002a08005fb018d60804c3005b800480801835003f4880fc0800de503b58080060801a89003ec4805008004fdd3c4b4806458a604001e081905100063080182e4160009e0812e870009c48526080a6f700aff8810ac0228400a60821713000bb88018c52a280042080031d00549c802a0816f370020708024698d780078851c5800561103a4006c091a84001c080035f479d0c802cad1694004c9cfaa4008c08007eb0a10a480a00801aa70b78f4809608533990000788026080ea7100590c80a2080122b0012e8801c31068000140800b7b03b55880180805ea5004778802e672c9c014c021034012a,
  0x80089b1b2190805016e910004008013d50fa65080022c464c005208034af00b8c88032080b65f0008148016081110b000318805a080024102d534804e09ce2cf00001880ec3f3370031608007090058a4801e080019904522880725701a4004e260e08002c0804b6d000b50802e085bb7300012c800c3755c4003208004ff7d51f880780988d800940b61c0007a080358f00e62481d8080465d000b1c808a0837c1f0002b880080802897025378801e611a34003cc57d9400d208037ab0177a080340e4e88003c0802fb300e7c0800621f024001408002333cbf14805e697470001e16bd440002042710001e029404005a4ef76000580281d00014080133700150880340802c59004b60801e0249cc00a88bc86c044c080013901a564835e18d200001a5a035c001e080156b00a2d0805a049bc400400a5521700000c8024080017f08005270125ad0012,
  0x476b6000060804b130007e48072064e70006c085865500003880de08000e3061dfc827438f0340128d694fc025808018c700103c81ce083428004601cfd4005a528f78000e02b36c002875711c0026080871f002fe0801c0807ba10039a8801e03708c0032b74378005a772d74001c080413b056ab4800e0800293006800800c97bb180024080c3e3000320801e081d8a900010480160ea918003001e52800320802c410310c4803c0800ce50012ac80a20336880010080009d10ed38802a080da3f006dec80660c8c28001e08113b700159c801418acdc01b00805713002c0c824c6bc83400100801b650a02b4802008015d7003fac8034158dfc001e0806d2b000738804877a4380054080006b7ee3a080180802bf3077bb080667a3e14009003bdb400b60805453000f2881809cc0c8032a0803b5304d5c480060800985005f788004,
  0x80215f03d32c802a1d12e8007e0a22c4001808002952c169c800e080653f00fc40800c0800f53068a88802208006f100ddc4804e2b573800021e46ac0018026834002e075228001e080003d03cabc8024082c6cf000bf4800c50339400922cc4580064080051b052e30801408032b7023e288004080013906cf00804208391c004a02e5c8013e913034002a0f7cb800b26a575c000c3da04c007e08013c3001e6080840800d697eaf688636080009509b0dc80c2080052906a64880180f9a48000c456aa00040080035b006d20806c0808be10001f881500802065004f68806608005e70af9ec80500800c61022484800c07d134001c0802821002f1c802c080044f0066ec80761252f800268f41ac00286964140050c9cd0400180800e71013cac80060230500048307a20002e080727f006c2480060800a7f4c2fa8803c0800067022c808050,
  0x22f4000a0080044f0085808018614af00078089f31f00006080ec422af80144080003d080007f13dc01004c3519180006082dd8b00099c801408211090015a4806c08013bb0338b480220802a55006ca88056d2b5ac04a241f178013e077f040006a23ba0002a9b35d4005a0813d81000258801e0769bc00a8bc9afc000c1a3fc40078084864001408003970f5884800a0bd49800840804bbf00dbc08062d492ac0018080673f00025c804208002d70c8ca8800c831af000580800049beed80800211248c000c08006230507748028828f3c00fe08003010224d8802a0800be931dc9c800408111df000e64804e058320006e02f3d4003c12487c0282291d8800cc1c14b0056a0acdec008a0801ec10042c8804c08c0e11000090802a2bd5a4003c0804e8b00120c802a08000e508000e90dbc31002608009490b3254802208094130105008012,
  0x804ac503ae0c804aa28ae00042082f5150001dc807e0800b7b0038e0806c080022d0800623007749001e25e3dc00160358e0001408016390ac288808e08030df0017f480de0800829133c20814a080668b00578483b408085b7000414800214db2000780a26d0002441ec18005406fc4000120cb7b49000004803a0608880032080015b0539e480280802ecd007314805008017bf102c648018108ee4004206d060001c0805e9f0002e8801a082413100097c80460818aff000678801a080a5a7000974824689cd38017203381c012208042610007c0801024fc6000180800f43003b7080200801655070150801e0805a29001ed480281137b400e60816ba90000f884740729d000244eea58000a082760100021c80023015d000060509bc000a08573e3000090807e05ec1400242082e4002c080c383002ad48042aca030003610498c00060bee8800cc,
  0x80045d0fb2a4800e0abb20000c0801273028ca8800a775d1c001e08000e9080032b017959006808003d74322788040b7e6b8003c08d99af0000308036080139d00537c8008080204701534c811a08005f300260082e00240c000920604f4000608003a10061308034046d58006001fc3800ba08007f7c278948194080067f124924802e08004a923ead0805608001610bdfec813e08010f107a5b8807ca94190006c082589500007881040800d5500e650804808003cb03a5e080460800b9ba1fa3c80320800aa94435f0802a0b0b0400580803173000c3c8024aa379c002c08000e5bcf4f48070081b7bb000c2480a4c8407c01bc532c0c030008068d1000884802808003e5475824806e080093500460080dc080d01f00025880d40802dc7027b60801e0cd00c003405895c0056080025110b0d08040085436d00003080300801993002010803c4e82c8009e080050300588480460853ba50002d080302c3f70016e,
  0x9f26400841e126c005a0802225028bd881623f2d9c016a23113000160800653002c7c80382a1024005a0b8360005a4a5234005e081a6ff0003f080201b6f10002206d0d402720800f4300b43882b608003291471ec8020080014b08004930188e500b408f78c0016080976f002f888006360b940038d865d40054080646700905c8052080474d01a400808c081b6cb00011880041372e00008080ab11000e30803a08001a50156e480c008fc2110000248026086bf00028080476f0012c0801e079dc400b6024058004e0801f9713964c800a08001c1008598801e08021b300d4948054080014b0126cc80e001f0b4042048410c018601fdc80012503074022202b4f00006080058f0268ac806a0e8cb0002a026814000c0801ad70017dc8072232fe00054090f0a5000018803e0800293008c6c8076545eb000080800683b3b6408022,
  0x802b6f0111248006082bb1d0000f0800e080013d03fe24802e08029870028c880540804b1f0013508036030774000ea492580046239c64007a07995800641225e0002c0840abd0001a8802a082ddc30001cc831e080052f008dc881083ed90803c05331c801740805d6d029f00800a0645840006b992e0000c089ea3b0000d8805a045b940038080240505d364801608016bd1bf3788072080127344ab94802402b9440026080b4670008008004080b3f90001f8800c053ee0001a08001cf6b1f5c801609a980004202a444002a08009a9005f288018098ea1d00001880e4048c30001e0801471007254801208001b705ca30802a095f6d300000c8008080033702e1bc800c032d44007608001b1080055700c0a9015e080028701a28483a6080030500d9e080500801733001b408040a5ef4000020a2028300001480160812bd100165080d41749080088917f5800080397b80022,
  0x8000e301dac4801208038330220e8804808415c1000488803a080655f0024b4807e08001911adfa88056708514003008079f7000614801e0d6e50002e08bd040008783d94003c0815b230005ec80100a6ca3b00000c80020800cb500381880360804ccd02f254802408001a30ea7f48066080003d08001150c1359005214550c03aa080079f1c6270804256881401720804801021348803646a5ec003065a41400082fedcc000c080227500431c800c080085100a904804c083c6e90000cc801a080326b00cd3080043df968001a0802f7d00052c8054082b447000a4c804608006bb03a8c081dc0800c771bda08806401ca4000fe0803b4500065c80ea3ed4d001ae0801337001704823608037070126688252098d7c001e0abd81b000008807e0800617002704805208005cb2bf6388018082d3dd00013880300292f8001e01e20400620801acf01ddf8800c08e70000100a97a000020804bb50006a48040,
  0x868257000024804a0801e0105d4e8803021fc2800540802443017e40804c108ee800a20235d4000c08006530cf834805008003550800425005eb50076a3704000662d7524003c0948d0b00000c8042080377f008e0880c80803edb0134488058080177701c8788014080016f1edf3080a6083ed4013408022250022ac81fe04276002f40803bf50015f880fc0820a1900028081b6054f94009c08159b3000544801008002832aa65c802c10002c500745c80180c44bc002202ec50005a0ee17c002402973c00380969ac001008001b100ae9c80a208004d53b7120803008005e7038f40801808009430c9c90802408e0f80014080441704e16080400820a4f000120804a093158d00001c802e080031d004a708014861f8800820800c9d00cdbc809c080011b0c95f480a201fe4805001fb12800166bccac00380801025084b0c806411f54402b20800061033540800c3ee3c80026,
  0x76fc84003a080025708007bb0076210002080052900e71480480801529001804806008008150275ec802a08001377bf74880a6080025f014db48114080040f10e174836c0848e9b0000b4806c0243cc00020800e590f0b9080640800acf065388802603883400060801849000d30807c08001750481f8818073c84803360800cbb002424801808e53c0038060ac4001e0800d4f12af1080180803533000c408042080084104d1048006b3afb0006c0827157000238800c2353c000225ef37400182d903c000e0800b5d0ed910803031e9d000ae08029f30316cc804620b218006c080388f006330802416c428015e080037302afdc8010080103f1a541c86b408006bb016fbc8014076214003408009f701fe0c8008081a1010000dc803608014e3001c18803a08295c00140800b1b01a38c803008005fb008854801801e46c0028099b1810000248060088603f00003c8012080074b019cc8801a08bb7c0004,
  0x8000ef01098c808c08da7c007603565802ca0800821307a3480b0080380500068c81920813913003f70824445b898014a038e8c002c0ac34c002404fe340012080107900fc70801008003f14a35b08056499e7c00640800a6f33336c80307865dc0006080119b357db080c60801741000c54803008410fb00012c8002080026508002bd0175a10088080cce90077d080680801813131300802a019f6c001c08001bb00a32c804401c444001c0800943135e4c8048a19424039c08002b308002bd0081e500440800067080020b14b15d05a00974fc001c08007d301aff4801e0800a5793a170801804428000ea3f08ac0032080019903a10880420494ec003c0803fad0007c480060ddcc00040080014b1077c0800e244b14000602bbb8000455425000140224f800040801387006d20801208004c7058764800e501fa00010080b0e1000f0080620800eef0022fc800c081500d002fe48048,
  0x800e8700f594801814447400a89d92fc004a0800757226180802493776800b814356801aacc225c01f80801a23002fac8086080077976eed880280801337003a08802c028a30000c080300d046b5880c40800565007ad08026047a44004c080004908002f50683ad00540801549000b4c8024081458b00132c81142a45cc00c208001070b64d0800601cffc003408008c307b6cc800836d72400120805bd50008f8809a075534003c4cc644000208000890cc90880180800665015ed883e408007cd3a2160836c0816ebf000b188016080177b1d1fcc80060805f3b000c90801408003e5016b68801606138c012ea2536001ce0825961000094802e07fd28009604ad6c006e080002b07a120801e0801f99028ba4801803c5cc00040812e410000cc8006080029508d5a0803c08043ed000af880b00800f0b0016a880122912540004081827100084c802402472c0060081d140024,
  0x21ee2c005008018b90102ac8004072ec4008008018eb0dd31481780803d430003e480d48481a4000a89fb2000860d9ff4003a080266f0185a080121e0c6c000808b3681000074809c080ece70006dc8036ca4e18006a5e46f400420801a7d154d70803c08002e70119b881f208043c701ae74801a08010f10dc420807809947000300266500006080486d00c53c800c034bd4007608064a3004e0080e0319e4003b2212cdc002a080047f0316c88048700a88000c039ea000360917dc0084038f04002c0800e35002efc80060819817001c48800402a600000e0811e5d00073480702efe3c00082c1b0c001613f3080014475ea000300496c000280800427017b50800e14e29400460315780056080013317089c812408002dd01bfe480440e61ec007208006a100e0a880fc08001e7513590827c04b39800b2,
  0x6dee0011e0800fa10a2e34845c0ce7fc0002080260b0a8b98800c08010695184b080220811d25003054802a08000ad01c368800e0802ce1074984805a08c9c800d831fee80018025b38001e08028c10c73848018080406d007b4c804808057ef01e53c802208006f70088f8800e0808c3b00d0c480720800d87005a9880fa080337904dd8482ae08000675ba9688006083dd890002248004080a22f0034d4804a0d41100046080095f00edb48048074afc004224e910006c080184d00e74880680875595000088804e01c7b40048034fc4022808006d90064fc828802686400cad6150800120819c3700048c801a0800a6104f690802802ac00001e0801499002574801e0808d9b004518800e08b8a030000ac8012080177b004498801c0807a0f0045f08042080064d0023acc0f6a244a0003c096438031e080393d03180c806e0801f9700f710801836b1a00058080026b2519d0800e08002e70064248010,
  0x808d23010af48284873cd4001c08011d70bea4c80626abff80136080082706c08480de020cd00026100001fb49b3c80f4309f9c000ec1aea00070080016f0279c0808074114001ce34a7ec00720800359019c40810c783fd800485c97d8009607a484000e092249d000010800c396688009008039410021c8800a0308ac00803da76401e00bde6af00000482e243940000400e29800006b9f49c000e03dc28002808004cd01ac88801282f284001e0a7c28000c080345501cef08036092664002408015f700165c80380845f17000154803c08014b7031de4800a2000005937320803c067278000c4a3310008a2048c40090080017f013b54804a1bd4c800601563b800ee04301400de08000e90f1410800e89f354008e0610f800620800d2b033ab480600fc5cc000a021ba000e0,
  0x3c1b0c000e080b567003670806408001fd2fca7881c4165880006aacb78c009805d2d400d80313f4006050705c00ba5bdd5800a8080c5db000178801072e6e800067b465c00720800e214059d8801804c278000603417c003808704470000dc800aa04718000e766cfc0064080180700a854803608014e3003888800c05d39000680803901000d40811808003c70065d080ce02033c0526395a48002a08000e5080059f01226500f20800259095950816838fce00060080102b32f4a080163d6bfc00f204cdf00010253c5000360ac5fc0030083e36f0000b4803c0a91dc003c0805c0b0006cc800803793400700809bcf000744807236c8a0008c0a4bd2b00000880820807957013af4801e6361c8002408000610dd40080364c0fd4000e080195b1270a8805e082031500024c807408600c500012481120859c7b000090808a,
  0x803c650007a48044d58b6c003409c00c00023421d800100c66d8008408052e5000c008048069330003208047ed004084804208130cf001018826a0802e19001b5c82e808004c19630a480ee0800871269f588020251618001208000ad0203b4807217e9c000180800a57d762308016084e32f0002948026080031d06d4c8805e08b824002408000890bde7c802408005ab0116948026088780001e064fe4004c080025906db6c80180802eb70005948026ac3c3001fc0800fd90c39a881da0800e2f00d4c4837208059f30044a0821c08003e5004188806801dbe8006a770ae4002403af5c0012043668001e6bcf64001a2432c8001e01f22c0006080bb4f0056e0801e08005a70031c4801c0804b310010bc806e082b5670002f0803c08007b508f7888042b593cc004e01c61800b2083d9df00030c826c46f03c003c61ca7400300802db5000ac480dc,
  0x4fec4027c03a1ec0172080000d080021d46b271002a68c63400382ed56400160a62c0000c051eb800a2609414000e086f18004c02ded00038134840001c2d6e8800f208002a100c10c806c04152400101063ec001e08003cb16a7f0801e15092400fe08007db05712880dc11f700006e08b07c004008003fd080040f012aa5003203c44000280800b51001890802008462590000d0807e0800b7b152b4c8036ab8818001c08053db0166508026080082308008bd001e8d01a4c90ff40106080023b00cf9080a205165403c801cb2c004e073a0000302fcde0000a029ba4008408000fb0cd53c80480800da3138384804208011ab020d3080c20802f2900ee1c80340800665d5d104801e0833f730001c8804eb2502400320800503133d98801e0800aa972b4948238080002b057ef4803c18ae0c003e187588002408020771466e08022,
  0x30bd8007c080024b02682080aa0800c95005e64800414e6440006ae08e8001403c6b0002e08012b90093e4807808100b70004ec804a08087a90006b0804e042d7c00a2086b700046086c71b00011480aea0c9c8000c08009350adbb080120696e400541aafe4001a473e90006605a514004e08001510299f8803408007ed726b40804e0811c030002f480660ebc080008080044fae18088004080066503e7c0804846b3f00360054930015665c124012c061ddc011a080022301087880060807703001dac829a08187390011b8801a080011501221480660800347095ac8802a1294e4000a080033d0362d080380800a9f06842080a80800f0b0df7908016080018d03492c8078080abc10001a4804a0805539000c20801c08020ed005da88044080253d08ff20801201aa44008801b6cc0044080205f0181fc800c4425740036080277f0015a0803c08016cf24e648834e,
  0x80035500b0ec802e08353a50003788018127db8008c037610004e7f150c002808016cf0e16cc80540800059069714804e0800329ca8ae080d8080241709b310803c0902b7500001880560802be7000cd480306930dc0012080a6cd004fd8807c10f830003c080055d002f28803c080aa83000720810808001511f6f5080aa0800d6952d0fc829e0800e6b00534083f80812f00030080083f045590800625327c005a0800709128e70800c08000e3080013931d009000a08001510ba93c808c01a98c0048080332504b4cc801c08007e1d536e4804808002412b452c805a080b1f10020a080145e6cd800160800b7b00750c8026084b82d000040800c08f4513000038800a080031d00a044800804b1ac001008011c5050724800e08003590b7aa8805208012bf08072480da069fb000060801fff00097c81ba08215f30000f080720801fb504911c802c080d14021c080750700e86484da173338003c0807663000eb0803a0233940002,
  0x7eb940000c0f988800240800295024f60801a0c28a2f000004805e08002f90145b0802a059cf4000c1f6524000208098b1000880803c02fee8007c063d5000661931c400da324d100048038e0000520867505000114800203b7c8001008003f500bec8800e0800577892954801202bc4801ea0800c6d001e0c8134095bcc5000014808a0806fb500123886286226980012409ac40078080006108001a502ab1d00086db334000a088fe0001e05c88c000e4b77a8005e080055103534c806e081be87000d108016023eec00140535340030029abc002e080028d080042d0073e1001852a0700020080033d080078d005f51000c0800869018098801e1d1b7402a6080963b0005f0835e0803c1103003c800606f678002a08044a50047f48002059e10002e08039910406bc8050228e5c002854b31c00361a7ee800d21780740050,
  0x8005d11d28a8800e11a8fc0058045984003c01e74400140802e93001b4480288baf4c006c080022337947c80d8083b113000204800612a9f80008088a38006a0803ee70047dc81401f2a0402f20e04f001585a8a80005a0800fd301030c800a08010a530ec28804201d34c000208006a1011d5080720808b93001ed4817208002650365588012057b94006208009236830808078080a7c900041080dca27a8800980a8a47300000880de46241c0018a05ddc004c6b56ec0042080007f5614e0802a45cffc002a0800329007818800611ef2c0018080049d00f7d4805008117710004cc801c080075500476480080800265ac20c4804e08023f9017cd880100e4df8009e052afc0510080010d01ae9c81a8409464000208000c70254c8800601cfac002a0804a0f00de88805208002a1007a7c802c0804d2901d314821c01bf4c00820759300048,
  0x126dd4001a0802b99002878803408135af001410800209253c002408114710001f4803408035770007a4804e1f8f60007808017b3001770800e0806c670093f4807e0806a2b0010b881d4080034715e5d082bc0802047000af8823606b89c00120bdc280006080cc61002234802808a97f500002480b60800c3101c660803408006a109a908806e081fa3300101c800a08140d1000b288002091e3db00002c802e080a3db0084a8819e096c0c0074081a94d000154805e0724f80038080fdc9000c0880ac026c40005c08133cd000478802401f0400184028f68002420b230003c10000250c07c8801a080aa810072c48036080024101cbf88004080065301053080720209c4007873fddc003e080556300da8081a4080085f0675c8806019dea801d8ab820800bc08002c5065b30801c08036070014e8808608011c501f64c803c9e65cc005808003290453e480f8080623b000bb480d20959900244,
  0x89d271000064805208001cd5c58c080b60803a4b00047c8076440b68002a08008c30032c4804a024980002a08e7227000014806408018b3053e44803054fe0400066ceda80134cfe9b0048a08028bd001d0480bc0804a030068548268080201d001f74808c161dac002408001f7a09c1c80100740f4008405a63c0006080178d0896a0801402c93800360802d3b008ddc803a080101f000f788018900e28001421d3c0004c080f69b0043f8804e04838400563b4e60001208014a10045bc801009f763500000c801a2e24d8000a060c3c00bc081d78500163c8382023118015608015292d941481a005b5bc0036080045d00c400801c0800b3f01240880120a6187500000c803e08011d1001568807808e151b000028806c08f720018008277f30009e081c008007553a1e20800ec34454005e08003cb024828801e0802bbd02ef74800640df400030082d21b0004e0802a,
  0x80299b0633fc809808008cb002224878c163f04009608002830fa2208016075024006c01f8b400501949b4002a01dd38005804bc48006c0230a000480f8a30001e0c450c001e047e980048080038b59de88801408010a3000d60802e088fa6d00003c8008a50bec002e08196970000a880140802e1f017bd080780801ff3001880801008005d16e83e080080915c8b00001080466936b40042677ac000180381f0000c0800cfb00a0c8805408000a705dc308012096b8d5000024802608001151c02a0818a14276400cc08003b316fdc48192080770500fc30803223954c05d03fdb04002408602cb00002c80120801ac9009b2080486380f0000608186c007608000c7063dc8806e312a1c001028548c006c08000f1033c248002a27840003a0805fe70139a480c60808f71007440800c08001f30076f8800808000e5016aa880045117d00056,
  0x81b13d000774806e0805e27000340808808044bf003390806208017f5011c2c838408039bb01055c818c0b3294000a0802cad0007688060080002f09ce28804808041f300055880560800ec3027bfc800c0801d39002684802a0801139001150804210a9a4021c038b4c02fa0384a0001c02cc8800240e1de000080827037000070800a0800ed10014948042080044f017e388084080075144b47080085522e000160802ddf002c4c80120fa590003e08012fd254a2c802208001a50104d080540800b29007e4880f008003a93ed0488018dd7768001201c05c00360a0f980050081551b000688804c1176f0000c08001fd115db88024080008315e8b080180800f170c00c0800615a884002c0806caf00c1b4801c08151270001a480840806e3b001074803c032d24001202aa8000120f47dc00d2080073701b4c880182cea28001a080082300a6dc80240801f85001dd4805826d8f40024,
  0x809463000d1481e20800eed0a1fa8807208008e90062ec802e08008e102ed28801208006496130bc806008001195ec67480062c416800560770ec0046080002908001a507404100180800a9700153080f604dea40278080026920662c818602849801380d72e801800644c8000c0802c8700f6e0801603f5040030111a5c000c08086e9006864839e0800b2300cac0801602655c009829380400100802c390080c4800c080044f0041dc80180800757002de480180f603c0024c06a8c003832ec540226080057702c1788026086373d00002c805489c504006c91567c009a0c3fa800f80804739010c78801c080d4dd0001e0801e710ebc00020800029080003bdd79e1006c0819fc1000d48803a0802467008fc4814a08013af32d00080020801381006874803c4c0dec032e0801237007cf8804413ce200028080f21d004c50803c149b38002403495000900811b31000b70802a,
  0x8200c00583f5fdc01820803a2700b63880e2080254b04454480183f930c00024bcf8000302e1c20000c08103f90001b8803a3cc48c004a38e40000a80a3b100046080538f018894817406aee4043e08004810062408006164afc002c16d434002a080f480030029f08000433c4e0002033e7e0002208016090aacac8006037470002c5b0148000c087525f0000a080300800eef0478c080540804d0f000308810c0800f5914d48081d0080465d03dbe0804c0ec83800261a8b04008e187fe0003618bacc008c5c8acc003608042830026f0804c08007730037688054067950003e068ccc06189ddcbc0034080002b264eacc020080be270007048036080236b00bed0801005c1900018080014b027360803c157a28005c0801a35037cd0806608871ff00004c8024085ba470002a4803408002f52180f48084,
  0xb9f480019c080023b04b61883b4095ee00006a1fae4001204b270001a08003df00672480d818063400cc11bfc4000c079b44007208019cf026f38801c285c00001e0836de70000e48002084b3230000408030080134f000e20801e12c7ac002401d3ec004008018e501803c807a082af80184036ea00168082762b000090800c815b0800c203967c005208001eb012cf083cc080463d0497e880e408e710001415f1a8001e0800e5d24881c800a0805ea50004388002080b4490002548066c45fc8006c08006ad01aa10804cb11ed8000e05827c003a080cb05004218809e08000bf2455648066080207d004a608082ceff7c004803fd8c00980800b2d00c73480dc0800139411fb4800e47cab800068c48b4003008010a50a4b1c800c08128150002b4802e0814ffb00034880020402c400a2080121f003e60803c08229cd000428801e,
  0x34992c0006131fb8004a49af54002892382c005614d808002a556d24000a08000fb0800133011ee100f008038b702904080680d0df0005a0807e7100ac248082080313900d99880e402ac90011098cb70014808001df010ec081e6080b4c1000f6c8050080729b0005e4800602d54800e408000ad031280806046f4c000401f2240047c0863f8001c15dc5000020ee214000408001e703f324801e03cb280032081b81100047c800ab609d001040546880088105e28001408016f70327d080120800acf00232c8054080022300c0c4801208061f10064a0800c16824800120909ac004003fef4009008007cd002cf481c4080004f080073705bc0d00160800293056670803216b1fc001608000a3b48d00805001d860001e080971500f2fc80100802e6f06ccb48084081342d00026480e608008e904c370805209a5540024080cea7005fdc8062,
  0x801a030021d4801e08037010018b080120878eb900002c80040c6f6c000c0805a4d0220a4801a097a77b00002880180807a930009f88046085c46b000204803c111ce400360238f8002ca77820000a0808eff000534801e080489b03eeb080560800649002464803c0800175080023b00ea7d002e01a73000c8028e80004c082b883000618808a06710402fa420ae0035a08000e91cf4ac80540800287025f5c80c6080076d026ef880c608007e104d994803e052490001e0810b950044fc800c023714002a6c5198005e0695c4007e0801525000d5080440805435022568800601b68c003c0801b2f007a2c801eb33798003c0833cef0000b0807e080048b01cc048076080116f007f3880de03192c01b2070a6802680800943002b08817c0800a7b003b0080ae21e75c00ae20a388003c057bf0019c070128005439c1b000180a91400008b863700106,
  0x8cc8d4001217ac7800140800d8d0802a0803c600298002201c5b4001eb3b87800360802f29004dac800c0800ce305dd2c836808004c7002f1480c008004ff00683c800a0800b8d0c9000804208033fd05510480080800cfb473bc480360800aab01f3008052080835700995480680803cf102b6fc804208d578034e08005f306edd4822e0ad69000521de8cc000c080004908003b30dc55500068b9a88005c08002a52f48b0803a082ba69000594800e08002812d8000803003ce60005e0812175000114807e0800fd9002238800c0800025080017f06b8b100061c04f4003208013d50237e080ae0823b610010e480160800685028ba8803c01d8200006080009708001af16dd0d0018080119b03c9e4808a080166d168210801e0abfdc900000c801208002096409b080086426e0009a023a54000c08009ef007be4806c080111500219c80de08033d30554408398143e9003c0080136d238ab0801c0801e1710a3b88002080079f0032848024,
  0x8000e3d9fbf080085b9720006608042f100aedc800618e2780046080026b0583a480362ae850002c9de188000c080090502a620805208091bb00072c8014080035b0052ac808a63fb00004e0801a21001574801e232ac80006998d9400ee0800233035640805c042548004c082b0db0000f0818e080013d07c51c80f6784568019e08009f536090480d6383d0000980cc8f0007c0968e41000018807208003973bcdfc800608000e308001670139f90038517738004e08a297f0000c48046080035900f5708096048da4003003eae400329c6b20013807b67000c6080429d00f44c801e0801ca3001c4880220802e2d06e31c800808f6ef300004c81de0800c5b003d688126080385302cae4843406d754003008016c3002f0c8042080258100ef80800a0cf054006e080008b0b1a708012080024b4a1184801c080002908002b332913d003e034898002e5c4bf4000e080020913c6c0800a,
  0x803263000d708040362cd0001804590002d65db90400687d3374015608006070d86f880ca45fce4001205dde0003208000470800649046fdd001e0800ac1002a80826a0828b7d00073c80ccb635e40070080706300020480dad45b80002a2cb5ec001212899800a007c2a8002a0f426c004e29a2b8007e08002bd00552c8006080006d02bcb0802491eb28002c72e63001c03625b001c408005a7041068818408006d30f5d608038920d50002e08002a161e81c82fc082cdf50000ac810608027ef02b89080a89528000006031044004a1f5e20004206e494004c194de4003e0986c8000a34db14004e080009d105108807a0fa8f40012422c0000040d05d800140803707009a30804028000034e6d1081b0b3fd30017c0821eb900048881300800095d200a880440800833004eb08066080672700073c800a,
  0x62314003008150650001cc80e80dcc8c00f20e56e801f20827b830000ac800a08011a727e5b0804208021e511f064800c080170900af8c800c0800239010ecc805caebd74049808000e904a9fc8004080006b0385d4802c01abcc0052080006103a890804e05b35c009c0817861001dac80360d4cd0000e03eccc00282ba94c002420064c004808000c701836c80b60d0d2000280801085003f30805a01c3140044202fc402100800061080011b0852c5001e09e1c210000088022099183f000024800c080116f032d9c802602a5f0005810000299e0520807a080fc9500082c806a052b1801e2159d0c00ac096c8400d40810c6900089c807e0837e5f000208801c0613e0007808070390047d0800e08054b300f644806416e20400840410040120080abaf00174c800c080df3d000264802c28597c003630eb88005245fb7c00ba08007790141908050,
  0x80a033000d9c80120800c5f00302080580800259288030800e5d9bcc005a08032e90015a0801e547934001c5cced4000c2cba1c002a08000f101620080080a30dd1000010800a11a00c00500800871210e14808474ba9c00100819ce50007bc800808002e301959480be0800af3001bd8801a40bfa4004e28e188004c0826add000120805601f534027a143b8001680832b0300009081260fdf8c011410c614004208045ef021dc8806e0b4d3c00066fe8700016025dac009e032ca80018048ed8003c08000e5120a4080060806c35018754804e0800d69087878802e6f15b4008a08008bf0028f8833e040cb4004e12f61000b406966800b8c8ce080054058050009c0803d3f0574088024080006d08000bf1c13d100200801e0708ce70803a084401500003c808c164a04001243f8200178060030003229017400a8,
  0x8002ef080033d01c7d90016080062b59544c80da08003e50bb02880780808249008b288010080016f186978801e02e794002008002dd112ccc805a1ad3f8001c3dd7c0004801aa9000e63c948400182ca82c000a080050b121aa0804e0801565043bb4804413264405800803b7b0005f482d208a3ec7000028800a66b7b40020080d6e1000254801c081cdc30003fc8008026abc000402b46400420800cbb0cc030803e087bb6b00006480280a350c008a08009f50029d0808608092f300405480121e2120000c831998003a08000c708000e30559ed00540816c8b00063c806e6cd49000100802861004830802a0b8974007e080032b0cb9a0802c08018070cb518809608011a5184ec4800c088f07700002c803c08027ef0006748072080011500fec880480810445002be88130080215b01366882040806df700c9908062186694009c2782ac0046081f55b0000a882044ef2a002c0084a8c90001a0804e,
  0x8005d5014b04806603d85800820819903001ddc80c803d204001e0802d89002e58806c08000291a888081c2080be9f0009ec81c2266ee803001b5438002266a6a400960808735011c58807a080051501574c801c08002ab009a2c801a0202b8008208416990001d4800c0800e3b00828c80781c3be4000e0a2380001008001c903cd2080300826a8f00030080960437dc0014b905cc00520802e850118c8800c046d1000381acd80000a0801e07099774811a08002f50065b8812c080009d15ebe080a80807b2b005f708006c0660c006e08006f10dadc88030096e4800240331000046080027701e954803e08004a300449880ea0eeba402861c4328011646f17402e604bd20002008006bb00c6e08010080020913be40801401b3680078a23638001841e6a8000c53d260001c0f3a080008081596b0001b88094082801f000150802c,
  0x209188003a02ddd4005405af0c002c2799ac0022bc59e000c60805bfd006aa4800c0f34ec00320dbdd800761c49f4002c0826cbd000134809c641dc403420849bb900005882680800c77002e6880842a0600001208240550003fc805408000e9010ddc8182080fbe3000af08046025044000c080059500a5cc801a1632c8003c9060e000063df1d40046080006d1dc0888026618664000a0803d9d003c4880aa080006d0800071b1b20d00589082ec018013a94c0032081e83b00008087b00810c3d0036e08064081c70b0005e880480812f8f00112880120800067122b74802a0dbcf0001a0243c40076080188503cab08078083b1ad000240805641992c00420800f53006ef0800c4a1178001c080010f03cb40800c6c4ea800020819a47000b0c80360208e800043593d00026080086920950480280800ac1099ad4801401f324003c,
  0x1f33ac001608003df00a248801a080004f03fdcc800a080007f1bb520802a0800abd003894800c06af44003601c7e8000c080715f0183308098152b0000d0080006704362080200ec4e000706d0a4000b485ba6800ec08000831bad0080940804c730079c8802a24eb2c000e08018df0430d88018019fd8009a02b7f400b40800dbd030c0c804e0258000360082bc0010808018a7003330803c080094d00a698802c08002e70086e0808202a9e400080802e2d000cbc800c04fedc000c0803e05004a0c80540800b23007bec8072038a5000be0f381c00300800d0106ad4c802008001e7d3193c811419ea3404d2080050b0069d880140c3980000a03813c00380802197137834802e08033a30149a080900808aa3005e80806e031da401c80838b430000a4800a03c300009e0800d55001cb4800608001c1c89b588010080001f09e5c8804408000ad022df0803c,
  0x801de1013e18835a26907c00a2080006b105ed080260827c790000a4801c080015100b0f4803208006df00665880340800581017a0080120801e2b0d5e1c800204671800660801087013d3c80a842b39c00060806d61008f50806608005cf012b9c803003310c005408040610011a4806a0804f19001818808629164400d8080222501361c80240fb954007c080e97b00020486b008005d1002ddc818a08018fd0023e880081110b8001208012710aa104800408001f705e32c8012082e49f0008588002080030500796c801c1779e4005c0ba943f000004804c06282c0090084b02b0001ec804a0a9c48000602be7400042215a40036080038f96adb88260081adc1000c588078081292f000118803c167330004818b5400052080568900834c803052cdac00500b2ba4003408008f90adea480240800257005fdc800e1fae30003c0800751093ce883063dbdfc034e43c730004e,
  0x892ed800028b74c4007e2c53a8003a080078d0044dc80200800b0300e4d480040e1e1c00560800bfb0017c080580800851006c90801e080c99d001efc80060807ead0188e880540800083030ae0807a080ff7f0008d480e82ddfec022442bc9c00160800a934060f880e6080110b0027d4824a0800a97139128832cc53e10001808010390033808010683ee0003e081cba9001de4800608000a7080066502b71900ca080d19900639c801e074658006e08007db00556480120811a95001fe88004568800004e0800d2142a98c800c0ea1ec0032080055d4dd3088058080044f09373880662cd87c0078423b1c01020823c590004388050023348008230a6ec00020802e01000650803cd6bb98000a0803bf5004bfc804e0806b3901312880b412da4000120804b6d00d4c480320801cc90086a8804207287400880801381084c248120080313900ba9c809210aec001c0080175d20484080fc,
  0x8073f301889480329053a800040c216000541bc13800060a4a19500000c803c096f19500000c812208004816816b08006a01284003a080146b02a69080143af988006008045530035a8840008bd24d00001880200c9b0800300801b230016e8806604bab4001208050b7001c28804045799800140812c49002c50816601e21c0338367804012a0801795216b40808401ebe8000e08020fb0014d480101035cc000e080010f0539e0802808025d900567080740806ee90027b8801024c408000c33639000500800d3d77a4d0801258a2dc003610e440004208007cd04e46c80042bc91405d2081e05300199080b20804fdb0017948002081b6eb0001a8801c01d6100026080556300215c823a08002e70052d081fc172e780014975a70002e080416505604c80060800d7919be2880260800bdd008f6c800608003b300a5108028080127d03eb8080361f73340036,
  0xc508c80026080046300fa948010080150500b6648008d466440012048aa8005a0c155c00128ddf90001601caac00308f63f4015603bbc80008081b5650013b8809045cad800a6487cbc00901441440168adae64020415fce40068030934001012c71400142cbc3c002e080011b02235080420800283005e7480540806e4500152480740802831008c8c8234188c5401da0b0080003c268708004208220db000934809624ea0800040865e250001b080c0087c85f0000f0802c081fd03000968801808052c9009008805a085840900014c80280800e8f36ad7c8018080f175001a4c805c06b96c003a0800dd52082188014080061f18964081de2da974000c083d6c004408e2ceb0000148046080330708b0388030c8b038006629421c010e043e90019a08018b30102ac80ee0800101096480810a352ffc0010,
  0x3d41b40006080beb50015f0801408008c30b1e788010928458001a081b5e70006a4803cb598d4005808006170037ec803e074270002806aa4000145a507800941a4e70000e080099b007054809c0cf7ac00360802fa503f85081980800ed1007d0081f803a0f00064021498004e0800059033e9481fac0eaf800ae0e749c017a0800283581c18814a12433c00d20c7330004608000e5165594800c04c31400245f19240006428988004e08240ad0004d4800c01ff1400aa0e915000045019a8002a0800b930021848032020d5000d008f19000380800ae72229e080121919fc00dc0c49ec020607ef68005e1d465400360c63f0001e1c73dc00d2080013906cff080143e09480024041600004601aa6c01260d2e58011c080073738b87081ce38ff440286,
  0x81b5c5000240800802cf50000c16a8e8001892322800a60dc91400ae08007b5002dc08002099b7b50000148018124324000422a4cc0032080384100206080281b3450009c08537c10000a8803002782800300802e250017e88080085830300026880fc239920046c029e3802ae080325d0238248006080110b003460804c0804a80020080015100e2d8800a0add2400a81009140062059ae000ac080025901a0b880120619bc007208009f5004bc080200800a570107808072523454004608002ab444270803e4b5ec4002a080018d4859c0806a080262705645480540f087c0012080001f08000e90b23e1001e081cdf30002948026196b28008448f850006607c96c0322080002908000711d9d01008cbaf48801b40800049057a80807208019db01919480260800d8743367083400805ed9001830802408000130800373292ea9001e55224c0032080d0690012e88016,
  0x800a674610008022080080f03987c8054075054001208001610717f0804e08a8e6500009c805408012310c1a4c80481b5dfc022e08005650c44408012081d30b0001a48110083ba5900045487300800d85003b94800c920cc400060815c19000258801e7add5c000e01b5e0000a0803277000984805033902c002e21a8900030080003b080019119413100140801d2100c8d880242f3d400006083b94001204f670000a0801fd30100bc8002080097701fa68800a7b1254007a9d6690000a0800257b90904802062e38400242d6c34000408021d702877c8056928e2000585c55f000140816da70007e880660831e17000104804606aef000540802f57005628800e1fd71402a0019fb406d008001611457ac805408004b1da850c802a226d70001e080070901e03c800208015670910d0800c220e2800460839ab10000848060038e8c001e0801f0f073f508018,
  0x80088301113083a8022800000e080089b00908c80182cbb640024094a2400187691ec00580594fc000c08030cb001f8c800807312c010213b4a001900815b89000e408078082a4eb0003f080380814141000620805a08ed0eb00004c802e027ab0001408000ef08001eb013179006608009eb022a5c8084080c019000184806aa35c0000180b81d0003c2f2098006008b84ad000078800211e1b40066b5b208008217deac00180801ec1015dbc80500863e950001fc80783e0f0c052208063eb000340824008000ef08002390104c1001008001bb016fe08024080a4f3000168801208000650476dc804a080614b0002608010080015b032100807464c0e800060800dd3014a148034bd1824002408007cd002604800c080050b0264e48050080085d2356f4801808002c50068cc8096083cc3b0000588004bd0e40003c08053f3000dc880720800e9b0037ec80b0080468100106c803456fcac000e,
  0x8051a3007ba480420800955085d0080ee0801cf90c8acc81f2bb56c0002c08038cf01523881c80804133036218808e01c59c0078096966d00000c818601d64000da08223d9000f6480303c8c24028c089125b0000b480020800a7f002fb08088b6ca0000180800137080017b012bd1000c081183d0012a8800e0805e690008bc80601763fc00280a74840026080015108001a300b241005a0d2f04035e01e330006217a614006c082ccc900058c807c080684d000a5c803808012290018ec8054982274004002badc000208001c919f5a080728b4384003c0806bbd00201480460814add00091880140808e63007b508004646e1800960801a2300ef7c80fc0ea894005a510630015e08006491f46a480520818e45000630806ea8907c0052080105100dfb080b05400b000340e90b8000c08010210091b0800608287450003fc80c20305600042080332b08f96c82da02a288006c,
  0x825cc7000738813e080091d0357fc80ce080a7d100110080466e1894000e0c5188001c08000ad0866a080c00806c5f0086a081a60803ea10062ec81ea02c2800032d0ad1c003c08011a70057ec800496aecc005003db04001e0841f950000408016080016f08003e502f905000c0801093001e0c801e06c240000214913400b8085e651000114805c080044f035cb4858e028648001608224f500081c8032060698001c080184309357080061805040002080004f080014b170de1000a044dcc0066080097100d740800c0800f250adf5880b0080010100f5c880580a5b5800200b8178010e094fac01020802033010d18804608009a90c030c803e070fd000400800e870036908042080006b080011502a15d00a8086469700018c8042667c08001a080147508b13c805208003290cab00800806bf300018af6dc0005e080028700ed0c800c080110523049c80781430ac003e080d369000e80807e,
  0x653eec002605d950004c3460f800240d2c90004a080017501815482be08a20000940805455031cc880420800277080055d0079d502880a23fc003c080206300207c8014080065b00496c8078d68eec000c17365c004c080009d03d554800230a90000600b0ec000220ad1e4005a04c0f8002a1b900c000e0bcd3800180807b3b007988806a09ad10900000c83da080058f02d920802e359ea4004a8833100046bd0f3c006e08006070e3308802408007db012e80803a0802dc7048c84802008601ed000064805e08002cf080061100a17105d60800737122bbc801e2e8d38001a0d6d2c00180802d6500120480184959dc0016080021d01513880320800851043a548064080380b00ea0c8008080204703bf8c8030081b155000f14807826152400a00802353023d0c800c080038b00e37c804e080038fbd0ee8801405a8c0021cdad388008a216994002e,
  0xa2bd8013808018d90099c881a2c347ac000808019ab0281a480040800ae50019bc8090080074502e344801e17de10000c0805bf3004b78806807b69800400394c8002c6ff11001ec03c5a801440800b5d3974f08070080ac57004a108020098650007008000ad22a310805a91bd4400240aa42400320802f4500eab080ca080092f571314802acd6908000658578c0048ce3d0c001e2fe05000f60808ce300f8648084caa3dc015e08030cb0600e08076b4ea6c002001cda4003408021f50d257c808c083fce300011c803c08137fb000ff481de08003974d4540821ea0b97400640e253c0032080e08f0018e880240215f0005a094f5ed00002c8084918a3401740807d03007ff480101838ac001e080065b62c01080ea08009ad001794801e080041b06f600800208003d114e79c80280804ecd02501480c6058c200362080351d07f8a48010,
  0x824313000804804e080b735006cc080180300900108081219f000a80802c08000e3019198806c0947f001e45c1ee8006c080c7a50019b0808c0821bcf000218812a2f484c015e03f9f800cc0800fa35e9ab080960801807072ee4801808176cb00057481c8081dcc3000d0480060c753800820a7184001e198408000c032760002a0801d75008f94802c080082902bdec8028021bac00060800af101930880a40253d000821b143401e6080023b00f48085a608009f55ceaf480fe093218000a0800ceb903b948012080005908000671dca01000c0aa478005608017ff06e9ec805408152b700037c80100846ceb00012c8018044ff400080805ed9000ee480120800d79015310808a18ed5c0022080011b013458801e01a27400d20802b4f0a9a588044436bb0000ab3766c000e0807121000ee08006080109300134c80840802da9003bcc80a00800b571280948032080ff490024388258,
  0x8001eb02452c805a08001911360f0808ad973d4055e081a91b000260811a4001fc005e808710005608005d57507948028080153d000c24801e0802fc3028db8804e21b1fc001e0476a0006203a78c00400800425015dd4800e080010d35690080840dc898023424c9b000ea030d6c00047982ac000c08031db00194480960844c89000090804e080166f152e2c808a08003350e31c0800808038dd007430801802ae80001c080bcb7001e78802a0a67f4004e080006d02ce988054079fb0008c082362d000268801e0819c3d0005d4809408014b1004f5c810e0d1778039e087436900009480c0080373f0417bc80460800e7d17d810800208009898f641c8064100006d07167c805032073400b402fa4c037c846474000e02e6d8000a7d75f4002a080002f16b480806685fefc003e06f098002e08146c50033cc80860800ef900ba508018d638e00022,
  0x2a4b24001808029f3002e74803c08c91f700005480200b98881000004801c0803307000b64800c4f323c0018086632500002480020846e1700046080540810499000ff8802801d958008a08000ef02007c8026080040f031bc8802a0800ce5004ef4804c0812be90018fc803208003b907058880041366b0002a02ecbc0062080033b08ea4881c8081b623000958819e04009401c2088918010208006070ea40c801c08018ad00735c802406ce04001208320b3000060801e080ec0b00018c805a080006505fdf081e21dfd7c024a0801bd7008c28800810ff8800040804a45002f40802a08a84a5000054806801b16c000a080018502bc6880186efc28006042b868001e080a729001614802a02ccb8001408094e1000320801c09f618005004f64800840801e4f08de00800a0800dc90285b4800c0376ec006e09faa800304736c80016080016f020c6480023488f80042,
  0x8325d000940dde9800f00800529031ff8801401ee2000281213b0000808074b10044c080b4063088003a0f2c640014081f04007e08014cb0fdb40815a080197900989480025b53e80012080a1e30046b4807608002e703cf4880f208bd9130000148040080078d0041c4803c080070901149c80120800a8503d8a8806e0808be100563c83665c1b500060070190000c08019b102bd18803a0800ce300669c811a080183500d11081160800b1b016afc814a080357b004490800408004456329b880b4080017b0fdaa08030200000372e3408068053ff0013e0844ebb0000948028099b040024884214005408020b10fd3bc813808862c001a0802ec3028e1080960801ddb0e806c80120809a910040c08054098c18000a13abd4000602a588007208009eb0aa784800c08300d100089481bc1a118c03e0b8bc4401b608060bb0084c880281736e8000c08002330d8bd08012,
  0x803d1f004bc08030080008b0f6ba0802a17256c0006080024b11850080140805e7300d868806c08044a502aa00817218f9b4001a556c58006a1a29bc01d404f67400024a8198001608172a90005c48030080063d08a0fc823a100001f378318823008001f73236d8805a35d7ac000a08032d10021c080aa5ef36c002a2634e800dc080dd150017a080063e2e240038080015b080037700aebd00900806f830006bc80040801e4f00843c826c08000e501d17c801e0800a612765f8808a0805a3b0003ac80460a4268000805fc38000c08001070186a080a8080187f07aef0800a081fd410000cc80ba0dabf8005a0381b4008608029e90b6f7880e8567228004820ed58003e76261c002208086b30004f88098080038b00f0c880d6082c7b900017480180800eef009f5481a408010a500618c83f203c070002a08ac849000064807092862c00080804c070197448070049be4003e,
  0x8008f5009654801e080021d00b088801e0ad3340018a52dfc00320800a93005a688024362470002e57f03c002c0453ec000c02849c0036081e4f90010a8806084f69801a408002b300d430812ca73e8800541b59b0005408017090e7fc882b2080817d0009ac805408016bd0034f48016080115f0524d0800608d7afb00003c8018080010f05b3bc8036082068d0007c8801e07ea14005a0801a1102506880ba082666b000204815254db4000240802419000ae880480e3b48000a08001f7d27bfc80180ae33c003005871c00a212f78001b80800d3f009e5082dadd7ef4005608002a177e25080707c1850007e025344001ac162a0000a0808f7100033c8056080875901162080a005c3a000f80895bb100007080220801813005274805008082430008cc802a02999800180801a510020c880460804f2d00999c8032083c565000298802a08001370284ec8022,
  0x830c8b0000f081a63fa61c00600394fc00c0080215f004e34800408024bb01a484801808005956f9ccc802a422d18000e08011d729d3ec801e0806011007660815c08001fd03348880e2080033500bd0c800c08000e541cf9480d2080002b062a48801e08079d900099c83d8080438b004af48032080078d024a788018c49b080016080008309ca2c800203e8d8001c80688000140801d4100246881a2100066500306c81a60807f8d00b978803008023ef002278804c0928dad0000308006a4372400182c14440014088819500012480240873679000104804e0802ce3071fa880360433cc006008592f70001c48036080031d04d6908076080188f041e7480a208007271be940800c02fad80006080022309af74808a08019990037988072080089b04b24c803254784000846555e8007e08040b7005ec482f202ea88045c080007f030a20801e081882900120c8020081b8cb001904803a025ad001101c7c900196,
  0x85799b000104810e080016f01b148803a080b1f500153c814408011830031a480e402178c015821a43c0018080257302d694802206f69000080801f01044a20800c2501f800160542ac00bc6a4e3c007003336c022208002a577088081d431eca8027c0802c93006060802608087a100304c80121c98500012080028106420480060839209000340805a03161c002e0801279104cd0808608060e90026a480be0ddb3800500808fc90041d880d009592a100001880de08008dbd447448026054760000a01e45c002606b8000012080157d001ae4802a0bb328001603c60c0032080004f08003370e3d69004e5ad4440048da723c003a0859f930000788026080058f06f2e48054080618b015d6480e4080013d01dd1c824c08a0140226080df4b0036a88096d3de740128080011908005b3021bcd000a094ed800ce0807a930004c48034046eb4000808007f70bfc848082,
  0x8095b70004008066080040912eb8480040801367006ccc8018080232700159c80a20803e6305cf58804a081a9950018d48132080139f0b98c0809009799a7000020814e08000a30417b48042049f80006c49b5e800a20801b3100579c8026119a58004c080202d0355808038080bcf30003b0801c0800de7002718806608070cf000d2c801203ed48005c08000710e2210815008048470048d081f20ae38c012608008156bdf2082320800c07022ecc801802778c001e0adf100032081e22f0002a480a2081120d001fb880340800c73013c808020080acbd002840802208024dd0a497c800e112120000a080247d114da48060080dc3f0019ec80b608005d17caba0806408000f10800107013309004408005fb0034f0800443a2c80024055b00016a08008e100f44c80be0802a5f016530807a01b44c017e022bc001e813c6100094100001d34816880083dc388000c03566000580802ec1000810803c08032350006a88002,
  0x3c66c8004608013d90df8e4801208047830025c8801a08001b70800427013f850054080031d15149c800c2e6984000608012b534082880fc451a20004e08147e300178480360881da50001288012080cac300163c8012046ff0001608027b9022d7c802002854c024a03b1f000c8080df5b00154080ae231dac005440684c003608070c3001010815a2ce1dc00d8083c23900009c80783c7ca400140800d0f001f1c8024a3177c001c083447d000234802a080146b0de3008020080089b0039408084185db80004323670012c3dada8003c080043f0094e080662f538c03780a0dc401580800c5f2803e4804608033b904c48880f86a3d0800460800059080013913f59d0032698cc80054080031d03e5a0801208007eba09594802a080035b018c98800457a860001a0800cf700218c801011c6640122080015d00fa78800a08000b5080010103f80502f608020ef03837880700884bd70000788134,
  0x80017f128414800c08011c500104c800ac4cdd00002336b54002208008ad06ebf8800c080214f0cee508012080020b08004ff0074dd41100800e1d049264804042c6e40018080b1a9003c9c809608010af002730806604d0940032047fe00012076874005e080380b0018c080500800d2d2424e0804ccc6b28007e11b734045607476003b61ed38400f008069bb006a1c80e202a5d0001e08477e900029480840804b4001208016d304369880320f12d400700becd400503466b4002a02c5700024080015101ddf8803402268000020cca6c002404cc34004608081df00025880200802a83002a88801c080006d08002e3131af14020035ad0001e02449c0082080032b005e50807e7765a4019e0b1e28035a0805b87002454815c129d2c000c65958c000e080049d060f2881d236126c012008021d7094e54803c0800b990087cc801a,
  0x8002f9029cac800208020a10ba44080583c6450000c081b18d000108800207a00c001c0366cc004e0800577019e608162087d6cb00008480440b8afc00d20801529077930800c08129c7001208804e4b57dc00346b14a402120801de101681080ba0854e400300e18cc00220801bd101e1c880380862e8004008002e70714d880380291380318080871f0005c881ba3e87f40012082bd870000f0805009f1f0008208145210000b4804e08011472f2170808615b44c0016080263f05b5a8802408020c5027330800e01a21c00400800b110130d48054080427300285c8006a2432000860fed2c006c03122c00340800dab0022148006a26468008c6f69b001320810e1f004474856408000c7065944806408011a7010d04804208009490021488090080074b004a588024080161b022dd0800c08005930d8b28800219ecc400580800eef0107c480081a65e4003c,
  0x90ee1b0000388042038e6400c608004ff0034d8813210a6ec0018087a65f00007c800a08007270061b0805c0803ae5000a28803a0682ec001a0804c210047b0804c029b08007a0bdde3f000004802813c05c03a20800161080038f016d11001a0800eed0fbd7c804c08178df0000e4804a080085f030af0804c080b413002298818c0802029077880815608036af003f6c80d402a71c0028083750b0002ac8008092eac0006080127d046940801002e1a0000e0800db7001394814e62e5d8016a080e93b0004f4800605f528000c023770001c080016f00c8288068027058001c0800175041010803e08c615700002c80368fb7f801425a7314006812833c00360231880004100003da5d800802608006f103212c80460804aed0016f8805408000170800065150a81046e0800be10147cc8048080286704239c800208002cf016b10804e03145c000403e8a4000809cf1c001c08001b714588480f0,
  0x8015b50bd12080cc269fb80062089ac1500008c800a08003ad04a79080080809c230060a08024109aa80024150b300004ad9b680024080001308006550d5c0100020814c59000f1c8024c5c1340006080952d0065388024037820006402e7e800c068563800a20800e870bb344835c55ee2c0162144ab80186080da770009f48072080b9890002488028080017b637b18801e08bf2c00d279a2f801340fa190002a2291bc00de12dc4000540800b6f3a38f8804c08003f104cf80800808003a1a06bb080420681f400161de5c0008a0802813001a1c802a08042290027d8801808013df017388801e0250ec004404073c0028080039709c96c803008004ff00d854843a01e040008208002cf01ee64802002fd4c009a080d979002d48800629583c0054bfb2e4002a080028100c6c080f805ab50016e08004c12b6144808ab966e0000c,
  0x99f74003a034d280012080f86300014480240800397038c9480300df65c00205c424400420e553800580800a7b0320b88086325724001036d07400506f42a40016080121f003570807a058d9c01840803e2f00e574803608004c10033d885f61f5ff4025208025ab007258803010805800280800577005bf8801e0810f03003a7480f2080439300b0d8801208043270005548012080067f36cc2080040800509032fb880121b557400060800c8903fb5880020807f6d005f3c80120800419008f008088022d10009e7e17b40010080e585005f34801408080ff000344800602e460000a063534001452cbf400423a53e000360bf224007c0a7dfc007208012b908e8a886c811a298001608007eb4443b4807813d5bc01e218f1e8000a08011a102cfac801a0505600022081279f0024b4802a594648000e0838be10000948046,
  0x8013810572dc807408022f701c66c800c0695b4001c516804003608022e10043988042211194002a0805da9001770810e080226307bc3c828a08001b12eb1c084ae18f24c005408001cd029e5c803808003b900556c802e3cd4100014080020b007b68800a059c4c0012764310002008040210012d080047c7fe800060805a1f00129c80621ddb08000a1b93fc002a01e8d0004215d2cc001e080024b0800493017f7100320e9d7c00360803c530017808004080116301f8a880143c4eb000540800565006da8804c08033fd023f1080e60801bef00799c8010080444504896c8078288504039205705002f40808837000ec880184ebfc8007c0800083025e00800c080ce7b0001c8807e08005ad6d043480120800d8d2bb5b8821e79384400a822f39c00225bf818001e4fd8ec00060801b31000c90800211ecac002208001bb017ce8800608002690287948020,
  0x80758b000e6080220826cdd00006c801ec64560000e2e847c007008013870013ec80aa08006d3002530809008026b30915b0801c0c673800240800e17002790806808008bf025de0800a080069da7940c8092080004908000f13dd39900220845e9f00018c805608007d30365f880280a123800c801b1880124333e70010e0801087000dd480f0080d5df0021fc800808c303d00001c8054080078b29e534803c080067906106480281d28b400625a05f00036080259f00365c80180863d6f0001e4804808002ef00f97480ac0804be300f45c803c08004a903d9a4805a08006a1002e20800801fe50028808006cd010a8082ca03869c00100806b950003cc80aa026de8003c489d0000c40803419000fa8801a08004e10bdb8c8016070ed800300803a5102b2788008080096b54e858810e088b10300001c80542c4d6c010265266000ca080013d03f324807e080147100219080200b5bd0000c2ef9580046,
  0x80003b072390805031f190002e8fd12c004a0801a2d001880801003a6e0004408004550524a8803008301c30000c8806c080a43b00806080640800ed11003c88018080a4ed000b288020080121f007978801e29da6402560803b9b00048080b00800bcb08cc208222be660c02983c5ff4004a08005ab0b6108802e0804a89022e3c8042080295d000cd8805008003010b1de88004c9a5300018080f791001aa080080807fb5000cd0806616ec1400309bd994007c08022210fd92c801e08016250075f08008138520001c08003a10172c880500800d815431e8801c0860a7300021080020800665005b7c805a0811e87000488805e08283090000fc801a081925f0002f8809409de000110080230304e020814e080172710250483f201fa6000ba72397c004602d9600174080112701f1e8806c0807163001fe0802612cd04003c21c55c004c0ade8c00120801d4b01e2a0805608117f700019c802a,
  0x8006d300228080e408085d5013ba88002080ae1300130c80100846cf100003c807a08000c7080018517a9a100760801549001c5c868605c87800b202daa4003c1b50c40014083814f0004cc807085f41c00326adba00012080496301fe74801808003cb0132d48016132de001400800cfb1bcca080b808853001640807ed30006888004080006b0fdce080143ed878001608001eb00d6ec803e066ef000060800d1f03cfd48024850d1400420814c2300048880040f1f5000120812cf7002b4480b0d441b4002218802801f211835c00f808004a33b24e482f801d364003e1024a800a207847c00340800359006f3c801213d0e800b636968c01c608004270b6d60812e1ce5e40034080059f003e048044080010f08001c104e64d004e0882969000068800a08b224000276c5a000700800449035940802406247800480801ae3001d88805008006490287f8801c,
  0x800f470257c483d40919885000014801605b45800205c5c580004080264b000720800c0f3138000e1bf2bc00dc0e499c001a08000e502120080040800aed01b79880242a32d0002c524be8006a5204f400a2080006d08001f70cc6c100120d16dc000c08024f500a41c8042a6938000140804d05004298802a082662f00100481ae08027550044e8800e080010f080044f0475fd00047ef87c00140800eb100b984806a7528c801d003596801ea08041f300261c8024106e3c0026621980006608039cd049d5c80820800ad93d5e10806808012b3005f208084cd4498010877ee3800dc080125f00f9308008080335b0026008052080478700af5c804e02b8c0003c08005bf02476880020801633004774801008001a301abbc802a080004f08002b305e9b1005a47ac540014105934003a76f9800026026e3c002822e63c0056020408001220ac4400ca,
  0x27b10400048504dc00180803c65016f74804a08457070000f8802e04899c000e08001519af000803c0801a171792b8812c309eb003d20810d3f00094c823e1f7eb0007408c2bf1000028801e080031355c9548030080125f089e8480900803e8700973c800a16df5800780801085040668800c080085162a030806e1e3274003a0800097036c00810a08006470639dc801e08008db31823080340800be1005b6880960800acf02bdf4804e02a4800024080adcb00b5c8806e0800e8f016dbc81b40802d3b0053ac8134140e6401bc06535c01d2080038b12dcb0806e237a3400060b713ef000008807c3bfcd0002408020770010088012688e24009208001250800223023201004c08036070024a88036a9c80c000e0800c830041e0803a08004e1731964800208077c5002108801c08000e3080010f26d631000c0800653003438800808001cd012f98803613b1ac00ae08005bf00314080d808093010008b081986da3e00292,
  0x90a6b0005616ecf4000c18301c000408009a3ae528c801a04669000700800d3f022b308012912a440002019f8800660885a2100005c801e0ad26000c408007d3006888802c342dc0006c6a98f8006c023e100078034c600064080049d0299288032080041b00404c804e0842b750000f8800608016690268348006080025f080092f007941003c0800a7b885bf8807609276c00560803c7100413080b2080003d0752dc80240801ab9000a5c81b80a970c001608022730066a8800e2ed60c001808180490004b4827c166d8c030647cfc80018080134f00257880a80815c1f0002f8801608014590420e4801e0226b000240bb398007e080219500192c805002b424007608100fd0001208002a378f400280bc664007e08037c9000a50803608019510303fc80e60e37b8013003817801c2080564d0006e4803c0800e7115176480180800175080033d047f650044,
  0x801ec701a6a88048758878000a080041b201ef4801e080c6230010f881020840a4b00003c802603c958002add629c022608007130027d8800e081ba87001ccc80580800dcd004884806608009892929e081f2080038b00bf9480021ce5780046a0764c006e080eac5000bb0804c02ed8804da080043f12234c80380325fc003c081572d0031f48042347c4800100800fbb00151880c6080a26b0022bc8018080463301004480200853a7d0000f4800659f0b0003c05bce8000a0801655089d3c80140800107080035903ae95000c83909c0010080089b05a5c48048a4b9ec00da3e7680002a0954661000014801208009ad006358805403046001140359c800102df5e800260c3620b0000048012080077981062880fc47edf00208083f57d00006086de7877c4001e0800053080006b09ee09000e3f73b40030081135100455c805a047348001c08013570012c0801203d2240036,
  0x805fc50008c080225671a400323d07c8001212d634003a180000d569a00c06203265c009002a04c00e408011ab000dac803023a194000a0433e0000cbb186800e00f8f38003c6c6190002208092870001d4800608070ff0015c0807805b83000d808000df08000f109e8e100660de2f406d408008dd003aac801e2804b0004008021b500d0b0803c08001eb25a178801403ce30000a07761c003683cb5000181af5200074a9eed8001608009f5102e1c808c080090700341c80360803d7900f2d8801206ee6401d858e2ac00260800b8901cfa880340801499018300801e081ba070000cc80540800df313edec803608008ad00399080080e74a0004052d8e0019407521802020804e8b0018fc806608430550000d881b208138eb000cec80343a4bd4008c080e5cf00010481b608064f7004798802e0273fc000e08082b1000260800c,
  0x8065210003f880a64d82e4003c08031f7021c3c800ebc41d8001c0bc910003272693400100800e8f0ddb1480fc4eed3c0044080007108000d30c7a1500d60ad9a00008080027701adb0805a3f62cc0040090bac0074081385f00035c800c01ad1400701a352c0038100003dd63b5c801c08002b305574c8014240de40084092d663000014816013917c015208005950a0b40817e08051df008e74803e7dd9e802d00802a9d01046880400ed49800b60800b9900394480e405d374006062d83c003608000e98bae88804c08002cf399ed080080800617008d20806a519504001808002ef03b43c802ad547b800080b5a08003a08c7e4000c0806fe9015f3c806608039b3006ba080f8083925300025080ac25fe480260080144d005f0880d08a41e800fe2c61ac031c082e3a5000294808a1b73500002090b0550000148094080451302bf748002,
  0x6e75800040820dbf0015f080320aaa7c009403ec3400620800cc7002a8080960821899000c94805207c3b00008080aa350022608004138c4800320800bfb0013fc8006cbb358000408000e3080064701db210056080052f008c3c801258e7d000880800427020ac081ac6d7fd8000a6ef66406a2080a061001590800808001e7420380800a02cafc002009617c0022080011504bbe880562ef1e4001242389800c44a5d1000245bd358000e025c94002e2773b0000c08022210040c8805c080006d040d0080300803437051ca0801620a084000608000fb09c01880141e5b40001e08008530077ec804e337018000c65cb10001e081704005a0815cb5000e60800a97a16c00a834ebdc0018a44b94005623f420001e0803b5903b4a480100803b3906485480b009545c00940801eef01c92c866e08007bb0387e0803c,
  0x2cbd34007213642800ec08001d303b9c081ea01e3fc000202a298008a08b4c1300008c800a080004fa02e4080020246d4005a080654b005dc88046081f23500014480140802d9d033f8c8024024cec005408948ad000074801c02a4a4002a08000c70202c8802a0800fef0017c48006083ce8006c080366d001aa08068746fb0017808008c3026760821c080983b00175882b8af2f78007e080013d7f13f4800e2afce00012299164007e08000e904f000807208089fb003db480be0805897002220809e3598dc00461ac4a800680801f75009a48806c61633000060835d1f00052c80160802ddf001e78802601c48400160a8480000808021dd0030d08112080089b44dabc812e217c9001c80800137081e20805208009ebd46a6c854c0e703c002a08015c50ac5308068624100005eb586fc00380257d4003a5a0a20002a0801a2f01299c801a,
  0x80594b0013f0800408a8580002080a9070050b480040898fff0000e48026080036d068b90804c0802ecd006588800c0cb520004e0810f19000bac8048080002f8d3e3480620b7df000040800ce502fe988044080002b080045d0901a100460fa80c00a4080cf9d000b8c8076080014b0d9c20804808001670311d0801a080468100c1ac80d20800ae7492e38808e01c97400061506f0004215d9a40036080655700c720800c08023b1002508800e0801b3702443480040803ba500e2ec807e0826b5700010882ca8db82c01b0082f4e300012c80841a489400300800551080062f0059c5005c9d71ec004e080003b08000530737a9009a0800d1300a47c809c159e4c01400d48dc005e13b3f002ae0800dd3233ee4801c9dce6c004a080020b0204588024080402b0381a0802408022310406e880120f55ac002a3d3a20004608000ef022f8c80782456dc002630d4080028082ed030000d8809c01a2b0002a,
  0x8013df003500801208010f30c94c4802808015491ab35c8012483d9800080299d8000a0804229039aa480660345a800ae084ce4005606635000341e8208001208000fb031b3c80860800119080076d01301900a008004630093d88038c5be580094080f6ad00030081be08cb7a900002c83780800ae5016b4482a024943400d0082aec3000054807a0800fa131cdc0800a73afc40054c1b96c00200800af30016e48022196080003208149db0035e4801208a7b800120306c4000c04c99c000a0802c930015d88024087c7f3000060800603b64c00cc08ecb7900006c800e08020ff088f60807001a4c00008080337f001ab08028479d60007415aa3800281cb7f8000c080026b033db080120801edd00096c80540802a6d00275480320295a0003015ec8005d42884c8005a0be1dc032007c60c000628026800720bbbd9f00000480a2,
  0x85c6e90000f480ac08038330021fc838c080365900a0048006080a3e500bd2080040804e850012a8803c08067310002a08002080100f03bbb480341fa33400ba08037a3004140807ec99d74001a080017508002a10138d100ac07cdb800080821e450003e88022101d54007208014cb003000800c256bd8006229a37c004808084e300026c807808010031cf4e480ca0800281013590810a080162500187c802e0804e4f00a0e0804a080163302440480420814cf50001288010080021d008c28808c0800da3018d3080580e45a00066080013d00d67480e4451cec00141609dc009c0800a571b13ac805e08002d708003fd020131018c1e538800ec19c300000408002ab060e8880080a97d800300b9578003c02a1700264080374500078883000807dad002378803a36e22c0066080059509c888804a08006f741b394803a080025101bf00802011cbc0004c0800827002d78812c0abbd0004eab35ac001a,
  0x803acd022818802008005ad002d288046082356f00029480840801e2b0360b4801e0803cb5003dc880026ee94c00060802f09001568803032b5f80052080ba790017ac800c080864d011e748030080357106cb4c8018080082117ac8480080800b6501b8fc803a0821691000078803e0802479001a3c806c0800c110110e480f001d434001c08b028b000024800235a278001604eccc00120800fef010ab8802c08049e10333a08102080015dd68c8c8696057e3000462fe59c002408043bd01b3e48014157b3400103cbd2400720807f150015f08012080044f0036b4804202ab580074171820013c0801d7d0404e8805c080032b514b1080e208005b3284c9480683d2e0c000608013d90be2b080460828bbb00009c80020800c0b4694c080d008004090137a08032082692f0002a4802e0800c951505a080540805347012828805a0807d8f00192c800e56963800122e0504003408076df00228c816a024e680036,
  0x2b9c8001a08051d3002eb4806408005cb005874800808062510036dc801c38f1e4000e0b733ed000008805a52c25c00ea080e4f50030e0801e08032b300075480640808f5301032c8032080017f55e2988016080991700d0d4800e066eb0007e1b8f14005e08001f300c6d8815008004eb022a88806208004090052cc80de13ae4803c4636150037a0be749f000004801c0800d2b0763d48006080101f255f18802c04108000780e1a90000608075b50007648016059e98003e080067f08006d9002efd0012413278009a0952beb0000248036080016f080044500a369000608040a902040c804a0800a311b2d6880060800a67006c74804008085fd0089c4807a082fc6b00048880520b8adc0026080122b003368800a0255e4005008002dd080080f006b6d00160800af16495488050081cb07000098822c080e6210004508084699ee802300801b9d00539883f008053b900036880e208004250036cc804a0801d9900c770804239b5640022,
  0x911880018080149900583880600868e0d00004880600800db7049cc881ce381174011a53b8d8018e0801181001bec808261cc98008a01b6fc009804f33c006a7d96d00048082504f000b4080140800b57003f98808e3599340056047bf00142080009706273c81ce0cddd00060029430001408247f10001e8800c0803e1d04f5b0802a080260f06c8d4804201cdc8001812fb4800c60ef09c00720800a4900711880362a1564004808004d50055dc80b80abfe2900000c80180811069000174802a0c2268001408002390ad2a0803442157800260803a1f01a3ec83d608002e7101ac080c6080544102504480b629f31800280833f9100004880560800fa13f461c806008012d10043548006080026b036380801e05614400760293e8003c3d776000980800b3f0e65f080a808045bb01f8e0802e0893f830000cc815e0803db50039288130080040700439880f0,
  0x8080a50025e08030080023b214f8080c6080e3230009b4801a0804801004fc080360f9b5c0010222114001808062410016d48090080f53500087c80fc05637c002c394c7c001609a308011a08095ad00732c801408092c002408086d7002ac4800c0801d71001a54803014345c00100ab35400c80d71bc0090080017f03338c855e082ba690005c082100c4ae0002267b624001a07046800040236a00012c81d5c00149125cc000a04fa40000208008e10a2be4800a0800b5d005d1880a802cc28015219ad340040d7c5d40014094ab40094080004308001f313c53d0012150cc00026dd64d400060804409000c9880100800df3058cc88020080080f00207880100c80e800380808609013288803c08000e542670080b808107530002708036080162527e5ec80060800335072618807802452800740800089080012504a441002e0807fed006b1c80ae,
  0x38fb2c004a08011a7027988801e0206bc002a06a568003636dfc40010a5549c004808b98c004208220030001988024080269f004aa0801e9429b400242cfed40096034530005408065f3002a488026025234000a08272390003a8832a0813069000ad482dc07800c0086042490012c08060f50004788016080eadf0007bc800e0800e1d1706f0803c08425ab00009880580836d010000488084027c00000e0d39c4006a0812b990017108030972ab00008080e807001ae0803c080016708003ad041de90004044be0000e08003a9729cd480540803f37001ef480520801e07016248800802cc78004608023e300a89c808c0ab2ec00063791d80070b59b1800020800d2119fafc800c0801fa501621c801cc5b68c000801d984003008102230004ac8064aab6a4001450138c011808027e300347481aa08008530c0d20818e080b8bd00034c8172,
  0x8013c302bac082b6080ad810027e4800608803570000788002180cec0082080006d02a0c08056080022d03ea8c8004080543b0007748062086ff67000028801808d1d8008a0802b310506d4800a1b2fd000140822ab70013a88010080fcb50011b880e0a86d28001e0a7f8c01381b6004013208003e50cb6d880224c5fe400122a9c300050421eb003cc2d3538016808076030002388030050b58000a08138cd00285c801e08003b300550880121bf9cc00180800f31126cb480360800a1303ee0880180803865073f08804eb8ddb400180800469045954808014ad4c0028080010d1db4f480060386a000181fc530010e08023c50fcda480080801ef701db3c801e2d5708021c08050c90274708468218c00021c4f0a4800100800a7512c318803808000ef7b8e28801215a84400280802f11000f54802c080077300640480fa42e5f8004808524050002e8801e,
  0x1a9430013e080017f00f444800808038cf00215c8046080153d00fca88012d3f224002a080006b0537008026080009713bde4807e2b56c8001886975800180805999009688802408000c130eef08042080019908001b702c39d02d0080d28b000434805e318a500024081aeab0012a8809608003fb0d42a4804a08020b10565a88018d08308003c08003290c838080940801f750499f88068bb3bf80022096804003608067c10043688038080095f003f0882e827c808003a05222400148b7a2c003408013f91bd314801e1e3378001408001cd08003c701f071004e08020ff00134c800a08003a9072d808084080ac8b0008b8812237c244001608003351cedf8800623ac6c00260801949007c308100080b65700075081320800cb91fd1b48276080000d890b2080180801bf70021f08032081c3cf00096480420801a35081f3880ae08098a7000484800403b19c0014087cd05000034808e0802753004ce080c6080177b0e880c816a,
  0x1000035152bec806c08004b101f494806608003d7079518808408022730089108060080017f953d90801e05eecc002c0801169209a34802a081b4f7000a888024080029500b2c080120802a8b013d548042080298f01244880060714bc00163deba0001a8d28fc00160c738000a20825b9b000d44804408007b503b7a480721d27f00058479ca0010e08002dd03e8ec802623eee8078c5a832000240a062510000088034080178d022650800e080049d004bec80960802a2502c97880820805c330002ac8050080227f008b348058080028701f83c80140c7557d000004806408001af03c5ac804208017e1000ba0807402bbc8000a0a76f400324c808000240c1f48001610e62400121b44280030525a98002c35e19000a60bfdb4002a0806bef003750806e2ccc84007602845800fc08003fd059790815c08030910010f884c41dd5500052198b4c00ae,
  0x2a07c00060800265648520807c08031ff000b2880ea080055d00b94c80180801cf30aa43c803c08011d1218f34802604e520007c10c4b8001408003df081040803c01d5a8002883e818003604b06c002a03b80800300808f7100fc188054080061f028110800228c144001c70f44c00426856b000aa01ac9c01860a8a1001da080378d001f9480c6080015b08001a512abb103400800ef9011c708024080a76500b9b880180965b800c60a7c4c02124e52280018080166d0244488042089954002802a8dc009008005b308005d50036e50060093a8e500003c8048081faab0001ec800c057edc003281b2b8004623d8c4002408000656d662c8008134aec0022333810002608007cf0047a48004080163d000b34803271e7680010213c480014057fd0017a91b6dc020412a8c401687045e4056e08019ed0571688006,
  0x4a3d58002808681b5000108801aa1557c00040813fdb0015e480ba08023bf073848805a080a6e7000744807a08020b9001190810e080022d01863480ba5fcd800066b528540360080f787000fec80ae3e9d68004c0e7600000608001750f891c805a01d4c0008a025c14008408008f577fb8c800c92e914004e0808d5f0093308012080032b009714800e08007b5080810801c080016f01b828802c093dca500002080060c191c004608008290261d880660801af3188bec800202d41800100801565019848807208033d3008484808a0e0220010a08005e700f5a4852e0802fc300cc5080300814099000130804215b09c000a70abc800720800e590012b4806cd5654c004a08001390fc118803c3b2d90020428b9c8000408009d906c420804234fd64001e0809271000960804e47d6cc0024029c1c003236a708001023ae88000c586b60007a,
  0x800e7d002f448040080006b03c48c801a08100a3000988805408034ff0004f080280853d5500018080c808003a101fcf0823a11536c00d0080004703407481340805e6902bebc80640cc45c001808001c9080023905dccd00140820d590006dc807608dd9890000188014080048b00a24080ee089304300003c8194169b5c007208006a100b9a88108080bc8f0064d880acbdd2300006089ae400620801159016de0800a08bdc4007808003f106e64c80602609040074085a5ef0001cc803c0a238c001c0828c9f0000cc80f6080b0050001f88164080022d080028d042ef103000804be50123b080360801fe7000f44803c0cc421b00000480881025dc00420804f87000558809201bae4000a08121af0041a0801208002ab00b3f4800635c3d0003c09c8e8001a05c7ec01f6772f98003c12cba0011003ce00009408005270a6cf8803808009f70219e88010140aa800566b78e4001e08008a504aba08054,
  0x8002234ff9948070080010100ed3c802ca5c4ac00827963b0006e323b8400f40805d19003d1481dc26b55c014408004e100496c80600801b2f0418b4801608000f1080055702e4a1001e083b4400ae608a1800444efc4000460c5b8c002ada24a0005469469800480805a6701cf988048552d38003806d478000c056f900022081718b0024fc8024080046901cc8c802a01c530003e633d9404840808ad10015cc800e037df0004008001510a6cb080060817aef00183c80080803853005624800a29a8a0000203315400cc75f1dc000402787c000c08051970016a4806c08095090040d4803080c67c005008038a7000c4480223c235801020802cb701bd74801402cd4c02f826a2c4010a080760f00c8f8802a0a3f0c004e0800e1d016df880060800313069fec80584f80b4002a0d14180006082fd590000b48050,
  0x881133000024800e0801093076760804220df7c00660800071080037704d8f100ee020ed400862b9ee800c4080051100a860822213f35c022a0370b80004080025f633180808a54d1ac00260800b1b062920804208000c1080068501dc450060080047f5b7b2480be08001257bd4a080020948f0300001c80660806dc300e87080e2036f24006e06fef001600bc13000a20805f33014a6c804260c5e800021bb83c0048027bcc000a080085901ac4080263a1d6400760800fa30048a8803c080612d000a50825a09f53c000c031f3400580278dc00020800503184ff080c4083fc6d00007880440806ee9000580802a080013700d64c808404cf34004808ac691000094811e06bd7800783e839800720d8fe4000e5da8f8000c08003a9054010804008004e102dab0804208092bf0005dc82f0084d95100019c801202b8680018692138009c08a160002a,
  0x8004c703cd8080686cfb5001920807c37001054819c0a0f5c0042147630005a08002a1005544800e83110000240800337012da8805e0800dab003d8c8012080152b0b1648809e0803a27009e148060200b94001e08328b50004a08496058cec00901129a4004404577c0022080aced000288800e4afa64001608004eb00d5c0809601cd04005a07986000860801e3d0d5e74810c0801ca50014c481e83a3054008460062c007804cfe4003a0800337a23f00803c08024b5001f688050d07e88000c0f8330005208001c12c2e9c8062080132d003e688064199fe000f20c3c74012008032e9012314812406765c006208118c90000d0807e04a7c4000a25fc2000660803c1700d5fc80fc35f784003e75f1600024156788001c43f7a000140801bd9005218800411c9d00060d3bc30001808020ed0631808042,
  0x3189a0003008027190014c0802a1bdb740058b49edc0014075f5c003a081794d000d20801e979884009e0a7d04f0000088042080758b001dfc80241000053515324834208676490000b882f4080099b062b10817a0a2cbc00460877efd000090800c080004921bcb88012080244300291c802a0800305051ea080320803533000604802a0803e09001538801e084e68b000394813208019b5006008805a08d60cd00005c801608002a11a56f8800c05949000120461f4001e08000a75f307080720807af901860c81b60801d7d03bb20803808012470a3c90802e08001d30226ec808a08000170bdc0080060800a8b01941c800cb8572c000808051350004cc800618d3c00028030510001e081d08f00060c802408000b50d749c8084080b11f00573c802a033d50020645cf4401f2080085d014d20805869ed900018080427d000e408012080011b03ea6c80180944b5300000c81a00800be1336c74807c0b5e54005a,
  0x800e87008e6c80220800049057ea080740213b802ca2709dc0588020f6c0054080045500686c806409b1abf00000c8024081acb7000b7c8048083074500087c804808006530056648006081e29f0000f080b60ddda4004c4463f4001a0800a812e3e88805808d5e690000188002080050b045d248022081f90900030080380800d8b022c30802e01d66400025649500006380c8c000a082a2110000908078080815900222080140800f5b2e97988016080708d0004ec806e08004c72a35508028046320006617c07c002a2a49800018126d50005c08a728000a084d5130001a480fc0ab0e4006c3b98a4007a6c80c0048a541764056014021c0012080018d018d788004051e400006080006d1ab974801e636138000208004ff03488c800a06bee0000212367c005a08016af007b68801608005c9079134802c08008510f3b54800a4477500038,
  0x34653c00120c439800422a03cc000c08002ef17163c800801e0d400060800af3001580800a58a6940030080268300075c8044080030101f414802208003a1013440808608023c90359b4808202d5d0000c0800d4f006d38805c080bb9d0002608052097a3400685f11c40010042c3c004411180c002a08079cd0076d08088042ae0007a080034710bb9c80ee02427000180845a00030082160500018082303b3aa004202c456000dc0800685a70ec880180800b299686b8803c023b8000080f63b0003a0801237002c1c802c8bb874005ad58c3001541de878000c11c0d000129ee2e4001e08002e7030990806e080425b0164fc801c110c4c008c02a4f4000a06a770006e0805ca700139c802208007c300f8d080360800265006e94801a080021d044d50802e0b3484003205f410007275103c0024,
  0x803455008124803679ab38002c080092f003c10804008012530029d0809808021f1002c00801e74c18c00240800013080028151208500702ce284002a259278036c080b0cf0006908072080006d026f648026080a1fb002540804e74eba400a20830c770000e0801038a6c0004ac94c04006c08b72c0214080017f0a41e481e60801afb0f3ea080de080015d00a794802ca9a1c4001ca1bcbc001a77d16000240fd2e800300800b1119b9b880240800239015bf080100810321000270803c081032b0041e8805602d35c0004096fbaf00000c80f0080550d00057c80142e81ac0010080042d10584c8002080006703555880123c2ef4002a0806fd3000880801e080107900145480060a71f8003c09814000de6f71ec000a0800f59266f10843a08023510064f4811e01a34003e0080004308000472ef181003008016450063208054aa91880012084d5f700008c801e168898005e,
  0x803001007ef480dc100007f06f23481100918c40178080184303657c802a1078e000e60800ffb0058348624080036d04af3c800c093104003602e898000a1cbdd400142a4e0400100978b3d00000c806e08009591b68f0801e0800bcf0014ec80be08001b7029778801e11177400540c94a400187cd0c4001a5810f000240804a87000c98801c02c7f0001a1000185019acc803c0ac9dc002e0800de701cd888006c8bc5c0008080179f147f74801001bfcc001e080078d067470800608062830004748008c6d2dc001003015c001208002a1080c70801203d20c004e0202500078236940006012738000120f3684003004bce400a808001330afbfc80983fdd2400e8080028303141c801a0264c800e8080003508001c965551900c60840d0b00018c8282056dd800148aa070004e1dcc740052080199301a4f0801e,
  0x20f844005a0807af5012ac8802408034bb008bb0801e2a2d6c003c0804c1b00558c805a0688f8006e1502840450041dec008a08023c5003c68800a0801f010035c480120801f7b17c28080321a1f4400160801387006750800619a2ec005c09b8b93000014800c131eac00460800b93048f1880920282d402140800133080023903f80500180803d91000bdc801e1a97f000060801723000c6c80c806f9dc001c4f6a9400180800f5300312c803e1582f0008239d68c00080800f5b00352c800a08006a30c9528803c0801d75004a708146080148d04193c81ce0b11e802a008000c501a90881e6591a6c002e0806dc10007e08006084ffc300003c80120823fc50002108020dc77b0002208009ef023184801a01ac4800360803d9d019dec800408091bb001b84800c08496f300003c804e3dd250007e0b69ac005a08000a705d3608006080031d0bd0248068080a3d500883c8024,
  0x41fbf800142cb5d00082228bc402000801aa704e4e481ea08008e900e8f880720800b6f00cedc838c1d5214004c01f17c000c04f59c007a965e18009c0804483000d4080b803ee50001a0416440018021184001028bec40014080f4450005d48054080443b0003ec80a617c1f000240809e95000be8807e0f3444002c1feb84007c0897b7300006c800c52b62400020801e4903bf8080240800d8702a9f8809007f10801c8080047f00866882460d9c4c0016d2a4d00078080035b006ba0801a08009498680c4825e7024f0006a08008836bd7bc801e0a6fe0000208024cd0062548076249690002a63fcfc0026c5a35000169d8ef4003e1af6c80090167e180202081c439001674807a0efa700022083f0fb00006c80487b3c8400300809e8700d71c8086081234d0035508028080f5d1000600802a,
  0x82384f00032480021902d00054073ad800a017434800120806e170011ac805a080009708004e105f5b1001a0801877017fcc806002c474001208048f70004e880161b66b400a810b57c004e0ae600004e01aea4000c0802a8b06aa7c800e0835cd100025080460c78b40078080064910dc9480600e130c004e080041b0090488048c03e88017408002515d012084a40f37c8000c08000c708002ab0a068100241616580050770168000c034a80002a0802089044284804e0800167154550819c08ceeb10000488002080a4c5005f24800408001af2dc204803e6a2430001204ef7c0052080af2b000528803607b9fc004a0800fa119e988804619dc1c001a08019330009c8804251c28c001208002bd02c6e08010080084106be80800608156610002948104969e5c003610000111916008040080050b032b80800608001753d9e54801426110c001208021b30086f88088,
  0xefc98007808005ad013a188030032578005a080065b04cb44839a0800eb91afd0080b4040f9800200c7078004002c8c80084d557f000020c2afa300000480dc081ad4f00212480428ac930028a01a4a40064732984001408054c5003ed480040800277009e7c801a09cf11100001080480800047080016f076ac100184d27300018080a37b0014e080661f7b24002a08037ab00b3c080f626551c006a08006c501938080440a9568002e080f0470000fc800e3d9e80002898ccd0004e0801ad50042548044043a9c000603ee000058081846f001110809c4d6c8803540800e8701f950800e0807d9f013454805801bda400020441a000300800373004dc08006048004000a08016f90070e080600828a8d000c6081642552d8008e085228900015c829008200630000d481440c07840006080061f04a5e881862512340048080254b023e9c801c,
  0x8000e315f5b0807e041a94000408248d1000444800606ec4000180801c4f085d70800c1093f80090080b3a50022f88086080143b000f9480d20806d250089d880109d31e80048080003d0e09e8809e0827fa90001ac80f6080ddfb000a1080ae08001cd00947c8066325ac8000a0800061080020919100500181800011224a24803608013070e41688192080061744e29c849a080166f0024a080640803e4100bda8800c080051773e9c0801279689c000203bc68003434ab50004208002414aa75c801457938c00ac333114000801a76400109d869c001208061130029e88044080013d01a0908034080007108000e503e389000c0800db7001890802c080325d004868801e07ffdc0016080263b000ff0801807bd20000e29707c007001f554001408046c9001144801c08023510188f4800208002233c9100802a601d54014208002c5019788809c0f5730004418e93800100801c8d0009788008,
  0x5e3b000188c9ca00026a16f6c005e5434c800240800139080029302e591000c08007371bf588814008000e518f2a880060801039013da480660e722000340812af9000a08802603445400580828cc900009c800c177ce400120802905007680802a575724001e05e830003008181db000510802008000971aad1080ee087a0d700006c838a0d63200006080015d037884801e9ecc580018081dc51000468800e080033d036ab4802a486ae80018038b78006a0800b4701566c802ad72ce0016407304800060800f4700836c80461ed440002419a7a8001e2ac72c02e4a4c32401480807217008154800e0de158001e0800cb351ae4c80525702e8001a09193f90000148052080c115000e70801a08725d7000044808e1e0b40013a08003a934b59c82f2080bf3900082880680801e0704f8b8804208149530003bc800a080010f05bb00806e080092b10972480ea,
  0xc88bb5000004800408022bd00717c800c0808d4100357c8056080445903f4a8803408015b50a8240805c0800b65002d5880360800d8b002c4480a208678b90000c8839a186c2402cc04f7fc0250080137b130bb480c6084d905000060802a08022f700acbc8008050fa4006a01ed08000e0801093001e348016080002f080021d0e4de100480a011000088320c0000a0242ac00320801ebb0014c880901508980006083cb0b0000dc805846adcc005411904c005a08012290c18f0801425fdf8002408614050002208028063e100036081c3690009b4806e04848800420845ec01aa080442901d45080b408109570023388210080114506636884b008006ad02a028802e080024b036f548054034e9c003208011f50db3a0807608044bf0446c4803c0800ffd0015548018080133700117c804e0805c2f010c5080080801f85000fa080168cdb64004e5e03f800c64d292c000c22fc2c0012,
  0x100001d621bd0801808008277098c08024204378001a0800b3fbdfdac801e08027e30014d880a0082ba80074080075706cb6080040802353000a3884c80818d9d000138830245c9ec0048a509ec002a080cd3d007d2080669310540046098568002c026150000c081b1b70002a880160800c6d037af4800c080685d0234fc803c08553f900024c807205533800320c9635700000481142e3ad4001214067800100855d8000608023f30050348072d7fe68001a0803d33000b6c80a608006413c2e6880443dc73000363b0e7c026a0800f0d02599085f40acc72b000008802808003a101d658802408001bb009150800e02e7e40022137df0002c08029470007188006b0dd4c00480820bf10002e480460dd6d000a802c040001408179450000e880060aaf4400220f4ba8002c0802cef000fd08016470a9c000603ff48005a08053ab0262148008,
  0x8013bb3ada68801c0a9a40001a0806f830047848094073d1c000c398fac00240800293040d1c804808051350106d4819a0808fad001e4083b808000ad0fa4d080180800101080011b026e210038080045d2ef370802ed54a1c002a08027b908d78080261aaf0400760335e800b6082c13b0003ac80280801421157584804412836c000a0804601003810804a091984b00002c80240efc0c000416aa3c004210cd88006608001b700fb04801e29838000080405500042209dac0028082076100018c83c853c2f404200800be92abc5c800419a19c002a0803a630015f0801a08000c701237c806408000a301d4fc8020081459d00166480b208005d53f705080cc08009230149e8809203bf9c001601aa4800020803f65004aa48022080061f007920802c0294e80042091bbc00520dff20005401c578009030a038007208032f9004c1480202a7a840022,
  0x1312880024086bbc1000050803c08000e9014b18812a0813edd0000cc802a08123650002d08212093274018001f98403940800f2501e7bc804408005fb9f9bfc800458451400060801ba70e59688032080a91300082c80100800bcb07446c805a2db610005417a6180068089cd450000588034025a70001e13fcd4006e0802033000d58804c08002a501b6c080680801c3d0200b08030080089f16e8908016584b44000e20f8d8002e02055c004446f324001e024ea800346594c0002c0800aed00dc48801e88680400607c2aac00d202342806c0081c739001cb8808a03a4e4005a080061106ef00800408007eb297ac8800e0906b6d00001c801e080025708002a10106a1002a081fdf9000154800a0802e0303be98807808005c9291fa8802a080441701a97c80060831c6100031880480800469033108801849b7f8001e080fb2d00177c80ba1f3e48008008001e70085b880c0,
  0x8009c700bbfc842408010a501722c801a2e4ac8002808433df000078805a080011901c764807208002c500fd8081b808f352900001080a607416c00b632ced8000a0801297000f9c8014090000700005c80100801229014fac801a14e5580154b04ae0004208000c716595481ac39c4dc0060391c84000a0a8e70001a49a17400720862221000038803c0715a000600804787000be080fc03a7d8000a8be7bc005a08097a500bb208042080002f08000c507548d0020080664701c9e4800a080018d082398807218d5cc021c08006791f8c3c851205bac80016080bf8d00039c8036080032b01ad90803e080dcb50002e4802a34d62000a008016972c99a080da47ea14001602f4c000020263140022050808005c02b340006c0acf48005e080094304d8ec801408884290000ac804c08002570c2ea4801808017092a5f7c80620fd8b800643862b0002c,
  0x801b37018eb08012080107b00d90c80460227a0003c0800ed100175880080a90d8002208012df000e6480920e759000220805cc900513c804e1c30b000481000017895c80800e080011b00f04c800c080013d0958e480040810ba900123c801e080291101387881f40800209229d20801c08003d107ec7880669bde7c007809b39e300000c8074080c88f0057bc8066080263f101ca880301f8a88003a0518f4001a08020ff00d5d0805417a088002408001af080034700c8810028080010108008210120910042710afc00d47856ec05800801e2b0008ac80aa17b8d0003a06c8c4001a120f68005409aca0009a080163d006bdc80a2080026b49b708801a3fc1f400280802419017ebc805008002e30122b480a2162f8000300ad3e0001c080059f15b448805a024abc002a7c32600002380c5400120806a7b0031d8801803dbb8005e04ef6c00660800017080003d09ab01000e,
  0x82bd470001c08012080c8ed0001b480d0087c41700003c8086080363b0020f0802228aff400020a9718004e082db8d00022c804008006bb1b70148038508c1c0022080199700553880f0d26858008c080283f014f2080c40800fef06ca688066080085f990ffc802608002d70d0240805e0755c4002a0800cb50bf550827208009eb001c8480fc080153700218c801c0800269008fac8008070984008e0800565002fd081b20805f5d000dcc8238024fb40074246d6c002a080074b1b5c60801e040a9c0028080167507c2cc809e06dc2800c04431580028570a08005c0a999000820831d4500051c804254b4a8003688b5340002d9b02800ee08002ab0bbc5c80301bf51c003608031db02e4d0811c0feb1800340800083036150815e2ee604004808669d9000074802e081afe90001388060056808000e084615300036482260f9480037e0800295265d64807a,
  0x8133bd001d108002080135d1c13ec80160804e79000600805001ee20012009a3a000c004e6a0004605b31400441d010406041a3c1c001e080019908006df00b7790008080425b003368801c08000df2afc00800608007db022cbc801802f33400181bcfcc00b6080bbcf0011d88012080047f1833ec808a0857d210002308022683d9c004e051210008a08000e508003e50220750036081d04d00027080540800283020bf8801e080478902865c809c28700400920800b8900df7080b4092feed0000288048080052f01391880be08013af005994800608005510eee9080380808f71000fe08036080024101f2bc8016091ed800320fbe3c00280880a402b410decc04a2080085d002f88800604d5d400a8080098995e0bc80200817cdb000544803c08230350004dc80400879f3f000054800e080062300b638801c08123dd003480800e0800b93604a9c801e080259f05ee2880040778e0009608107db003924801a,
  0x800bdd012078851008007bb00274880140801807093e60803608000c103b4648010076914006e08078970003b8802a080027700d91c80120801d211cbb80809a13989c00b6080005908000e9157b210094080474b04606880206a086800240282d00054058a78000608688bd0001cc800c10825c006608d3313000088800a023f3400363c8f28000208097eb000dac803c3dab940096080e629003f708156080032902a1c4801202d0a000dc0d54080018d2d608004218b0dc005a080260b00ac8081b20801c45000cac81361bdfb001e60837e0500012c814a0800071093d508014081348d000ed8800c0803fad001490800c0201880004080a05700435080960800a6103a8fc802c088cb4007016746c005419e32400f205e600005a0682cc01260800ac1222d0081620806ceb000b0c80464b5f100036080ba7f0069248006080038bb8edf88060080085900f0488024,
  0x80092b00329880340800a990026708066d5f93c002608641210000288018080040f3fe848800a7a68740024081dc6b000924806608018e50028e08084080006108002e702f4d9001239b7e4000c09aafc500000c806e9ee7c0009a0800d5551296480a40e8bf4005a080686300b5d0846248b71c051008017f50b12748004080481300ed848024ab5b44000c0818eab000204801e214f6800060817f4b00017480140ad404001024cf3c0008081f6ff00154c80847a3bc40010080009708001cd02e3ed001e08001bb1890c08012080025960e6ac800e0800f95001e8080160800283cd4acc8036080605300163880200809ac7001a18805e450c2400126e3508000c080024b0074d080562c1f64006408000435a65f4801e08000bf02c1008054a9d268006e06d6340040080149f000fe4801a083b8390001e8802208070910194ac803808029bf00122c815401dd3c01a4080251307aa9c8114061134002a,
  0x8052970007a8803a1708d40098080769f00724c8004082da93000324801a08035090134488078081c9af000208813e080337f00ca24806a1f348803d4080004708007db0393b1008808000e501e000803204414c002811484c007208df7800180803af3004cc8805a080011505f904803c5fbd3400240d3c74002608366800121f8d1c004ea59b9804de080263506a134806ea46ae0000604b8d400040a53cc001808029ab000774800c2f1c3c0020080999100137c805a0804a23012c70801c080ada10012488066080046901a10c808c8f8a9c00460802c810a07e8801e080006d1ad71480380b7a1c00c00801eef007954805a045c6800840800eb7017cc083647f2d08013403ac70000a3460bc043408009fd0045f480066aac98001201e0ec00220800a9300b760800802e9f00004059958000608006074f02cc801e08093dd0012c08044,
  0xe8cf800240803cdd001110801e0800d690275dc804a080d12d0025608268476eb0001a03c794004608697000720808ce3002cdc803608066e300024080480800373016ad0804418ad3800e8080356f03cac8804e080094f07d0f480ae095be00032177df40028084c4210000e4802608001013e04e0801c0800d3f00b1d88138080033b4852388018080013d010db880ba080026b008e44807a080015b00c32082be080c36500188c80420802c170181a0801e080020b080028104de550022031c20005a0820a010002c4803208004a9012c38811e08002410e63ac8044041f0c006a0800cf7013d7080240818e6f000ac88080080004f043018822c080862f00021080320802ce9001aec8028a9272c0032080191b001138806408069e3000990806011e3b0001e0801d7d07e9b4800e08407c9000068807804cd080004080296904b660800208007c902856480ee27888000020800d0f1557d4801e08009052aecc0803a04b66c007a,
  0x1fc1ac004a0803029021d5880160800bf5008afc800e0826f0b0002e08028613ad00080080011b033dd080f6b66ddc002a503930000c6efc4801f0092b38000c080007f04d1c08026039e5c004056eaac00aa0800283155660806c03c7a8004608000951fdc04802cce8e9400ccab283400a613458004c21955c4015208016551f0f18801c0800b0316fe60805c2a3ed8004008000e92bcff880140801f010a7ec0801208010bb0023d4800a08002a5476208804e080009d05c97c8066080325900192080260805c33005924804801aaec001e080c8570008788028080040700454881ac080051ba1ffe0800408001991bbbf8805a08014210c37748062c398200016167904011608df58003c0801297015790807008051c1000db080420287940170080194900212c8072124f4802d0025c78002a0818f9b000374800a089c6650000608036081b1550007a4801e,
  0x800fa100c6c0801808001d337e450808a080e63f0027b4806008069d3014304817c0683a401f63e73a8000c080139d327fc082dc081c05d0004988030080043f071268807a044a1c001008001cd13ef8480500dce74002a082595b0010a0804c08687c10001c8809005365800201b4f7800e20800029080002b276d5d00c671a28800b632008c0018080014b40eba480060527b000a80807bd30041208090080095f2c0bc0802a30a96400060801a2d01a360810803107000c40801525265cc8800c0216f0003c14fbf8002608021e5000f8c8012080ed3d0001a880040802fa5003540802008012df001480804e3c853c000c3917fc00401a86a405be0803b9f00eeb081620d1c6400265fc440001e405704003c0945d4007c08006fb56c9ac802608007c90023f8801e02d56c0058084f17500021c80184e33b40032059c480012080044900fc7c8034,
  0x5dbb98000c0803d3f005910810408003ad0084f8826408002e701084080d80821bad000170807e02564c001c0803e090007d4802a5a71b80012ddc5ec0006a66ae8007205ef4400ec0809e5100214c80f608016db005d108012080add10053e481060814c3900378080900800bdd0a1460803c3beba800de7d9844002c0a541c02860800061051e28811c8bbe50012a08004190b900480260b743000548e7fa800120803109026704808808171f500009c819a08117ad000ee0814208000ef0821f4801402c18c000a3efb20000e657e14001c08019ab02502c8026080dc9f000c808066067a9c01c848918400ea0800b2305ec3080881d55c0007e05855400720801bc501bea080c231ce3400ee40290000081701700048545420009a08218dd00014480121ca088009e08053ef0011bc800abf85d800320800151450efc800a,
  0x4d40c003c0803a63008c4c80924b67f0031809614000ee0803055016dc4810a08003d7041db0800642868c002a0802bbd069ad080847e19a8002e08004c7006504804e01bf90000e01d9b400340804115034c148026080023302eb2080be0804de10043ec807e2e49e80038080576100e42880460c062400a4081a453001fc4809c080013700c69481b4080044900989481da02277000861732b40004083ef650004a4802a080349700b508802c209b70004c08038c500bc2880060358a40072083b1010006d8815c08005db02b7d082c402a8280008080007116adf88028025518002c0800e9b050a70815c0906ccd00002880180802ec30031b880121b2d7c001e081f5af000e48803a0801471037adc80140317a4000a3588d8002c027700008a080091d00ad44806005c16401962c76000108085b25b0000308164087176b000098800608001cd139c64803a,
  0x185620001008003fd0af5c0803001caa00026080064702d8fc800a08000b3017700803e08162d90000f48042205a0000280800b5d0cefd081828c55bc031c08012d10071ac800c04c794001a3252380048080adf9001298800c0800853073d8083001a6f80002202829c000e09172000046bd018002a2b89cc00060800b89132b58800c01c9e0003e0f35ec0042062f2000f0226b4000040801159019218801808001f32ff71880180ec6b8003258a75c008a0808ce900dca0828208000590800067040f65007089712c00364a271000cc037ea800de0801ac9008004810a0801a17001a68801e0804dd7000d0c80dc084b8e70000b4802a08007f745afe0809616f08c00c608028f70072d8807203b874003204fea0006c0802b970081f8800a033e340020080556303179c802405d7b40036dbd000001eb8975c001c,
  0x801297012480801208007bb0239f4801e73236000420982c8100000c8116080063d11e010816608b9b7500003c8018081c98d0002f4800e14a068002808025130031c8802408000f10153c081e8082925d0000d081900800dcd32d3f0802408004d5027f1880062ca60c003c0826f41000144801808004fd006bc4807201a7f00038080658f02098080060800dab029c14807808018d7013e6480ee6199680296081117900074c805e080015b0800199045e41001e0800eed15b4e4803c047f4c0074080134f10128480420fece00034062628002608000fb0348dc801208514030000f880340804ab102ca60817a0801c45004af483f8080222100b5fc803614ddd0001e080445900172c8078080135d001244806008060bb006e44802e0c55f800de03fccc00d2080004904c3f881382df228001a0800709021d5480400cf89400622cd980001c08000d3091fc8802609328c00821338d80032080025700e1d4805a,
  0x8065e3005df8816e0800cc02280800c0b04ef34801608002a1cb1a5080061cade40038080b4170001e4800a0801741059ac0807e08012790021fc8084083f39b0003cc800c04998c003205aec0009a080001d080033721b2ed01220800755148af8809c080fadf004e10802e0800445261b6480124a7930005c01ffb8033c029560006a05d894004484e6a40052080009d08002090172e1017c32fb78025e0e5bdc008a05b738001008003f5006d68806e08f01df00001c801c080023b00aee4805a1780b0000614bf8c0014080018d0438ec80280800bcf00d4ac8078153f3c004aaaa3b8010068d048001e08003c78fc874800c080dbc700549c803602bf38003808001330157e88124081a2db0003f0807a06c29c028e241de001380372d0007808027770418c080400b844000360800b6f014cac802a,
]

theorem S0 : RSFrame.seg 52999983000000 52999983997592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114414104500014514500114510410510504114114110414404500410104500114510104004114400010010104404504514000010510414414110100504104010514514451445514415555515555551454515555555455555554510555555515445555554554514555514515555555555551555455555455550550555555555555555555555555555555555555555555555555455555555555555555555554555554555555555555455551555555555554555550555545555555555555555555555555555515555555555555555555555555555555555555555551555515555555554555555555555555555555555555555555555555554555455555555555555555555555555555550555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999982991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52999983000000 52999984000000 52999983997592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000410414010114414104500014514500114510410510504114114110414404500410104500114510104004114400010010104404504514000010510414414110100504104010514514451445514415555515555551454515555555455555554510555555515445555554554514555514515555555555551555455555455550550555555555555555555555555555555555555555555555555455555555555555555555554555554555555555555455551555555555554555550555545555555555555555555555555555515555555555555555555555555555555555555555551555515555555554555555555555555555555555555555555555555554555455555555555555555555555555555550555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999983 * 1000000 ≤ n → n < 52999984 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999983000000 52999982991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999983 <= b) (hhi : b < 52999984) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999983 52999984 RSData.cov b hb hlo hhi
