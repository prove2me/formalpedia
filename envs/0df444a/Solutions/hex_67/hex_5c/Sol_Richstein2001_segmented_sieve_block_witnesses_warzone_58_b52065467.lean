-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065467
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:49.781127+00:00
-- url     : https://prove2.me/submissions/db72a6bb-88a1-4362-a446-9e9e5971c108

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065467. Every even n in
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
  0x24b53800363e4f9c012061121400140fcbd4004803ccec00640801ec7133adc80604ae71c001a075838001c08020a100147080c60802da900bf04803c843a14007808011d705148c805c18f464001c080178d0301ec80260800fd1005080806410bd98000e0ae3d400420800ed500ef78802208004b1063fe480604cf4340432309b1002006601d000040800fbb002b68802010000670800095053549009a1800029385df48056048c38008a11babc000c081740700026c800c0890de50000ec80160816a89000ee880140811e15000130801808011590049408006161c240028080109107d0f4800851742c001c08016d905cc4c8014080876b0002e4803005768c001e0803bd705330880100823cd7000f48803c08055790009c08030031c20001a0800371029d44800408001f300c744804402920c00040800c7700bed48012a74b1000f00801b59002190960c,
  0x66495c000c08207df0006cc8012080203310dfe880240800cb3010f8080325b07440006174850003c0bdf88008a0803235008a74802a13f970001e0806b7500166c8028067c14007808012bf0102fc804e0800c25001998803608024df00701480560800067080008b19a60100c009e480003a6a3a940158080abfb00671c8256255d50004a080026500e764800a071208003c8a6f300090043f50003808011c3075a0080300800e2711b06080100800eb900378080362a07bc000c08027af01038c805a30424801580801df51799a8809c0270a000368990e402f8087e78100015c80960795d800180805623009af88056086b8bd00002c8004cb80ec005c2acd9c003c0929ae100001c802e08045ef000708803e089bbed00002c801e08000536f44908028080153d00ab60806c0804393000e88805a0800301080046900eb1502420803ee70073d08150080b5df008f5082c40597e80010,
  0x124740014a02004c00901228a4001a0871411000038802e081108100018c82247f48cc02501b50f4029a082be050001e0808c1d9048001608006230120cc801a080d415000d18805a2b81840072035bf0000c05c5d8008243b6b4000e01ad58005a08009a3001b4c80600801951006074801208008f972bc0080580801949002490806803a18000100800b5d05046080082934d0007e080275508c7ec80400800b8901a10c8014080022d0a77d48130080045557459c808a0800013c51e5880ea080023b01425c80ae2a8c88002a6d4d54007a222340001008028670181e0801ec9089400d40801069010edc800c483d94004805f194009ccfb9e4000c921a4c04f208000bf080010d01d661034e08021c00820261c0000e26349400160803b7b001d8880120b781c00840803b23024c0c8096042ea00018080006b0f9db08036,
  0x803bb900e97c807e081e5470006d880ae334af403661995f0004e0801fb500102c808a08003ad02646080060814c2300180c801e08108d900058880080800eb94898f8803c066fb000c60229840046080012501cae8832c0800377007de0803008000fb783200805e268efc004204ca4000ae080458f00068480080819c8d00041c802416cc9c002204ec480048499f68004401ed3000120818c97001e148004025dac000e4dbf2800060800371020df4805a080e4a9001c1880424c8b3c023408027770008e482f4125494007804d404001608098f5000c188048080085d002cb8800813da3800760801543009ccc82840805363009a64806a2b8db0000c07aa18003e20e174001c0817627001d04805a0804937000570808080381000700808a5f0027908014080821f00b348804201e0ec000a1c53300006081534000e08009590029488064,
  0x8002a125478480300805fe30288e480c208207fd000d788010032ce80024080063d0708c080263423ec00b2080026b81f33081861a9b2c022808005c907a33480380827e9500013c800408003ad00b22c809819447c00600801ef70070e4803c0800dc70010f4802a034100001c08009c709e1d8804408000ef3976c080e8080099b077f1080f20a802c00461170000024080013737a74880020ba6bc0148080575f015534805436f0e4010404b92c04860800b470def08803a080599f001d64800e2546c8001e019e6400660a7ef0002408007c909be88800a0800eb100d05c80b6080011b02b29880dc080006752ed50800608006df046194803c080110504f4f4801a0807d530007488028c0a158008a0800c5b00d59c805630519800245f8b40000a0800d4f04182c805a5ee91800360800463011fac802a0839277000258803c08000430800607053ac1001e205224002a080033d00c690801e,
  0x9e7f0016a0808e7f008e84802e0801639000a20801ad301b40094518c64015e08109570044688094c3d3e0001404d64800540809df10002f080ba0806f3d00736480ac08003b900482480c60836b8100016884140842700038080006103c6e0801e02f74c00040809c2b00026480240800577158d6c800c08083a700095480148fa014003a08012af20a12080140872080012086e5bb00005c809c080080f34199c80b26c48a800261b9a7c015408001bb02ea7c802a02e050014601fde40006121a6800c6080dc93000c64803c08008ad1516cc800a080006104c980806e080029500ac34804c1c96a400f2080550d0069c880cc0800f5901b5f0823e0801bc5001164821205089000520801e4d0014dc801213bc78004a0800e7500868c801c08003fb037f1480026dae7800ac080015b08002e3025501003008011150013e0802a0a72ca500000c800e1f5eb0001e688c840034,
  0x365e6001620802c2f061994804c08006490988d48018080080f001f44800c080059f00818480080b35f400a6085dfcd000060801802b470007e217b3c003603ee980020adaa88005e037e84000608011a50015c0801a08005d50cc7f48064023d84001202a06000240800e5d4ab90880500801faf006c88806a5acd14004e0800aed0ba618800c0800d79002c108048080033b0800427006961000608f5765000024800c086ab7700003c82120856605000118809a080010d080024b035425017c069c2c01840800f0d006dbc8132080089b004bc0800e119bcc000608074b700bca880b4082853500031080040363d80006080003d19212c806803fd84001c080095f1722e4804408003fb0325c480040803dcf0008c4804808002c502f3c480440800a6f03ba5c802a0806415002a98804008016090032e883e03d89980022091759f0000248060080038f058b2480120c5190006e17d7cc01320a7cf00010,
  0x38e94016209e0989000008812a0808d0100b25c808c076a0c02da08002b300f7f8801203864c000208003b977ec00805202769c00080800923b8bf14805808c214005431cdf4007a048700000a0e3f4c001a1faa68000a03f78c0012080e58500018080686ba3d000ba08069f7006d0c802a080b33f0021e8800a063a74005c080023910a6848124080017b0129b48392a346b0000601fdbc000608323c30000c88048042688001608016ed01f5b4805a01a9b8004a080433900407c80d6080357b04cbd8835a08020e30410648048a7ad2c006e08004e1018e78803a13aed4001808000290830dc80e05a65b40016080071f4d8cf8802010fd68001c049d400012cd641c001a08399650001e880040803b89006a20801a08009a3075e5c80220800013204d988032080597b00029c83c608019a900290881200a3bd5300000880b40803cf100f2f082b8,
  0x80007186faa082080806cfd005c1080322e969c001048d41c0056080035b0079a080300bdf800016080366b001e84803c08007b506d28480c6080702700d7d081101ab3d0001e1aee0400127e011000466f1284028a080006b08001f707ac9100ac080164f001c38807e02fe2c00685ae5b400220801675000eb88110825d48002204e4ec00240803941003da480361a9e500018572580003e189df4003663cdb8014a08060ad002d5c80a866ade4013e4445a801660801ec103dca481647dcf9c00280c70d4000608010c1061f088026022ce4007e08013451373008004080040f00c9a8801e080295d003bf48048080005908000a3331bfd00125a5e68005006e9780298ac60f800260809b6f0008fc8118b86e9c0050080e095002684803c047aa4002a2a8dd0000a7b37140048085a5ef00005480801c6ef40150,
  0x801aff006d5c8002aa4b78000c0b2d60001e09c4cc002a11d250008810680000487e0c900042100a4c005a0800a3940fc0880b62977b4000c01c114006603765800787247d8003c0869f170000808010da1060005005e24000780800f47491bf081e00217f004c230859c000c0802c69000974805274457000260ca51c004008007610655448006081f57900007880b608004490ba404801608002a100bfa080420804a870010a480860800d5500205080544c4968005e080314b000594803c080013928c82480060800cbb006528800602b80c001e080157d08f0a08006033144003c080059501188c8002080022d00756880160806ff700032480140800d3f04d1ec802e080064131e4f88012089634100006c801e556578000e7c7e6c004e080008323f7d08124081d8270003a8802408001d303aec080e004c600004e0800259008d2c80a2,
  0x1000011397220804c08014a101e5588024080006508003ad024181003008006651c0ce08038080043f02c110802e0286a4003208002dd14a410803408009550098e8828a01fd4400a2083d931000310818006073002bcd7a3a801dc8f7800002e0729fc0008036acc001608000f1057378804408a5803000020802e0444fc0072443be0002a0868bc006e0801d5d0a0eb080286703e00048080227501737080140607180012367dec004e84dd68003408006bbb4924080720811221001e9c801a0868971000118803a0460a4001e080f595001f08802a0ffb7c000e0b7cb8002808001b1062a1880540223b0019e08020ed000e04852802fed400840801159019f2c8008080108506ebc48030416eb400b208006b9316d588074080124102234080300801ab1004160808a081542b0001f4802a081fdb3000088802a74ee64002e08003e50a78c8806c0803d9d009390805a,
  0x81be99000174804a15e0b0000a08015650d23b4803608002a11532d0806c0806b110037c8838c0807d0900be6081fe0fbccc011408036cd001b048010048684004809438c005c0801a0301416480041277c40002080005310b0f880b808001a346ba0880621c0f1c00162c1198001e05ac2400547f6704007a08001eb469330801e59c9b40096073708001e08003e508007b50062850016080003b075f00806c08013370697f88026031b74001e080da3f0077e0801002ad80006c08088510071b88044080521b021020800a0808a77000564804e080ab890003f080722208cc063808013df01ad34804e080045513d480800611d274001608013bb220c6880da01c4b400280800fb300141c8078080424301170c80200800949011a1c80840814f810000ac8012598a0800cc3dcab00042058ad400a00808ec7002cc48050081cfb50008848004080991f0006fc80b407caac000e,
  0x6004800624cde6c006409927c0056c92120038a4cc03c0082035bf80014024aa00024080ebb7006338805432d0d00028155fa0004a14405c007e0803079000ef0805a0808d0b00e0e4801008002ab019f14803608008277f4af080b0080025f00ded080be08006d913214480e4069dec00d80824cc1000f2480423a180800201345a8004e1d7acc0030080c623000ea4805e08255ef00018080420808159000e34807e072c0000f617c33401bc03f3fc00620805a85007808802408011a50012d08090080167500ba10813c59236801d00aeb6801064488fc013461938400060cc2f8002a0836f2b0000dc8018c3b26c000611c3a80018080029300e42880040800a6f0aa2b080ce0c53cc00e437f00400a6080055700c0608132080187107b3b48030080271702651480260802755002ad0803605604400a0,
  0x80002f08001074bed0100560802291001174802e707568001e5eb6840036080692f0032708006080378d0004bc804a082667b000a3080243d41f800041fd22000020922840066080163d0d94b0805a0d19ec03a814f6ec00a608003fb005c40801a21af840040064d1c002643c0400030084f5d90000a0801c0800d03176e0881463108ac03ba08000610bb11880a20801e17007c9c805208033cb0600c08002aed07c005e08000350800161070201000c0801b591ba5a880180f23b8004e09a236f00000c80420800ae5001c38801e09e36400244e24e4001808044530005f4804a0800427024970801604b3b400560800b7b001888812a08000ad016af4822a1be53000be0342cc00b00a6bac001605377800120803fcd001884801808c11f5000054806e5a9a28004608013ed1a1714801202fd7800721157f4000e09e74ab000008804c5c6fd0003c,
  0x54b9e8002468f9d0002a080214905a294807205e9f8011608000bfa2373c835a080023984f7d8801c08005d500f4e0803c08000b305b128806001e2b8004e1b74f4003c082955b00045c80660800ceb0b839880ae0802eb1008e8c82d60801c8b109680806c08015d714bf98807e179dcc011409985b700002480128c7660001a0800ef900dcf4800609728ef00002080125051bc00061c9d9000340801bd9017a48805c6b6530003c0804ad500b948802a081b12100151c8036805768002408001c93cdb7080360801d63002564805e674268035a04cfa4000805857c0040200000b7e56ac8014abc69400060227f0004815e6e000d202a4540076080cd51000270821c0d4868001a01c6940006080b7c1000208802237ded4001a31eb6000d208005ad03e2c48084080040f004b4c80060901a8003c08023dd0e7010809c080178d000bc8801c,
  0x8000b37222808072d74354001e22b8a0000c0800335d40b98803e08d1cb900002c80161d99a000b008002cf01aa40801c0804eb50009a8801408029030007a0800c081e6fd000f28800a775bb4000e0802b270ae838804608000d30157ec8008080121d00ad9c8024574e74003605d7e8001638d4440024b8f61400020800e3b06619080c6144efc000c0809a7f001ffc80481f06dc00cc5ea11c028c08036b904d1848018080018d625a7c80180809fc10030248002080413302b22886ee18a44c0090083d8c50000fc80020813a1700039880640800bcf0b70c080307525e0005a0812ab7000174801a1dab38000408005810d6c5080384291000010704220004a1b442400243c05b4000a6989d0002c080102b1f4df8804e080144d02ca44802e08005cf0056a0801e0807cf70039fc800202e9a000d01401c000021f56440120453e9c0022,
  0x8025ab010eb080220800d0300141c8030080036d6dee1c802a0812af90000d880480894fe7000048801408002a5080035f0076a1004008ea7ed000060803208137a10000c480283863c400140222dc000c09b38400346758ac007e50170800320802d43016fb4806a13653000060cc024002a092e7850000308026230fb4009a02a2d0001808050c9036840800630d95c001ab423000028080035b00cb7081b808004cd025e408040080191500c24082ba08002bd26addc832208002936a720881dc080b7550009b0801e047c5c003004a5940046080085309bec8800204ea0c0004080065301ce3c804e0cc48000b00522a0000a08004cd00c924801429849c003408632a700003c809808004a900df3c8012031da8000c03f130000cbdfd88002e0800e2124e7e480027c6c18004208008f500245c80640e954400a2416a1804dcc711b003e8,
  0x8015f7003a40807008000617e5d60802c0a9dd8007c344910001e70980c016e0840a530002288054080119b03c6f0800c0809c11000258802c0801777009fe0806008258d90000a080ae0254240088080129709a2cc808403047400560801e3d004280818008000df541a80837802161000700800ed51029f080060a82040048087a28b0000b48014255ecc000c0802405000db480460800c4100e74880c8080078d07e2d880e4080b9f900131080520800133080040f00c93d008c0803feb0004e480120c20b00030d74910004c08000b506fa98801808005ad011988806808022b7047ee8801605bbb40018082a65300090c803e08008410049c080462487540072021a500042080082102e3ec801209a5e5b00001880060808ab3000264800605feb000c2080068501d89c801c083a45900024c80120800b2d03d77080307027500078080a5c5006420809c0808e8d00b268802619decc0024ba5d340582,
  0x800101080015d047cfd0018057ed400060412a8001694cfd40048134ab4004e080083382b7b0803c897bb8007808000b308000bf06ad290014081c549000c20824008174f700022085ce0801a3501ee7c8054080aa4700824480480800a81001af4804e0802f510009f0800208025810280dc801608001c96920408006080044900b604806602c8f80032408184005a08011454adc108040146f10004201a3c4013449d4a40018104824001208008f53b213080760800883009da4802c080329f00b11480280802e9d001b54803c087ccc100002480088c2cc4007208002570acdb080404ca79000360805a170002dc806208032590118a080342ba3580020c80918004e08093b500187c803a0800167080033d01588901d01559d803120802345003afc8198080037702fc3c80161e28c8005408000e508004630181e100a8081b7cd000150802008019ab155bf08040081c933000810805a2438040068acfe740006,
  0x8fe6e8008e080ba0d000f24803005a834003c0805683003b4c80365690e8007e100002b2a303c821002237404f20801a2100a3c88032c98054014aadf420003a7574f400061364a000c208004b13c20b48016029730008611729c00660802e79000cf8802808e8780036084ff5700015c80083a6814003c06329c00660c9f28001e0c87c33000004803a0808be100bc88801a0a5cf40178082a4030000fc80ec3af55c00168e0a70024208054df002a9482f80456b4009608008cb00843080680802a650005c080048cc0e8013802dac8006608033a1000ccc80440c010c003008005f303698c8018080204d101dbc800c11c384001e08001eb01c150801e081907b00028c80966aac38007c69c510008648c55c00d8044954006a08003130339608036080109301c17c80029c10d00048278860004e,
  0x2dc194009c0801d210771dc808a0e171800220800737681c5480960248b8000608425290001ec806003df740038080319f001ff4807801d204002801979400aa55ade8000408000d348e7f080241d1ac800020800a3d00f3bc80520801051003060801e080086923994c8030080187f00105c8006246258000282f3340064553764004a020c480042080025922423c80040aeabc004203bad801680804de1002058802c08003a122c1608028080d6af000210800638232c001808004a30172ec808a0955800080097b8000a008074e7000b40834aa2607c006a0800cb3001ed882483402680078086a771000068800a0800175029b14809208039bb003260800608002410800337013e8d007c0800c0700cd5c81587238e4000607cee00010080006b08000c70273c1003601c80c00842ced7c004a083729700008880420803d3f00161c800a100002fd623608014,
  0x8005d500276c804802952c00482d57840012b69a18000c0808b2100105080240800943003648801408162a3001240804208035ef006e2480e20800b6503e05880260801a5103eccc8006080002b463960805e0818c350000fc802015dcf400a208001cf00f0e080ac080074f28ac88802416c740008c080006b3021b88078080f8d70002f8801e080668b00260c80dc08005c900272483fc0228e40108080705700cc5480ec081eb5d0007e481bc72daec00060800de501e320806408017b9008688808008000ad080016138705900420807b710007f4803a080008926862080060801ad702f0c4805a081209b000120800608022db0008c48014080690d00181480120805117004c58807e08096350022ac800404dd5400080800137080023304a7f50028023154003e082236f000f388012080f7ff00341c860c01af4400d202bfb8004208011d700e7d4803a0800647c9015080120800ed10c8334802a0863e59000138804e025224001e08007ed03fc00800e,
  0x348b50002271690400aa08024170056d8800c08003ad0073a080280962d000120807861000444802a080001f0d027880a42f14f000d83f9ee000b80b78d0002c08001f309e698807092b00800260801a351b56a481e4080107301e5c4802a080067f0041d0801208025d9001e84800c2fb2cc004a08009e37f0100800a16f104013202380801d4023760017c0d86c8007e0237f4010801d3a4008a05d098005e08001c9037fa48006080051b0b8b00800c055c38001a08007e11e2efc80ac0801609061b0c804a8e1d980022080363107c29c800208021410057808028801ab000781000035254f40803eb8330c017e0b341801760861e79000124859aa91f480016945bf40054b2707c002401c464005abfc0880014341b30005406cb7800340800ab5112ce0806c0875935000108800e0802d61010d148010,
  0x55bd000fc0812947000c5881bc08006ad133c008090932a200028042c3000023c139c00a80801529071d1c81b007637c00340802263001d348006055ab8003c0856eb7000090800e080177b000a248016052f38006008024cb001ba88264086a92b000060816e080051b09642c804208010e70645c0800e0836d5b0000748090076954001e0800fa1005b8880489070e8002203408c002a08007bb120a20803c5bd6280018080002f05efc880ba2047d401020804b3b00030081b808177dd0000d080060d6bac004e080d3b1001a98800c0d7cf0003c071378009c227fe001740ab109b000008840e7ad26c0040a2362400120800115026b088024088dc9700009080420808f2300915c802c0800c830021ec80340801997000924801e083207100069080a824156000020a65040046544c50002005d8300012081672f0008d48280080c013000dd4800e,
  0x18075c0056056428008acdeab4001008039dd04eaa4801a08001df090ec08004a2c7f8005012650800180568a8000406bca000e6080008902dcdc800a080007138f100804410fdd802e20656b402280801aa7000d84803401eb1c0020ad747c000a0800edb00b0e880321b80d4018608006bb5a9d28804e1fa79400100800727007bb4802a081bf73001d8880a80800281080060700a609001e080179f001b24800c083e9390001a4801e0807bb30007f8804a02207c0186657538007c080002908001a507b5d10018080746b001980800c08000e508001f7046b7900720807a7d01104c802c0806fd300dd4480d2080a5df0002d8817e33015c001e08008dd22ee70807e080340f0764948110080085d0235848160cd4acc000e06441800280e74680054080165500b460802408017a50033a88054028290021c08709d50000a8808c08002b30183a08012080099b75ef2c80522834b80074,
  0x800ceb1f735481600801391000f24821202ed1800b2061fbc01ac0802665010dd480060804417000940803008001010800509012761007608091f300bd248008083d5410004648010080025901bd44806009e2140120523d04008c3b707400ba0813aad001da881980878e090000e8803a08004450387fc80020801f9d0afdb08010084e99b00003080600de6f000780801a89008f40803808008530118f081fe080092f007cc482dc0ba46bf00000480a28692b8000a1ffcec0006080014b08001e71074a9001e08001cd03b0c48086409730006004f010000a0801b8309a254808408006554dfc64801a46c5a000d208029e900115c801e0800115259c00803c080253d003c3880fa08002e3009e7c802a080016f0d05c0801e0dfb9c00440800c11340bf4800a08069b5000c488024505560000630e3dc00480800b2d001b0c801e08004c70a1a48801a29fef40004080006b0268ec817a08007cd002b98833c02c16001e6,
  0x801951007a6c80ac0b3d84001e0800287007740800608007cd003fcc803808497c500005c8024088b48d00010480e80802a5f000684807431c8f4002408140210001ac801e08fe1f100004081bc080008301ea58802a8c23dc006c0803173028c64802a08a728007c0804e5303747081b2d4980c0040081cc970001ec801a02d62800185cb568000c1e5b30004c2c8b48004e7ccd6400428a1608000e6afd44002a7a2ad8002208067810037d480f60800d4f00f25882d20952e402744c9cbc003c0809cd9006324802a08320e70008408056080037308004270065b5021608004d50039c881480800fe90341e8808a08003f500678c80180213b4006e0aa8b800060834a81000124801008020ed000cb48014cb837c00220801d6304c56080201000017226fa0c00a080c38300047480080822e7d00038c802ab0b418008a07a764006a0800599080074b005101006c0811129000e58809e,
  0x50adc00040804db300183c81702c68c4005a09b828000c04622000425c35dc003c01c28c00d20800a63025a8082702694a0003a7e993c00060800f5301dd60805a1f779c00aa03a568001007ada8000e0245140028080c23f006564800c080006d094e6c802a0801efd00cba08078080055d01d19081200800bb90020d080f2096ff4030a082507900007880140801733003890805e08000832abab4802c0809aff00cdac8072080fc5900072880304e0a48002a094ab400300800e2100599c816608006410031c880ea080046353112c802a0a91d00018221520001844dd50003e28756400a008008a501298480ea080378d013aa080064500b400e00c83293000004802a08016f7000dc0801e01c55c000c053404003c1544a400660af28f70000088022081095700446480a21e4560008a0804a45000a5c816e01fc5002ae,
  0x8d4eb002280f7400023818fe70001208007bb3622bc801a0803bcb0004a8804e0800c830b8c94804c89ccc4004208148a9000180800e0804831000eb4805a8545100016aa2f44004895d96c005a08004b10312c0803e0800bcb1731c4802e4a5d580242080283f000b6c825e02ba18004c04c3b0002a1062fc003c08001a50367ec80126c2fa0001e2a3924000c36d5cc000208291230000e880363e0b9c001008018a700540c80a80801ec500242480ba22318800180ac668005c4294f000a03410d0004a08001c99ad96c809c11638c01ae0802047008e68803028b378008c08231230008b0801213f4fc009458fe3c02ee08001a50c3b58c0a299e6ac0026118b0800280800e1d025488800c08009c715bc108020d81e70000c0800a670119f8805a0804c1b001a8c82260814a47001db8804204f2cc0230,
  0x801327164af0800642af74000208000ef013100802a0a68140030080018d0414c4801e0866a5700005080041396f800060801b3b00ae24802c08021c700113c809a0804e19006b108054080445305035880240800ad910e480804a1b793c00100800d4f0014f4801808f24ad000054803c622c2c00b408b826700009c80203b929c000a08004bd026568802410da60005013df800030080fe5f000260800c03b768048c832310032e0622bc009008025310018fc802608072c700287880280800a9f1febb880440816399000130806403c4c800144c79e000d291d2f400340801c270053ac8030080097100390c802a08084cd005460805a2040cc005a080028101d9e8800806d5b8001e327c14008e4058d000020800c0b1167ac8006080055701c0408040692dc0001a0803b2d0151f4802a63ef9800160571bc0014080052913cb8c802a08e7eed0000108060,
  0x8103c3001b6c811c0b5e5c00060800407006ab8802832c9b8005408000671e2460800808033350015d0801e0c09dc007620203800200d6d78001e0800d8d0d9ce480248790dc002a0802f410007308084080160f1a831880c4080013908003fd036c01010a07e8cc05a631ff60003c0802e9702591880be085d7970001a480540801369027c3c804a43a2300006080440b00fdcc801e08002e3060fc88004083ec990004e0807a1c7bcc0058083c6e900008480a2080019100a66880a808003ad3789d8802a97ab44008430600c000c0804159032a24801a08007eb0472c080580803e410111308048bd9c0000bc0801237057a48801e0c4d8c005a0862d6b00008880ca0c1b9c00ae08001392b6ff880120faa1c000601b408006002455800260cc20d300000483c60822acf0005e084440822aa7000938801608004eb2a75cc801e01f350004805c1600032081f9010003ec8076,
  0x8023450037c8804a0800067076a24805e0549d80050075fb8009c4986a000040803e810004c8802008049e100552887f25afd9c004c080045512599480087d1b0c00542900bc000608a973f000098800a080c7ff007e24806006329400b01a35240016b8afb8003008000e30139988048023fb800260805ea5000794801c0800a9900405c80202010d4001c08030fd0633848020204e3c004e08001f70119f08010026c700008023540001e88b82c002e03034800a4063fe00118080059900a530817047b3f0016608006553486e4850420bd1c005c346d6c005402159c00240809da500039480120803dcf0003b0801008009a901d610803e14db9c000a08040a9021480800c089d9fd000018801e0802b9900cffc80321950e8004c08004eb0038d0807e03c51c008607aa68005a087a8090000448054029aec0058,
  0x80499700712880540800737004b60801a032c9c002e08001f700f4b08008588bc0004c055098001a08071510128a4800a08002ef0e826080140d1fd8008a0800c89002914811869cb6400500812a7300293c802a080028dc69580801249390c002208004c1035c88806208080cb00cddc80a8080564b00140c80e808007db01656c800e08002a11ac008800a080a6c9001fd48044082e77b000a4c801208000d3186a2880160804cf3009abc80560802851003080802a0d57b4001608002b309cf008038052c3001e6933c74045c080021d0800427007b3500fc080657d014c24801008085c000c0e1a14000e1565c0007655f254000c080ffd900159c801e080121f016680804e080835700264c804408002d704220c803c1411e4003c4be27c00ee080014b14ae7080500812445000310805e080100f3d2f3c80f00691d400020800c0b01f790800408e48b700001880020413d40030080164f0736c4808e,
  0xadb13800b242990c003808cf6c000c38d70400520854269000108805a5c2824001a3cc04000287a15d00072080095904b33c801a94a858008408006d30095b0800a08024a100b61c8012215d480006080097101b7d48008b71dec007002352c001e322020008c0a5bd8002413f60000700802287005160803ed151ec001c0809085004ddc8116040240039c08010910efe2881c852244801de080027700993c8006080032900b43080ba080010d79d754802a08bf6bd000018801e4c6d94001a103108004c082887d000060806e01ed9c00100803f3b00b3c4800808024fb0070cc80820803e1d01cf50804a18db74001c0800fad504bdc800c082a8b700015c80f2080042d0099f8805a16ba7c005899d8fc01c808003a901ed1480022304b000220575340056b69fe00018b2e7d0026203fc540492,
  0x2c620000c3a1698007c08038dd027e1080b608006df20e61c80b2cf9600024e08002e702bc1c80840805c2901d59c800408005ad00759c801208110410001508026c5dab4000408069290002f48042412e18000e0800e1700841480062bcff000160801241001c448006730a58000e080234500cafc802e02d180001a0800c6104de94801e96d03001a801a1c0003808440d5000110806c03b4880238080003b0630d880e0080aee3001ca8804208001b1080038f00a21d012a080050b00405080fc08005cf0b164881766c719c00ae0801c4f045370813c14ffb800f808008ef00f5488148216c18004e080319103552c80240805fb30061748014d4428c004c08013c31ffe3c80080802f810029248004086bf5f00006c8008083cd4000c080a0010005ec8078086550f00022c8106080033743918880ea0e5eb401d6080033b005be8847e0285fc0020080010f013e5c80588dea9c001a,
  0x40b18008a08008f500e8bc8012bc442000680821de7000d108048080493d004b4080c60801b2f001744800a08006cd003d20803211decc00421bef080028446418000c08069470004b0812c08000c7080010f03b9e90062080020b080023b00ed2d01aac3fb6000780b503001900830f8300081080380800cbb329f60809a232c5c005406a53c004808003a10260ac801208005db0047108036721704001208000ef6ab6c0805008096e50033e08016a3584c00da07e04001020800cb589f09c820a080013d0339c8812a03984c02a20b4970002e2478e40024080f2b1000114802c08000b5034ad480160803f410009d880720ed05400260801a230014f88028733fc80032080fc650014bc802403961c00100b169c001208000a7039678804e080205f002364802005a2cc003402e32c00540a353c018c081514f00222c84020801369002a308026020dac0162,
  0x3a9d8001639a0bc006608000f108002a1035551000807ca60009a08001af080029504f0a5000e0812eb1003fd080ac0802a4f005208811c295580019e0818ca1001b5c82f410234c016c080017564058480020804ecd012980800a0f4d1c00300812e47002b4481260806d5d00b1c0801208001f36282fc8014019a14002820000055098bc801408077f90005b4801e08100fd00064080340800151019f68806008001a3061218800e08001cf06b30c8070384b4c009c080023b098e2c801e0801c1900115880f00802a6d0a066880020e34bc004e080005902d98880a0081eaf30005288032c349ac002a08098a7008030808e0196ec001a4f0a60001c08018d900b088800e081558300016c803c0813e3700089c80100801ac907b03c8066346bd8009604700404100800ae700d0ac807003fc6c00741ef224009a080a9390002a08278037210002808001fd05aba08062080042d026cec8052711e880030,
  0x698b6800560800dcd01ab1c803a8dcc1800ba081125d000abc811cc1dd14000a080546d0181f880060941c3b000024805670cf6000220df38c007e058b6000085adf30065e0801f1b000edc800c083fea700003c805c0808f1500028c803a080015d1446f0801808004b1354d208006059fc4001808006a10767ac800e3a69d80060926708005a0802629001e1c819e54c9580018acca98002a18061c00220f651000681d0900002806c810005c020db800100307c800721a295c001a2df64000043062e8001a08a9c9700008c80ee080156502b30884440800065035520820a2611d400aabee8c8000a30f63c000c08012d10f59f48006080009d17868080c87f8f500012080bdc0004080391d036384801a0281b0011a086d35b000064805ea9abe0004425e75800be40df04001a,
  0x8001f3376b30801e08016db03170480305edb74000208002511713d0807c0808d91003108806c1ec2a0001401c0180030080786d008bd880400805077007278800e0841fe700011c80be32508000420e6b4400181b7fbc0020080227f019c948036998660005408018c10088488006069eb4009a0804d6b0202c8800c0800f0d051720817a76d28c000e1c7650004e0224fc00d608006df091db883c8c6c238034e080035f3ed8248022d99d2800120260340014c3c90400400807a1500678c802459685c000e07fca8001c3ff810001202cf4c003e01e65000c408439610003d88024421680000e080316d01c1cc801008072c700516c801808001c90a96ec8048080033b1ee4fc806e28ea88000c6f613001de0800095528a1480080451fc01501df32c00ee0419e800140800ac12d6620802e0874cfb00015c8006,
  0x8362830000848024080032b14abf480b6080a83700101080de0800c7700577c805853ed94006049f9d4000c2004cc0354080001d44049c808c4e0514056a08003fb043d3880420800f4d01271c801c080239502d72c800208006f702b64880128c69bc00460802ccb000558804408003f50038e0805801c41000601c23f0000e50627c000c1aabbc001c0800ab502928c80180842e4d00023480320805c2f01de90801001deb000360982669000024804808002cf00b19c80060801a930027d8802c08000a708000ef0995f1002808011d10034e08014023128004602e9bc001a0562e800120801bd7011f5c807808006b900437c802e6c09780006054f2400140802875001aa480180467a40010598fbc003e0800463003478801202182c00ea1f00100342080079f50227c835234108800b0080b647002248806408007450d7d0080f616f314019a080ba170006e08028,
  0xa52523000010800c080074b026188802a0a602400660814afb0003288024080016f00fb90803a0801e130007d4801e0800047304fe080720816ec10010448044100001dd8b06c83660800727043af880f408ad0f90000c0801e065934029407629c011c08007d3a0cedc80161064b8002617a97c0084088bb790000648058080269f000f54802462d9540042080035b004308803e0800a61008024807006ad7c009c247764000808cb7d3000034803cbe43ec00420800cf70f7f18804e0552f4004c08000c1215dfc805408041f30466bc82d8080a86d000b2c8126088c9c500011080601bfa3000d665a69c002c080068366b324801608a0c000780801ad7051090805c0800b8900c92880660810bbb00087480240800ae500a12c801608001cf0fa1e8804408003ad013970801e094223500001480a230833000e80800223a9f080804a08039e50006c480040a36d40050c4402c00580803f8b00189c8018,
  0x7ab4ac0014080042d039c2c80100818f05000d14803295408000ae47753c000a160a70005408004090061c880122faa440078080f697004e8480540800ae500222c807e0800071146c70c24214e9dc02e8080621700096480c00800da3015fdc8004080d5490005ac80840800a3d00fa14801e1111b0000c08020ff00271880060801613061c14800e13675000340800647ad6ef8807208025cf0071dc8002056900003c2478b8000c080118d013b10804209cdc8100001c800a08008a50c3138802a14e4ac0126088b1800d83c430801a60803c6500d79c806c35f00c003a080122913a670801a080051102ee3480180843ec100005c808208002f90d8ee881a002856801d44031e000fa08143c90006e480dec6891001f8184500002c080d9f70002d88052497c34003609b9b390000188014080062b00b3908036085fd970000c4801008121c00660800a85058ae88044,
  0x3e5f8004e0aa637100000c8032080076d220cd8800c099250016001edb0006e0802717007124803a042cc0003208031c7015d9c801c0389ac000c022ac400620803d73000b7881e68937a4000613ebb0014e080098500306c83980801ec105f264801e0a5b38001e08048e500a2c4807c4f5fb4001808038330582548024082c6a70001d48066c01c5000aa080089b03189481980801307000f3481300801e8f017d248006122400000e08db48d00002c800a3ec670006e080c7390051bc804c08011c300822c802008068ff00ef24800a44fd1800b41960e0002c08c10a50000588036b75dac0022085de801680a8a68000c08001e73f6a5081320817a4f00021c80e06ed3ec008a0937580012080024b03c0dc81fe089f0803c008001853f5f98803c0836ea10000a0808e08193a50003cc80de081880b000228809c0803c3500a050800808004cf00d040800a,
  0xb31e700006043b9c001e0ee608006015205800420800101025224801208a96000b601b38c00a00803aa90007bc84fe08003d702f4d8816201a46c001208005f30048308314054608002408008f50ebee0801201b16c003c081609f00023c80060c53d8000c3cabe0004008002ef73aee0800808038e10008b080940815ddf001518800e0807a590018dc80284168a40036082a6cd00051080020225c4001640302000660f095400b408008714c7064802c0312d4012605201801b005b508004205297c0096080095513f49880fa08f55c0156aad70800e6080325d000cd4842a0800cc736c858802a080065500a3d48036150d98000e47eb4c000a080033711fc28801e080004905e8fc801a1e6938002408211570001908004080008908004c702ad990024080824500a140803608023f30477e480420a3e30003608001390423b4807e,
  0x8020c500f5c88066081cb710013fc800a08002690375a880140800aa90528b08010080022d01cb9080360804a87008f4c812c10ca6400420c970800140800ddb06d18080460800e1d002f7c805a0800d1f129840800608002e700f594801e194ec800064ef17400302733540014a7609c002e0800971155e98805a0837fe700006c8038148214026208009fd001c20803c080048b0507a88048100004f0f712880ec08063c100034083c00800565c4e940801608019b1001194802a592d40000608008f504562480060800f5b004de8809c0973b00036080032900a2cc801208001cf009ae080600808a7700882080669050c4004a0787c0000608023bf00661c800c080dd87000be4812c0843a6b0000ec80600800035080058f065ee500fa0800f59012db0801a0845d2d00019c80240800dff00d444805405c14c0040080092f0134948024080202d00d88480061d305800023f6adc000615f3f80016565b6c0066,
  0x800fb33fc6c48054c918a4001608001331cee40800c0800a75002cb88024080038f0c9ba0800208014b700e2f4800a0804ea1005a78802c0cfb30003a0800bcf037b84809c080385300ce948056727648014487fa10009a25a934041009910c00580800017080007f205b85045624ca20004e082dc1f0004a4800202e7c0001c05dcd8001e138b64002a081d98d000258802c98f2a000244b755800040800355242970801a08009eb01a144801c180000d68d45c8018026b44003208069df006f10801008004c7002f70800e25df5c009606c898002a1d298400ea705a40002408003ad0273e8809408007bb04f7d0800602da7400426402c000360441b400020813ef1000b90800c58c858003a080524b00038480a20801021035b80800808413bf00005087260803a6300f8d480fc01c6ac002e08208510006f0800c1a560800200809cfd0004b88030,
  0x18bc58002a058af40030080052f06156c80860845f7f000238805801f1e8004e084720300012c810441e40c012c0801a5102563480941c728c02a20c77b0005808007273582c0801802ac300030080026b00d47080240804f090007c8800c0e5bf0002c75ba58004c0801cc9015360800e082252b00007480040a0bc8d00000c8048188cc400180800557004fbc80ae762ae0001808010930090908012039e04005a080080548cd08800e0205b4001e08001d30119c08036082ebe30000ec802a080033d005f00804602790c000e0800c5f021b188004080004308001bb0c02d10060406650007e166fd40026080f5cf0045e8800415ccc0000c080042d19b2b88090080008b0842b88074080012508cce0829a08005ab002b34801c08000c515de248018080035b05acfc8056080020915ae888028082160700022880cc08000a70212d08048080006718a0e0809001e5400014080013d0749a88042,
  0x8009590d4608802a0800599003764801808011691310248058080918500654c8006080361100c3a8803608016690037748062c847b800640800e2f07a94080480851db100003080980805a1300ae8080f60251d4012c08108df0044fc80d6c20fd0004208054e9000924802603224000e880007001b00803cd1030e70801a08115270014ec803644cab000e208049e50052d482c60802a97001460801e0800c6d048e0c802e08045d9000fd8801a0225740048577a84002808004d5015dd4805003a4fc003a0d61a0001208004812ffa54800e08067190070a08028a1385000a288ae74007408000e517e3b48148022044015608002f9004e48800e5e232c00d0aab314005608ad225000080800613ecd40006080189b017638803c0800a1f4b45b0805808013d90036c0813a25aa7c010e0800049080015b60f2f10198080131902288080a8b21990000c1c0a48001c08000df080015d0310e1000c,
  0x20628001e0800af3b0fa6c803008028db083e8c805408063f500228c802c08007db004f9480160800cb5135600802a08003a90cf56480300805d13000d5c80662da08000780802cb7000570803043e2700012080077300f05480060836cf5000300803c5cbd58001a02b82c01c223e970023a080015108001a3059435001c7f9854000604ad180018be5888000e0800d21090e6c80de08004bd1aaa70803a0800a8100e01c802a080032b027e88800e080a24d000bec80ac0800b570080ac80981b13e4001c20888401440800053935ebc81aa349b3000e40c9c18001ed343f4000c08002bd1d2dc48030057ad4001a314fe0005e08021950282cc80023837e0004e6e3a94009608008f5042f9880f408077e9014610816e06d494007a0b252000308ff440003602c93c00b4611d6403f4080075102354480380844bed00006480280800cf1001f2c8026,
  0x8002a59f37108018080173300e7a08028326730001a0aafb4000c08006c000a04f1d0003c083c385000318802008021130099c88030789ce8002808044bd0005888026080243d10f5a4804601df1000500a37f000720945f400a837723c01f20db44800cc0800755004de080a82e3130033003e050016e07b5cc000404d67c00201340fc00b208000491ceee8801e2b4514003c083856f0000cc80900804e79000354803e081c0910012c88004081483100027080360b79b4000608086630119e880180808023001758802408001c90800239038be1002a0866e2f00003c802a08047a5000c48803203739c00160884c3100010880303c925800240b0640000c080013301fba88048087210d0000d88008080006508000b3152459009a2549c4003608008c300bc28809802361802a0033e6800ba099b8c002e037d58002408000f1080029500ee21000c,
  0x80246b033dcc80840800f5b02532480828f9c4000082ee2f00006080663b0003f4801e0815eb700029882aa08001b7a26da480e608021b3018bc8815408199bb001fe0800e080073714a8bc801e080646700032880040800cb30045c0800e132a4c000c080ac7f0013948004080184d002bec80865642180016bf3a54002608000ad14fc00801c986598007a05ceac0060b41bc400be0803b390516d880600804a230008288072084084024e0803899000d88804c048540018e4c2f74029a243d7000a2084c29b0000dc800a080059995fad880e408016f9002e508006080577701da54c108049a64003e0801d750554d8805204acac001a080dfa3003a60802208579430001448048081057f002a0c808a08000ad0baeb880383c6548002408051a70005c080060805527012ebc8036081006f000b488054053c200160081b5f90001e0849eac07ac00840be23c01320806217004b788014,
  0x80f82d0001a0800608110830007f4801e0255280064139470002a080051703e3dc8044af31e400040801b7f0029dc802408af74500009c801e0800f950454f8804808002230093a88014085ed0000a08006fb0cfe04805c0831e9b00005c80f62016580028092c053000018800c23dcf00048080048b00cfc08032038bfc00ba0816025002108810e0800b1b010574805e08067810218d0801e080474d00051c8056278ae8000c01e550000408003b902d04880cc0800e2758305081ec083298034208015f700114c80548eba8c004a609e48001210e85c0030b1f3c4014a047440001e198484002404c5d4007206cd58001608038a700783c8012230f880014080015b03c6a080b4083d0750004e880ead97ad400120803b45057580801c0827e170002e8801408014450075a0800408000bf194b38806e137d04001069cb1c001e08019b1096360804a,
  0x817a1d0002b8804a080338306eddc801001bc6c007e08002417a2a88805a080149f20f10c80180802cad00aa0480260d1978000c080045d21e1e0807c08019150259388006be527c0060080ab89000dd48090030ec401040816f9300013480d826571401a824a4940008037c3c004c228354000608007cf09db0080ba6893f40432219018006c0801aa701f4d0807e0ed72c003c3e964c001a080007188fa4880362369cc001e080023305f600811a6330bc003c0398b40012080480b001bb0800a08007570086648020080857b001f04801208004b100ccf88028080db730002e8802c080079d56cfb0808808092bf00030080140800a1f00d0d8803608015cd003c44804208236d5000128802e07d09400380d81e40070045b4c0012022308003666054c006e62a4f001c21462c4024c03a0640408080587b005fa4810053370c0002,
  0xab9a0002a02908c000c05e3ac000a080026b080067f00dce1005008c16a5000040800449456800060f49a4001260a5a8002a0800a81023cdc8026086c5350000888244240a20062a08004498e443c80200801583247d6c8034098ed4004a0e36f0000abd6d44001ed80f00001a0800a3103fb0c800a097cde5000018801409ee48f000010800a080bd0d00746480080801093011564800c080210d004acc8030149f140088ac27140032080009503ec80803c09cda80034080014b871860803ccc139800141c570000480800d030f4fd080480801b6b14f660801208019a3003394800c78064400180802b690005d48010080011b85163480440800f590dd44480a00259ec00260bedc001f80800b4706aff082ec15fe880218088413d000148824631fe5c003005c98c005e08022bd0ed4208012089610f00003c801e04ca40002cc603980028,
  0x27dac00885021940020080062f008c3c8070080854b00035480660802a7302be4880060802fc3044e4480080805eb700455c800408022db000a4481526c23c000fc08039a7001cd8822e067124017e0403b0021802674002ac04f058002408021c7007160800408001150101e88020a21b9800280801d4b0013f88078080059f021be8805a0800517182a6c800eb286b80004057840004e09b58c002a080016f08005cf011cd1000608000170a3cec805a087ee0b000030802cd60a0801a42e34b0008a08001c100f6f480846e610400a2080064d788e708046081d55d00008480361ea3f80068318e98002a01f06c00640807441000c84801e080020b0150308014028bc8001c5d27f000d46072f8006408011c5464b20809008001afcf0780801843e4b0002429f9b8008608016b501fa24801008006df08a75c8036080230300ff308002080074f106b8c8006,
  0x81181f004004808a08062fb004c90809008023a700197082e00822b890002d080cc08023e3006dc88068080477100668880482b3978001c08001e7083be08072a7555401be08125d100038082f80800679394230800214846c00b209cfd80018048df8000211bc0c000a0800bf513a3a0804a08c84cb00001c81300800089080013d0d590d00060819e7d0013e0801e0807895000da4807a08025bd001c70804852eee0001eac9f2400480e89ac0018081c87100007c807e082838003c08233ff0001f081840f20e801f20904d401b60823a710000a8808469861002d808267770005e080060802bcd00961c80364bf9c80006080044900d31c804e08001518e0d80801008e537f0000608002081091b00071c803a454de800740824e8100010080046d42f800020803f3700e59c80166fd7580050080b8190009e8803c361f70001c084147d000438803e024ea4000c0812ec50009348030,
  0x77e6ac0216230a9804cc0800059080006504fb010014080015d360d58805e0800a8b0113f480180377c4002008005295a2c24801eb20ed0006c056c18004c3aaa00000e080010d01369c804008481f3000414802a0800fd3007a70804a081f5fd0007b480360801a11001d5080460838f6f000054800c080384700158480243416c401d60800c25020be8802206dfa4008a08000c5012960800c02db28018608072ef0002f4801e0885e6b0000c0802608001cd00998c80240557ec00820800175015eb88006080048100ea3c801a08002a50195c8801808135b3000148809c08000a307328080ac0825e110003d880f85294c800f0080038f030e0880728c9f6c00d005b52403ae098e3800502ed8880046080457d0082ec80260de100002e080392500680480680800be9002f3c800a25d1c00024080065b02b4b88006029d54007809caec008c080654d001dbc8006159c58002a,
  0x80021d0121c8803e081093300049c828010f20c00cc0803841067f8c805a0856aa7000030808c981038023e0815c410001ec80665dcff000360b0634001457068c0040d0a484000e08005f30105a082041f81b8005a035cbc000c08006ad007d8c80a2080241702bb28815443e96000200257e000220a0464003c05646c001e08013df005ce880420519fc0134080eb070032ec81b40b790c000c080223108e13480c808c461f0000148016081534d00030081100afb20027404e4c8004408025010016d0807002d15000de03494400a40267ec00824ae12800020802ba90289c4803a08007e11a1c90801a04e974008a080002b2207f880880800af31bc5b8800608c91c002c080c89500406c803c080768500811c80340809c7f00362480120800529007b30800e587b64002808b08c00420804ce10004e0802c075f980222,
  0x8001c93bcb38802c0800301051d70800622ca74001c56871c0006030540007416d1580010033d38004408fea35000010800a08035bf0254ac80360802ce3019c508006080145901f7c4801e1cde68001806a45800d2080062f402a44801208013bb3ac9b080860e32cc009008007c9010834802a06b8f0004e02e3dc01680801ca500122c8016872f58002602a24401d2043f68001803de18005413d730036e0801c1300a424801cabc77400c85dae5c00e208002650508c88068428ac800240809053000d10804601d3040044201314006a080107300fdc880b608001e7016e2c81f60a94d0007a0803eef058774800487e3dc000c08043f1002f94804a086526700009880ae0803a79001d848088080645d00093c80060800371057b70805ca9c6780034081d94500009080080801c73029c00806a204b64000208106450049e88058,
  0x119cfc00d2cd4ce0003a02d1ec000c08005db007e54803e473de8001c0809e950023a08032027344000a080007f04567880080807b190018c8803608085db003bbc80b44cb5840228080283d008aec803603f5d800522f745c000c061254005a0e06b8002a080055708005bf00537d0030080038b007ac482d80800a1fb9c65c82ac08002ef0800409004b7501504cd2040112050148001e69075c0008080133703acf48028031fd4002a30c108001272ba840026340dc8006608296870005ec8012053a9800160801ca3170184805a08007c90067c88014081d11d0011c0803a080260b006dec80140f321400900803419001a84801008049b501476c800e466a38003a080012508001c9064825009804490c010008001b73088ec80200f2c8401f20802ed3015e00867e087579d00003480100533c4003839967c001c08ca46b000084801e0800071599400800c,
  0x8003b90245fc801808037f101ff648010080028d0a15ec801e0801d350aabf8800e0203ec0060080019106c0bc802e080c6cb000120806024dce001528276740330079a44000a087b55d0000d88026021cd4001c368904005402559c002c08000e9558074802a08020ed1107b08004080051502ec388026808e2c002e0eec8000062d3eac005a08003b908004190054c1004e15951c0002080049d00dc60806480cfe800147f09d000221e8ba4007e05ddb0009208069a3000c1c804e0197f000400805c6f0004508014085c4800280808329005688807e1a15f4003c03927c001e02ab8800d40800dab08f3e0800a0800035080006731a935000e08003fd039730c1a218abe400de06f5d000f013cfb0001e08011470567b4808c08d74c04b008085eb00020c8082b01e580036257bd40002080114505e448800a1800005be235480c8,
  0x5472800d00801723012288800203f1540006080052f00c238802a08112b7002cd4805a08013f30842c080120800f7f3184048054080c1bd000bec802e0803cbf00124881b020ed58001e0d3614004e0802a830221a0800e1741c4001c080ff1d001ee480140800c9d0221548052083dde9000240800824cbf0006408c4a7b00004880aa0840f2b00016c80307df03c00520aac700098ad0ce0001e032dec004c08129e5000bf480b6120860013e08026ef014dd483c00805fa100701c800408011d100cb6480500982b7f00001c81d208046390035e8802c08005930a3000804e0b249c0058ca9d4c00440800a2112d62480a208019b50330b88034080005308000ef21b281003808000c50236f08016050b2c003c08007b5729ad4800e024350002401fa180076080026909ba9c80180862837000054800608009eb3fa4a0802a0805189035a84805a08015170322f880bc080137b016ba0838808194990008d08056,
  0x800c61004704801431031c001608007ed0234a88006080cbc3000714803c88e6b4002008015cd04423c803408015bb001014808408001cf00c66c806812ebb4004ca518fc001e08001390800377058d1100ea0800a9f14bfec842625323000020400e400420847093000058804602d9cc000ec60c40009c01d45801440800223153e808256080276b00416480a80819b3d0003b48110082a4cf00017c8022bbcfe0003258b334001e08001852c7e8080045d9fd8002a0803f0b0006cc803e080062b0ca658801e03007c0028081309f0000cc801e030c60000808653d5000050801e080077302de748030084b6d700009480060800c83024218801208111d30005fc8046a63818016e97d10c01860378f004b6080357d000cfc80060807b350008e8804a05e234000608010852a843880305a13280048426c88002a528184003c08086e90069a48076084b70002c,
  0xbf0ad40198081d3cf0007ac8070080082900782480c23fd990011e04abd4009e0801d4b05028880ee487d1c001e0800a1f0dd22080c010c0e0002a082c3950003cc802c080149907cae4803603032800240800fbb0011c08022080068305538c80a8d8228c004a080165505ef48803a08006a13fd43480600800199ce9bec808c33f07404780db2dc00240806ff70093b4803c080115f4240a4800ec4e980001e8397dc004e0bba08000408012230409e0802c080055100a048805a080413b004d84811e080040f0082f882f4127050012090fd5000489470a00020080065b9ef9e08030080016100eb008034080933d000648809c0822ced0002a0800e0800b9b0907dc8006080009d01fe888004707a300002080033b0dfcac800608188410019a0800c0801807002cc88012080e3e100049c805808010690a30a4800e2a39c80292081a97b0000b4813a080007f01c180808a080015100f6dc8058,
  0x81b82f00042882926152dc004808007b50032ac801e1b6858001a1e463c000c080006b080008902c4a5001e0802f0b0207e080345223480062d1f974019063ab0c00200804d1b000784801e0802c770165c880a866fad8004e08006070abdc48040035b5c003c8157e400142e6c6c006a080076112bad88018080024b007578801808008f90030a8808c080046907df808004080b999007038871408e0059000030801224a2e400b68ad94000060fad0c000a772fe0005c3886580016080001f0a25c4801401bb54004608010e700268880180803275000b588048080006d2878c880360801c810026dc807208000c506ee08800c2ee5a000080801345001190800604a15c005408086d1009e2480e8080c6130006cc80e02836640012804848001c04065000026d9aec006420721c0060080305b002f3480ce433c7800228633f40380,
  0x2257800420916a400021c4600000a080025100bf9480423b2038007e080386500132c801a080040f0041c8803408008e132f250800608000ef00fc248032080101f05a9e080de23648c04d80800e5d098f94802a080032b180960804408008db1dfd58800c0801ae30035008064080031d123af8800608070ed00027c8006032220000e084d1a30001e4800408004251c87ec802a080a3e100019880080858f8001c08055b7000d20800c0801ad505a678807808080bd0011e883780236b800e00a3fa77000008802e080051b186b7c807a3a44e800ba0801e01000af480640801faf0960fc801a08025e10cb3f880180801fbb0675088082119574008c0800e354fbc74800a08001910090488036795c2401ce08006b9032b808026080cb3b0004848006023ae800100bddc8002c0807ed30001d080a217adcc005408006f7002504800444e854004878f5640284b75b3c00c63ee7a800c0,
  0x80072701d524803a08001fd08002410176a100cc0717a8006e726554003a0801567007b4880080800a9f027cc880600804b430014d88012080262701cb94801226dfe000048b915802ea08001c10df4bc800c080041966ab8c804e0802441016850800a52d334006208003131879d880700802a65007f0880a40804705032590803a08003a908e584802a48f978004a08176cb0002748126088add300008880c60811ccb000104822e080012524910080c408070f90014b881bc08001eb007e00804208073ab00171c800608000c101f1d0802a08000bf69e0ac803c0786e4003232bac000460800137127e84801a082e5b9000080807008386c30005a0801408004c111e1f880be080036d00927c820c0b397400d8510af4023808005c900402c808601df08000c0621a0001080e08000080802db300605080220800061202f2c811008170e900019c8252080028d00e698818008001372cc9988016080146f002e748030080039700c78c802a,
  0x406c50015208b85e500001c800c08012c101dc448010080006b0c669c802a08027d10012608020080a18d0009e080f00800133080029301684100360800d8701987c802208277c100021080c00f789000e408211b70002e886060804a810124748036be6dd000022099140004080554f00090c80620803c8500040080420bb4e4007808069b50002a4800c8a320c013608003a93f5ef8804e080035b012b948002080268f04f4488012021484006a08008410067b0803808005bf004600802a0800043da930c80103b214c0002080017b080024b02da790048080146f002c7880420804a1d00c334801e081d36b000598801e08033cb073d5480ae0800db7001520811e08006c503d47c806e539158003408003fb0dd9a0804a210bbc00180800293007fc4811e0823263000ea0826a0800aed0155c480ba0801855009738820a5e64c40212080094904b0a08058b460300002081739b001004803005dc2c0066080001f080013914adc1008e08038e100048c8008,
  0x8006f73677b880840b64c000b408069a3000888806022d5080044081ca5100011080180377e0000637cf04009c04846c0010b83cec002a080077909dcf8804e0806e81013b3c807826ecec000e0800833003c80805a126454004e55b8f00034d840980026080006b08000bf03af3d00a21bb0a8018612f67c0114086e30300017c844a05257000961f736c00040808617012fe4805a2910480012080024b4c764c8066247ab80008080010f080033b04c2e9005a08059b1000ba4805a5ebe600064080101f3de348803c12be20001e080016f023eec8054080bcb70011c480060f5cd0001408005a70068d8824c0b1c500016091a64006c09f663300000c80540810ab70006fc80600800283009f3c80560806781001ee88004138bd0013a05a544000a08044ad038c588038084056d0001d88040080065b00f798800620fc7c000208004c70d4648807c,
  0xa0c5b700000c802013987400300a28a4003a0829e210009d8800e080037100df3c80b80802239004aac8038970e34004e240b2000340801835001f9880a82bcbd8005c082e5bf00031081bc0267f801620808209001a24844a08005155ab72080040807f15001818800e080092303a22c8072080623b01328880a808002e3066b98800403e700007808190d3000b708054077ec8003c08002d7047730801a0804db10363f480100800679005d84801e0805c2f003660800c06cd08000208032990004f4800a0805a29000cf08072080041901f07480540b23bc003008021e902513480120800955003ae0802a06cf0c00484abd04001e080107b314d00802008005c9240d40809c1fd5d801f80412d8000a0803a6d0296ac80424fbf000032067b740016080091d589950802a0a898400560b6ad004ae0800ad901407c8024dbb9dc008a08513f7000378803c082cb1b000240803c,
  0x2d5b80086c5c4f400ba087fe6500003880545085b0002808005d506930080240800815792fd8808a0800a57044db480780cae6c00025098f0000a0800b2909e3ac801e08011150d0fe080620801b4700520c804e0806557000500811813f0b000f2086eca70001e48118080009708001f30886ed013408017f5001cac80a2080144521763083788ef7600004037a88007e0232bc003604fe300080082f54500007080120784c4009a85aa1800c653d81c000c08016072ce3bc8032080030100c79080100d40d00018080181d00240080324a173c00100800065031d94803c080316d04482c800e0e006800060800463674c7480464a2590003c08007b500331880f8080011b08005bf01514904a208790ab00006c812c88b1bc009208000a308000bf0b9f790072063a6c001eb84d88004631d13c013208012b30613c880020918440012080023b02a6708046a981d4000c,
  0x800d2b0e8f908024083775100005880820801ad5000a2c803e06d498004e0d0e2c0018080c8930003bc8058100002f0a1b44823465328c067a12bb10003a08001b702dec4802008059030008ec805208233b3000c78801a71ae4400228c5c20005a082494f000084800837ef5c000a05b57800380800a49002108800a056db400502be2540016080037381643880c20805135001d3c80100800071953d3c806602c9b8001a02ce1c00280800a39002a548002080eac50005008048079e70003008002332bb830801c0805777001668802c0801b3b0231808012080629f00067c803c0800de52ce62480ac095652300000c80a8038d2405c002cc9c00c66464f0001c34c63800020800d811c9e04800a080075104b9608002080746b00f55480840b916c7000004807e08011ef25c7688028080044f01ee888084068e8000120800b5d15a11c803c0800097022b3c802a1e2e50000c,
  0x8214b50002288036048bdc004201cb780008080a3490003f8826a7d440c043c1269b4001e087990000e27dad40018080090501003480700810e7f0001bc80420800e6b057e40800c48ed48006e03911c001eb634700006080307d00425c802246fec0008c0218a8001c0597900086849d54003a0896be7000030800825e22000dc20929800660332dc004e0800565363e40802a08003a1192a14816a082d251000628807c020160025a1aeb7c06ac0801ab100afec805a080016f0a1a60804206210c003c080150500114c8036080038f0634c8803602ebfc004e350bb000180813cb50000c080262da64c000608021e900515880544061c000062b9ec400180858c0d00004c8012043c60000408006df002bf8800e083bc4000c0edfbc007008042d300066c8066644ef800fe27b3540036,
  0xbee0e400023f5908005a11ca4c000a195ff0000c0800a3d1e85f8807a02182400100809cbf003174804a18000133bc03080cc02c2a8000a082529b00023480e69bdff8025e38234c031c0d80cc001e8304780050085afef000028802a08145d90000f480a275ae5002c412b908007617979c002a1831f8003001a568002c0800dab01ce70801208014990013dc802808053db000864801a1acb58005266213c0014080c8b700017c800a080002f080008906baa9004802c47800480f9978005a092a20b00002481dc7f3b2c0246051530008ab77064001e080f23b0005008070082562d000060802466d3c800720802b55003d5c807e08009230227e8802a0804ac3005d84800c07f2cc0092080587b002708802208050d500eacc8006083cad50000d8800e08169030004ac805206cbb8001408006bb07a390804c08736df0000788090,
  0x8026cb00db84809e05cf6800be08001330356f480ec858094007e080f35b0027e882340804c8d004bb08114414328004608192890018548038023654000413c404009008000ef080064d01b48d000c0800b897dec2c80200cbcec50000048088081f139000114805c01e35c023208000ad080019905e7a10030080108701770080fe08bea2900007c812c080082100766c804608009071c7d60801203ebec002a0500e8015208ae14f000034800c16607c004208006c5047ba880580235380048084dda1000078804eaae6ec0078092cc4002a080002912a188801479afe0002242fc9c006c08005f300c48c81e69f0888008c08009d9086f20801e0800b8d2a445480523a14c0001e0801e9500137481da13f5f00092083db59000514809a08008cb00547880420800f7f00632481580a1c74000408127c9000c54800ebc9aa0002e08019cf001944802a02d870002c217238005e,
  0x858379000050800a0800b57030f0c801e08008ef1874a080300800047d45e0080140802f45000b48801e800c7400180802f0900838c80062c59600082080059900b13c8098080032b01d68c816c7da81c002c0800f0b00c82c810619df70003c0605b8002a09897fd00000c801a3d5d7000100802d9d00c6908116728984000c6e8274001c08033cb0062f480200a598c00060802615017188801201ad64046e080d76b000338803a5f8fd401ec1d5d7c00a808099530030fc801851a38c004a08030df00ac8880060802441000e0c80f43bee9c00320929683000010802e078f0c007208099d7006690801423655801140800b6f025540800408000950800397084b59005a0a2827100000c8066152a48000e08003e50f4e748018080293f000aac80fa0832c630001f881ee0809f7700037c81de041be0000e080346d016ab4801c0f6eac004410000473730fc8124230184000c,
  0x91e9df00003480101ec7ec0062288440001001ec60002408066b501f428803008d46dd0000488072412ee400440557e4001208318d70001e8804c260fd001b8080028d08002a1046761011208011590026f4825809b3f5b00000c806801c514000c080055700740c800418ea54008608190850000b0810c080adf500520883840800dc7037f508044034e28007808018d907e3f8801e0806ae1000c34804c07aebc001a08036f7002b708034080008903277880140810d0f0003e080340800a21035c5880e001c7380010080492b0009a8809e233c6c000c03f57400360800f6700b66880340f177000b403e9b80062149bcc00060801de1006638803608008ad00349c801808be79f00007c804e034580000c0802d6101076880126ed8a4001808a30b500003480400801c130009e481a4225c84038a08c478022e0806a7b00027c80da0801d9514e768800c08003b90053f08030,
  0x24db280004080cf9d0003308032204a6c0018084cd8900016c805a19248800600b346800060800fd300a564800a080463d018df8800802bdf800040801307003f308092082f69500005c80f00801f4900ca4c800608001b7014da082da080c4010005c484c26dcf9800420caa04002001c1ec001608008838ec8788042080006b0800293033cb50050082102900012480160801db713fb7880020822dc50003f48012020e40005e020afc00440f70b4003c1f42f400420800025100003d1e22010004126108000c08002d77ec7e080440805e2100fbc8810208001c9011e7c828e08005fb22944881a48d80500010081d9c3000a50802609a0fc00222d35400020080081500220080460800e2100165c81d0080078d001dbc81ec08014b100e984800a080268103400880a40800f4f00ad608058324ed000ba0ee47c00600c27840030122bbc000c0f08dc001808003d10aa01c8038,
  0x40bb08001e0814c1100038c80420a070c100000880b470b8300018337a00008e081365b000e64800838c5e4002846650c007a08e370000a052b3c0236dc163001920f263c004608395ed0004e0800cb4d96800a4080121f044600802208016e112cf248002152a38001c0800e8f022c8080b6029954004c019f8c0012080110b0213488020080003b051478803a080067944accc801808014450088748014082bed30004ac811e0801093061a70801e22521c00900800599021c248056080130d000f088024080097708fb4080068c70940052301b9002580800b47067da0843802ba1001b6081451f00111c80180800f0b0a614c8096a073b8001e0873f2b000054806208000b50800161093f89000608003c731e194800636d570009c0197f8000c11ccc000a2080a17d000784809a0800e4b3abcd8803c0243f0011008002c500613080041817b80038,
  0x44190c00500e8c9c017e8c6e8000208d65c000246204f8005e0800d1f016554800e08006a100f5e080220b814c006e0800757213b0080100801c4f000ba080a408019b10e5af88052080b48b001d34802c125bcc010608000df05c2b080cc12bfe800780804a89028a5880f808000ef012b6880060800c9d01614480160677a0002008006df0511a08048081b54d001c30800a080073700ad1c806808024cb000a4c815a08115390011b883bab80d64006e02a6c800040280e000080801247014e10802274c81400420800eb908d4c8801408007130190a080120800aab09631c80161be6d001865e11cc02a2039980000aa6b054000608012b9002ee0803e08be12100002c804808009eb6cf7c480300f24c400060a9a6a100000880a0056d18000e02366c0006029d80004c080642b004c08807e08038b7006c84817005077c013c08009ef0017f4809e,
  0x648600072080122900516c8038080016701213480341d793c0002080121d0018a0800a0800089618a74807e5adef000d8080001336b5e0801a080016f958e04804001f9740026086fdbd000020808443c68801c0055a8805ca0808d2900023480cc04731c001a08039a100cb088078056f38004e0807b710007b4801c08b404700003c800e1075d80018070118001e0692ec002808019310b43e4801a0fbb18003608033eb00739480100800757004d7c802408000e5012da4804498c48c009c12812c00945b68e40012080b04b00bce880140805689002da080120ca67c0082310fc8000e081219f002a74805a101d3800940800be1306240801e0a93440026bf76c800360803cf10032a480c408009f7002514800e0803275005f98805808009ad37d2c881fe0800abd7c98548464080078b43a99c801808133630002cc800a12bc70001404b6580016,
  0x8004550f6c70801802bb400046080040900f954800e082798002a0811a4d000514804021c63c003008004cf011a0c809e0200f8002a081f3cf00016c8292080001f4998f0805008005a7ada9d0805e06b22c00c27c96d0007008001b705127084b008000590ebd708012080103f00237c8078080671300033c8032043388000c081cd6f001900804e0800e7d03bcd480821898a0003c0801025001e48808c053bf000280815d49000180801a080235304a0bc800a0802fdb0005888036299fc4001e081f8250014d0801a01c154000a082398f0000d8812208005e722c24c805e280818004a080295d01dd5c800c54f97c000a08027550674b88062020b3c016e02e50800e815a9c8006e0800f0d0b0dc4800c08003a912cd3c80420800427030be08046081692b002c7c80ec08000970415c484240800257080028704acc500260a6adcf0000088042162e14001608141c50008e8800e04e7cc005e,
  0x801ee300727c80c40801115016bfc804a6880c0018408091c10028f8804e9f432c023029a43c03d6080267b00231080a201b90c000803f094000a28537800020800373009d3c800a8a2f10006008018c1003cf0803c2f8a28001e020cc400201f7fb4004208000f103ec988124080010d039d508054080040f6b4f4880180800599644328804a592a3c002e788ce8000e0800239029ac4804c1baaac000206f3b0002ab217ac006006bedc021ca6bd6c04d2554fa000c8724af000c0093fb00040242e500048080074b0a8480800c088f38001a76df5c00c40fcc0c008a15ce880002100004343aa4c8024083cf7900044c8054c82dfc014e0a27c80006080280d0008f4801e1f5fc0001e08000c14921d48030031d4c00380803209001eac803458ae440066030d800008,
  0xcb014003a0824e7b0002108476080026b006254800408009ef0964448002c5c858000a0803d1902dc6c805c080181d021f8c802a57e4f8003a0e4b1c00602ac594000e080acf1001f5880be1cf62c0026082b40000a07c434005402769c0014b5931c004e0800ed10b09c0801e08038d5002c44804c08432530003b4800c02d1a4004e0477780014098192100001080dc08001a521c3a880e60666ec0106020d00024e10006fd0125848396105bd800644096500098184fc0001e01c69c002808006bb0331bc80620800a678c1830801608050350013ec806c0801471030dec802a0800fef04ce78802a083896300039c8066080099b00c2588036090e6a300002480380800b93012544802e68a9c0003c257268000eb9374c003c934b5c0012036d100010080de2900105080240801c8b00c2e8800eac5484009c080425b027d34803c,
  0xa9c5000980806d4f00046080460801ce10008348002028db00064080562f000d3880440363800040d83900004e11778c005c0801c090016b481c00801ab10072b48074081257d00025c80b8080b0b10007d4808a1269c000d42f19280006041ee4000a08066c500076881b2080c8db00034c812a080005304e8408050db6fa000a20800aedc83d1c802e558300008c08203a1000998802803d4e8007e0808ce900654c806e082ed3b0001c080f408002f9015918803808003c705e1f8804008003fb0d74a8804a0bb384005208000fb3f9f90800e18317c025c0648b401be036c2000a60373a40006080002b063678811623563400960800955011db08004272da8000c039c90003607ac7c00980829e13000104802208005ab0027f08026080103f0d661c802a29e39001b60801421000fbc80b297dc4000e609137cd000014801c70a30400ec,
  0x222a18000c041710000a0ff5c400080807277013b8c800408020ef00162c801408031f7000ddc8088083fc070000b4803e08000a308000a7637071001e041c140010080163900393c8054b2a4fc006e0800335012ad0800a080aee9003fe4804e081ac29000780803001a0a002f00800eb700334082bc08028810aefd882d80812a5b0001d88156030cdc000c08016af00596c800a4b3b400008807d7000e457855800360853c2f00019c802a0804dc900b488800aaa0634003008299c9000684807e080f1370068b8800c08017b306b3a0800c0802d430112f8804215a95c007211b0e000b6080392f0127f4809408185b700230480601a3dfc010aa965b800ea4f3e1c025e028f8800c44a42a0004408289670003c8802e9526a4000608011ef017f70808ab5db74004a080023901400880300800a9327eea8802808008290163c881ac0801a2d083c8080d60f4e6c0222,
  0x8006a16f9c788006084e72b00027c8024080568901857c800608044830057a88026254cbc000c0800fa101697c812a0807faf00c84080140800e09045ef8809c01a5a00346049f74001208028970055508036081a5eb0003b4802c02e37c0004080285b0504e4808c02b3dc0114080125f3cbb5482260d57680164c4ffd0000a0800de50032c480180897033000084801a08003730654b88010170a48002a080161b0191c480600800059080038b0450cd003862189c000608000835515b8808258661401680807b3b000bf4805a2800005819ba0803208009070083a4801208008ad04b818800408016eb007a108030a7841000e408002390352f88014080021d1de7808052080016108002f9013fed000208018c10090c8802808000a328a628808a1d08bc01e00921dd700003c81ec2b34940024080438d005f3481046decf4018c08087dd00043c823e0805539010d5881a0027208005a576014003a03c2100044,
  0x156ef80004080686b0006f08024080015d086928803008002a50178988012080978700c42c8032080684d000dc0807c7184e8001240a34c00780811bd50023c4805606791806d20808a79008734803639d9e800660800ad92752548012053b5800ca080024100b4b4805c0e2fc401c208c702d000088805202889c001e826cc800060803637000f3c802a073b7800061384bc001a081a2a3000838805e0fe34c002a0800a1f01fd88804a158fa4004008024c501de4480180801a2300c2ac80660800b93006a988050061c28000a080061f00af5c831208002cf6282c080081b0a70001011d390003621048c005a6cd2f0005a08002e3022eb480863a54f0003008000c507eef0803a4f2984002c2f7694000a090f9000c6080e8bd0005dc808a0588f000c8080004f080007f097b4102da2383ec00380805b4b000ac4813e16b2200064,
  0x6f4e24000c100000b6c94d48042086165d000210806e0bbdec00060829431000d788022080050b01b23480202eb4cc0030097cb400820800f9548ba00800c0800199be25588002148a2c0094080093503276c80480802b31004cd4801e080d0c1001b90807aaa9ddc000a0802fc30089b8804a27613c000a08003b900774080660800c0b0035ac802a0803b45011820804208001f79b6eec80181951d400604ba6ec0018c6ceac013e08004552af30083b66fbd8c01da02da60036409afcd500001880020ba584000a0800059074d008006080575f001af4804e01a358000c080ec7b0003c0802a08005f3005d3c801a4d74a8001e08016eb1a6dec802833231c002cb89814002a56dc80001cce02680056080356503d33c80420812713000148800a08077d500035480624c3040003c07991800880802f7d053b98809608002e702fdcc807a442d980090,
  0x8007c300d3c883b6042a9c0106081387f0001e0833c0800c5f0247688018298b4800020802e1901607c805a87d1c000640f0d3800bc93388000289cbbb0005a0804297000bac8048054234001a832778000c093460006c19c558009a02c00400324d5af00018365c0000040804f870030188006080135724aa3480140809665001d54808e0800f4d0e26f8805a080074f058d7c81e008002570149c4843a080076d0682c0816832e45001fc0802753068e98803209718c30000148030246a0c00460800f0d34eac8805c22f8d0005408119a70000e8803a0800f250113f480120805c770004b08014785de800041c6c80005a0453fc00120ce238002a8b77e40056339f280016a69a7c0026080817d00a4b0802a706e6400e20800509057438808c08008ddbf620082580f13d00444080049300368881920820dc50002d4801c,
  0x800925002cec806c4dbf3c00e8cd37dc0162093e28003cca9230002cd842b8005408005e7030490800c0800257092548803c080007f0800185176cc1003a8178cc001417b3640028019f440026d122e800dc08002bd010950843a080485503efb482dc8961d4001257fe0000a6039384000208167cb000230801eaeab64003a0829b5b000c00801a23508400960805437002360808a080102100168480460800fef005700800608001190c3a74801e0b1438004208005e7014c6480600812487001d4c80127b4230001e0817e87001254804201fbf0001806b0a0003c080207d0261a88018027eb800620802d3b0080d4803caae114001e0810975000140802a0800e5d136724800a145ff800560804bcb0005248022080534b0056588066080061709ac14802c01b9bc011e08017c90f2fb8801a01aeb4010e0804b1300048880700800d8d0010f88060,
  0x66b580026034c4c000a0f5b68002c08633e5000040800a0802e37018e0480ec295cfc00363e3be8007e08060f500150480349c7f8c002a0800097025b90804e0801b2303b88c803c84b79c000c080095906789c8042080004908006ad05fa01002008004430100c0800a08023ef00e76c808cd7b37c00160800949012a08805408000a7080051504aac103aecaf7c4050c08004491bdea4801001d46c0042080074f05f5f880080a4a9800763aa4e4003608a74070000c08026080d8e900433480160802fe700ee38801a09832630000148022081458d0008d080240361c800621542dc009c321fc400220800cb500f49880240800233143880802c0802ddf0029d8801e60e11400063513a0003c0fcf880054203ec002520c4c92d000004817229b30800440a57d000040ecc88009201acd400400802c0f00579c80c6083ba7f0000d8801a0800949a6d23c8048,
  0x804f07003b4c8104080c2d500017c80160805435029d188008084f58000c08032f30094d0806426c9b801b69a03bc00a469f55400580800aed04a10c801a081718500059080160d454400480bcb8c002a080224f047ee080141c81880042734d94004808005f307f0dc8166122e38013a05bdd401a40809737000aac8040080c09b008f94800608089b9000210804405ec280012080172304fa248298418c5c016802f7cc012295d2e0009c0853f0f000208800a08000170afdac806e0cb8b8003c08006df552940801206be6c00360802231004df080480802d43005ce0803003c4c000104201200054080060d00b718801208030d70055148048080010f080076d0146ad0030080157f13ffec802a05cd90009c08592510000a881c408000595d1f10838e0801733297c3c80b6330f3800a2777d1c001008591010001a482d80847c8700047c8034035afc002a,
  0x1d9ff4003008049b501d034801a080ece9001c88809608029ed00112c802e0813a030004e080440804d8d001e9880babf3534015424f33c00420800107080026b0268c90074057490005408001b100f5188030080035500ba888066080e86900318480420f9c6800fc2d4ac0009c0a6fb810000088006080127907861c80780802f11001f6c80601272bc00d00a362c000601d760003c22642800ce0800b1b0084948118080009d080048b022a4d005a08040610034f8803e37ee4401a20805b25016f08806c08003fb03f63080060aa58ed00000c801a080149f095150803a04e75c009c363f540078969474004a0801597005b60804c099feaf000018806c46e210006c03fd68009e36611c00e89aee1c015c85227c001a497da0003014798000c008078bf006100818c082d01f000398814e0c6e7c01ee080fcc500017080405e3e3000c8080c659004d20803a,
  0x5a9d800023f8564000608001eb0500a8806408001a500b520801a08009d904fbec8004128b740024080332f00c384804e0273c0001a0804ce700063480100803a790118a4808aac198801fa0882157000074821c081363f000344808208002510138d880600800239080033b006af900300837153000138807808008410c40388026080011502902c803414be6c00a2280000729ffa0802612d58c02b0080028d080045d010af501a408033d305f1cc800c0825961000bdc801418555400ba6169e8000608b211b000034801e914bd0005405cd880006080ad4500453480040803607000a44800208051c10034308016080ce990002c4808c08051710004f480700804c610009e4800808014450107b4803c6a38f40046081a9750000d8801e081a9030000e4804e08000fb0f3a2082a6a7d71400ba084e6df0003608014081b5bd000308803c080062b8ba0008042049b7400040aa0ff700000c806cb4b244015c0801c45003cb48054,
  0x8194e30006a4833c25d234000a087a51b0000488014080014b0823a080040801e01001548800c12e1000018080076100ed9080140801ad703dca880060802dc5000ecc80280b3064004e080098f095670800602814c004208007eb0028208038080e32700091080b4080007f0a09888190c76488002a08013af0101c4800608008530020b88032080038f012b2c803c9a265c000a0807361014448800c7650c0004e01f4c400869df0e803c00803a2b000d8882bc080078d002160801208a714004e08000670706e0806e057e24002e080fda900013880080bce7800340800bc36365d080c8340820000a08054610005048012032fb800ec0806f8f019db08070080006d0678908008047c60005a28484c001e08032cb045b30800a025b3c00240807219000d44803802fef4006408011e73b1294805a084d8df00007880da0800d3d021bb48342080025900f9d081ec05b6180010,
  0x807faf008dec8064081b3d90003b4800ea1d248004c0802ec301218080140803f0b00095880120861fc30000c4808808020ff008db4809609cc74d0000188092080d1d70001c480041059fc002c08021b500110c803a080011500ff008026066ee400240801df90d531c831e10fc30009c09f190b000008848408052b100c9f0800e0800db717a54480288e035c000c3c9f9c002608005e7006ee0802e08014210a7bec8050080821f0019c480ae08b015b0000988016080221b069924800e080047f012b8080580800dcd0042308026034ef400520800f0d1756e0805a08003d71199c4801e0852303000030800807936000480800b1b0082d08006c70e8c00420863dbd00004080462534ac002608026050d787880607a0cc8000a0807ded00e82c805a0800be90af920802aa17624001e080014b1c8810801e043ddc0044080015d03c574816e08030d70308b08090080048b078a3080340846bdf000078837a03c44c00f0,
  0xbb1e44006201df1803e208009a30090fc80146f8ce4002a08019990017a880180f2bb80010086a78001806ecb800f2080187d004e34801e27990800160ce4fc00b034b8b400b80802047004ecc8050080023300956c81201a9dd40004080153d0286bc80a4080622100566c8046082dc11000120807851e790005c0804a230005c88058080136d2b13e88072070e0c001408ab6c000a08003d158d5f881e225b3dc005a08191ad000110804008000e9088050800c0800d810362b880020801fe704e2bc802e048978003c0c1f8000140ac8e800840805e730117b080a0180000b8135d080121000065035964805a1835e80074080562300071080f008e75000ae080059f2dbf0c836a080d35500534080ce2ca92c00160800b2d49c398800c0b5b60003c080127100e8c8820408007cf05b6208110c5e7c0005e08001f708075480544f20b400b0,
  0x81b9c5001ce0806c080059301a838801222cc440092080377f0010c08648080070903cfb080f6066acc00665c3078000c08001c100eb60802a0800397008b3c8058081b72d00026480260800115080015d0a0a51003a0803a87000c0c80ea01f488001e5e1e8c0026081cfdb000140801eae644c007c2159f4005a08012b50038e8806c025e00005a080e6390061ec80424c3ae8000604748400242dd764001234dd900072157a04002a080089f0232988024080555b0006908012af670400b6080014b0b7d40804607ec0c000c0d43ac001a08016e1086d8880220801b59005ff48006080b41300247880fc17f52001e840bbb00250110c10001e081386b0012848048081c64500035480260800b57009808802833817800209ca288000a080055d00408c809208148130019908036066914002e08002dd027c4880205989180004019ec00042,
  0x848adb00007080fa083def100009c842c0814a2900288c81980800be1003dec82280800265bd7d4c8014318cec00a808008dd01a29c8018081274007e0ee5e0002e21104400501e0e84000408009055145e480660801c2b005eb0800e080374f00535480300845f4d000044806a080059f00d3808078460cb00018087f97f00012080321759cc005a037958013808006a30045c881d208008ad007ddc81f40826f8100008c828eb674f0016808001a50106a08012080136d0023e4805a0802513002188800a080018d0166ec8024c3633c000e0800dab01fc9080469b5b84000805305c00820801d950cc6f08002080199300fc14805a08505310001e880280800ef9000fd8803c0800c11004590801493f098001c0800185036c9080620286fc004c0805d55006c6c801e08000c5080013d36f40900265b78c400ac08005d1002ba48062084b45700031080a608011150077f4800e08012c1000f98803a0800e1d2e3d1c802a,
  0x80a9fd001a20800a047604002c055d6c00485bf504001e053b88004e08004c701876480460800283017280801e08005a702b014801807ea5c00a2080287502829080087ef6400058295ef0002a024fe4000201ea8800420803979001e148066080074f1aecb8800c080006707ff708004530238002a080d3690014dc803008002ef0882e4807e08e014d000018801208009ad0095048024080eb0100105c81ce080d9b5002a3083f602a84c02a20808209001820809a02cf1c004e03b010000808008cb745880800a08005930076ec80600243cc00062c06a0005008007f703a700801809fc700010080115f02ffd08096080e90f003ad480a4111634001c080b5bb00612c801208000df034620804808063b300345080621260ec0048096c7c004805033c002808002dd0f8e7480620803401001688800c08001e706704080220801f0d02c99480ea0802a2f003bb8808c,
  0x242c28000c52ca40003e41d35c0004888edc002404cb9c0032080576d005ab080a003b6100024099e5800a231a8ec002a080e50001a097932900001480523d75c800120800853019794800c0a1a8400140805cf9018b4480a20800209049990804c1f62d8000201f5bc009c0e675c002e08018550132c0827c175f980408165e28016a2a6ac400243dfc0c002208348250003d8800883d208008e09975c00500843abf000164801808201a10008e4800c6ffb44006c0819a4d0007c4801e0357b000040800125080028d00e149000ca9f1d0004408453a100005880283c9a68001a0807e910001e480360800053076bb8806c08001b1122140802867ed5000300800e9b0039f0800e080312100a2c4801274eff000229ccb64004e1e687001143461e803ce0810e470000d484180801979017b74800e,
  0x49a114001008010390049d4802608bf0f5000088808e082450b0000b4804e93b31000ec0801a211012a880301caa5803160b4dec00020805a9d00038880221452b400320806efb000980802808006657fa9d080360800eb102634c80841c0c44004a0834cfd0001a8800a0800c83037d1c800c3426b40084080224b0030cc810a080045d041b608228080128f02585080d0030f90002c025348003a01dcf4011024f53c000a3e6010006c08034c900895880261e874400040802c9302403c800204eec0001e196e5c00549e759c002e5eae80007e083e3d1000564806c08001bb080079d00a8cd007e0806c5f004110808c06962803d20861871000094847a080094d0c4d0080040969ecb000018803208001070142c480480800095080080f021a25009a08005bf00693080180807973001620800c0800581068928803c080006b0cc570800e0800655061d448034ac36a400542681c40006,
  0x803b2100050c805a0847f690001d080be68ed94023655d4f8001808064c700b7b88060080443b0003e880e4080084100547082220812ae70006ac80820809a7500019883d408085a50002608006080100f039314801c50dd4400320826063000958800a01a994000c0801b6511f454804e666a500036080186700117c8060077cc4002a0800577005cd08098080008b03c7c0816008000ef029e8081320808bdb000ec480140e976400360961780040381e28000e080276d003614802408013c315154c80280805ed901884c800e080149f000cc880dc1b5b8000ba0807225006c6c80c270aac800de90ace4000a08d88bd00001880fe07c424021606e8d0008408015b5000e988036185eb4004608000530a9890808408001f7075288804e1ef2c4004208002a51676b880120800a6300450c807e0271380048057a0800a23b22b4007a815680006c08014a1093a7882fa,
  0x73c70001c206c28000c08028810038a0802a072bac009002dc0c000c0800313080067f00846d002a08014b1003900803c0e03e800320802abb06608c801c425874005a9b0f28004e1c3e9c009244ef7800040801807002010800c15d6c800cc08116ad001440800618d044001e9d5a08003c080040700a500802a0f417c005a0801ab90923e881521f7cb4003a08006ad0833a0800ea9075c000a080027708004e101023100a2080681100180c809608178d500234081b20801079001c0480f40cf21c02d021c2ac004e08009074fb258800208844cd0000c480a025de5c007e0ef7a8000e03b32c0012084126f0002a8800a081faab0016bc803e0269c8001242002c008a080011b0bc5f0802a0800f0b001acc80282545a4006e8dcf70005a0800de5125444803c459dcc0004b4d5540042081417d00052880260a1cec0024,
  0x195024001a0cdd00002e0800199008a84804e121c38002c059090002e6fc8ac0042080006708000ad03d7d101160803707041d7c82aa0f207001fe08df6c00329eac1000e4080244d002398812a080010f0e739c803e0800af300423880060800f4d171cc4815608007553ac1e0810c2dec28000c1ddf3000260d59a40022080457d0068a080081cdb3000520800259030edc8008d060c400400800065080006b02eb25001a0800e7d0cbdb880540802ee7093a40807e0ef984003a43c350003e0a75e40018081ec5f0000bc8024090169b000014801208007ed0052e880641ee7300054080dc390022688200080025901b51885d60599bc00900803e57002dbc804642c3f00014080064d2c62e88064105a80002408043af00448880684880d8001e080227f01b9ac814a02bfb8000c08006bb05f180806409f828001e081b7c000e082e1770002608018,
  0x54c720004e05307c007208109d50002a080500801a4d0035808064163f6801d608228950000a4832208002230f61c88012080018d3107c480420835c83000060800611d8c400440802275000e8c80960800133036ee0809c1361d8002408000ef022960800a080062b00471c801208013eb001818803223c0d400060800de704bce8800a01b72c00180ba4bc001208000972afb70808a080082300a074800201cd68001c080cb53001c808108080035b2122b081400a21b55000010808e080052fa60c44805015bc0c001e080410b02c45880900801b8313257880640800827003a5084701d0b1000d0069330000c08071ef018a08801e0800511013b8480500807159000214808208005cb08dbe8815808012cd04d70880220801c2d003a748050080042d0036948070080da8d0002f480380803edb00445c803a08235c70000c0802c09f3b8006c080189b161b10803a080020b0d88dc801a6286880082080177b005d548018,
  0x3d1b34003a08011d1000f608038080013310681080460bd8f400080860bed000284800608678d300005880a00804789000378804a08027a700f92c8024036554002e08000e5191df08036214df4000e2eb548001202ac7400a2800920006a0802a6d07fe6c801a0b11a590000088010204018006e08001010fa8d480364707d0001c080023b006af8807aaaed14009c673964001608463f30004e080b449579804ee8291240130038c7c005008009f532106480100800d817547c4808c08004cd0c0c4480882105ac001e0800095348438804a0807c8b0019e481260800dfd0343e8805208000670800191030175003e0b6338002408082f90015708088d60d40004208660eb00003c80080800e9b0752cc80342e011c00320800b1b001ae080340887e8f0000a88012080004f080008b0cb19d0008080030503248c8046081773b0021d8800e01d974003a080721100106883740734c00010,
  0x40c550006617ce24026a07baf003a8bbc64000944f81f800447e4190000a08013d9004434803202faf8001cc817e0002a88c674006e355bb000b80818aff001440803c529098005408003e5052c20803e080b74700076c80b8084b6c500036c8038080991f005f3c802206f7800012041afc001a879b98002408ca20003c033f28012008007c906e78880b43175c000ee1bb37c031e3e716802002e67d80040080189d0149e8807e1e53340008080f595001a748046666f900054024b8800560897a40052223b4800080834c5d0002488016025d640002080065b00af588024757ed000d608006fb01731c80e42790fc002a0808eab00031880240801d7113cb0080062c385c00b033dc0400720802335001ff0804608dc295000054835c01b0ec024401a73c0308,
  0x39e9a0002008001cd00dea08006084bdc700010c8028a1fe2c00020803857002e40801c221958001e15cb1c002a080116f0502f8801e08004eb0bf96480320800abd68f4e8801e080065b049ad48016080289f00615080300802fab00da70801e08182890001a480020800b8d037090803a0800eb10ddacc800808350db00004c802208002f908004250084790038082d57b0000b8800a08013f9034ee4801402b9540004080446f00354c806c080021d01728c809616215000de05348402820804e3d0117f0856402e3f80024ce1a800018080038b00765080b00800611a4ba508016080744100171c803208386db0007608006081511900014c8070ae180c0032029bd0001227d96400066af2a0002e08002930b23a480260853dc1000158800c0808fc900046080720c6f763000004809a0801f9914293880861fe074001207d07800720e5d9c00a8080a10f00031c802e027048005c080195b0194b08030,
  0x2bba7801481118e8021e7054b4000606acc000120801b9d00167c801608003df01fd1080480808c3900e220809204b63400520801a3f0016088018080035f0088f88044083c7270001a0801608079f30005c480380800dbd009d6c8034120bac003803b2340070080f6eb0001a4805408062fb0002f48632401500004e08018fd002dbc81b40800d5502279480560801fbb057df080700801b05002f10804e0bcebc005410e0e40068078ee40096080d199003230802a08006790377448012083faf100023880160804f6d038c34803008001c101478480360800139092ac08006162e1c003208011fb05f750800c0800409003ea8802a0480ac002e107f5800b0080454900e9788058080007108000a746ef190260080221b000988859a03b48c007c0bbb3c0038080127d156d84805808035bf003abc800608003cb1391a0804208266890000cc802c047bcc001002c21400360264d8000c,
  0x4422c003808038dd006a7c805205aae00026261de4001c08076550002f4801e080064d0035a08002a3483c004e0800097b8a480806009c940004208063710209a480f4148bfc0194086064d00004c808e0800241b25cf0802ac2bbe4008a080044f19c1e885700807f330013c88048149328004208410cf0004ec800e080bf930024f88088083dc0900007880540801cf91079a0802c24ab68003608029a7057b8c80067f8490001808009d92bcd60802a08003a15de32c805a0804ac5019bc8803004e568001008000df592cc880d40809b95002990803c0805f7b0010b8812408026c90008d0820a080098507a844803c080051b0066fc80060800b231bd578803208013572474e48018080010f00d85c802474d86c0090214aec0036080c7ff0003b0802808020b907b3608042019d4c000e08000590cc40080f0031d60000c3db4180016080071f01e594808008009050ade6c85025d19080020,
  0x838a04006e117e90001c4a75b8002c3e11000024080016f3de98880760800a9f0073748066080b14d004b0080e408017c901f0c881f4248f9000c008007b500c17081a2164ab4013a06d148001c0800101213ea080320800ac101fa2c801808004a33a21ac8018080120d02a3c48022778518004e87803400140d6d4400162bbf1800660800175080058f020575000e075b00001e01b7e40016052c38014c554c00026e0243fc001208003556add00802404bcd8000208424d500024480780800e6b024f7c80120e7f20005e08000f11b7d7c8204080062b009da4816e08047b1008a00804a080704f0003748016313bc00068bef850001e0801079003cbc8004024f6c00c20803c6b02166880580800011080029320c719015e02095401da080fccd00308880360800d0300912482f407ebb4001c029724000c0cc444001a08404db000550805e,
  0x56bd740048792b2400468da6f8000e1489dc00b20800469080050b004d290012080ab19008f34807808030cb000834800e489d28004202cb6400840737a4006408000c502f55c83fe03d088006c29ab2000066ce074003408003a10358a4800808006a316f4bc80100800f0b0044c480aab3a0f800a65c6994018608006fd2953b0828893ad40003c57dae8009201fc0400245fe63c00180800a3d00a004804606cc6000303bd9c0000857a9900070a76130001a139c4c001e2705e0002e0800101082944802c07274c00a20800653070b98800cd0c7500012080c51b0012ac8018081686d00020c80240801da71270b4805204d730013e08037c900083482660300f800d04c1ce800500586e80030082cf2f0000c880be080ba17000924801208005090118f8808c055d3000a0080a24d000ed08162,
  0x805beb00060c8074026df403dc081127f0000e4803808001af0800251009185004008018b302859c807e0800779009360800e58e66400060800d012b60e8805e196e54007e08011c30024c0808a0bfb2c003e08244030001708028080059501ab20804206c8f4003c0800f9500a7948018080334101221c805a0800035080005919f2010024080025700cbe8808008077b90008f8800a08001bb08002ef015a750002080078d0253a08090084aee1000080809c430328004607a9f400aa379088007608125cb0002c4807e0b2c80002c06521800060802a4f02115480402c00dc000e0800cfb047f8080340802e2d018af883a208040a30017c4816219cf50003e08004ff05da0c802a0241c0001e0802d8902ec04800a0801b3b02c4f080123c04740072080574d0298088230080013704cd4881a408001b103b8c0803a080013d04b5ac81020228a80008af763800244813f0002401e5c8003c0800a57469c90804e,
  0x80254b0041dc808620d4c00004352c9800480803f8b001ba8804e4ec8c4007e0e84d00012080a3b7000594806e052ab0024008019ab016f1081540805077022f0882a80806421019df880100800b4750e6988030077ef800960802897000bdc813e0800355080059f00d2f100146374c800b212996c003808009fd48ece4803a0800ddb001980800c24b4d8001408004cf028340801c0800209007f3880240800a310039c0818888d8d0001808068ef0032808064a5ab48003208016d31c81f4800608009a3019e38807c0259b0006216bae401aa1c2538018608024a101d74c80f00835c1d0006d481ce27fdd001740800515015ad8808208b98c0002080031d399140800a080743f00113480305585940002027d18003c080160901c0108004080a8e50011b8809c09026c7000030801e02771400180800067080006b0319bd003608083b9000648804e08004b1128f04803c080df5b0005dc81bc,
  0x807f7900039080240801bd703f258809619ed74002a08006c53bcdd8802a01c4c4001e08019810079c8800c080028d93360080740285c8004e0808a410001dc804214d448008208073c9000e1c80387ea57c000c0203a4008208021730006a8809e0800d3f01336c862e08594490000908114094938900001880c82cc52800a008194db001cc8800e080ae590025cc80c428428c001469221c0006087fd9500010080125de344005a0a95181000008804c08016e10581d080020ca3dc00180809c9700842c8010080004f080023b097375003c7d76fc000c0802cad000ad480060800b230060608084080c3cb003d6880205075980042078ea4008e080fa510009d881c40801dd700653081480801d1b06e46082fc080018518ff0881aa083724f0001f480a231c690000c0800191048ef8803c686a80005a5de71c0058080b4950001ec80080802af1005b7c8004080040f03576c805a027b100042,
  0x80041baf52ac80381351dc00160d8c0002d8080565f0009b0806c08044a1000a8880045c90100020082c41d000c508004080121d08b1588018035538003c08000c70fa0808038080004f08005cb0306d1009a134604004201a3b8001e0800a6300531c80206c9d3c001e0226a0001c080433700055882c6d05d6c03e80809a250002ac80180802e2500294c8012081b57d000258803208050930357dc80181a4a5400309187c4001e08001b718e2b8806a481d34002a08002693002a0802008006230059e0802a0330ac009404f11c00780800335006834801e5084e8000808001c900e49880180805e8b015aa8800605c2240028080015d0204cc800e08000e51d71408060190f0000d00801837001da0803c08047a50087d883bc38aa10007804dd8000fa1c487402c008068590005cc80a629244000140800e95001fa8804e080442902d1348016117c300030,
  0x8002cf01c500832c0800833c18d88805804f06800aa0861c3900022c83580831b4700024c800608016eb012b88805a07bb4c006802438c0060ae96ec007c0814c2d0000fc800608006d97d6220802008005e70068e08024080181300437880400c6b280012080003d08001850553d500200806a3d008d14800a080040f01ede0808c0eddd8002e08003050355448042047088004410dc60003c08485570002c880be080094d7ccdf481100803745000c7483b220b9f8007201bf3c00620a8380001c08001b1339708802608038050056d480900800dd300112c80c6080133703fe3081b687fa8400042283cc003008021a101a3c480f808146c500034c805208000f10f7b48804a0802f2700086c801e081032b00213880b809132d300001880482b29d8002a121be4003e1626b800461a40e400300830f8b00009c80384d0f9c005a02d63800ea0800a3d03a60484cc08005c90516e48018,
  0x8000831ba1588096080615b002cf48374075f0400ba94bf700022080017b08001c1132c3d00560804087006f20803402a9180020719d38004808091bd0064b880102b0ea800260805f7700282480340803161000dd4800808001bb08001eb089055004c08011d707e654800e097975900001082400429d001000804283053d9080b41492680014542cc000401524c0001217a0e4000808003f50450c4800c0513a40100080103f002e44800e08006655793e8844a08323530000dc8228080670300068c805a156dc0001008300bf0004e08006160374002408004e100666c8008081576d000bec80469c97b0000c08ddc41000078811c0831e0000a01d81400e6081aa1100010081bc0808bd900050880100801f010030d880500802e9703d1d88022080274d0034a4801e71e818000e0933c55000034801c0835d6100012c80180800bcf00b8a480120802051088e608006092a2400380817c2f001cdc8112,
  0x20878007808001b10800277040ee9009a025bb400d23e5140002c0800c5b023038801e080095f05c78c801646d70001a47c765800ae080a9bb009654801a0813e0d0021e880540804109000380801e068134004e61a338001e22b72400101ac6dc000208000ef2fb6d8807c03b250003808000e3298ba080a00800b47032820826c5851d8042c08032290004d08004033288011a08010bb06431480360801613000e28800c024bd0000208455770002d480063d0120002e126a2c007205dd200038025e50000a081d7850009b4806208058b5002e588082080a7b90078248078083138b00009c803e0824b8d0009e8802808001990105d8801eba3e640062083a373000698800c0800b8d01864080967847fc00100800bc300459c808c080b107002fe482f80800c831f85c480c60801ca30300608036080e90b0043a4800808003770a508c806c58543c006008dd31b00002c809a,
  0x3f600c002c0801421000ed4805a0a403000100800b5d12c1508018080013d03f600803808254b1000290802ea7d6cc00cc08001e7119ebc800e0800281685b80802a08000a308000e511e8750022080529d01fff880142b81c0004c081afe300016880480806c83001c68807405f89000346bdf780012080a0f30002dc80180801241012984801a0374c00070080028d7110608008080085d005650802218495c001a084488001008008bf002c288018080058f200a7880ba0814cff00275480720808fe10027f0803e02a904007c0801505002f3486a808040f901cd6480900804fc009e0801db30432108054032228004c080fb2f0011d0805a57141c005c093bdab00002c80060221f8009c04c2e00006080066500530c8012081e29f0008908010080112704d3d080240813d15000438803046294800140801bbf01cd80800a08025430038c4800e01ac500012080114500be3c8096500000281bfd2c03c,
  0x80060707bee08024080026b0254a880240fde500090025750004616b6e4009c0800aab00c45c81e808001cf00fed4800c0559b4009a0814d550001508074377f38004c0ee6b0035601b7040004080004712d86c80964b84f000323547b4035e0202b0000208029ab0005cc80480800223049fb4801807e3940010085446900005480360805cbf001800801a08018b304e484801008009f700300c80660835bdb00006080448bef98000c08004ff0034c08052080bcab00051c807224bfe8001e3497f40006090c300036061f5c0056080082101d9388040080035905f1d88068275ba8004603b4e4002603403003fc08152330005788012082882b00005c853e0801105002b9880023d3b04004e0800337009d588016a63a94000c0827bbd000c5480441050ac00280800f9503be74805a03b748003e0802f6f00ba7480060804739012ca08022,
  0x8af8b0001c0807d3f014bc88408080035b0062b880081a8fb80066080b8850002cc80a0240d5c016208018b908893881e6080031d5235248074083829f000064805e12ecb800080811da70006888006080dd3900130480780800d2162b73c80b808001bb3881f4806002f31c001e743e800038315cd000100800c25019d708002063e24003c02f84c0030081c04500053c805a0802965000aa0803001f600001e0802f8304d77c8078080dcbd003bbc800a08014b700e940800240b17c00180827a40036080130d0ea0a0803c080d8110022b8818608026050085c481c60800c83168ed080b608002e30fdf2480300809409000784806408000a30885b48236080045d0280908138245ae000a2080569b0008448076080013d0478b080300803c6500219080380398e0000a0c0ccc0036080098f001f20807808002d737deb0800c086c0830000788018027c78001408023ef08d4c080280817eff0017d08008,
  0x800cf7006480803c020bf800cc08010a30df5f081ca48e7d401800c2230b00000480044e4b3c0060080009508003fd06db9d005a0800b65009d208024a0b5b8006e076534021647f15001860800a131a7f6480460597d8001a0800aab1160d4801c361734000c0b133c0002080076d020830826a0214e40028ca7b8c001491021c00040d7bbc00380801763003674807018d6ec0056115f6001420800cb500b5a482c06a076c003c080585d000aac801c0800fbb4599b480065ae460001e1447ec00180802ea305d984814a08019a315d32080262a1b740030080975b00193480c4100002508000b513071d0120081e2390002f48164024b8c001640000036bf82880e60805cd700f71c80040628d401460d694800180cc388001c080042d06ce10801e223aac001a08e96d700004080840822cc90002088004080051100a0b080442ee658000c,
  0x801e4900b13080b4080001d08003cb16c7b9001404f88000280800053065e50802c080a543005ea8801808004190ca77880421e310400181e06bc002e4c3008015008000e5020d7881c205696402240800c91004ab4805a02c4c80016080265906dd1c802c0f28cc00240e7374002a081f7c90010888024b935f0000c08013ed000d48806617551c002405a2fc0060080215f01d1bc801001b2c4000c0800e2f047f4c80200801e4f07c00c8024177d84000a0800515010ef080201cf79000dc025f9801040cbbd0007008004a3a040d0800e0801a4d0018d481da100118d00296080101c2d80003c4311a8001a0806b9f005f84802e0800bcb0043f880140a1db001c60800281136bb48108082538b0002dc819a080001f0ef4808006086caf1000044803608027b9000b78810605876400368c0790002c026c380006082d3c002208b7c9500001880b4,
  0x7dd7000180800dcd016480806c552208002e0804643000714801a080083f0204e880460f4e24001a2c8af80070080785900f558816408127d30001f0805a084c45d00018480f004a464066408005cb0bdf8480da08000b50833e0801008058730022808098080055d01c250801e082678b00017c80281065e4006c080015d25482c803802d88c000a06313800120800b9903dca48012019e6000260836de700040c801059e86c00360835c770000a8803808003fd00455880a6080135703d7348062d57538000c082f7430000508082080011900d3a4815610001c100d800813e04db5c002c69d774000a0828d950000a88162080684b019674855e6d723800bc0a7da00036ae0cd4000608003dfad8a68808202f7240008bdb3b400066293480076080103900462c8008080156702eb4480300801a870e179c8022085cba90000d880020800c9504b8cc802401f57c0046,
  0x8000476f4c50806c080002f147eb88192080144d0027548222080c91100135083248b3518002408001e71588e08038021cd0001c15faf8004808f75eb00004880240800bcf19c620800e0800f7f003a6c8036080380b009658811408003d70058d080900843efd0000b080162211cc011a084de3d0003f0801424c358008a13a27c004855eff40012080a58500b540801802b79000cc0846147000038801e05006c00180806cf50002a48012b73658005e118ca4002c0804b31000fa480820c28b0005644ba0c00ee1953d800d8080075509d5d8805c0804c570267a0801206bdf4003c01a72c005e080085301b4c8802608b471f000014828c08003a9049cec844042197c017e080009d080047f03b2f9000c0489f00006080042d0a8174800c19605c000208027170074f880289836e8001e0803ff102def4800e0800679028fc0801e08f5f400160800eb10010688014,
  0x80009702b19c802220a048002408001fd56abd0806c06e83800500800b150f743880284a63880126080079f01125c81a008001b1011f5481680800e1706f30481ea0e0fe800cc0800e3b02100080960830a2b0000fc803811d4fc002a036d30003c446858001c067560000204aca40040084f27f0002f4802c250f24006008098e30035ec81029eb6c0026e081fdd100009c80364ca088006608002573e117480500863e4001e0802f290135108048080043f1c594080b20801ea101980c8090080366d000a2c83d408019990011d480540318dc00281032b4000e080038b41a100800608012cd001984800a08000c7080011920ece1006e67cf540040ab891c00660800371004878802c0800955237560802e17016c003208002390df8a08094031638005a0800b1500255c806c080010119934480180926f400120808d5b0056e880140803a51050dd0804e1007d40052,
  0x9bf25d0000148016082d0e90005d08030b92cb00026080545301816c802e080102100f4988060080569b001d8881d0080880300891880b2088a69b00011481b82cd2bc01f208006d90048d081f609e9ddb00000c80321000053141260801004e000006e32dc94001035e674000e08067ab002888802e0bab640032422218001092d588003208c055100008c8054089aed100001c800a0801f85009a9881c82967d8004e0800269051804805c0800de76007fc8030080114500e88480601165b4013e19d258034e08041ab03892c8010086519500005481f44ed0b4003aadd39000240e19a8012c0804d2f004c50800608029ab00093c8044083ac9d0000948042080024102b71880240801e0100adf0809a2f8d640060080020b00c39c802408045130007bc806e08024f7090e98801c3cc600005608362330003dc801c1e11f4003064869c0048156c5400060f8fa00002,
  0x802a2504c98c801401fcac00047003a40006b326f800202c3d6800280807bef0104e8801e01a6340014080298300557c804608016e5022f98801e080215f000ccc808008d3a99000014800c0b0e4c00280b703c001e08ac18008008003c704f588803a030984002a080024b01a130808a080044900bb2c805c08009851189248082080003b08000a36f68a10126080026908d0848506088f01d0000288070080293f00b26882540802881011b0080541a2558004208096a9000e14801608001df18ffd880020805b4b017bac804808013ed200b0480360802ae309ae088006080146f007a8c8010041604002047ab84005808000ad1283c4805a0800b650c334880500215480034405a50001e3a1cdc009605fa18002a364e240008081f23500181c801e0ab0ac30000088076081a6ef000564805c08000ad7163148052084804f0004808062084abed00025c802a4c7f68003005ea7802a6,
  0x802239023dc880a00800c0701fea8800cbd8010006808036af008e0080460800fbb015e0480060d7ad8005408027c107d4c0801a08026d50eb814800a2bf248005a03c8c40042080128f04c2c08030080016108002e306e5e1001408022e10daff88040082eafb0002888014080296f01b650820a022f3c047216ced80014080045d00e3908016080e4c7000ef48018022a340038039f64000608004cf005ed880040800f0b018690801852aca00006050e8c00f0080ad8100aaf4803c0881127000024801e07b6c0013a0603f400060802303001e40801c26764800260801625002a1c803a08041090004688002080020b0539e4807208012970120e08022069f24000c080003d03a2b4800829e024009a17064000440803bf50585e88078222928030608016f711cbcc81daa542c801ba081831100012c818e6c5cd801ce06861400280800071245c34802608014b12d74c08016,
  0x8088c01521afea0022008e2cd3000060807808001cd129e108162080172306f0b480720b080800080800335017228801c35d3000048080004f08000bf079d11003c08029c30083b880c608016b5003b9480180800b7b0eb23c8002080669b001d08805a1d6534003004eff4000a08011fb001cb0810404d138002423b0c000c40800515136db8811c0800f6b014b0081240fe358009e045a8400420237e8003a021ef401b0080351d000c3c84e80800f3100413c80227b00f000180800d55034aa0800e24e0ec00760ae948002610063c000c08a7d4d00008c800c08325630000748006419cb00034035868004a08125f50014d4804c01fa7c00a20b7c1801be08028d500286c800a321cd8009208088eb00725c81084b406c00ac0807c1900021c803c8a93b4008c080326f00e0ec80f0080300d026354839c082dc470002fc806a08013070014a0805c,
  0x8731c0046086ddc50000a8800cbbc740008413a688006e0801d2300169c81320812ab7000188800cd29ce00052085aa670000848006080454101e9f0800c32be78000c102f000012024fcc000c7ee364003808012b90401d4801084879c003c95f724015801b91c06ba4e4468000408774a90000308054403a2800a22f38d4000e08012af0059a8806a0801e2b012e1c804e0800b8d4f43e8802a03d02c004408079cf0002ec804654a890001a7a0da40078032f6c000a064338005408000970800125027751000608002cf00ecdc80442a689c000a1fa178000c0299d0000638b83c0014080069d027614803a0804739018408803e0800e2722496c802201aef8003c1316700074c3543800160a14fc00020800cb315c5f88022dbbd9c002a0801391001680800c29cfb8004e080005308000c52c07cd0084,
  0x362748002c0801475001b4080120803f3d03616c836408004bd01458c80a401e47c0060048d64001c0801aa70014ac809008006ad5c1dd4802a08037f30163e080620a2194003a0810a33001248802a98fc94001a2a4420000abaa344003809778e900001c8006080008908002b30bb67100708386b0000c0504a8006c0818c5b000a80806c9fe2c800c6080a10f00375c81467252f0004e081cc4f00007c80580800b4700bff4800c080036d02bbb480080804c0100dcb4801c08008a50c735c80f202e40000540808c0b0004a8801209d5bfd00001c8010058e9c00fc145bcc004a037928014804f818005a0800c6d00e70c801a48a2d001500801ab91b113081f82c22800312080df3300079c800608003f511d370803a077ab4001e0801bd9094260803c08004b104039880420815cf10002f48038080008903a7b480120efef00036081403500018480580800655067c148008,
  0x8011c3062cc48014081aac50003c4800408015b50059348018080a71500093c804e0802dc500232880840800685004230801e0800071021294802608011fb00b2e8803a031e24001e08000d30a87388060252378003c20010000500945a0004ebb091c0012080d15d001ae08016080e7f10003b480bc0803a8703b2f48016080014b013f508080addb300046080004303bd6c81ac080043f0046c4811e01ee70013a0800d4f0012f480c4080563f02a1ec82fc11336c000608016db04e550807808008830088c0809a0801cb701404c80b4080e969000114814063a00c00040801e4f01dd548020080064101f0b480460800029080021d7a08b1001e02c5440044063464003a080121d04de68803c03e3a00020080279b00b260804e080aa15000dac80ea01d5f0038208005ad16431c803e52bb5000c40819cc3000528804401b160001008002a115354080449e831800520805e570015fc802608334750001288058,
  0x4fb3c0003c08003a90140288054d95d20003c0800b2914a37880140801f7b028a80812008102f50001c08198081c8a7000410800a2969040012080103d0111188042081a2db0002c480540806689006ccc80360802c810093c08008080035508a6b0800a25ce0c002008005db005a2c801c045c54001810e45c00420d359000724adb1c006e0800d5572fa7084901ea0b001fa080035b03821c807c08003ad011b148012080018d02d000800c0b73a80050081636100026880060d0564000408001191a9cac804e0810f5b004d588008080a7fb00080880280800d2b003618808612c4dc000c1aae0c00d20983abb000010801e38d374002208010e7034230807224ed6c01160807039000aa080040803199001998815e0a0d44002e0808d0b0021c080300800d691cf9e080ce0801813059e5482b6082fc710000a88464691070001e4b9afc00061e4fa8001e447544004c,
  0x2a51e400120802a4f000b40803c035c2800aa041f3c00a231d2d00028370620000c086ae79000198801808024cd00c768802c0800dd5001dc080b20800779085944803c08011e7016a9480300830515000114800c080014b27f9fc801e080049d2f5ad0801808b800005408272990007c880d208003a900507c801815407400aa081e90002a0a27f4005e071be00050080013d0e3c8084420fe9dc006808004250ebbdc8174080094f7ac564821004f5bc001c0805ae50084e480500800f47004754803c0818e590003d48070080051100c3e4802a0259200036080082108339480660c7c6800180803b2d01210880080800a670150f88012030bec00340b0dfc00240800bdd015834806e7e1528017408013450011308016080014b025ac48012b64540005008016eb0a5fa085b29d098401320ee7a80004a181d00018043c200012d1c1e4001e,
  0x80334101094480985df97c0028064ac4005a080063d0238388026080222509f83c800c15e1dc00100800dd503b75480080aa18c00d231b920006a53b0140018050f1c039801984401ae085950003e7aa01c00520802665055b3080429b68a400680803f65005e94801c025b0c002c02677401bc0e594c0130081196b0000cc801a08009a9030dc080220800d8d06d014804808001330118bc807e052350000e084d137000044803c08104f900394c808208004b1014178807e08000b501890c800c01f7c4004408047cb000c4480640e1ec4002c09913400b2083b2150005b880f283713c00ea0883aa7000080853458bf8800d20802bcd021c6480362b7d580064080013905d3c0800608026d5000a148084080015b05747480020819c39000638802203b724004803168c007201bcf0006e338bf400461c9ae80012,
  0xa707b4000840656400f0080089f0031c48012080dc0d003380800c080655300ea88806602e634006a06ca6800142967a000f60800b9b243764802e3777d8036e0bf00c002808001af080032b0226bd06720ad7a800068e548c0054080092b253c8c800c511a1c004a104738002412a8e0001601bb64002607b3680034028a40003e02c96c00100dac64002003f65c00060802e37000628800a080061728d244801a0801b590016f0800a08714130000248068050a2c000608004a9005720802208007bb00705c80ae68dc0002ba08201a90002bc808207de38000e8b7e0401907855a4004a0801a6b029ea881c2085623100028c82be042ab8001603aa1c00021cf628003c646430000408238a90002b8809c080460900c150801a1638d40070065d6c00620a6108000a080a54300102c800c,
  0x16db2c00020d5d580046803124002008005fb00c26c803c032714007c08142c9000bdc823c482bb401ce0802fcf0005d8829a08016db000c04804c325dc400260803db502f7d08016b51fac0014989d34000646e790003c080136d0072888034028890000808001072d7940802206a8b400923d8e98001e0800355019334801608004b100fd50806659e83c0024080035b10f194802a080064100712880300801223000f78810808ea28001e066f5400560987b0000c085d86b0001a880a208106750002d48120382d74002a088c7a90000408028080260b0dac10801e6f6ec40012080007108001e711f791029a08055850005348192080020b8ffa4882280803daf014f88808a08057af000474802c19c5dc00460800067080017b3f7fb1001a08009eb03500c80720346b8001c08001df05a72080c808001f700f2b0807e0810d0f0003dc800408a92400060801b3b0009008036,
  0x8003d7018d74802a0800137486e40801a0e360c002208001cf0180a8812808028d50d1b78803608abd5d0000a480425d7ac800fa08000f102a15c8422092a35d000010800c081e9800960929f29000014803608000bf0c2e6080040800d8d04d3b88066024414001408000e9016db480ac08000fb0800175013aad017a0801ab1002aa88084080006511c73080140302f80016095ffc100000c801461aaf400302eb1dc004e758bb80016080102103da1c803808144c1001f1c8024080d1690022048060080358f07894c807c08001672f850c821c0815940014080038f08003d7011c6d001802f62c005a133498014a023e34010008002ab0aebc481520804a8f0257c08154081ca510001c880441a4230000a0800c2f004e0c800e080022d00f2e080420800ec3002e5480220800757001f08804a0e7ea40028142a64004a8b80e000d008003d72ee0008116080008908001851596d500228be990003e1777fc004c,
  0xa28ac004e3d5120004e0801d3f079eb480620800265034b80807008001eb6cbe20800c87415800483a18980006080238f0023dc80660923a000065adb3c003804ca9c01960800de5099c78800808839d10000888072a798640016080254b078d38803608024df00200480180804c070006e4801e080022d08006ad00a9810048080dfb70004508024080091da4c92880620800d01071e2480660c3c08006408028df02d690818829d640024608052c900b74c806aafa82000662e3a9401dc0fdc0c0112900a9800261859d4003c14f83400340803fd3000ad480060800133047a008018d9e2d0007a08208850001fc80220818167000d08801ac77c24002808001b700d1ac806012276c005426ea4c004a080089f031388802e080446f00332480060802a970683d0801408047bf008f98802a080163902912c80b20800b1134a0d080968055fc00140800b230860248034,
  0x44844002a8e80f00002080206507477c8028080050b0113f48020684c04003a15c258003c16f9b0022201dd24004a04a018041a21d74400122000005bbcd00803a45cf84006e33007002f40e92a800783b2da8002e3b4a5c000e080431f0005e0803a1d8164001e0aa97000260808a230012d4800c080ebfd0037ac800c07c3340064082aa910004448006080036d1eb2208012080421f003e4c809c07107c004a21fb9000ac08043a9001338810424d1f0000a080049d00477c8018080061101aa9c80ae665f10000eccfafc00280805f65000f24803004aed4002a0e2c5000e408001e700b838800c08abd000440801a1714237880a20ceaac002a03bcf0034214ab5c00a6080001d474a80817c0bd9b80312080062f363f4480a00b610c00025d2120003c1af1880016,
  0x112a44017e080fdc90020d080200802c570009708046020fac00604a0544007e08097b1001de8801a080bdd1000dac8012082d65b0000b080180612e0010603a4c400260d81d8005208072670032ac807e0804417036a38803e08000fb00ea448010024264013829c124047608006fd0021d0806c193e08000408025310015f08018080d9a9005ee080327745e40010080955700018c802c626e6c016004428c006e08087a1007d7881900800b8d004c68802c08003e50049f08036080035b01166c802e2060580018080659300a8d8800c08005fb3f98a08018503fd001220252340060080044509784c80822eba080008080090702dd2880820695ac01fa0d95e004f20539bc0004172254001e1f10880012080413f000c9c803c08018f50454a480a80805efd000384800e080952700f170803c0808e01000508800408048b902439080684e1be0002e,
  0x80123100d1c4800277431000125c5a44001e080080f01fbd0805a08005d5010f5480be080348b00f000804e4181f400420801efd000ba0802c06b948001e0daa2c002a08007570399b880300855b550001588010079c68000e6535f401300801ba7002fdc800803d874002808016f706d77c817a080aee3001ea8805c0808ac7000eb084bc4bacd8005a3c4da400120415a0005a080019101a64480340808c0b0015e48104081b635000c7480c00812bad001fe480041384ec0002214fd00004087f9fd0000488012b282c4003860676c0004084a6ef0002c48012add108000e080107300740c80a60807e470030c080320939597000014800421c6b4009c09a77c002c094865d00001c854403f6840030d9586400ae080cdf1003d8080260806e8900a444806a04d5200014080010d5e7f48807e37fea4002e08008c3a997a0800e080289f000ca480cc,
  0x10547c001eabb1800010368520003803e7b0000c6a16a80012083ad99000154802a192860001c99b3580170127d7802285c29e800be080928d000384815808029f3013bc48042080219504319880e802ef080096080100f0010bc802626a2000016081b08b0001ec804e03f138003c11454000f813a230027008003350800623007391006c5243d800340802773013d1080120800cf77133c4801808095390014c4801e772920001a306f74000c2653840082047f1002301590d002760804e9b00b29c80c6110ff80064080069d004fb08068088e6f9000020804c0801f390c5f58804406e240007c081f50100028880124638cc000c0f1a4c01460805293000580801604fc2c000e080690d016138803628ed9c0082042528002cbf0ab00100080085f0024f08158038fc001aeacf9ec0468,
  0xe45c0001eca761400220800029080024113794100263897f401660800083028a2880183e3748001a09c4339000014809a1865d0000e080032900697c81900800b030b2e54808601f26800e4080844100988080700800a1362e860829c08017090a23c881060845c7f0004d480a843f83c001e08ead000182d20a000362e140c002008fdebb000014803408000bf08000d33a3c8d00841939a4017a49b3f00044020ff800520814ee500024c801a038cf000249bf1e8007e06d31c00040804d2f02cf048032080258d000b808030080328d01322080120801b7f023834808208045c70007f8801e0800137080017f0576fd0008080028d080040900691d0006195560004e0797b4004ca624d402122348c80036080013d01830481ae0802b970b448082d00803bc30071a08002080a7b90004e4802e0800107080010d01158100143055e8001e0805c0900841c800a08000ad0344b8801808024a1000768800e,
  0x19d48002a0801d3900bbc48012022a6000340800527039888803c080327700084080480801b650019b080a8080094939a3e080445fa0280472797424045808012fd02060c8012310ea000161fab44000c096aa400aa030398001e080493700073c80a60800029080003b07200100aa0d6514003c080078d922f1c80220800445746190800202fda4001860344c00100a4ba5900000c802408001b7068ed4801208007bb00459080e008d4399000070801c0800c5b0016f880180868680024d36bc0000e080e3230003a481ae080e13500073880180819cff000558803e08121b1004394819803bd34005e0800971005fd084f20800d550a63bc8036036de00030080015d0800175061801002c080003d050a388046080be8d0002c480080b85817000004801c72a8e4000e380948002e080010f08001f300e1b500e40800443034c44803601f998003008001df07a8c8807208199bb0002dc800e081016b000a588084,
  0x8616d30001b4801e04ce4000580801807144e7080684d09c0004e080a2310016cc81500814dc06d00816711000894805a08008e1001cb080060801e89000edc80020218e0005a0800e7500a3ac80b80800f1704790480440800d2b01496c807008068630002c4801808006d900381c800c080015d06651c809e7d10d000180a8ce00028082b8970000908006099c8b500000c801e0801b831a79d8807a08afe6b00008c80b40198ac00480196fc002a0801877150e3880180803c89000ae882c2540b4c0072080018d0903f080020811255001b94805808024f7031dc4804a08251590002d8814201aa3c04a6080020b1140c8805a08016d90136248024080bafd00071c800a080c385000ac8805008000ad3f2bb8800403aaa00012154dc400260804c55003110803a57111c004a08017b90ba8a8808808017d5111678803213a4c4006a0800593025e608044080127d00852880480868093000038809c08002ef005050803c,
  0x802d9d08fb74804403c64405101ccc7c02f4374eac001c08001250b3ba4803608027770676e0802a08010f100735c8050080018d08a53c800a080010f0800199099a09003c644160000e080259700098c802e08071cb0007988012117dec00b40808f65003864800625b7b000020803fdd00049c807002300400500800175036634806606fec0006a0800bb701af7c801466fcec001c144f6c005c0800c2f70e16c803a08002b309b6a0800c08039250024188026080da5100025480821ca838003c5e1d0000600830ddf0000c081e8961af00064d23c4800426fda1c007e08046e5000408825872973803bc0802033004600800a0a5bf4001e1fc110000c0802ff5029898805a0801f97021d4480083733040004080002507794c801a22e868007602ea64003808031ed00136c801c03ac2c006c04bc6c0062022c480006080006b080033707daed0030,
  0x8e0164010a039fe004421e6f3c018c082310d0001a480e61608c80078425248000a5d7d340072103410001414b358006c01f790000c077d9800060802f7d0029a4800c0801b8308b30c802408c90c002a08002590dbad880460801931000a148020237dac00e20802c57063048801a32a25c003a0834d3300060080ba0908aa300002480060807d3300198080740e60c8006602ea5c00becc3630006e026fbc05ee080003520e798813e10252c018c026b7c0078080777100fc4c802e080094f02ccb880080198880016080142f00e4848014046424001609f888002a08143c30001bc8038840b5c003a080090712ce7080140801bf70051f880280dd4d8001809b628002a0a905c0006088428002a2743d40060080006752e30c809c4dfa84001a115648000460c9600006,
  0x1b833400140a79cc00121a483800040801c2b09e13080f80e8300005808006a15112908042031f1400540f2b8c002a0f1ef0007208009a953421c8036032e8000846ad178000e0c36e0b00000480044faa54003c08175a30007d480020a8958001c021ba000b6155a7c004608007ed00985882a608005810051fc80ec08eeac042408b55400ec0804d5902605c803c085f4df00008c80280e33640044185414007208011d72506108028074ee00020082a0d30000e0803a080014b00bcdc8026021520003c0800fe901169880120854b510002fc80160800277009a3880180800fa101c248801e080134300a6bc80c20804c0101e608804c02ff10006e01eeb4000a087924100006080120800ef900116480060c2130002a2109e400c201c6e80024080049d00b3b0805a02cca4001e080176309b320800a0d203c006c,
  0x80016700dbfc809657cf780006080206501e33c80060801dd7002790800656f004008a0b3910000621b6940012080a355001e608012080b65f0004ec800208007c312107880be0800b991219a4801ecaac40015e082754500025c803c0bf5dc0160080036d014844856c08025010185848034093eac700000c805672b3200028061170000e080033d0224a48036080c7e10055188022080dda10001ec804208002770555c0802c01cd78001c08074a7000870813e082b90f000054806e144c98000c08001f308003df00e741008225371c002008064f10002fc8024083f9af0000bc802e0ec0e8001e0805cd700144c802608002230527f0800ac441240002a1ac38004c08053ab0079e0807808002570177f0806862866000be085f9110001bc80140a6cc4027675911003a8080004923b1808190080003d1220a0800808508f100011080060770a40064080009d08000d302a0b5006e02d7a0002e,
  0x80565d0099a485c4081652900034481aa46b16000421b90a400360810e1f000650800a08002d7470f348012056c28005a032f4c00120805a290014a0803693230400d2080037309e2b0805a184adc000608ceb00066080033d044bd480140804cf3000b14801c1296fc000e08028070369b88028081e3a9000228808c100003b5223e0800a0802231009d14800808ae9c000a56f808005a0800b9b5e89fc80500802e2d0014cc806a080050b0b4c00800c328db800bc0805a1f00c7d0800a080023b06eb748018075aec000c0800049080009d1e2875003008414a9000204803e080055d00c398801e08004ff003704801c4a5e24008a080002b0537f08134085e87300006880f008006550964488504080202d1652e080d808008330151908048b76e20002802193000020a0cac005a72ad98006a0828c7f00006c80420801a2f00d740801a080766f00125c8016080035b08003a100e761005c08e0b25000038803a,
  0x7d8dc4004401c6b4045c0c670c004602a150002a0800b2901467c80121b7bd80054069b7002e4080247d001dc8802a080061f7474c4801213b670002a25cc64002e08006ad0f14a0800811905000e217c40c0036871b600024080107b07d68880060800b11002a6c8002080393d0587a88012080653f011c7480540b339c000639d4b0001608fc32f000024801e02c0b8001e08001b103c1148042080bf330062b8803e03ce24001c0801b050424bc802c,
]

theorem S0 : RSFrame.seg 52065467000000 52065467997730 0x410400000110500114104114101105415550015551104104144100154105051044104001504044100045550005440444010155104104004050511500145400010104105015054110511005500550145504100455004105145401004110044441504510000110144005455100100101104054554115001401050514141150404500104115410104015000105154500054144005145104010545155051150451545144554554514154555555455554555554555514555454515544545545555514515515554105554455115555554555515554415511555555154555554515555504555545515454515555555514504515514554515555515414515515454554545551515554115555544504515114515554544555515555555554555555555555555555555555555555555545555555545555555555145555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065466991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52065467000000 52065468000000 52065467997730 0x410400000110500114104114101105415550015551104104144100154105051044104001504044100045550005440444010155104104004050511500145400010104105015054110511005500550145504100455004105145401004110044441504510000110144005455100100101104054554115001401050514141150404500104115410104015000105154500054144005145104010545155051150451545144554554514154555555455554555554555514555454515544545545555514515515554105554455115555554555515554415511555555154555554515555504555545515454515555555514504515514554515555515414515515454554545551515554115555544504515114515554544555515555555554555555555555555555555555555555555545555555545555555555145555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065467 * 1000000 ≤ n → n < 52065468 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065467000000 52065466991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065467 <= b) (hhi : b < 52065468) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065467 52065468 RSData.cov b hb hlo hhi
