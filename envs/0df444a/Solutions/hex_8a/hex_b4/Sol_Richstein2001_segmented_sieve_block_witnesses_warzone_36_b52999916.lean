-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999916
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:00.276139+00:00
-- url     : https://prove2.me/submissions/0002e0ed-6a21-4186-bcba-d5ec9d058c86

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999916. Every even n in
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
  0x800251007e48802a27648c0038092378d000014801e0803fe9000b6880465e958400f2080047f67ea28808a08000ad18c2d483060e0318019e080143b067604802802241c003c08001850330b4801e080201d0bae5880320ce1e3d000004828e7031c800300cd4d8005222c53c010e08019b500718880c65b1ea40018080c3c7002a9c802402063400fc35e0a4002a087e1070001388032080211300326c802e0800ceb045768806808ed68029a0a3cdc0046080007108002570242e9002a08026d501776c804408107f900053c8034035364001275e4000002081a77d00100c804c08059f3001f4480240a4831100000c802c281c2c004608168d1002298805063bf0800d208058a900155c803c0520040018123de400460834c0001e5aff6c0008080015d00edbc80281918740026030c58001830eb2800d00802e19071d188168080428300124895a0,
  0x80881f0002d0802c080e1590025d880120c4abc00100801223001a64810e0344880176b57ac4011e0801c33009bd0802a837da4006808bd1401320547b800520800029080002b0bff9500202e95ac007e01f108007808011d101f4c8805221e7b40078080039744dabc802407a52c002a03955800bc08a4f00144080151f0181e8822608021b50141b48020369e2c00183b174c002e02bb9000d282cd7c00a402717c03f4080be8d003cb48018080153d00654c80120b39b80038042f38000408296d10000908026158164001887d7ec00220803f0d04e8d080660801d7d09575480e6080076d004538802808008ad019ed880146bd0a00012080636700034c829a0801b73000d5881960801237001be4803077c7e4000659a030002c080025704649880100464b80024084ee050002d0801203147c005404ef9c0096,
  0x206b2800480800b7b00fc5881de08011d128ba7483c2080115f01ca48837e080098f002804803691e5900004080035f0946f8803e73e92c000a080060d007d8880180800b89003b58800e0801e1300d5a48058080232907be948018392f7c0012167fb8006237f99c000a2e9d70003e0803acd01e40c804608314690004088038046088004008019a9000e58803c0800d87004200801e08007d305d3e4805008091c100147480ba07d470002208000a70305f48012080001136274881c4037340012ca8c6f802ee6dd12c0088080071f0848048036914c10010e0822997000084802408ae34012603ea60006603dbfc0030402e0400b00800065080011515b5ad002a0800b5106a180805e07d754004208000650d5fc08044080022305bd9880a208004a300e164803c08033d300aa8c8016231c9001700801115017ed081480395a0010a0b452c00f40872ab7000084802a,
  0x10ad8001ce423f4400102ef6440012caad60012ea9e6740016027108013245ed9c002c3467bc0058b72154001e0800239080029303453100fe08002ef0530a4809a06cb40000c080112d006d38805c08023dd057190801e02ceb4003a0800043080004903b4c100263889dc0006080eae5000478814e0a37ac01040800aab07dfec810003daac001872a6a400240801ad506ac14804e08016e52c8830800208012bf2845948006080045502eae08070857940025a03278c03be08002413b913080d80293a0007e04d13c001e080013701efd8800e08030a900b81c800403a1ac00920806443000520809602b54400040352bc000208002e3359b1880a80741b8006c080079d032500810808000e308001990e9a51002ea0d5d4000c08009a95b5bc480120800f7f005e38806c12948000484f3350000204034c003a021c780008,
  0x33e91c002a0800a5700321080241384680174029a60000c08007eb27f37880bc0692500184080a9bb002f58809e14eebc00be0882b37000030803e40219400160802717002ec88026080164f0024f48004031d64003c080003b08000ef03cb9500b44721ac005a080019157a500800e03455c003402394c006e080029538ac2080580808ddf003e10801a6f8a340028080d2a7000114802408d857100003c804a0800305883bb08382083c1510000848110080071f01528c80e2080075102fb98803e08226b100013c806408000491f57a4810a08002cf04d69081603e6d9000082be280004808010c103ee9080a0029e50002c396b18021a08010bb00f174801403caac001608000b3036ff080780800335004b6080240800061277d88802c080013708003e5011ec1001c080031d8ceba88026081c09100017c8028b36b2c003009cf6c00f20805093001e288124c18f60016a62acac00c6,
  0x41f1000006185cf4002a0813405000120806e080038f016714803c72152c006c0333c4005803cdec002a01fb30000c15f7c800600e9808002a025d640066b0f628007808000b508003d703ffd90060452cb80018c6ad880012080166903d64480080800a7b0130f4805a0801ead1901308010320fd000300801c4f000ab0810a0800fa100ed34806a6a9db800e415948003980800f7f018910815c547ec8006408024cd00e1f0802a0851f490002dc80b6088fdd90000b080e208008290077c480aa02bef8001c0c4140007ea6b9e40008081f373000acc8012080483102a8508048080035f00520080581de2f0009e0808f9f001e1c806a1518c0003687dd4c0002b99c90002a0e3e0c002a202fb8004008029750020b880380800167080020b0137f9015cbe558002b0083f0c10001e080201635e000580800049080009d5b76110066,
  0x88797000aa08005c90985b4814a080892d001e988012083b7af0001dc80ac2321c40180214884011c07aa4c0012086ea290000508048130700001c09efe80096cbb95c00440e12ec003408013812b44548026080026506f320802224474c005a0801b4f0645a8802a0809ba70005f480060800d3d00142880541ce420002c087fd93000058806a0a3585500000c8042080100306fdb0840e07797c00c2c039d000a82bfac00012080ede3000394800cd243e4000a100018d080610806c1d98c8009c01fda00038041b90002808000490aabe0803e0808207001d8c8010080103d3282cc802c9a3264009402817c000c0800107080020b0c2905007408401e3000094803608001c106bf78802a095493100001c8114080004714970481fcac30a4009c08044a500053481d007ab040048678eb400cc080004f0fdb0482d008036110161248054142ba4002e,
  0x80052703149880040a8780004e080c98f001e24801e08106c90001f880060801b59000ef480060802bfd01adf080140e87c8003604543c002e04356000300800313162cc0800c0808587000e2880960fd77c01f8411dd400180800bc313835480020429b8003a592c44000808066e300071c806c0c9d940034080044303bb8c80084aaa0c0006080103d075998802808cbf8000e080358f0033348006080004913d480801e10b40c012c03fcc401a40800653d72b448504080013701f73c805eb663a000620f86ec00700802753009bf4800208002090200488022080556f00ab6c80326edef0002808002a50c78c0800208aebc0082080c179009fd8806c080028d00c7e080380819171001eb08010150bd0003c080006708000ef04837900fec437bc00060525d00136080044f11943c813a17149000300803ff10281308046081d2970001bc807e080467b0004f8809c,
  0x80005308000bf09eef900440800c2f021b20800427b508002a754d64001e083d9b50001c8804e20d09c011660ec800016080112714688c808c08104bf0004f4800a0884edd0000a8801a05a02c00640804bcb03d2248060080006708223c80a8081c52900008481e808002a508003c700e615003008022630010c48028065fc4007ea1ac6000727328ac002a0800565027a38810e7bad04012e080025739d810826e08115450003b48116085d497000178802a05335c00a03eace400148bd9bc004208138010001b8804008007e1006498804a032fbc000a05268000d20800d7922bd74801408004fd00ae44804608c603b000018808408001b713cc2080146741e802d00800137312dd880049084f0009060e2b00006080f04001e1463e800081ed7d800820428f4001a08022250b19208064080035b00b5f88638020a5800ca366f0c001a08010f3000fe0800c,
  0x6e860c0024080013d044d348012080075530aa38800c0800fd300c1d0802808006530047a0802c0804be3000ab880221469040042080036d051c00809c08010c9027b5881e80805f3b0047d8805828000054b5988867a0805f3500914c80f4080469d0044dc806c7fe5f400141a8a9c00120801609024c8880160800cf7008d548018215634006e192430009c084c8250001188022080ffef00516c801a080062f8d5720801c0800f3100fc48803602f61c00480800fb31e6024805479a64c004223d900005608b8bcb00001480720ef05000b802fa00004a2f82f4000aa4d138004208011fb002fac800e14ff980042082df2500020c804c0802b3d046d1c806c08040db00063c802a100002f8beb70823608043cf02e4b484ce79e208013e0c35d4004203d228003aa3db8c0006080011b17458880600345d800261bb7a4002808b854000208080d70004788010,
  0x800a130331e080c80874bf7000070802208017f311e1c480380824f0700027480240804e95002a1c800408152ff0000e4805605abe0005808003a1333630804808000e5080016f01bc61010e687b9400504a38dc00be08041330136c88044188fe0004202921c0046080b11f0016508018297ba0007a09b58f700001480302c771c003608008ad0c7ca08010341a00006ea040fc061208016f7000d0081560800679149bfc802804e66c003c41ca84003654dce0007865b6500042080010764281c805408002ef29d624807808007db090edc802aac92c00018069f9000084f4680000c26aba8002e02b8cc006803b6540004080127d00110480a4080fe75004b34804671f22000300801ebb02ee008018080080f00f030803c080883d00022880440800aed00895080580802e570005a0802a153144003e080164f030730802208008e900b3f4801e080122b007050806e,
  0x800137080016101dd01004e0852c7f00035480780801ca30012b480120656d0001e0800611608844824808005b30119d4835a0cf0b000060804159001bd48022392e800078084342f0005708084314268002c080063d0e6770800c08007450040d88018080009d08004b10273990004080c371003d20800c7295e8001201c6bc005c080020b0b6594810e086cdeb000050833608011050a1e1c80b479f8140028039eac00080455740040080802300db6c801202bab80062080550d0070e4809405b53c001e9a6a70003e08055070153c48070c53c040048083d33900015c803008fe665000024804408062d7002b0c800a033b5800c00800e71008a1880f207b1640022085ef210000c0802a0800ed119dfac8012025068002408003df019680802c03d418007801f0a8003c10f0c0003c080024b35bac8812c0d2f10015a0801ddb01026c826a211518002608010850155cc805e,
  0x81b6c7000090819a0c0394039a08005290277f881aa16ed7400180800301026a9c803216baa000460800cb3025aac809e164858001c307320000e080b3a50018d480220800065023580807a83228c001e083d313000190801c0800a93328ba8803808282130000f88036286c040016080003b080009506b67100bc104fa8000c08024c5001180801c08001df00c58880060804f3f00aa0480180800be900e1e480600800e9500135c80e60dcd8000221ac5bc002c080c5ef00091480ee08000e92ab868808c080011b1137d0855e0bd7dc004008000470c1c4481e6080da050001388014188240001c08005c9002a48801e0a58f400140345dc002a0801d9900b5d08030080020b00df108012783a340028022f7400120285480096131034000e08100c1005630812a03959400505b48840004055644009205933000660801c4b0014e4802a08001f73718908028,
  0x80246b0020d48066d077a000100800047283d40803c080164f01b1988054080188513abe08008080025100d450805808000890800469030661003620bbcc0032060350002405fe88000408a7b2b0000c0801e0285fc000e08038210133d8804c5493f000440813843001558802e42a0ec000c1a17ec002c08000d381e79480ea60513803249245e0045c01bba800040802e01085e6080080814f3b001630804008000a71098f080140804ffd001d6880220a25f4003608599b90000a880420a3d6a900000c801e032808004a08c698300002c802a0803be1001690807e021b240064080e61100021c803005532c008408a2bef0000b4800e08002c5006da880b2082ecbd0000cc80060801aab02a0788002080161b0e85bc80586f8c94002a080152905b1d0802a9dad5400203d1344005804ac3400260800a9f002bc0803a02363400960803e11005b2080c20215cc0136,
  0x800ffd00911481160800cfb00fc10805244e65c002a0e2b18000208074e700087481204d575c001e0802f4b0678e8802e0801a1100165c805c0802ec1000ab481120801145093b4081dc080276b003f98802812e418001201bda4000e5e8158000a066804000c0808af50010bc801408003a108006550077b500a07bd4ac017034726404480721d40014080467f0030ec81b408060e90097ec800e080062301e098800608502870000f48036032a700016080061fa099d4802c080011b08002ab00dbbd00220803bff037b78803c05f7f0000e0800071130da4800a0800095086ca080bc04f628001ec23c9c020801d7cc000e828b00001c4e0528003c08023c90009f080381f8020003c08110690016b880a02230c803900245b803c20800eb100b654806608365f300005880182a9b180052774174002c56d34c00180804a57000e6c801008006171d307c8008,
  0xb6f78007c7c63b00048019f20003001f080001e0800cf71e1d048024080370100044480360801af30f76b0825a080a5c1000f7482a40547a4000c08004cf1c461c802651f13000f008024d90023f0802808007edd9080080260827f31000574800c02407c0040cf9ec4001a02b0e80016080201b00723c80081bd9c400300806ff500c9dc82fa7c39b8002a080f1af00025c806a0802419029f708024080033d005e68805608016f91c8554803c0802c5700add480a047052c0008080025101ebfc8016368238002a0f081c009e2e0bf8001603732c004e0476d000a40800b930064d8809a0800f6703315c8020043094023e152c88005a080011b01956c80380803ee10003ac82e80cb30c0238080160f0458348020087b497000034807e0802db500c9688004080009708002a50a98f1000636d92c000c08006410cfdec800c50cd2400624d9a10003a,
  0x801c2700115480660a56e004900801d89005b80805a83a11400060800c2f0036c0801a849004005829c39400740804d2f002c8c81660800f6b00b4a8801a0800dc72cb3648028080025900732c80ba20b0b0009608000a307ad2480060afb18007a16b734000a08017f30045f0805c1c67d8006c0912a0008e28ad3c00f60802b4b004218800c08016af00ef4080080800065044110803605b5ec001202306000884536900048080dcdf000f00807a21b24c002e05f970022ab0975c00c608064db00cfd0826e0e340c00da08004430094c0803a1fbbdc003205f068001e0f10c4008e08000170feb5080e030851001021c61cc015008002410586048004080026b018d1480146ee8ec0016356670002c0800a3100621880460b76e4004a0834d650007d8801c080002b080021d059a61010e08036ad05cae4809808009e300b43480f6,
  0xc7a940005a08008dd007d948024071c64019e084560d00004880300800f7f004548804263aa64006094194c028e3c7068003e080e96900044c807c9ab444001a0a6360001c4a7e5800e00805897000f68800c08052ab000310800a0801aa710b29480b008002e3013f24800a021048008c08000ad4b947080a8025ca0008e0801df50014dc81580801a89000a4c80300e5d9c001e080127100468882280315f80024080378d007120804008000ad036ea0801e080180700a50c80c637c938000c1000011aaafc0807e9661440066021468000823ac5800760806e95001d64801e9bc340014a783684016e08000e308000e901b33100ba04932c00200ca8039000004807e10b4a0009c1db198003c0f6cd000043d7928007a08025cd000bcc801c20b77c004808188830000b48008029c44019c08039ef000c6c800201a9e000ba,
  0x8197e1000c0884a88cf5f8003808011a53e5f288078a79548001606b544003608000c708002f909ca21004e25d0c4003e0804fd900d418801e08024430006dc80100800dc7065e8c800808ce89d00001c80460802f4101d73080501c3d5000d602a2f40062080003b080024b35408103d82edb10005402bd9800700800e2f03220880180801c4509c258802c08120830020c0802e080015d729ef4800e02e3a800160635c4007a02a1a8000a29154c006e27257801de08005fb997cbc8018080051b095ebc804e01c1d003b4080b4130026e8807a6c1f1c001602d40800120b6604007a42229000300806c830005308082062184003808711670001c4804203edb8005e1513a40066080011504eb1080c8367220003030b3c001aa05234c00a608010c904c0e081a6127e7c00100801ead000dbc8068080036d00a33c804808073c1000bec800a,
  0x8000e977fa24800c080b041002e5c80d40fce8c003c08007d3042bec80220305d0001e08003ad00c30c80b408000a7080040f02c37d002ad4c268005008027ef000de88046081a25b00012c8044da5004000c080c55100080c80340815e9f0003cc803c08012af005b148020081f99f000374800a093cb5b00001880600800841033108812c08004b10099c08108ba9ab0027233665c002a089eb4b000038804c08022850008a081041bc3680082276c9c03c07db9bc008c6c9bcc000c03f23c006cbeee3c00340802033001194800c08000df19704c802608000c70800223058481001e08029030011bc80120871ca70000208010058800005a09d95c0038080176300fba4800a08007d30939188020133b28003a08001910bc0ac82b40800de547fbac80520801c27001638800e5759240054afa87c0070080016708002a100c4d500740a12fc00160801475000e7080620815119001cfc809a0800d4f12c3188038,
  0x441bc0070080025912e1848122b291c0001608001f300abe4809608025270023b880384d0c18009601c33400360801e6d004520811408097f7005c4880040800e210033308020080042d0108d0801c085ce8d00022880f608060ad00668480ae081430b000b1080a8080009508006a3023821007a3607ac001207b0e80072081d71f00022480c41dd8dc0158080a76f00c8ec807c0801a9301c974823608010a302e708809a0525cc02904dc8dc00408e9434002a2a22e000321ce40400280800c61002a6c800e08003c701403080400800509006c3080480803a27000780803c2f6c2800364341b4000e027280000c032a28000c090394b000010801e08272e3000cec8048080064d1ad044807c0800a6f02633480320343b801080e55680016080c383000aa4801e11949000a40800d3f128ea882647b8fe0009a061df400a44dc42c00d20802d4309f280839a,
  0x381aa4002009d8cf700001480580803c1100f4a481581a734c008a080032b337ed080820800107080017f0c579d00200e6e840006080038f0b34a080160800a990040ec800e0805c870019a880280dfb1800140801f9102f5a080940800f470067c8801a0802875006d348112080219501206080e601b5ec04f8217a8400180806ef9005984802e05641800180252a80002080091d05e27c802a600350006408024f706b808801e08fe5e1000024805c080187d0f320c80100538a401b00802fb30348848012080089b02d87080c21498f4001c0c339c0012049110004a4080a4003c32bd1400240803853007a4480fa08004c7887ef880960800359080045d00c15d003e0801a030d042080060423dc00220801ac90c3750831440d788012a080009d214fec8240a9cac40030022c1400564dd29800180807dbf0005488064088fb57000030800208000e90892ac80040805b67000c9c8050,
  0x1c79400320804d8d006c10800c0b6ab31000008812c4a1080007cc49248003205130400220257a0001e08051cb00384c8038080082700efcc80520802d6102fc1080c2081f5e3000364806008421e50004248016080048b01302080920805aef00748480240385dc04c008011ef02fea481ec080099b04f4f48026080cd9f0009b0806c3ba968001e288dc4002808000f103222c801a080058f002f18801e02555c00120bd0e8001601a574008602b0600016053d5400544df304006e06161000b208016f900170480440806b0f00922c80f408000e908000ef01da3d00e6080065b00967080400841f33000510802c082d6430002c88010081e63d00049880a4057a70001c2fa73800320e5a9c002a09f26005aa467e7401524f2e7800282db7480012080150b2b85348066080029300f4388062080599f000cc480520800071247d408002080615700079c804c,
  0x42a240002e08002410c5dfc800e041d88006424a380006604068c001202d7b0002a3dd1b4004a054488001208001f30177ec803008001370aa6cc82aa0801a7b019a70832a08619c01ce080006d0800359027de1002c02e7380088080002f086c5880320ede9c0054ae30d4000c082521d00076c801c087f555000114800208001df0f61a8800408094e1002250803c82c548004208001b108005290142bd011a2f78a00092080014b080074500f7c50018025a8c00421b9c68002410e4c0004e05569c0076081e8b9000528800e192ba400100b37cc003e080160f001480806a04b714001409a3ac006008001f700810480a802178404300801e6d052b2480ea65b2c0013812ec1001ce08026ad0016ec8014080050993424c801c080022d030e1c800808012b5004544800608107ef000b4880040814f5d0001508048206ca0003c0325c8002a,
  0x8ca640028317784005c42cd8400cad466a0018c074a1800860802c410006d4806a35eb4802f60801093001f948004080050b010e84803008104bd00198c80d21931100032080051b01b18480cc08011ab402aac8076672af80030856d5800b608121d9000e14802e1c866000ae0800c0b001ac480d2179be0008c09849800060d3ed40018080d12d00013480280838da700069c802408006f7002e8c8084910adc000c066624009c081315300036c80023fd5b80018026fc8004e08073bd00d244838a191b18009c0803c650484008300080008b7a1e00800a0800ae7003e7c805c0c90c81000004805a03ff80003c080352d02835880602fe1080076086991d00002480ae0aad000030058b60001230c354000c22950c0054080060d0044f480304dc2ec0030080141b012ad4804e5149e000243e8e48002c,
  0x802f4b0910b4801ccfe3340024703194003001cc44003249a068001208044a100a03c803028787c002808000610320ac803e080031d08003fb014489001c176370003c080002f0a8738800208002b32e8b14802a0726e0002a6a70cc0018080082145f07c807008007cf855d2c801208011e7007ba8801a02a86c005a08012bf000e50801801cb4000b408aa6e3000038800a080391d0371c4802c20d64c003a1ec648003e08007cd0618ec801208000b50656f880ee15d2e405f6100001f897e90801008000c7080074f021b1100320837e8b0000648102080025f0078e8807808009a30162f88226c19a0400420212880008228a88001c0800013255300803c08033cb02df788002080262700184480240805989000d0480220801085000e588060037ff8000c01e9600048080092f02c550801406f7b800460291b4002096aa5400a003e304002608032e9000e90808a,
  0x12d20c004408072f500056c8036ce83f0002a08054d10039a480280496bc00cc02b5b40146080007f04fc58801808009f53515f8802a0202c4001807f4fc00105837ac000e0801cf301f558806008110d700093880acd51800003e0463dc00e2080388f02904080660ab7ac700000c83aa08000c708000df2946e1008e09661f500000c808a0780f000cc081d813000108801404fcd0006001b670000c0800185080033d0450090042517b6400780800ddb0021ec8268080224f000bac814448f054003c08066d10078fc800608004b1003cd8802c29c4b000060bb69c00ae080631d0031e8800c080057723cb70807208002e790191c802805fd540006d89a50003c08001254c61e88032080491f00044c805a0804fbb0019a0804e2385f4001683c4a8000c0426000026080927d00bf5480842932e404d83b52fc03d20802e9d0026e8804e0805f470016ec8020,
  0x6cd70c000c3018ac002a069b60003a040314003209d3e8003c2c41f0002e0806f83012c0c805608003010530a88022080142f00d4c48024025a4c008a01d6b800c6b93a8401c48c29fc02440801d41005ea4810a0804c790004b8809c381c400040080017bd8a440802a0445d4004405d7f4000636dec8006416be700032080f8b300077c80780fa714031c0801d21014a3c803e080004908004cd071f790006a619b40024080c9970003a4800a0e93a000240801c4b0044e8803608026ef01f0d4802c0682c4004601a5f8003c75057000180803bc30017a0826a0815ba50005dc815c08003fd040944800e0800161027478801008071d100be98817c082112b00026081c6080024b08006a1009835001435a88c000c4ff64c0006d93d48002a08000a308003590286c500a21ce770000a4a535c00300800185132b348336080058f0efa908006,
  0x117c3c005c0f428c003c0333440030080568f00b26c800a326a6000a80801e4f0c729080080803e1d01084080480804ed1004790804602cd6c00f20801885195d4081500cf460003411bae8006e0810edd0002bc80580dbf5406aa080486b0029988010080013d0511f8800811a778000c0821295000eb080180817f5f0007608040080a5c10085e08048080007f0386d08012080637100f24c8024080052f0e8be480ba0814ac10000f08048313f200042088f10d00006c800c08020ed000b7c80027d50c000640803c5b00a4588026125a34005e0224100038080010d010900808405cab8013808020c501689880300800f670043d8803cd705300058080018d08001910fb4010186628fa4056c0804a870006d481f80809883000b1480280890c8500009c808c080071f4742148046080393d014b088060345b5800202fb1d8000408002bd163a7080423a479c00140348dc003c,
  0x1eb2ac0036082d9850001e8803c0800815549d1080360810f0d0002fc804008030b9008f1c800c330bf4004217f4a8002a0801db7000984802a0801ba700150080c80802ccf0095f080220478a400c8034a840028088dd1900006c801e080009501c23080e0b5a65003d20801675006694821c08000b51fbe5481b608006d300ee588034117420004a080f6dd0016ac8004372ad40006080015d0110e880180802a6500d788802a08000c508003470620ad0096080b1a900499880b408000c10a55a080200800c9d002ae0800a0261cc00320862ba30001d880700800623032b3880148146a000240b22c8003608006a317392480280e6c6400720800959008568802408031b10017d0804a080012505ef1c8340080c6b9000ce4823c080013d06943480de05934801ea08004c7065dfc801e0803c4303d188818e0329bc001205840800585559a80006163d7c00120801127013908803c0802b69006000801e,
  0xbda698010a01d3e4005e0fe7d802d608004c107461c8198080b0ed0001bc800e08288c10002b080160800c2f4b57548056080061fca1c78807c047160005008000c713a1808040080024101b900804a23f78c004292a458007c671af0003e0c58d3b00000480060800469080d688090080abc1001a7880040878c910000c0800e2430f4000c093a3c00120223280066080df990076f483600800e2f5dc25c817219f78800060801d53013bcc803008002f901784480020800f251e67a88030022ac8001607b21c0044080021d00c68c802e0af2d800200807b0101a10880220800c9d018744801e0803f37007e4880680ea15804920800c8902e38480a208008e90055a08016bd10bc00489fafd4006e080041b00b408801015aba8004e0800b8d00c57c80f00800fa109320481320a5cd800ba1d031c0068cee7ec004054ba0c002a08006bb005550806e,
  0x5172000080ab550001608002f90576848018201edc000e08004eb003808802409055bf000010801c08001a500d0c8803c080001708000296e7721000c089fe9b00001880320c6bfeb0000048006b359e800b80803cf10083e88012083cf4000608001d3080028701276900b60803577072164801c08272c5000b6480060800b652ebd98801a0802665022484802804617c000808009c70085dc80060b5eb7300000880a608004254988c480cc0ad46db00000c80f65afbb800f208492e500012482860da6e801bc083be490003f0817a080004708001330784750002060148000a62d81c005c188f8400580801df5000a748002030d8800b4029e700042113a64000c0259fc009c0819bdd0011b480547def54001208000470800083104411004e08003f105525c80641304f4000c08b37b50000b480360807c37000d3880267d318c004e0d1420009a0800d01001a4c8104949f4c00880801e8f051b1c828e,
  0x8036e3000f4c8016080050b2c30d0800e14311c005e085f21b0002b88018069408001a0803551022b4c807c18e61c0056a777f0006023a01000fa08000b54af19c8074080a1a50061e4807c0811bd50000cc802408001254b94d4800e0bd728034e2af65c00584d1d5c004297a7d80006080c1e7000654812e92ed0002ec08001af23f4d880548a1c80003206ddcc002e3d98c000080800139080055d025791004c044da8003810000c1055118800a2423f4000808000a706ad8c800c0453bc00840800d4f04714c803c080025f0140cc8034080c27d00299480240800b5d00245480a25aa1e8005c0903a3500004080040801f51028f68805608008f53daccc802e0800fad135e70804808000c1080013710bf61002a080684d01637480322bc9a8005808ec080372082eb4100018c854208009e31a383080360802f750013e4802e0801ddb001428800e0801a210fce24807801af44002e,
  0x80003b070428803e495c640022080094f01c12882ac0801c1902eb9082a00400b0001e080010d08003a1053b750008028874003c03e18c000608006adaa4fa0809a05e2b40018084e401000264803808020771199d4802204e3d80078025608002420aed0001a1733a4001008256e100065480bc08009713232ac809c133dec00d0822444017c0248d4000c02c5e400600800199b3a5ec8004080128f000ccc80c20804aef0007f0801014001000360815335001b84800e0800edb001808801c6a6cb000209b8f10003a0f855c012e322660024604d5dc0352083d90001e1294ec002452fb8400080b64d4000402e47c001216ca10001208084650002c480d47bee0400cc02da8400f43f43d4002a08083ed00b4f0800c92cbf8003898af6800f0038488003614326c0060,
  0xb1e0c001c08000e906dd1c804408003a900dc3480703f366c004408037ab00546480ca080025901a8b0800208041ef000dc4805208000ad0f95e8809c048210006841d22000907b7180002806f390006876d4e00070cc8280002c01b90800460800bf5014c34802a08009d904fe48801201a88c004805b7340012080068304473080240593e800326c008c005e08004a958f48880e008013d900ffb886544548200150490f00002202855400020802c81011548800a083e84f00005480901914fc007e686bc8001a080123114bf0480040804ed70006b480061dfc40000c01a32800080856d800ca081b2e900045c8042082e0000360aa872f00000c800c080c6cb00054c8074085e4e700026c8016080162505da38802039e7c800460800cf10035c48024026f3400320880e79000050808208026cb00b0f4800e0800a9340cc308004,
  0x80083f00e50880c601c98c01f27af7d802880ac8d8028a080244300149c800612b2d800120b792c002808057470002f4806e080e81b0005988030080011b08003590564290072045f64004c08856a300003c80fe08535370000e0801c0a5fd800207bc1280072b5a45c002e195a08000e6ea97c0066c899c0005214be9c00b4080e5370024848066081819d00073880aa04c354005804f89c008c506ddc0082080041b3c27a880620802ea30038a4819008027ef011a6c851c08005fb005364800208047ed0013d8809a02415c001a02bfc0004e25f73c006a72c210000603f00c002a01a0d0002608004251154cc8012080743f000400801e7727540004a824e4002608008ad101530804008003a900ce10802c08023ef002888804608044d70007748056746e6000b274559c003e0800e75013580821c088e3df000038831e,
  0x81cc7b0011a880460800f67177474805460a68c0008080a673004bac806a080026506e160800e08002cf350f2c80460801a510101e880ce08130990009648070acb62401040800be900661c80180800665008404802e08001cf0c65e880140800151427700801cce01d8001416096000540801f91005548801602985c0030c853bc00d208144850037f8801a03dcdc004226add000400b2050014aa9449c00202880d4001e0800d8705a280839a19ce0c033e083c9c1000130804e080006b080018d15f89d001e0800aab402fb8801e0800c89011954800a080110b0c92e880440800871013660803612526c006427fb04006e0805ad30019908046080122920a56480b00823d5900019c800c08008bf02c18c801c0fb0c400022369f0003a051a14001a0806bef000728802208083b9001bb48042080006108004fd0620a100f8143990001e0b4d1c003a080455301c5c0801408006d3884ac880b8,
  0xbbb7c0001008000a30800397032fa1003208050d500808480041a9274001808026b30bbe9c800608017270019f8804e01c5cc00126d5a3800300358080066081317b0001a4800c1193dc007e578fe8004a080047f007cdc80580813931002814800ea360e8012008347170008188064027ed000ec082b20b0003b8824a3a323c02e40803a1f000ae4803a03e53802d00820bab000d08806008002c506e5088018078eb8006e3f077c0006082da930009708004a132c8000608006c5080074f0035dd0038084fe5f0003048028364b6c00080c8f5c300000480165f71e0002c1846e8000a5d2f3400506c646400184e4cfc0034080010d00ee4480680860c7d00003480340694ec002cca976c003c0771ec002408000650e3cec80fc13ee3c001e0803b2101adc880520892c8300005480300801d7100701482881915a4058a0801b31000cb0800c,
  0x801145172698802c552110001e0c9e24001c080e1bb000384803008033eb0068f4805c08006a3045fc480480802159006eec802811f96400a2080a5df00036080bc080443b006da881cc08000d32844f086f6083e05700006c8044080860f00304c803408009ad0036cc8074080224b0fb48c800a0805ae5027948801204b77400144376cc004808005934f009c800c081eb230000748030892b8c004008167d70004bc8032080014b055400803a06cb7c004408002b3080045d00bfcd000c8eae4c003a8dfc4800260803a31005bc48004080357108616c80060800295009af8802c0801dc5002740806a08035c30020ac805c1328ec001e024388002808000e30800241014b69000e081890500016c80060800265451780805408000350800223391aa901f20969fd300001c81d408013070f323c84140802cff003f8c8012080023900df00803a0809b1700378c80846f9684002408000c5040c148050080f0cb000a4c807c08039a1012edc80560874b8009c,
  0x80319900dbbc8034080fe03000bf4802608137e3001580800c081b9190001b8808408000e505bb2080300803821044200800a0806713002b5c808c08003473037348780043b5c00280802a650146f4802a77a6300030080b4430002d0802a6771b4002426c094002a0800f7f0758a0801e2254d4000e080011501c9d881020ba689d0000048024431434001008000e90eca24807204a1480038039d5800a00803a8702e03880860a2a7c00242effdc00104245b40002113e9000160c053400380800ddb0df00c804008008e902fff480260279b8019c078f90013a06750404e4080014b00af1480360c01c8002401ab80004a08010f10b2f54800402e704000e08026530009b8800c080521f003ad081c8080077317d4a080580c2a9000ce081d38900176c801e0812f05000bd880240bc2f0000a0bf69400360228900038080009511d320801c,
  0x80017b01ddf48004080013964d9dc8020435bfc002a080160911c390800a08099c7000a2c801218c3d800cc080118d43a10080fecba154009008000c70800527023a1d00286e5bfc001a08001a3011720800a080d0c1003b7c803808001bb123dac800a080010103bef8803c164070001205e11c0006080d6c7001f208038306b3000a060d9b00378084b6d700018084080808b5d0003f080140815fd90018288018080014b3053f8801803e6d8008e14d1bc00368b28a0003808029ed001c10801c0d44d8000c080131901d52080323f1f84003619f49000722f71f4001003789c002008097eb00404c806604ce400028078f30001e0803e4100078c803807a18c00060808d41004778801203d80400700816ba1000e7c804a533960006003d8e0001c080626502575880080a7fa8017408005652814b08048080191501ca6080280800223014970800e,
  0x80211300218480020981d0001003b310005408113cf000f48816e3f963c0068080c655005b9c80a82c77840030b37f44001e0802c35009c50800641785c000668f0d800520800a131a70e4802a082c8ab0002a0802c01f1d80016081eb2f00111c823a0826941000ca880e6080021d448cfc8492084354700020880040d233000080800e3b0c01a0800c08ed980072080429d0025348010b035bc00740803e23009b3c802260e1d8003608004e1005454800e01f330000a080013900c1a4806608002c5080039701a7f10176080074b0a05ac80ca0800c894352108072659994001a08060d9002a5880360801639001634801c08015f70012b4805a036900002401a35800425c2d34009028401c01f808e62c000671ccb8000e9d3edc005a045ba802500802f41016a2880fe08038a70007248192086491300011882440800059080068304ce010014292f480036,
  0x8097b7000de0836c081c4bd0002588008080813b000d78801e050ffc001e2f078000360d1f3c00060805ced010be880600b0db410000088022080b34500036c8032098ea0002808031000380803e050076a08058080050b167490816808b860012e0856c710000d4801e47ead800f4025aa000de081f8a3000384801208000df061e008090083c2ef00012080380557f000340800125014208802a8d2d3c002644cbb80012197c440066082201b000208801808009550019d8806a0800377006aa481b8080087108311c805a42c9d0003c08002931033588054a4d7300036083c6df00016c80180800c8900fc64804870209402ec0815f40060085cb4900018c804a0800f7f0018c880060801e3d001424801001a304007e06f27001e813112001f80669b000285f99a0002a0808ff901140c8006082f3b70003c0801804449000124d57ac006c,
  0x23101800da08037c90413bc80060805213012e688024080842300208080ac351378004e084950d00003c818e8b1d5000160d5084000e2a1978002e1f8ccc000e087f883000070803a081903300153c802a08036bb04aa188072080310900123c80240f108c0014080159700245c803a0802353000c608098b10a700022080016701be648024376f5c019e0802a5f014598809c67095004b6080332f006054800e0411980058033438009208009d9002f14802a139ac0003008001cd1dea6080069419ec00120fb5100010209af0002c08010f10109b880a093dcc8007a0bbc2670000048012187be0003a02448c01c21a6418007a080179f01567c80240807e79000b6c804608002d70052208002070b5c001208038dd000cb88046086fc3d00006c80d20800e7d00ca98803c19cb30004a0800c9500383c80760800c410037508104b687a800f4,
  0x251040012080002508e5008042080b5a30005ac802a0c0eb80026082c26f0001fc80160800aab014550801e08000a3031ca482c002a8cc0178604dac002684d2880016025b0c0050080015129ae148030080043f22765480705c0cc400261836a0003c08261fd00017881320807f6d00ce3c83e408082f900d53481120800e5d3871f8801208009c7037efc80246f0a44003c080062b13e2c480563fe068007608007eb12a86c808c0d786c008e11611800680a5728000a04a2d4001a3a3750001c02bcf8000c0803df300048080240801e25174918802a0801f970007a480a80e417400300800b110819b4803836092c004e0803f4100120880105a3c48006e08edfd3000034804c08008ad0415d480180802665000ffc8032080018d52f600800a0ffa2c00cc13b77400440a2454035a0829b630001a8811e080566b00048c814608001f308002dd0091f10064,
  0x297900018021c6000060cbfc400560800dc70a60b8806c043070002e0b51ac00380826beb00008c808408005ab08308c825e08be189000080848c30c03801000eda68001808c239f000018802a0805aa3000414804e08038a7000408802408000e919440080060800b6507e114804408f799d000034803415b61c001a0800a970e74f08004411b280042356c0400bc0800407033d6c800ab5345800740803ec9001430801008278570002d0805acbe1ac011a08001510127f8803e63148c01a41e791c01f80b8e2c004208fe42b00001080040800115080017b07baf90084038b8003ae08003e513277482420b4aa0000c26402800101cfa28003618c83400061a3610000608009f5001764802c0801f5101108480220d9de800b00802a13001e588016080098f46161c80123d76b8003244a454000608024f71096e8802eb7843c0054,
  0x6ac3c030a080091d22344080120ac8b2b00000c801a48a7a800286052c8002c0801f97000c408004087c18002a0808e9100d1948006186e880084080006d0800071b936d1030225d86c024a080020b1525688054040b90001a087ff8b00004c803c0811e870001b480640811ed900015c8002099ef8002808002936866b8802a080274d005ea480240811b130028ec802a1d9e080008080026501ca1880a0793278001a0802ecd005a7c821c04e56c02e008e404001208000a308000fb0457c90020db1c58003430a830000834dc80001608011a702a0b4801e0841b7b0000d88012080955700d67480141372ac0028035034002c0800827002f9c82b83b926400940800e59000f84803e0c5210000c086518002e10c77c001e080015124b9a0802a0aad84001e196950006204565c00c4092b8c00061ee538004e0800c41018cfc8006,
  0x80191b00a43082b20b826400482ae53400400801c7303fe7c80a208006f17915f8804a0802501001d14801008001b13d6a94801208597d30002408002080007f08000fb01d075001c0805b25000b348024080031d012ef4809208027530058e8803c01aae00046080009508007c301b4a50008080035f0145cc80400801af304dd8480240805c51004674803c0db26400240800329126d5c8150081042100416480ea0a5b58002408000590dd7c080aa080059f08005db005a15000c19e9440030080014b14279c807c080c3b5000684801e0802c2300f240852408351eb0000c880303e32b800040836913000390801e8563d4006008008dd8a55a4831a080033b0e26a0800603cf9400181938bc00a8080036d5a7454808a081cd230005c0806008079c9000880804008005db04770080240808f5900190880240800281080043f01ae51000cb8bc480056080357100389c80060803d7b003460802e080120d001374802c03bd8c00640800e95001ca48050081df4500050c8198,
  0x9f14c4005c080470500182c8010080097101bfcc8056499048001c08053db001ad0801a01ba9c002a080179f00b338801e2d51a400303bb43c004608013eb05bec08014980fc8010e0521a400280800989006bdc8048affb54025238bc980702080029300d2fc801a124fc00006067714002a3824e0000a02d8c400140800b23c50df4800c08026830008ec801c9d7b4400269578d8002a080138b004dfc801c0801df9079194800c085936f0000cc800604b558003e08040eb0006a480160222f0003807c7c000401ec0c000201c6780001c08279ef0002e8800211b9ac001c3f5244008c2099d4000608005bf15df18801e0800b57012e8c80521c42380002080fd1900031c803008001bb08004cf01096500ae0824143000088802e08000d308000ef0164050108080ef930003cc80bc0763b4006c31d1ac028808003d715185c8216,
  0x246de001ca60aacc0316ab7b60005a0800071049c14800e15e570000a080094913c38c800e18982000c40803d79019a888038204838001c01d310009008005811b04b0809c0801f8507fab8811a0800fd913007480680808c400b4084dcb10000348022080823f00817880d8067c980074184930004e08022310006ac803c08012fd03991480160801b6500c3f0817c1000025d184688090360b18007837d10800b808004550132788018080001f080015b1a9b99004e01de5c00622790280114056e6001020800b7b730f6c800a0518b8038c08001c93e0710801c0800a5724f7c8802c0817fa5000f20803c080285b0006388006080c1c3000e4480520801337000d9880724c7f4c0086ca3c880078080019108003050231f9003408000a708000e304a5b100480800199282960802408037f704fc98805063d2c803b20810da50003cc80da33316000300800f5b0015408004080946900da888006,
  0x28d8c0192087f85300011880289da238002c0805117034f70800405d91800060ee02c0024080032b1d6e748032c951d00028080481903750080481d6970000808244bb000aa08022080008301f53c803008030bf0084b4804e03b2e0002a081df5f000d1480aa615988000a0804333016bcc8012022740002627ea7c019c34cefc00c88ad144000c75121c001045aa0400f604d1180446080108717eed482f20807ca30005e8803c988b60002407efa8000c08189b30021c08014b7f2c8000c080016128c88080420810f4006409766fb00002480026f6670005a0214940016082153f0001508026080e40b000ab4803a0800edb006ab0801a024424003042cb4401cc08007b542393c8020655f9c00542006cc000c63a7cc004608005bf1225c8800808149db000388808e08002810240cc801e0f5af00048,
  0x803e1100214083480800c950d5cd083a80641e0005804aa30001e39b97c001830beec00aa023810003a250ecc0044080026b9c87ec80403cb01c01220f397000300844879000190800408b1f250000488116038524001208002ef080033b0192590022053bd400500802d1f002024801c080f499001cec801204495800120800277006bf480aa0800757003ec08004080015106be08801a0802fc0010080263f00129c8194213904004801dbdc038e450ab0018603440400500800e09396944801e08023ad037168803a09f67c300000c80c02729dc0014080078d1d39a480520800335012d0880a226292c00b4082a7f30009cc80686f7e0400040802867009c248032081222f00070080300802fab069fa080900671800096083f7f100005c80221f97700092081b0310001b4806c0804b6d00040c825e13ef2800cc08003f54ccdc0808ac9d22c0468,
  0x61f7ac00380804799040b44801808011c5003c44805e7b229801fe08002511a4e34800802ad64004e03f280002a096c61f0000148046022920002c59586800228cb6a4003ebcc57800724fda7c003c22b1ac00d8410924047e18b280005008002090294a0801c0800b990d402880600901e5b000018800e4fd794002e0810d9300153080240800b2d062fe8811c0219b0023e3c5094000e08039bf02b37880301ca728003082fd180070082705900007880080ca018000a02e6d400500801693002264802803df5c003e08012bf001658803a3f185400fe0800097080060d01a13901b60999440016137ca0001e080793f0020f4805c039f2c0010080093501a16c80080804ab1011584802215e058004212cabc009c08021b30fa95c8054082b9b100063c800e0800107019478c03a05544c00260b13a77000008809c,
  0x36ef4000c6ed3fc009e1e07b801140d72400028c7d73003da08033cb0004e482169027d002d009d2cb70000108048080029509736080480a425d300001080100ff450000608205390004d4804e0806d39000228800c08170ff002d3080240801d9f041988806608000d308003290382bd002a625ba80018b4415800180802d0709b0e88012040074000208090000ba10927c001608046e500b5e080660804f7b003b6480020803029000d30802814874000129573540006080011b035550807a095ca400ee035dc000f2704824001608413fb000570800c080399500493880540805323002d90801a1aecb4001c033dd401ce0cc8b805a606bcc400aa0800f53051c98805e08008cb724a1c8050d38bcc001e4fb9d00012b8d36c00064000002bb76a8c0100800e9b091560804a097f3c00040800d7900363c80125e1fa0004e,
  0x571d800ba080344500089c803607b3e800cc06e8f0033c0800623b6519882da02d834006e078a780034087b14f0000c0802408368f90001c8802c3317e00016bea844002c08002690343cc800a2c83f8000c08014e7147f308014300598000450c340008608000892bda5c80108740a400360802a8b02f358801412aa8000ae08000b501972c800608205af000bf88016080238f0033cc803c08058d300459c8008616c5401c20dcea00028080025108002a1027db1001ebe0fec01080802c5900110480261e52a807a80800371596988803e08000fb0224a4800c08af2dd00004480420805c29004d30804e08013df045f0480040802441013d04800c072abc00380d186c00be08029d70035e8802c0bd5900024080120d001e288022080426100177c804408029bf01f21c803c08030370043b4804208025cf02c1808004211f6800140862700006080102b40d0fc8004,
  0x80123100131080126cb7140036080797301714080460804adb0019ec802016a20400880800bb7005064803c496f740026080015d00b1a0803602348c002e08d849f0000188020154f2800ca21450c0074054dc4012402c66402162aea7800321c51cc003a47ec50005c9d9628002e08004273c4f74861201a5980026026524000c0801b5902375c807605e788000602a474000e08058c7001d208024080125f001b38801008016cf000e28801e10cac4001a080031d01d588800c04d9b0004e08083b100107c80340810957002cf480029ab6c8002405f320004808034190022d0800608006bb047894802a681b90009a3450cc001e080020b00a080806e1dc05c013084351c0002080f50b001f40803c0ec068005e92607c00500800a49002aec802478be3c00e846812c0048068cc4000e,
  0x73a880038029558000a022b84000e24ecd8002a0804327029b8480220a5270003208005d503457c802a0c8a28002a81a69c001e080222509e918817e702564020604370000a8043c10001204b8140006939380008201adb40032091dead000038803c08004bd4397e080640807e01000288804a0805c6f00073c80ca2f69d000020272b4002a025ca800d00800517016428807808006110800755002b090014080035b08005bf006261003408a092b000048806805cd38002208001dfb1f90c80200801d8909bda4801808039a100065c802449cad4001c0824c5900051c804e08007d300877881560800359039024808008350e70001cc82d402b4dc03d2080003d074fa080440821eab0000c880361786cc00100800e270d544480083fd624002a0858feb000028804e08010c1001e4c8018080be1500068c805a1b2168001c080a3510002d0802a02da5c0026,
  0x800a6744b704855a0cab7000043be2a8009208000ef3b75548034d31c040048358c8c000e03c4900028021300000e08009fd002324801c195c6c004401c6ac000a0a26f00066080112700954c8012080477100066080b0080064d2d64408108080b0e9001990821c0801bd7000ad8806a0863535000174801a08142e10007d080763dea74007a0bf9f0001c0800757002688800e080071300518c81202788640040080078b0269dc80540800305005b8c82b4783d7c00340200f400086d0c7c028c195f9c00144e2f2c002ea6d2c8000c071ac0003e0917ec004609d1c1f000018800c0d39e0000808066890015d0801208000f101930c808464132c00ba0801733158d1081a80fa860006c0f62e800c608001a300ac8c803e802dc0002a11970401660802ce90450608324041d180044068ed00064,
  0xcfbb400400ab90c000c0e7b9400a208003e532f0b8810e08001eb070ca4803c08063f5000abc807e5b8408000c0b5680000e0800407005cd480180800b2300fc8c802208021d7076cb08206080043f0067848226080013308002930161e9047c080080f0868a080661484bc0022279b7000360804087003684801808165b50000fc80120478b0000e05932c0072091f4d30000108018080404300d220804283d5cc00160880fb90000f08030080002f2baf108072392184008c05669c004805824c00600e728400ca1ceed0000c01fc68013a06488c00dc08064f100045c800e08018fd022610809408000b3059358801208023830584dc80e6032588000a0801fe1003654805041f6e4002a12b0b002b03ab4b0010a080107b52ad04801008009a90026ac802608095570001f0804205b0940004241b6c002a1635f00018080059901ac40807e,
  0x14303c002408020330160f480760d1fe80138081f96300019882fc08001154c523081360806db700260480c2080004704846080be08020ff00093c803208002f50b8b80800a6ec7b400200801aa70670248012187c28000676327400ba0c308800220801a3500bafc803e384fc8005e080002f08003730e15c5003c080609d00834c8056080148d2a9658800a3d4154005c0824e7b000f74804e4526800018080089b205f90804c08000e3128b0880c27c5c1403b2080136d00a050803c08b8b5300007880c808008bd00bb58823a0813b2b0001f4825608ca769000018801e067e9c0050080015b04e374803408001b708001bb030f0d0008080136901fbd4804c69f62400240801021135c5480300856bc005c0800869005c6c8012080039719dc18811e08003cb085bfc800e0802add0224e08066080031d02ff44801c080062b0a6fec800c1f8f2400440a4944003c08005fb39b9fc8042045f40000408001cd016998801a,
  0x44820003c0806c2b0013f88024081d2430017a080c60800f070058bc81463a1488003408259d90005a080720802905006ffc8350080058f08ce9481200800e1d002d148138081fb910003a480581fc494004a0802bbd000aa88028080051b009e5880b0030c28001c080048156af00801e4b714c00360824d63001098800208010b107243c801c0801d9f0034a4802a0803a1f000af8802c084249d00007080e20ff6b4004e08014cb019650827c0801ddb012618807828c938000e08b3ac006a32fd18001a08f229100002c803a0905cc7000030803e0800755002dc48352080049d00411080d208001c9687dd4803808051b90104148046080041923ac30810461758800360875b9b0000ac801c45a05c005c0811bfd00098c800408004430037bc80aa05acb0003c07bfb8007e3b2d2c00100a32b4000e0822ce70001a080d20802eb1006274804c08002cf08006a300a17d00f0081c54010e0390a8009e,
  0xc4142c000a02d7f8002a35e11c003c1978a4002006bcbc010cd27944008c0800b6f0760c480e2086334d0000d884a008047170083c88006208de4000c08016c314c404802a080018d0fcac080de080f02b00055c8022082888f0000c0803210ca540052080f209004128807808001b102cad88078080016f08002390609790036080059f0589a48054080007108000c1114265003c080080f0a6794801e08363a1000450805c0832a11000398801e36f344005e0801231019b608062213c14005a0800b3f0138e880820316ec00da52805001b6d27714021609531801d40809b51001e5081f80740800180246b8000728ed5f400160800dc70a6c50801a04c8ec001c69a344000c0d776c002614c7e0007c080f0d300055880300801a3f00cdc8808658747c000a08002930190f8803c3638d00056080114730433c803406896400120802635008a48806c,
  0x3a608006253299c0046080094d0b61488020d0304800121732ac002a076c90003c8481c8000607f4ec00040804b3b002f3480020801b3103d0c0800608086d1000ab48018080243d0029e4804208009f75ab1808166080133709bb14818808029a10191a4804008006d31602fc801a041870001603534c00021504c0001ca50f1800065bc7040084135aec011612d4a8019e080ed3700386c84d4396c1c004607972800380800bb7001a788030080080f00b8a8800a77508c00482b47540030080cab50005c48012080014b79f86080c008005cf00336081a6049f2400040800e575ec5b4803c080366d0017dc80240801d3f003eac803c07eda4001a08032a707792080045112a80014080157f0372b0805401ee080016b1bdcc0012085337b000108802c046360001627759c001a080019908001f70d64c100400805fd50081c0801a,
  0xb1c34000ab55b40001418ae5800364f717c00700802327002f6480080800c2f19e61c80640a46f4000ccd322400080802be70510bc802e080035b3817508002d6171c004eaab67000720801a35002204803c2d83bc00161525c80090023358024e16ab94046e063cd0000a2b32cc001a52f208004010e22800140877b25000040803a080207d0a323c802a08000bf57e8c8800c08000fb0590a0804e4b5f4c001208000ad01bc60803008007515aedc080480802b6d000ff0803e2b25cc001cb4cd8c006621add00050c0bd7000840fd858004e3018f4020e08001cd18561080a42b8988000608dce8f000034803c080521500043c801009a5b3d00000c804e08004a3004ab8804e0870b400480801eef001c44801e79a6a000b0080094307de0080460800bf53d60a482700801367001614806c600fcc0372,
  0x17ec300010080015108003f5011d31000c35239800140800b6f556bd08054080276d012ce8800a4c70f400620803c890009d080344b37f800620848f3100004c8096084f98006008001cd00a5f8813c08000670800593040e61008605f594013208fd74d000010826808109c90001e08012080021d04aab4803610d610003008003d165e230800c080042501e918802a0306cc002408000c59c86dc8048080025902906480483bb50c004a0800a2100c1188060028d78006a0801feb029acc844a0464a0000208061c900125c8016bdb250003e01bb7400642df204001a087795f0000288040080061701174880622b2004000608015171f908880060801c2d02c9bc80240800c730037b4800c0805c7d0026a480168bedb000a4080038f0187a880186eb31801a208000b3b22474806e08050fb00656882dc069bc0008233f18c000c52203c0042080001d08002f90d61a1000ec1cb140018,
  0x8004fd0168248054125f4c000c08071db0010a4801209f55530000188014082665f0000b080e2927fb40018096f9c08900879ec00ca0800ce3012588802409ada0000c08005d12304d8802c08007c3042670801804c3c0000c029c98008211b41c0012081ea45000300800e08004e1059f8c806c0800edb0025e4800448cd14001a2d2b700028030480000c0e7738001e01bb9400385dffdc00280e5e9c001e31bcf000ec08016d9000ce88064080337f027ff0800e089d97900002c800a08026150065a0802008002bdb802e080d2080178d00fdac81600800d3f01119c804e096d20040e0800287009fcc801a05179000ae31f0dc041a0803eef0023c08010055b60002408000590800281157ea9007a0650fc001c260a84003e0800493167b10801608000a396bde48008080856f012c5c80240ad8fc0028662424005a089446b000018802c,
  0x801b2f001ee4801e080055d004170800e08000c7b67874800a100002f2e5e40809c2f7228009c0849a090001b080140800a1301ee1880220404f4007402197c00400807b170051b4800c0800a490267b4804e080655300c9a8800c034710001e4d079c0030052cd4009c020964001837b2f40024080106928f20c801e066c4800c259a8140040cec004016a56e1f0058208039bf01eee48006080002f08000bf0d96c10004080031d005a4880780b287800240807151000f00804437901800360811ef3000524802e0805b000c20800a8100e97480b408092ad002744803c037b74000a0800b8d22e2e8805a31eaec000c081e22f0001148006080003b08001515672a10048080531d003150812009e7f00008148580004c080022d0358c8801208005930050f48012080033d0a33e08054019f6800120802bcd002a9c801a02db60003408048010080e8802ac53acc0084,
  0x2170c000608100ab0019108004080232f0491b8806c01d5b0000e08002090f1d6c801c08b53c000c08003f50045e480a408226430010dc800401debc005605eaa8005e0804c01004bfc82364cfd80001601c6ec00080819c1b000d9c812407a9f40048080373f000e04801a0c5b78001e10042c001602ffd001a4644bc8002a0d407c0198080bd61007fbc8192399f60003c0801df5063798807e47d00c00c00805bf3000e4c80203d5fbc004e37cc1000120831a770001dc803c080279d069d94801840c24c00768fc2f800320800e8703d7d4801e76d4c8007c08002bd404040801a2b087c0040080f75100036c8062020d88012c080ae050091d0828808007bb0060e081f208001eb19de4c818c058ff40012082e40001c08000d301a658812c3455d0007a0801807003ea4800a0802383005ef880440809aff000460803a,
  0x802e6f0184c080580803173000ab0800c8f2a28000c0802f110950a080aa080b3c00241be0ec0016acb8b800c89615680040080136d33469880060804b490034bc806c0803eb9001074803608000fb354a9880300801807002508808c080017500b540804e56ebac01c82bb1f4002e0c5f58008a257184033e08030e5000dd881d831d238005a08021b3003da480984f5a0c00d0080065ba043948032045fb00012080060d004034800a1022b8004282fa4c0018107c4c00a20800511a163a0802a080f763000ef480840800c730176dc800867733c008415cb6c00120803871035a38800a08002e70132fc801a080014b01df808018401ab0007809a380f000020804808057070148f080e4d7dce801d20545940020080242901c46c8022080013905df6080540800c111f981884928c5fd4018240d470000608004ff00bdec802a037390005a,
  0x1f7e4001e08143950015b0802403afd800043e1e40003e0315ac00dc2d294c0036080169f06c1e0801808036bb015e10802608043e70013c4802835127c00500800ed10030ac82340bd17850000048022100006d21f978800e082b9070001ac8076080001f0a488080a40804eb3000e088004069090002080f4d000760800b1b02b11c80cc7c99d4000873832c0162088b2e300006880d05f5a5802a008000f1026328815e4744dc006c2d392c001008652210000548048080051b00b0f4800207a8300064080055d0080888008035408004802d428002e02d89400200800b5100274c80c60801d63006b6081e4080732100db7880120800bc319d124806c2bc4340006080033daea77080bc6ebaa800be1c09ec02cc05e6240090032764003026b22c003c61844c001e26bd300066025cb40204d229fc00de,
  0x801bc503a690800c08024f500aeb8801e28a73400cc14a2b4000a01c410023015bd10010644b434000890ef9c000408069f70036fc800c09b5bc00b407b45c005012b4f400060800283cd7e40801208025cd01c5148034038f7c006e0868359000118808e4b261c001a0802029002b1880de0802d4905fd5c81de7ace5001a4080008b01c6c880ec0800685013c10803c08640990000f883964cc6ac001c080e6f300021c803c0806f650015548036791070003c080c953007de8805408d338100003081629f71f4004408029ed002404800a08001fd07d190803643b18c0044080288100d48c801e2cff00003c080332b0093b880243a34c00042045a64009a08000b50779b8808408000e57ca88080a808002e703285081e20a7bfc00300801d9f000c04805a8b89c800700800bb90d315881e8080018d501c0882f84133580158080107b001198801e,
  0x1b7b40028080bd8b00024c80144c0d440022080016700fe7080546871380008080084100e998800c243a4000b20800b996ebfa4809608008cb00f69080128fa3fc001a08213fd000368802408011f5027d30804e080a8c00fc80a214003c79a464002808001b102dec4801208001330b9f10801a08006c5177f74804208018a700845880360f445400fa080188501f6988128a271c80406080a8b500099c804e0800067850380804208019fd0c9a8c801e271740000e04e3d400360802c87013af8806c0fd1600148085abb70000308140094550001001e21000060d7dfc00265b52080028293ce8003c080009d09333080aa0808dcb0002548042080681101a588809008004190421b8807e086058700014c800a080016f08003ad03f739002c080006d1557b08010080c857007470804208295210001a481a418be740138086107300009c83a221c51000380800d8503dca08018,
  0x80002f080077908fb2d006e03784000b8080aa6b0052b0804408034e101ad38808408008f50433c0809408097930008e8802c0802aeb0055c08010080013306306080980804603019c9080300800e7d73f2d0801804ac6000a6080003b046a6481c4080077302097481840d4904002c035d74005e9c573000480801d89012de0800c02be7800440802ccf024f4081fc1a6d4801b217e8bc0012221140000c0bf6c8002aaa52c4003a09c8a0009c02a3a800360800e350a014c809c080010101c194800c08111fd0010a4806e080035f0d6d3080400800acf0dca10803006d7100002080094d03467c807c080030102ff64802c01ccf4000a080605301978880bc0800fa3009010806c0a02dd100000880160801471011ea4804806e1fc002008024cd00af0c81b6080c46f0001f080dc0873db30000d884fe17af0c019a0800133090448806608024b50cf344800a52df88001e647f640020,
  0x801933000c0080d8080026900657080b0080a0d90034d0801c080089f25a778804202e29c004282e6f000aa3ec984004604371000445088c800b87898b8013408018d1012d9081c2080fc010002bc82808a440400200dd884003c16da740016041ad8004403bc8000100804d95000360801ec8b80c003c080ff7f00053480aa0ec72800605333c801261ca32400060817299000440801c08003c70213d880120800067052224803c0810d1b00012c80840c7ddc005c0dbd4c004e085c93300011080064e75ac031c082466b0001bc8402089c1150000788012082c0710003b4800e0801ea10011d8800609cc2c005e033e400024020d1800320821019000a9c805408000b511fc5c804623dba0000c080038f08007f700406900720802c81000984802a358d100012081eb390014c4802c08022bd0071e4800a384c00002603ee04010c,
  0x60ab40012183c3800843e6950001c09ab78002a080016709b4cc802a080179f00711080080800f5317b460806603c184006037e13c0040047bec00680802329000afc803c0806f1100169c800c080003d03c76c805a068b000162d939e400a02efe8402b802efa40062349b880048080006b960fc8805a1cd144001c08003fd057e64803808357790000d480402252dc0018083c059000264818c12e04c0006c7489800a4561640002e1c95b40038080020b117e0c800ac5ac60000e61ffdc00820513c000080802a6b001ab0806096ee3000a2080202d03ed64812c08006df01778c827a081be2d0004e08008080142f00709080ba02f534001e0802be7000f2082042d0778009608006fd20393c80580826a5500024c801a08009f5a4f158800402ec80010a29bbc400cc080103f222a34803a08006d3002ee08030,
  0x807883009e6c801808494a10000a48058080010f01fcd4805408cafc0024080020b8b601480f8bed12c001e08006551c5880806608007bba2c68c80460201480062080c4eb00029c80400802b5502ae1c822e668a78002c08026810548508012080b7d300308c805a847738002e0300cc0146080084100727084d812dec0004e08044290037ec80da7c7db000c008019c70016f0802a10ede4000a08019a9000a68803808fdd99000028802a7525fc001608000430462d880360347340024da6a3c00147a127400460d75b0011c053518003c08042dd0047808040080002b059400806c060018003008007bb00916880721ef4bc006c72e37c004a0800c5f053578817204605c01c8080ae4f0002948228027e94020a080006b021f6080b408008ad002208804408028f700e810813c76963800140800751004c70800a15da7c00cc08137a100174c8014,
  0x8004492f0cd880e80800a219e3238813e08001a30880a480660fe64002ba0fd7b401a403889c01c207b200001208085fd000644800602e69000286472800060080009708000a70d50c1001208bbcc000c05fdfc00680809fdf0002cc81c60bec98001408001d3008800801819241000522c29740008c1d264000a035f58003c0800a9f00a4d080382d39e0001621f5ac01ca08f6e000240b66dff000008801069c0a8000c04dbe0009608007c900993c803008070ed009c54802a080131900c000800808001e757adf0806408087f70026e880980cf718015a08006df598f7481dc09727f900002c805412001c00667f96a800221ac004008a7608c00114080686b0005e883cc0801dc505cd00806c08021b308c5388098100002fdc9bc880480807aa10002388034080004908003a106480100740807895004e98800c042100001001a0a00032,
  0x8000b50b7228809608cb9dd00003c800e0806c2b001280800412bf28003605d4ec005601ada0001e20cc44006608e3af500002880b4081cb730005508018081c8370001c080300800e3501be2080120809e2300100480780bd84401660800df300138082c0080043f00e3008012080457f04831480160c6450003e0800e2f00211c800a086e2ed00006080ec86a9e8005209fedc021214ff8000820800061155844815e027440002a080009d03ea34802e08009ad029310807208a42b70000e4801a04af3800520804f1900e334803c043a64002008147050000ec8136081ee230001b080f6090a69500003c803201a860001808217210000b0801e08005a700d10c809c042464021008003d1012dac80ae080139300b140808e87fd8c000601bcd8001e0802e25007f4481ce0689400020080025101c280801c01c4880002085988d000194802208035b7001b008020adf0c000b4,
  0x1c3b84006e08001b7020c90804208091670073ac80960804d41004940806c08363b9000088801008274c7000918801a0800709018f2c8018080486d03110c80d20802d1d01aec0800c0dcd98003a0800e3508681480f0080dbad00285c80060203e8004a080715f002e3c8160080ab0700648c808409fbf4047c1a34d40310030ccc005a0826a95000060804a4e345400040a149c0014080071f09f1f48024080025f0273dc80600813e9b0009a48024080916100044c8004080268300101480140800b1571d1ac8060080089f03c67c80360807ef100a310801c152a18002609ef26b000014801608002233c2700806047b8c0003e06fd9c001e0801297000ed8804003169800680807ced007fd882a40802a83012c30816e3937bc0186080037307a508801208000f101e63c806e0349d80018b2f118001e4f651c000c081c5df00013480465c629803f60e8bcc0096080071f525f60800c,
  0x800065080018d05406d008c080ac610001848034080008308000e927eebd003c15aa7c003e080060715adc880be0806c5b004f4480b0088537f00013c8010033bdc02ae0816d3f00046080300815eb300124080461178f400c8080a1c500e084809c08109b7002eac818a0800d8b0036788020081ca0b001b0880480f641802222201e400a2080094920440080220803d33001a34806c505fec001a94d110002e1efb4c00180801a3f1fc53c80360800709094668800c080246b0d13a0800608009fd0121ec80621dbbb0000c0800cb3002cd8806408003f5d3bb70800e08010c100154c804608062950030a8803c08002b30085b080620805b3d0002a4801608008c30046e0803001cc80012e08010a300572c82e2081ecc700092080a0080bd5f00042080a8080b0cb004a10801e08014e72b6f7480180800bcb06e84480a8080202d061254802a080014b066b40818c0dbee80110052018004c3c91b0004885a520003003ea00005a,
  0x8005adc5f76880a82142e801c0088f6800300803059046b78803e01f874005a08200ef0000c88366207fc402082aacec002a0238f800422de19c0032080070905de0080ca01a4b400021e7a68000608003fd19912c80060810229000170801208026b303f2bc80660801229001ca0803a02df84000c08008dd014cdc80681e0124000a080074f00b9d08018080015d052ec0802a01b924002c08000b302e8448088028aac003c080007f0726fc801a1fd218005e034644065c080034723212c804e732d280070080094d017ec8802a0801e71000ef4800e0ac8237000008804203a024004e0801039001df8800c0819c1f0005c0801c08003f1030678805608071e10007fc802e08000b303cd808042080008b04950c803006f03c0054080290500162c80b4080084100e34c803201bbf80006264f4c00a00456240032080035900c068800a27a7dc003c,
  0xb29c98004208006f1008cc480062553d8001a44adcc006c08005bf08008dd0036950018080101f00388480160abde0000602a86400c00802345016734800609e3580038127aa8056408000c503553080f6086f84100008c8012038080000a3412bc00420830bf5000198804210a9dc00200803325001a3c801008001510296dc808c096ece500002c804c073d1c0006087adbf000168800e083e9a700038c804e123bf0000a1f767c003c08ed5a700002480060800779009978820a0803ebf0177b48192080320902a3c080f80a8f7003283f6a80004ad7920c0024097ce400189b9eb40156083c937000058809408029d50b8fe081200808e1f008ca0800e837664000a08000df080022d010531001e080526d007a7c804a0800dff0014e0800408000e3080020b0c7cc9004e08cba40014080163d0095ec80e808005bf051b4c801e1e3258001a08001b7080062f008ce50042522fd0012c,
  0x80224f09be80800608034bb00cfcc8030081d5eb0002c480244adc54002c0800eb101d1bc80607a471c007203253000600802327002c90805ace477c064c0837f33000564802602e5c8000408009ef005490801e0319a40014049f6c0012097a319000028806608029e90008e4804c080022d00fbc4806e08003f100f5488042089982d000034801c0ccc0c002a080df3d000b88801208035a107ff5c807e082b48300055880a2080161b006cfc8026029a88006008003ad00bf388022051354005c06d36c002808059ed000f3c80c6031050003c03a4e8005c20c0600004080077310f2788036080244d00108c8072080074502461882b408002d71164a08448198570005c080ba07001ee880300801f0f002fa8802a080986f00109480703681e401ac0340b400fc057764007c08010a300408c802a1ba3c8001836cb8800080c60c800127eac840016,
  0x80062f01237480b40cbcb4b000004817401de54002e993630000c08004b16396a880b40801565000b108038219fe000100813b2b001500801204a09400308b04ac003c08000fb010b6c800e06131800fa61275c001a080001f32384081740c0998000c0802e5b00acc0808208003352e338c8012bdead802f00278c8005a2efb5c003a080023908003a9020bb1000c0244f8003003a998001a08158e1000a248016027a38003008063e9003c18807e09ce63d00000c80420801df90bc1d8856c080492b004d00801008003130241e0801a095204001e0203f0008e31b4d4003208007b50210b0806a02453400060c2e50008c08002f5024a88801c0ca2c000080289100034179fb8008008570d30000c880dc080015b08003ad01df1100960801e13012bc4805c0803a4b0046ac816e1078f0000408089d1001a5880060800209078f54800e081098b0027e08010,
  0xf3614007006606c00aa0801079001040802a080147100a6b48330085d55f0000348252080065502676880d224a514001c0800c6d00f0b480480800949c549fc804208005fb003078801e1f0c8c004801d39400440800fb532e9248010c009fc0096080110b0655f880180803c0101f54880360800dfd00f0fc8006425eb0002408001cf080023904b289000608001a32883cc801e080038f08006850072610002080008902aa9c801c0802a9d000b7c806602e5a801e23bde14001e0802e9d0043d880600802ce3010388811808000b30270d8802602fb3c0004080eec90033b480120802d6508a39080660800c25004b6c80a2080017f22ba2080b00814a1700014080580800b89027b1080500fdbd0000471d438001408004070046c0807030c8a000420800125040d94803e08003ad016660802a0800f250031ac80280a551c009008007bb0318cc823c08003e5005a6480b80ac808d00000c809e0dff7801380b4ba802a6,
  0x800dab00eaf480240804787009f8c8016080003d21ea30800cb7b748002a08013ed19e84c800608011f5011e6880a2080599900150c808469737400184f959c001e0800f07691560802008008294b29e08022080075104f89c803834ff940022402fa80026056b34006c08032d1072524857a04299000200800a970bb750800401b768002408225ad000540806c0821125000378804e01dc7c00aa3bec78004008099470007388006080565d00729c803608000890c1800801808019b50e0d9080020b2f8400e495f8fc006a0a329000c6080440b0129b4801208004d5025f808014756688001293af4c001e08027af009d18800a082201b000a2c801437900c00600800ffd048b74800a02c568007e0800a1f026a84801841586c00143782bc00d0080611b00024c8146080c9890001e881b01a50b8003603d10c00040800e1d029f1c802c08002dd1218148024,
  0x8000c53c0e888002080a24700d27c809c0827575000c8c8034080184d00128480801aa0ac00be1db90800b60804423009704812608125650002508024080a1ab002288813008001af2da218813e08019790278dc80380800293008dc4804609b310001a081399f00022c804c0800a750201fc80d40810a0f001444803a08002dd02d708805c4970b0000a0800cb5875e8c83da0801a1100cdb88186080eee1000754804c02ab64018208000490d5d40808a2160dc0006090981f000020801008000b51158008090080207d04f2608012080035f1650fc804802c15400080800e9b002e64804c68835c003c19b30c000c08001df3951fc81020802aeb02b5308006080060702bc2c802403b04c002c0ce984006408000d30188c480380c2ca400520800d2118f828808c0800af1005750804605f2ec00c6a7e518003c080ea2f0003c082de080b2fd0004dc82560803ee7005e6880b008cb4f5000038800608008bf00a05481d4,
  0x412fb4005a08001f7177760800a05478c006c1400dc00120801e6d01d4908018080028300a260802a02e254005608008bf0037a0802208015911d468482a608001c18979f083f80803dbb000a6080460804e3d0015b4801a0ca8e0003a0817d490008948002080eb3100053880040732600002bf06bc0004080085f7fdbd48056b917e801240800e21031e6080500800c953fd480801608003fd00383480320b4ef000221777ec008408024df0dc17c804408079b7002e1c806408078d300027c813a371320004e080893900f3d481b605b68800d699ee740020080178d18100c8010081541f000dd4804e85e3300024033f78006e2280c400640800f7f00bab480ae0800c9d02455881b82fe8c8018a02d624016e083bb990003d881740cb16000140800107192c88806c080ed8b0001608016080006123c8148032080f265000f50803c080085f04c978801e0800527017e94800a,
  0x8023bf000d6880442bf6900084524cf80120029c7800fc0801bd100101080180822f09000260802e4599cc0030080041b01203c809c080188505ce44800614cfa0004a0800883897c1c80c4080741b01452c80381eeaec000a150180003203e06c00d22d43a801980800ce5002ba8800482bfc000120800043086394806651ea9001ac08005cf041438804803cda8003a02252400120803b11002c7080180416a0007ad99da4011e082e3450002d080a808000e523b9e08032081ce47000a0485d403591c0054199f4400121b45a8002008094c30018b88004696300011008082c7000aa0809608dd717000014800c080d09f0018a4806a5b74780054080619d008760802a0802a1d00312c803c080139d2778e480320814a2b000130803c0851869000038801c19b240003868ac70019cb79738002602c33c005e04dbb0015e,
  0x8299950000ac841471f56c000a148b0000980488f0011816f260000c08077f9001de8802a0809deb00017480420807c31001770800808077b30101608022081549300144c80440afdfc001601e4680002080050b00304c8024081c17b0003d48036080078b06ad90807c08074fb00cb88800610aeec004250bf68001e04d6ac006c080570100036c800e08017e9000da8809608013c300133485ac260b1c01980801fd300110c80760800883002c88802c0807beb00a0c0804692edc40092080c5fb007c1080ea080db25002fcc809008021a1002734804608026650020708018120ea0003c08231b5000468800c0801e2b007d7080180841be1000060801e101b8c00660800dd50011588008cadab8000c080008b07f990806408671800d401d18001cc0801f0d095d78807809af0b10000188486080110500279c802683cc60002e0801b551707e48050636cd400040800a8113326c8042,
  0x26938003614c1a40120cb65c403ea21eb88006c2feb80001c0842ad90000a8800c080db11005190806e1bb2dc001c03b9c40006080001f08001b72148310060020670000c0800f7f04264880060805b0101500c801a09d9e8002e080280d056bbc81020806fe3002ad880e033bea8006a080183b00de9c80ba08006850045f080120802ae3074ea480846fc1140068084868f00005c808e080007f0351d88170304a9801420d6ca403600802b27000c24800e04c77800820801669288054805a08013ed1a2f80802c080040958ad28800c0803139002650803c08532e500003880180814bb1000958801008002a1021528804a091084000c12396400de082388700016080e228922400560800e27003df08024080034702a7d8800404662000060803e2300191480140a1cd4004008012af0ffbc4800608007ed00f5a080aa092cd400a03fb40c01100ee3fc0138,
  0x80067f657318805008010e701d8588034089697d000030803008051b9002c10813808042070028208116088234010636af08018c080019108002ab07317101eed413ec00340801583031a64801a0731680066080004749a36c801e22447000be24597c001408011d709beac804e0802e390005f080d0080269f004ef081d0081eac70000b08052aa07540006080006708000bf0497a100081f56500034088068000e01a5ac002408000a7080032901db3d007608573770001c8804287e4540056084c7150002f8811208020690012cc83ce082d18010e03b76400400801bbf029754802608000970a49c0807008001d3029820803c2ee10800301c8e28000204ba84003a080003508000c70847b10050080a7e3004b5081540ace18000e301174002208024f7001cc8808408009fd0ab360804a0802a9d020534813e080229f001fd080a608000fb08007d300f1bd000e08e7f8004808049690017f880460a4a3c013a,
  0x5b21f800320cfd1c040801aaa40264080081500cafc801c28044c00660800bfb47c29880260801fe10102348034080002908001a3168a5d002423c49c00480c20c4011c082d5e700022c81540800199029eec801a1792d8003aacd52c00420804d1b0009f08026080824f008dac811e24a2180024083c8e90000c08054080099b02a618805608003f109148c80c65a206002220884c2f00002c80700816381000e4c80900b856c00862923f00022080804100af2c804e3800003c85eb0c09808005cb8ae20083540b3796300000880f62a6fd4000c08ef04004625ed980002081c4dd0000bc80403f51840066062ef80018196b78008658b42400280800e8f0d7d24802403e04c005a08008f5002a90800602f36400680e30fc003c080370301ed2482f208038e10053288006100004f1cfc5c8006080346d032820802c0b73c8007e458d64000a,
  0xd961000b431f6a801240800445003480832c17f198004c0801381098b508020080016f307a50803011539000160923c400cc080004708001194a4edd00320801b370165288094080159b00192080080806947006b30804808007f703a100809c08007c90295a880c408006df003b4080aa1361e40040080747b00039c810e081106b00219080360802e6f01b7a480f2034000000408024f500cca880144e99d0001808013d5002a20801e080076d47b8ac80dc0800779208ecc8024080cc1d0002048036080556300169880ce0891d350000ec814e08016eb060b408224080399100818881621d37f401b630a1780024080df090062008052104154008a7664880096080098910d784803c080548f0004a480501d408c01ae080052f0093d880020ee9e4006408b63030000b4800c02403c004e08001fdd650d8805c080058f0fb65080466a49ac002a080285b00297080324f730c00126363280010,
  0x8001190e75c0800c0804903001108800c04feb0000c032c38001234aa5c00be0800565048f1881020800d0f0206ac800e1f320800060801733006784804817209c001e0809b93007d2080600800cb9142960802a144844005805550c003c11e23c00e001c2940100081178b00033c800608004fd00355880e04a703800600202b8005a0ab1240090080972b00286c80340800a39022d9480128881980014080021d0800377011dd100280800025621c008128022d5000420801a2d0343b48534983aa4007008000430b6bec801255854000066193a4002a08053630018608008080363b004a508034080005308000973720a90002050dbc008a0601d0000a084fd690000b48020bb543c004c08dbf4300002480cc912dbc017008012c102b5d4822003c7ec004a0801ee3001cd8800c08012cd2cdf80800a08007451f4b2c8018080223903d08c8026080e6150002b08060,
  0x8017cb196754800a0800b23018d3880120807f8d00c33c802044648c001c080792500210c801e08003b300b5e0800837c250003407ea68001208082cf010ac4800c023b2c004e087815b00009080360c495c0026cc35f800520801f1b030a2c80780bcc1c03b608030590a53f88198080035f07e6f882e66678540042080ae490001c8803c080101f1666208090080a9c10018c080080819b9100127080220800b150020dc80180808ab5003a4480148b5a6c007208204d9000070800c1f69a8001c0f3720003208000471a6104804208052db0027b8805281036c001e080680901f068804e028e3c002a08001e7080023308a3190014080038f074900800c080035b007c788100091d22f00001881e60faaac02a6772170002608000e50196cc800c080014b015214802a7adc880012080681700073c80780ef53c002e7f246800a2116c64048008101f900039c8042080107901b9608050,
  0x802c1700b8e88010080085f0ac6388036a20654000cbe5a8c006c06b9c400060802c3500cb10805a0734dc00ae080016f03a320802a08000a702441481a665d140053a083d4270000dc81bc06ad54007c080020b0cb604801a0293a8001254236c000c0814ad900091480763afe00002a0f4c1400180370ec003296cf98002e0bd0fc007e0801051004ec0802c0a29e2f000008806051df88008203429c005c0800d015da1fc80d805b1fc000c082e740016080004f05d498807e047fdc0078080bb09005d9c80360831d8d0004e081dc3bf3d8029e083dfb7000054808c02d73c00de5435a8008a08017b301b6bc801008e6aa3000024801e0800d550b593880060800bc3001fa480121b3c78003e0804d8300085c816801d1dc00e4299e84002e6623e8001829c71800de080071f002f9480bc0800da3058cf480cc,
  0x80170f0a90d480060dd430003c0338580018080102b0077e880540b53200044080011b010fb881687bcd4805620800d6900f7d480389716a400460800af1001938800e080684d01145c803608000e9158780803a028f14003e9ec9f0004609e4fed00000c80140803a27000fec801009453f900000c800c0800185048abc803c080219700e40c800e08b655b00007080120b2a6c004208033b9058b08816e0803a5b01312480460801bbf058b00801808048a10027908006080037706c72c80240800293088cd480080801d8900f304806a0500580026080013704fc24804e1786d0004608002e700a1f4804802cd2400fc0972e8500000c8116221bf0023a0b704c0292080f8cb004b788012061704003e0800029058228802208000a308000e302e705004406224c00e401da4c02c4080157f26ff24800c0802a4f0006a4808e82384800023c388400100859a3b00021c800e0a2c39f0000088018,
  0x4a8168000403eca00038080a32b0019708034080055d002b9880540859bab000060806208007cd3dba4c8052080011514b488800608135a900378c8066040aa000082b9df000300805d1300ca70800608115cf0019ac8012080083367ab40802a0362e400a83a1f3c004e080a6c100c08081ce08001c905ac2c844a06f1d0002808000650519008018080035500ed908036658ddc00781f5204001a8f43400094081fba1000468801e08011ef480f84801e09d6e000c608000a3245f7c80440875a400fc080107300975481ba0800dff06132080020330dc00220800b6f025848804803b358001201b5f4002001f6940066080555b00c77880d80a5da350000088010080021d00e238800607aea4002608b883b00007080600809929002b90801c08faa8004808000ad02254880300802ce306cb288014089331d000020813c0800985003c48820a79692c00620800d794ab5d0800a,
  0xb02b4003608001855220e0800c08149b700084880541ebc60000a0803c430005348074080170900ed44803c080129707bd54803408243d7000cb480260805b4b008ea8810208000d333641c8004780a74000c08001b1080069d0092ad002c01d38c00160802fb30393f080120800a7f00f66c80900800acf00b634808c0d26c4000a080026505e020818e3a10ec02ec09b004023c0800e7513cedc808208159e30006908066080a8d70001ec807e046b48002c08024d701ee50802a01da6400360800ceb0fa3308084607868009a9e411400680800359009e3c802408015670029ec800a6de9d8000e083d82500049480ca0805d470038b8802c11a220001e03a2a40024080004f080015d08e10d00340812c95002e74802a0803d19001620804e0809c5f0002f480660800125010cf881f20b664c036623fe6800204c4018003a09c6c0300000c803208003d7015f50802a08019b5003e3c80f40807ce5003e6482c6,
  0x80245f03561080a80807bfd0151e0800277482c00120812b11000a58804008208d90005b8807a080035b025f2481b4737e2c011a08000890800443038ef9001a0809c650012c48004080fd5100027c800808002dd093d3c8018682c7c002208010f3029bc8801a1a9fec007608007512029c8800661d7cc013a01fc7800480800d8d1bd74880b29e59d403c8133cc40106027d3800801c8248008208003c715c4bc80262c520800180803a13026cf880061e6b5c0010080446f00159c801808017c9000f84805440599c003c068c94001a074a38000a0287640020c3f26c00180845d1900013480421fcc000058040110007e4499940014c0e65c005e080187702b290806e374f5c00040dd28c0056081b6af000f20803408000890412f88152080823f0068d48124080b8c1009d4482c006d0b4009a06e47802b809c7f8006e,
  0x428f8005a072bd4001001da840032057e6000420800e1700152c804e737000002e080062f013764801e07480800a4043660000c08018e51ae7a8806627242c014208001f3013668860201a77c02500800dff00ba9c8012056850000c038148003808019db001b08801613407c0062080176300651880543a9f700010080008908000ef75e4f1005008024df0a95b08048080136d00e780803c16e278002a080058100c8bc801008014b10074048014081048900017c80188b2f940030027e44002801fdf400aa080a4590016e8808e24348c006808179590002b4802808052c30002c48014080206900295c80105c5e9c001e01b1c80006080631700029480b6396b0001542c902800f80fc8c800a008002bda10bf8803e080662900038c805202344800620802a8300852482c41ee09c02bc142ddc0144080132d3c999c8006,
  0x8f474b00002c8084360b14000a08007371dc658809636bdfc00ea08198cb0010988090080050913f5788560a7fee80036080224b005554806a0851e4500019881e85a6448012c1eddf000128438d4004608000670800095084e410012be5864000c0800139080021d00d8cd004eb2c5d8001e4a700c001e2749b00002231644003408007cf00870c8012080005309bfa0805008003d703c14080124e63640010155a6c00c60800295080064d00e8b10092080109322b20c80d208024dd0008a8816201ffb402680807a9300a82480f60a0f680006423e3400360800d81001650803801cfc000645bf33801f203b61c025e0800335008e6880422013cc00081ddcd40018aefd7c00280a392c0002080183500fa40801c0814699000b28802a6eb71c006e09b8d80064080e1bf00015080067d4a74008a42ce10000e0814b790025ac807e,
  0x8014cb029ff481f4082a34d00058c80300808c1d000374818a04ff9801ac080006d080007f43d001000a08000f105ad5c802a08001d308002f9011299000808997db000028803a054edc000608007bb47bc988008080501b00035880b40930f2100001080780f1060010208014711c26f4802245dba800261bc604008208005ad005d18805c0801e490173b080c4080124700124880020800b0300b0b480a208002f502a3808004086cc43000108804201a64c005608001eb74051880ac76b2100458080010d08001af00ebc100a808000a708003cb0982310060080009d01751080701bdf5000cc0830d5d000138807e08008bd005604804e080361103a560800c0d9c38002a04d19c001208011590c05d08002687ddc000a080c371000378806e7dc4ec011408003fb01934c80a64a0ec8001a0823cfb0000dc8036027e1800100804a6b0006188050080043f0538188058080594d008b98800c08000e507cb00808a08002f9017754802024430c006c,
  0x20820000e08162ef000e5c8024074d2c004e602e60006a0801c27008c9481b20800185013018802a17ecfc00f6119608000a90360c005408024d900311480362a9300000c01eca8002008728d70000888016022824004e080059f0b86e0800201c45c00242f272c009a0c9a2000140836ec900024880220800161bf93c4803e08004071458e88030085b5790000b880c0080004f08000ad326c99049606a07401c808000bf080025f015aa5025808756bf00003c803216e7e80034080dd170007e080960a90c2100000c8048081e0cb000c5480120804d0f0262808008081033700163080640fccd800300800035080063d0846a9000e8e60dc001e023f90005a08381b50001c480281f81ec001e4289d000020bdfa4003070bd0c00840812be30002b480e21e258000f8480950005408059db0007e880341c7b80000e0cee7c00ae080280700db98812a,
  0x29620c000c0800eb92a9eb4800408002f92a309c800e095780000c60e84800188bdf7801260803fe90132ec801e0800c250145108004329928003001d44800120a7e5c001e9c6c7801bc0800f59008a90829a080cca30076ec825808016f703330c819208e1e800487927f80038482098000c0800a7fac6d90808a770294006008fa7c007801b0c4001c87b9c4000c01f68c000e0801f4900b060807e080db550008b4801e080217d002f18801c2a3930003008005e7006bd080200800b1101a71080467aed7c006c05a654001409985401200807a6900070c800609c2e9b000008803ac29fc4000c080cde7000c0c800e08019cf101cf080c057fe90004e0bb654003617c28800fa01ff740002094d84d00001085fe080795d0047ac800203aed000724fb0ac003a01e37800080805c050003e88004,
  0x80ee0f0033cc80027072e80052082ab530001448026080e4710003288058416dd8022a0807967000454823e3d0098005c08082d500041081480809ce3009120802008001990717a0803008003b96be00080a00800335d4394080480d683001ce268674018608107990002b8802a0805b97004af48014023f44001c032fac0002568d900022080012500dbb4809c70c764004a0837b8900004080188a1f300034080040f2223a88032081e27d0001248042080075700a64082640812eb1000bc883280805453020f58803e0e7ea400061349e000c4221b0800620bbc040030080032902617480c6352388000408001a300fae08038056110001005b5f000da08013eb00496c809c02f41c00820803c85056b2080380365f000a0103590001e080015b080029303dced0006084bae50001688018080150b02d7c880540800053080041909fb710072080d1950007ec801a0800cf100ad78801e,
  0x800059080008906848100060827ba70001fc80241314ec001cbf7b7c004a080ff8b001a2080160800a8b024f6c806c089ab4002608003359d03f0804603843c00200812125000364802a7ca5f0002807f1a0009e026894011a4631300028027ae0001a1664e40004b9bb24005073664c001e054c9800c4080049d27984080502b3ae00016409194002404c83c00fc12249c000c13b1ec001208005772025d880c6a613c4005a09459db000018804202af840024080b91b00189c803009aa340188733d54032208acdd5000048809c622b00000c08084e3013038801e8f5d0400440803bd100805481fe01a918005ea8e13c00060803541001620802ca61d08005ac229e4001ec27b4800d001dad8000e8076940022080009702c11880560800fa70153bc80220800829001e488066,
  0x8001a500ba84813a0807ce500bdf88006081b3430000a4800a080215f0008888068080f4bd0068688058025698008408001992c7960801a08013270255f4802818e1cc00d4089651d00008c8028087350b00003c8014080bdcd009ca480164ed2f000241aa8b80038189b0804c018a998000c080399b000480805c053c18002e080a5770001a480a80802e3f00ba0c8050080d17d00130480e8080018505652c82ba08041e7054cc8800a0804dfb013404803c08014a101b2f4802c0812afd0013dc801c0800b57179454800c0801b4100249c80b6171248001075343800862e56d4001081b7e400300dbb04003220cfc8006408001752a99c08020020f80003c0802777000898801e03832400161ae620003c080832d0028f8801e08003476ba1ec804e0802089000a5080ae0800fd11862c480620800ed50069b0805884378001c2952f2c01ca086f4a900003884242eb7200050,
  0x46053402f4114b74000404218c004809947d900000c803808223f9000f648040081b1210004bc80ce03c64000ae0803edb0138a4815c080374900967c81661017600084197f880002105b9c002e08041bd0045d8800c038ee0006208004070279d4800417a0b4001a08004bd0c3fa08028080130d238110800c083cffd000108801213d724004a080007f080013902ec410058080003b062370803809a96000240873280334080314500051083aa080234500203c801208d7e801063a7e440006a658a000a20804f4903e88c8036085cddf000090802c0cddf800100801b2318c2b8801e072b04004208005ad021408805a0809e8f007a94800c877194004e2e4cd0003c02a7380026081a91500018480a2080040f0062988030b3ff68004201ec2c00820807faf00c7e080300806c1900b4c080ce432d84004c086dfbd000024805008040eb00b7dc8298,
  0x56f1800a00801b2f02e51880800891380016bbacc40072080333500a218801201ad3c004208055270002a080ba0809151004a04807e08047e1003ed0807a08002e7008f2c802e47d660000e103bac00fa0809581000db084260800757006bf4801404d0d4005408069a300041c80f40692dc0006080016f00ae00802a1c479c0098bf207c00f6098930014413a2580048406148002208000b5080013d0157ed005c024f2c008a0392f80016080003d0e4e1c8008086915b0001dc80640811cbd00149480f00cd254002408007e10926ac80e40801d0906114c80088b1b0400ac0826d2900098481320800ab518c618824e0421c4002802840400020801a931f9a78802a08000bf027c74801c08023d50b2ee4800e1d7a70000a08008c300528c806c01ca4c004445734c000a080e0e3005f28802a0a584c000606ff4800200800c4106597881ce,
  0x369908003408002a54cb960809c0740280054080222b0008408024d078c80036048d740024080841100314480560d7588002e0597cc0018080026510b324800e09863000dc0803bc300055882160a6c3fb00000c8002080021d0326f880181e02180070080017f76d0b8809e08000970375d4802a0800e8f02e01880040800c7325146080081f7bd0002e0aba6e100000c800c081643f0001a4802c080d4950026cc80a608017b9005898800c083d6db0000608020087f82b0000208130081393100030080380819dc900011084f20526fc02be1e1070003c51ef98002453d9d0004c08c1961000018801e06890400060802ab9004fb0805a0806023000744803c455fc400202fdcec00c60886a800180b3bf45000008806408002094e22208096085de57000054800e8de1e8000408002f9068d9080301862d0004e0801c8d02648480187865c4001e0802c17000cd88008,
  0x800bc3004cec804e01ba38000652bc6c00060a5a80002481265800320d474c004e6e6db8001e0802d49000f4480520804e19018d08800e08004692f5acc810c0800ab521f03c80ce12377800065e49fc005e08005c901c8c080fc0800029929e3885701f31580168129258001267d96400080800d1f01c594802e08001c910ef488032080049d53aab4804e37cb6800780800be924cf88805202780400083c830c003c080057700fed4800a08008230202688042083c9c100009c80ba050ca0000e0801b6b07d5c480520801525081f60808c1da3f800401066f8005a02dcfc001a20bca0013e081aa070000d481861178d800d80804879000688812001ef9800ac080e25b0003f0804405c7280186039b9c027c1708940052080009d080035901e5a1001e08003f5375b7c80320801d1b02af8080040efd180036080669700177c8002,
  0x6f2b68000e08203810013f48070080006505dffc8008aab894010001b36c001808051230096e480023d23680048081e94d000818803c06886002a60803001001d74804e0801ad7000c98834831bfe80258089c4a300009880ea0b71fc0010080033d00d104802a070cb0001e089f1b100003c80a8080155f01d0948024845ba40030080028d01c17c801e081c5df0009008048182f70004a043c94005e087c189000060802406dcc8001acd000c00060829ca10002f880464aa63c008668f500004c0b1af800140800097080010f080fc1000404d2680012080103d2cd20480982470e4001c080142f009f548066bd246000063e18f400682f235407bc0801f49005164809c08017a5037c1c803042706c009c14b5d4001c082469700009c8078080121f00a074801a0800d870212e0814e034fd40012080028d080033500c4e1001e080071f00b6948018,
  0x805ed9011b088012485e2c0002080266f0ea07080886cae600014080080f1448d8803602002c00640ade74006c0b0d24002a57e32800d40869da30000d080642af318003625d3c401d608000e507f4f080d608006df13452c833e08083a7001a38813e0801c550020e480340baa74006e031f4800dc08005f305ab108020082457b001210801c02c1d8005608198590015748022081ecb3001728807a14a3940046080015108001bb090559009c9fbcd000da0801ce1021d9c8016dcf7d0001409f038004004a7780018082c99f0001f8806e02fd2c001e080005902fcc080660e635c009a080005306f8408060080a5e30007808050051fe0003008001c900c280848a080a72300a53c826a0305880146080073701b46c8004080536300f3cc800608001eb01c1b8803c058380002c080028369f4188024175ea0002e0800dd35ab2d480aa03b5100004,
  0x80658f0002ec80dc086971f000084805a0844ba50001c8809e9cf3ec023408007450795448384080094dca1d4c80f002663c0010080008b08001851279ed005408ac3db0000548072325e30002418b478007e028bcc006c759384006e290be8004001a148001e17061c0042084d680002082f9a50008848048080156b00112c801010974c001e08002c5080031d00b3e9005608063c5006154804e08007eb8f97a08034080721700508880125907e4001408000b305818c80340311c400180800dab002c0480360802d3b0079c8808408009c7007c20812202db8c017a08007133c6e68841a1d94a401320697f000a0201c90000c0800923075eb88020080d549001178800a0800e5d0015fc80120800a7b167100801e08000f102d12c80360994855000018802408005951c9ad0800822540000181ac8d0000a08018df00942c805c08610e700002c802e0882d33000078801eae4e6c002a,
  0xc81a800060802c59007ac4805a4518a8011c08046c700062084a24e705c0068080065b01563483d89292cc002e0321c0000608013f9003edc80120800199ac88108008245e00002208255f5000c9c8024080075102394c802a080049d7622a080261b103400d21d5d30001c0e950800020800b290874c4801208015370112f080161d97b4003008002091b82ec804208059e3006b40801a08012cd0b3b3c806608001af304f40803a081d40500021c8008085bdc002408020ef004d5c801008006f751c69c8032080ac450002308066084278d0000748034789b940042a4b1b8002a0802d65003f3c801e0800c070095b88008080026900d8b8801608012d118426c8002085073d000358801c0d21b000f2086d9c90000f4809a08069430003d8804a607dd40082199800001a08011ab0026cc806a0807897019008803608787c000e0837ce100011080603ce7b0007208c56c012c,
  0x87ecb8000808033250134d880660949c5f000014805e06447000ae0803029002d0c8002080067f6501d0800c074c080028c328380048088fd97000108806834f778001008003356367388014075460001008006790e5ec0805408405ad000138808608006f700832480185974ac001003cb34002c0f2bcc005a0805675006b50800a04fa94007413c0ac02342c5564005a8907e8004807e998000a081773b000444807408005e700814c84da022388001c080002f6c0660805a04acf400a8080330700060c801808001af17dd4480120802351039738805a0800935002cc480c8080385f006cac80400800b11018b4c800e08007cf00242880060801d6903229c802e080a52900c3008018281490001a080dc6f002b34802803cec4002a08010f300a87880081798280012be89f400780801475044e848028038cf4004208000e5138c00802c2f0de80028,
  0x803067007d34803e080052f0307f080781ed3400028080001d9ff6f0803c05df480014100010f377990800c0801d9f0008088012080043f14d7dc8046080175d023e38800e0da1d40004244b0c00500efc8c00180805111013d9c851c08e72ff000014800a0fc378002c02e4b000120800cb304473480a603cd80001e080082300516c800208002cf350d4080ac08100c30001c8801208122d50001a4801e1ad768001e135984002c18040400880800b2d012da480180f4cec002428fc44006c279e64002008046b10007e4802808002f5080048b00e7cd0122133e4000ea2cab84001c08002ef044eec80aa03b9e0008a0800fb30024f48016023d60004808012730102f0801208299350000cc801e0835a29000510802003bf9000040805a1300a008800c0823ced0000f0800c111ca800780800b99030d0880062c2efc001a29e0b802a40801615003fc084ec,
  0x93836000221036ec007408031030060d4802202ac90003c0823b7300010880600824faf000b28802c08472730002e0845408053990043f883cc257160003e080166f032bfc801c080f91d00162c801a07b5c8002a1dbbf400340802d61063dd480260854c1f0000508036c8fc8c00600848ce30000dc800a08013c301c110800c627af8000608763cd0000cc805c0f170c0012b60930012c08035b7005968804c08003f18cd300801e080001d250a7c8006080028d01597880140803aa900965080120baf5c000c08000c701999c800c080359900176c803a1fe07800480800305195828806c08376550005a0803216725400583b36c400540a77fc00d2080011b093f0084806bca0002de08000a703605c802e61aa18003c08175e1001110805008035c30010d08024080102b03a5e880340d22a0000c05bb7800360392ac002004bd84004608005db015bd08012,
  0x806cb3000d7c802a158c20002e08020770038f480080b489c002402ed14004e08097330015b0801eb3adfc001008044db039eac800c080022d007134806808099cb000c7c804e0241f0007e08610930001dc83e208005110360f0801a2715d4000408006d3002dfc804e080080f60c7c8800e08004490253ac82260801181055110803c0811abb0000d8802608d5df100001c805208090370002e8801e0801849001d3480120800b8d00cb28802a051cb40062135c5000fc0806179000d1880460826d6700018c8006a6fa4000860530e4004c080074f00f834815e080033b5ab360810c080f87700157880ae15b5a4006e080116900fa1080ac027bb80008d573880030083f0410000c880460803edb00047480f2157538020a0804c73000de4809c0802c5708267c80d60802969041b2080962ef164018c0817eaf000a8c8050080735b0072c480182535bc001e080311900c7f0800a08011390675e4800e,
  0x80c6130004d8803c82d93000b4082d46100020880540805c6f00872080040fed180060080060701e1088038080872b00264880b2231cb4011a288930005c70e6e80196021d8c000608003a905586080da1f48dc00760801a17007080800c39a6f800382f1658008e0801c810040ec8008083a217000224800c0c6ee4001e06cea8007c080143301c0808044080aee50063c8806c080240b0118a08216098056900001c80280a07ac004a10709000721bf35c0010080078b09255c801408008f5013da480f4369a8c011a0801f510d1ec883b6d958d40112a534c8000c1d5920006204f6f4004c0800d1f003e4c801e080397900c618800604b30c000808009ef096de4804808015b5000d0c802a080c91700833880d0414b28001401c340000a9f441c003c1f244401a4080024105f9c4818e080b98d000790807c3595980212,
  0x8011d704b264804e0800cf1005a4880083257a8001e2fc68c000a08001e701a56880300e5bd8001e0804faf0009fc80d8080db3b00018c80060b1a800002023dbc00708da53c00a8098ee9d00002481f4080d08100014c83a04a310c0054100a6400088cffd4004608009f50080a080380819e890005b0803c1eba88000c03dae0001287581c00162a03f0002c046a98024c08038570050e0804663afbc0146080269f04892880703eec98000c0fd4700026080cd1f000dac8046d75848000c0800bf53c3060805a080049d02c9dc800608016130a07a080060802a2f094f7480320804bcb00913080781d1e80005408032ed01ca3880160800125026d548174515a2400c80809cf10001e480940a3e6c00fc0a0565b00000c84083706bc00500800493007ff480060800b992952e880120807b7100287c803429f07c00260800be103bf80800c,
  0x4eddc00220805c8700f6608054080016f0e81888050080296500e168800a0801a2d06432c8030080474b02c394806208002cf0c04a0830c5201a803a20adddc00227934400006080efdb000534801a4000002a9208cc04602b11c006008022e5007e54803e0e8b68000cc3f02000100803a79001e00801206563400481040dc00021b5528003a36e124020602bb980066080cd5b00017c809a08002e7008358800608002f944da2c801e08005650bb080801808001b708865080140800bfb001cb8800434e1e0007e081fe5b00011480502cb54c00284134b4001808132ad00309c807e0a774801221381dc008a0c5e7000fc19b32802ee18463c0144080006131894480d2061510002808093f7000c60800e08016a9031a0c804e08a847f00002881ae1ffbe400b63b3a200048052a5000220808be1000a44803e08000fb080010d0324b1005e,
  0x80215b000ee88078343ea8004e080415900b4248050080092b003c04808808001cd00ac8c80ec0d256c000a08000471de140800e080483100104c800a0803daf025dd080143e3ba8002403442000c60801d3501bc04801008001d33c870c801e08041110105a8800218fe84005208053e900d7d0809608009f724a6d4808a080d2e300537081580800061032c60823a04d2f401aa080033d00692883a02f6bc80066118dac0036476820001a0427fc00120800e9b02a188800a09a4f4007408000e9012f4c80360e012000227fa5ec001a081b4ff0003388036080877f001a24800c9d2e8c0118080028300cffc804a080201b019c608028080bbcf0009308002083e75f00024480160800b9b0037e080245654b8008c0800c2f004f008018d18970000c09842800100800aa900c198802c2feb40004608195df0002348152080146b001a5082140803d9d01f9688116080baf1001e44800c,
  0x801fe10193b0807801b7e0001e307aac003c08008330021e4816856e5e40242bd6178001e08008f500ecd48060cc4864000c0808ecf001a2c8096144128003a080abc100140481ee08075b90014a880ee01d7cc0030080181d0037a4805a080007f08001fd04606900180e78580008080ff8f000208808402441000a26b090c00fa0378a800600d7c5800020899ef90000bc801c082f8c00260800bc31f6d30808808010f30027c0802608007eb257df480dea3c73801e60800083080026917d9dd0036080127d0f4b808006080788500079482160811ff900047880040803d9700534080540800ec3005598800204cd3c0004062d9c006e08003a10088f0808ebd3f6c000c220a04005a0243480024080210d161b80804208080bd00cec483c828172c001c0816f6f000474800c85f25400240805e570211d4800c080202d00740480a20800a2104d7788026080016708003a90184ad0022,
  0x808bd5000ac4801e08017b90994488034083ac4f0006f083020424f4037e0800191367330802e8d8b5c001a338420004008000c502cfa0802608041b70023ec800a083cf7f00060080800ec90000760800be101ab1480202e7da40046030318003c08001cf080020b024bd100c0085770017c0324b8008a02a6ac0058179754006e082697d00080880240803c7100ae7080102adf500032080b747005564802808053470229d48030080560f00033c80cc09861c003e285ab803b40802d1f0046c080b4aa1d2800300806a37013f88804619619400120b18e8002a75cf9c00140f58840046080629500b04080c067a64001a008000b3082a8080aca4ad0801ee0302a4001c08085db00144c80743667840040080da7b001794802a46555800243d3a1000141773e800d203a28c004608013bb0057a88050080a49b0028788004,
  0xb827c000a0800115038ce8801e1d9c64000c08006f100b6c481c28ac4e00732081bc9b0001d4803c08002f900804c801408046790075648018084e7270000348018061ffc001c0805071000f3c80320267a0003c0800fa10011088118a9a6280014bc06b0000435aee8003808025190145288030640c78001e080188500672480640621e400361090080014cd77e0006cb96c98011832b068005c1593a0000604ec44002e3ad5f800140cea1000407198b0006e080c659000614800a080201103012080e60801727021794826e0c1458048c0801b651c69e0803808008cb020f3080220801367007f2c805408005ab03c72c801408021f50052048006080a2430021d0806a08006c51546a480200812efb000644806409113470000248024080063d1f784480380803e2f0611b4803a5154d80168020cb80008192c38002808002f90563888002,
  0x3c0c4002e080a0ab0016f88012080fe630046a4802c0800dfd08f9cc8034a20cb4000802fe8400420804135006da0800a43a70c002401bbc400d81ef1a4008a059940003c944088002c06e3f0007e08035410009a4801608011ef05449880020d54cc000c1e5894000a041f58003001e768001a08012af001a5c8060080e6ab004c6c8012080d8a100016080820882879000024808a0801b3702ee7880180801d9900256881a408000656b6a30815202488400f008897170000bc853226ce680042080043f00a8548050080440b009b0c802e01b318001a0800167180bb4807008038dd0015e480600801ab1004e9c8014a935ec007008895b500012c800e09c0c9d000010800465ca78002008007f7025738806c08002a5005ed08018855fe0001c080b4c7002e6880189043980054080008b01d6d0803208005a700c124802807ba7400ce080470f00070080ba,
  0x8001a30fe7f0801e085d67300005480300805fd5001af4803008019a900d9d4803608001010162a88038c20278010008003fb055d8880e009b76800a611304c00140b346400300802add04a594800a2fe230010241399400200803f7d006274809c0813f6100034481c27dbcf0009a02f3c401e2080289700245880220fcce4001808011a70f7eb480140809445000994802e080023bbfece080422798ac003608004bd00cb108068080049312d760825e09c3d4100001c82260831735000288802a0801105010284801808001bb0f1ee4803604f0f800202327d8001e082060b00044c801808001750296b4805e0808189002dc0800ed18fdc00b21f5cc00084030288010208094e100038480c601db0800b626da5400220489d80054080009d04797080726f3ef4003808007eb004b948090080d1b100386c804e080021d058fc0818003b44004ec08007bb245fd8805a,
  0x8006f702d3ec800408204970009cc80205750bc006c080030509917c8016090f6000c60e48c40006080a04f004608801a08007ed17c5b4800a08015bb002d008066080052901f58480ba0801ddb06ef4082c004834003fa08004bd00cd8c804a088efb500005880967ca6bc001c03f75c001a4aef60000a0debc4001826ff1c012008000a30a28dc80de080881f0035a0803c059568000c0807aed0051f0802c0eefb8002401e530002269590400380c75d4002401bb84001e080103d001d38801c08001990192c08020080015d08001a3048801015408030790607988002086bc8700019480c608074390014c88264bb9f00002408009e30238a8801808029830060e8803a080020901a784804e100000b8fdaf88020080395b000578805e1dcab400328284280028093c18100001882240800acf003380826e0e232c00aa965f9000f609a3dbf000014805804e8ac0072,
  0x979eb000d6230f3400060803df300d9f880320800035797f84803a080009d029100801e0814959000714802413ff8c001a080095f407978803c080036d097e50807221921400b20800b5d002898835a080086900201c8002b8e230004e0862eff000154802a27b1200030c7e98000a8081ec5f0002f0801e0474bc009a0801cf3008c4080ec080159b002278820214e80c007e0448980020767ed8002808072190004388018377c28005a09aacd300000c801416924c00f010adbc000608000f104be60807c080a20700031880260f8dac000c1000a1f0023cc802208003cb00aec0801e080092f051f248096080ceed00073880b4021d5000320a168c000604918001d408031b1000e1883c002cba803b808005652b42c88006090801900003c804408034af00101c800ca6ef8c00180c2f54b00000480643a3f8c002410000710a6a7c800c132d8c005c,
  0x80183704b0f0800e080006102b04c805a04b9a0003617d08c002a01bda00028082c7b9000a5080861f17a40438262264025c03f39c001e028fe000180800bc3001f50806008003130109b0802a08a7fc90000b480140800b9301705c807001dd3c0020041ee40024080044905837c81e05799dc012003d094002e03dad00036080115902037c80147804f4005402581c00461b12d800120807d6300297c806608002f90b9058803008003a108d2e8800c08017d517fa0080b0080033b08003fd005c210004a030c8004408004bd168410806c080047f0091d88004080373f001b90805a080206500c504806008000c77bafa4803807de7c0210ceb4d401500802d1d000b44805a080083f00306880160800ac1001554801808211a90009fc8012080771b0039188012080079f0479648072085139b00003080420800a1303da7c81442b0704035c08011d1001ad48010080079d3946bc806e,
  0x800313015eb8801208007550f924c8006080661d00046880020800b9b00143c8064100003b1753a480c00802fb3047424806e0819bb5001de080ca0831e470001d488a204967800640835c530000c0801806f2d000780482a000240af818000608000d31a4a8c802608217e7000580807c080045d00e7a880260800bc3004b8c803a0806db1000318801a081d34100064480240a0a14001e67bbf000540802a01011408809a080072700228c803608011a100b0288008080860f00dd6880300800cbb0033e8800a0801c1900bc0480066580c80026037acc000a080309500055880480802383009f7880920391ac0012080337300170080b810000530b4db084800ee83001be02bebc00ee080003b059208806ec8398401aa4dbb68004009d87b7000018801408003f50063a080420800fb30fdd6c80060800b1b005230808208007e1023e74804802c0f400300906b40084080517102c9f480080804a6b035d7c800a,
  0x8000d30216848026080079f029c20800a081abff000dd4808a033288000619335c002608396000580800a85009c90816208005a745404480aa03f5d8005843b6780066bf21f403c81175b4008a05b56801bc08036310056c080a681603c0116dbe068001003cc48005aa705740008048694000a12ef100096178794000208026ef000f20806008002c50cdbe0806c0802ae300cfe881c608029a10340a4804e0802f7d00d3e0800c3d4e98001e080060700312c8008080726700eefc80b42ab50c00284a97b400020a91c006b408015bb0027c8802a083754d00026c807c0800b2d01c104806005dc3c002a08000d36071e8800808001a300eee8801208f2cb900001c800c1b86540078084176500010480460800151132270803e0800c8308d14c8066d0aca8000a08006b901716c80c808048970058dc80041c719c001a0804be50034e88028,
  0x801a2d00fa14808a08002ab2fe3688018080125f0018a880080efb2800346e4a8001aa08011392c23d48014080076d005a1c80240800dcd029744806008007b52251b4800c4a8de4007006e70c005401b81c01582ec904008e08016550c0390801a0800095080036d02272d004008012c10762cc801a02a8c8005438a20000a80a009000660801b3b01b08c828e0e403802aa08031c309897c8048068db4002a123210001a0802b4b00689c80481800007513dfc8028187bfc0008a3555c004e080032b0137f08048080443b0305c0800a080078b3866ac808c0a2fbc0040c7d13c00a80800329080048b011c1d00660800959004098807e080008908000f102b23d00a808006fd37bffc811c047c5400a0304284000c080029501542c80ea09d9f800c205af2c0156041ff801120693b4000208008f90145f0801808000652d904080d60801da500174c801408001e7021a7c8040,
  0x80f409000288806e0dc7b40052038388002aac24ec002608095e300872880780800cf70acc88801601cdac004836d794002cb06b7c024a080f847001320803c0801b2f00c8e8808608016190012ec804603eeb0004a080cde5004294805208006850025c8832a0365dc016e08c3fbf0000788086056e94007687dfb000420809241003c84814009391c00ba080016108003370171e90006080253101075c8018c77df40090184574004008006d30beddc8098bdb62400227d6bc80018080010f06bbf880a802b458007208002a5ad094c800839cb2400840800529080061f004785007c0c3aa40068542074002e083932f000048800208000e30590ec803c2d283c001208007ed0cf028806004e0f800400800469003cd8802008de60100002880c008038c9001b888078d66fa80030160468007c08009890115e080380800a63021bb081385582c00382,
  0x162988002e2b746c0014080041bb5e2fc80220807dcb0006c0804458ec8800b808002bd0c8b98801a080ef2f00229c8016cabd38001a0800a9700cf1480043b0d3c005c0800d13004b9480960a35b800ea9cbffc001808030df020e24801208000b31d61e0802808003e500af508014080038f0c3de88084080076d0f9320801c08000c5048a088032cfcca4004e0801d9906bc9880341795800090080151f01f9e0803803953000d03ebad0005608008e95df4cc815c08010390090bc802e31cb90068c0abb18000a08001bb00a434807408108af00017c801607af100074080178d0104f88018080071f25a5b88016083a98b00018c8062055088003ada7d5c0030080298f004b9c801e027be8001e080db17000ef4802a0800151730b18804808003fb0a4dd8804408002b313f330805825c26000380818c35000670802803ada001023e7dd4003c08001370513b48006,
  0x8047a502d20880700b34d8033008019ab00220880e0188ee8001014d37800025acd3c003c02b4bc0018080071f04396c800608022ed08476080040800e2f004d88801a0800ef9003ee48048081f9bd0000a48052080011b02bb90813e1affc4000203dd50001208016eb012e748064128d0c00b60834ac9000778811208006470ac44c81fe080123100f28881740800bcf00375080300801c2700dbf08372cd10040008082a4510008cc8024022fdc002408000e308001b71123950084296bb4001c08010bb11d21c8014559cf4001208020c3001e20801836f2b000122b689400cc080315d00604480467d2b1800386f9758006c08000df01b5e080060802e5b00500c80240d6a9c000a1aae2800180cd45800ae0800d0f001614808c384d6c00160800bfb16e978808a08786402fc080114501860480760800257328e30855ea9f53c00e403ecac0032,
  0x87500001c1f7d4800500804ce10014a880ac081a94d000c30804e0810a6f0006b4800601bb8800180470e80036081afe90002048050081d75f00075480106c94bc003c4a90dc0054c5c4e400320da84800582e4e38008a0801e1301ddb480aa0821b7b0000b082080804897000ae0807415d13800780801d21000da8800a080160f006b4c80a408003730056248040080224f00f57c8042080059905362880ae080e00500045c803cd66434026c5f2a1400ac0810d110019d4800608025f7006b58809608003ad006fcc803e2277b000c608031a900094c8082080080f004560803edc730c00169022c80038080006b08000b319f9d9003a080260b00642c80b6957748006c08011f51493b080240800e8f6ebc88801e08001f7080021d01be9d000609d1c004000a74c0003206c154001c08038b70441b4804201cda0002c08015411469988016093f5400180801e2b014dcc807a,
  0x3d05e4001e0447d80128080010fc926d8803607cbec00640875d7b00005480600320dc000c0801655006264804e03219000020800fef001d2c80760800067080009d73e601005c04a2a8017808146b9000108817408009f7007ad080cc0941bff0000188114109f50037207d6dc00382ae4a4000a2217d800320804fb700088c80240800fd3004b5c8006026e3000ae2abadc0072083675700007080c40800427c1696880360231b4013a286b98003005345800720806d0d00069480d208013ed003a00809c086f3710001188076047c7c000c0800e8f0cb73c8030080014b6b670c80d8a08b9400601362e4008402031c014c04efa400642d2a54003608010250269a0800269a30c03de080223913fa60806c080565f0002c880340c80a000360d185c00260809025000a48809c594d30019208034a500097480ca7aadf800bc,
  0x13f8f0003e0801c1900d7ec80540f3154009008052a5007b7c803c080033b004bd481140800c41018af4803419ad0c00c8083fe9b0002bc82880360940052080291102f1c0800c08000ef08001cd09fac9001e0b21dc0048080276d002a3c85420800f430015b8802808003470281b8804eda106c001a082ce49000058802e085674001806b604000602a120002ac7e144003c064344003e08001510800209046389001227f73c000a08001cf00ff60804e080748d0003fc8008a3187c006008006490a96c480120814cff0004f081140800b570057388028080022d08005ad011209035c08a220003c021238003c0802d65002150804c080017b080019103016900320b135c002208006170390f0800e02d5fc040e08018ad02852881982efe5800d80916a800040800049080010d234e11000c08016cf21a54880480800c5f2ccda880129a3d64000808005a71352b4800a080520902f520805c01e3980022,
  0x4ea1c403663338d000020b5cf40066080146b2a446080189fd390000a9b03f4001808000ef00f1148006598aa00036045a14003204f250002a0880b9300003480cc0c34b40132082ec03000980801c080023b56c3e8805608032c9002a7483b21fde3800723d27d4003c095240700000c8032b9114800240d10900030080021d0194f0802a080310301ab3c805a308098003001c0b8002e41688c002c16f08400580804a4100092482ca4311f0002408000652d83b8800204deac001e17736800700984c03000018803008003a101b888801e0800a7b06e61c811a0800b93024df8810a0d3cfc005208000a30dc380801a73ba3c0040087db03000024806e545a5000d008016a90e6eb081940800a39006da8807608006cd62a20480780800ec301ab2c805608020e30eaaa08084080023b07bb38808206f6e40072313f500030,
  0x80177b001a6c8046082a4001b249bb44007e0800223025460805e080022d09c87c802408008531ee3dc80180800709106374803202579800520f882c015c08013ff1334dc80660809ab700c4e0807208049b500144c80124ae7b80044080007f05cad0801e23f79400661a0078012c080068591885080dc10c0f8062c09323e9000020803408011d7004188803008016970031988008080025916cbc8803008011fb000e78802a29719c00280803437004614802c082cedf00029c8036080224b0584008004280f3800420b6e140018243ce400620800dd500a780801608000350d503c80ced6eb4800a008006fd1cdc28806008009ef02f35882ae0802aeb000604801808018e50358348082080010f0c9ac88050082c8510000e8807e3afd5402081d31fc002008a47c001c1cbdbc000e08006c517e1f880285ac678006213145c002e09923f100001880500abde8008e,
  0x394824002c5b21f400be0871063000150806c044b080174080068300a3b0802c0a9708002a3e7f4c0030080473900056c8066080013308005ad014f7900040aa5b0012c08006790351a8842c0804d8d014700822e081bc3700083480480800ffb0068648008080b2ff0002e4803c08003f102cbdc802a1625c80028021168000208003b905566c801e01a8b800100820659000078807a080017b00e13480309b3ffc00c006f23c001c83ebcc002608005f308315080100d94d001400800359a6b59080227d7984000e08035d5013c10806c178dd800d6080032b0568a4802608006fd5dfda0802e080908b0014f48050080042508005ab0092e500040824f2b0001148038114bec004c0802c0f08c99480320eea5000060802d71000f648018a5ed4c0060080a715000334809a0853aa90000c081640eb8e8002a080128f002aac84f202114000340e45e800680803413056ca8801e,
  0x80004f044f7c80920800be9290fd881900803c3500d158800e12f974000608001610417e0803c3025b8005408020290af8408034080134f00598880500803f6702dc08819e0c6ae6100000481140801ab90b3f9c80a8082470300018482fa080001f08651080cc01cb68001c0812721003240800c02f5980036080108504fbfc800c08006a1042c0c803e0801bbf007538802e281274000e1068d00016080a5c100138c80424d5080006c08019b509a788801e0917040084080026900fa148252025a4000a817955000021c648c0030080152b188b248042080026bb57198802247cacc0302080100f0043c0811403d618034c0800b9909eb80802a0804bdf0012548008366d9c003c080102b00b78c8006083b7bf0001a880220e5494008008024df03857c801c03b2ec001e080803f0029a08038080102503e8d080041a14c8002403666000440802e3300f328801208013d5080e948028,
  0x800a6f19c220801e0cc7c6b00000480040800b03007014806c080024105a7bc80a27acd0002180806b41008170852c08c36f100001880080ca7d8003c054b50005a8224cc00040e5adc00080806f5300acb480060792b8009019904800d80808f4b005c7880102310a800601be83800120801237002a3c800c08337a90000b4800e0987acb000010809a14865c000ccc9b4c003c080011551a284802a34b438006c0401a000e0080028106f8e0818c03b3f801a4080003d064000801c080015d2a11e8819205c01c00022e502000c00390a000820800977214aac8036040770015e0808f53012914802e08047b100f798828a01fcc400d00800bc3830cc48020082a3ad000d04800a0804ec101c590801408058a900f0f8800a0800959cf651c800608001859ed6a8801e080a05b00021c8012080524b000a688014092cd37000040806a035e2c000e08100150008308082,
  0x80028dce389480300800c11001dfc80244f5a540012080098900a2e080283366f0002a3179ac0008091331d00002c80305a8584003a081753d000f48805c08000ad08000c146ece100fa0804c9300056480c008001cf02e85480980800f7f01978480be0800edb00510080324eb47c006c51f154002e08007bb01ad4881220803299000be480342029d400620635f800100810f57000c788230080009702e32883b49dbd70000a082de3b000a44800c08025cd0060fc803206188001f208020ed06bf548034093edc0080d3288c00100b7c9c004a080302303028080240249680016352f140044593f0c002208000b50bdb40809c0953b80092081eadb0000ac801260e9c0011430a6e8002e080098900decc80062692b0003c0800f6b001e78803008000651bafc8803c7d11e00036080d7450001ec800c033a74006011423400660800ce50058508038,
  0x229a40012306ab0002a080576d02ba1c80200800d8d0017cc80649a1bbc0062467950024481fbe800240829b150003008036080189d001794807a087a47d0000208022080006508001075eb27d000c084254d00047480680809c5f0004e4802e0800c2f0017e880da0a99b400969761a8000a8c964c005408021c70449f480242297c4001a032e000024db2d380396097caad00001c823a03d2580082080050b080098f002e450018c49d1c0062080010109d8a080461523040012080e8e100015080660800ddb0497dc80540801f9706855c802418cc8400022df5b0002e080009d02ae4c8042115050004a080214f00a1ec80100800101027b048008059224003a0417a8007204abd4005a0800f0d07560080561d79dc0040080377507806c80440814321001294801012f59400361f83c0004e36b1cc00e402fb140096293a900002,
  0x80410905724c8014ccce3c00900a62a400361a9d68010608007f704a9ac804a9307a8000635596c001604845000b63dba9c005a08008ad02f65080d8047860020808002f5080052700be51000e30d184001e080a88f0002c8803a0803be1027e04801e08005a7060258800604f56c00720803c53005358800c080e257000240804e20e7c400140801b2502716c806008040f7004cb48010080408700d91480860807faf004250809a8f9214003c0948583000024809e08001f31320b8824c0847c9b00007081f057c090018e02783c004c0800cc707239c803e05de8002d0426b200018080e68d001250803a0800551027654801e0dd10000203a864000040715c8003c054540001a08000e501f60c809a0800199014d18805a0802875004a348018080049308f004807a2c110000100807e7300a6e0800c08000b3026dd8800808004c706fba880180806dc10053c8803a,
  0xa455c801021d962c0016082d4850000a8800e08e90ab00001c8010080244d00e79c8008025bec0280081d6b7000144801207c8a8005a08000e901863c806c68670c000e0805e0700c79080062cdc2c00100800e2109555c8062c16e40000c152738004631475400c20229d804300889e19000078828a08001990e755480461bc588002a080222500681c8026080041b00f0c8802a080e4c7000374805a08006b9099fd08030ab757000041786680006080048b65949c80540805d7900a14c803c05dcfc000e0800c5b009d4080d208008231c4d04806465b35c007808001d3364434816414b2ec001e1db120007c082344d00022880d8069af802cc1050e002e2020b6400dc0801297009ffc807e082996b00010880060879f0300012c80182fcacc001229e06800566312f400280808fd50093848002080011501c408800a32ea4c003c,
  0x80808d0001d8802439e9f0002a2548f4001208166bd0015b883ac08000e900fb40802c18ed28004608002e300a65c801a080017f0cd07880040803b9b00f360802c08027b3012f88801e05858c000a092fe800780362880054082fb5500006080b0080006b08001b7021b81007e1f9d24037808013d90246c480964d3968018602fc2c001006317400420eb9c80024080090500b3108012080017508001cf00c87d0018080123143665c80140835f8300005c801009f5fcd00000c8068080108704a14481060800cfb01108880440800cb50251f080940800371739a88802c0591d000221eaddc007a689f980184080089b1b5010800cb0a6a8001e0813ea10000b4800c27f03c007e080ab710030788078080bfe10006d8801a0c78fa500000480240622b400720d80280078061478005aaa78440418080268301bc3c81520800a99016580808e080047f018d5c801e080082300ae788098,
  0x3628c051c14dbec003c08004490080d480460808bfd000a50800e070034000a0f00c000060802665014514800e094178002459b550012008fa0630000108004080336b001e48809c08004a302a270801413485800a60ca73400080a99c4001c08009e30f23dc806609be6800020806c91003d0c8004080151f00341480320801b47013208802208000d310a04c80060804819000a9880b604b7e4005808039910113ac80420326e8003c08035dd07011080560800425036bb4814208002f504d3408060080011b33f30080600d44c000260806187005f2c80820802047002b50808aa531ec003ed3a9e000b20a7a6c008a450b88001e08115570017f481a6080195b02b66081c0443ee0000c0819ec5001068801808000891cdad88062d0ad5c000608003cb01685880d2082bec002e031758003c0846d8d00009080e0031cf000345555280068,
  0x80e357000ad4875605539800086dfc48000608017c90e81b48028500484003808178a30019b480220803d8500c858802625d75c000c03aa54003605fc48000c1c53e00064149e980032080701f01deac802a080857b0039e08012082ef3d0001cc801e08090af002f80804605a384000208d8f000065173e4001808030590015bc802e080aa6b0007c8800604df64007208000c12481a880f0238f6801ee,
]

theorem S0 : RSFrame.seg 52999916000000 52999916997262 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410514504104455555545554555555114515555515545555555155515555545545555555555555545545555555155555555555555555555555555555555555555555555545545555555545555555555555555555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999915991808 0x0 D0 7522 = true := by decide +kernel

theorem F : RSFrame.finOK 52999916000000 52999917000000 52999916997262 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410514504104455555545554555555114515555515545555555155515555545545555555555555545545555555155555555555555555555555555555555555555555555545545555555545555555555555555555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999916 * 1000000 ≤ n → n < 52999917 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999916000000 52999915991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999916 <= b) (hhi : b < 52999917) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999916 52999917 RSData.cov b hb hlo hhi
