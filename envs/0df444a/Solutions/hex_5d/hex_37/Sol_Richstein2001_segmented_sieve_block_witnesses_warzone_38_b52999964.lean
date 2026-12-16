-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999964
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:38.214709+00:00
-- url     : https://prove2.me/submissions/2e0edfeb-6b85-4b6d-b644-40997ecdd909

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999964. Every even n in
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
  0x60480002cca3048001008007d30734b8803c0800959007d1080480800a63001e00800e083c82d0001e480820844bdb000060807e08001f316650c80300807c49010764800c08000df0125ac803c0840aa700021c814408027370fa4048036482400003808001671418f080240984b8014a12d48c001608002cf010878801e0801ce107992c805c01f2f4013c08003019bcf948102228f7806e002ef7800220264b4008a080c5a1003c00801203522c000e08001cf08002810755c1001208029e3000d34800a08003b900ceb8802001b128005a08008f90055e480108ebb640048080010101e3fc802a05bcb000300809a75000ff08020081e9ef0004f0803c0692d8002a11ab6c00061b37a8005a083cda500067c8040088aeb300014480064214b801860f7e5400183c147c0014085215d00029c80120800a3d003b3080423725d4000c084b8bd0000dc8066b411d815f8,
  0x97884005408003d12fb47c800208092c5004b8080280b5dd00012b047d40042080247f007ea8801a25d2f4002206cf30007a26a5840096080059f0fcdf080120ec33c0048080d463007a6c8016027a500002094c6c001208007e100d4188012122dac005425723c012c082b5130003c48484081d9510000b482c0036644003a3632b801d401e1e0000e081bfe3000484800a0803ec5013c508018100001d7df4c080c808000970a6550802a100004917161480040801b3b004a94801a08004812aca60802a08028ed00a3c480167dc0a0003c0802af100b328801202697c0026080234501b2388012025054002a0800e3b0206c0800a0800869008ebc805002c7a400163e8ce0032c1717580024080044500d0c080222d3b9400681f22bc03842323c402b806703c00060800565002fa8803c1d77700028080bfe3001c208030,
  0x7b1a400620800aa90280008018a94290003c120118001208000e319345c803a080009d01b6c080a2027bc400140808159000854800c62a8fc0028080271906975c80921e0cf800cc080831b0016f080902f789000be08007610070a483ce01ec8802da08001cd00bd0c80ce0804c4b018698805e4dea9400600800f950204b480240806ebf00042c8030080077959f9948084081ffa500015c800ed56aa0002e0839e0f00006c80080835f9500016c806c080008b02411c80160800a31002970800c080628300046880780816da70000d88078188c5800180800883023508801a08293210000ac806406d14c005a01d328006208006b9401ef48046019ea8003e0371d4002208021af0017b880242d75c000380e759000542f82e8009a0822ca500018c84026d0350017a21a014025810ef84003e1f0330004e11b34c00581a6cc4006c,
  0x8001a5bf6a148058214ee4008c085731300011c800c080035b010634804604b51000260c40c950000048012080030526bf60801e127c9400300f860c0016080045d01d808814008002870368f8822e088a15500001c80280830635000174811c01d76402380ad7b4002c0585dc003655c88000400800a390021008044082723f000cf8804e0c2bf40100a03ddc00540685d4003c08a510f000024800608053470008108056080555101967c802a0802807088d508070080205f00a2f0802c01aeb8005e0801ca302250c80203e2594001e04ba40001c07b1c8003c085c98900003080a80801fe1025440800c2646a8026426bfe0057c08001df010a28800c2d98d0000e0802d3b000a6c801208077d5014ad0802e080796900df448126032f580026080022d0107fc800c987c1c000a0801b2502fa90800208004690305a4801822464400220be4e8005a,
  0x80008308000c7171ffd02060e450800f0080bb270012288010080017f016518802408e251f0000308068080019900e18080287c1e5000b6067cdc00c001bf2c021017f67401b6c011c800100800cf1001f38804e287b8c002415882c002009f410d000014805e080094311d2e8800e33a78c000a08011c311c3e880ae1705a400620255f8000a080058108e314802a0800b2dafbc0080060801e130171fc80cc7a445c000208f8053000038801e08056330099c4802e0808d0d00e4c0802a0801c7300165c801a1cfb98000c0800da301676080400801ac90248a08030082a979000840801e0daae4000c08008830020f480120803e3300a78880781800007d94bc88056066584007c080ca090002f4865a08001330800137016681001808001a502bcb0804402b95800a00801d75010e7880e4c7c8c000380abeb0001859dd60002e080092f08a98480ba0801f5101c11080484188c00002,
  0x80015b00a4b080760ad184017421339c033608883000260d29c40016080023327bf8880320808333006d7c80061018e8000c4398b0000c2a1e2800a8084bd730001b8837e081514500016c808a0c7fb800522570940074372d3c001204ecf8004008037f3026e68801e08001af080037701896d001a0d04d8002a097d053000014806408049b50004ec801e0e2e00008608008051732c48004186d14005408004450b62bc80c6080064d0511f88158218cf801660803bb900141c80ce08000c5065560800a0f6114012c080bd403ea0801bd10014a0808408001a30800239036d990078bee1f8003208011ab02a49c801e1f7968002a8084d4000a0800b57004860806c1ff63800de080613901044c8038080036d086c2c801c0800e21027c8480500cd6db5000004800609f0b77000008803a01a79c00020412000018080029308003fd012dd1012c0801e1719e338806a,
  0x80259f02fe58804808006651386e88016080026507ba2c80148aedbc002e06a578002a0802c0f00891c8002814eb000100800269007d7080b6080100319b0f4803c088d02500010480040804faf00839480120801b730a458080429f9fb4003c080d5b5000714800c01f374001815258c001a034dc8000404d7000036283efc000208040f9002530803013a87000de03d66c000a080025900762081860802047002454826622f348019634650c007803e45400c6298aa0018208045c70144f4805e08005170865208002080010702595480220800935ce81e8801e8dc864005a080cb5900154881aa0693fc000c082349d00008480200800dd30214ac804008017cb002a54800e0800c0b0405e0803c3ec6380006539014006603b330003608024d90036f480c409a3440078396bc4006c080099b0023f4806040e54c0014090e2c007e,
  0x8b7f4006249c37800365fabec012c6a889c03e41dd73400360805b4b00bd80801c0808cad0005288012562b3c00420800755143e2080183d7190005c3f6d58015c732a00009c01e5080018117cf8000408055d90050d0803008004251ae7d0806e0800259007ef4835ad0f8a000340800a1f13729880f008004bd46c7888030697c98000608009fd034eb4803208026c307a5d88046082068f00156c80080802db500136c8028080399b0015e480085c065c00ae0802987000f1080100638d0001208017e9007b6c809c08014a100114c80060f9c18001e0800bb700297c8048080013703147c801e0827ac3000420801a08008bd049b64808e080043f88b9908018080139300282080060800293211f74802608024850c7bb880901d7c8800d8098c0808701ce03800840d0250003407fc6800120800ec33258fc8030082556b00009c800c1e5ab40062,
  0x16e690000608005cf27ccfc808008033a300516480220800115080045500d3810002117b0c004c080590300201c800ec308180010080194907e1f880b609c51bd00001c803c2e5ebc004c06ea6c002a0f0bb80102080c3a70060b4800c0dab7400c22aba580012d985a4000a0800e591bf60080060806b8700789c802c08008c30092b4805a546ae800e40375a001920857ad90000ac807808002e3008bcc80784ac80400d008013270031ec80aa14e588009a0800e8f113124801e080944b000be883b60800f4f0882dc81260428000006080094302e78c80280800e5d01d3f48024080319903771c800c08a54f300006c801eb8ed98001271d6e400e4a5651c002008035b7002a448160a051bc01ac045b3c001c0800d8b0026f4800e01c670001215bb8400220800fbb003af880180801cb5000d38801e416fc40180080010f1483ec80245a9ad4000c,
  0x80c0130002e8801408007135c9e30801e0805f9500047c804c080051700363c8018080025708003ad0111cd00500d9414002e0501f0009e080009705b084801c0f524401ce1c086000067c93bc001a080422f001be080900800a3d0d21c0812c0805bf10242188114080016f00d240802e080138b00111c80320800233c6fe80805208325670001ec805c0a34cc004c01ee4c004e0805dd70007b081b80818f3b00128082160800c9101222c8292080013d8dbc10801808000bf038a00804e0827347000abc8042080246701c62081ee22cb7400100806b0500027c8074492574001c02ada40024080017b072a448002314f98003625940c01200816a0b000124802804ad2400240800e3b36a85480060800ce512b6b8800e0800e4b000fec80f011e994002208019ab00211880aa0809dc3005464841208030d100783081d64f5ea4004012480c00380800e352c1f7c802e080166921b628803608000a708002390402fd001e,
  0x800a572d0178804c080061f1481d0807e080116f01a0f4802005606c000c080ca93002ac480423bd78800540231b000f008023d50009d082ac08005d50026d8823408043070011f0800a039ffc0084083db400244263b4002c30af1c00c41ea17c00323f1178003c057cb000ca08d925f00006c805c7dd9740118046d6400187a07fc005a0555300098080017b08001cf02a2610084080395b005188802e097546b00000c803e080003d080052f0c6341001c08012230bb1b88024080025729214080180813391001530802008001e7bd5c90801c0800c910016c88066024b940030177fe40002021458000c08211f70001d080b2080034703d64482a8d73d2c02bc08001850188948032080009523b7c08004080d01500523880300759a800420802f6f002b74803c1eeeec000e08029e3001ac080105ab520008c08003cb007b088180080178d0037e882bc34af10009c,
  0x5e56c000c0af08c00180db7bc004a0806b95000770801e0499f40034080060d014424802a032ce8004e0402cc006628ebd00074080399b011678800a0800d8700966c802408002950945b482701a3dcc00c8089eb7b000094824a926c5800f0085b780024036d8000300807033001b6080240801e13015a98807208001f71ae0ec803e01cd18001608028750c2c4c8002109f58001c0800c7306bb50802608006fb064654803096c8e400ea02e7b0002e94fe84007808001a508001cf00d88500868ddbf8002a0df4b40022080102b08fee080560803275000bd480300f90d40190080005903cf0c803208049b500cb3080b2080049d00c954827608000d3088a40808c080080517eaa881a225034401f8310b0c000c0800e2f02e41c80903c912c0032659b48003c327220002a081eba700071c8036080118d00db2080942048b80038,
  0x8028df000edc8036071a30005008009075e5cb081900805455007a10800c02dac80084080165500dd10824c08007cf001f6880689520a8001c0800833006c908038080332b005800800a7daabc007808159c100063c810ac88e280004238da00086079eac002eca0068009611b1dc000608027c50165c08038041f5000305b7050004808186b30000a080e40803cd100f4b8818c25b40002700801091001420805211916c009005cfdc015044ceec002608012bf027850808e08001990f8a8480de04b7980078c67c6800240800cfb008b20800e08004fd07262c802a0ba91000123ce1c40010080bd9b0004bc80200801d7b02fbac802208001252ba5c8807e0862a400e40931e3900000c80ce06d208004e080fdf30001b485dc08046c9000d9c801208015c5001f90803c080002508002bd06263900fc68afa0012c08f93d10000588028080120d082ba88006,
  0x29934039e08012cd01c85080180908ed70000208016643d3400140b224c00640683f400061161d8002629828c0060080160900344c818a0e2f0802040800c070132f0800e026f2c009c084c5a1000364800a05848800242fdd2000140802e010711388012100000bc75d54801e0229b800ba0774bc0046084012100010880e404d4f0001403ec08002a0d5acc002e080027700df98801808008cb00196880240800029057a80800208313c900037c801e024dc0008408002592b98f880c4080179f048210823a6e03ac015202295800782c469800060801b91000ae4800a02f0b80038080ed5b000118801e080394d00049c80480800cfb00c73480f06da564025e086ef0020ab4026c000403db3c004e0809c2b0011e8800208002239830cc8054080a135006b8480280e8dac000c066ef4003e08008410033388106,
  0x53b4ac00080800449013b7c800c0802b970035fc802a081198d00298080060800f9500239c800c080c29f002a1c806696b0b00016268b3c00380dd3740004081b353000174804ebd93300014081c6f7000088800c080003d080029303ef91005a0823147000484803003c74c01783115d4023a0861d110001c8800e61bc7c002a0801b6500b5a880cc022270008422238804184e4f98000cb43fc0001e08001af28c1ac802a0806e1500057080141b5398006608025f901540c801c0803cdf012d8c80621c0fc0003a0285840020081652900193c800c08037a30039648034080040900cf0c8012080138b007cc8807e08003291ac7fc801a08176930000b8801008004630800925004219002c0800455013b40801c87a878003208098c30020b4802a01d110003a5aa05c00020836a090000e88060045358002a0e845c0060059fb40034080031d03ab9c800e759700003a,
  0x31cbfc0018024204002008006d900592480301785ac0034053a0c0008080510d00664c802451992c0040080008907c05c807403968c001c06b49c0024c234240032da60f800280803c85000d38818608033eb05dbdc80380802681003a4c84b6082726500028082c82d70b000bc083945b000208800a082853d0008ac804410b39400360d789000240a0598000a108bf400020329b0000a09324c0012080cc43000138800c0803481033540803c084630d00007880200800e6b0059c880d8cc6f58000c70f6c000340800ceb012bb8801e08189b30002dc808c081bae5001a0c802a0800a311aedf080b8d36a4000661a34fc005c3cbd64016608001fd01149086a808002efb7cf60807208001c1008c04805a03f768005a080083300228c800e02db980010081a579000ee8809605b71c002001dca400de080a88f001c90803a,
  0x81d7f10001cc800a080155f0d7640800c1f7bf800141dcd8000420c400c0066021070001c0347b80054080038b6381f0802419c5d8002409f0c00024206fe8010e080022d3d52ac81985e401c01c2080160f049de8800e098d07300001c80300800a130024f4801c6690fc02ea099860000a080279b0011f480240df6ec001e0805b970053e880445a0400001e0856cc00c0081ecbf00175c8084044a8c003445033c0090175d1c0168083d6f700005481460365c8001808005570c9128801e080058f01f2c48034082e49f00012c800e882808005401bdc0008e2a9fcc0002080b8270009e0801c08005e7047dd8813e578e2c012808003733a0424801007e0cc004402f48c001e08006f10fca78803c080280d05344081d805c85000aa0801597046a148186a65590007c0807e2b002bf88060082bce50001688072,
  0x5a434006a08005291811588026080514901d7bc802808019cf000f848030a0e5c400b60807133003fb0805a1d33d4002441ac7c00780803db502c404802a0804d8103c370807208004c1020a7c802e0800805001ef080481b61e001b6100002556520c80126b8c500020dd7430002ab94ab4002a79904800243a48a0003c080328d00075880040801f6700cd208014080039701f35880b801a898000255c4cc004e227758000a08125d1004914800e06aa3800280e2b78003809ea58009c0809829000bc0807c080187f0027788590592f2802220802cad0071a480480800a3d284ca480640806409002094805a080082103e418801834c7e8007424a7c0001c080013d02b3f880200817c57000578800a147c9c002a02aba000c86ee87000520800a93307c8c80320803635081158801c23f250007e080293f000e64801a048be00006,
  0x1781000006075d24004208460cf0001d0804205797c00040800115080015b0584dd0126080b5af000be8800c0807efb017e8080440805975001078800a0800dfd0020f4813808066950022ec80440804e79016784802208009eb002a18805008005d100314880d008000351c5048806e08118c7000eec812a08033d306c9d883260828ac9000a7c800a08199630006488054080028104d3d08054082183f00040880140800481c2522080e20811d11003eac828a01d0c801140cb9e0004e0872fd700004c80121437a0002205cff400380801e2f0f4d6c80460b5c2001024b8bd4003804e65c0046162660001273f29c002a46f6080024080015d0916e0805c309b68001001e58801da080236b00315c8078080842300237c812c0805e75001884812c081555700018c83f008010b10250bc8008042d1c00102018c40008022db400961e20d8004208005d57c147c80180cf1e40024,
  0x800265080048100ce11006808068450005e0812409b5b91000018808c0800b51005a40809a3c3984007e07a5b0009c0800fad273dc8801255b714001e07e70800380800305011e788036c1ce8c005e0805f570089a0811004bd4001000800089080027706f54102ba09c9ac000c5c2394001e9df5080004080264b00183080680800b570744208004080169728b49880ec08074b9000ac081ba03717c006c06dc5c018208043ed00259081ae52be7c001402692400060d5ca0001614f7b4001408b78c500002c800ac462a8001208010510486fc80aa08016ed220d8080160c23ac00120202b000a212c9cc0078081949f000aa4810a01c858034c0801b650db3f0808c0800b030019e8802408017b90053f0805e089235d00005480121bee500026080587300104c80189c83540012a3331000b408000ad017188801c08002390290d0805408332ad0000d88014,
  0x2800007251d14805a08049370030b880241a779000100821965000090808c09a6a800400811e3d0006a88056083ec450000448022c8587801040802ccb008ae08262101c9400b608017a5112c90803408104e7001a88802a0a7bf9500000c8008084f76f0001ac80060804d8300cec881180257580042080113902b194801a01cbb000300a19b0000437ed980078026ad8003c080151f01c32080ceb73aac0412080047f087d20800e08012af0154cc8040080298f0040a4800208009c70bf2c080340634680012077c7c00020809b1d000d10800627f3640042082752f0004a080760803e87004104803c0800f470f0fe4805008f54eb00002c80a00803ba700e1fc821e054b600030cb7a4000344aed28006008003a10109c88134030eb0018c0826305000e78816e76f46c00040c7d4c001210e9f000426119ac00143461fc006aafc7d00090,
  0x80007f080018d245499002e28d9dc0030080161b000d44801492c654001208043c7016df0803608012730016fc80f60800d8109aad8823208003c7013b5480ba080001f080035b188fa1002c080050900d50880b2088373700012c81942a3d24014e0809dc3003f60806e0ba3c5b00000480044efeac00261526b0000a080138709e91c8050080060d038374805e080f787005100800608000a7054eac80c6080a3c7000b5880600802069001698812608080ad002d24800c19f88400200c2e6c004c2534dc00200c8d5c00364a3ec0001e0800c913af67c8028080341b000f6c804408008cb17cd8c82ec080690d01d57483f2080022d0070d0800a0800df3038f04803205868800300393f8001060589800180800c255b7268801408041650003a0806a0800eed0014ac80145a35740060080187d0024f4801e0ff488003408019db04a1c080a80810f190000f080c003ed3001be0808df700b1c480dc15a74c0158,
  0x809e2d000b9c8016159bb8004e0800b6f007efc802002c4ac00482c9c2400ee0800151014be080b406ed48008a78528c02400b51c401fe6a3548039605655c00080818053000154803c0fe18c001222d45000186542e0001c7f4928004408005ad096e208048081fd6b000910800a08000e30b313c80300802327001f4480143d82b4003c11a46c00361fdd7000700b44500056080033b008c8c80183b94dc0010142b8400c807eacc001e0e57180064630f6000a8080031d02bd7080c80800e9b02a280809008026c901e92080480800eb7009850805890882000840803b8902ad08807e08f379300003c81880801d0900a15c803c0800f25010d5480c613da580046084d60900012c80260800b99001490811a08004d500ac9480b8080018d01350c82b80809b7700189c800c2d91a40044080015d81e69c800a0ef2680008,
  0xbc21ac003c24e4e4005408013af004044801475b9a4001608001b70bc25080780210c0000c8629080032080cd1500662c8058047784009008012230f447c80420800acf02b110802a080694f00fc5480020816b1d001958805e0804c0d000abc802a0800fa7034d28804e89fa840036d4b380001e08015370115748026080299b0df22883601b5978000408c8a49000030801e0801ba70021548042080025f023d908012080a9fd00834c800c0809b950052ec80080800c8307aaa4800605c9a80028080035512841880062ec014004e08000e50142e0800cd2dde8005408004bd1901a0800c08017cb15db78801e08037a3036204805408000650b336480aa02f0f0004608054e9009744801a01c39000280802ac5031b0080da0800139015f8c805a080477d00b348804c0800049035400803808e85000160801e2f001adc808c080d0c1001124801e080069d03b690802e178efc002a0800f6704ede08026,
  0x8065a501a680838808001b12ad3b08036080013d080017f143725000c15d0740072035e98003602b56c0360080172311304c803208253db0000b8801c080d1570030c08032d35fa4004874ff9c002a236ed8001c7f77c00002080127907e154802408003c70425a4803c080f7bb00224c80120bdde8004c3ef3400006cf0e7c002a0344a000020800269b28934802208115eb000138801e31977c000e41e7c0004801e2b0001203161c014871b77c024e08010af04a1a08018080197900d79086a210c5f4004850b59400880804087005c1c801201be58002008021af138008800c14d010002a70bf44004615c090000e2dc6f400180d81ac00100807fc3000324805c081268b000b2c801c08017950055bc802408016b50039fc8030080045da18df4802a08000e50b54e8801201dc1c003e02d388015c088f26d000040808e,
  0x3c7d5000041337b8003004ed0800060eb914005019734400060803979005c90801e08213c500099480280800e09068d24812808001f708002830261ed00120800c9d14c0b0802e080064900584480440800ae70065748028082808d00015c8120027bdc0048082832d0000cc8044080010f013024803a4ca85005b8080059301e300811a6f585c004e080428500a110805c02cc48006c08006cd02c5a0800c0cb788002e04752c002c08069e301ed0480220807e7d0016b08068080686901e940804251a6040004080238300462c80022528f000065c0fe4003c080072701cf34803a080332f00ed18807e0801669003b3481c8080076d0070bc80320e0a38000c0800be1006710802a3e4cc4008a08005fb6b06a8803008001f30ddb58800408005e70215a0800e5b526c00660800b23008f4880180a8e89f00000880060800827006734808a023c7800540933800256029ff400aa,
  0x8008531b5d3c808c01b6ac00d008000df08000e902f60500560801253003a10804608002a501bf0c800666d848000e0bd044009408089d100216c8030249ec401800801f51011394812242f490007e05a01400523d3c5005c613a2cc0034056904001408579c003c0802f05008984802e080101f0085e0802c08109f700012880247de840000a190704002a0805d0b014118802689194c002e081a64d000630806005faf00002085430b00028c806a894d68001a662744001e0800a61133078800a06519c005421f9b40002054cb801c27ab3f400844fbe2c00e806087c00180807a5700bd84802c2433dc002a20b1500010080d4f50013b080488bf980000c0872e170000a880a808002f9099ee8803c0806fbf000ae0808ad32a5c060217ba7800901db018004c08007ed08ff10800e0f54dc0012,
  0x868fed000150802a0801741023e8c802c081d7890007dc8010080011901fe0c800675f918006808d6980036080040700d48480220c8178018c08076db00036080180833f290002108044080026501b788802807681800480800641008ec8816452324000ac08005b31ed368803e090713b00002c80f60aa30000040c70980038080028d034f78805208014a101f20c80260b3578034c080074b0c930081b605b7340020085bf400300802851000e74801e064e38000a04b294008a08007377a5290800201b094003608014e70657a080220906cc002a0802467006d388080092d58002a0227540004080083316f14c80a403127400220dd16000144ca828004e3da914000c83bf840034083876d0000cc801a093609700002880ee080609d02622c802c0347b4000c234824006c3bb9dc002a06c950000a08c9aed0000248024,
  0x80031dab11d0804841b26000126b8494002a08d6f9f0000488056080008b08001eb2bce4d00ae140de0004c271398000c080c4eb003b70805c061a780042080044f00fa648246080044976fd98802809d6380098083ecc50003f8825e080041b0fa29483f608003470064c0801801ea10000a678924001a08006492ee6c8800a0800d690090fc8006080229d08a7c8800c08144410001b0805608019fd008f6c805a4618900088080429102f6a08006080127311952c802a080008922f440803016eea000120ca2b4010e04ffe000cc0803551001998800c080565d006690802408c6b8000808002f5007ce880180ad21b900000880460674dc009e044a200034053568006c0800617016da080c808005fb027bf08034080712100553880c80288f800c00802eb70013a8810e17ddac030a0800be929dd988212080021d00e06c803c0806023000454801208592510000c8805e86412c004e,
  0x801c451e21fc81220934329000028805408002dd09cfa0816812b6b000100800a756f897080360800161131f1c803608c51f1000018800608000d3080034703399d00122edc28003c080079f3388b08014744d7800b4080003d08000b31215a1001c0821b9b0009d8801e16d064004e08005c9009090800e0843aab0001648172bbf6b000500a3e903000010801202065c018a080090700a1e880a403c830006670a1d400de1d7f5801247b13e0008a4443fc012e0a378cb00001080060809c1100553c803a08002410137108048080002f0c31e0801e01ec6c008c0819fb10001cc800a0800223327cd880305773680054068c7002100800833046b90823008999002b601bfb4000808010b103badc804808323990000a480461c4118001a6804d40040080a83b00017480560800aa9002cd88004080a49b000450801403f6e80090080480b001378802e01afc400320809509001558801c,
  0x9c3b8001808002d74c5b488028080a55b00a33880a27dab1c001a523690007024b370005a069d44000602a9f00038080819b00a76080240800e2f0020f8801208002cf10d42c802a08000430b176080720811bf100031c80f03ef52400961af830003c1a5408012008080cb00b76880240366d0007e080162500d2ac807c082e6b100041480060806179002f70808604ee74002403d7cc003608044c9028cf08016080a52b00065480a40800fa32f4bec81a412296c01c602995802840818cc5000ca0822202dff40004080812f00fa74807e07ff38001413a2d000de08006d3029cd4803601b848007612579c00240800713010a34801e0800db7009e2880ba067044000608023ad09f498800225055c00240800f6b00124c80d81bb6b400d0081c6310005c4814608003d10c5ff0813808026dd0010408256080024b080035f017ba5004803ba9c003c,
  0x8018fd149e4880a09b3778003601bbdc00260803bd1016be080be185a0c0012bd3a80003008003010bac60800608041f3000da4800e0800a810c3ea880100800fd10cdea8801a0800af32d8a3480120800cf113e380804c12925800d8023208002a56bc2c008a082a9470000f080aa0803e2f017e1c804e06c9e0002202c2ec061a0805d5500f728801008001f3030318800c027090001e085afef0000fc803e0373a8002299027c0048080011b3f251480667fcbd800260804751017c14801e084fd000b20801a171ce894802a08047e100e80880300800599002988810a27a154003a44871000620253dc00120804997004fa88016630c5400444a321c00360800a5700b2b8807621986401e808153af00268c815a08b69801440801d8902dcf084080c2e20000c24aa28002408179f5002ac0801843383000560802b3300bf24801e,
  0x93acb9000014809002e58c003a2cdd20007e080016f00d70480061d1378000e0800a1f001dcc8018080064900556c800a2040a8003208018850b32ac800a08000e9018480807a08021e9001724828e2fe99004748aa838002219539c00800800c0b092914804eaca2b800102590c800122e20b4001a1460f00010069090004e3f30e4003c0803bd7000f54809606dd70000208035510006348028080793900ee8c803c0800683004c5c8056082332d00093880b40801a7b0a96f081180803f7d00a1408030080a0e5000a208006080008b4dbc5c804a05cfc0000408027c501a9588032080181308016480524a70f000244689a8005c08051070008f082d0080017f736cd0814202c9f403d42373bc000a08000e90ba930805081c350004603cb1c00722f4840001e026b14003208044db01d7a0802822c050003e0b60e4001e,
  0x40a3940044bf2f7c000c080003d0585ac801c128eec001a041120001e080154300d0cc80d808000890c6a8480ac0802f7d0126e482f00800b51346b34809608909004ea100002f52d664803e032bc0000a01d8a40042028fc800020801b47007bec805808064270002948032dbee300012d836d400820800185dc7958803c0df7d000c008000c5080013d034ad1003e8e678400240800623003c4c807e08001cf08001fd0ae0710004080658d0263e8800608007c302d2c4808a080add500145880261d214400300800f0d00eb048118027dd4030208001c9043e9883041951e000bc09eeb6f0000088034080004f7dd840805a051fcc008608006ad05158080060751fc000c0800dd30da7c48012080034708004ff006a19001e0805e07020a94803a81a578015008000bf08002090795a900fe8ed3cc000608213f1000220804091ea2000780826dfb000150800208ab740034081819d0000cc8008,
  0x80195b002d1880180230e80018088a8cb000048803c0800301037a1080148198a8002e080bdbb0056348078b0e2fc004a0800a6703f50880604645180010080010d0e28788060c7c6f8004808011a508bfc8806c0805e2d01eb4080081e673000480878a570000a08084057308004c0802b8d000c00809c1212d802ca53547c05b808001af00969c80060802fcf018be88006080100f001f8c8008080013d03deac808808244e7000684801a11e078003a1edbb400200803299004cc480060c12280028059ad80008916eb8002808006ad0ee7e8801e0800233080040700f48d000e08083210022d08006081724001e08001b7026f788006048b44001808001e708002a5029f3d00060392000042063574000c0800e1d10eb5c8012060f4000280800b230022b080200a076a9000010802808009fd0043208078080018d1adff0801a0800e7508972c80a003e784002c3d7864001c,
  0x3204c0068b22efc00904fec1c002e04b24000d4bb0328004608000610685ecc03658902000d206b46c042e5907a000d6061d4c00720800139019bf08030080004308001011941f100021ce7b400060d2c20004c080095f00cc4880920801bd701642c802204d160002408000a729ce08800208005270478048024082c3cf00019c805408064430006c4802408006bb68bbdc80069491b0006a072f24009e080554f008300816008007131cb24080260814ebb00140c8028080645d01a30480fe025ef8002a08325c90001fc856a0801367011f80807c08001cf4ccf38805a19af04000808006b90037ac803ca948fc004e2fe1300076080a5c50019a4805c080521901e064805208004930855d8802a08181d50000e4801e4ddd080006269c4c007805c814000c08031730035f4807a0800bc3031e5080f40a5c78001a08024af0006bc8010053d540036,
  0x80008b08000d35ada65017c06de74011e10cf68019e0800067031dc480360800065083a0080268c9aec00a208002c5d17710807602c0c40014080671f0074cc827a06b1a800cc048e700024080006508003b3026f29000e08009d9002e94805a82dde80034080008b0800239227c71005c113098001008e73c1000048800c05e5600002088477300002c804802827400c4144984003e080045d03aee880a204e2e405860a0188000c08055ed009420806e0808023001784806c08011a5018e2c801006555c001e08010250052b08054080038b1165f8802a0800b8900b61c80120800dfd1776f080560d269400b40838d070002a4819605b1d000da21b354004c08000890800239051d45001808001b10800371024bad0020080230b06d72c800a0800071080014b243f61008c12905800040800e4b00270080140e5b8800420a0b6e1000014807c29c4fc001a08157490006688034031bc000fc0804445000858801e,
  0x80015b00ea5081440744080042a4d37c000408001011840748006080046900cdb0800e08eef8500005c801608585e90000a8805008502db00009880100800745015798803008ba75b00001880b0080cb05004648816290dfcc007ed90438037e0804b25000914815030a864001c01d2ec002608008e919034880340802ab9006000803008000c50ce9a080302c724000540894f97000018800c080015b0800269019381003c6da778006c7db83000380800dab002d40805e0940d55000024813808004c1018504807e0e55d800540383700012080159b1bf5ac805c0800f67012b5c80360800c5b032878802408008db69e720800a080048b015534802408000e90330cc80660c5538003c0801d63009e4080560893d9f00003480a608010fd001a5880088971e800100800ddb04edf8807a080068502bbc4801607b19800a805e30800140eb000007001cfe00188bb8c10000a14b05c0090,
  0x804135036f9080502697d0000c08002e3024bf880340800185093a50800608007b5024f6c8014473b7c003601ff10006494c1580002095edc0030691e94003a080009702553080020802a9d07f004820e5c68b0015e0805705000fd4817e0800f250a78c881700264880252291b2c006c4ef41c01120baa98017a0f74340044080824f008674801248e5e8000a10d6ac00240a7664700000c8012a7ba5800200801813003838803cc56cc000102740200014080009d08002e704adf9007008033a30008588014080387d002890807026c430000e01c9cc0052080030590fe70805c0800cf1006458817208002cf083ab484e262bf900030080022301c750801c08256ab0004088002026ffc000c080e22b007414803c1171c400de080cbd1000ab88036080019908003a900e4dd001e08084a90009a08004080009d03628880300800d0304d5f88054035eb001d0,
  0x8066b900ff40808e08003010077ac806c0860b0900018c816a09fc880004130f50002cd5bae800160b004c00360800445011700803809aed0003008e63000280800c310b316080b408006c54511588006098a1e700000c812e59e2500048080048b1494808028080016709609080740802629012898816e4a6ee404de195c3000360800745196cec80360800eb702149880500c5818003c080215905c0c0800a228cb400060800071391260801a2f71dc00540808d79000df480240804e5f000adc80480230a4001c8ef314008a08d964500006080780803e570010508098080018503a480803608020e7000754800a080001108000e54c8001002c02be380016cd80fc004e08010a531ed2081680803bcb01299080240426d8023a08043f104238480b408001253d34c480920801dd71ac728812c067b10034c08001cd00f0d8806c024300009c081ade30002888014080149f0039e08028,
  0x801b3b0d12ec8002080088308a90880220804db3037b3c801208001a308640080d4029678002e08002770095c4807a07df9800c425f980001e08004bd09267c8068080477d03dbf480fa080004308000a79ead81009663d4ac032c0807d3b00ddec800a116e9800140833151000740801c04bcd800c657cc5403d4080092585b77c800a06aa40003c080008b0800175044d19000e08011a71a017c8054080061f00ac54803408001370156e48050080108701318c804e29f1e000400802f45016c20806e97ef5c002e22aa7800020803a790288ac800a08001df32433080b608188ab000c3480baabded0037e2a7b44008a0461e000400d5060001893c3f000324348540004789f84001229676000b40800233080035b0298390062d19c6c00d6755b6800240800bf5075240804a051a6c0016081d06b001080800e08000e307544c808408c502300001481ba0b78880014,
  0x80094d6407d0800e080a63d00030480cc252db4005208077b3000bb8808c080003b06f68080400b25000014080753d001598801e0807705000fa480180280c400b89610d4005620543000183afea0016801ae900142083ac3d00036c80320380a8001c08002dd0112508048080032b27efa0801a0800c11002d6480520802185000be8816408403ff00020081ce05de6c00520803a8706354081a03ff58000b8080d8910003f080960806d0d01569c806c0800043044bec80b6997120000c0396080022080010709d794802446dde400080803c01008ccc80120801a2d0034a880120801b8301051c802e08008e1012ca88068847d180010037038018607887c0266047f80039008036af000e60806c36f59801a4441bc0002e08001cd01389c80180801ebb0e99dc800208003a1ce815080342e4508002004d1f8002e0802a890d4b5c81100835fa50003048010,
  0x80026b0060e0800a080395b0634d4803c08000b332a384807808096fd005064806e0801d9f0032c8800c21349000b20800ad90d3b6c801415dfc4002a0805453000bf08066320ecc000a072b70004a3df564001813e76c005809c84c0392080348b0117088190528948001808003df078d68805c035890002a2e1fec0046a6f470004e0800d1f0c3d5c802c080aca9002354838a080107318dbe88070080163d002e0880d80801b2506f4f8806008000a3a493e8801808154b70000d880140800abd085dc080100c43e000081ddfb0001e03f9140058142ddc00c6080325d06d48881ee02007400240758e4001808019311c667c8012080c881000fa0805e38484c0042080123721d4a08018080010d094f5080180830efb00018081ce08000e3500b2c804e0803b71001578805c023e10049008048cd00039080480592e0000e081d27b0001e4805a08009430030508010,
  0x8049d3002d54808c0803637007e4c805a0803bad00c808803608165c011e0800f951e90008060084bee10003c0801408017d503b3f88004081001b0042f080c80828ea900008080420800a6100238c800a080222b001ba880b60801fb50ac2dc80c427749402360808f2d0082e8801c1be250008c08170db0000b8816608004a301e30c800e021ad0040007dd90002a0800fd91b69e480140809f050017fc800a08000351da240800e3737bc0010080065b00c0e480320858a350000a080182bff300030078df00060080cfa90025f0803c081f47100018880f408020e3044e50805a3fc36c01c8b09b8c005c080002f0bf2ac80460800119b50ba880200810f51000c3880420800251071bac8192d65b0000760391a4001a0803e1d036da0801c08010af063ca880120344040026a22558007e0abcec00b404906c00ba03142000700804997014e8080ba08021af06d80c80681cc7fc004e,
  0x8019990019e4811201c9980002226dfc000a01ac700018565380003c1a3058001e2eaf9403a2039e8800cc08005990075908104100a7801a808003d70145f8815605253c006e0800641022a5080544569b8007205507c006a0fc1b000060253a4002c0800f7f024bb48006079dc000120802db307efdc802a023d580010089fd1300007880480805a950047e8801a01f85c00e805175c004a0800fd10aa6808150080320902c060801e7e65bc0052080002f080024108880100122167a4008a03efe800380fb81802860d8234021e0803191001030817a080cae50006048058080037108a9b4805414b3bc00383ae5cc004208003f1b618f0803a32856c00482a2bec004217b3080014100000d6543208016089ff4000c08031d50053948008081633300154480527b4728004208033b90211ec8018,
  0x80503f004950800e495314004e0800b2d2e7ae8803c7973e0004808036d1002470807606435c003c080303700486c804804e834003e0984b31000020801808002d7009c50800404e3d800740c6f40003c08028bd0c4bc884f2080006d0800443041ecd00060a6b08003a059d24001e525e58002a50535c00180d455c004a08014a100f710800608cdf21000034809a082a5e3000090805408014d500d12880080807bef0004888016056c4c008002cd1c00340800a612bca9480440800833007e7c822804140404fc0809b27000f248042307c5000680800829013ca08024058d38001808001bb723158800435646000500801cf30011c0807634667400aa080118d00cf8080280800ce3001d10800851a2a000540801a7b001fa880be08003130adf1c8024023cc4001a0803fdd000880804608b5fc004e080353b004518805a0800b2d0099cc80262571c80036,
  0x29db80034089152f0000608284081bcb300113884420800d3d19aebc805401ffd400081e0a3c0028080005908001fd03e5bd0096019e60001408076db0141b88040080494502d8b8802c080013300fb20801e080059f1378348024080b3cb00137c8012367988003008000d308002a1021a490124081082f0001b08038080127d000da0804c057e28009014b878001a08007eb38e0cc806a403260006c01a0e800180800e5d01abc880982c2b88018408004cf9662a082c608001ebd60804800a08001671233c080060818761001314802a0816fa90001e0803211353c00040aa09400320d6450001c29e0f8004202d75c00ce08007610030088028080021d08002f901201900600802bfd0075a8801408002a501db00800a0738fc001e0800a3d0937b0802621358c03b2286b0000ec08abfa3000028804e2ca67c001008002a55f24648060080044f07f13480140801f9702281c8028080d2790002948012,
  0x80064903946c800a28335000020800e75000fbc80a808bdfc00120800dc9002e188004080026504bed0805408008cb01b1f8808c0993100024b982b800300800685003b7881b40638a002be5d995400f0080189d0b5a04811a08038e10166b082e20801cf300120c806c843c240018080ef9b00018c8024081624900303c80201a002c001808b55f100001c80280801f9d00417c800807b34c001208332450000c880122efba4001804e704001e89de68002a0897169000074803a08000250b72d08002080060704783480a80802351000aac80a2080207d01c8c883fa5da5b40006080252700eef880020f2a44003c08008cb00265c801602bad000600680d00014106da800724423dc000c550b4c00422951f8010c080bb690001508048080007f08000971726e1010869309000aa0d6b04010009c1440044564ae4002a07f760000c,
  0x80107303c1a480321083800004cd8dc800380800f4f20e0b88034080040f080055d0049e1006c0c28f8021e46644400100807dd500414c807a0802c17001ec8809002d36800d60d458c005608014e3000d00818008620000f408000c70280f880621e3d5402a6d9dcd8003c23f3b0002208036ad02b19480145d25fc0070080349d000f84801212c8a0005008002811df980801013a820007e081110b0051b480d80800bf5001a04805c081275b002e0c80527974480012081b9a70018cc80380800b03001744816002f01c0188081c94000a1eefa000848db7480026080122902544480420807d1d00051880a60800b9313890c80c608013810037b081dc081406f0000b8838e08007c9029dcc806e082388b000580800a08000a746511480360800119075c00801e082fa5b00009c801a0801c730ea8f0800608046390026b4800a080074510aa3080140b2abad00000880d22cea240030,
  0x8025f70209ac803812afb400300800cb500d6cc802a220868000608005290d8c5c805209e3e6b000018806608b25cb000084809201d2b8005213e8ac00a20800d3d02c9d083c6045dbc007a4238b000660f9f8c0024080e83300319c802a08045ad000e68806402d48000020d1ffc001209cf280028080016709586880082d3b380046087c6c0086c514a00012080154900257c804e08000c70213e0819c0804955000408829a0a7f85900000c801e08002c5011358800621072c00620802033006448800c06bef0000a3597cc002608003ad007e50800c08471b500026880600841c0500039880b80800101080015d055d89003c08004e14e2a908128050d20008a08009a903d8f4844e07c470000c080376100d0c880200800755003568803c48e420004c080085f03df68800808069df000308802a0874fe9000064800c01c9fc000c08015c50102bc806040b9c40028,
  0x8027e301ad608068084273300011080dc68365801dc2d73a0004e03374c000629db18000408004cf55cdd0802c3e9f38007010001a500ad5880bc0824b6f0000808082080970f0010bc803c68e7c4011408027a70446f482f4080106918ee5c819a093640017808018c7000a50800e080386500052c802404570401c01ae374002c2b0ec400160c5bf8008608002c50498c4800608010fd00a9d080460800a3900e184800e08017ff007778805e099a2c00800a1c931000014804008006f1007f8c804e0801fa504b9908014080048b68e3e8801209e133f000014805214f2e0009e4a612c000a08002a56076b0807a08001cf08004d5023e3d00b20814cff00016883927d50f4019008199f3000f9c80800804973007eec800abca7e0006e0800b51024b7480a6080039708005fb00b9e9022208000bf0130a48056085d379000118800a082ed5300030c802a17ce200014036328000c0801ad71933608022,
  0x800aed176ba0805202256c0066590cd0006e080b38100b65c801c0ca80c002408009250b6a3c80e008015d70236ec805208c5eaf000030801e1012d400eac3f2a001c20815ec5000774800c080201b008124800ecdd708001201e4e40034080b989003b9480800800ce50286fc8006393290000608002e30de5fc80281f940400ba080467b000f00839c024dc8020608003fb62152c800c0e6d2c00420806b590019a080281d5650007211ea640012399318004405b5400046080041b6cbc7c807a021dc00034120d3800a409ac7dd000010800c22adf8001e0870efd00017c80ccdc7354005a01cfd0005808050ed00114080140804253001238801c082085d000960803008000fb026400805c08098c30002f8805a0a1cd2b00001481ae08002dd01f6088026dcd12c002a08002410655b88018064b28011e08000df05b0a4817c08001a3009434800a,
  0x1f9f00078080011b0b360080120801843240604802a08000a7080045d05084900487016c8000c080051116efa0807202d224042001a7bc00f48a20940002c28030007808045130038e082aa0800fe9001c74821808a3cb700001c80060800be90118908018036f20007c92d1680006080065b32ba64807e0cc4e0003681be44000c0802c930006548036080003d0a0350801408003df1f7758800a47b4dc000e083c24d00009880040800283007830802a0800cf7001344802673edf000e4080229102415880540809f950074c080941dce380084080169704aa30808a056ed4014a08001af00f73880143f884001d4082654f00075880960826cc02d0045e0c0012714998002898a858003e08009ef02563480400806e77007fa480bc0802303004fe4802e14b5a800240276c000241f73b8001201d2d40054180624000c08006cd03bbd4801a,
  0xc30a900004185d48000608004c7080b8c805c092544100001480280821a79001374804a065f200040080032b006ba08054080075560139880140894700094080028127ed1880440814db500056080540583d8001c080276d005280800208018b3001e4c802a01fbb8007c08000ef08006cd00fe7100e606cbbc005a0802077038fb0816c1da018003c0446a003cc080015b00a5a8832a087332d0001d4807e12de78002a0804a8700048c80260800bf50221c8808a2b56bc0004080229d00243c80200800b5d05aeb48006083b08f000370801e08008210386e4800c0812f830004cc80760800f7f053070805a080116f374de480661000035950e5080020807c31000b24803c2008e4002408023530bb33c802888feb4001e080019912d0e08002472f7c004e08006650355c080340800d3f005f88803e4563dc00100ad304000c32c31c0044815e8400180800167405d848042961e28003c,
  0x804e37005c08808408012b3008e60807608001eb1444d480262165f80028080067904f248802008009e309d918801808876a7000148803c08021b508d490800a0802fb30149f48030a0029c00565a515000340800c5f017fe8803e18f764000608037a3004be080a001ae2000500800277420200834c0302e800da081a7710010cc80fa0802033074040824e0800b8947622480f00800313017d2c800a0807ef1001d10807a08720c004c1ed7940066521a4800480800277007cf880080800a3d003098800c080076d00646080060800b2941d62c8018080033d08004630076f500100802513036b1c804a027070010c0539580030080332b003ca8806006e71800140d247000404e5190004a09b4ab900001c800a09a44b1000018804e06d95c006c0740dc007a08006df008d40805a0803b3902452c80de080005305653084cecf71e400c608004eb017098817e0833f6b00023480aa0297c80024,
  0xe3e8c001a08024050006c8800608009c782bacc807008005272b40ac805c01e77c000a0800061080016f07c801004e1fb084000c078e1c007425826c004609067800120807e29000414805a080403f00cf00800208002f50f3a0c801c0941caf00000c805a2f95b00776041b24014a080345700125080040a90680048094c0800080852d0b000098800a080527300093c8042080002508002092f3791001a083cdfd00016c805804c6d400429da178003c0d059000600eb5300012080162500228c8026084eb6900014080182282500060025a300004ae1bd80014037ae0000a4a1bac001a863eb8001c0658e00018085afbb000270806c0819b0d0002588012080269f00782485ac080650b000294805001d9d4004e54d060008e0800df3786dec80b411907c02be0802ae3004fe08002080011b08001af1a0d5d0012080063d005ff880a63e1cfc0002,
  0x2dc70001808008ad0b1880801604392c006e0802a8b000fc8804608015410194c480a2080f87b006048802008008290149c8801e0803c5b0007b4803c01c30c0790080048b00990c8030080121d02c244809c0f8bd400061bfd5000960800f2500de6c80440800067094f9c80d6080214f0019b0800604a244000e084c3a9000058804808037450010588022d4640c004210b810001e3bb6d400180801ca501191c800e08001992be18880100804531001ae8801e08a3805000084804a4f1548001208013eb00b4dc8018083573d000044806c080f1af0014d48048080085f0046e4806a080041b263298800808230e90000f8845c08020a10007c0843208030290a56bc80fc0803d37004ccc80284cd5ec004a03cd000028c4f0b0003011ded0006c07f5a8000c083f959000060801a0803bf5016bc480044cfadc00301abfbc0008080059906efec800c91033400521063380006,
  0x8089950057c4800a04347000301590900038105020000c050ac800180800eb7007078802414d4d000e48963c80006073ae400b22e66380032726304002a0825ef500026080542b706800ae10f7e4002808006fd00219c810a080b50f0095f882a40806fe3000e7081322c220c01ee05143001c832ea60003a08004c100345c801eccdb90003c74035800780802683034e488098ba15f8007008a0780056080051700ba64800608052ab01e800802809a05000387d0b400036c34eec00ae3c8c48001608000670598448090398a0c00560806607000c80803c037118008e08001c9066dbc82a017502c033c08001fd0219cc802a081cc4f0012608146081ce5900024480160800bf50067c8801a045eec0118080074b006c24803c08005950162b480020ed508002a08007db232e8c80420804b0700a8108060,
  0x2b70c013001c68c001805d30c000c08018d900098480fe08004cd01c4d88070080025f757e48802a082a7f300009c8038424d9c036010b03403a8027b54004c0c852c0042084648000e336124008208cd9250000188018053478002407d100000605e59c004808019b5000ad4802008436db0000bc80280404f4001a08008e9b54e60805208079a300de54804408004630402a480460802ba900142880080207b8000c0805a77000640800a04700400540800727005afc802403294c001208055c90153788084067a700008026a8000220800be1051f3c808c08067c1003d84806408009d90120b4802a3cb148009608018c108fbd482400286a4001e19cda0001808078530114f080360804ac501c9a480d40805cd70155cc81a80800115080013301db2d00b0115db401360d3a40009008012af00efa0800e5b9a5c0016084e071000168804a,
  0x8a3ec004204cb08005803f978009626eee4003e027970004608030550015cc800e02ef48002293971400020e92a000180f7f700088080004f08002810ba721005a08002f98d921c8008081737d000e6c80060800a7b017bd0803602e5dc00a69ceb08002c0805957002c8080480800301005410825208007b5005da4856a5b092801ec02b3a0002a081300f000254801008194950001a4800c57d98c000608a348001e0a9b84002a1ff608003c080033d4bf0008054080035b014598804a1adc14006405525400420828ed100028880060819ab100201c806c06072c000e1000017b587e8800a02d35400383e5f04004008021af1463f480380e3edc00a20806401001040803008000b30e2f60804c080b46b00b3e88024062e8000300274e000240375a800b00b52e80028080fa3f0055c880082b6dd80006,
  0x2e1e8007e0800c1101c1c4800803f54400720805a2f00b4e8801005bdb800320815c8f000e84804c08064c9000dbc800e629630000a08002bd0c099c803e08000110dc000812408003a9492a3880560807d3f0012a480d828edac000a080d4dd000a3880300bff58004e081526500012c8014090254043c08047c3001b2480fe08066f5000250800a0804a7d00f9fc80200800fa33fb36c800c08041e7007744804c0800133db95c480560800a9938c600803021d160004c084f49500004881280800d3d04740881980bca88003a08003b357ba0c804808093550001ec810a01fff0006409a053300001880840800ec3029220803c029ce8002c1c10f0001c39a9c80006022dc4000e0834c270007f080660438f4003a080754d0002708002080430f01f3ac80240e43a4002208006cd0106e082660d48c400d208ff16f00001083f41e5e38015c0641d0007203bcac0020,
  0x583698005c080490302a830807208005650041d4805a0651e802160802bf3002fd480b202c9e80012082057500015c8018080066501be64801e069e28015e08141a30003ec84380800eb700294480340436a400c8085a0a30001ac80044afbbc00481a2c1400301cc704001e08013ff052e0080c04d1480002c080091d0217a8800a080022302c5bc806e0808d37000d288010294258001202b88400488f55fc000c0545f40026080183b13f6008046744924001891868400741f52d4002a22d4e800d2090e54500001c817e0450480014080015d0f7c4080064f23c4005422e07c001c08489bb0000e4802608006cd01ae788016080136710ed74804e080001108001514536c1005a0bd89402a8080014b03091c847854eed4005401eaa4002c080873500b68480120b15a80018044ff8003a1000013080003d49aba5000608008530295088060,
  0x801dd701d2e0807808280ab000690804408031c7013798807e05867c004e09af7000060801079000d94807c8c2a4c00a2054e28001a3a979c0096080012508001f302da79015408001e700ff00800c0800cb309ac08801210640400da0806c5b003130855e080015d010744807e050138004608f35cb000054803c915d74006009622c900000c802406dca4005c284d7c000a08021a1005e80800608022e1001494802401d63400124df478002608006fb2994ec801c08002cf01d97c8020080bd71000ab4807663b26800060864f8b00009c80240eadbc001211f46000064f2cb4003c0800d7900b55c800601bb70002a08095e3005afc80960f7b30005c0800373016988801c12666000d8025830000e0b04ec003a02ec2000020800a7f06ca24802e08003cb01ac40803601f8e400c6677e38003008005e70a3a8880480801d410210488048,
  0x8024df000b148072044cf800521e408c0150082aa430000b480620800d8d63c6a0819e0811be10025ac82a60800ac10038188228079408000a080247f00063c801a087c95b0001008016080006b03c83480084e13f400ba25339000300480b0001e08001cf0bc3ec801604ced80006398d84000c4625040006de0d38003c038be0000608001c901760480c278f8b002800800e87001fb08066189d2c001e0e8d28006e022114009a09320df0000188042633ef400446064b4002a08003a9043288801608010af003684811a080dbeb00049880f80802911007808824608004e178e6e481dedb0840001a09958c00780805053002b94800c08002e3080036d016db50078080b30300033480760800955021078802c085412b000110805a08021dd0a3dec804c080024b08005bf007165001812db3c001408051e301a8548016b68b00005a2b536c005608000f10e3c6080a0,
  0x800aab003cc880820826a9b00021c809ea20538005a080150b208fac8016080001f7c23d8800e080dcd3001c6c8018082232700117480340e89a4004870aa54004e0801cf900430880140319c0004004aac0001a041b04001208006d3099fc880542435c00208307830006c080340107a14880680803229009a28801e0522f40012080fbb10006288010068c58022a080824900bad484f8027104000a082b847000150801408006fd029f38805e08006f703b58c800c29f1e4002c0bb18c000a08023b1003348803008273d30004c88080080153d000a78800409a4a000a80801b2f0024308080085430001e080089b00a03c810204f7b00108081609f000f40807003816000420a6374000c080058f1ac484808408030ef001c2c807217bd28001463a0700010080094f0743d0803601ad6c00240a21b5500000c80300800aa9216e1c801208002ab0142f88026,
  0x800107032de4807e08013d5000ff0800809e120006008006651da0a0800a080031d7684d48008171784000c18d3c400dc01ee7c00560800125080029500cd0100182797d000240804b59003ef8800408003d1021d808030080006b0613208074c9d23802bc2f5140013a08022670068cc8012080387d00a20880cc26cb30001e8ca97c00121b0610000c17660800100800dd3005d4880120803cdd01074c802008b8bc004008da740026080893900096880a60800c9505dd14802a0833ded000078801ec130a4001e08000a712f930800e24c79c00040a88c4000c0801c09000c6c809803601c003412acd4000e082574d000ac08046080146f00597c81c40807c1b00044c80d008019ab0eaffc81261fb9c001ec096c48014a080023301d00480ea04ed8000200800c5f7c9840806c0372c80016114c0c00684c6714003c5eae6c0006,
  0x8794c004e081736f0025488048080aee3003368805a080010f08001390111ad000407908c001e18b220002408001eb00d81880304bc2e80014080064701e1f0806a080099b04a88c80443cb74c002e08005cf361cc8802a08003590cbf3480547cf7dc0062080204717ac08815c9a0420003a1bb31c009c11102401400810da7002f5c83301b040400346569940050084f93f000254803ca2ea8c001c0807c1900b2d480c00ba1a4000808009eb3f4454803402057400060812b99002c288018103cc8008a0800ae700227480a4080015b018e2480768b512002ee19b4bc007408000a7080018501666d00060800ddb0010d0800443bcd8000e08006df0051dc804e0800eed13fab0802208054c5004dac800e08010a5007cd0803408008e90063d880a8518a48006008012d106ead8804408c170007008073c10079b080620e687c03fa080083f040038803008c1f670000188006,
  0x800407012a9080060bb0f40054080221b005254808a6d53080018206a28001c08092750042c0803202552c0030463994000408017630093cc802614e1a80016080017f557fc4801a0278a800182399c800120800c25203c2c802a080109d00d7e08072804eb400281c86cc0024080019105559c804a080038b05fb10801e0359cc007802bd7403d608004d503bad8808ac4d51401a6025cd803a00801997021018805c0b5220001201bf8c009c0808cab0020a480100813b8f001dc4802a08946bb000030802a0810d1b0036b4800808b4140046080006d02f16080380800409051ad08018080008307f1008016a63284001e080043f03bdd880301aacd8001408001c95ed5108048080236b02bd80804228db24000a080136d0026e880320a65f40154080033711612480e06f896c00c60549b000a808002f50247c081c0310440003e,
  0x5c73000424b95940090080024b5acc0c805008c2f3900004c858c0804e350365f4801a086f5470001c0804208012c13b180c805a08190c10020088058160de8002a0371f4000e8836d80030080a7d100ada8804e08030e5048364810208088d30018f8802208052c9000a5c807a0802b3d031af0800a080016f00ad648072091a88001e08016af014bbc803e08004cf00a28080e4081ec3d00077880240ad230007c08008dd0288d8800c08000490668a08018080003b231c30804e080689900027c801a80d8200072080bb43008b84800a0828c79000c788062042d24000a324150003008dc50d000030801846fe00008008003b357a300801c080003d0800059063b59002a080bcb9000b7c81383954e4006e1af228007008493430001c8848c02adb00360080033701a5508012080013908002c506a4dd00620801387076918800628cd7400400962f4002a0801675003b8880320801b9d000974801e08000e308001cf016379000c,
  0x8035770013d4800257d6c0002402ed38003c0802a9d00140080480e8bd00034086e7b5000108806221a39c000c080c2ff004964827a08011f5000fa8802a08001bb00c2c480260800b5102cb1880b4282590004c0887a97000138801e08032cf04821c8032080028d2ec5b88018080521f02004880040800119c972c08066083a67f00006c801a022c400046080023b0088a4812023603402a80804be3021a7c807e0801b310163a880b20800b233f617480d80800119080044301940500180c8c7c00380debb400ba08132cd000e8080d2357f5c023a0afb271000008800a0800b29c0a05c80300804b4301e8dc801a0805f5d011b40807c0a0bd8005008073810003f8808472fee0000a0802159000b1c80560c2f600012080405d00146c800c0288d4005208044a500dc80805a3eb59c008403d59c001e0810d110005e880420817a1f00012c804e08009350064f8807e08009c706b7fc81f43fa004009a,
  0x3a5900620027470000c08210dd0001888066080040717711c806a080813b000d98807208199610000fc802c0c269dd0000048028b6ad5c00660801ba7022ec0800c08006110049f8803c1221f000e401fba800540800b6f001ec08014120a28000a0804307027054801e08017f500ee3880300801da7000eb8807808002e32704c8801e08005154c1dfc804843d5ec002c892ec40018802cc4002a08022db000a908060b38df002e6445a94007a0806a070159b08030085e4b9000110804e0953a67000014816201bb30007c61a02800c8087f17b00017880e8080007f08000fb044a4900a408418e70001708030c29950006a2554d4000c0bac0c004402863c00900873f6700004480580ee3a4015602b620000c1d9718000e3f6cd4002208010fd002988804210a904010805313c02ea08040f90070408202080029502b6a48038c624140004,
  0x800bdd0125ac834808006fd1bc18c8026d08da0004608011a70d48448086acb398001e9191a4007808eafad00001c80822c0b68007e08018b90018cc817488bd14009008001df0a50cc803608003cb014cb8816e0802d6104794c810808019510ecae4809c0881593000084800e03acb8001e080094983221c801e03887000060cb34cf000004802e0800607233b388008030ce8002474767000060804c0f015a54803008004bd48992c800402c10c003e08012b506c500802428278802e20ad3bc016203551002c40800d2d0a0d988036025cac0010c63a2c00120800a6f0039d8800608007c305f12480143a43fc0028085baed00024c811608085db0066888138042ff8006408023090189f0802c082c07b0007e880405716c800120acb0c0072092d900006080c4b70005dc808a0802a7301e330807821636000020800f311947f4803c3545bc00ca,
  0x800b15103858803c75bde000520800269008784800c01b2940014587d7c005438600c0052034530036e08006fb0056e481c22bb6d00240034690009c0800ec30075f880460804c6701020c8036080e4470001208024080022d015018801e080c63500201c803eab73a0004635bd3400140cf8cc008e0800c0b003d5080061120ec004e069ee8001e1c3ee4006608000c1016da0801e08002410f42cc80a212d62000140b61e0d00000880d00874acb000078800ecde98c004c03ef1c0030080310309aa0482120800449306c2080824122840050081b9fd0018d4802e080059502fa60803209d8f4005a0ea8c800760802273001c4480020805afb00029880280800841003cd8812c08018d109963080500370100204183ff8005a080629f000e24801e5b94d80064080006103edf08036082e61f0000cc800608011270045d8806807515800a6,
  0x8016bd001044804e08003770063608062080869900e9b4800c087ab4000a0802cff000690808c080092501e6b8801c21f8a0004a0be4cc000608d1d79000080803c080251906de8880960c369bd00000480460800a7b0045f0802c088c64d0000f8802830f648000808005575af7588036080038b00415c80600803ff1054754800aa22268000e08012cd001ab480463c9f90002c08009eb001d98802a084234d0000dc807208027a7012c20809c0807f8700cf5880b40801c330011808156080014b2bae0480420801cf3000fd0864028da300014080011b0800377027f99002e1b25a40042080e9d7003f488008080003b080050b06054900280836b4700046880602a1a58002602d83c0012080110519c288802a13d45c0010a66cd4004201a94000562567b4000a0804c99000780805c02ce18007083ad08001808006650850c8801a26966c002e08006490152e881560800095134b2c812e0805e8b0063e08024,
  0xe030c0114132d1c007206f4d000105c2e300012080260b01404c801208005510cfbe8802a0863cc500005480141076cc00249bfc0c004208002b3034ca08004b34438009608011c5001974802a297c78002a0808cdd0080dc833c0203dc03a408001eb080023301bc15001656f5f80038bb3d980022080109d00939c8060080036d08005bf00c6fd003608042c500dd58804204248c016a080033d44512080100c5f40001a0805b4b00091c801c203c7c0014033d0400ac030e34006e0800c7300257880240803e290061d0801c0806803009e58801e08021b5110d0c80200800be100169480a008000e57ac5ec802c080020b02e33c8006080161b002ff8805a2946f4002201dbe0001a0b74e40012058bc800d812dbb8000408000591614f0807e080259d0b88cc804a68e040001e080e17100029c802e08000df080042503895900f0103e7804749e616001f2,
  0x89385c019e0928e0004a0801e2b0699dc806654b00000a0025440048c081b5d7000498808c0800407003950800a08010a50cf024802602ff5000068712ec00220802287010da0806e08025730012c4805208001b7021f60808a08655d5000114808408021b3001224808c0821623000dc4805a084e431000098805408073c900aa908040080015b26d870806e02d89c00940801a210029f48096080478301c3e08014031d0800ca77fa54001a7aeb50007c095aa800068b7f3400180800751001ecc81d6081a5a5001e10856e080759100039c818e08001074b5708800c080b54b000740801c08005ab0075a880480802ec104fb48800608046b100840c807808010690018b48006080c07d001050802c0804ccd0303f88048080ca7f000488800a08005a7029b448036080003521aed8800603ec4c00660800fa1009e10801405619800060794cc00880803001002e44800608000ef0b4960803c1ebb080026,
  0x911ac009201bc28006a0881d6f00012c85460800e2f002c888062d776bc004207d5900028080363b0473a0804a1d69b4006608001b7220c40804808022b701be50800c38b6d8006001d858006c218f00002808007c926d510805c1dc6a801440c6c1000d067fd10001408018350010e8801018b538002a0800eb901bd1480c60df9380048080058f002e6880a82a1128006608010f3001fa48066080095f002e5084200a623001ee080a1b7003bbc800a080064904e00080080800337be6a90802a0800281006184806c01c69c003608002bd17208880360801f0d04274c8018852094003c442a84008208021f50033c0806041ce800110080137b000e6080cc315b48004222cc0c000a8a2cd0002c0f18f80010c5f6e8000217ebdc001c08005c9141fcc8026022c7000040805c7d00c3a8809c07c590002a,
  0x6b198002808001b701c90880120808f99000bac80c0080280709540c8078080297500cfe4848603c4c8003808049e50007e88094726720001a0886dc003c027fdc00a659fc5800122a3e34003e0807973000d7880420809517003b2480227a4840004e4259040020083d62500005c809c023d5c00a2080578900b8e88060080277f0685a880cc02d7f0010c3ad1a80134082063b001570846c54139801a653c65c00a801eeec005808001610164c48006a09aa0004e0800b03618fcc8008418714003c11fb34007c06c42c000608a4c33000078803026e818003c0808225002820808611110c000a066fc0007a19041400dc08004b100518480440894d400780fcc34005a04c7a8001c080141b001590801251870c0098253f3c003a08016f7004f68800208009fd0c637c804e1cc6a80046,
  0x80043f3e785c81c60800df3027480823008007bbb4dba0822008002a50598208008080006b08000e56dd5310018085ee0003c080179f01b988800a08706af000054808a0800c9d05250080446ef70800405b4778002c0800b990026e0804c0814da30018188036dc3344003804d23400240985315000014809a0800d0f2c3cd08030c3e67000aa57cd9c01d47e340c0130080074b00c7d480aa5a4d20000a07c644007208000293c6b288084081f907000960806c080f779004ae881c4080004908000670781410328021210001a08035bd01c24c80220fd6c8000c08014b1033360802a082a7f700045c803e08001b70593f080300b06b00078184b4000ba02dbd4002a080013701bd28801208035ef000694807c080b6b3005a5480f00801021038a8481b88c1814005808004cf0049d4807a0800ed10037e88034080010d03000080500363e0002e665ea400180800e5d029514804208007b50147308014,
  0x8004c1087c3080307948b000322f33a400062ca580000a0802c3500474c804e725cd0008401a148006e080139f0029e48028080262903324c8024080085f003e94800e08036ad001268807601fdac0012080316d000618801e086c68b0000b48032024248003a0806ff10006e4801e2dea7800480f15180002020adc00760e3f58000208bf57500001c8046080103d1a9c8880421a09c400840875dc01ec04307402729d8380000a0707dc004a08014e30c8408807608005cf05274c80860800133080016f00fce10010080332b0021c0802c078f08001e080f6670002b4803608009fd00b8c0800608000f108007cd017735007e08007eb00d7c8801c080015b3c858081740800773015798814c0ff1000060080034700cdc08054083458003a0d389c0036080df73000918800e35503c0022081fea90003a8804e162024008c080010d025bd480820800515005820804a,
  0x800bcba011a080464b28a4001408005bf008e248034080cb9f00078c80e41767b40044080f52100015480280831d1b0001a4803034b324004a080ad05005150801213c32400187da4cc0010176b14002a2942280084080040f01506080e008be5f700002080a008006230043e082dc080019914926881f803bec802220256d40036094079b0000188074082317f0000a0800c08029ab002b88800c039b5000be0806f3d006774800e935528000a080048112dc14801e080062f18d5d88014030e6000660800b93686f1480180802e0300359c80042028540048081def300021c80020813fcd000358802a0800c6d006a84803a0800607018840804202d3e400b6037730003a08001c901457480b00e3a5c007e08018d10e58808108080c3710026908360030e9000241e063800060484cc003c080820900319c81ce080037704d158816e08017ff000a7c806a0801d63006eb88024,
  0x8011e7270914801808c371500001c800c080285d000a0c803c0801f9900bccc806a0329880008078a1800242d7a200006081833d0015a4802a9af480000a1f599c00060632a0000c08002650800685006f19001ea5d3a4003008021970e2d7c819a080585d001fd884b4080254b101730803c08000710c94f88006080847700087c801408044d7012b8c801808911400120800d8b001a90826e08066b9000eac8104080039701afe4800a0801d3f04f488800c338d0000240c2cb8001808000c71288c8801a0800f2500350c80700b8974001a0849ab90000408048cff0d0005832520000360800377a0f50c804802ee54001a0800c83021070800c08033fd004868800c4435a0004625f2fc0014962ffc004c08067e50039e480fc0800c07077cac83020d565801746b4e9002f408013eb0307288046080050b0212dc804407b62c00100800de704ba2c805a7de2600080,
  0x931b34001e08020ab04f1a880300300980046966324001e100fe000aa0800527004114800c08006654fd444804602d7980024080f79f000360803e1e0fdc00220beb600032080045500773c80300803a03002054873201a308002e080039700dd048108039cfc002608008276f55c0802e66cb4c00de08004fd011b988008080968f0001e880282591e800020800f6b01cd548046080001708001911710d900e06b6798006008012b316a1e880400328f80006080075100279c80268d31600028080151f0015f0801e080416b0014048018052fa4003002a06c0002082481d00034081ea08004a90116dc82cc0800e6b02b34c80340800a130418d4800c080008905910c802a34f3800006024dec003c163884002a04294800fc086130015e0800e7d0027d4835808052db024b948020080185502680c800c567bcc0010045204002a080243d00c5e88056,
  0x74215c0010d7400c0054068d9c000c034c1401c863ea84046256c71800b00d2568004008021b3053a1880442dabe0002a0209740058db93cc00020803637000ef8800a404db400d81f1cdc002008001bb0800209009f750016084db6f000048800c0800f7f01f110802c080004908000c10df289003608053f50021048094080029501fb6c800e0b37b2300000880220800bf50cc444800e0802f050007e8801e062b3c004e08000df09c130800c0b70f8006c2323a0001604ef9c003c0801ec500080480b60801b4101a11080060294640076080013d02e368802401cb9000123c8eec000c1255bc004a08bb8000285729d000200802ba30a95b080a80803ae1000560807c08059db00970885de0800b5739811480124c89680070080116f1ab668808c08051e3007a90821a51dcd4001a738b980022080063d00c384804e0822bf70009d88002,
  0x5dc498005008024a1001688802e080264b0018b48050080169312616c8018080052f29ffd4803008001c908002f50104b50226295590004409a1a8000a080321d01f854802c241ce4010e087a173000100801c5eb8e80018186a3800080811ccf004d9880060800df300127480160800bcb144510803208008ad007ef4801c76be04001808008bf00fbac80603dfc44003c08019a900363c80200d3874000c156c8c00d06a3434000892fcb4005e5f0748018801b5c8049c03a2c00018080bfcf0046b080ec082a2c50000b8833c080d5590061c0802e080250702c0048002082e46b0006e0804607cf74002ac0168000080845c7f000050800a081a2c900012c802a034b78004e08035090008ac801408005cf0cac4c8036b654a8004c08003ad0495c08044080c8e300071880420801f1b092954801e08004fd2206e88046d62c3c009e080007108000a704f31100940800151038ce881a6,
  0xac52000820c2b74006e01a84001240899b801ce08001a55ed8448462080315d01c2a880b0080b11d00165880166ade8c0056080035f0800515004b210016021534004a918d60002208035d5057654807a08028d900453880dc08004ff8b1af080c60a68e4005002fe64001e080bbb10060c8801608001394704b4801e0801eef032be0803208001c100a5dc805207cd28000208011f5000d248076082d5890001c880060800a8b0074948038ac96b4005a0800a7b0015f8804e080106928b1cc80460800119080013700d711001a09742c00fa08000e9033b8882660b2fcc017452528c002e187068001e04aa2400720809fb30001f8810a0803cdd00cae4802208198af00072080300800c4167ce00801a063db400240803ffd008644800a0804bd90050108012084a7050001ec801a0816b950006988048190d48002808054fd000f7881040816f1b0023f0855c0800869002bc8806c080024b33dce0800c,
  0x24bad00004083bd29000048826608023290b198c809a6fce28009c333ff0037a080074b01498c804c0800059a5777c80240335f4004a023f98009c08066d100b1d08028080f175005fa080023f5564002a1d0278000a080065b00e244803203a690007808ec9db0000208022080064100ebbc801808127210001ec807a49b418009c5794000018037f9000580f522000a8026bb0005c3cff88002408003a90053b080be2f24c400ea080441701278083188bbb7000f60800f1700594c8458040814001613d298001e08000b30261fc8030239ebc00069712e0002c08088a50011488006080095f006de48006080b82100079080247b46e800302ae198001e27934c00220af9f8009e086f8a7000104801808006df071e64805aca96780010080009508000ef2e7d19001202d69c0072183f00009e082ef550009748012,
  0x9a634c00d8080070985dc6c80fc2d178400be053b38003e907dfc0052081c39100013880620842ef300029c803a146c700018093540005008003711ec460804022602000242d0b2800720801625036bc4801a0806b890022c0801cb7ee38003008239270007f8802a73dc4c0008028f640082080035f005640802c080a40f0008388046043f8c00d8080226701f20c80d208002cf055a28808c080005308002e3035cf103dc0828553000558828e0d30bc00120801da50026e8804e021c54003e587d20014208000f1dbfa8c808a020058007a080115f00d3e48016035e380062080b26300034c800608022db0051588006809ca400360800985049d60803605b0c400521e255000aa080f7510005cc80d20806e450003b880540801e6d02a7708010037cb0001e080727101653c801408001c108003f1009a35003aa5a7b801d608fecc900004c809425f22400aa,
  0x80a24d009d7080be0831e590000fc80200a1b4e9000014805e080003d3e15b8803808023a70467a88046d264140170080067900245c801e03e480000c08012531526d880402f36e801040800c5f002ce0804689a69c018e0801f75002e58825808020fb0009f8803a080004f0800071041d85009010c2240140080103d025dd4800608130cf0001b8803004dcf8002e08028bd00f9cc803c0830d9700018c801208001fd00b2508030080079f02229080725a825c01dc65723c02460803fbf002768804c0801f0d002eb08050080025710a3f0805a080102104653480be08040a90007e0805008013bb00f680807001a9a0006c08018fd05f568803c0800a61030d5080060801fe100dbb4801e080d9570003a8801a0800bb9040aec8214082a99700006c807817fb5c00a2080008b047058800e0811ca7001f3c80520fa39800960800773107f34803c080e0710003fc8002080094f18787080420802c39013684803c1814a400c006fcd40354,
  0x80028795efc4806402aad4001a0803cf1009620800605b3c400ca08000b5080010d26c34100483d2690044c080202d1035f8806a08000e9114f5480fe0c85e8006a08165f70006cc80263e0fc8002808000e56ae8288006064b3c00240801bd90010a4817c20c98400040807c810098ac8146035638009672effc00160803af3003ae0801e1b4aac0026080023301277880c60777dc000a08006f764ab988050cba99800464e8ea400560800d79526ea080aedb55ac001e080337f002318805e792774000201dba80010057af8000808016d30a86c88090034ac80208078fa8010e080041b08007bb005f4d011441e6a4021208c237d000080805a307aec0066080009503f700801801d950004608002e300686480300800a670dc98c80741e53b4004008136130000fc80621fd5880052080004308006830630fd000808061f100150481683c8b240012,
  0x8006d90279b480500802443000704816608008bd04603880120800185103d94801e080051527ffd88030028158016a7278ec04c8a39ebc02ca413960007008037a300a140803c080da51000618803e0838b0f0001b4800c56779c000608607510000c8803408000a30455408038ae7df00028080003508001af05ee01002c0800e3b02060880281cd5f800ba08125e70023c4800e7ab3d800d008034c902cda880780801ec5030d6880440800c9500277080460806c9100161480060800d2b007368804a080b2bd00595c808e0800b150243d8804e081a78500104480b611c0600016080062f00dd3480b4052074023a0817edb001a8882d2080d9330009d4804e08019a30a6eb8801c0804ea1000d2080ae080017b024e0481160f01880010080175d0b8ea8806608003d72a6264800e02c5d001004c509000263ed4ac0048080286700c65c80d20410f000482cb6c000c40853c150001f8803c0894d690000c08032,
  0x803413001dc480780522240014080052f028424800408005fb00f6e480900221ac00c008002a511e20c803e869b70001223378c007008102370003e4805c07c99400c6747518027625598c01144c9534004c08dad40006087ea690000f0801e29fa5400720801dd7005d30801a0801dc5009a9c812c09b56401686089d400d636901800e60c6e14003a080c34f0020b88012c18b9400a83820a400182b7184002a08938ed00003080aa0800a1f006484802e080072700c6c0806c3d5f4800540800b9b1c1340803e090014009a08012b915f210823c1745f8000c080038b03320080160805bf100158480420800293161610807808010c1005be080263a74a4003403f5ac003c0804a5700030c80960800241012318805a08000a7080041b08019d000204ad70002e086c821000114808601cca800120800095231a5480160803c0d001548802a,
  0x9488c006a0860f25000060816409cd34b000008816608009f5011ebc80140804d2900905c806c087bba70000dc801224d6b80034c6750002ee080050b004bb481e20804b0d00392081fe08010c1459dc480160800c311e9be88012b9466c000c08003131c29e48038605f2c000c12e2e40012317f9000280806aa300d2008036080101f01dd54802c08006553284d48022080069d052638800c08001194786e080ce046c9400122b1f20001008052c3001b00806c0824d070000d8801a80e61c014208000e306cb108020b48e9000a80809017003520806c27a9b800dea60fcc040eb36a10005208003df17b074800c080005908002cf09510d0026878e5800a2022e94006c0802e57002bfc8004080006103f4ec80900800d13001bfc802c01ca8c00e4080c3170004c4801601a058006e081e21b000f1c801008001d3019e0c80180cb6ac0006042de0000c100006716a148801e,
  0x8000a718fb788004080033502e2f0800e0beb7400d23b521001680801bbf0014c082620803ff101407c802408004190548648092080101f00b810806408e4f71000078802002a1b801140f6320015a9e0454005608015370b608080461a994c001e01b19800200820825000ae88082082035d00063c80fc080006b03855c8134080a3010013cc817e02ee48004e15c6cc003c080337f0026c4800c4639a40006080150b0a776080260800277c098fc8034080139d00ae9c82660c60a0011e081b8bf001d4c802c0800869031e648042080029388e4d8805208005270062dc807830288c000c08008278f040c800808112eb0001fc80822eabc8002a080038b028d9480080220ac01e6038408014e081af5f0000e48026080004f080012513a511004808114070014e0801e72a9dc00700830b9f0001748128080103f5c92ac800a0800a9f003660800c2a3a6800441cf840003a08578c50000fc802c,
  0x800a4901181c81b452b23400ba080314b0008288342080e2570004448038080e4310043b48018081ccc7000b2480060340780010045df80098080085f0968f8801e0c4a727000004800c5530e4001008001f321b1b48054080028d0262448026703f70003a7bc5dc004aae0bd8000608016d300a99c80167317f0003c080268300139880fc08000a704a1608038d470b0023408fb12500003880ba086b6400c0c1db0c015004bed4008208002e7036870805608005a7017c6c827a54f1b00048d33ec000840803173000b588050359c98003c080368f004b2080940820af10000788068049298000a13a0940054080005908000bf04c2550042080035501bb888026082f51500004c8042081a64d0002388066728c9c01660803571002a0080c00801a6b05b680807a080068300bffc80940800035080051b0efa2500c64f4f28012808000b51f4588800641968c008e0888fc30000608044,
  0xae8bc000c0424e400125f2a08003622ae04007c023e2c0018262ecc001e01ea38001a15431c02d008e8ec02d608012cd02658880d0080169f014f58804201a7b4000619b768003835be98001c04c410000c080b28100ade8802c08012473ed100802e08002650065048018081dd13001104802408000ef0420cc80805560dc006001c61c021a084bd1300040881ec0800bcb001aa0807208e90e70000248024050a84001a08001f300b900801e08010fd001e14802a834a1002e2082895d00017c81f20804b770431188024396680007808001f7010d30801202ea74003a0815797000438805a080061f208884804e0807207007a88802a388d94000e28095800040805a17002f7080540933b1d00001880480800257008e3880180b9058033e0800e8f0a29c480360462e0001008007c305b5c0800608002870fe10c80fe771b780072,
  0x238e800186801b800640802ec1001a10802c0804417000c68802e8f4fb400260800cc7209d7080780802fb3014f208042080058f0061b480180810e8900291480600800f4f53aa04829e080472f000c90800c0c7218003ea0664c0052082df0b000198804407b730001c08051c10046c880aa0800f7f3db5e480b23300c0005608008ad15a5c48054046da40018bae32c00460804f85003a50809c0800a7f1b4878800e0800be17d699c801e08052e50002e08012082e02b000b2c80ac08029ab00200481d40805d6d007ecc810e0817e00054080045d05fd1880da08003590d9834801c0820a650001a48044040afc0004080072703d08c80320800bb900c9f880820801d750030e4811449dc4c0284080f0c50002248114557b9401a8082dac900048c8012080051100a0c8802c08134050010d080544373d80028080026b080048100cac9000216e784000408005db0fab3c804e08006df20d150803c138f180062,
  0x4a74140572260f50001c073f98002408001df055710814008137e70006d080181beba0002e08006df004ddc807e2fab580026080195b0175c480060800295069d1080360804223001c24800c11cb24001c080392f000ad48002080018dd3fc10805e7c211400d202ac9000aa080fef30008a480040a2bb9300000c8002080b4dd004f70807808007d3012ec080ba08009051554148046194c4000186e9a90002c08009ef007298801e0800c2f004bd48088da0ba4005a043cf800a80800329170e9880a808001f7262b1882a612e3ac042608031db010e00800208029a106038c827408001cf0b124c800e0806023017b58803caaa380001e3536d4003c0df09c0006034e400058080821f00c2708038080013701d4e0800a98d324001e0841a0d000150800e2a430c003c08f27c00280811ef300018c80480aca94008623b7b0001c01cb480008,
  0x21fcf000c203b644002e4029f001080800985003d2081645c3078003408005e744cc70801e9b3634005612b0a8001808132b5000ff8810604c26c00d838f9dc014a0802ab9005d48803e34506401ea06f228011a08000c10c4e24801a5c66b000042e86d8010a0218a40040080110500c3e4801408001910c42448024080362306ae14800a080ab010004b0808c614f6800720850daf000034800408017f300ddc4806e0813e6d001ab0817e10485c026a08003f1004f8080c202381c00ee0801d95082aa0805a01f19400142680cc001e110eb80084080bc23000200800ad76c64008a0800139229f98814c0800f590282408060080a1ed0008808016086a5a30000b48014b26eac001e0800137080026901b351001808029e90007c0806411eea80162080008b08000b323e53d003201c790001001f0b000b408477a90000488008082e33700047881a2,
  0x86e9ff000048805a08021f50c14c4807a08008cb168dc080b40800059080022d08b9e9005486cdd00018674380000607478c007c080204d157cd4800c3757bc00aa08028310bb210803a03cf54000636f6900008031e8000c0412f00009c0815ea70002f8821c08003cb01757080fc0832ca5000088801e0817daf0006ac805808000c708001af174f6d0036080065300d140803608000ef59c82c802a47298000360872d5700009c8074cd012c0046080c6f10001e0801801deb000689a6ca0005e180000789a4d481a6120cf8002406a45000ac0800137090558812808008c30712e8803408006cd01a7c0806601b69c0042aa6bb000ec6804b80148ac897802ba082904d00008c80b408026d5000adc802a0800dc70022e8808a08042530027748082080003508001e70a26c100482c29b0005605b96c0018080036d00476c8052080909d003ff0805a4006bc002408003d755aab480d2,
  0x7867e4008e09e520001e8e2aec003201ce8000040800c0b064db88018080085301dc8880840800f3110a7c0809814f51000dcb3bc9800661308fc0026527fc0000608019ed1fc6f4802a08026530046a080540801337002c788064099c3000180c9240002008017b30e830080dc0804eb3003e5883380cf36801c608003372f3b7480560bb6600004080a4210001c8803202ed5c000a08000ad0485a0802c034948003a08035c3001374824e4fb898003033f398002208016b50a93748006080667d0002e88032081f7cb0001fc8018080015b090ea4800a080014b025560803808006df7dd73080840801343026d68801e10e26c003a01de38003628de2c000608016db0a5fc0803c2a98e801560800c252922b482c0081a64b001a0c809a0dd2c8004a1a0074004602bc38026c08d470004c082ebd700046880183586980060,
  0x5b94c00b804e57c01260bedb8006618ba540132080013d02f9b8803235069c0058080094f05e5e4803c08002a5029b7480140a572400b40827f59000c8c800a08000670800397040489003c0806c8f002e50800208003f10042a48078080083f1f0234803c08064f10005148030080ee09000994803608004bd00f5a880528a1974003801c73c008e0800133080027701c96901e6080e74700464480b609d850003a080163924342c803808933dd000044803c4b9c8c001c0802ea5002c948104025e1400ba0800fbb0040c0816008006ad08008ad00258100d21cb89400c202a8f8002808005cbce99e8802c9bad3002f23cc1a400b0080fbf30053a4800c2cd8b4004805f47c00c40c1e3c0060080010108001f3023725000e07ef20000608292f900007c802408003f510fff4808e0801da5041d90800c080159702c208801808032c907c66880720800f670787ec8044080335f028c6c82ec13cf740014,
  0x80406700207480600874df70000ac80103ce31c014408003b360ea84817a10aee0016871b2f000f00800f6b02e9b0800c08000df080013301b1090026a20214001c080123108e13480a4025d54001208036310023d8800c01d63000180800c077a4020800603f10400600ba34c005208008cb394b90800260235c00400800fa70c3e1c803e0800d8d6a09f0807809ad8003902f39e001b40800abd0051488020080291103cc08800c01b5e0011464f6d801bc08000ef014c0080d8090db3f000010801008000e3080022d03e011002c02966800280800fe9029028807a08001df0083cc800a0214800012080495500621c80205df28c0040080202d05603480440825d3f000e14807007f49400121bb0d0003c4709e8006c2a24c000a80801867061890818008007f7002970806c080008306ae78817c0800883203e6080a0080151f03af20814405ddf8001406c6500096,
  0x5e694001206b0a8000a080008310d5ec802a08000590d7160805008001e7024ec08016080c1090045b480ce0806e3b0188a8800408037d50045f0805a31314c000621c0f000180b880000e40800e57104cb88114036750008408005ad1e25f880020803ff10053cc800a0416d000443fe0a8003008001f308002950290390034080e4b50001e080de0800c83237444807e0802e0d0262f8812204fc24006a0ac0b000da0800a6127c0dc804e080016f00a780800a396e9400f208005e707aea880be2adb8402f60801e1312ff20813ead584c0066054448001e0295cc008401d884000a0fb880002a080063dd059cc8006080029301266080300801d3900534080060800f432f7b04804e0811cf5001a5880560802719007324812403870c036e8c081800603c5818002e1c11b4000c086ebe10000fc80060d08d800cc5fac9000144ee4980006,
  0x83956300006880400800815215748803808021491077988010080b43d000a08805a08019cf00552c800e22958800240ab7f0000a0800b8d001f14807408002393a6e348016080063d02ff28801208002810182f48002080024b0078208060093be0009a08002ef019f2c8042b2444800200800c0b007fa88112084938500009c800808094450004fc801208000a708001eb2787b10054052088021a080011b080028700dfed01faba880002d603f454015c02638400760800c11010950801208061f10007d480a205e5d8000c080271701af10806226366c007c0800cbb02e7dc802c08d9ea300004c80240857cd100005c800408053ff03798c800c026a0c008a080003508001511458610038080076d002410801002751000360800e2700696c80560814f4d000848802808002657d881880900806d390185288018080d169001c68801e08005bf00b2a480740803c4f00e014807202bc3000d80830f8f000860803c0289e80018083bab30001788306,
  0x800a8b24d37880520801f75001644804a052d900004080424300988880900474d800784a7198005a0a9d46900000c8056080082100b85880240858eef000170805a376b7400a029b80c002c5412a4015a65d7b0052e0801bd100990c80200800fa1002e84802a0801b4707b9408088080258d00573080020807ced000524800c70dc5400300800233021a248088080f2b10002f48066080059f005c58802cca880000540802a89004778800a2403b4000c08001eb032244800c08559f70000e4800615e1a800384495b80180080a2470043e8803408009f702b890802008007eb02da70806c08007550066f880360800dbd05671c80a80801f0d00361c802a08254410000f880360800c95056564800c0800d0345c694800aaa2ad0005c9d43f800245a809000840a2d2804126f6c0c053c05a7c400060800b2da6d0c0801608003f14e429c803c08307c0018080010707131c804a,
  0x80881900680c802408004c1007fb4806a08000a7aca52080bc0801bbf088d48801c083932f0000f082461d8b9c001a0805527000e30801e080b6b300484c805e0800b5d019e48800208007d3057374801ea72508001003130804aa08003cb09b46c8036080089f00c498802c08000e5077b40804c24d638008c63ded000be027b34000c39c3e40072080665b0003188032cec92c00184b0b8c00487aa0bc00fa08003777cb78080ae624d7400620f70a0004ed00cdc005a08003373ec65080a80520c0000a92fc7c005c0fa03c0018080662900a4e481440802d4d000be4801e0800427726e0080d20e6aac02e60807a5f0004b081400800e9501c570807808000c5080011b02c7e10004082e21d000af8801a0ba2d4003cafa12c00fa080006b1126c8800c08002ab16a6a08048037d1000540256c8003202a62c00401e497400a808011d100828c8026,
  0x8001af068cd08008080469d0003a0803c075d5800102770c8002c12fad0001c08076c30016088014060770004008024af03765080c8080aa4d007e8080581f2ff0005608033a100be4c814a0726b0015aa8089401f2264d0800126125c400020803bff007f90802e0803dc00aa0802405000f20801e1ba71400dc028c8c00500807e0100023c80ae273a1000122edac4000a0800269056ec88134080108707e1f08016202164007a01baf0008e08b9d4900002480a80c65dc00081403fc0072045eb000f008044f9006f50802e04e5ac00860801381007f188058081593b0006a881b0080645d0065e880b00cff08003a080931f0001ec81320879e6d00018081140280c8030e657c44000a0870c3f0000a8800244c8f4003608007c90a8f88801e87796c00643b4f6c001e0804c2d00a1e8811c081650100034081c2,
  0x80041908e7c4800208002e301f07080e40800f0d0d892880280801ad50037c88018088f6d100010880140276800010c3582000c6081963d0002dc8186089cf5b00001880020800f590042f4802234ea8000b063b6e0003408141b900082880240802479001290800226d2d402740800f4f00bc4c804a08013c3006eb0823a05bcf40154a54aac003c080933d0003cc807e08146f5000ea0810a44dcdc0108af0774016808051a303196c8016bbcec000d208000970285b4800c0803a15070b3c802408008272b200c80320b5328002222e51c002001ddc4000a080003505dcc082e408014bd047948800a5fbd7c000e627e080006d1ba7400060800115dcaf508052085b3c00380800b4738c1bc805208008e900241880a40ad6f0041e080018508001cd035965035408b91a300003c8032080a4e1000cf88022080d2fd0001d4801208000950337808038d9a590000c0800b7b0282088004,
  0x25f5a40042080052f516d00801608000250800425158995001e081836d0012d8806009134e90000188024080c76700243080d8080014b1870e0802635495c005e085f0b300019880300809521000bb8819a08000c7080028309abdd01740806e7b00282483287c92b4000e552af0000a080013308007270170dd000e08098bf001ac0801808000fb4c6570803a06435c0030077424006602e59000480800fe90043e0805c08066f5008938800ad756ec001209b8b000300786900320080116325463081660801fb500243c803e08023b10131c8801608021c7001854805c080293f0668d4805e644988000e94f2ac001c7bd11c0012088c4250000308042080069d131fac801e0824d75000090805a03d29c001e086ec7d0000c080e601e3dc003609e77e9000008805213dc4c00ae111cd801ac2dab5001ce080914f00a88c81fe045cc8019040699800060806c190003848014080025978cbfc8028,
  0x909bc1000018806e63c8d40040046494005c155b4c00f49e634c007e0801741089cd0818c08000433f9648809804b878004cac0f500252967d4c00200bcc9c00284c3c4400680c3f7c00f0336bec02e004055400ea0250c8006808053ff0012c8801606069c001208003717ca0e8806e05545c0016081e0070019b080260805e31000dcc800c0800dfd00119c800408045ad00204c806e0406d800180800c25003ba880060806e750009dc805ab455b8002a08002656ce68480c607a93800460801a93007dc4800c2c59d4008c4d5fe4001679fe30007a0803607047164807e080002b14708081ea66957c003c92976c00020f55d0002a32d0dc02801224cc0182b5ddf800840805777003d108058033360005a0805ffb001a7c820c0800a937cebe480a84cbbcc004c2cd09c0074,
  0x1588b4001c776a5400440817d0b000fdc80ea080309104dde080a073e8a0007e080047f008c6481260801d95008d78831a08108c10006d48142080051b5c7ba08138096087900003080a225bfb4004a044ac8000408000470385508042080015104cecc80020800b6f61aeb8806c0802f5100b8f080b80800209009840800608014cb0013d4802008002230167ec80540805383002cfc80e2c7ec7800bc152230002a7f6bc4001e08001a308001b103f98100544076c8008208002b301c3ec82c466b6ac002a080006d080009d0f3ca90008082589d001178800c0a3e70000a9c3bf4007408005b30776b4818a08091510072c0815c08cf76d0000188264080097704ddc0806208035b7000694801c5ba16c00440804c57007e6480160800e9b057f3080083816800006081720700083c804e966ea80060080258d006a5880243716b0004c0214f8002c080c707001820804e08003cb0af214801c08014b70894cc8012,
  0x800a6701194c80080a150ab00001480480800ce50022e480baa973c8001008601ff00004880cc06d6e005c00800d2b0213e082880801139060d70804c080071302b698803008000a33ceb08804202fd84001e031e18005c03d72000460803059026f3480680800869ca007c8072080bd19002f6080160800edb51f66c800208006f11b9230805808001d301eb4080183d4310005a080416b00609c800808044170093c4806c1f291c00a00800641002634809e0803c85001858803408002dd0386d0800c080045d0ba558801a0ab044007e0800d8100870880a008002a1156678826a0ea15c00502024ec04d80806e3b000abc8012080bfb9001a4080180d7c10007e0800b7b0d02b481200d96ec00247567a400540800239027da4800e2e5ea8006a131394001a0806ee90004408054080158308bf48800c080026ba1e78080960808c6f000f6480360800ffb00a0488024b0cf20001801ce70001e,
  0x804d59001ab0804c08061cd00c88880bc0805cd1001ee0804808006fd9889f0806c448ad805d008003371087b880b808287930009a88080551d98004e68a40c002804617c0014080aabf005cbc801801fc3c007e0800dc90165588016080490d00117c80080341fc005e080032902a33080060fb4b400660800655080085100310900380350c800040502e0006213108c00043a295400540876aa50000fc806e02b01000520801afb0e5d94801813a5bc001208b9680038080017500e1b880102c7318007e1d7edc004a132728001008103f9001ab8806c08001cf1294808006080062f04469480420fe010002a0816f1b00015c80a808008f9020c4c80de080061126be90803005d93000900800a4900efd0802408005930a42688014496ba0003a0805c1d003504802ad246c8007808025f700070880303279d8001e112404004808001a5080023904f0750048,
  0x8138a7001c78801e0801e4d00820c8034080148d28574480120239a0005401e648007e08009d90762fc8014080082702315c801610ace8000c202710000208000950700fc802ec589b0004e0bfb7400e603e8b8000a08005cf04484480f00325bc001a080002508002410f4d61001c07e348000c080141b017af0806082857002fa0800b9300d86c84fe0800ce502bf208068100850005402d098001008003d7037548805a88c6bc001a081e7610000a080547cef2800249cc2f000400801eef00561080cc08087cb000b28802a0c56340002080249b0f57408024081666900015880425dfb5c000a08004c73821a08062081dee50016cc804e0800e090f370080480a515f9000010801e15f5fc0006c7b358002207f7ac000cb473ec00261a2a800016319044001a03ff20000411abb801200800bf5120ac8802a080010f02d48c804a,
  0x80061700a9f4802e0800b8900c15080146185a8000c08005110153b08046080263f0bdf9c805008731e1000154810e37ff780228535af806b408018c100247080ac08029690009d880120817a1d001c44806e08003050325488004041f70000cbf71c8001e5b04c4001410168c002ebe4da8001808b9080006080002918c9b4800c08031d50188dc801a08001bb091fd080340804dfb01b82880202b9408003a0800c8301f824800e730d18003cae7760001809983000100859acd00003080500834b13000070811e08bc5af00003c800e22ea2800300bdaa800460522b400062df360002a28959c007a080260f00e18880fa11e7c403e003013403960800a971298988010080440b007d888078080ba7f0005e8800c96843000320696f4003c03a444002a0800b65164060802e382194000c080078d0e05ec801e080040f3173108044,
  0x237734001820893c002a0803ea10005b080f0080009d428890801e055624002402c36c001e08001b79b8b1080288541c00032052cc400540807a27009d0c80cc047b040142080096b00fca88018078288001e09cad400f008006f10054fc826608af099000080820808025cf0f62d080604d1990004e0810b950000e480420800ac1363e708002080139f3104d4802a03e638000c6c5860003a08065a10015248096100002b276a8080501fdfe0003006608000340802b6f000b5880626fb77402440804df9000fb481da08049df02ffe8800830d2f8002a07e7b4019e506378032a0820cc3000304802e0801ab901ca2880365db28c00020805c0500f208801c021ea000c20800883003db4804c0473f400ba08017d503a530802c0803577006058804625cfbc000e0800727066790800a080fd31005c7c8012080095f3f1038800802772800ae,
  0xd3b844001608005c90dee108180080090500633081a0060970064808001671031c0801008034f1009ea080320901fc0016166c50003008083210017d080f2080968f002e7c8084083907f0000ec80242036fc00880801645003984802408000b5080016702619d001404ab6400484c8914004c08000c7515a84805a0896f89000060804a04f5bc0012080122b14f0c880523fa38c0042085eecd0000c0800cb32428005a0803afd0008ac80c00800e271d862c800c0800ce503099c800608006494706d08008080099b489bc0805abc8ea40054084a6ef00013c80e873998c029a08000890dc6e080480814687001830801208de640018344afc004e16ffe00056080045500da448322081160300195081ce03105c000c080413b000504800ea2e9e0003609938c00100805e39010efc8050076fe4000408004ff21ae3c80e60801471001ba0803c0800683003c9880480808fe100df888072,
  0x76c340342080095f003308832e1557cc0012035778003c08008db003b10806c08038410104b8801801f0380026080a699003494802806b90400181d75940018203f34005a070998001e08000bf080012505e50d000608009eb030030803c08373970002e88050bc1ae800360532cc000c08000b514ee34802863888c0062080280709aee0801e6aa204001008a76fb000024806238e48000a80802abb0023f080644936f8006e08001990623cc8078676ed400660800ddb04ba3084380800e1d2e6ca0844e0802735003c0c806808005175e54f480c0085c6e1000104805813b324002a08003592409f0800c08033d300427880e608034010017ec80120800137039c3880227a60dc00240800101037104801208001c108003d1010b79000e06bfd4004e0500000016080946d00243c80261f97a800342921a0000c31aa78000e13fb340004080138100eb448014,
  0x8005d501b880817a0800a1f2c0b848048080069d011af4801008033790596dc801e0212a0004e0811ed900153c800c2e4514002052987c000a08017e10d5588802a093e40100000c800e080003b21a418804c38a8d00012080d783007c8c80200da65400a0044ab400083746740012080561500638880f4d07f10003208023290436c480e2080062b3facc880fe3452cc016c08002bd1bf26482a20803cb50003b0814a043e3402a487e55c004802b8cc0026203d68002887b7d8001a08006073df2ec80460803a7900097880240807939005280806608000a7039f3c80201d49c400060802fb3024388807005fbc800620a0e655000014801208001f70b31e0804c0d5e28002408001a50800259041dc10054080c635001368800608021e912f4bc800c0800233006f3c8074165e6c00a208048ef0094e88142080118d007f1480020800709014e40804608002ab0bff948042080001f46b27081b2,
  0x802275003e4c80020800d79024f588102089ecd100004480308e888400c623fbe8000408002f50eb260813e7a40cc0062630be000062eeb2400040801c1900222c802c07c0cc0030080008b080017501b6d5004008701a100017480aa024c80007e031d4401060859a8b0002e8812e0814ecf00038c80120802ba500b7888010080149f00394880a4148130012a07da3c0194b682ec027a0800a850059a08014081b803001c8880063e4fd40036311180000c080019903e918802a293c44008e0800ae703ca9880c60801b6b0013d48060c2aaa4001408015bb004d3c805e080011506b7a8804e83ca0c002087b51c000cbf48a4001c5cdad400324cb128006a08003f5018c0c800e081d2ff000188800a084403f000144808401a6c400501fc244010c0801079530064856a0806e15001ce080c808008c3877810801e080c911007b8c80c4080b1070033b480e6,
  0xa9728001e03d7dc001201ffc8000c080094d0046e0801e08021b5004b9c806c080f925001e6c800208008530943e8809a08013df01992c804808011a73d926c80181f48440006244848002a083a0c001a080045d0fed4082d6081276d000364802e342ee8000c08021850a07a080800800f6716a120800a03d3740084777bac0024080bf3900135c807e08018c70059408108080206504f6b0821608002c50d817480120803d75009f60802c08017b90017a880060800151080015b02298500400822bef000da4803808001cd6944fc805a23fac80012080074f0c4544802845d1f4006608014bd0679f88044a9fbd0001ebb44f4007808001eb00b1748070080023300e22c827640c338021c0802b27047220800c0801f490009488032080ace10022b480120801e0700514080480802a55001510802456cfc8001627ab3c0032a8edc80108080bf5d0072c8800408003355c49c0804208017f30041c48030,
  0x12fb98002e1126740066068880003008003a10106e080480800bcf003ed0800c322d8800780800dfd530328800602b4dc002008127b7000f8c800418a914004222cef0001802b0800080080003b080010d056f81012492e9680072178fbc00ec0c81b7f00000481da080026b267e0880f454ee20016408020b915ec68828208026ad0a585c804e0e64980060802ce80028080037324fbb8801a08001c104f13c807040d7fc004e080024b00a488809e0800125080027703f405002a080025700d5e8808208117df0001a4801835f0dc007808012df0032f48014080d40f0005e480400802e9d0030cc800691cc500008a94440001c080004f080050b06de49001433d6a0001c08002e30461588090080059505680881e808030cb00548883541c1f90025e090b06b00001c8072614110007029a330017c09d6b8700000880240802d1f06ae50805201ba5c000208001cd009d288028,
  0x80277f056864803c215aa4007008599ad0000b48018080ffa7000e64801e08021f5014cb880380800557358e28801e0800dfd002e54801cc4af94004a02e930007608000df08000e904293d011a0816739000150846a02265400780801f4b14c50480c4080203306efac832a12ecd00066317784000e080031d01dd98802408045a302b340800a0800f4d001fa4801e1e78f000080cc86000600805a17006be0800a080387d04f6d4801a5a6158008a03d9e4000a080147100315080060805f330003cc802422545c0032024d8800280441d8000248c12400120827415000a0080ea89b3ac001e080295d000650806c0b59180024b2f730002808176e3000d8081ec0805347003318806846448801fe080035996da44812c080abb900189484e0b8646c000608f18c500005880161a223c000855315c0040080cf550002f4800208003cb08003d101a7590028a16b680080,
  0xbb3b4c000a34bb28002402436000c008046330012608020080215b028de0804e021f2c001c08525d900003c800c080df5500165c806208009eb006d1083340809f530025f881940802eb1000d6080d608000e9250c8c820c0800e17001a0c80100802531011d248014080118d0016b4802a080085d04ccc0804e08002cf02ea0c80d608023c5016ba880240d6b30002c0268a800060801e130020d480ca08035bd051a68806608006fd0d2f8481320800859009e2880202a20380028080040f051888800e095134007c1bbd9c000e08002512a0ea880300802da9023a288046081f8cd00030c803e0935785000020813201c904035e080006d080074504164102944ecd9800f20800c8905d734805a08003b3657a00800a6a2b640008568484001208008dd19698880884d97a800300804db10015788170080061100d6d88012080634100e23c800a080037305a9308042af12bc00aa0800935d7b9d8801008003370af4888026,
  0x8021730298848076080213500697884bc1a3490004e042e64004e2292a8000c1b30000014035138001810e7b80024080073703692080546dec88000a08001b7d0854c8044080024108002690189dd009c04984c003c12a97c00220801fa500ebf880e60f244400100800f590013bc814a080119b3f7038808c01d110003c080098f01ea88801804593800348d678000322f88a4009401df94037a080068502a10080a03f66c0002a01a2a4003855d674004ec36b600070045d80000c0b77080008080434f000488801205994400360c73d800fc2c29700028163380013a0c96d4004c083450b00015c8078080073702c16c8086080f1d500047884e60800a9302aadc80821523e800b00815f230024288010080842500334880120800ef90014c480f83f52b400185e7d9400b208000c10e6b808002,
  0x800f076b0260801e0aa8fc009636b34800720800151494054806c08079b1003e0c80520800a13001908807408001676b0f308072709da40010080529d001a7c808a0802c93000648800e63755c00340800b9900180c80380800107065edc81180811fed000fb4833208ef88d00001081ec080109303fb3880340ccb10006602e80c0018080505301e72c803808006410342d480040801a2d00519c808408009710354e4803e080020b007b88801c0803d8500fd20806890c850004c08004a3003c78804806571800960800071029b1480480802b1300537c8038080067f0387348012084ce170001788036080220900502480b4020b64006408002594392b4802a0800eef00655880080803b23002a8880520800aab005934800e08016e523a65880be7f833c002a083814f000168800212d114003c0802965020fd4806c0849f870001cc800a0800dd503732081443ca6f80210b43af8008a182694003e08ad62d000098805a,
  0x87bc0700008880528f5794004a1e18d0020408000e508004a30164a9019e045c44000c22e124005e2e0458004208000a718e30480800802a8b000a348354654adc005e0802cad0021f08018080002566498080b4080102b0011b8800c072600005a2d7cec001e8214f0003201e62c00220807b0100b058806211bdfc00281aaf9c006c080010f65b65c802c080521f004714806ac9b2b0001e08023ef05733c808c3894ec0004081d0b700147c808a08002390a2420810208012c132094c8126080132d34683080c208004552484dc80180800a970069c48066381f500006080011508002dd03ed1500960801aa7000d48808409fad0000c0b1988007608ffdc0042080245f0109988414c70e6001ce2d8a6c000808001f70229c4800a08008db00a4a080300384000080088a3b90001008136081348d0013a4802a0800f7f229d40800e0800595067e4c802e0525a80014,
  0x8047c3003714808c08035ef00ea4c8046215c28008608182470000d4802e080003d1012b0801805a300001802c850005c081a30f0007a880120748fc000c0644ec001c625d9400b61a5bf8003653ad6c00360801f970081a0800c080dca9001888800a366a14000c08000a302b2e480a801ffa400a82589b4000208000c10d2fc882ee080002b108614820a0802969000b78846c080061f013ad0802c08068bd00f2788022080028702322c800208001fd1ae3f0803608017a5004c1c8016080654b00f078801e080275f00c1d48012083f1a50002e88066080011501d6dc8080733ff4000c03cab4003a0a044000540800c77003be8801208323330000b4803041ca24001e080083f007ea8800cb54640002c028748000a080502900509480066c31f8000e08003fd00ac34807c080009703d95c8006080128f0038288036080069d00d4dc800c080034764a1cc804e077e0801d0,
  0x21ba8001205341c00cc08009771f03cc80300800355b8af84804208015b5000a4880ac6d7b8000021405cc00300802cdb04ce8c801e393320001808001eb02aa90801008002c5080046300807100785168a000da5c8abc002a080052901470880723b765c003a08000fb0423c080440807a59001ce8804607d85c019e0800cf7050c70832601c124000a080008b4ed3b08014080033515fc98802208008cb019d94804a08004b10665f080660801de10189d480160801877007038836603804c016a035f68004c084005d0001e0801803ff300018080007f077a00800e18466c001c34fa1c004408000a704cb0480340806187025c74803e071cc0005a2eb32c001e03bad00012080010f010b1c801661d10000ce2b2814001e0804f250352d88052163b54002a613650043408007090021c880ae08037df00ab1482aa0fb238013a080af330002748034,
  0x82c77d00005c803a0802ba3051eb880420804cf102b164800601dc58020c08024af00f35081600582f0006e3ee694002803f5ac001411f2c400a2080201b002248803c925c60002e080009d0800269085a4d00361bc1980042080ba2b00147c80387f8b44004008003f1024d1480060804483015828818e60731c020401e1ac00820635d00348080034701f9208132bb4a84002c08000d3080010d0172550006262a6800580801591000d68806e01a3e4001c080007f02b944804a08473cf000100802808000c513e4b080da1af624002408001eb0bf6fc80107073f40036845118000634244400140800df3001e34807c080035b006174800208039b3011648801831cbc8004e08005cf0f1fe48088084aad10000e4816806114c021c08044bd014bec82ca0810777000480801408000bf08005ab013c790084080446f01d1b08006056284001208001df1bf2e0802e04bfe40026,
  0x273ac027a01bfc00024080ae59005f5880328e7b04001641b158003e08171310003bc801c08019b50a0b54803e046bf8008e5c4d2c009208018b900110880640801ce1126150811608014e71592d4802e08002bd01db9881ac0800a1f001a3080dc03cdf800626339f4005808014b1054684802a08007730b44b08018110be000081e10f0006608001911a7e24800a080008308003f104d5b1004a17b06400d2100002f68a518c0480961baf000028803c4a64b0019e08051b9003b6c827c21479c004e11d9a00010080399b00060080420b232c00a208013d50091688026ab7a0c007cc8cacc004e0811f890010f8802a08001070292bc81340e42ec001c0e955c00140800acf002f44800a080569b0009d8806c0803611009f308050080004f894dd0803c08023350561288042086e48b0000ec81a20800e4b027870827e620264008a0468e0016008004b111f760804a,
  0x80026b080051101209d00321312480006089abc10000348018020854001608003df05a2d0800e20f26c00040a3d6400b401f9440020081cd1b000d848034080015108002410188f5003c1356fc018608c08450000a880740806e330002b0800a0841b85000054800e096fe0001e2b2c2c00161c6c08004a0804bbf00b11480460800dd50a17a8808408001bb00b4f085941fc96800ea10bdd4001a08017b90010a08006023174002808060530007748038c54284002208081bb0026d080320801e2b00121480240804c67026f5c807808002ab14e13c80940569ac001404d7f4000c06d36c00540801a870baddc811444e774001c1f41fc003e654c5800e8080103f00130880bc08012b900668080b408344830006b880400800065080019103a129001e080dd39006f3c806c08007558c8cbc803c08002ef070914801449b064005a0886fc30000b080de0816fa5000fbc81d4341ecc018c,
  0x91c80008a14f13c052a0813ab70013d880c008942801920803bc30008ec800608014a100d8b8800a87030c0096080254b000f7880080805d310013588006081ce47000784800a135198000e0850b4004c08007f75d4fec80721eff60009217a22c0258080011b080034701012d00221569d8000208011d100655480ac0804dfb00f4bc803c0803f5f009654804214e8f0007e0548c4004208044a501fb3080a814f220008c9eb98802d00843bad00008880ca13833c009608002930ac00880200800f5b43af48800a1a756400247f2d8c003e080a49b004330800a0859acb00030c804e080050908005b3005ca100a208009c786fd6c808c08001fd0075bc80720801b31003260802401cc780058080015b00b14880020825a87000154802203696000d224f7440012bb4ef8009808021e50486b881f008090fd009df88102080560b0009cc83ce2bc38800e8086ff9b0000a880ae,
  0x80543b02475c803608007c3006768800e286e34005e08001fd798f00801a08204c0046041940001e09634e100000c80320800ec3089c20800408004190041e881280cd73803b80805215001ba8800c13b84000601e5100002a4407b400cc02052c0356080068504ab58800408009850103e0803e0819d0500079c80043274ec00183d8b3400320805e85000ab8800c5301700012080004908004930cdcdd006c4d6d0400642dbd240018082653300015c8056ad33b0012a08092bf000e64800c080071f330edc8054080067f00df7480920800f25023ed883460808bbb00e8148002080028d2664e8801608004c1017cf4805a080006d17b2d880080809af300f3e880283aa4a8002008029470081c8800c04b2b0008893e22000120800dff003f54801a415da800c40804787000b4080443dd9f800b8080378d03e2c8800c0260d00086080cee7000614804208005030433608010,
  0x1f7180004080023b05abd08006080770500282c8012081159d0009c0802a0a3143900000c804e080299b004890802a080078d020d0c802c080654b0139c4801e02b6180034080545f000f00801408303c50000c8808208040f903c4ec83780429cc00a2080018d01bc6081d608016072d5ce480660802753004dc881960801a2f00822c82700fdf1400140b97ce700000480a20fe9300024cbebe8001608038dd03522c803e0801ef7006940800401c998005408002ef0056d08020428cb000183d942000160808b09000384801e080e43b004f3880144369d0006408025970072d8808c01e370000a2d3444003e419aa0002808000c712ccf080ba08002cf0a881c802c08002590664b4803004b58c061208216c100160082ee0c1ebf100000480e4732f3400060245500016cb1b640018101f6400062cf538003e08006fb94990c80162780400044144598003a,
  0x8020b1028828810c0801aad009e70819e0a0415700000c8024080c4bb000744811a08012d100460880260809c7f000bcc802a0800d3f03c658801cd6d3a00032572bb400a00802273004bb48152cce5280072088b4c00d807ec4c00a008004d50339cc80d40905ebf000014824c0801ae30ac294800403f4d4001e42e94000d213bbc4000c0800a75004be4801408885f7000044804e080037700a940804601fc8c003e080247d00d32880241290d00234080151700e96880b408029f3004d2080f007b440003a080af9900080480ce0800a63038f30802e19d3c400420800a97011490805a08004b118bc94801808000890800305103b0d003601a280000208038e3000fdc8004080f3d700048c8018080179504aea482780922269000014817a031ae00052080105100954c8020080011903bfbc80940800841004fec80085d546400fc7720f40036875360004c082aa19000168805a2db07c000e,
  0x805e0d000cf0808a083a475000564806e08190930014008016031a1c002408613bb00006c801a080033706617880424ce62c00040802a25005e8c801e0832b0d00009080ae582ad4000e1ed0b8000603a0dc007c08005659d9164803c08000e9117d14801a0312e80054c90c4000fa08007db61d5748096080074595aae0805c08000ef5d8e1880420801619009664807248ea800240080821f000500813008005e7014d608288d1e0b000260801b7f003dcc806c341d14007e08066b9005e30800a080d24700084c802416aae4008c0800013459bec80580801c4502bbfc80060800dc95988c0808c080006b08001610f57c9007e380aa400120800373004168801007a3e8008c084f7fb0000d08004240ac8009852113800b2a3125c007e123408008c08167690009a0805e01de8c00f208000490638808022067dac000e08070c3000d6080240801139001e688010d475880098,
  0x9bb64000060803167031eac80720808dd9000df0801cbe0008000611262c002a235848004e0802b7b0020dc805449bedc003208008bd2c31508010080241900a4d0800e4d0b3c008a0800943038540807204dd44007c0b0ebc002c08113bd0025dc826a080136922f588826a080038b4b48f48018749e0c00fc08145c90009048004938694001a0800251658900802808142a90007508018080de6d003780801447c6f8000a08036370045e4807202dba0004221d3d4000c080025901dcf4801eb01cd8002c0800355080036d01f5d1023e081b99100063c809208003b900b870803034be50003a0800251269cc4802c08002d72b28448028085bb3700005480680ad89c053808029a7004f8c80125292900008afa5a000120805d650092e480109a6e6c00120801fbb02deb8806c01a9a00032224f84003418861c002608203b3000898809a830b140012,
  0x8109630028ec808607e7a800282e9c38002408001f302e2308030b23f5000240800b8d06bef8801a0330c40046080ad8004e625be402b4a0c19c015a81d710005a08000c70e98a48032306088004603f78c0014080357b05a154802208001075e6f80803c08e534b000018841a0800fbb000f0c8074080cd3f0001cc8012240ed80072b2f0f4000c1f306c00a81058b400880806c97003324809825fea4002a1e4c48006c084874300023080527363140020359764007808004b1059c74801e080010f08007370124010004087897300004880180e6448004e2ca4d4002608008ad00d76080c031ace00028081ee1d0000f0804e0877a71000024801a0820e550002c08078080017b1976b080040f58f800de0800071080011b4b272501944cc7d404240800f430334d4819e17f6a0009c0800bfb178bd881b6080c29f0009fc8008061c9c0036,
  0x1a7968005e0820b3d001404802c04e02c00640803c9700213c802608000e32515c0800a1bacec00127d59f8000c08001b108002f9011671005a0808cdd003e948014081a4b300044c801e08020e7019b68808a08216070000a48196bb0a88016e043404003208030c70012e880540800cfb05e4308042079f04008a0800095075ba8800c08009850d7f00803a0a58f400660819c370012c080180801c1901dc70803c392598007e080016704338c8068128dac00960cfb6001300801223001ec08344058f88002e08009f70021fc800802038400040821e890010bc801a0847093000470802e080335b00258c801e96b71800380884b15000028800a080004708001b7139aad002c01db84007204b3380046080032b00f87c803808024790161e48036080102b005cb085a4a7cfe80026080011502bebc802208071870141d880080a1d58001e081023d000274806c63b97400129c3a90002e,
  0x800cb309ca24802e08000b311148080447102e8005ec7dc3400de2a768000360af29c01e20a1f90010e080016705a76c817a0ef5c00204149ed800cc28baa00036080501d00518c801642d608002c0b93f000460d107c000c3fd7340014080357d0491ec8022128e200042080d71500012c803204f268000c14bba000101b6a80000608011f50233c4800e01af78001008005b300f4c8809008031c70035888048132f18003c0828a470002d080260800b6f001d54817e111b88050408006f10780c082a8081df770003108010afa55000b40802077093dc8801808005fb029088800608072670026ac80200801f9916e2cc804c08007d30197ac801e1ce5e800140801273013c708036092c031000034800c04ebd4003c20410400f608000f1078848803029025800220800dff5bf50c80126f39c0000e70fbec001e,
  0x5961c006c08003973ef664803808f3fc0036379be0005207e6cc003657bcd0001a07f514029a08086c5015748808208000fb06d1dc816808004a300b34c82fc08d74c003008079d500022480281eebbc018e41ff50000a0273e4006c080121d006c24800c081cec7000b7c801808017cb0bd65480860f2470001097b69000301b1830001a022ad4002a01d49801ec291c500030077dd0001c12ec5800fc446a60008a03ff5400de08001a58218b0802c1ac21800dc080007f0dfbc0809204040c00a8246f7c036c08018d7059e9480e208008ad0e9610803e20566400ac080cfc5001f4480b0080334700fe9c80300713840004082a7490000548006081780d000198803c19b5d0005a080055d20339480180b7e7c005a08021a1018f788092788e0c009c037f7c01a80454a40038,
  0x8010b102dcd0803418cf78001e080061f003c6c801e0804d1b02ddb0807a02af7c007808000c108f1a481781c3374006e0800acf0071c080d001ec6000680802dc70008f0803a03b844005a08002e30234d88174aeedc0024c2352a80296080d1e3001e948094240aa4000c304ca4001a08012c1000ce8802808155890004c8805c53c5000034056b680026094304001608029e300462080200801c550018a0803c08a76b9000038800408f421900006080360bcd24001a9ceec000840800a670031d88034080050b0080108078080052900a9e0814c0805903000e9882d408143e1002a60802c080edf10002c8804214b5bc004c0af044009608057c5025980819408057d1000ea8816008026c3000d988062081dfc30001b480480801ce1049444809408000e502fb2c8108080dc9d00020480205019bc005a0803e33000a1880060804e19006cac801c08001f708ccc4802493d4ac003c,
  0x1a65c004810aecc002e0800a81003f4880660805d47000d7480020bd0e80078166a680280030fd801b20827e230006448016c20ad8009008004d537816880263bd0d4003c0803a6700140c84a40809bcf004dbc80400801bd10bb6a480960c53d0003608019a90670bc801e0b4c48001408010a50125608004020e0800560812e6b0007dc805e080023b065f708006080002b066b7c801a080004308001250473f100600801d950479f0800a080574d0105cc8090d8ab0c004a04088800a60806d7f00d7ac815245444800be08023ef001c8c804408009594e622c803a080008904cc8081221b9a6c0156406af00046080acf1001b6c8050085a51b0000dc80c60803dbb047228808415fb30015c081ac47001f78801620a594003017925c0006080007107758080081fd2d00010080033b03a5908068080023302428080ac08442ab0000d8808c0d5d7000401affd00020,
  0x4fc54007c08002cf04e324800e08041ef000e00807c0803acd000d688318080006b021f7884fe080457d00108c80060800065080006b029cd10020c096d0001804c4600010080005308004930ba541005c8f46580006080013901286c80060800fbb05075080540afd38001808007f7004dd880429e153c00700800b8900e394808c080037750882c807806fa54002a08028f700d118802e08000b308000ef240a8d002c08005c9398fd48012022600009413ced8009c08c36b900006083f20a504c001c08000b53d31348002080011b139880807c08007bb010ff8801a0802a0100121c82b009fce40200033f6400220803bff0037b080365b6c5c000808008ef1ce38c8004c7cc74006208b1b47000038800a08002f500ed0c802a08005c901cb00806208001a30104e4804208006d9003668804005e758001a270ba4000c0801da50015a4801c0800c2f20f93480060817bbd000fa8800e08005d10122bc80b8087fc7b000114808c,
  0x804c5702089c80100752dc000c080016701101c80784a0664004e08023f302b86080c208ee92700004c86066d255000cc0810df50001d8800408678cb000090802408033f1000558805601b4e4008a02eee8000a0800bb90683f480062f8d880066080036d69272480481afd0c0098bf3bac007e0be3c00034029a780032081acb70008cc80820a0ad0002a0800e21019a1c8006081039f0002d0809808f56000340826ee1000408807e05d71400480250d404d40801e6d000bac821204c660005a1225cc002808049b50006fc807208033670453d880b40277b0001e19e6cc014a080017500bd008038095990002e08123410001bc803805111c00180807fcd00739c80420baef0001882d5a000240800577002cd8800c0851d1b000080803a08002770800593013615001405689c009a03c7b00026080b21f000434800a0851043000030809e,
  0x1227cc000c087704100003c804807ba14001a0244d0001e080f99d004fcc806a01b3c0009008ec20026609655c035e0a2c78009c080009713e660802c080091d0f1fa8805408792230000e080480917ebf000050802808005a70069008014a434b80030054748003c08004450d5400800c080010f044d6880285765e8002c08102fd0001c0803a4e44c4014a0809b8d002ce8808413797000b40f6f48018e116834002e26b2f0000e84bec4002a7417a000ba0801e3d000fdc805a08004cf0034a882d4267db000243b9ef800bc0801f6700b0f0816e056e9401c0080d84d002304801a08054550005c0807208017ff164044802808bccdd000024806c01ee4c00120807d1d0027f08036080033703b1fc801a08010fd00ef908072080146b036f7c813208039bf0013a8802e08007bb029cc4807e0827b45000c30801e080091d0100a4806e023168002a,
  0x43e80000601faec00162b43280008080014b01ad6880340802f4b0748b0802c0612080496080059f0dcc74800608000598ce5c0802c0281080016082965f000c6c8030085e217000204801e363de000360886369000024802a0801c99048f60800808149170001d080160800b47386cdc807e08150730004388018080a3550021d8802c08003b90592a0805408020ff0024c880160800fd906927c80448b823c005808085e101154480300801837005c6480b047e204013e1a8d48021070c5380168080b477000208803408017a5038100800c0803f5f001de880181568e800320a64fc0070080143b0607d4801e080021d01f7e8807827e59800e008061ff00117882ca16ca5401a8b0865c00660804a5d001f08801459abb0001e08002cf015e0c802208115190036908024080069d096cd880aa43cfe4001008b34c100003c802608001b708001c1012b4900526b6bec002a0cdcb00042,
  0x85ada8016404c4c000463ba4bc001208023a7002550800c08000c5080010f03a489001a08017bf02fe54819008010af002f1c80a40804d1b00838c803a080dcc70009a880380d12480046080007106aee4c0420806e3300f228801a080b2c700042480640304bc011611edc0019e0321ec006c0803bff00c1ac801c0801115001a4c807e7a5f98009e027a84029a08000e501cce881a8080eb070001c88042080038f080059500d59d00380800dff00e0fc800a023130001408001330cf548806a11925c007a60a6c0002a0802d650073fc80940800067055554803c080e1ef00635480a2da62c80164023b40001c08091f90014b88072421aac00083576a400220806e810126f08024078ca8002c0a849000d22f5ba400f07b9644005a044308002208162d100321c8020080064900bcfc85981706dc005c027d34007c03fe3400424230900008,
  0x8232bd0010ac80408a5d0c000208018d9032b4080760808b130002c48006031e78001e0803c4f004cd48026081672f000440802e08011ab00168c80a2080d259000d20804448e218032e1d3ed400c8080092b001de480161173000008085c2030000d0801c13b7f8003c080156b02f1c081680800f5900ef10815c08008e1002658803e080c6a900995c81020815dff0002988060782fd8001208832c1000044812c0800b9304295c806a0875e65000048800c0c657000a81f7dc0003c0803f79001188801408d3feb000020805408211c10000e880941ff950000eb986dc016808000ad09aa8480940805afb00a9d4805003715c01aa72c238002e0296340146080041bd0d720808a0cc5b400700805435003d2c806808000b301706c800401fee40018308dcc001208000c138b4408098080079f64d7b08030081595b000b90805e6f7f44004408005110240ac805ace02180358,
  0x352cf800320800b99002fbc804e081ee170006e880240302e0002816d7f001706aa690003a080142f035dcc80260809ca3006dd0800c0e4958002a080dfb500019c80281b4c8c0014081d5750001e480960b92a0026808008db00351082f450f388004e0806d270061148032080513501da0880b2059e5c000e080010f08004430300390030215b28001608003370063fc809e08012d1004520806c0800c9d5e751880f40818a001b21f9dec00040802ba90028bc8066025de8000e0801979003e9c80240848f5f000034801c09051c00061964400024080129700a5a880543049b00038059ea000720ddca400422116b8003c08013f90bc380804e0784ac000c0ada44004c080059f00bd9c80540d788c001a0800509722518803c08294310000a0804e080688700d36c808208189ef0000c082a80f24d0009c04b518003c08120d300094081fe,
  0x8105e30054fc800208a35fd000050809008023590015508060080103d001450800a0800b65001be4800c0800e2f0179dc804e08032cf01a838800c08012df00dbf0801e50246400080f2d8c00c002987c011a0cb2d003960802db300472482923cf96000360805789017c1c80960806689000498800e0800445021ae4800a08f2aeb000018804208002a1adc34c804e08046c90022c8806208068bd00373c80180822acf00007c80c651f4b800ca08000e5080016f01203d001a0799f0001808356db00008080040800469688098805408082b5002f10809808001af00e2a08010080013908001a308a481000c080051b005b38800c0804111008e50800ea1a97c005408141c5000164805201b0d800ea0598d4038a08000ad04e600808a06c38402b20801f670072a8822e0800595080089b002bd5000e02a1d0001c08008710954d8804408000ef236f9080960816af90015f4800a0800259013a108068080023b0f28408030035ba0000c08001b1022b388010,
  0x800f31136794801808002878fc34c806e080ce4d008768800a0810bbb003b34802c087dca10000448178080f7cf00275480240594840192080138b007b6084b00862edb00018080260800e3b009d9480cc08012730018d480220800aed053aa8800e9f6184000c275c7400888a5b74005008040a90004248012268d9000221b555c00d81c4b74003208001cd08004c701ef39002208344a1000354802a08001bb080020900fae1000e0bf494007c080fb3f0003b4805c68f7c4008808000f14690ec805008011d73c5d3480663193a800c6080055d08e8648040024d14000608000ef01d10081341b75280034106ad00044085627300027881c81ffef800c608009ad63ad24821008003fb2dae4c80280801279093594802a08000e308001a31a8789000c0852cb100009080861229bc00a2070ee0003a76db8c00fc080020912816c81f204e0f0002c08003a9041548808208025f9003c54801e08098830006d88042,
  0x8001f724d164803e0b7620000c0810ed900083880287f2e28002c0900e0007c0803b71000588803208002ab007aa480480800f5300958c8004066384001a08001a516f67880120823b3f000ee4800a080315d015fc0801e0e6c340024056c04005018d0f400180807bc7016e44801608002ef38d0c080260809a6100230c802e99421800742716f0016e18365c01620263f0025208023dd00aedc841420324c0058080d103000f3c803c02e3ec0002028ce8003a0bec44004808003132e824c802a3cd2c00060080585b01c980800c34dda8000208001f36bacd4806009b101500001480d208000171964008004080032b02383880305b8dc8000614361c001e0801c130020708036080016700f8f4804e0801d69070008804e835794001403539c0010080077300207c8042080067f046e60800271518c002e052980002a08066cd003ad4803c,
  0xa6fa4084c025ac40150,
]

theorem S0 : RSFrame.seg 52999964000000 52999964998414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404410400004110514114500514110014514410514410114114500000514404110114504510504004000504510404510514510514504114144554555555155555154505545555155155555455514555555515515455555545545555111555555551515555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999963991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52999964000000 52999965000000 52999964998414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404410400004110514114500514110014514410514410114114500000514404110114504510504004000504510404510514510514504114144554555555155555154505545555155155555455514555555515515455555545545555111555555551515555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999964 * 1000000 ≤ n → n < 52999965 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999964000000 52999963991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999964 <= b) (hhi : b < 52999965) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999964 52999965 RSData.cov b hb hlo hhi
