-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999957
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:19:57.479271+00:00
-- url     : https://prove2.me/submissions/1afcae73-4651-4837-bd18-62c06e066f4c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999957. Every even n in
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
  0x800133113bb0804408013d50c2308800c8641f000126e864c0054080fb7500010c8042080ff85004d8080640869de70000788030080004f4bcf1880060803ffd01fc2c800e0804f2d015110801e8870a4005a366ec00070a20120003c1c7118002c08077f9000c50809067ad70000a082784d0000cc80f0057264003e08006f10d2a00808208022e10291e48266081ac5d000130853808000c1210fc080080801675080ef08072080003d08000830643c500280810f7b000114800c080175d000b3480b00801949001b4480480ccb5c00160803fad02c02880360f6eac002a026fe80048080f865003a68802a08036cd02e14c801416dd2c00242376ac007c0bb3bc001e05fd0000061256c4001808001c91b3684804408006d360925c802e0bd66000142925680064080ae13000450801e08000c1080025901a065001a0803d85001280802808001e72a0630809c080c731003a98803c0801af30160809604,
  0x69e84000a09ccc330000188024080010d0876f0806e0800a7f233fbc80100a40ac005a08001d300d440804e0a791c000c08009050025a4803008018b914bd0480440808f23009ca4806c080f8b7000ae480c408002f9080033d02964d003865ff2c0142106d1000f0080008306c87082d609cd7f100000c80200801e4d0098e48018080625f00af9c8024087831f00015480224041180072080043f1f2f9c80961e9ac800b00838249000458802285e2940020080017f06b044806c076ea40172080a54300187881625c18ac000808005770105f48048080094948752c806c080432703e15c80ee2ec80001c40a40d800121dddc40022b02470001204e80400f201c898004c0800f0d0763b0800c08008e103aea8800e0800ed11a4904803c0801a930a9324806c08048e500362c8046028c2000080983f0007008015d700e670803008002cf099750840e137394029613283800ac,
  0x2724e000780b921000360c7364004c080a11100c1a48018022f2c008008028d501b72480120800edb000f68802a080230301bddc806c1db724000c0ba644003a08135d70002a0813a0f72bc00340807fed004b8482420a4c80012a081bdc006c2d7d3400204f55740084080022302591c819604e360001a080055d01f73c803c080028d0273dc80880864b2f0001a481b20807c9300a9c0806c0737980034087c86d000180801808060370007508050085ad2d000110801023a0900006080062f080074b003175001409a72cf00001480720a5e18003c08002a5b25500800a081b0250002f4801208002c5046f6880080803871012548809a080187d076bfc8054080050b00de848308080a3550006d481f808184eb0001fc81920f06b8000408000951e1e90801e5914bc0006080ab71000258800e0baa749000004803c0802195000d9c80040800cf105477480d80a05fb500000c81161bd5b000d2,
  0x599ec0064080041b070734801e08001af1fae2080180804c0d007e30809c080253d0029e8814008004d51f01d880960800199014abc8024081412b00014c861801f72c0006073028002208001990253d4801241dc60006e0800425216094801c0888c7300003c8084080008b01ddb4802608005f302e47881020800e5d0ded7c804c080565f0009e4801a0815cd7002d28801c0800151059370805408048a10041e880120811593004344801e085278008c08005a789b57080280800013080010f14eb01006e0803fbf01ac5c80ae0804717000748808a5dda9c00c608024410113c881b002efa800a60882dd700005482ca0806a2b00c048801408022b70ce6c08034274b18001225305c005a0802e39012180803c1624c8015c18000050800053c6171100ea0805d95021eac80a802e1ac00809982ac00460805e49000960808c3a61780048080fb2d00305880481f5cf8000a33393c00380232e4005a0800fa71c38b080a8,
  0x808ecf0005dc800c080024b080026b00890500740ba2c1d000004802a0805cbf0087c880dc0800b230014a080020816d590017cc803408020b1000f6c80260810321000a888046080455500312c812e0853a1300004083fa0505ec01ca08000c50f5e88804e661094001608011e70a4d30806808003f5011ae0c07201fc2400464542300066026afc00a4080835100088c80040d2b9401d60810133000ba8801022a748002408001850dbd80800c0809247000df880200800b3f0019a8804e273584000a08a4db50000488014080056500d910804e081a97b00042481060800a3d004458812e08071d1014204834253300801321fbf5c00d208053150010c0815a080007f7ca04c801e04a3d0001208089cf0086ac8024080023b0a3b84801a0800709011d5080400801bd10d2270801a05001400645ff154003e053b78001011101800aa042cec006408003cb061e6c8038a2788c001ec973f00036,
  0x802bbd00464c80600801cf3000a64801e081adc1000208842c01e8800028080044515a4d08006a05fe400140bc379f000004803a0803d7b01a0e880b00b2e6f3000008819c0804a81015f90805c55f558001e0803d3f0020ec801028032c002a080066559edb8808a08000430800607085a65014608036af0009c88166080052901dab48084081964900126c80060801639094db880140801b55003f2080526cf24c00b60800c3101267081ae3bfd84009007808401220800f9500187081b40801ad7166ab880620800dcd4364d4807801ea34002814dfb400bc52095400640802d490a512c8062abe02001dad20c7c00100800223007614803203c7e800be08003737a9d6c80140800bdd052ebc803401b7ec00540576e40044080a27900437c802808001df01161c8038080630d0008248024030acc005e080507701d658800e085de4d00002c800a080426100148880ba0806f790004d4803c05c3f401b0,
  0x80877f00f14480560dfa0000280556b0000e1aab5400240810e1f00202c80fc03dbbc001e18873800043436b0001a080101f003b74802808490bd0001a4803c0817825001e3c83fc6ede94001e0488a004620801003009bc4802408007ed0027b4800208003ad6012b0808a62c7d4002a023c0800040802e97094fe0803808014330ac8508018080051b00efc0803c01c2080072080080f3453c480060802795041c9880240802d61041690800c044d9800dc064bc00038a22d70001001bdb0008a0801393233bd4801a08000b302e4d8802a080006d039314803c0800ce5002a44801e0af0a0004e0802e570057ac8022080b609000480800853cc3000283020a0009e08013570044cc80063782d80030020338007e40a23400361188d00042080db3100041c802e080049303a59080ba080281f000ec48192178cc800c619611c011c,
  0x80010d032c3c800a0800f590026d080367f419c000e1077380024081aba90003a0802e08685c003603268800020c727c009405583c0020080b6830002bc83b801d82c003008102230003848008bd334c0072083bbbd0002388016dbf57c0026081ce47001af0806a080020b08004cf0106d5000c0802add000ce48002080477100038080100800c770254a08090063e400050080253104ada080e208012b5027a2c800c09306c000e08000fb08001e70315c903d0080170906cc78801218eb440038078454000a08010af0499e080240801fe7007d2880260802b4b000d94802808001b7055e84801406922c002a0c85000166080103900843c81ee0800eb100a628803a045c54004a080263503bd5080be08007377408a4826094ee7401140801025001dd48022082afaf0000d880021352ec0088027ccc003208003b303abb080640803ed7002058807808029c30016f88030080161b0262688036,
  0x1a6a80030895ce8001e0800a1f008aa480160800089080015b024ea100265a155c00e80c1ee400180800295463a4c8074083c1670004c480182656fc001e080044312cb0080243644f80012085e6810000c48096080094d169f28802408352750001a0808808116fb000690806e1f732c02be0800a210051988046bd5454027208054fd024f58805e08009e302e71c809e3879d00096087c769000064801808003a921c64480602835d40018081890d0000ac8042025a8000122ef67c0024aefcdc000608049b500e3f8800a08025b1032a3c8020131d4c00242f6bcc000a338f280020080080f001bf88040080427d01ddd880540802a250abc9081dc2eb95800a608000b5080024b01dc7d0012a54908002a020b5c0036035538004e081c20100018c80f207881800ba080a18d000dac80d608d2f1d000018812208009850cc6a4845c080321700b234801c40d37c0038,
  0x10fbb8003c3800002912e80c01808021950202908046080014b0800241024e95006c08017bf00c954803001ccec0140394f6c01064c5180001218b97c002031b88400366d9510001008002230096f0808a05040c006e04a020000a08003ad00fc9c8042084d3800180b2e7802cc08001f7014e40804209a84400a20800a390293c8801667322401260805957000c0080a256ab940212034558001e080006d04d2c480160818e710003f0809808009f7001d0080300800b5d378fe0804809fa8f700001080040800bcf00b778800609894c00ce11bde00004080adf30007c8802c08002ab0146008054080610f0004188028080e54b0044888330080001f6f71b881e6224e2c007408005fb0030d480dc6a6314004a080be25000598807c080059f4088d0828e0800bdd005b8c801210000350753f0807823a780000e081681d000614802e080033b0511f8801e05058c0032,
  0x1be54003c0800ae500eefc80360b95a80006172dd400281232ac00f20800ac12362d880429355cc0016080010f080074b00e809009e1fc76c005e0806ca1004b60809208000470d572486120be868000a08000b3080015106a885002a0834f5500057080749fa3580028080125f00ceb8804408258d900025080d608000c70159fc804219d880007e0800fa32f2fa48006080043f028ed8803e0805381003604803009595c003c09c420d000014804e080644f003d78804c08001c1095af080b00800d2101dab080340803f59000a38804e14eb3c008008008bd2b6d9c802a08002f90283e8801608008dd1aafe48098081001b00043480400800a3900200480b65b4c30011208ee9cd00005480600592a4005a08009d900f078803608000fb0800209045445001a1000199056798842405145000b601aa9401560800d3d0310188088026ef800c62a93fc003801d9ec002e080276b0fa5f080440800e27004c888078,
  0x479e1c00240840f9100007c805a080130726e550800c0808d7900d0e8800c080002f2f75808468080004908001b1037ff10388a9abe000e6080a993001ae480d8117ed40046080059f0400388032080269f035a3480122af19000040800065087108803070a8c8003ccbb650003c365bc800840468f0003c1e78a800148ea0b0000a073e6c002008009e300394c802e080276d039c6080440828261000a188022053d24005c09d78c0046080079d2413b0806e021af403fa080004703e88082cc10000531985d880a0022ba80036288e4c0060d555bc00566ace50006a08000fb0175d4805c0807e91000274804c08011c300321c80780247a4000c080268f02d7bc800e0805d17014278806c080010d054af0800a0227dc00f808029030300ac801241eaa800640978c0000e194714004e4481f8009002bd980040083bb57000648803e,
  0x6cbb800060080fa5b001d4080480800c259fbaf08002080b2ff00226c804e080091d73ea10803c08012b9201958801e0820ed90010cc800c06fb1402803166bc037a01d53001483384c0015808003a90c60b0800a7ecfb4001e08048190009c08104080047f28ecc8804612dd7c004e01ec9000143859a800660886f570000c4805424031c00060804a57002368800408001e72269208018080aa5900045080300800ac1442230803c08002a11e27d8802a080e171003aec803811dcac0010080756b00192c802c678bfc009a08010510a3fc88116080014b13b8d486702a2f9402be0f7da0007a026fe4001608250e7000240801208ad41300006c80300800bcf29276480020810d89000928800c6b25e000103de780000ca11d98001e08016f9001ca4801a458b18000c034c6000480949900078080075154d1e0801008015c509edc0800c0800e2f006108803e,
  0x800ec30916f4800a0801511004a10807208040f90246fc80780800c830041048044083c4f70003a48024080018500a324800c03f2b400220800c5f06831080322cce940006080277f096320800c097c580058bf1dc800140805449007df0802aa55b3c002408050fb0140bc80060800655054d788058080003b08000c5055459013e0c402c001e050be0006e898834000a4e4170007a31b2cc001e9f05c000be027a14007801d76c01469a235800ae080236302b2c4814a455378001c1057200008080074f04d75080ca0800059080008b0457a5001e023640024e0dd734008a01ca30016e08005f301e58481b4080146b001d4c8026392480001608024f500567c8012124d100014082bac900078880d204dbc4017408fd4a700001480340800239016a7c80200a777c00222a9c90005463bfb800660831ff700051c8012080044f00a6f8803c,
  0x1eefc014e12d278016e0807cd5000bdc80240801931198444800206c4f0000c08c4c8009a08005e700dfbc80140800ad900154c8006082c6350001708006570134004808010a302d73480240800827003ab4804608142190008a0802a0e6ab400840800649049374800208040eb0007c0802213409400fc08009f7005d0c802c2f972c010cacc6d400661302d801cabdc6d4007806583403400807211006a5c802c08015bb1b595c808e080f2690002d08188080025f0367c081920da57c003c04286c000408010bb04aa84802001b1ac00040822ffd0010d4800608168dd0004388014080064979f360803c0804be903a40880340805d65002c4080240816b95002e088024c2e8300032080166f005a1c81660800821194b80806c0822bef00016880c8090a0b1000028865e08006f700fa1480480800f47005844800c08aa44000808000df258db480460585a80042978b4c0098,
  0x8540cd00005c80a06e883c00180800095080080501f9a500a808001bb50760c803602980800440800923134c9080d89daa20000c08003df00eb28801c08167f9000bd080180802c35000f608020080016f16fe20802201ee94000e810800001c202b78003006b598005c081b3e9000190807808000c7024a408046080049301746c807208162c700105084be02d764002408002e302c17c806a080015d0251e880541cf65001b20800c6100171481cc24678c00360f52c800e40800065028320803e03ec4400120800017080003b462441003a3cff6c003278210800060805d47004d84805a0330880076037dc4001408200630012a480660800511004888800a080031d772524801a8423800028080137b0379b0801e0813099000834804a081b200040076320005c0803ff10383d88034080010f3e0ac080b047e6a0026203b4b4012c0ef274020a0800095035bb081ee,
  0x47f61c007a2808e0003c0802ddf002b28801601bc84000e058c60000408a9aa70000d8809646d70c006208066f5007648802213d13c00420800727117ba0802a08792a300005480020800abd01b598800401adc000060a293c001e08001371810388054080a22f005fd0802c15d028058e66557c02700c8959b000004801e08013eb001e4080162c0f4c00669128e8000c0800a8b003210800e081edfd0003dc8034080013d00b3c48014080240502abfc802a2d427000b2108dbc000c1328ac010e1135980044058bb0000a0828d650000b4804e308ca0003601b81c000c080008b031674c0a4461a1c008408000c10890bc84a4080045d028a74800403faec00300468fc00f80800f59002c6c807c02d5c4003208000611923b0801c45ac68001e080a53b005d84801e0801de10014a080081f1570000a08002cf0fbdcc835c,
  0x801b47001644801e08000a30711d88008060e48002a08000bf0524548022045b100078081663f0005408176086c99100004c83300346240420080c0b30072ec801608007510232688050081856900144880065a1744002a08006d30194388070080098500af08801e2b4cac000c0800de5032b4480180b60dc0066080fe4d0001688020080227f0d32c8801608000a30394748026080507700f4a0801208a304000c28d75c00480802fab004d8c804c0804789002f1c80360801edd002eb08060080012508002510735f100960675fc0012083e0330000c0808c085daa9000058802846a05800fe2300ec000a01d9b800240800d690ae780800c7ad7f800b653f9b4022e0d41200366080445900484481a2080a4c5007890802407f9c800061e7d64000e116120002e08089b300bd9c8078080442903672c80680805ad3021554807c08012cd448a64808608001cf0464008066038c440010,
  0x80c4bb001c10804e0551a40090085543900010c80280800e75003b64809619fe48001430b11004180b59e001b8cc9f5000349eb848013e1ffddc004e03e850003e4fc06c001e918c58000c0801f75031d608076afc91400560a87580006cf2fbc007208010a315305880ac08007bb004740804e0800cb5003594801a97bc70002e01f11c002a08000fb3a6d408060080012508001b1018a81009208001e710865c805408054350002cc80180801181002b6c8064080637101ac1c8080086719300010480ae08073ab0014e0838208001bb009f54810a03641802a0080178d01646880041cd1000042080009772a68c813a1710e80018801748009a0879931000054801a080403f000a308006080011508001d304a65d001001e1a4008408003cb2e2f3c801ed6590000200800d7904a2c080a6041c94006e2825f8004808015d7016cb8800a080020b08f5148030,
  0x86b27300002c8024080038b004f4c801208017e907dd388034080036d0089d08044cbe318006408003fd014040800c08014e700e808800221a6b4001208000fb080c00808e08008bd10d64c806c15903c0062a0f10800422a2abc004608006d31b1cf8803c080013707a04080500428200030437540002406b7e800ac08095bd001c2081400800c116032e080b45dfdb80390586f18035a04e0340052026c40008a080074b003cb48018080059500ea3c80781faa8400060800443313080800208004ff009df4804604947000060e3bbc0068aff024006626bd78000405934000361f659c00568b54d8005e22a0f4001ec261f0003c06bf880032088043d000134808809663c90000248038080083f02ec54800a080085d2b1f4081145af61800200800a9900e00880243d75d00004080033d058c08805a070f740032,
  0x80d50d005eb0806e08cbc0b000014800a08056e7008700806c0801c09013758800c0800137080013d03f9310018080fe5f001320801e24fc3c0072080006d0cdbc0803608017bf00096c82b4170b040648080075100485c800a08000ef08001e701747900300807f31000ca8808a08006fd0022d48018080012508003b302031d00320f3dc0003003a2a0001c53a6a8000c080009501ce30802608101ff0001e48016080004711578880360828da1000a44808008005cb0028cc805a0b06d800240801505021fd0802e03678c0008080adf50062cc804c0800db70053948038080fd0f00046480220427380054068bb0001e07791c008008013ff0a8d048076070908003c645cf00050080026981901080ae089e3f5000034804c0a05fc023a0666a80002080c8950006f4852c0a80dd500000c80fe080031d013cd0800c961a680012a7f1040022077c70000608002d700e154803e27bb18005e1187c40014,
  0x81f84011608003ad0078888156080172301622c806a08000650bfbf8803c18f8d0004e080049d3a062c800c08001d30758dc80fc88ad0c00b095c51c00fc08004b1004ed48078080071301fcfc81860800aa906d97082bc08015830017e8802605da0400400c0cb400020800f2502bac8805e903a1400380847903000404806a03b5380012a5a8b4007208137e3000180801e0e277c0060107ba40006083f1630002288008022fa800ac0800779013b308012049fbc00f808380d5000104800c0813fcd001c54808208030d7001020800c08000f1019ff8803c0807b3b0156f0802408003b3015f18808408002dd9f900080c809e7309000010812c08792801c20c97cf9000004852e176de8000a04ca4c00020805ebb000aa080460804e53039a44800808095b700019480180dca6c000c0801b4f00740c804608000ef080085f00f811000e4f455400048ecb54002a089e7850000188024,
  0x2d87c00ec08001c9010abc800ca1f6bc000a08016f700c378800c3d6a1002880801421137b80818008002bd46d28081863af98c00444dade400780b116c000608017c90020b0800402c2f8001a0800d69137204802404becc002e3246f000360803455000c24807208024a10014408372080cfd100092480a25587980024af7430007a0800125471544801202ca98000c0802d9d00ad20802a080dd390001b4801e080fabb00511080420801e3d00f0bc80520801835000bb8806801a948006a08008f90070bc8014081c68700035c804608003590aacd0800e0809a0f00961c801e08002d707e9b88060628d38004e0802e9d0066c4800c0815bb900017c81fe034e68000c06a570008493edb801e40800f590e58608150c726c0002c5c1aa800340804243004b0080f203a0e4002a0802fb3010fa8806403240000bc1e5d58003a2513f40090,
  0x8004930c3d8880a00bd79800148433a000ae041e540010082427b00051c810e095623b000018803c08000e9010c5080a4080175d003f5880781e4bb80084c64df0005452f7c8014483f7e0004c084511f0000488038100008b0d707883dc4f38600122200000d30b194809c0804111000784801c080112d0718ec8012331f080054080068300a0e08006082cc8f00012c800c08003fb029f348012082bba30009d880480837355000048802008005d5002e788006067da400ca080baa30001988050cff6b800ca08007cdd0430481820801bef00325080ee08001a508002dd0093fd008c322c3c015a08009c70032b8803ccf225001160f0f4c00660a6e83d000008806c08001cd31b700810208009a3035d0482700801a35000c7c809c0ea704000a10b3f0002607e9ec002208000431a58c08020080008b0a8a00800a0fa65c00d208003370f51a880120af8e4000c080040908cd3c8030,
  0x910b40040080102506d89c8008026074004c048e4c001a08001510293a8800a08006790f4a3480123a4250001a08018e5091a2480100271ec002408001ebb14464800c12ee74005a08037f3000858808c0802077002a50801c337188000c08029050070e0801e173ab4003c01d514008a0800713026fe8805ac6159c000808019b5006bd4806a085a8e70000c0801e08e21870000548018620ab4003c084a1830000fc8006185a90003008005d5040cb0800c040ff8007e080008908000e54faed50294080044383b29c8174080081500b39482420800e87047108806401e000004e0805ae500033c80320800da303a300801008000830b03a0803c0800ad9037c68803c0810fd90017d0800808010a50020208030081093d002a80800408001998852b8802c33c620001e080127101bb9c800a080017b98bcb08056159bfc000a2ef710000e093f5c009a08031a9005340801a080881900205c8042,
  0x7936003340805aef004128803c4a5380001208001eb110484800e0818f250001c0805820cf100152082ba4500091c819e703790008a0801e070051f4802a0803f0b002fc8801cafe8d0001208005f30554f4805601d0c0008808000250a3a7080180802221003300800804bb30008808080950128a0801441aef8018c116e60000403922800062b1c1c00960800053080038b079f2100180ba8d0001a08004a3084bec80120d2ea80048080351d007778805808c5fd1000048804408003c70541f0808408051230004b8803408002410169208012184d1c00660800d0301497080261fd4140456066da8051c038680000a08001510779ac800c080279d0047348044a1b33c00040800c0700ab3c8038080927100274c80180c09337000004801c0800acf00e64c804e080039789f67080120801393127aac80140819bad000f2c801652c6c8005a080040f475a7c804a0801b37008bd08006,
  0x883114003408019310153cc80206e47b4010e62a770002208002d7005004863c11991c004408000d305c35c803c04447c00060410180010c86688002c0899fd1000070805208003591b70ec80540a07dc00300800b7b0061ec804e08047870035e88002bc50040046080fe0500049880300d4508003201a1440028a4c70c001e08001511eb928802003f748004208007db03a15c80040579b401b82b59dc053a35e6e8001608025b1001ac480240801ae3070b54805c080017f01a374802a08008bf00e96880e4080016108c0f080b8158d00004281b1cc000201a45800b21944fc001408000e501453c810e08435b9000050807218deac00229efe3800060466bc00722ce998000e15317c00060801c9900a7b0802808050ef02394080780d4f7000900800101080073701bf91002a08151bd0006e4801201ff9801ac,
  0x80172726e98c8042080534b008ee080420800a610f5844804408065b9004bec804c08002e30c52d48006107a30001a08101ab000fdc80de08008f900d30080f60800cf703730480ba08092470003e081aa0611fc033c488ffc00400807c190004148030080235105e68c802c0d266400460800a39001a7080249cb148001e01a2d4000c08003d7115dc4804202fb5000720a5e69d00000c808a1d053800900801a871a1408803c787860003616c224000c04c98c008408000c104e234808a080a58b00a8c0800808054550008f08010080aed10001508042080085f001e3c800804aad400100801fa5001efc80900807e73002c1c80541c700400200265b4004c97ed5c00321259a8000a08823d300003c801e081ca3b000438801224f00c002a096e1000a2080021d00dac4801208001af41e4e880120c9bf400023a8b800070080033d0047a0802408362ff0000a881e2,
  0x80a5d30006b8803a0873bc10000fc8216089191b000108815008000711004b8801a08006ad464c3c80120800409009af0807e067e8c007e033a28004c08001df00ae6080c60803b2d0073bc805621b0a80042049fac001e0813a590003988012054014002e1c2888004aca2aac02b602f478009c06aa100032080679100032c80902c2e1c000c03092c003608003a900a59880ac0800761005cd0803208023f9000a3c819c18aadc00841b516c000e0813e8b0002f0801009462e5000030801407e77800b822db3802002895880048c2462800b2080015106660c800888fc54001808049e70026e48082080472f022e6080a85a7ad0002607669403720b26600046027eac005008059e902c704801c0801387008dfc802a0800089022b78800c021d50002406be3800d8080146b003588824207120c010008078950004a48018,
  0x800281006ce4802c0800581003694802839b27400320a764c100000880060804417010a44802e0618f000366f01ec00560ba7e8000a233e440080949504001e080010104ece880ba1ea09c0024185aec001c08442930000fc8168080059901403481f401b2cc00600657bc01b410a61c000809d38400540806983004a448096a09090001608001e7197ed4801808002ab09f7d480020423b0004e080274d00736c804c08012370fbf4c80385b886c02a004275400960806839002ec080ac080012500c67881040c2960004665f124000e02a3f80004d8ed30002008056ad006530801c08022f703f678802a0801d5311589c806008011a701db8c805408009f7001d0480f608010e70737d08162080035b004e6c81860802a6d003b40805608054a9003ee4801e026a98006408026530b06d0802c024b4800960c12c4000420cb44003e,
  0x80aa8003e080024b0cf94c800408079cd011bec802a080026505bfe0807208006fdb6e7948092080ac1b000848846e01d8c4004e081e03100026081980800463006b30807c082a4d90001c8809008e0a85000018801a080e39f001f64805e0838e9900013880243d1e2000300803fad0004808024080006702c59880140824a49000890801608031990051cc80ae08009ad001f38803841f6180004080038fbb4d908036080098f003d44802c083140f0009f4803401e5ac003c1f4bd4001208001af00d7b8801a08220e50004ac806a03e7c0004e3e09dc00920b1c8000060939dc009a030540000c2d5c5800140800053080010f614e010076080204d0656ac8824080ecf5000634801608002c59487e0804208252af0001a4801e0826c330001e080083283d00004080014b33c3a88050091388004e083664900067c803608002f500c0208012080023b080031d028a5d000608013ed02dd10802e26cf1c012608008e99410e88042,
  0x364b6400420b42de700000880d60800821005e5c807268920801b8491f680078080018504b5988076202d1c002c08098f500023c80b4080095902eb34801c6c89ac007a08000c70e57f08046090b91900005480d2080007f23b1a08366024f3c001ac13360007652e894000e08071d1002c4880121e6f04006c080285d000c14800437bb4c0002111290003a025b6c003c0802f4d001b0c805c080328d04e1b482d0080b00500a36484000820d1100036c8014080005950a56c80460802c3902fec8802c028940001c0800c5b095e9880f8269938014408019b500d2b0801e08088a50033bc8012080018508003f5019af1001ea571fc0040080003508000491e0115002608022e10013488046039b7c0080080015b08d9dc801c2b7b44005608001af9e11e8801c08001f3080035500bd01002a080079f01cc5c80565000002bcdec8c046af2594001e084facf000258800c1939200096080017f00afd4801e,
  0x80ec29000108813a0803cb500287c80900820c403bed8a6080084084d2f90000308060655170009803ee40001ecc8a9400580618cc00b42da344002c0b1304000a080080f014d00813e2ddfd400980801f91001f1c80164b5568001411390000043b3fe800ae1248540008080878f005fb4801e02e4f0000c080247f00081880d808019801380801a4d01c4a880400807bd3000a68822a080cb170003c48024b4622c00781afc74004c0840e7100003c804e089ef800960802831000aec80f021cf6c02fa0800a1f23c9b881e2080a55300394c802e08005bf15bc58801a03907c0058085c4e90000848056080b9b70022e8801808496ff000268800a119754003c080d493000984802008000ef0113a480b8080d709000bdc803e08086b3001f408198bdb9f0007c08152ff00010880ba0800cc758e2f480d43e632c000c082afbf0009ac8024,
  0x83527f0002d880600805f090220d882cace21e4043e100003b1a6dc8804003181800260800653016994804e14bb8000b40479c800d65a1e54003008004e1025b9c802a080017b00e5f8802c0f872000420800a7b168c14801208000d30280b88046082f36b00039c8006283da0000e824264002808012b3040dac808a0801c8b044520801298e80c003608066f5000b7080080ac3000022067f7400246a935c008a098d6000f0028380030208008e90564ac80b825cb6c002a080010d038e3880ce08063d9000334801e0815fa100226080fa28a514003208004e10eda58809a022554003892c0fc005208105670054c0816a08018b91176ec80f00bd78400280800e5d053bbc8030021fe40020082102b0000d4802286fdd80066080015b017f34808608004c13d358080304ce2e00012a08b9c001c0800869054dd48014043384006a,
  0x6b01c0120080115f0203f48018d40dfc021022338c0026080349d00f5188082080023308003d7011de5004202f79000060a0cbc01400800049125944800a0801a7d00285080680ef4e000060805437004f9c80160804f67000be8801a08ca91900005c8024080549102cdec8028088c740032204d78001007bd68005c32602000161d162400e0080110b09259c8096106b08009c07a8d0006008015250f46f08814088b3690000488014087ee7100008080360800f43054ddc800a1a7600000808006d30f037080048554680054083c9370002408006080702701afac80060800cb30160088032080f0f7001b1c80841cde34003c0802b3100221c802a0c29f0004208021fb00242c8034029ea4002a080031d0f0330804470553800120806d9900eccc8028080019101386c800c08006fb00a7c4803821b8cc002210cd2800260805a3b024c5c801c0806dc3008fc48056,
  0x8011e709c6e88048080048b00a34881ba394d64005a1402e0000287d924007e080003d1205208028080017b0114908086080594d024974804e0801d0900ffe880c408315250000608146051e9c015a082982d0001e0805403acf8008a0800fd1201144808a081f90d0000f080500c8f500082195b04007a080a39700036880280cfa38002608a73c00527595e80032081495f00056c800c0807d5300b92482d0081e9ef0000ec82400a5f8c004e08006530053008082097b9c002008002f9007f948016080055d00a170801a081b92b00092c8004083602b00048c801e0800191008f5880080800ce332f8488012057b3c004006c324003008028d500a53c802608034bb0220288048ca0c88003c26c410007608211bd0001d480d2081db7f00162080180801723100650802689038c00dc0801807001374800208008dd0c2438833a081d20100024c8060a62bf40014080016f08004d501b8d5004c,
  0x4070a4006c2960b40040082ae210004d4810e080006d1968188260325bb8012a01d3040068c7b134000a021120000208026d502a3d48012066c98006c08003a1006d608300081560700026081620236b4006c143674000408007cf323f1c8024044afc001e02f508001e0a1e8c00360c3b10003c46924800360f1c440038081444f0000c4802e08018a7000960805408b56010000488042080001f07d9c480260a25d80022084ea3d00008480d40802f05005e6c805e08005990800683002a01003e5645b4003c15e3840012088fa8002a03a124003a0800185015de080a408008510088e880d00800665ddaf18832c4852a0011e08020b1017a3c829008005291494448022080092b0800a210018c100200801d35004100800408000c72c51e880b4088bc01000090803008027af0016b0806e330d3400120801c8d0b7c508034080ddab0001988032080fdeb002fd48006,
  0x80a82900282c801a12b9e00196095d64300000c800e0804043000f08803408003012a9bd08062080009d08003d7031ebd000a098028006003a5d8013a054ea40036933428003002aa58010e08017331311f480345b9fa4007802b07400d44b50d402c412fba4005208003d70172b080120801d87000d1480240d4e140006b69628004408001e7290b7080100800c8900df50803c080ae050002e88036096f9c0014080037700532480300813ef10002e480540857b810000bc80460800cb9035a90806e080817f00dfe48244a7913c004a080144d0088d8800a01b39c0114080465d018c24801a0800fd30827f88066080005908001f705311d000608030d700eb9080820b4bc400669d5a80022a5b2014010c080019100f51c81b602b63801888912d80016d8ddf400140801f9901de248072080055d034ae0800a08012971aa444800c080121d35154c80120558900002,
  0x2d698009c153e300004082a17b000378800e0805ae50064948034080e19700261c800617c11800020800aab0064048106364a88002c0c16d000180447800034225cd800086d943800e208373370004bc803e08e23800225aa38c00300805c47001524803c08007f700d1ac825a0815f6b0017d8810093271800a208001612cd0b481f20812f9b0000f080f80fc92003d608010bb03735c800c080114720fbbc80500808dc5000e6c801618e5b000080800e5700e8c0808a56200c001e08006110677f0800c0805149000628800621109400220d927800842d1f800054087450d0001088018612618004411f9e000cc05cb88002208011ef08a27c80b008012cd001cb4807c08a31810000cc806e33d5d000c021caf0020a080149f00200c8034080247901b1ec80960482b800a80800137010ed8834e6f1e0c003e080010154ad808016,
  0x8f82001c40abcc8005408002590a6f30803c08011fb37c448808e08013d502d7bc801282c9f80186080317f002acc81aa08022bd00154880320755ec0018080434f043e348004100002b183a14801abc25880018080d6870083f8800c08035dd002480802e080038b43d2bc8012080217d00ae008048080025101dd3080e00803659072e9084d408176b300084881ec0813c250002b08028080122b2fbfe080060800a93001704801a01b4a00042021d0400400801b7300618c80300800185075da4806c085ef0f0000b4808408ac3b500009c803e08069d3013ea0803a0842b0500006c806c0808ef700021c8002080abfb00593080420803b59006ecc807018c84c003e4d4430001208001cd65e06480220a60c8008a0800a1fdaf54480d80800a4931a5d4811008069010009c4800c01b4fc00460264c00024080061128ada880d80ccd3800080b24205000008804c080025700c42080380807f13015d30851a08000ad08000bf01e74501ca,
  0x800af1002378801c0301e0002a08004d50058d48008080006b080050906e9150052080033d109ed8804808716990001388008080285d0007a88012081a26f0008548048080265900125c801c08016d300fb34803808001fd76e26c805a08005b3002f688060080830b006d8880120804f6700036480040800b5d05532c801a022408003c3fae10003c08052ff000ad880643c0150001a0800ae704a08c8064080074f001f5c806802fb7c001e081b4cd000878800419e7800024080103f0131e8801e0debf400a42df4fc00ac0802bbd00177c82c40800097080014b023e8d016e0803d7301582880cc0806065002520802036e1e0008a09258400b408054eb00095c8226080024b01255880bc5e47a0002882f410002c0a301800040807d1d00e9d080140f3fb800428c5b3400547fef4400be7268a00066228f6c01b207a15001840802f4b003108805c08008514e68f080c4080e76b0003488084,
  0x3eaf0006c0800fd3034398802453b230002008003b300929081300801b41008a9082522c868c00ea01daa80024080013702a870803811d7c000608a3b80000c1e53f80060080093514da28805a29f0ec00d608000a3138d68800808eaf050000288030080029300beb8801802a988002e080011501152c8024080052f00852c80e008002a53076b480cc08080cb0173e482ec0800a8100b7fc807a70682001720816c430000e48024080020b10497c806e080c457000c98807e0806dcf001eec8054080d0bd001d2c818a1de920007408086a5001898804878f5780040080082701717880380800bb9001b58801e052ea4001e1cb4c0005e080410b01598480d2080535d002ca08006080aa5d00d50c8030068b5c002a08001b1c977a080680801bbf06d45080180800cb9004de08018080101f0200f0808e6c4734019e1ae998003e0800d8d009f4c803001d104022c080125f001d348506,
  0x8003b900f7dc800c15f67c00040237fc00660865a850001e0801e0802f510013ec805ad8b8500002080370701be5c804c08005e705a7d48042154a70004e12f06c0042100a700020080006108000c52d7b71002a11b0b400e2030a3800060801625000eac804e2203500084a8a398000e7258dc00166988e00008b7a1f0003608004254e82b480d07c0ca4000c085911d00005480427bb6e800140800c110025008196080191b1fecb480b408051070016a4810205e5480146086b2403d00811ba50001bc81c8080007107c95c803c08006c5003444800e043dd8001e10bcbc00120ea208003c02f5c0000c08464770002388012a1d0f400b4036a3c004608014cb0018f0803c060618004e080010f0c01d4801411876c006cc2543c00040806341025f2c801e3ee578015e0a2c640186080017b022b108160,
  0x13384c00100800e8700cf9c801a05d0700070081df450001b08008047680000a03e724007203f258002601ebfc001e023e00000a080120d2d7674801208015052500f88012307d04002a08008590024908018080071f05f5208050829580001c0800fa300f49880240804c1500180080060801391009954808c722984005e47772000060805c39000dec807e080bcd10001688084080044f13197083c608063c1004e9c8192b4d3e00108024990000608092ad00558c80260803b45001228807208046df00072480dc045b04005c0800175080028702648d004204222000b202f9dc016e080001d080026b0b2aa1000682878c0030591e94001408000bf014dbc800c08002410288ac8048306e54000c0803fd305fe1c800434575c00320800d2b086960802808000830800185294631000e082a2a5000a0c80060c3b080016080033b009f9c805c13bb24025e080328d00baf8855e,
  0x1004c4001e080a535001968801408088fd00043080720813e6d000c4c8024080014b08001b703a695016c80664c000608371870001808032080be5d00257c80ee28f5c0000830bfb00036222c4c04d207c3200192a8f1ec001249d9e800d80babb800383441f8008a34361c005e0801f9700de78801a080aa3500037c801008003fb0079bc807408001eb0216ec805a2280f80012029e240054872f3c000c086854008208001c908003c702d03100561339f4000c03187c000a605598003e05ff5c001c3b4b1c00260800cfb005438804808035ef00b828802801f75800380b1b18002808006df007c98801a27ed6400420533e0005208009c7001f8c80440a0a8c000a0bc160002c0801525002b88800605ec0400a00b6ea400e6080019901b170822e13c894065a10ae60005e048a8c0050,
  0x801c73004d6480440cb18c04ae0ea7e0000c8d823800920804253001aec80820801ec5001e6080ea080768500a734803808fd1cf00002c80180858b3100004c801c055794002c044fec00ee080013d03384082ea94ae0400060882be3000020804e1c63cc00280f8ea4002687f938002a026144001089b6bc004812c0b4001208090af00060080ea080526d0021b480080808c390003ac801208049e7021898804c08000c51cb5a080600803eff019e608086365804012a080a1fb002040804e08002e701e21c815e08f72e900002880c60805d19007d2c803c6a180c003c059b9401a808033cb02cf1c80260800565003430841a0dd2fc00b408087cb0006f4800a0668a0008a08067cd0004a4802c080026991ca24803a04614000020bb6743000004802a08d268002818b5f800240800c9d008250803c11230800122157e40054021b64000c,
  0x7f4efc00167de03800260832c8100029c804001bb94007ebe5ab000144b43d800a60668f4004a08021130021c8809c4d2af00018be3900003609acf2900001c80460a0158000c0ddaf0009e08256c700019c801208019ab008390804608000c50c3ec480ae050748004a0b66a403ba099be00418080003d5bd3d080540800a49016e788032061ab4003a08e23000200800049072310807808021c103874080100376e0002a0e003400060800071414b408002523d5c002a01b24800240809665003560809c4fb3380078129808002e080094f00f7bc805402730c001e4906c80060080008b0730c8808a0800aa90a487481dca1e66400460c92a000140802f81006b988030080305b001958809440317000082bcc60002a169784003008082f100364480fc080044fc0dec4807c184fbc003c,
  0x201ee8004e0a409400320801e7100a598803a08000ef19ad0c800e0800f2909221880780801ea100a868802e028b540002080373f006ed8801c045f60008c0fe0d8003a080033b01824c8068080366b0009dc820e419e38005008027350b93688006b6e64c00280407c4001a2780f80130171408036c08000b5ccd440805c14cd0800b205fc1c02640801537006e1c805c08c3cd700001c80124d0600000601aa640004080397900078c8038a9eb6c000a080538f02d0188002080c03100067c803c0801f91094ffc8028080c311003624817a08002dd01294880848b45200068082f44100017080060835d7100053c80b45aebb40036c2f21000600867ef1000050808a1cda44019c08003d1008f34826a08c790005c0800a31029a688036033dac000a09fb8800060800821007cec80800800d7969139480060802a650425c0804e64b4e40060,
  0x808cc5000374802a08029a7066380801008024d70014a0806816e5b0009c08014e3097018807608013f900213c80329e8f78000c080063d0131f08016081441300141c812007e6e4002a06b6100066083390d0002648036081c2310008b88024080043f012990807e12744c00da0803fbf003d0081c808056e7001f30802205205c00380803983043f3c8030557c3c002a080207d005318818a0368640014097e5c01860641c001a80659d00006083d35500060c8014071a2c001003c9e400060801a05028d7080a809e1c0001e977a24001e65e8780078687318001887bf880020080041b0082b880940823b25000240815c31abc8007a0804ac30004f481ea1dbec000200800a61067600807c12e53800560804d330012bc806a0a6158007ab0041c017408864af0000c480460800a3d2d4fe080121e2d840042080d7150061c88060,
  0x361ce400b87098fc0042080083f24eb68803208003f109a5c48016a30b78007a080047f9a932480cc01c1e400b4081d11d0000a4838419b4cc0228082752300035c80360801541001610801008008bfb8e570802a0800aed003ce4804808026f50045e480182891ac006608000110eff10803c08033ad081b28802c080006d08000a78cd10101f00800fd310bc60803e0bcdf0d00000480d0b0834400aa0802a7301103080363d4a5c001c085e7470000cc804e0800269069c3080260d837c0022192a200014080800f0009088028189e8802060487c4000c080016103aba480280477e40078080a5fb00015c803c08005b33de6b480660800097503f4080e44157e8007e49851c00504d158c001e2e1860001e08067130079ac80400800a8b00372c857823d6640166c0c85800180800043080023b0d3fc9002c0381e0006a2eb75c006008849050000b4804815a4340014,
  0x8032f3004fa0802a0800a6f030d0c8054080137b1707a4801808049030075a480120815e3900181080540803cdf06345880180810dcb0053d880c08ec44800be0802b8d030b4c800c080a37b003b94808008c193d00008c80040810607000114803892bae40034081eebd000444800608001eb057348804a08868550000ac80768b50d8002604a0b40004080008308000d31835c5000c08000b302427c80120800a7f0539888060080393d014058808608558fb00010c838a08a2e050000e882e00580f800541001a0000611accc0044157e5c0088063bac00060803e6301f050807e080031314535c8026bf47b8004808075d900228880460800a99001d4c810262aaf8014a778284000209e110000a080064109405c80540803cd100bd848038095b52d000014803c08003d178ddcc80b408060df00026c800c112034003a080031d00ecb8808c084505900028080340806dcf014628807a08277c10000d480880802ecd00a9ec8104,
  0x8096a70001f480de0800d03007e28801608000fb08005a700ecad03c0080004f0ae0fc82a60362d0000608021f500dbfc8056083dbef0000b8802e08000b501bf6c80e4892adc000e0795f8000a3c49ec0020c664c400540826d0500005c800608001250459b0802408faa6500002880960804cfd006be48078045fec00124104e8000c0805c0f000370807c0800137048ca882f621f0bc010e235510001e0803d790048a480060802f2700df1880780804513002818801008059bd0021d8806c0b3d60001206381c004408004cd02d5d4800a08002ab9bee60807a08016e10e60b481180800aa946d19c802c080065500e26c8040083ab3500023480202c2cfc001e0800241141428803008547430000688018450b38008e409824003c08691fd00014480122dd9200114081e31d000138809205d074001008000bf0ac5e4811ab58c00017c080146f001678808e01b0b404d40835cbf00012c80f2,
  0x83042d0001a4800208013df15958080120805e1300175c800c5a9ea4004c0de3cc00b6080129700ba408030080071f51866080420801139031744801e080037761b760801c080ac7f003bb8804408003fd007c60801e08005f3703a14800a082742d0000f0802010705000063cb744003c505c7c001608006bb02d5a08080032620002808fbd37000030806e27422c01440eecf402d024496c020a083ac800040cb6d0001e08004a3005724809213651000902b2b5002500d4490000c080074b02d1f880447b499000040805d470108a880bc08005c9004810801201af54001608005d5003d208038081222f002390804c080017f080025f012f79001a0800757ada6ec80c617618800161c6d94003c08003b301c9bc802a080281b059be080c6080007f08000e5145d350012080024b0581d08032025c84007209545800606b56b8022c08083e901377080540800b11002ad88002,
  0x80031300ef88802a080003bd336bc80500a54f4000a0806f65007f20805a08006d30063fc80120666480054080563f0124e0808015f6e00034081421f002bf8803c080045500534081d608496d500011c845014aa1c00ea08c9d27000020803c0802a1d00140880b20803a6d02844c803608006c503c3a880320816baf00034c804c08007eb12267c8098090f1c002809d7ac005018fe440024080a5c10006148088080189d010c1480c80804d8300068c801e08175490001d8800602c344001cb0e5e4002a080004f080018d54f601003008006ad056fa0800c084ec59000078800c08001bb560910807a080127900c62c801208000b38ac6f8800a0801039034f1480140801993001a848066080157f0019908004080058f0720488042080d37b001b54800608005b3008c28801e080014b04329c80b4042fcc013a080044f010fa0818a0808ebd003a4484d438d234003c04ee4c026a05986800321febb4000a5ec560004e,
  0x800ae50035f0800a127854003c09a2ec700000c80020800bc31dfea080f0d25d800042122924038408e9abf00001480840803143000704806008036e9004bec805e0800e9b0036f0800c0ddc2800427e7d04007208022390006f0801e81ed9c0006080378d0006188018199ab800d8020238004e0874e67000024802408003e5047ebc8054089e99300005480968af87000140805aef00d58880167e2ebc001808018770014948122dd6e5800104bd45800180803f4100352880260813e1f00029c801c053d5400a409df840004039a1400024fb6e0000408004271aac1882a808096d3002d3883c001c028006410ae80002408047230044e8802a5c31b4006e0800fbb0077f8802809eb0690000188164086e1000422ec60400100800581017124800208002b301ef8880280839b290000a8804208000c7080025f0cfccd002c08d8540030046dfc000a,
  0x4b4f18004c080149f001fb0801a10124c0018080a0750007c48006050d200012060f4c001e080122918530080b4080c9970035f8807008039e50040388096080110500585c8690080131909504c800e03f0b000180591e0000a0800b8d0016d4805603b720001e0a0bec001801b974000c03ddec001208004c7ad0918803c08004090d7e408036080021d026c84800a080febd0006c0801a08114bb0001e4806608001fd02b340800a080f89f0003fc80ccbd2ae400960800de7011ec883c6080004708000672678ad0026d3f4b000460401940020080122b036b8c800c0b884c00120813373000848800c08bac73000070806c173d8800c008004450112a880160800dbd5c96c4802c1afe94009608004cf06a3b8804008124070006d8803813ad38024646204400840802ba30172c480a20800139920da080c61c846c00100800ed1008e74802a08004a9033720806c2e5af8002c,
  0xb279bc00160805315001c20801808003474ef2708026bfd29c00607a2784000c8b36fc000404ee340080077a7c001c067854006c0800fef06780c80ba04008000aaada11c0006c4efa0008208079d900030c8054021dec004a970660000a0801db708d24c800e3d02b0001608017a50014f480140805111007c6c80780ec404002e025530001808002816cbfa080f8080b3ed00017080ac0802abb0008b8800808042dd0006f880600800295012038801608164fb0000b480ea7b06a8003c169bf006442b535801420800cc78edeec801415304c00041f641c0018025dac001e1d8ae8005a31226400600974c1d000024801801a3640020081302700026c801e0310d8000c082392d00011080dc080625f00fe2880380b3a68004808066cd000c08801c080074ba35d80805a070f5c002a08aae990000788008,
  0xcd570002e0800d2d0c396c8036080091d4e3d6881561f458c004e0801a2d2015a082360759c404c8081ab43000694821c08fd48700003480240802485009eec806002acc4003c02051c000a1ac958004e0c4e2400060800bb781dd108006080075501b42c803036e064003219966000100800fa7611a00801a108de4001e7726d0005a08035ef001d9c803a01bd98005a08006d300d014804a0800373009f20801608181f100015c80066b8a280026823004004608002d710a73080ea08001a508001fd009f0d00babafdc800141976e00052034f44003208000170ae8f88016081f69700018c801e0800679d603b080c601abbc050a080009d08004eb02dc31007808010c9277c20833c06d248003c1ceab000027e2f8400363e7a4000363ee7b400361c5cf800121d4e6c0018081d9450000c4801212a3f000f00807091009eb08042,
  0x81e9bb0009308014086e83f00006882b808001df26d0c8801008039dd06b7d8804e08030a9059b4480a20803d19008958804a0c96d40046c3e2f800264e9eec005208039bf01a2c8803808000c706489880280d83d80054037440006c48000034d4dc8c04801f218002c08010a3009f8080041deff8002408316e7000150801808012530024008030086d7390001e0806e497794005245ada0004e104b2c010e08002dd02dd9880b611cddc04d40714ac00b408050ef00142c802e0802c35000990804401fd7800760cb0ac003005ac84002c08005d10c77e480b461a03c00060802c810099b0802808003fd04a0a0803c08006552348b8808401da6000c60800043080010f0550bd000601ed08005a080061115d134802c0fc754000c081ad590002e4801c33366c006e195e30000408000a731f6f88074080139d002fe0802488e6f8003a084940b000054801a,
  0x8000b502c3a0807208075d9018bc48074080092f08c66c8040080094f17757c806e08028f70335388028080021db7b8c8805002859802400800a4900194880de080132d004b6480be0f04b0024e080051500a9c481d8826e6c0128081177d000e3c801e463cb8003408471dd0002d08090080035518efd08050080062b00e7b0800ab907fc0014138f5c001c53e824004e063240004e0805dd3009edc805a68265000020803ae10030ac8124080085109194481f27aae4000da8130ec0006035f8000280eceb000503229f00012081edeb000574804601e7e00048ac88d000f6035d5400f273cd80035408002330261b88012026c5c000a08008f5001da080ba08001a5161d3c80240800a490093fc803c0800089288e7c806e0a42300010080089b0397b0805063dd50003c1178f80064080742d0011d0804a2180240018b0edcc00be,
  0x80f8b70009e080340800a7f006078800630d02c005abecf08010e0801727002454808adcccc8001e253f74028410d804051408001670a752c806050bf7400cc0802813001f7480300295a400300800b1b00b9ac800e0800083080019903e8a90006080040916147c8046089cb15000030800e0bea5630000048042027610000c0806a3d021188801e082d2890000dc802a0806d9301fcd8800648edbc00109fae2400067eced0003041d630000c200000580734880189fa788000e1be44c004209a4680054080009d08000f11572e1000c080064d0800745003c2901fe0800e6b04bcbc8576081ee0005208509f300030c8048080043f006b648078080017548bc4c8048080038f00e55c800e0807b0100a25080c479c9c8004208000a316ca4c803e1dd4a800344caa60006e2e9e64000a0800bcf0190b0803c7182d8000808049370039c880240800c612a082080100ef3400090,
  0x803899034d38808877e938015e122c5403d8080206503df1c80160804ded000b408068080326300cf70802e0802bbd07605c800c02220c00745684cc000c08020110026d4801e0802b3f002440800414afa8002418000054eac50802a0843dc900005480f808830d7000154800a034968005c34b3a000485bfe7000940801ff3000b88804808975fd0000488006086fc6d00003c80780801d2300ee5c80120800e6b013d88803c1c6080003c092c245000018801e081d82d00129c806e68921000160800241080042501a78500c608016f900355880600802bf3001f38811608040eb05442481e0080127d001604848a565a28003c100029516b60080326f5134006453f244000605d7c8003e0791d4000c088628d000074801808080f5005fcc80168297b8004e2c967c0002044db8004048ea78008c08077d50139a08010390a8000627f8d9c00ac0800c610076d48002,
  0x212454003e785948001c118d4000120828fb700021c805c0800e8f0a5ebc804608005ab028c3880500800329161b488046080082102022c80fc080334701230c808c03ef3c00fa080303704a7a8824201f8bc001608011c5053d788032069d24011ecf3258003202344c003a080012502be0080960800b99005db4806e080058f768f5880b4080025908003f101f15102680224400090029e20000c08011ab33be68808c09e2f0000c080078d1b4e68801e3300340064090edb7000024800c08948d700005480960806295018a50800e080007f08000c11c301d001e439c18001608f973f00003c806608006f1316ec0810a8e4204001808012b9009874805a075248011a0758ec023e0800e590b404880480801609160008804408002230dc100805e08001b10311f480bc143b4c004603da40007a0801307002b4c8064055e84000c09cd8c00629507280016080b1a9000534804a,
  0x126a7000e8080115f3415e081f40804a39004328838208003c74ddd8c80f80819eeb0006f4800409d97400080801231045fa480760801cf3022b00801808000431dccd08036080033b02be3c80020801b73017de080400800679003120805a22eb040012078318008c0f41b000160995dc000608013af00dae88002d3997c00160802d6508fbc880603a9c38008c080082100e0b080040802c87090e88803012352800a2080033d1181dc80143c899c0004066f0c01104f0c7c01ec0804789000704805a0800515692ba882288609d8039c0225e001a40801c810318988034080028d4344f0800c0274f8001e7f9794005a0800eb91db458800202c3a400280800a570037ec8036120498001a1fb11c005808008271506fc800c039f3c001e08007c90032d08006080004f0345e4801208064c100054080380883300028080e903002400801202c91c00b4,
  0x8244c002a0ae28800620800f6b048ecc803a15b520000c132a68002a1087ec000c08019c70009b4806211ea980088ba0198000c080040900a9b0803e01b5fc004e61b45800d208057c50003ac802208032090010508062080fdb7000e3c802e08008cbcaeb708038080010f0cd22080d003000000080801ad5000d7080ca08008bf0b9d9c828208001bb061b7880f6090e83500003c8294d21eb401c40d3d2c00100e3f7c003808003c701d02c80128e4b8800780807f8700b6c8806a35946c000c01c7dc00780444e400180801a2103c4a4805008082450017e4800a0801d530110e880080801a7d002618818c0803413000a90801e0800bb7001f6c8084b85c7c002a467e7800ee081567700030c802cbb522c00940757d4009eb4eb00005a080683f011fbc804804c26400c608003cb00dcf0802a23c14400346d6c8c0062,
  0x3343000527999a4001a1d8d78001208001a5017f2c80060901d59000058800608c5b13000014803a0800139483c4880a4d787c00034044988003002f2680026d8034c0030080598900d57480340666fc0002022720000c0820cb7000968800426f640002419e708002c08011c500f5e08042080263b00cfd480221517b80086080020b02680c819c084d1b5000084801a0800c9d29f4a081d4080024b023278822247cf8c03b4080071f04c744802429998c00041039140002080018508003130176f9000a0815f290008f480300aaea6700000c80a208001b766cf0080540800067042eb8805405655000120286a4006e080082903fd90800a0367a400300acc8c002407df9400a8080025951b2d4800208244630001a0801008000ef080010d23e38100960810f6900012c8138080312d01149c8006080decd004bd880a23f0444001e2fa19800500a0e880046,
  0x8008bf1065f0802a239b8c003e080152b001a80801e08012bf0015ec801c0801f1b0115bc8044080075700e6a480545b379c0010123dd4000608d2bdd000030803654e0dc006008003f100b22c80127f2c600042838dc40090081af030000cc802407226403da08006a30773c080880800329063ab082de0808f6900029c8148081c289001bb480ba080b4490003908098048bc00046080055700468c8002080c09b0001f0800c08a97030000388004080039718f810802408092bf00274880743af2a00046080201b00092480200800b3f04cd5c8006084518001010c1e8000e08007090f578c802e0800209020310809208000250e188480300800ceb00188c8010080862100033c802c04e38c003c85673c01900804bf100977480320800c9546752881906192a8002a0800151080035b04d88d0720044bbc002426c2440026080753d003410800c0800647bf4fc88012082b26b000274806619b9c8000c,
  0x8028db048830800cb99c78004e080188f001334800c080215900787c80726a8a0000109dcb60006006c660005a08001b106f9b4802a052d58014a0804121021eac807a0440f000181c3ca0000629c8ac001825a5dc0064080100301f854807a040d08005ea842e403440602d4004eb988c8006a0801acf0aa724810a0846ab70000a0811a033e5c002a080489b0010e880041c4d90007808001b1678d2080d80800fad178bf081220730fc00d6080089b601c8080682c1950000a080107922ef54803c080160f000c548114397e9c004816fcec00140801d9500797c80363025a8007e08001bb11420c81cc08ff3402d8080f0bb000a24814408e41f300005c81140822591000284801e051e380024215aa0002402ae18002203f9cc0014bc07ec02ac6c92b4004608007c900853880182a53b80024,
  0x767e10000a0800a3900279c802c0801c45000fac80760800edb0103f880980871c39000058801c080019100ee50800243489400ae06bff000900af070000608011150066dc802444597c003008008bd0025cc817476916c04c2084407b000310801c0806c7d00313880120800a7f013e3c802a46b180005408233ff000948805aceb3ec0012080037306a5008074535a7801860813ba3000cac81bc43253c001cd800540012080050b03f6a8803c08208430000c0802a080012508002f9061c750050447dac0034462bf40006082527d0002b88002080264b005f8c80120802c570029f08046080066500476480a40849b350000ac8012370d48007847b328002804b07801383accc8002608002e30ec39c8004093624700000c80420b1030004426a9c80154080251900588080540734580386d24bf4007e08013ed193610819c05cf2801c808045f7000fd8802c,
  0xa0837900000c80260800277028b68801c08020270833d080360752f4005001d95400280801e250ba6b480260800949a584f8801c0800071028c50803e08020ab001fcc8076057438007e01a5d400549768e402781895fc03ac08227a50006cc800c0800061a8318c801a845e1000220216fc0006519ba00002534314001c0818a9100009c808c44f66c003c0cec24003c01cdb400c0d32dcc00664683d0002808001995340c0803e08a6d09000094801c092b19500000c8024080009702b47c802a08003470af050804401bfe8007e08054a90002d480b4045a340198080297504b314801c04ca04079408d0c9f000014800a609d20004e481b540006142ba8003c08000df080033b06bdc10012080abc100bc04806c0825159000d5c805c3eba3c0070081ec5f0001748036b00ac0000c08001df0800283019399001e3094a4002c08031c30069ac8042,
  0xc228e4002604c000002e88a7cc00501581ec003408008cb458d3c801e0815eef000d20806e022f4c0012264ca0009008004a3007f40806008024b5000f8080f6080007f04ed0c802e08000fb0800737018ee9004a08afcd90000948114034cc400402c4ccc01fa0801543032fc881de027ce4000e080017b032650802e080578900ee748036080051b01bf48800c8e71300056080375d0627dc80ea61859000280800257079c80801e097ed7b00000c8014080010d080025f0479e501de04c3e001e613d4e402304ba90c000a070020000c080065508d5b880080808dad0020188016080007f13509c8002089c8ed000038803a080283d003f848002d319b0003008ebc750000508046256a3401a604bb08035e080958900051c80a41f1fec001e826d78001e0801e7100a15c812406cbc4017608d6133000038800601b0bc000c08351430000a4800a080060dd0e090801e,
  0x20806400be0800e71070260816a042a9c007804627401cc1a6a0c004e9e0778000e08139690001e4801e0b24b0001c08bd02500001880080804133000c08803c08179ed0009108022082750900009c80380210ac00340812e1b000114808a08001bb048c6082fc8de36800d2080022d54d48c81aa08000c725f49080162a384c001401a38c001c080013902a7748072083721d0002408132080040702f97c8168d032fc020a1a6b38001408f350006c08007c30edc888058088b52f00004880140a14200010080100302298080180812fe5000e70801a08005ab94d8548012270668034690cdec00c008002ef00fa7480f6080205f0021008096080102505b9bc801a6e5ee00006080b1d300017c8072033bb0001c08204e900022880c8080017529553880060561d400de08006a10a10e0805808001cd14883082c60859f4500021480042701a4003e853ba0000a,
  0x8a1d50000c04ca08005e080112d01a6f48006046890003c0806947001b4880120800527218ab48006081e84b0001c8800c023550002a080588d0022148030081c279000384802609f9500006080051700ce3c801001af7c00f20816b9b000220807e65c48c00c0b7181c008a08002ab07c99081f00bca9002900a2850001c19c908001808003df04ef18809c03cf30010a01b5d4004c05ff64004e08007ed013518803608003c700411c820a412db800261648dc00100772bc00060800407005b5080362dfbc4000225e2c0008a0881f9b00002c801e0806b9500841080060a0ebc007806ca0400b40e659400420800cb502fa5880840801f0f002b00820a07805c009627944001846552a80204080030101c77080200c4db0002a5d6cd400520a0ae800265ec33c00463187e00062,
  0x823d3d0001f8813e03d0bc0024082467700048c802a08000f1c27540806808149ef0002908042081bb9f0001cc80ac080d283000bac80380806f1f00316481360f3078011c0806ccb00328080a253d28c001801cb1c0016080010f01cb60804407caa8002a07c114000c8b85cc004e080061f00c6708028080058119aa00801e081a81b00029480de0802417040ab8826c089dd003461efec40098080169705b02480c4080038f0099cc80180805363003fcc81dc9b02cc0006083853f0001e88046080059303e51480060800683002b2080a807e870007e23c3f4004a080007f080016f352481000c080387d008f9880120b033c001e0302180016080025f007ecc80aa080ed2f0005788004026280004204dd3c002a080735b00a218809e06962c001c41c9c4007866353401280821b9f00119c829e0256c800680810d93000ad8816e08000b3080020b02d905031c05a03c0002,
  0x218a94003612fe20001606336c003e0800ceb10f988800c08000b5c14ce0805e08887db00006c800c08003e5254f7c8002040438007e04b73c00649bca9c002a3516f0005a0824c83000564820c08009f500dde4810c0809eb3000594802a1fc0f8005035fab8003010c2e8001002c748000620cf9400724bd57800d8080f76900058880f60801d09003174832431b39c014a05dab00008080569b002aa080060ea6f4009052a074001e0800335147c68800a080065b392b5c8044080240b0420f4808a0800be1002ba8803408409270001e0800802243001aa49f2c400a001ad6c000869ddbc009408002330bcfac80c008005bf0449dc805a08033ad0025b080de25bcfc0054080006d08001fd191125000e08010a304bef0800608000c509a0f4807e05f64803c40802c0f00e280803e080b8f9000d0c80040807e71003abc8062082cef90004288070,
  0x800b99003330801808005ab012a808012080063d1ab7c4803c05efec005c0803dc90005d4802e44cbb0001a0801c3300151c807c080044908004a9005fad001408004eb016e748016080020b63dad0800c02554800089cb2d80084303460003008005d10139c0809a08003c701323c806e0830451000770816c0800a4904beb8823008019db03a79884de08059e3018ffc801e03fd80000803daf0013626db34000208008e10842008010099de00026080d9a500014c80060f9898000652ac24001c08011fb1e4cbc8002080015110c0c080042e2e2800441ea930008408003b30043b8803c092d541000010806c082ffe30000e8811804c308015e25c3dc0028081c1bd00192c80560800c410020508016987b640012a2a560021c080111511d3d8801e0800e7100e7fc801408007f7043ffc80426c050000e20800443004434803e080ba5f00074081981b067002ee01f3c40054,
  0x399940034080042702ea7c800c44769c00122e4b6800321bdfb4001208006b9409fa08054080022d16bd2881187ed7e80302080652f00e3d4815a08003fd016fb083842bd14800d8162b8800085bece8003a05c274001808006d300ccb480060804e4f00bbf8800e0827427000a6c804c0801da5002094804a08256ab000070808208000436fb9dc800e4cd1d000100823da10002108042081023d000294800808053e90006ec800608064c70011908072827c0c007875ad84000c08019330033a4801e13373800787704e800780801dc5001298816c06d050002601f36c01000800047043734816a08005d51c5e3080160807eb90045cc851c15f054008c05acbc005208000b308000ef01af11000608067e5000e34800c316104002a4eba1800500806faf015c2880660805c2f000d3c8036080a1ad000340807c080152903c108808c17c350003c080173303d04880c4,
  0x8015411b8d8480481a1264001207d0a00054080148d12a3f8815c08149b700030081860800f5b004dc480b60813c93001bc8802e8c472c004e0801a4d009630811cbb44f802ce69279c0032080091d019168806411f0d000200a5a70001c08037f300160880182bed0800088cd538002a53e82c01ae0b413800ec08073e5008cf0806c52728800600aaba8024a58f5fc004e0546a8003e06d72c00188fe58c007c080cb530025a48014755eb4002231afb8001add5a6c004c080016703f33c8024080064d0071348020080016f08001fd0dfce5002a080f5c900349080400aeed0018c25d26802880256f80302081b7130006648124848ff401be0800e6b014320801c063828001e08018a7017a9c8032212cd8000c05c7b0003008001b701a65080104c1550008008e27000b45a9748007e,
  0x255378000e0ab7b400181cd1140010080006708000ad08d90d001201e5b8008a0805f6300030c800289f470003a44118c0014083b92300049c804608001c9022e488212080042d0348dc821c01f0cc00be0802b9703a89080e408001b108002e3015199000c0803745000690807204878c003c08008e10035dc8014081230d001e7c80060800eb90024e0800c0809bb1002c988042080317f002344816063e7b4010808083b9000b64810402e2ec0178021d2c0008080011b390494803c08144350001c48082090a2a900003080860801655006ecc80a6080006d08005090572b9004a080296900954482a00800943012374819815950c01020b77f0001c01fd580020080014b00fed8802a0802c5703e024801203e62000165ded8400de1196b80018080470f0029e88024cad7c0001e125b2c00382c2f7c003a0c732000a408ee897000038806c138f8000f002ada00046,
  0x1960f8003008029ed00112881f40800edb033d7080300d8590000402e69800b40460e0004a02d38c001e080226300cb30804008027c1002b508074105d7804b40800013080003b1c7d0100f008054c50025e0801208008ad009c5480bc08143c900011c802e0817edb0002e88008048db800300a0028008a104494002408002d70ee5f4804c2a5b5c001e081034f00412880180800fe9000eb88038020698004e3d687c000a032cb800c808154d50018c880e808001a307d028801e073e9c005c020344000a0814099000750803008002c5324ab080020808c8f0036348106080a54300222083441295a8001c080009d0433e080fe35953c00e40804451000d8482e208021d7000bd8804c67ed80000e98058400700800dd316f38c80620800f950335c0801008012fd00bee0801a0e5b6400340800ec301eb34804208007db0040808018080094301a790802a85b0cc0042,
  0x3d9b60000e0801369396b1480540bb13cb000004804c0803bad0095ac814004804c0024877c54004c0d70dc006632dca8020408001fd009090807e08000c50800443050f9501b8a713bc00960800bdd0696588108083e2190000b8818c0ed5b0001c106bd800202e6b08004008060d9013a58802c0806113008b0080520350dc0038ca6f84006c080160900279481f0080112d0024b4815c08000df0f59f4800c081196f000f5480623bc9e000300526c000540800709001fd880180800943007a488004c751e0002a0801f8509d884813e080010f0543f080960f8f04009e40c6580154080385300078080c04a1300028a080429700695c8024080728f000e8c80060cba58001821bb58000a9c012c000e0800161080026b0519f900660809527002edc800a043ed800381758b8007808015d7013da88004080063d73ddf0804e11c01c00320800f07004c70819c,
  0x80364d000d688018c79218001a0f30740022080e705000900801208182510000b4808c080051705521c805e08010251c61888018028878023c1ef460026a080d837007acc8004080174100113480120805567001fe08090080015152884080540800d8716f18881a008043e1008518801c08013f902f2e080426b8ee4004208f268001404735001a40c7868000a02a39c00260fe6f80006080467900142c8040082d7870008648048080184300d014804a9367d8004008000bf12e028806c080006108001df095c4101620804a5d00dbb480680b903b5000004801e08002ef008fb08084025eb8003a032b5c0020d6e05c003a8be6c0002a0779340078085727100003c8174b18acc0486056fb8000806d348002a1a084c002a0804c73035990801c07bb8800500867ea9000028802a080031d10423c80065d5d880064080018d280170808c14ba38004c,
  0x7926fc0024bc583c00b60800907a2e09080d2080048108006a300510500f017ee0400d608103f90033c081be080beb70027ec8018131ccc001208003ad6bda30800c08005810e6f08805808003e50ae4c88020d505380178080177b001608800205cca4000c2554fc00421b61d8000a08018b30dd07c80620800a63002f008114c9cb08000a137184004e08026c3003be880d80804f0901267881260aa5b3700000c817a0802bfd0007f880180aff38000e080092b0054d480061b9b20005a0bee085000004805e080029504095080ce08032ad01822480a80cf874022208b6095000040802e027a2c0018023184001e0803929000a3881dc128240005a4ba2740010080064702f274800895114c008810001bb00a3448078d904640024041334024e0808bf7000d488030081a597000338807801d7e800cc7163b001320800871001c3c807208091030006588010,
  0xcca59c0050078e7400120800e590220188004080028d0103e080960349d400245ec32c008c09bbc4002a02f30001ae0800089a7a51c803ed01fc8001608029d700f32480d80aca94013a63770803be04fecc000208029e9004b9880cc0811eab0001c0804608008ad0ad4fc801808004490735e480a8915f3c00140801afb12eb84800a01dad80012074a9c0002080021d00f55080540947980072080024b6509d48162082f76d00010080349a50a800a4080026ba7d4f0809a0805ca7000c54802409fec4010e0801faf001ed8800e5e43bc02a00804ac3000b448178080158f00cef482160800a130ebec08164128b58002a080554f0153a48076081cf91000168800e8f9a4c002e08008590c3b40801e0eec1400020801cc9007780804c08011a7057c18800202c77c0046530b3800180802b6f0145088032c6abac00602f13f40070,
  0x8004810ead34802e0be93801c20808dcb004e84848c51a4940090080296900986480500800d0f0df67c801e08123d90014b0800ca4e31800183cc3b8005a2fd0bc00b408047050061ac80fa08014a10031f8800602d8ac000c08135a9000bc48024080008909993c801e0804ee900a3b08020068bf0000a0560f4000c08019a3002a9c8008080146f00169480a2080102b00b150810e85ee74026a08000e908002e307ae4102c43b3218037e084534700004480422b30a8000408004b108e2f080260800b7b10787c80220805cc900a620804e08080bd0002ac80060804cf3000a088066080028701944c800c080033d01491c803e0b0038006a3ea864000c0801273000e6480246faf4400a264d8e0001245d86c0038080224b00110c800a0800359008a78803c08072b3004200801e1d6bd400320ccb20001e08001cd1378e4802e0800397bf3da880cc1f0890001208117f700306c8030,
  0x8001eb023af08030080015d08002cf019291001a0d8c0400760800df300ac50804e080006508000e505f7e500080521bc002408588d300004c801808011c5005d2c80f60805a11000d60800a080033d01c19480e00755b4002805b01400180800edb68d5048030028f14001428fa8c003a080002908000430dcbf100c00802c8100f69080260c5464006608014bd0167388046080a0ab000fb480680801df50b04bc865a08000290adcc880a81be1e8006401b330001820f2e00032053e3c008408001b700881c802402984c000a0ce0b800541cf77000b401f0f8001a051c5c0028b631540036080031d038bc8801e14b044006c616a1c0066080002bdba57880306bae580008bf303800180aa6547000008800a2b75d4001208005030101a0800608012793c705c804a0802e1f001280806a08004a351eebc8014080d42700028c80a60936a800240800be90028508086,
  0x55272c0032031750000a08011150011dc804e0802c59027b408056079bac007222721000a0080187f1518308012085853d0001a480200566a40028080092f0bf3f4804e0811f750014a0804a452b0c02ca023c78048c080002f0f31a082c40205a800160a2ce4004ec396f0000e080711500d844801008002e7031bb4801208002f514a750801a8dd504001e207440000a8317a4009c080029301728c801e0c69a8006c08001a30586e0801808cc5c300009080120801445022254804408005f306e39c80ac08004d502dce4800808001d35179c4800a0dbe88008631fcc40006080071f0f62b0801608011d100120c803008012b300f7ec803618bb380042080267b004a7c805a6eb14000380366b0002802910000960f28bc010a08038470060408106022b6c036ec821980256080123100152480aa1888d8002a09d20f3000014800a,
  0x8008dd002298816e15938400360800e57087d5080c827ab8000123c3a24002a04a9d8001e916db4003a08000df08001990257290006091fcb90000248018080509300054c80020806c550053788006085c5f90001f4801608001852f8fe080621acb240054080883d000554804c08003df0800511008cdd017a01ea98002c0800133015790803c1464980024648b5000060800b990094e4806c1f47dc0010551e74000208167cb0001b880a8080085313ae188004080027700a29080380805c0902a100800a08003a101e5ac806605f0a001da080197901a124806c080fd6f00078c81e219141004f0080292300c150803c73cf68001a08754750000d4801002466c0044080065b0095b480360800ac105599080100803d19017190809208009a3c32f5c804212f2c80030346418004608fa54003e9d0d0000660f0d6c000a088ee010001208006b1eba4003e1df1c80022,
  0x128f78001208008bd005464807608111470004388026080157f00d90c8004292044005606eaf8003c4bdab00048080768b00424080229d85f4000e02bc60001e08018df0033dc803608006d309bc9880240803d73000650801e0fb7ec009008002870233e481062bb198008c0a6d90019e080102b0dd114809c080556700e99c801e080204d000740856404596800460808fef00894c800e08345770008308006080836f00b2e4802808d017b0000248060080191500a8fc80140c4cac000a080240b00f8e880440648b000100803f7d01d1908036080bcd10005948060080032b0740648012080016708002e3022e01000808023b1027a108076081e9c7000144803608016f7029b6880140804255002270801c021408000e0864d690001b480040802e2d00d6148050055b4c006a080062386b4a080a407286800100b70a800ae080682d0027fc818808001c95137cc802808032cf01ebf48098080035b0096d4857a,
  0x736eec00220803cf103a0e0806208d5271000014805a02ef18002a0806e75004fe4808a09cb80004832a61001020801c8b04b97480dc0801597006b1c80fc08000c102921480de080314500798080140803143000e98800a080bdd1000d8c800e7ed7380052082a8f9000d5c800e2f85680022080285b005a54803846aad40022080529d00057080500812afd0004f08048362cc0007008003f52b23608074080026b00b1b8800608136130001ac80580801e3d06afd4806c8d6e04051c08218dd00011482160801c99050580801e08407870001d480443fea44004e15ede0001e0817aa3000914802a0800b8d048530801209d99400482d529400043295d400260804087000568805a0ad9a4012a0800b7bb28180800e0850fe900004c80ba0800eef024a90800a080036d01df4c801208bcd4700001880140800fd11599d08006080096b00183480100801159014f64802a0805bfd003ff080500a6b4d1000010800c,
  0x63df0016608000df3a923c80c8716f6c006476e63c00620841adf00020880ac080038f0b19f080200f0b30003c0803217095e7880040800373186b70802a259644000c04e03c01ceb07fd8009e0805d4f00093481b4a5e2bc016e2186b8000e01c3fc00de0806781022e70805e19a2d400505fb4840010272e8c001e080279d064488806c1ede000074080078d002db8801e36f0d4002408003b901348483840a553c00960800d1f24662081ae230334003c01b3b400080804879001954800a0802089002bf8819208000b5043b84828408fc78700005c80240358cc0018080a301007834801202ee20000a08014b700d25480020804799001348800a01f71c00ae8cffe80054085e0f30000308038080968f001700805e13f5e4000608111d3000378800602052c005401cf44002c08050a103acf482560800cf700f780836e,
  0x80164f025880801c0806811000e888026069bb40028080089f5f568c803808051f70027dc80040800295c1637480022b025000160800b23b80404807e030948011c07717001e6080076108b7fc803c0c97c4000c0800623002a1c8028d672d4006208abaf100002080220809a75009b7c80f68223900048a34b2000500803571000a00809a080007108002a10a4f3500320a16d0f000008811e02e02c04fe08000e9080026b018db1000e04d2f4002e0335e8001819a868000c09819000080800b9300176080580939900012100009503b49c803813375c002809f954000e0800c5b01157080b408000c55635188072082b3e700050c80100800089080009707c56d001e08fcec900001881403bbec801bc080132d000fd0804c080154900f948800e209cbc0034022374001e362898001408002dd00c3b0804008008c3c2d6f080e005327000fc08005ab0e84c8804c08008bf1bd1408068,
  0x8003d70081108066020dec00420397a0006044bd6000224864a4007e08009c789c0a080080800257498eb08016382e84000e036a2800a0080112d00e92880248ee240007843abb0002c0859f890000688034080039739d7d0808c080d42f0015688012080d82b000e3c8160b35ca4008a080005908000ef7b3d81032a100000b407904810e08013ed3a6230836c3fcf1800600800017272388801e7b690c00200377140012080013db3733880400800d1f0015a8800e097b5c000c05fbf4003c08017b906c99480360d3340006005c080001623936400382c547400240803f65000e8c8018080021d3c5a5c80060801051001ba0803c08d734500005880ae3296a400a2080137b039b9880340805723000360822e08003353df734800207ec8000b40891e8500003880ba0cd73c001002834400f84a95f4001013056c04ac059014004e,
  0x80008bc324a4803045125c0066080157f02dcd0802808007db8d86a080a80801079002f1080380800d8b030320807e08030bf0523b480ac08005ad003aec80321c1368003a0f4614009007c32c00360805b250050b88002080035f02399c8090ddc6bc000605976800ee08007cd3f21fc816a084bdb70002088054684be004f00800c250660c0805608579c00123a579000a6036714001402b204006608001a50a3ed080280801c4f00d7a0805c0800053b5125881d8a461780008037e68000a08015bb0225b4801409a5f4001208001993e86b880280800ed1009a38802a0801ec103798c8030098db4007808002590335f48012080009708000d308faf1002c080016108004fd026c39001c0baae000780a54b0013e0825add000dbc80200bf4dc0034080139d000da4807a6d8848001c081b88300042081ac4ea6d80348080063d01637880ca890d84005c0800cb5887bf4807e,
  0x8005d52f8cec800e080067f0b87d880a239d6cc002208002f5008a008044035558006c3e94a000040803a6d000498801443e290002e2e03ec006808b64c05dc02133400c40809b2700b3c4806c47e77c000c086ec050000b48048080078d2d3f24801440bcdc008208067ab009c4880140207d000488e9ca000600721a0003c01fb08001c080296f01b15080b4080170900292880060800355c5c90480740800b8900724c80280801b8301773c801e0800551832f9880120827c1f000084800208001c93958a0801c08077f30023b880320807d5300104c80c00803701003494803403084c0062080f805004b288052cc5d0c0264ccb5d405940801c8b08547c808a1cc410001206f72c00380f7c940046223ef0007453ca28000c0598f0002408006c5003148807808009a3010c188070653268000c080615501c9e0805a66a35c0008,
  0x5839c80098080011b012b68801008054530303d880b02ca93805fe082fd9d00024c830e080982f0006e0803aa1166c0002cc3b9800040842a0001a34b584004e08004fd27bd1080a60801b470038dc80140807d8f000e848028bcacfc000608000a716ad0080260453f4000a0800dc737a220801e090edc0048080235901f194800808dcdc000608064f700206880d0293fb80006084f6630003cc807438911c009a080024b02c670810401ae5800343c7f80041c01ecb800a20800fb3003e0c80761050a80032080221b008204801c0245f400200807a27000214802a0807825003ec8804208003d10a9c048046354dc801ce04d28c00a208c97f1000048814a29bf74005408000131733948002092e7800700800d132e1fe880121bc09c0008b6927c0048213874002a0e8dc0000a19c7dc007408011691a63fc8010,
  0x94b0b4002a765408000c083e02f00045080381f34e0000c08012972610388012080349d003f7c801608003d122f8a8800c080065b00ebe080140840a53000338801008008f50021d880a2080033b009aec801e1a2f98001808001df0266b88012209544002a08026650264f0801a080af570049348012b64f08001608002d704ec3c802608001fd6cffe0802210000a3c3bea4809c081028300381c80360fe8c8050a080063d0034d48242086641b0000a080b2703854001a08000a319c568801208f9d40010d0f62c000c080e97b003b4c806e080d51300181080040e8278002c08004b10052108070cbe8f0003c7af6e80008081cafb0002c8804c112a70000609bb2c001e048eb8003013c5480066080002b08002390a3f5d00124b6dc800560e25ec003611cc00001e08009352c728c80600805bfd0004f4801808136db002e0c809c0c0f5c009008010210400dc80ca,
  0x80326f0064a0801c098dd80002080023901552c8078080022d0495ac801c08223c005001b1b4005205a168017c01b940001c4f28b8003e11bfac00cc0802d430018bc809a080109105004084f2cf4d9400363e793002ae08454a900005c801e080040f0124b88024080006d0822d080fc0802cb30aacc8801222840400a0080097701101c803608389810005e880740800ac1004e20802208011ef25c9ec8008050f9c007e04dfb0005e0800fa1417ce4801201b99000680802a5f04ec208010bad74000621726fc00e8795324006e07b9d000be7e84fc001409f66400309ce2c40244032f0403f8022184025e08001150800269010bf9003a0413dc001e0800dd5018be8801a02a884009a01f9800042080c7c10001ec801e08014591e15c0802c080251900ec98805208015cd00227480680801cb5001e7c804208ffee3000050803a,
  0x803e2f00e70c801e039a68000e08d41b9000044834003558c002c08014b10978d480840cc93400780b1a6c005e02ae1000720359c4000c08779e700003c80200801723076e4c802e08c5293000018805c08028d9003200802a0801b4f0013548030480724000a08001af805458803e9ff28c00e208001750312d88234062f1000020c3e5400a602f1c00014207da80012083168d000134802a080015d1052208018455270003a0f384c00780813b8f0023348066081293b0035408404080074b3ac928801007af28000208c959300006480340800551d074fc8044080559700e52480b23fa8c0007208201ad00008480320b093ef00000882620800fd300cdbc812208009e399e050806608029a7000b0c805e08021e507cdb8803808387a3000608806408a1d0d0000308024081f867000258804e0bcf04002a0800a21400c68800c080060d11dae0800608006650025ec806808001eb0303ec8012,
  0x2b79800061a26c40052463758007408000970505408006080128f12979480120802b5501283080ca080044500665480329bc348007e080082743b41c80300dde5401240800071a7295c80480808cf30003e483264df308012404cef00144080036d3fc19880620f8af40226080051703da288024080224f026850801e08021b30010bc800e09e55800761d5ca4004a083262f000518800a1d93ac007e0801b31078d98804a080161b3119cc80d219aab0006c08041bd0074a880167a1ec40018373d94003e2337a000041869a8006e082fc990001c4805a2737e800766eae0400020c8eb8003a080002906eb7480b008011e70031fc81aa2783b002380800bfb066600803c0800a1f002a48801406d720004e0801b9d002e54802808001756710c4802a132960006639cabc0012080254b00099080420861bb90000e48018080155f0023048024,
  0x4a8d74018c0800d3d53d524811a81803000a008013f90022b080360803bff001e0c806008004a3be8cb4804a738d30005e0838ce9000054806e252c98004602532c000628332000920f7ef400165a7110002acbbb84002c08900cb0000a4806002ef9c000a1d5f5000aa0272140256080025f0df290807e080161309a1ac85520da7f00020029390003c0b06d19000008803c035440002e080af33009f5480860604b80024829390004c080303b024d68802c0800199009220803602cd5c00520803871070b9080387cfe20001c080006108000831a8609007e5499b4003c167a54005097bb24000449935c007247cb080074501d00000608bbd9500005c803009991400480c121c004e037ee8003c27e870011e05181c00a2138d5000f00937b0003602364c00e6,
  0x8315cb0000a080040804b3b0101b8801e08ebe4004e0320400060086400001e3d2dec0066029658005a089984b0000b4800c085028b00039c803e08987df0000d080460800c9d018d8c80147be30c006009923c017208008cb07528881b2081c7c9001d8c829a06acc00040200001337a7c0c0a40764d800ba0801c3d020dd48072081890d0001a0802e0811e6f00045c806c07bef4000804c75c0052080a907000e58800c035760005a1876a4002408206630005dc8050034d1400e8080005308000e504cb8500ec08012b3000e3c805a91490800101bf2b8000608030b901683c80320811ecd002eb8800a08abafd00003c80361039680054035910006808ec3f3000020806a08000e30445a4808c08093c002a118460019c0801b83003ac8806c08350e70002d0800c080094301e798809e0802b6d0236a48064a04f4c0096165648003c080003b08004cd04da31025a,
  0x8030ef000f50801825f100001807987001000802069000c90808c081f9a90000b884900bc7480282080035576b5f480420800409003cf0802c0800bcb0422a88022050b440098080260f00062c800a0800b9b001590802c08000e903ce1880220800b2343b93c804a415c00003c043b08011a06630400580803bf500f5ac8014085a76900004c804c08187ab0000e48002086f5290000a0803c466108009660ebcc002a11ec18004e080024b08002bd02722d000a08003a1021f48800e0800ceb1745748022c43ae8002a081b0d7001d4c807a36ee100618080394d0026e0816e15e75c006a08081190003f0807e02a24c00d43949940028080125f0012b480661825b0001e0800565050484800e19b2d80004130a7000200801c45009a70801040f65000080bee2000400382e0001eb5733400301994ac000c80607c002008082150018648006,
  0x8040bd00e69883ba08004c103568c80104da7d40416ad7e38003a080f605004734803e14a488007c0800035386640806e04d8fc003c05c2ac00a0ca15bc000e062bf0002208250eb00072c800c095b13b00000c801a0800139030200801e42a66c003a332af000aa08010af06aa9c800c2309ec003a0a31d0002a080006db8d274800e0804393000d00800a0d7b5c004208013f312a72880080807c37005ee880340294f0000cc21018004208007610327cc80540800119080025905ea65056c0809c7f0006a4800408008f500759c80440806b870020ec802e080230901b6d880060814d730032c48050080047f003cd4808a080038b1a0a28803a4485cc01100b7d4bf000004821a3a52a0005c125de80084cafde00018080e6b7001490803404558800a20801279000c3c806008001eb0107c4801a08007550176f0800408140330003a8802408006172f178080b4081723d0010988074,
  0x8327bf0000f8801808008db0026c8805a0226040016080230b0340f880a2080068502ccdc805a080021d02ec80810208028610357b4813e6bb500001a08001af008bf4801e081be11001d5080e408001cd191758800a04946403141a9cbc0016080052f296220801e038d3c000c08009eb36150c806e080016f01ca90803c0801723013dd8801e12f16c001802816c00400800905009c6c806eb712b0004e08059030003ac8012080047f00daf080420800b230018dc801e0839ef500007080720801af300a2c480b4c73afc0036080492b02fc088006023d2c006a083235d0001c880f608112e500012c800c01aa8400620d6e700040177930004450d068000a061164001290d350003219b87400402e1484001e08050d5005fd08026156e0c001c0800c5b00297c804808000c512411c80ba36ed48014a080088332505c80060800fad0981188042045f9c000e,
  0x800dc707656c802408006837605cc80ba0803ebf00372080ae151a04012c0801e2b02a14481401447ac00647e879c00060801bd9079f9880b4080010d3b541080729d6794002c08001af87064c8084142e640010080036d018eac800e0806bef0019d08090510bf000a21e710c006604cfc000120805cdd0045ec80462b33b0000c020928002608001c907cb8c80180686a40058080349d0422dc801a030028001008001af080045500b1d900ae7eb754007ec2df600092080fc410007e483c09657bc005e0800481019bc080600800313be500080ae0800067080006d45a17d0036082d48b0000d8803e02024c00949870840212080103f00107080342677f80002c399f40028205764002408005ad057dec8018023cac000c0d5e04008c080a0b500d1e480a825570c0028080ca0700051c801e041610002a0626ac00a4326f5c0006,
  0x8018ad04b9848026081e60d000118800c7e5f300010080ba2b0001508096080958f000dec805402400c00c80800137080052f00c4c5000a0808baf00238880d4175c90001e080006b7ee39c80a607b22801b812167800ae0df01c012c0812725000ae48042080163d01d06080222dc174007e0800095080020902616100b40802d65000ac88090080038f01f3988008cf642800460818431001944801e080b91d005880807e954dec002a08008db27add0803608019ed000a2c803c080594d011d0c81f408002ab1d226482ca0828135000a10802e0800755003d74801a080c96b001f40801c08082c7008748801808087710011888060080628d008da8809208092210004fc802e0808369000618801808007e100571880624d000c001209358000303b866000100800833031e0080360805917001d048036b9a2b80008082101d000b68802208016a901a57480a811064c00f808004d500521c820a082baf3000080811e0298bc0054,
  0x800761002f90802402c91800ae031ffc01ae029f7001ce0800e09367aac803237993000640800a13025f68805008032cb0093888028081345d0041b8828a08006b90452b481903d78bc01a008075b50003348034080892d005b5c802a08003c7004068801808014b1006c1880380801a4d0b41a88004233be0002c080364f001fd88010080009d080015b045229005a04362c003e08126490002f88046180001f1c785c80023215a800060f44ec005a080af5d006aa88028083d735000048800e08290bf000454807e08082d5014800802403b638002208022ed135fe4805c08ce2400540f647c0054081ea430002fc82a4875a54021204540000040903861000018800e0803e40016384e7000500803c110010708028124a40008608013190f07648072080048b142bd08100b76750008c0800dc701928882ee081ada30000f480400e3dfc0066083c2ef0005d0800841c3800046,
  0x805471001284800e08022390be9c080100212a0007208019970036cc80120800dff00751881ac08002578814408282080e9690057f482b0293fc4012c08005a7002db4801e01fab8000e1d962c00040f764400a40a077400420804de1000c888046080156b11c46c805608009550a88608010080074f00e100803008553b5000060800268ebc400460bd150009e0785d4000a2928c000541a6568003e031cdc006008001eb0afba4805a08001a308002ef009d59005e083354100075c816208053f3001d2881e2080e4cd0006a4801c0afeb404440800e5d04275c80020800097080015102ff21004e0a0924000408000fb014d2480122e8a98008a0800af32211cc8032080032b10d92080a80800ac10024d081a4080b14d0024c8805208008f9502bfc800e0b0a34b0000088010082b6f30008e8802a0872a4f0000848002080370102b73080826d4d6c0042080000b228af880e03227f80012080ede30001e4805a,
  0x497d8004c081878d0008a080380805fb302a7108084927fb800c0b2454806b8b6632800060800df3043ddc80205ec30c002e0f3c3000c00800805026f708030074790003c080010f00d9c8800e08058ff00310c802a08005810135e8801c2345d0001e080105112a40480060a4a78003e080248501dac4800a101148003c085d4000080801ba7022d50805408040910037b8800c02ea30006c0806a87000518800608017770b709480360804165000520800c080006d08000df35caf9009c04baf000cc207ef80162082c0400821dde10010401a4f801ba080035516a27481400816fa900010481c21bc470021c3ab9980004081497b0006308018080352d028b00800c08000d3588b5880021ae234000a5681700014225548000c080010d08003a104f99100720862c1b000094800408003fb14d414807e240af8000c32361000300848865000270802a,
  0x254694002c047bac007e08008c30f65e081480801e8902ee90808c25574800160805cd70032dc8012dbedd8007e1655c4022281d96801160f829c002a08000c5045bc88036080b8c7000b448046080092503c750805008026ad095f30805e08e61bf00006c802036223400166d5918001408010250031c0802a469f6c0010052b0c005a1055b8005008116bf00011880b809d3380054825c6000a4b8a608004e0800059520e2c80e8778d3400e602a82002b2082836300013c816067e54c037405fa440042091aee1000010806a96756c000e080007f08001cf098721000a080003d04020c804202e338001e07155c002c6eca5c005ec06d08003c080017f025680803e01a9b400be080082939cb28802c0828dd50003b0800408017630019f8800e1a16bc004c26097c00020800d81046690803a557c7c0122,
  0x80006b080008302e2b5030e4a97c800700800a8b025b188240081dab30010f8802031bc08003608204e9000d7c801826f5240144311e6c001608000bf01873880500805411000908802808019810b7c4880540a0da000180802029000e70801a4ebd0400723d7528007602da8c008466f12c001e080154906601880505f9cf8002e072fcc0018080063d02fe74805c081dbfd0019548088a8843c01d008005c926b39c804208009ad0032f081244b55f802304a12d802b009c5b8016a0847adf00003480700542ac003205353000240822cfd0002f88076bbdfc40042527988003c080315d0009c0801a17d2d40058cab30c005c0800be102141c80580806ceb007eb4801a0de6400012080227500085480882dab2400360801ea10da0a080fc08018c100199880bc0a68700012080026b0409ac80b2080215f06e6e8807a12dd9c0280,
  0x2f0740018be9dfc007e08021c703b7c880d008010b12cbcc882d8080dcd50002a880300800751057da88006cb81740046137d0000140803b810017088012081a245000124800c0808d790006ec806c0808f9900067480460802e39036048805008003f107832880c4080101f052e30838008019db00b03080b229ca9c00240727ec00541ede3c003e0806bdb000940801808002230408b0808808005a7006c00802408018b32620c8803c0807dbf0012c08374b96fa800060813c15000adc8054085bac0088081a99f0004ec803007e27c003e080db23000a78803c0dafc0005208007c3003234803e080ba0d0093a08028020790002c082a3c70000b8802e03752400120d5918002608057e500062c80a208000e901d57880160b46e400daafe298004e5bdd44003608100f100088080220fa11c019208000710e85a880260809cc1002a5c81c6797dc0006208023dd03c4c4801c,
  0x8137cf000144806e11a03800060f107c00664047200094080051b014b68802a05387400620806c31000460803a0dfc4400540807b1d00fbdc80ec080360700fb7484fc0800e9b206e148008062a8c00120805eb70143c0805208000b508001670d4dcd0030023c1c00540804613000354804e080bfd5005f88801208003c700452480800e84b4000c0800c2f1d46c480340800bfb0217bc80320a4cb001b6080027736a72c80480806ee90051ac80120800ce501379080280805da901a40080b407e3d800aa3ac51400704e28bc0006265578003e080534b00adfc80220804ac30004c8802cbf4bc000460811cb90018fc808c47a1fc0066082e3cf000050809a0801999000f248510086a77b00003c808a2d4728004a08004c101bc04800a08608e30000c0806c08010250026e8802ac65d84005c04604c003002706400280800fb3000f54802ab8d298000608008271be61c802c,
  0x821fa90000e080280800de70015308002080838f0002148018080549102194c802e08004934d6040800608004b1985cec80261c7f68002e08007db00522c80682c743400363710f002e09765f0000603be8c002c19d7a4000408098bf0002648066080035501f938805408087a900027080320803e6301fa14811807a34c01ee08077f90012408034080155f045468803c080164520b260806e08e054004003ccb400ae65b3f8001208003971d775c804485d9ec008e04f560000e5321bc00422123c000545ea168009c1d6320049001d64000562d4b44001e07cd680042901ec4000a08016091d1b40800ea7bae4004c347f4c000e051df0002208004c722fcec806e11a9b0003408c81eb000078802c159290001808001a512752080061d8e94001e08006df0eb64880dc0800373078420801204ea8c0174,
  0xaa9a4004c08002d714a75c800e08001fd0130c080223f831c004e19dca0005c0807efb00828880fc053b90029e1e5cdc036e0800b9b8f26d88024348fb000700800a7f055d708044080ed070044a8800a08885070000548014a3402c000408036e90009b4801408197bd001994802808072fd01b564808a080159701f338805a025ecc00086adaac001e129ad800045521b00026080f6cb000c948012bdb7a000640727c800140809c670001708022b6e26c00a20804c330091f880360800517087f9c8092b09b28007e08075a10003ac80340804dcf00180c801e1a3a18000608c724d000024806e081c36100065080220d18ec01101082ec00824f6ba800180800b2d00307880186e9e38038c080019100efb0837c98b21800260800445058bec801808003b3085b8c8004080cc4100027c800c0803d9102ccf480720800f43009e8880384fb4d80354,
  0x800295036f5c80c40812fcd003534820601eae8014408000a30284e083ca081a8ff00009c8032080606502558880a641af5400840800cc703573c80020803e77006bf0802a47a134010c080f7d30016ec80140e975c00307e4e74000a08013c32a48d880c60801d23004d648060080082100858c8006080085f14181080180801231007140801808035b70169508074081b36b0002788088080370101d35880b60804111001d8481a40802e0d00259c806008001c907e0bc80f40305dc006e703c6001020801e01092e3c812ca0272403ae0801951123a788046025d94000c080687100d79480065892d8000c080468100cba08024a070e8004803310800623edd1c002e08005d51a12e880b4081002d004800800e1b6c2c008e08001151018c88018421578005408003f511ce5081640806b0f00eca8806c0800e5d00c0b0803a083eda300012c804802aa8c003802e664007809c76d700001c803c,
  0x7deb50005430ac880096121c64001e08000e943ece08006080296f004024800ad58f40000808065570039b080241bb8580046242c1c008a126e28004208001af0ba684803c0803b1b008ab4811a080074500697880620e7aac017402957c062405a2ec000a08005fb27ad108008ace40001060e66c40056080035f01bd88802206447c00d293546000120800acf03a8cc800208121cd000148803a08044ab05231480020802513001e40800602783c00248004dc000a1915f8001e2037b4002c080768b0015bc80040800ac1008ba4808464ce9c0042782df0003608051d3000f54807e0ac2d8003c08000832652f080960264e4000801c7a4001608004632c7e28800801f55800a608000b3017364806856a31c009c08099bf001ad4801c080078b19b90c809c0800d13079584802a08045e3036240803c0803f370064c88086,
  0x8011ef0016208036095b9ed00000c805606d4c80004080c7a5000300803608027e300318c809c08001672185bc802a08014bd006e28803c02c79000143512180048a685c800ca08010690013bc8074379bdc0064080ca8d00030c800c070b3c00bc04220c019e2b5c68023803fa6803b6063304002a3124e800460f360c00321be13800900317a8005a08023e309089c80460800fb503cd0880180800cb3007308806202989c00403d8a5c00060801d690061f880260803833004e14804c07cdac0006080059f03040880a8212928005008005fb0088d8802211b38c003c082879300018c805c08233d50006dc806a08000ad167a60806e08002412bbe8483d60800fa300709881aa08002a1006ccc81ee4447a801ea0b004c0006080084102db2880a208005bf021f0c803e67afd800120c82e400408b4394000608002e7118ed88014,
  0x80015d00a9c480221c18c80026080035900476c808e081ab37000330819406aca8020a023e4c00360800883796d38805e08002b30072cc804802259c006c01f14c005c9475dc008e05ec500012080125f000dd480620800ce54fe488804c08031d5029850803209a52c004e08001b700adf08034089ef800060802a6d006b1c80b40e81ac001e080044f91c008801401ccf0005a08022bd005d34803a050c880018080b25b000228802a08001850094148072080ab190004208014030ba8001e0803079007fcc80ac06732c000c082452d00063c80120800e4b03b628802c0800e9b004b708088080001108000fb18600102847443b802ee05bdb400a80ba37dd00000480e408009ef001e1480280808c9900021c80144d69bc00707c07c40014081fe4f000094801c08001cd0263048032087a5330000288028033f1800723ad4fc00e00b1e84002a2633600040,
  0x800257013b3c800802564c008e02a7b0004e080299b08142c802c08016b504bd9c802a151bb80012d300fc01ea0801c4f01b75080ec080509f00cec882fa08cce2300001481ce0800cb5003dd880160800dbd00144c800e080d67b00058080240b1578000402faf0001e08000e300ff84809297f510001c09fad8b000018803008b7f0d000078803c080010127ccc08050080052904ace0805e081938b00042c80b00802bf302b96c810256fc00004c08040250028f880240804e91005820800c08003e5005478800808084f1009da88046080132d02bf5c800c0803af30027e48012154410005a08009770078b48012080485b0005b8800ccd2e40001208a21ab000024805c083f2c00040a941c006c01adfc00141d3894006415ed5401c80b1c8400600804f810018b4802c0800449020f84800a08aa6800c00803f9105d7c88066080478301a7b480026340580148713f58027e,
  0x80033b08003d1013e8100a808006b900253080a008009850f0690818801ffa000ca08db34001e1a9fd00036080011bcff90c817c080152b09e3b4805208024cb02d348801e0802a9d06c2dc80143f7514007608069c10012d880902a6e2800b6080b40d00014c809c084503700024480220407d0004e03027c004208018eb028ef083620803d1901a894803608095e90067a08042080636d005a1c800a0800a31001b48800e0803ed70044a4801e03e6b0000ad661dc002a20b278012608e4f9b00005483322e6718002e080094300da7c800208003b30059d880826de4bc00a80800b15001cbc80180803a310088ec80300884f0500003c813a3a35a000ae39d1fc00e2023b80000644433c004814645400300800469af6a7c801445937c006c0903d400967a657801125027ac0122ce959000301807900058084584d000060802408000fbbad9f8807e,
  0x342b0001e15110c0054085986d0000a48028080060d6424448024a7259c004a915b6000105cd3c0002a039dd4003008091510005dc805408017c90963248102080075701272082e209bd0c005c09c364000c192c6400b808000e308003a9039a2d000cb74134002608007f70969f880480800293010a18803c0800595032e10801808005810af6c080d608053b903675c8006840618001a8af0d4000a03354000327854ec0144080009d113bfc80be080146f0d05d8829c080866300106080a20e476c0012ba189800700800e57002e3880086936c8005808279a1000708802a0800fb55a93548024080164f01eabc812e08008054d27e081a408000ad89b5e8801808029f3001df8831208015f700e114817425ee54000a08003cb4ce678804e09bf640002237dd8000a0801b47013b9c800601d568004806178800321f0bbc000a2cd6c00020,
  0x106cd4009608d54f9000060804e7d1b9400680e4e2c007c080015108001a30105e500a208001253b8698803608108b3000a5c804408013872009b4802a080597500697080760800b93a26a2c801a080540d0010f0800a09cd2c0036065370001e082830d00078c8006067d58006808001b70146788010080169f00c588809608002e3080067f007e25032c608d940090086c5e7000214840e08009850026c881ec08004c10cebc08028090db0000e080a76f00038c8018105b5c00160803ae5013f08804e0800e2f03fec4804208025130201188038bacb0800100c5f58000c08007730070b0802008022f70727d0808aad378c001c081fbb300012c804401e254002402e1a4001c1081740030087f30700003c80a4030694000608005cf005528805804f1b801260979ec04c41671c4004c14484c00380804a450008bc800608006a3008930802a0873d1700010c803a0800d79043f08808c,
  0xcdaf400240800de70332ac804434990400ca20b2f000020807219000b74801c080037300e31c803208207d1000230800a156b34000e0800139063820801e0808927005f74802208002d700f12080361763dc0056080568d01905880ea0800a61d692a4803a0800f4f2e3380800e085268100002c80825c5ce0005492356800a408041e703d79080125fa62c0340080296f00527480c81d65840034080015101b7a4804a080008b01bd40801808007cd014e90804c08037f1018048805a0965d2b00000c804203d7400042d8e49c0072105ee800aa080122b116554814a05c11001300800b29085ef0802008008330036b0813e0800aed00250480040801fe10258cc8026080017501108080dc08000a3021f48805a0526d4002a0800e9b005c408032166dfc001208030fb0204b8816802235803c40800d1f31a8208006027b64003210f6d0001c0800c410067c8802c0801a87002b60800a,
  0x3072a800020b41940064080066500ebec804402380c00360380f8001008001b128507880023eb93c00100a851c003c1263cc00600805a29028584801a638a58001e0267dc00a8526e1400420802027001a0880d20801b9d001ef4803a08002510800337013bc100628f3cd40034440d0c0066075f4800cc09edf00072080006509492c805a4b8ce800420806283000ccc82c608011fb008b18817e080017b03152481920802a2f0022988074080045d424480800a08005b3008964805c053f5c002208020e3001830804e080661d0009e48002080069d003ef080240b420800280801e7100ccd88068027bf8000667163c001c0801c33014afc8006080b9a7001a88801e1e4cec001a080125301038881082b2248001e063a84001e07fd60003608016eb0493e481b0115b5c04da08001990229a0803c0821517000268808208318dd0000cc8048,
  0x1a238004abaf05c00100800359019be4809008011fb03b244804e086e5bb00007880480800a131991e8803008012b303559880300802cad00571880480800cfb01ccc880080fafe8000c0810777000b90803608fb7c0012af96c00030025b200030205b80002a1c30f4005208002394352b8814a08038cf0068f4806205dd9006580826111000480800e9870440070080006b02d7bc804a0802b31003170802e08001670bc124808c08ce9c001603c5100008080118d0323c080120801241000fac8096082c0f9000290805208001b704644c80081e667c0066080247d0117b080c00992a09000010800c0804223011038800a0802e37000804807805ad440042080139d2c12d08002d3784c002e93af50000c60bb980096832854000e0780b000880805539005280802008001cd080039703e2410034080591b0012d883b008000ad03fa78802e08001df00a4f485d608001a300df50800c,
  0x654084003c080002b07d0f4801a08380ed000070801e08145df0000ec802a0bc840000c2657f801960800337010c1480ec0800de500cfa4819e080023300ed6880600800529026d288040080017f1d6da8802a01be7c004a08cec001f8022490033008083ed000c7080902aac70004c08030230113888044425d70000a081686d000264803208000d308000e5012ab900701eac38000608008330186b4804e080594500141080542004480006080107b007b3c806608002d71e537080180216000032823334007e0802e57026a2080ca08005f3128f1c810e08006cd08577080200588b0001e080c0290073ac80760530b8005a0ab3e4004808009890144cc803808866c00360ea7a800640707a00018130890004a084d8df000254805a01f618012a0805c4d000744827e20918804600802d71006cd880e0082a5b30000688012080321700094c800c0800b2d16bde4806a,
  0x7af58000e08001151416d48054080008905393c809a08010510598b0804408000137fb0e8801e151fe400160800737029be0806c08608a50000788018a6e73800c6083fc401882a487c02ca730d08014eafdeec0008080134f0038cc805e08047870009c082668a8eac00101a9364009002d084000663bb98006217e31c000c08da94002e0c0b70000201fec4001271e7d8002a04363c000a0848f43000060804404a998001c080346d0400e080685a2630001205eeac003a084dc5d000048801838ea5800de18543c0024080253100ae2480e6080065300d3b88130542448027c1e3a20004a13246c003a0810645003a388030066cd800d4268b10001e0801297005ca480580802a97007404806813a08c002208aeff50000308018176d60005608013f9000b44802e5fd2b8004e,
  0x80016100ddb8822e39b7cc00681ab0040012102098000ac48dbc00c29371e00112092141d00002480064ce7b000320800c0704c81c803a080243d004248802a05cacc011408001e742104483b0080068300be7c801808000a30a17a4807e0802e1f00079080600801633292570801c08038d703e178803e0bc4940012080035503d5988042b237bc03a821c014005e0802ee70032e880180808dd3000468807409f81ed000010801c0962e8001e080614b027f6c80300853f5900003c801e08000c70ad7008032080028101ce1c808e027180001e080d711001d7c80240800b230f2a54816a09332800f008057af0013d8802a08006bb01bdfc8058084c3bb00003c80a20800e570042008012080d40f00747c800208000b503561880c40812c010017d0800c0309a8000c04a8e000f6080026b01830c8024025eb4021608000d30141c0803608131e30010bc8050323edc003c0f1abc003a,
  0x5e780005222563c003c71f214000c080bd6b001044804e08009350aacd080980a1f80018c0489c8023a1338a400a008001c908002a10519cd00020d27d000cc08565150001a880d00e3808000205ba44003c04f61c001c082228300008481220801d7d004480820808001fd34f2308056055b3400361f1ea8001cc15660000c021f780024080671f0054c0800c01b738000e082207b000934802841889c001a1e1978000abd4f5c000e0807f4b0009e8800a080540d016a34804e080285d038f888002027d7c00fa08072cb001b9080d801ab8000cc13705801ca206e4c02a6094e1cf0000288018204fe8001c080281f028c20802008167f90017e08036080254f025cf4800614928800a608027b900cfe480446f30d4002e0800c730a47a880121a2f740048099fb3d000024803c2bd9340062080250700756881c0,
  0x811ccb003324815e0800eef00e7208010026ac000148f70c800ac080356f02574080b00d4c200048080096b02d5508058080ca01000420821201e70c0006080264b04c69081960800e3b0014dc804408b3b4001eb07e00003408002ef194e98800e9d0d5c018a08356ad0001988086a11694001e083ae6d0000e08030081436f00014080760803f5f0030cc8024080021d09ca5c809e0369d0003a07cd9401e008b42bd00003c803c0a8174001408276e300062c803a05e368006004c12803480863b80092080258d005f1480e8658374005c05e6ac00280816e8300042c80087a0e84005a0a89b800420b91c40010080013700f9cc808c08214ff00023c80360803d330384d0803c098b28000acdff44000e080083f009728803c024a70003084d6900058080003d0800065257fa1023608268eb000574816c22ee04006808024cd00761c8006,
  0x8015c515a19880100812dcd000738801a080dd150022c48022088e85900012080ce023dac003c08006553f29ec80220856a1f000198802c0800773003ef08070027150002c080033b31a918800608003590b86dc80ae45b030003a0c0ffc0044080392301ef148040080035b076cbc80540800301006a7481100f6d4c003c0f99ac003608008590118a8802e08018df001e3c80300765b40032080017f016ac8805a1f58b4001e0283b8000c08001334b0c8080465fb11c006c2acffc002008006476c724480b80a0731f00000c801e7d44500198080007f080009726490104c41bf758000c08000e508003cb0132a1002e37c92c004a1842100004080ad5f00b868812208e49c0034080094900198c819e127f8000960803775000624806c47759400746ddb6400180801843025f7c80061a918800361c3024000601e8600052682284008c0800407058f848004,
  0x277834006607ee98006c0804445003c10804c080fe63000198800607025400da56225801c80838ef10005d88024087da0000a0849dab00027c801231d6880030035958005c36ca10002a2e1d7c004c080059508006170065f5000e5cad8800240800ddb6fcac08004080011508001f3032a4900180fc228002499f3c0006e08011e700b984870804670c00360b0eb8004010b6a80008080006d214f58807601b7bc001455243c000a0801db30153f0800c0859c2300007880b40801537000c30809e0800ffd06657480042d45fc00140800d3f14e8f480120809fa3001ea080522b8b7c0066022770003c08041bf01a7d880120faefc006608019db000f1880260244340064080a231000e04801e080008b03ab1880120810f07004ca4803e0803e81006e38802a211c0c006a1b1e30008009d81ad000010819c28246804b80802077004d488168,
  0x26fd8002e0805209001314813246bf78013ea4235c0056080059302e150800c160418001e5b520c000c17f294002a022f90003a5a0324025e08040a302d840816410550800126b587c000a05b5c0002a53d96c00ec6a273c003c0800de522676c808a7454f801da056c74001008005bf00aca4803608003051e9cd88020080d8230052e880280803d790009a8800808000a708000ad042179004e3cd8a4001801de6c001c080006d0255cc802008007b501ca2c805808014e71adda48062912a3000dc08053990016f8817c080033b1084c0c0d601dbd401b821007c002eb934a803d4c3d160006608019c70b0b4c802e08017230772088054a2ec10009c080040f004a5880487a36b8000208bc4250000448016080018d07a088805008001cd08006d900e8290006086e539000104804813f2d40052080028100a0988054118110000e,
  0x11a010001259725c01565040e001a22d71ac00ae03d4400204465ca800da0801bc51d951c804811083c022e3021e800f408005d5ac50908092089e45b00002c8004080002f08000472404a5402a0804ded0210f080800826f03000110800a01e2c4008a34168800300c7c38002013f858004606d074000e080243d002d40801c08049ab0014b880260983d21000014812a08004090164e8804213e3b4006e111968013e080df13000ea4802e08005ab07857080360800abd00165c80300564b400140531ec0244080025f076854824c08002950a28c4800c08008c300b2d4803e02b1c8002a0801b3b11f66c8024080c92f0002bc801e2efe5000ac08001850538988026080074b0ab194815408014450010a4804403bb240018be20340114c9595c019086672401440390cc00de0802ce303a320801e021f3c0014080575f0071ec8012,
  0x7fd898012202bebc00fa080075700960080300801f0d0098a08002080003d1b56d48004080058f0066fc803c03ae0c002c0802e6f08e4d480781ac2fc002ac40180002a95ca44000a0800c5b28c66880200802a55004b38804e0802b3104594c801e15ce00010697260c00183adafc001a08f1049000010800a080012508001b10181bd006802fd2c000c0232e400a863f2b4003408000b308000c504c375005a08024d700e628806e0802d1d03d57c807608047c300342086720800035099bf4800c080fd6d000ce48002713320001e049e1400280800b65001404802a9835800038080032908004a9005e11000c043d48001e08020e70048f4807e0484c000fa08e0d400480428c400c00836a5d000804802442042c00aa21aee0000c08089c3001f188076084577b0000848002221f780016081561f000264801a084139f000298809a66279c00a80805c870008ac8002,
  0x3f3634000a08002411168f88026080763f00bb0480480800a8b005cec8036080993d000e9080180801e0102aa0080480800ae50060b080d29ab4cc00b2080040f5cddc881b60801b25000b7c80fc100008b0ec454809c0bbac4000e180000b228590c0160d3704001808011d10019d4801a75e6e000ae03c73c003c098e33500001c800608000a3049540800a3b1aec000e080189b006af0809a080051515198c8038080188f004cfc800c6d4bc4008e18f4f801a66c8c3c01d41db694033617ddb80024189110007c0599280014029c900028080035f63f660801a09e7dc00b808002690a884c807225ae08000ec40cb4011e0c054000960800463004e9c802408105cd0000fc801a0801b470938c8806443e81000ae0800bb90162e480061975f80048085ca190001f88080080064114c468801e08011c500b7d480b20ff28802cc0800db711d26081b4,
  0x80055d15e420801803cbf0001c08001c900ddb88002080332f000b44803404ce6c002c023494007c3ce7b40032080107900dbe8802a0800a1f0019c481869e8b98007810e5f8004280122c000c080ae8f0087448124a9a5bc00121722c00006080f6df0001d4802c080096b3fe2848010098f6ef00000c808608202210004f0800a080f06b00054c8032080011b0729c8810c082306b0010e080d40b75c8016608009ad0021848282080f04f000be880020804db300154480be08004190461588030048f480030873318001e044c6400200858c3d00025c802e080448301ca10803c831df8001408024df002630804c0a1238009078ea18004a0800a8113724c8012080032b09c6808138078670002a02b75400060800b1106c4308058091b0000b62c2aa4003a0800cc72a4260837208012410017ac8090560a24001a08006b9006f68807208043330010c4803c,
  0x804fd90030c08036080028d00c72c803808060650082b483660c64a800360800c89005534843808002b30174d48042082a691000d48801c26e680001e04d604001a337af000040803e63003ca880360b988c006008001a30caa7c8038c1a194000608004cd0316a08034025098003c080002908000b3419281000209e35c006a080004f67e918803c0803dab0307508048080a4d1000420807e0808edb0002c480240866f5f000054802c08031c700cfd4801633a24800900800bfb008298802608034c9002f2c801208002590fe5d8800c025f10001e0807b1700182c8118022d7c00300800281226dac801208001e7383dc0802a05823c0050080007f080010d025635009405459401fa080015d052cf0804008001bb076e90800e083565f0001b4801c0800829014dfc805405d5c4001403d184001c08035e700b4e4804208004e100639084b6082662d000ad4815004bc6c011c08006bb0225f4801c208d94001a,
  0x11ab18007e02f72c00043d46c4000c0800f29007c7480480802f0500141c803e27a630004008009a9026fd0800e024d1c003a07f9e000120803f0b0005c4801e995d00003e01a7ac00280800f431399bc8012022530004a207cdc000aa62fd8002408000b5023ee08038038930005e080071f0138848090052e9c000c08083cb000dec8008a0bb74002808001670b78c480482b07f4029c08005e704e2fc84b00c69a210000048150080326b00227c8010166ddc001208008050c8d90802a069c54001a0804423003b38803a540b3400560b440fb000008804c0b0a9000780802395002b2080140800b51042dd8803c08006472415808016c8c4b4004e15079800320516bc000c080152500b25480460803a670134d0801e7099440056089ca9100003882080800199080035b00a30900660801a6b00470480328a65d8001808147e3000368804c,
  0x8015c100511c808260dbc000f00806811001020800e0800c3100bb548250738c84004e0d6cc800120286a4000c08083b900036c80801d315c00480802d4904eed4800c091307b00004c805a080b56900161080ee0800e9b00cd4480aa05bac0001c08a147f000078804408007ed03a900806681919c01543283a404fa08010850133e8801808027e3028828801e080055700477480b4d6ce94011ad22710001c080026506c378801a0d05a4007e0801069084238801c081fce700015080020804dc902cccc800408004bd0062dc800e080008308002570b71e9007c08063eb025d708026080405d01a02c8030859e74002e0800905330d68800e0800e4b12b65c80220314b8008a03c65400de0800773030a088020087d58b0000e880720240dc002202f1f0002a3310ec004e08030950426c0800c080263b036af881a0080007108000ef0c71790474080115f03b600830011d800004008006c501de808074,
  0x8002510c2124800608025b10126d880180f7a2800547614f00048080000d0800175668a01003ca5ba18008008001a302f258804208179290007dc805408001df06b91480340ad19c006e0800c8905f758801608005bf0030b4804e08137d50004b0807208330c10002f4801a080b9930001b880acb071e0005c06ce7803340501c0001a15aff400dc9ea084003c01babc006e080022d080051b007a81005e0892fb700006c803808004fd02e5a480660465e8001c0568b0002c0806fb5009fc88010a52aa80048080124107b798814c080017513555081de0800b57003d1480420802c350018f08084080071f007e1880bc0994f001fe01fafc000608016e5000da88030080739f017b5880580800359034008803608004d500f15c8018080474d02688c80920801163001ad8802208011ab0223d480240800805001f8c8102080017b028cc88002085d53b00028480060bbcd800780b187801920801c550008b48150,
  0x814e2d0018b4800208fc00003a53916c001808002773c71dc804e080035f07cec080c6080181d004b9c8006625c08007e080021d00b8ec8020080118133b0b480a608005935fe260873e71d8ac000608000fb0ab078800211c344000a02d0000050076a2000460817eaf0014dc80080816a81001474801008001fd00cd5c8026047b880012047a04003a0819b91001440800208003b3008534800a081eadb0008e880780802911000d988014090d30005409e4c8001e59d2a40006080132700a46080580ba4b0001a0809f05002a0480ba0941fcb000028800a047874001e080132d27a4e8801e0800257115314805c08a8d4b00004c801608005fb2459b88014cb2e50006c05088800b419c9f006d2080029300946c807e0866dd3000070801008034f1000e1080720800edb0046ec807ecc46b00018080327b006ba0801eccff84001e0807cf70064f880323a02c40028,
  0x80017b34ff08802a0802507000ffc802408000e908001150c4a650092025ac801120814129001c8c81c40bb42c019c080095f29153481ec0800293017d6c803808007bb001e8c80360800de50ad870809008742ff000070802208093b5001a348012080279500bfb880080803983002768800c0451a0002808006a103aa70812208006c5006554809408002e3080063d0066cd003e2eaf18008e03a5240080081833b001e148046080010fac29c080c601f1340002735230002a982b0400420807e7100042880180bdc98000a080038b0b9d6c8030080521501901480442c8bbc069608004930e9000812a0800c6d0025d4801a09c6615000008805216989c000c080bf5f000a2c801aa933d8008e05abf400120800293015408800224be54003c0807d7700026c805a080187d09cba8801e06683c005a0800469075508803a165fb4006001f32c000608020c50263b88020055b0801320a215400a0,
  0x2e08f4003c544f24003abc095800540803631064620806e450364000a6448b0002626fb64001e0817f09000148800c768f70005441e318004807fc8800181005c80004080051b029fa0809c84a638004a341c74002a080159b0044c0814406ee2800cc08002e346192080f45bf69801560804a6b00543c8006080a3fd000f00805a0d6ca4002608040a90008008060057f40003c09ff9800309a80380076039fe402d8a6f91c0072081dd6b00018881980806d8004008121d50002e88012950dfc000c080ab4d00926480b4081435d00242481ee080a0df006cb881560803f3b002b84803004c3ac00400800191c4ab5c8026134a20004008032c9080b20806207930c00ac080b22d00338480440800acfc6e44c8174080235300823480586b5bcc004208000e3080014b0264610060026ee0000608319030000b48096,
  0x80016f08001b10c65b9001a08005935c6da4803c1684c4000a4d0508002c2055b0008a08000fb070e8c803a1db488000c0803b11000bd0803c080048b015558802408001330d6f50800208012bf03a124800a0800095080023b03694900300418f801c40800fad04c4f0824408015910036d8830244839c0154143a0c00c6135a50009c0f4728000e1396540036080089f001cf0804e09f1de3000014801e0d8e78010c0c60000018142950003208013690015ac80160800c61133740800e080364f05b0fc80060af3387000008800408168bb000270803808036e90027e0801c08003df005628809608c1d4b00009c8050091327f000044800a3565c800300807bef0008e88048080167500c7c88288080006108000c748ac39022819cf6803800514b8001808003c700c9c8801e0800f670029e48012080d469007eb8802a0818ebd00011c8030080f835001a2c803a080451100048080060800eb100348c805008006fb050cb48030,
  0x5bb9a4000a12adb80086a5b29c002e08078d300555080c60800e09008874800e082602d00008880c40831d77000240823419c63800203fbfa800060809e330001f4804e0ccdf000f60800af17fab4c84380ed01402041872ac003ab5e3180054080366d0701d0800c080368f019bd8800e0801ad5003b0c801808c5cc0096080180703ed20806a0814741000894805c0808c5d01106c8004b754fc006e0803c3501eb50801c0387a8000c023520003003c840003816cdb0000c08019450db998801e087c919000104803a4c1298007e0800a6704583480920800d8508d6088046080223110b0e4805408051350010ec848e08006d9003fe882dc98426001aa080327b00098c80040cc954001a396b9000600801537001550804c418728006c0829e8b0007e080180800d4f075330801e0809c0100c39c800808024dd01075c801208026c9004780803c0a70780010,
  0x82494d0001b48018083a37f0005d4800c08822eb00004c80060800047100f408004085972f00028880860ddd8c04f608000490330c082ca080382106825c800808006df01cc64804e02bd800052031164003c025044000c01f0440002080019900ad08803ca589b00006d1e124002234a88000080be79000a0085be8f00009080240803cbf03d0c880ba20000079522e48050110ce4001e2d30c8008ac80f24009609c01870000088006331e4c000c0801afb0f116c800408359e300005480180800e1d05840480480e6eec005a082de7100043880ae03b5d4003c08577990000fc80f817b2c401de064ed804bc1602c0014c4fba48006035b3580030080119b000f98803608034bb0008bc801c7b8ff4002a08018b30700b0802a0802e1f00066c8042b012880002060ee4003a0a884000141e9358000408003970cea308092,
  0x80026b08002d702040d003806f554008e080072703ea7880300800ffd048288803008234cd000b58806010000350800083188e39008c65e2e0001e080260b003bbc81bc1ddc6402b609b580003e11c774007c08003ad083c1c81380801091003cb4800e0811167000380802808208e50005d0803c1dd7f8008a6da0dc003008001c9008a84803c16b3cc00140965e8700001480460e6988000208051a7016e44800a08000fb172200801e080566b00a8cc8062c11b00003a08072cd00d71c80024c0c48005e08004eb0a980c800808046c70003dc805835da2c01ec0800f1706a1f4811a087900000804357000c6080093570fef480460805beb00034881860800c6108370c80f20b0da2d000008806c08005170093d0815407eb5801b2080034701432c802e080020b1424b8800c0801fff003990805008002ef006970803c7a64c80010602da800140812e6b0000d0809c03e078004602b7f4002c,
  0x16b8340024032e2c002401bf2400780802a83096c248146345530041208029d5004e54804208045e30033a88038134218001c080364f056820801a16499c003c080109d01a8b48060021c04004c083dbf700047480480810d21002b14803c10e4140048085f24300006c80a83a00ec002408277c10004bc8024129ffc003008002c502313c806601b8e8002c080011501276080d82a6f10000a13773c002c0b77c400480235dc00840804453000f1c802e080060d00a170800c03a548001233ff3c001a70c160006c08002bd029e1880e408002810385408478197310002c0800a973cdc588010080002f080009d11f659007e08004250043448066080103923dbd0806c08009ad00e8f8801e523974000201d07800060801c73016ce48016080188500294080440f5048001e0808a49000c6481d8080d3fd0001a480f208075e50008a8804e08016cf00fdfc8004,
  0x80094d389370802a080201d029b14802a080207d03e628815008003f157a87886189e9b9801382cb7e800060313a4001e0801231049920806847a23000100f84900074022d4800181c0e980066080402b000eec800c080006d0ed8e4803408226df000bdc800e0817891000110801625c86c000e08009a90093b880c60805e6900a28c80240800137026c4480340800a9900a974804a845d08000608011f50034e48012080f48b00015880727e90bc004c084951d00014480380846beb00049480180808411003af48054087a2f700016c813e080cec90024b880040800aed0046e080720f881401580802cb30015bc802e080370018c0f27480008026168001c0800053080009705ae11000808003fbd2fd40805428fd7800121167dc001c04b18c001e080f0430030008084049728003e8902f400848a3bfc029a08001610196408030080109155742080de080038f08fffc8034,
  0x8007ed843868801e080092b281b3c80060807825000320801c0818e03000108807e08050ed01fe6c807403d9b4022008a8cb500005481a03a819400c00800727007b4c80a00801ddb00ddc48164080f70f00169c8258174c3401da865b9800104eb6e8000e1ead24001c02925c0012080013308005ad00cb41005c081258d0001188022080142100188480060baf180012080bde3000e7c801a15dd60001c0801d5d00256880a808005655aa84880121b97ec0024080059503656480620ebc28006a07b5dc00740a334c01c60ffae0007a040984001c0656c40092080015d00c65081f80dc160023e0a26b401a608034c90033088060080076d00269880c0080059500c908800a07e2c400f2085cad70000e0800a0801faf069414802c080125f03d01c80223e145000082321200022080273700159c809201cf4800b826e428008c9f73900010,
  0x4000003a58fe480ce2756a8002404bdc001fc0801b83002028800e0801d1b0012448046025920001a08023c90027a4808e080006b080020b095b51017c08008bd012d18832297a8d400120800029080008b0761110032080094300571c8084080a7230004ac803a0800e4b514d708012073bfc00200800833172d5c806608004cf005ea0803408001d30135a8822a08037f302902480dea25eb8019e6338bc009a09f3def0000188018673848001a08000e50130648028115e8400bac45cf000240800755024798800865ab68007211cd4c000c0802d65022fcc8046080189b000db080240825e9b00061880c604ee4c001a08000470bcd388058059a78010a2a71cc00a206022001480e307000cc083d18036c08008330590a0800e82d46400700803fe900291c808a08281990006f0801e0801cf316737c800263c010000a0800119080011b013885002626b670002e081e9770003b48056,
  0x802abb00f55480c40823afd0000fc803e08000df080013d081dd1001c08001a5390b58801a7c1f540088080023b00ac4480180ab9a6300000c801825de5c00a2080004711a9908012463d1c001e348990002a08013ed12348c8032080386500057880360816223000f5c8468080160f074924804e07f6c00082020f94000e0801b37028a60803a0803e630043d4801208c5b69000078801208002f91e46a4800c080025703762c80660800e710e4180801a080b16500866c800c0800e3b0158248052084eaa5000270802070165000581265a0000c08016f7064b48822a0803c65001a3c81900801ae301446c803e08005db00ce1880460b106c0086139a00004e080abc500148481960801e4f003198807e14448c00bc0800d2d105f8c8010,
]

theorem S0 : RSFrame.seg 52999957000000 52999957997102 0x410400000110500114000114100000414410014410104104041040110015050015514011555414455545515555510554510515555544555551454555555555451554551454555555555555545455555515555451555455551551454555555451555555555551555555555555555555515555555555555555555555555455555555555555555555555551555555555555555455555555555555455555551455555551515555555555555555555555555555555555555555455555555555455455515555555555555555555555555555555555455555551555555155551555555551555555555555551555555555555555455555555555555455555555555555555455555515455515555555555555555455555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999956991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52999957000000 52999958000000 52999957997102 0x410400000110500114000114100000414410014410104104041040110015050015514011555414455545515555510554510515555544555551454555555555451554551454555555555555545455555515555451555455551551454555555451555555555551555555555555555555515555555555555555555555555455555555555555555555555551555555555555555455555555555555455555551455555551515555555555555555555555555555555555555555455555555555455455515555555555555555555555555555555555455555551555555155551555555551555555555555551555555555555555455555555555555455555555555555555455555515455515555555555555555455555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999957 * 1000000 ≤ n → n < 52999958 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999957000000 52999956991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999957 <= b) (hhi : b < 52999958) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999957 52999958 RSData.cov b hb hlo hhi
