-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065137
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:42.517908+00:00
-- url     : https://prove2.me/submissions/a630a4d6-9f5f-4512-af8a-8162660c795d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065137. Every even n in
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
  0x379a9800d6080051101077c806012f51c00060dfb60006808f6bef00001083840800e8f008308809c17999002762d9a9c0192080fb2f00178080f62d709c00280800f7f0031a4800e08005110170788034080621d004440804a08bb3400062a326000d6081014b0000fc809c08001b703180c800e0800c5f0088a08052280000369f244802a08005935e18f8803c0800d8b003e10802408020b10018188084080013708001e7040561000c080424303c04880d22e2c9c0024081183d003dd481760c7bd00424080018d05263881fa0815d130004cc814a58cca000c4080ca4b004c98803224fd0c00c4028bcc000c080c4c9009f3c800208000a3054430805e35ba64002c08129b5000224800c4f9c0400120800ef9007340800c080382100bcf8801c0213f0001a02e8440004042dbc005a080016f684a80802008005cb0098c0800aa03bb400064e6f60006c22345815e8,
  0x31239000500975b9b00001081ae0808eab0009fc852208040b70003f0803e091a8c009008018370f315480a808513c003a080004908000a7038131005a02565c000e1fbdc0006036628000dc08217f1000078801e07533c006c0807ca3004314802011c45c000c0322640010086de35000054800e080152b0250608048046f10003a3690e4003008002bd00f99c803e1522c0001e080972b0001e4803a0804f3f011df0805c08003f51a56188030019ac800180832c0500009880c4080009704fec0811632c9bc02b208004270197b081f60b39ac034a08003596b6fb08052254a8400eaa57038003206332c00049f12cc002608016f70101808076080183500e67c801e080050b080079d003bb90038106ec8001e44147c004e19481000120820f6b00071c801c080018513268480020800e35008cf080160800167022c5c807808065710073ec80263908780018,
  0x800f59052bd4804682e15001ee0807c49001514814a080078b024f80801c9dd9e8005608013070042c4807c08000bf0800139124aad007e0801b4f09e5c8800208079010076fc804619c4b800a2080043f076b6c80240bcb5c000e55b470007614f49c00180804bf101440c803604b1f8007a2af97c001c06c18c009c1ff9d401520801ad500ab208190080038f0081c08044468db8008408017d5005030802e20514c0068c112dc001257f3a00078080100f06d1f081540800e9b49eaf88110abfcc8022e081fe3b00017c80162fb1a000200802a6d0063a0804008006414da66080721da3cc0012047388003208e9383000014812c74f32400040809cfd0032ac800608039e5007c38801e0d148400140800d55002a9480180802d430859cc8018a3dddc00a21225000016084da9b000054813803fabc000e037b5800060800b230035148046,
  0x80267b033f5c80a087e25c00140818e870005bc8070c5424c008c0840e01000304806008507d70000dc8016081e4db000210801a082ae3900013c80460802735002f1080022cf7a40034080177b0017f4801203a200011008277eb000160802a15ccac007208053f300a468809008021e9000e4880d00802309001d88814c055630033a0c1ddc001408433070000948004072aa40038055c840024083e939000134800a254fa001580801541000a9081f00efcd000120abb64003c081861f0007a480300839cb90000b4801e68a1c80008080c91f000128803c09bd13900001080460801b9d00c57c80242dc0b4006e8992a000f6043904001e080072700345881b097f1c801666ad7cc02ba49a1c8000c080020bada200801c042288003c08001b111c730800608000350ac7648030027e4c00505bdb1c001cad67cc0086080015b00c1008042,
  0xc2b5d800ea084d137000084801808183f500084c802a054900001806b5b000240edc1800069c0c0c00020207f8003c35c600004c09f0921000018802c080a63d003730801202e054003a08225310002b8801a01a2f40028080421f00ed3c80c606e718005611a85404b4040674023c080529300a7fc82b6c7c5f00020080247f053cf0800a896dcc00023c9e78007808002ef1df4c8800c031090001008016390044708032080139f015c5c8082244cf8001808003df0277f88014050290001c080061102a318802a08006a3067bcc805406a0740020080d51f000244802a02948800880836b650004f8800c01cd4000a4080114717eda883580c47e80050080a0570005c8817e083f5db0000cc800807527400220dfb180012080d5df00249c8066037188006201edb40010080151102568c834e03b1180026,
  0x17fd40000a11385c00260662e00066080dc93000c9480300b3864006a40faa002a2080570100acdc818cae940400ba08002ef008a7082ee08001e7834f14800a08013bb2f03a080961c2ec400086a6964000a0804d5101fbf08036080035f011964804808003590143dc805008024d7002734804c41346c003c1b81cc006c0958b9300002480c002b6ec003009ec340056081a0fb000440804c2162b8000208022f7001da48030529b94003608030a90007d8807c304aa0003c0804541000cd88024ca2d20001e08009899d7e74801a01b35000fa0801a2d0059c4800e0d316000ae9d229c002225e30000c6080052f1ed7dc802c089015b00001c80640805aa300200480f6080004f0f55c8821c0b60d0012203f55c001e0815001000b90802a023eb400125ac5a800ccc2dca002520804c5700fbec815002608c0082,
  0x8006fd002fc4800608098b100300080500fc320004c0801db70721c880021883ec002e08076b7016cc881aa080285b0042b48024081e575000a1482b408005fb07f604808a0802051003250800cc8a628005829a888000c080549d0003f0801208004691086b4805408018130d55dc80a801995c000608002570879788038040a18002e0c8dfc009808023e3006f5c80a20800f0b0016d88024080050b23ec408022023ea4006002db04005c085481d0000ac8048080082320162c808a08047510026e0803008012231fea00807c08048cd000798819a08032cf00052c80400804369001404805a07ffe004080801567002850801801dbe0029a1ccdac0026080550d00506080ea0800a6307264c802a083300b000328800408058b5025770805008024f70064708004080037701f488809806a3e800220c7c14000e037058001239c77c000439575400c60800be11298408074030668000c,
  0xc6f0c008c0e66a401b00800ad904ad3480e4083e49100008c808e08c5e5700001881ac280000585112080e46fd32802fe05f694004a0805189001148805288458c0012061e00000e08260b9000184801608e4e770000488042080083f01584c80620800aedb842908006030344001c24b304006e0807f4b000bf08016080003b0800209057ce500327705c001c008000673dc74080b006a4e003c087a7e00004080018d080040f026119001a0f52b4001855703c0010080057700342c80202119ac002204e2100042080032b00f30c80320801837002cd8807008007d300c43880126c698400ae08007c9932c88833213337c00341b81fc007e08039bf00dd40803208007c30c88ac803402163c000866e98c00460750a8003c080009d08002ab0196e1009608079250012fc80e0080109300841481141a3eac008a1652f800f40c0f9001e2123bfc0040,
  0x80017f080058f015141001e081b96500090482709c594401ce0391e80084054b800016042d8c00900800761038094802a0800fd10481208018083e83900045080140805b0f0004b8803a0e70fc00c0458ff4003201a8f0000a08002ef0054fc800e080017b235400804c09bbf800247540e000300800db70087c080502b862000341bfeb801b2080075501264481f211dbf0006a0800647007674803c4169f400182eb14401020345300012510cb40072bc50f8000c08017f3004b30802c04b8c8002208006d30023ac803205cf90035a08012af009e5c803c080006b082b2c80f408001cd95ada480360b985000240476b80026167dd400a0039984001a08000c508001911cb149000c080ac93000190800c08062090020988034080008908000ad083251003c080022300cac8800608bf6e700003c80861c5320007608006b9017a9c80120800b23003390801e,
  0x3186c003001cdc400602e3bfc001a0806593005c80801e28af8c001cc3126c002a597d38023a0411cc0014aec4dc000c08046790016cc800a08001071acf1080380486800022080772d00084c805c5a6a0c00e41022a4004c0800223671154807a850cf000ac0808bf7004c0883f20bec53900000480481af30c003c01d0cc00420800cc70014c8801c080004f08000f1060391000e881a6400c608006530301d880d22807bc00282f405400f2081b7af00059081d413f6780004080051100a8008036afcb6c001e0808c7b007428802a26997c005a0830fa10004b0804e0807d09001b3c80180801237409efc802a080100300db908018080062f005d008006095bf9f000024800e04d9c8004008051490177d8801208001cf01d2a48030080215b005e1480961cc428004808000290800119092389026c08000c701f7c0812408093d70042a8800213ff94005a,
  0x7bac5400de08bd68005a080057711980c801008151a900099c80180802fc3000e1c80300293940026080008301ea78803a024744006809901c012c08002e708002f901af8d00de08005570213208022094514700000c800608175db000210801e080018d0593ac80f0095d19900000c83aa0805fe3000260802e080511100162c80b00d010c000a08003a9003f3080545e9c98003c1c07700072066984004e03ac50000e08357d90000a4805e1b7098002009bf78001c027c6000b603f0ac02ca07c5e00004086d7410000a8801402cb1000400bd6900002081995500046480406379a4002408013bb0017c4801e080002b0d6698800608010910079a4802a029f8800b00801efd00254884c6040bb401d60a6310004808018550066e0800608020110133b48022090690001e0351cc005a08167ad000360802a361d9400803d003c001c,
  0x81d4ef0002ac80c612dd1000148d48e8001c021e70000608011ab00c39c805001a99c003c080052700ec74800a0ba91800183237d80018080003504cd58803808012730010e88046080150b0a8e64807e024000016202564402120800c83015188815a0806ae10076bc80d208004198f57408024080006b080052f058549005008009fd00b6a88046782184000c1c1964011625203800340a4d60005003d000001c08228b9000258806e0803e1d0226b4803408139670015e480140804bd9001a448016179a90002c0299f80024441370000408078ad002fb8802c08002ef011e10819812520002fa080634300f50c8058090d4400123a04e8004808000ad08d2e8800c01a2b0006c0840ee900025880a2080186706b75480620802abb00f9108016080555100192c8048080004f08001a30b8c15000604f4e8007808000890430f8801e185cf4002607d5d00126,
  0x8f8e000a80801597116fd08050080074f006d7080c402089800427e68dc0012081941b0003008024093d0690000188044084d30002e080247d000b1c824656bc3803f208001c909766c800c091aee100001c8006097ac0004609c77dd00000c8018080092b0023f4802608874800a80800aab15c80880609189c801443ea16000a2080e8ed002e0480ae03b50000220eff34002408018710024b48054080014b0fe88c80740ebb14004e080016f0143d8801637f41c000607fcb00054ae30480018351be8004208207e90002dc80902637e400e004a6e400de12ef68026a0810b95000d94808408020fb00126483480801105001e4481620812d5500033880280ed708000c091c80001208dec400d471e9f4003a0800779003540802ab8232400300810ed9004a0480860807835003080801608026ad0206c480420800623010770802a,
  0x8029ed005c58807a08020c300a72c803a06a3b000c8080357d010b8080ee106f5c02f4033f84002c0825cf700007c80340801d3909881480081699cc002e0800a570067b0803007ef30003c07f398009c080010d00d38081040821cd300009881aa0e24cc001208002810a270080dc04b8b8001a302fe4000408001cd080064d01380d0066035c4000367017e4004a59ce400042297c740066040510021c080015100d318828e08000c53c26b481e008020ed0c59b480222dab480024076dd0000608004ff01557c800c0817d1100084c800c080015b08001d307fa65006c1b5844002a0801e01000a6880560526840034020acc008c08078d300043c81420804db100a15880147df9f000281fd94000120803cd10150e4801e7ac460001a080844700dedc80169e070000020270a4002a0800aed004b088030200078005a0802fcf0139b4803a,
  0x8000f1032a908374082892d00014882be030d5400ea0800c6d0a590880580800b9900a6388006081acb700008480360800c2500327080060418bc00860a284d5000008808e42ee2c0078165a5c00060800025092f40802c080092f0131988030298f480066082cea30000ec805458c2dc0010081191b0038dc802408001071c785c800e127fd00058da7ba0001203fad400840806fa3013ddc829a080786100540081a008001190aed4082ec0801997037ab88050080fe410005188060082d8e90000688022204654000204b4c000102077e00102091a9400aa442eb80054080031d19b32080829322bc00020800f7f002848804e0805c7d00568480120b0e28002203b7b400060800053145a288066047b8c0030080006b08001d3038c35007808004c129c034800e09171210000108006080681700116c800c2b60dc009408066b9003bc480320800f31008020810e9f3a940046,
  0x2d57c001e08003730059d08044080021d060dd8803408023a70e040081d40800b15049818808c08002ab005b4080d008098bf0002a0817c08008f97a3c3880240800665025d2080400800e17029e208006044de4000608001a5064cf880020800aed00ad9c807e55356800520800305009c54804aa49270009608007d3004544805808195170004a4801a0800de5001580801016b7e0003208004c10ff004801202567800763dd4fc001816fefc044c08002811e2b4c83600726ec002a083ae6d000190804e081745f0005fc806408004690d66a480065549a0004a88b58c003408044fb0017ac800834eb9c00400800a1f030f3c803008e2d8900003c8026312cf800280802ee7000b28800e39229c0058080166f148764800e0d9cf0001c084214b0005888014353510001608743cb000024803608001b1180228801e07b54c00020800d4f019118811808393e3000618811024599800ac,
  0x6ced00014124aa8001e08010f100a3fc803a373de80018082396b0011888002080538f00164c807c08093010038dc800e0b92f0003a08002ab39eff480680803dc902873c80040806a2b00270c808c081034f000efc8046080010708004ff010921007eab26dc006c46e234007a0801fe100ed388024080003d1137d080120811a4d0003c4800c8670a400703c50c40098080af7500021481b401ce6c00da283cd801b4080675b000240815e0849355000304836608002c502fe4881da040364000c080127300e344803c05909c0004858f0c00180293dc001e0800833215a008060217d400012243bf400080800dd3004de4801608001330e9fa080de2a516c0024102a5c00aa080095f00566880729199640024950f9c0012080009508001cf02bb59000617d1f40042cbd6f800703973c8003c0800517137610833246cb5c010e08002f9b84c508052,
  0x80085f001b6c803c08006071a6364800e0800611048fb880360fcbcc005208037d5000ac8805408002d7013350802601f334004c0839a15000234807a025648003408a6d2300003080121662b40062029708000a0805cc30009548042080082101ac10800e1087fc00420810ff7000170806a080052f04f86c80f20800e091bfe7880a80800ac109f9e880580fbe980408020328025a0933e1700001c80060331b8006608004c7029e3c8004080371b032e14806208008a51048f0809c08005c90150c8805e0800f4d000eac80120803c5300ab1880800800e57073928806001b838006a080195b0d6fec804e080187f0669a880140804fbb000ec08042083b59d000434805e080009703be80806e08015c124db7480280a401f100000c801e1727e80006081d699000a7480120800d69001d2880080800e5d07c2b880540800a6f007b5080280a0020049a398dc403827159f80012080035b00d28480240802fdb0035dc8006,
  0xb1de940006082574d000f8080100800e2100d3e080362ce08c006043092c000ea37ba8003605dcf40022080059900856881200801039178ba8808c080006108003d109a15101980803847000ce0800a084fa030001ec803608007130232e08030029400003c08082450022388008080035900a6e8802a080004f08001df0fc47d014e08002f503e2c880bc0c17b00060080443b00043080d2080383300239c80460808249009d2083200801b25000c20809608002f508007c30057d500ae0246380012080021d0a0654802a09ef6000460800c0b0030cc801e0800b6547ed58804808000e50390d8803801a51800520e3d0c001e0807e350001f8802a0800fa300449480300387cc0006216348008408934ff0000f0806808064850234e08216029dac006608784d900002882160800dff11afc48378207764002e04c5f0000c080017f022038801203ae5400780801a6b13431c801ea50738002408024f70022808042,
  0x7d3dc004208002ab08e1708008080012500e02080160800de706129c80081e559c002e18d09800260925fc00a608006d300279080180819a3f0024c08012d3f89c000e08004ff080074f004a01006c08012792fbb9883b40802d1d00064080c60800905074ca48010080ca9d00771c80120800f5b067530839e515b04028e0801073006808800c17f08000045ce0c8000c08009fd009ba080180801f3901ecf0801235d9cc004e080269b002fd08050082e4e7000370803408000c702ce6880247ce4e000020804ac300292c804808001a5210f8c801e080010f16885080647ee958000c8237d0006c0800fad005b9880740802b3f0ac2d0802e1c89cc03a8080062300c60c80684e225400d80803517005a14842408047bf01172481580cd87c007807d9fc000a082feaf0005b8801801fc68005c372ee0003a289194001a048568000a08113ef000c84800e080078d598808801e,
  0x8073c9002010802c055a6800c60825e5f0001f48040383a84002c024cf400360807b17000ab880e20802ccf000a44800e0802fdb0a57e8800a08009770018cc80240b235c0032020168002a080507100db4c800a08000590a1b80c03c03a098001408001a30ba9a0804e0801a050120dc8006749d58004c08002f94afa6080020795bc000a0265f8005081a34800d20231ec0024288b5c000a080031d948b2880206e0de8008e03675c001208909d700007880140206c00016d6f35c00120890d0007208795f100002481521e75c8017e0254ac05f65c8780009a080483d002d84800e01afb00016080aa57000744800e080013d062b18803a118e5400440bda4c013608002f51c188080120815e3b002334802453315400240801ca30019148050030494002ac14ab8000a01eb1c000c08056b1015264803c,
  0xe7f100016080150b0315fc802608015170adb5880240805e450097f080107dbcb0003601f134015e08028510de3f8801603708c006e08002691dc4a080960816dc008e080418003808004a30def988006b3ed4400180297040016080001d080010d25da01003008001cd0800481008be102d20807e2f00fcbc8120080024b041c8c834217b1080028089fb510000d8809c3e15d0007e0dfe3c001e2db6e8001408029690006d080580bb4a00048299c70005408000a73c235880f0029cb8000e04e58c00660801f7b022de080640800c0b00139880067ec00c002003f53c0024080276b04331c800a08003d124597080540808dcb003e8880440800be1016d00803401f8a80002297734000a29898000080412f000f61eb51c00880a182c003208310a50009d0804608654310000cc8030049614002a0800d2d052d108440081c87100049083d0,
  0x205c580088080281f0009d880361800011acda54805ac13a88000870b518001208008e90126ec821408114c500089480260806607010f90801608002f91f716c80f20801b230b86c080ea0802e33001b4c82e64a6be000dad75e140052080059f3c29b88036053fdc002608487730002f080282d894000140802a6d006fe8806a089d67b000024813a03c07000340255480008086068006408066b50029708098080016108002d70785e100820e562c00aa0807a0f011e288078080496d00e0a8805409ed7000044755d800247012e0005c0801e1301f6a88034080109113b48083500800377040e208250080017b0636c0801a1dc8640046080019115f780805415c618001a082e4b3000164801e08017a5000f68802208005d5002d6c8102080c2bd0079e08078080042d0040b08008168c2000164d1e94006c08028c100216c807a0807bf10085e880ac08008cb154b30802609089b9000014802a,
  0x804045048464800615df10001608048cd00b064803e0803cc70010e8805a3e8ea4007609a7cfd00001880483604f8005440f350007808001f307b1e080600800be9033c608360051f600068080040f011ed08006080f8590025dc806a1985d001040805a0d01d5e882d07a5e5801200d4e880060019fa8000a081534300059480420805eb7001c50802c135ce8002808211f7000558803c08074fb000930803e08019fd02aea480281000025198bc48032072ce0008208001b747c1248032080092f2bff48800a02d8ac002008030bf0006948016080def10001c8813ea7a3cc0258033f9c0098080187d000db481a80819169000984807e0ba210001e0603b4000e0802ae3001808803479e870002c080cf65000188803008063c50006e8812a081bea700191480080802ba9041c2482640800517041a8c810e0803c1f043c10801cbc1bb8001e0802821009c3c800e36c940000c,
  0x8000a30356d08066080013701ea8c806cd16de40006d2f8a00074080e44900039880160709bc00ce0800fa1006af08016080022d080028d050fdd000c2952e402e20816183001c9881d608000a7080028301b275012a081222f0040c882cc08547ff00017080c60800035080033b16e66500120800b15116020803608142a9000724804635bc38004e18933c0026080156b05a140800c080025108003e501bc2900760ef2a40002094348010c30dc20000c4a1498000c080819d001170800e080738d01a86480340800b2924e58c802a02b398000805705800760806f3d0063b4803e0803bd1003520805210000610800097031d7d0042080490d0476e8842608bff8300003c802c0800b57008914801c10286400380d946c005e03ced0057610073400180800b930016ec8032392e30007e0801fe7014654801e0800aa90a9808800c0801bd100f860801e04e01c0012080028d5b2d40801e08013eb1be504800c08bf7c0048,
  0x100001d9ccd2c80aa08004a303450880cc02f5600154080039708004cf007189009e08014bd004c8480282310e4003c20087400422927d0007a080001d13121c82d00f63740228647af4001c08703c00120800265080051700873100062b18ec0032ba328000c415367800a4080118100d010807208002e313940c80f40d214400060800755002a18803c080007103996080020802735000e24804691b0900012124794001a08006bb91fb888018080269b02f5888054143ce000281a8b3000de080b9030001448054033fb400ce0800ed501f030877a081a8f9000094800c470194001c08005bf00377480720836193000048801211432400200cccdc0034568194003208016c3008ed880280fa0f8001a0a661c00c60807d3f0005a880780265d8000a10e78c00de0800607188b98801e081eaf70006cc800206fb480042080d77b0006ac800a,
  0x804bdf018680805208013eb006bf4802c080666101063c801e0cefd800220814e13000114803c08044bf00e8a480980800b5d1748848030080009505fb34801e08014a1001940803408007732875c8802408000b503615080ea080065b0044dc8026080864d002870800a0801bd90ba1748044080248500a654807806d4840432323b00017209461400080800409043c3c80960800655154660801e080cad9003524802a08001c904201080e4080504500099880b202457c00360800e0973ac888006081a70d0005dc8050080a0b700d3cc802208af26b00001882a60801391004854800608004c1023c70807e20dfcc0026080ae2b0011d880060801b7f09893c800a081439f000888801e022dac00540bcf9401e608006a1004e7882763455c400560825d6f000c40805a08165f70013dc80600ad58400f00828dd5000104807c3d1064001a083a2e9000140803c080510b009cb88018086aae700006880720438c400067ca488002e,
  0x99367f0000188002080122300c454802a053ba0002e02184c00060800233013248804a2134f4001008009351e194480c804aa34006a85a8e0005a080096b4750a480180803cbf00195c804e025aa0005c1a77b8006c080015d0256f080820809a7500926481a0080189d017cbc803651d660003a076d7c00b42f24ac04ce08051d30327a8812c08000892bc410804a080009d845b5480d20803aa9001e58801c0c4020006e25a9240042400300001e080e12900065c800468a9e40020097864001e1f60c0001e43d32c004c080027700657c800c080417b00075c80240801525008bbc8020080035500a0dc800c08006a3572a5c8006080038b0173d8807c080006d02f6d0800808085d3001d608078080029300b27080340801e0b0023b8802a0800511010dac801e0800611005f58820c080006b0e4620832e24380404560835857000828800c0801609000a8080540800b299644b8802c,
  0x90d188000604b024005c01bdb4000a08004bd05bc20802c080efc300012880cc08001672a3830827022cf70046c082533d000198800e66ddb40010080c4c006c096fc2500002480500801d35065f14813c0804d830002f4804a0b31b8000608002c50207ac8066080004303b5608022081ebc90003cc8018080008b08000b3339ffd0054080011b089a9c801e0800a9f1c21988048028f68001a08004c706fa54808e0ff648003e080eee10065bc80640723fc00ae05482803080e234800f608001f700b66c82e20805d19000358800c08001a302021080046223080030080277f0ab8b8809207b55400160e8f080020080017f00cf98803406d3b00008083befd0004c080fa08057d101437c807a43d068001208003b904cc2480423e96f000280a6020001808201d70007b08102080206902db7c8036080a17d0093c0801ecf8a24005a01c8f000ae09a4f4001e,
  0x8032ed008f5880da7f01ec024c08e0fb3000014807866cc2c0022080079d1343288024876db0004a0e72540022c33828000e08085a3010ae480e819cfec00060801319005a0080084843f00016080076151ed0c8002064840002808010c1003450802a0800b2d0239048108080d567001b24827008001010944f4808a277608012e08009255bce8c8012080159b000c08800408075d9004170801441d7b8001208000ef0800209061bbd00a6080088393d188801402f4b00034080028313648880a808007c900ab4880600800da300172880ae560a840002080082700791884800801f910024e8806608efcc005a081005d002b5880ba080538700242c80700801f1b0c0c6c80a201c4a000ae0800fb300450c801e08005b300e3e8802c08000fb0bb630803408012b5065328803251dd14001014a21c002a080060d03069080920b8cbdf00000480100804c570008dc809608004073318c080780c58b0006c,
  0x8083e900239c807c19e3540050080023b006ba4802401cc940072020aa000240811f0b0009c880060805461000adc81b0080045d01f81c81ec02ab54027a084717f0003608290080016f025fc081021f000c00480f551c00100804e9b01881c802a0819a270001f880120809af700daac800c8bb96c0032c15298005a04e69400600804be300cdf480041c15bc004408049ab00c3148058082735b0009cc80781c3f8c004858c1f400181c9e3c003008002e300879c8098081f6eb00025c8010080392903924c805a08004c7005eb0802008018d90019d0803a080bbc90010a48122668de80162080062b0225ac80581dec7400300801615005ab4812003309c0330093408300000c801208009350044408002082a9970002cc800a41b78800560847f9300008c80ae0964df5000020800408008db08230880a2083bdbf00012c80625d2a7000160803d190008ac802c02332c00fa,
  0x81397b000b20802a024ff400041c926c0078c6684c002c019bd403e831b174000c01e1a400c8041104001815128c00360800a6f1312b8825e593e8401c801b10c008e0801543002a008080048d0000480801fe100791080d808000b3014cc080240804c21000698800a0d022400060801cb7000bb88036080ee210001ec803026cc7c002408015830035dc802435cb44001e08004b1033840803608005176af9d4800e08005a7027b4880303ba7b800964f0f4c021a080150509efb881b808000bf0372c880460802b5500a59c8066080033502f0d0858e0801f5108036480020bfe30002208017a5006e3480389431d4001c0d6e24001e0812503001f9880089472580012081698700020c8036100003d2bb838803a08000e506cf84800c080049d0099b4802a08efe1f000018800e08028bd00064c80644114bc000c0803be10008ac8080d17d7c0024,
  0x80df2b000c3c816e08003b31989c08108087750026608038570244048526080044f00a6688032029554004808003fb2940748058080094d46be64800e01a548001808017c906a208800c15dc9000180fa2a00004080142f00b2f8802a0800827002a6c805c026e540016080187d01aee0801e08149db001fd48036042b28001a511da4002408008590439cc8016080010f0336908002080016704b454802e081a75b0002d0800810b820009a08006a388f1f48032080187f008e2881840ad34001409a40c0000408002f500ca6880440800dcd003850800a0809a0f002e14805a0800c0b1239d88006080002f0800035c08815009c0ce4fc006808003f500397c80fcb5f57c021008020a100127c80a60801d710076b081500800191037f508194061c28001e05713c002208016c3069138801e08027b901086c8014043a8400161ff518005007f2380004065c10001208080e700dfa48056,
  0x604a88001e0814b4b0000e4800e1dd400008a080076d16457c80520412c8003e04f05400065422c00048785770001c066558006208380c0018080130d100444804e032c08003601b5b400280802f4d01f314801407d9bc008247da80000806ad90001e08003cb02644c802e69d87800f008021b304fcf885f4032850012801ab4001e456260800a80cab48000808018c10052e8802a08018df0a2a94800c07c70c00063d99a00018029510005a0609a4000c080abdd0004dc8006135e48002208002e72030f48036081ac5f0013088074080025f026f8080100ca2600032080025905c74c8054082bca900036480060808b13000668800a080059502e3748002083dc4b0000b0803411620800441019c0003c765aa8002a14a9d4007c08002d73e83a48036081a6ff000450803203b8f40088,
  0x698548006408001370189c0802a080063d055e8480061415a0003203b65c0034047b440102080033b0086d081e60980dc0762080cf7d0003008060081208b000b40800808001a5017a10803608013f30110848052022f2000262d87a4004802630c000608007c900e858801c080002f144000801a079bf400125acc580006194584000c01c17400120806c67004fa08004664ea800140db730004808066470007a080221386b4006804ddc4000a0803d3303c4688008080184d0cf788802a0830b410000c48012080002b08000d3072831001603ebec0008091c573000014801205afb0004218340c01020803f0b0005a8803c0981b0006012a13002a4291588004257060c01b808177010009ec83ca080035500780080903d15200012021b7c009607f3b0000608008e907ce54803e31ac18002a081d093000344802e,
  0x817e370006a48030036104000c08001a50519648004080359b00681c80420b5e78004808025d90e25488048080042d03f2e880380cd98800181334d8006434665000423710f4005a10bcd8002a0800551018d7480321d5120002a08019fd0252f4806408002cf08a3e4805a080259f00bd9080e40b8158003e04c15c075612f620001ecd8adc000a080195b01fa70802a080123735f0f4804408022730013cc80461f31e8003002677800e402b740000204a3e4001e080015108004d500e381005a0800d6900382c805e0800623014250800808001395c2000801208004cd0800599003a850030080169f039c2c801604cb300044082e1c50000888048180001d3880d8803a080af33000ef4803cd90854003808006ad086b848028668ed40068019e04002e04806000302a81000006347d3c000c08023f905b7348018083f93d00008480302cb59c0062,
  0x800e710108e0801c08013df17c2088054080011b0acc80807e08012c1021624811a2968b0001a08007c36d6f9c8036093788700001080640800f4700247884a408014590391208012081d2430001bc804a023a08003c047030000c080099b02da888060589508002a14a59c00121799e0001201f984005a080409100ebb8806a08004931f595480a4252c6400fc0829f5d00008c819208390770002f0803a08014b703177c800e080406d03d48080280809dc30021f0804e0bbd94006c03b5ec00146a8fec00783eec34000c4da16c00480803e0f0090448010080055d445df48066b8a4900020080013300c190805e16d70c003206827001063629640032080004308001b738af410018081b97d000310801c244a88010e0f759c003015d434004808001e700ab3c8062080055108005d100462900540801993022a20802e08006df0283d48426090a98028a3d107400e4,
  0x80009701c6b081d6677a1400ae0801b7300c868812c0854bf90000d0821a12327c003e0800455003a00804608049b50003e4803201f190009a094d03100000c803604569000420e187c0072080024b177d38801a04ef44009006067c0016080ddcb000138805a0478a4004e08012530080b88032080504700a26480943a6f7400143771ac015c0a939c00040869d3f000204800c08069a3004d7c809c051aa4003e670bf802ee08540e300005c81fe323c6002fa07c3fc000a3d1da800180801df502fce88002080243d00fb548022494160001a08521bd0000dc80700734940008080049d080088300413d001c4c713c005020a19c000a080017f09ab908066092e14003c080046300783c8084023fc4008a0800a130127508252b653d4004e1cb4b0006208a10c900008c800a0219a80014080d53100019080160800bfb003fe48032,
  0x5b7d5400120800fd10b2440800c08002ab02c718808a08000bf018b94800c01af7c0014080875900f79481f208041cb001ab080b40800f53004888805203ee2c003c081de510008348072080040712a2a8808a1db98c02f0086f2e10000748054022c3c00223b04a80008d4ad78001c080a493005520804a310b7c003a08036e9000438803c0800337124620808a67aa9c0104080630d01ef74804870c3e400d60800b1b00253880b0095e443000028804008164ad0021d8801a058e4401080800665024fc480c614acb8001608023830a8204802c18415401383607cc03b8037ddc00b05c8d3c000603e428000a3a809c005a36edc00024354828001e080069ddb20048026081411f000d10801608002a174df24802a08004632022f08006237f5400aa08b6d00006066cd4006a03aa70001208049e1009e94813a0800fb30446488184,
  0x801a7b0442c88018080c15b00256880b4080010f6e7180824208011ef0491bc80c6080163d001090800a0607d4001808016d925cc44803c0800251028614805a8a7e000038143ed000040801e17001db8800e080052903e624808408004430c731c80d2080163922894080b2036aa4002c0227240060721c040004080017f00c9fc800c0840a270000fc80060800425025a58801469ae10006408002e35fc8c8801408057b5000500800408000f100ec2880960761f400ae0801b91000b10800e080034702cd748010080029306a5fc805a08000d3023b8080e675751c00a04776cc04d001d86c0108080003b080013d12cca5001c9e8e54002a089cb63000018802403d95000080800b0300a8a08028083a5dd0006f08036080c367000444825a0802753000a10801c12a398001a0813751000484800608039ef039d488114080a22300181080c008009050375b0800a03d67400140cb4dc002e0800a75054198802a,
  0x8009774375388068607aa800182768d801600800aa90cefb880360804d8100c1a48090080035b08c2d4803c080006d17da74801e08000b508000e36ece99001e08083b100063c80021828d800341361a000b43978d8003c0803f8b000fc0806e0808f9900028c802e0800ab500ca6880722c7da4002a612990008ab475fc006c0850b3d0000b482dc0995f401c40802441006544812a0801ead01d8b080140876f802ce44d05400140800b6f00440c80f02b3f7c000c0805a6700089c80700c68ac001eb461b00050080b2bd00397080240fa7f80028080263b05d6d8807a9c2a94002a08015cd01cf1080120800edb001fb480160806fd700138080260488840028080082302007c802463894c006016122c00080bb6deb00000480d22429c8025619f62c000e0802029000b60803a08041ab0047c4806c0816127000294805c08042c5001aec81721d67180030,
  0x800061219624801204b270006c0705a80080a9901800ca080e9d70003fc818e080094f01109880fc10045001da0524bc0082080189d181d5880300800bb90067c8806c08000b305cd008018143a3000cc0800eb10740e88020088f09b0000c88034089cf4100003081320801085005f4c800e0f7d90000a0807357010d6480aa162338001c08380990000f0801208000ef080055d03345d0006214d4000142452b8007e0800641196f54810608002b32b9050815e080509f005df480dc0406d402a862106402d0849f94000608016092da1208004665ec800383396e8005a0867d4b00020c8016144678002a08000c1012834807a01cf0000421176140012080380b008cf88016d7c364003c080569b000b7c80300800d1f008574811404f65c0036080023b04f140809601c2cc001e123078000603435c000e0bd2b00018080006708000c537f901001c,
  0x801d21004ae8805c0804859029720808e02ada4004e16ad780036080440b00042c81d005044402bc08001d300b01c80146a3d2400048f0e74000808003ad10cc64804608001a308002b30552a9000290e954002403ab04002808009a31e1ecc80c0bf8ca400c0080018d00b21480262ead10012408024430657a883000809c4d00b1a880080b3648000603a32400540237ac0028080015d5aaddc804202be900008b008000006080db3b001844807001a7fc004a0551800042080030108004bd00da5d050e080211300fba080240804d0501a928804a08041210109e4805425c51400043bed640048081d2ed00015c80ce23ea3800c6ac307c002204786800020802dc700f3ec803c080429704034c807c08002414c26e480201276cc0252080031347b000805a080d09f00097c805e08001a30759308024650b38004e33383400066bcfa00006,
  0x8003b3b9d390801257ff3c000c080b683000384804eb036b8007208bde6f00009c800615bd180042080033d00c72c800e080a91b0062a8805206a4dc0062283b20006a4290e4006c084b15700011480b0080580f00784c8010080d17d000c84800608023e30a5ca8801408004b105dd4080a0080000d3a980080020802bcd012844802423edfc02e0191cc40092088f900136080d23b00120c801e0450d8008c0a2cb0000c08016550504b8801008001010501d8812808356c3000338821a55335c0152080009d0644b080040324a8001208016b5018174801a080c8b70001d0802808001b11ab500800e0635bc006a0800b93019bf08002080cd9700017c807c18f1bc00320801d5d002390807208018ad000a1c80de08001dfac3cd0805e0276fc00900800d0f0018e481a00801de1001244809c080c4f1005474816012bf94000623e170010a1ba154001808046c9007e14800a,
  0x801c19079a04809808042730123d4802e2ac4e000207095e000704cb480001e08041ef03b82c803008015c104b99c803e0ade1800600800b290035d8811a05745400280800301004a4c800c0dcee400381264b400e2080094f0139f8803c0807ed3001560802408009a92842688320176fd801080982780054080004908001cd3d65a10052080064700ab54800e08004d527f620809a187d6401aa0494280152080359b000db480a2080715f0011f0805e05c7e400ce0805563000a188058080050b03175880320800af301cd44800c04c54400600803c97043ea480765c61c0003201be24001004d42400120961ebd0000188012282fe40018081ed67000e7c804a097088d0000108046080035f0063b482ae080285d000ba883c608004cf012a34803c08001150120348004cb928c0026080006507fab080100a94d00128067b80003008001671f336080167136c40042,
  0x8000ef0800623012bd900180800ec3006208803c0801da5002c90802407a648006c9aa87000481f2ac00016876aec01460803e110120f8813062c17800149e8580006a0545ac009cba690c00320800dd31d09f08096080ab190003bc801201f24000280805afd000330801e45abcc00e6a14d5800520800d4f1b7794805a080021d0223b080c8058a800006081fd6900026c80947f01f4004239598803ec08002510bd1308084080018d9e2618810c080ff7f000630805a100001181a8b480024337f80046080ca7300189c800c08023f300066c80b60800257592138805a2397c400540801a51031a6c80e80801613003e1c8002078ae8001c2dae60006c080035535b698801e026ab401580c11ae700000480ca0801db3004ba880140800e7d001a2080420800815b9fdac81301aa06c028a081b3890001d880780817abf0007b881f008045d9030138806e0592cc0028,
  0x10bc880048619678003c0804d81014de0801e095fe4001c02655c003c08045c70007bc802608439e100038880a00800059458028802a09296d700003c80720802d89002070825e08003fb0086c4801e0c0648008c4b51e0005202eddc000634fc5000fe64918400a20801fe70031d0804c080002b45a03880684172f802b8074d8801260800f3120bd74802422fe5c006608ff68002a08006a30183c4803608009a30b53e8802e0809397002c64804207c03800cc080375d0019808038080019903f61080580801169001ce0801e0ba2940036080037147485880920822ae100050c80ba071aa000400805917000360801801afd0003c01e85800f61be6ac00060800d011ee40080c6080277700be5c80240801f51014484815008000473402fc81623dd508035c0800bcf0030508042080074f3d150c809a24502800061744ec000e0804831003670800c,
  0x8f5088001003b08800366d146c000e08629110001c0804602ad740036080669b001d58824201d1dc00ea080020b046c1080460800f470471fc803c0801ead005394806c08091c1001a1c804e080019906bd7880200f3038003a97098c011c0ec8ac01300800b57149424801e080068359e950800207d6540028020184005a086745900007880660824ac0012100010708a04880620804bd9010f2481d20b49f000241f1238001e50a0b40014048bd40028d6644c001414c2c4000408088d300791480260891e2f000058803c0821e590010a0804654e94c005a08001af051ba080f20803be300b23c81b608107e700103080e4081ed63000208803408004bd2db8e0800c08002ef02b0088030070218013408029ed01568080e80c19b002d09f57f0003e0d8c4c00468296680038080c56b009038803a080c9af001494801e1d6bc80020,
  0x60ba7800140804faf002c80801608000fb01782c80201b617c006021980c002a080055131c4008054080058f03e3f88198064bc800b208026ad000c6c800e4dbdf8010e9b9aac015408198cb0005f4803608005cb00415880500800de5002b18800a080d217003f9c802411ea1c00f808090410001dc81a4197f9c000c29a2cc00540e821c00e80800f070e5d94800c21cf8400320c2fa80076080033d026afc804e083991100009080326cda1403a8635014002820397c0054080759d00681c805428afc4001e01e2a00008084e2db00005080ee08000e30af20c802a10a220004e6dfa04003208024170160a08022080ca4b002e8c802a6dd7780024080009d168f0080140203c800b23a815c036803fcdc00186f6754001008004c111637c801ed0996800e60800d0300afb4803c0800a7b0067fc800a080ab4d00b040802c,
  0x9a18dc00481dbce4001c068e2c005a080097701273880180711480006055e6c000c12447c002a0806409000270804ec4f0a400f0918f840014080044302a97c84ea05ff5801da0a7149b00000c81c8234ad40048080a349002b5c800203b020001e509ec4004811ca5c0076080d033001f3880208c4248001808030d1000f68805a080195b0030ec8060092967700001c8088100000b08000a382259500cc081d63f001aac8096081a7f5000150800e9eba3c00100801a0305abdc80260a751800240800b470d3a20800c0800119b949e882bc1590f000320b0b6c05500811fa50001a48002208628001661db8c00260a44cc9000010804e08d0d7b00008c80123166f000b8080577d0011a08020080035505b76080040800d0300463880b62b6c54007627f000001474d6b8004608016930074dc80540db1bc00140906091000044806a,
  0xfba60005a080083f029b8c80140629d4009c0802419023324824c08038c500370c801e03eba80076083bf3900056480da01daf8002a08000b516d3fc805202a3600008107e300016af11b400088cb61c007c081981900027c806004cc5c00180808fad0007148036094bc000363eec1401be080c2890002d88048080006b08007bb028d99033601d144003a031d5801680800f95000f78803c080b1b3000d2081029be11c002409156c00ce97c3b8013e2acfd4002e100001d736b6080623d4d940034033e34004a0c4960002203f7ec006601f4d0000e08000f1012ae480cc0f6a9401e0083e7f5000394827608021dd0006b081920800a617cec4480420803631000898804002473800060c3834007801c8cc002608057c501a24080101111e0003259e244004008063b30005c4800c0800f671bf8648008,
  0x81439f000b74802ec6aea8015c08000ad014a90809c08000c508001a321d489021208008f929d974801c7dbe54007402de14006a02e62000745055c802e2081f4770001ac811e0812b23001038803224343c00540b6ce400ba0c9668010208be83b00007c801c091ed8700003c801259e248003c080009547fe2080141d1a4800040c48f000300804efb000a5080b40802bfd005f288282d7739c00de082ec49000228804a0800313008404800a08002ef00a380807229966400980800293008f6c801e12d4900022080085948186c803e047d10002a6db5ec001642d890002c0800b5d1f1158804c080766f01230080cc02d46800142738c000360801c33017b0480243b32cc00340800dcd4fa40c852a0800e09008050802e09e13c00200493f4001808064f901394c804078f00c000e794a88004e037b7c001e080021d01a6308058,
  0x292b0001a0800cb9056cd48022627c48005001de88009602663c002e6cb9700026d70f240034080139d00387c8008080094f025da4800a080133700178880180802db500d57881520803e33026ee480663c83c80042020dc40004080033bdb8004800c395ba4006c1403f405d21f7608008405ee10006a49f50c00784d6bec00320800b2300b79880fc082f10d0003508012ccccac0004050f1c005a080022d01ebd0801408020ed087ae8803c05f510001008000fb59a330805c08ab9ad0000588010080069da379b8801a35f954003c0808af50011fc801202e17800460801655002a24803e03a5e0007c0800c73001a28805a08067510032c4802008a3aef000064807801fd24001c08004c78d6a5c815e7210100028080004f080005302e501001a196d8c0012065f3800109cab1800ea080059900699c807e08964730000d8801a,
  0x8001c901e63c8026080badd000de88018035708006039d618025205b5c402760b06c804960226a4000e094d20000c899878000a0801c730059648024080008b080013d0bf9dd000c250efc00301ca9940054081f84003008e884006e1df410003a080686300b00480a2a2fc180006d7c1e4000e02da10000c08017e9003ad8800603094400460801f4b0285008018027270001a332e9400580808d3700bf64809206d34801200801139000db882a6081b6d30001cc862acfe4380004676260004ecd7c4c00080800751002dac8036022c78000a0a5e040078080089b76e1448012080035f02c6a0801813cb900014080cf6d000518800421774000c81067900004045048000c0801edd0007b0804e055eb40006027648002a08000490800409054025002c02969c00220803d21000a088114,
  0x80009d4afe3c801cca2f24000208001b1179d88805a0218bc009c080006b09f17c802a08004eb09b848807208043a50054d48046047b68006e03808c001c248e74001a45e960009c08050ef00aad8800613110400ac0fff6c0006cc59b8003c025ec0005003356000340800e750020588032080399100058c80360822a5300029880eed486d4003808012b5002554808818411c0704086e5930000dc800a5398500048091c20002008005950ea260819e06ff7400069b3fd80024678e50003636d714004c080099bd47b64802ab9c748000804e0e8002a0bc524002808012d100144c801e0809cd900019880980802bcd07aee880880861bb30000788018026f58003808043e1000848801e081ce5900067c8034066654001a2c2c3000400800a9f60ed3080140b30113000008807608005118a38c480080c5254007c,
  0x57108003816a248001608000d308001eb0146050012080267b02ae588066081b27b0000b4805008000a7080025901f505001c080184d031aac8042065820007e037e9c00120801a510e6d0080740815835002ea880a001c758007808000c5080042d029959001802d798002a08a645700003c802c0806a8d00218c8208022cec008c08034d3002ec482a642ef68021408019490056d0818c080006b26a138802a1f239c002426d7bc00140800655014764801e0a7d88000c0800dab811dc080360802965001394800608900d100002880301eec9800a208043b500053c80a00800b7b766074800208031db00196080340800ae5120fa8804e3d14fc003891ae34000a080020b02f748800c7d06400062248b24005208375fd0001688008080c59f000ba8805e080664d01fa4c801207f968005a01fbe400200804c7f00b29c80420800e3518145080166e06f401a60803aeb065c688340114cd80332,
  0xc3e6800060f1f04003a26ebd8001e02b044006e081542b0005b0801013c0b0004a033a640028080002508001010930cd017608001150711808046081a66b000c24807a083283d0001008030045ca0006a096832b000024802a079428008634de940018080b34500021481ec082aef300067c800a080b6390002d0800edbdb8c001e08068e100065880100800115064ed8809601abbc005a4f8dc8001ed4d99c000e01b160010208e341900002c83d2080fc4f0060b8823ac2c054000a0800061080036d03e67100180828fd30000c080860803d2d03dccc80280225b4000c080a53b000564803608023ef015d208006080022d32373c804e08011453a6de8805a080085104ea44805a08030a306b130801a08004e102f204804c0801faf005244803c08080ff0067d4800e0801b3105a590800408092e7000d68802a4b4e840122dbf970009008006830371f0801e08010c9003e0c8010080bacb0060cc8066,
  0x4c370001099ac50008caf9df800360525ec030c09ae8c00c40802fb3001f2c807a07e3e800160894fb50000cc80181747bc00023119380054080c09100115080286907e000e408019cf1bb3e8801a08003df0530a480520801fa500348080140804177002a088004080118d0023108006080103d40c02c801292142000b629fe64004e080016f0141588048218798023ea0007404dc08001d321f8bc804838e99c007c1165a400e608148e700010080a60800e5d0ecd9c800e0800095058628804c04fb0000087eb0f0001602d4ec001403ef6c004025f2e400300802ff90004d48014bc9564003c030adc000a08001d39e50c8801208001e7080035f0077c50072080018d046800801a7a0fe400b40805e2b0019dc80ca084be1100003080f8080c3ad0004608070080004f03c60080660804d8d008724825408004ff082b048340023dcc0002,
  0x802681001a54802208205b50006008072080025900aa04805a231138002c49be90008e02c55c00fe1a595802d6080f9250002d482f408096a9001694800c0800c07001da480d008197bd0015cc810217d5e8000601ac64005008035bf00bfb4804c08016e12955cc801227a2c0004208009f500219c80ae0800a21003120800e14365400103d43f40098097a3650000148016092178008001a2e80046070e5400125e12980018080e00300088880120800d03115a948026080022d02d598803459ce500032885acc000a08011fb0137b880540800c73720210800e71c32c0106080c6f10007f8829408020510500a080122b18a400600800a990d653c8012046128005608045c70037fc80280803a2703bb74800e0800133080023900da8100100693600020081a7d300082080120812d9100112c8042053b5804d28574e4002c021ed40058040524000e,
  0x800be102610c8018080031d019c14801208008db3536d080660803be10006e480302af4a40078083e75f0001a48066029fe801fa0803653038434828e0810f19000218801205a7e40094c07b840038080610900541c80820279180018081b74b0000a880de15578400120800607002778805c0872c4100019080040a67b8009284ced4007c107f640050060e9c025813c0dc001008274f10001a480540802983005cdc800608001e75557088008080283f00114880100ae2e800080801981001c1880463230940030080038f00d7dc8078080335f00198c80d209dff80350561c980286080545300108c8018033594001a0a3798004608021a105adec800e0800e7d0609b0807c0800a75064458801a990e3c00c008001d308005bf0107fd01540802063110634802001bc2c00280800d87003ccc802408010873765b4804a0800ffd001b1080960804df900037c800a080059905f8b08026,
  0x801a7b000af080dc026e080080082358008408b148d000050816808033790008c083cc0862003000088818c095a2fb00001080fc16dc0800c60404bc00529baca8002008001a5080022302fcf9003408000c701ca40c02c0801c190d7ea8804861712800280801b3b001248804e0804307002b448036049e00001ed0c344002a1028d0003cc9c948006cbc4a20001a0cb35c000a92a0d8003601a154000608004490a1ca080240d06c800fe84c46400286e1fb400d406c1c400700885e59000054806005d21c03fe08cef6f000028805a080142f0170fc817a0816b1700176080961076fc00222c4450006cadc02800aa08003b30c812c81bc0811731001b0480f0022fb4001008017cb000a8c8018080050b00a7ac801e4468e000420802f29000564804a080036d092618806408004d5003d80804212ab240066081d401000db08006,
  0x80060d1ba880804c04e55800c8083440f0000688222541834019003e6ac0002048d9000461e09fc00068871a800608c7df80014080010f90d430800a31aba400387f2844003c0a0e715000014803a93ff0001400800fad2fb880825c07cbd800140800d8d073a20808e08045d900171c8074080009d1cb7f4801608003df03e010810e08024290260048030080a2b30012fc80140890bc0040b4b64c004a01cbc8000a1dfd54003208009853f4b40805405efa8029218f63c0278b8a7ac01ba01ef9000321d2ec401840265ec0060080006d0423b4801a08003ad033230801008000ad080010f033db100540934f80032340b1c005a080560f0015b080580800ffb1b9420800c080093534eaf8800e03a5bc003c08097330039c48036038f380100080236b005e08800c0cf990000c0807a9b0002288012088c87b00012c8032,
  0x4ef8c021c043934014a08037a301e3f8804c0800503085e3080800800017137a50c0100860535000150807e08003c70232bc81340803a8700aeac80de080025f0214d08028080006d080024b0335410048080017f08001f3018931003c08010870021a880429b955c007801c5b4004201a1c001b208002a521399480528f7708006c086e3e1000120803808008f9097ab08082095274001408be24f00002c803608032d101a558802a0800cb38f73d481420800eb1002100805a0800b931ebe2c80084630fc00845c3284008e08184450002b880aa0810b890045ac8018080096b8c20c4809a0800b110d4be08254080614b009d88807013954800488b129800b0080b9150006c880c4080004908316080180ccb70000208046e5011404806423e86c011c02bb7c00b20801ca5069dc8830e050954013c1b383400300274bc00200942df3000014801c856884001834046400442edc540012,
  0x17742c005097ef74002a08064390009b0800c6c210800062f24ec001608001df023be08018080746b0003f0809011a570006e9f8bb400660823b8500039880220809517002dcc804e5b6608000808005d1002648810e0b5b1c009a0800259041f888260083d3670003f880ac804810001e0d7de4000811abb4002e100000da54278c0f01424e8000c09c45000260802f8108f45c803408001753bdb34806c3cfd7400d4a662ec017a0801619027e38800c019870004e37195c002e14cad8021608000950cf3cc806e1b5950003c08012b305aad880160290f4000801d4f40088813dec00740bb3b400220e0940011602df94016e04b6e802160801c81006b8480300991240016080048b01650080607f284000840800af101d448802a08051b90002c4803008002a5014dfc805a020df0000e,
  0x46bf2400f20843c3f000128804001d3e800383cdf8800100804b4300160880020a4a44000a080026b0a3e60800c3780d800360803c17000abc802a08004c10cd668800e37505c003a988ab802cc3298a00180041a2000f6080051b0a30b4807c40416c008aa7d4380012418bfc00ba050a90000603f69c004a0800053080094d02b811005808001c91008008024253e18000cc9a0e0002ac534cc01ac084a56900006480960804ac5001b588082080064d00ec04808c08bc04001608002cf030d8080080865657000190805401f8c8003c821930009a0800dd3036b4c83901f872c031801fd3400140800b5100fac48010080089f00303c8006933f48000e08000e9080037706cf4500060ed310002205460c007a0816f51000c0880300801b2f08253880be081ba19000444821808039af000454803654766000b40804e37000508800a,
  0x471328000a1fe03c00b6d9407800a008eabad00001880780800c318cc08880600801163000f48801a618cf40042402950004603f2dc0048b6bfbc034408033c100833c80ae0e1a1000f608610401c8548464000a08000a3080042d074d01003c035c880008080775f001268801cc6b4c0003058faa000ce0801145098dbc8046080002b080035b070429001e080b04b00beec8140080010f08001cd05f7dd001e03184000820800ddb021eac80085c19a4001c0800137092bbc802a080116f00126080120805da9004ac480504f6384008a0800b9b04793880100800ac1186048801e08020ed000dec8036877980003632511c0020080083f06dd7480d00800a57011004801a08001512f5a0080281000025583350823008019330014b0838e023cf4004a080021d0069e0803a087177f0000b4805c041ca4008201a0100014936fb800888a86880050081123f000fe880d6,
  0x80b7a9000290801e080d4f900227c8058047f0400548782bc005458a25c000e0314a8000c0800a6f1dda40801e02dfd4002803acbc006808047a500052c805a080049d020b3080a208021410029a4810283870802345f458001661959240018080025900c804800808037f106a1d48048081a23f00045481980804ed700209c82c4020044001c08004b10432fc800c13af4c005a3bdbe80032082301b00017c800a01eff0000c0858ced0000d88042080269f00231c804208000c101683080c60662ac00020801bd711fe00801008002a100bd6080080a8a3000408d46b0000c08001fd3c676880608f491800c2080041b09e5248072af547003a6080d01300233480020807b5f005fc0803602c29c001e0806485001238802e2cbb9c00261c1cb000be9c12e4002a0801c3d0949e0801407991800100800259092a18801e24606c0032,
  0x1d30c0070b5818c01160800c310024b080cc050878059208044830290ac806002298c006e86e3e800540a08b0002801e0c00018069ed0001401f198003a0801c4f135f9c802a0244200026080003b04798c8046080302900223880bc0639b00010081390d00075080380803cb5000dc081a408016e1001a18803401e99000961acdb400020537e00064073b4800ec080002b08001a31304c100640344b8003eaa7e740028083e21b0000cc800c0f5e5c0018d0b00c0038044234003a052b00005008023b100c7a0805808310bb00069080180808fb70013808024080006b906f78808a0815a430003b4840208032350075608032080259d0069c48004080050b0700a480b00800463007124801c0416dc008008032a703235c80b807de2c00ea08003fd0cc198812808010910017d8801002f148003203af84000408006fd008a248026,
  0x8003d11cbfc4803a0800047233730c10a0834a870002d480462520f0006803910000280815871002550804a081bc5f000e8482280fd06400040804c0f000c0c800c08007db0887ac80141832ec00787cfe34003a031c200032080634f0030bc802e08003b302e6e0806008005d1015720805c09e39eb00000881902439780030080348102a19880141c2dc0001c1000035469bd8800c2391f000180800cc702ebc0803c0882877000048809208006490443cc852c0802a8300e2ec8006080bfad000b408026085033f00005c80160224e8007a032134004679be280008086622700002880660801367008c5480127c4908000c08044590091908010080069d00d230805c08e40b3000028807c08008bf001da0803c081490f0015a880741713800022080015b08002dd08685d001408005090051dc809a08002572e39e0803c080138106d428800c08000e90154508026594b0c002e0805507007cf880540801aab0030008032,
  0x67c1f4006e0804045006b30803a080016707145480020802fed002378801e023564005a08001d30800259037f29002a08000ef03ad1480249f79cc000a0808b0d0030a8803697950c001a0483e8006a1b7fbc00da0824421000850800ab91da400da0e6a2801cc080079f004470811cc4e7b8006a5b40dc00f8780bd4019e08018430bbbb880c0044c18001c080018582980080442ddd1800acca60e0001a080010100e32c81060ac26001100805c4d000740803a77b71c00448eccac00ac0475a400363b91000014080011908001f705d0c900dc080177700b160801808000fb08001cf0b1ff100f00800565022ef080b627626c00b80713c4012c08002b31cc0a4816e08005ad020d0080020bbdec001e12fc40002a083c33100005c8036076a00003c0800161080037301f7a90046080004304c35c804a0801ae300c44880240800061080010704e3a102aa14dc3c01f4,
  0x812721002d98800602b2d4001e325e70000c6af798005806ab7800a402a7c0014a01f85c017208009ef7771c8800601ea2c00560800283024bf08058972f600026081632500035c80ac239cac00248c48340002912670003cbb16d8001e08bd011000014802855323c009e01fb100022d2629400321d94e802800800cbb0e104881520802d7100080c810c082431900063c80de0804165001ef0801408055a9010d38804608000430695648176081302700077080460802531001ddc802608002ab041fa88076080004f080021d068ed500200800af34875dc80fc082f4410004848054082fa9d000944815a08047bf004848800e0856f290002a4805e0800359005c408084080015108001df100ea9003208033fd005e0481d408406e7000124839443fb54015608031210511f8802a0836ac0044020fbc005e0861c000c6081b9e300015c800c01a6dc0068080587301300c8070,
  0x8000c72fe810800402f2c800420800ddb05283c806e022ee800e4141ee0011809ad10012e2fa90401ce08a82e700006880520817f4b00017481b608042d3001998803808010af007c7880522ecaac003c08000e501755c8020080232f0032248006085a5d500011080520800251235d3480120806d730059e8819a08002d7268664816c066f3c02f6080046902a2b080542309c8004204c07c000c080017549481c801c1c587c0048d281b4000c080002918542480301cd604001ac935c8000603ab8c004026ff1c0002080b8cd000208800a026ebc002c0c58fc001e03302000780800c2f018e90801c080cee70029588390081b4190014b880c68f0fc4009c08000f1080011903da1d012e08001331552e8827408031db0111f081ec0807f13000348806651594c000208233dd000368804208001b703f034800c0802db500c80c800c11340400460800607c22ea88008,
  0x8060650011c4802a0b03d00102b198f4002a01f3f80024082b5910000f080360800c73848f4c805008013bb05806481260800e753628a8804008008410125588062064dd40012051410007803a3a0003c0846b8005272879c01e00a521c005004487c00f408033f10057cc800e5844a000180800c0700653080108031900104498148007e03ab64021c07e35c019e08018ad004e88800c0805a130006408022301ddc0038080008b080016116b14d0076107ee00066080100f002c4c80728a7fb0007808017e9096c00800601ca3402a20575b0009a0800071034a04802c052b4400e408021350038a4801608006a30207908032d899ac003c068a2c0304824c940038028564003006dda400060a306d5000010807c080010101a208801e2975c400360802441008f108048080075736594080360513b40002,
  0x9556c000413a10c003e0804be50004888036080037708e2f48004080653f0126fc803e08008e102db68801c0801159175710802008033350005508090100006d183b508096048d0c00220312c000600802ac5038700809c080015100ff7880120abb87d00000c807408011fb0181f4805a2f9af8002e08001cf00a35c8008d421e4008e0800a854e6d8080e4034cc80020080b2a9000668829875df98026a080f9cd003834806c3884ac003e08add01000020800c0e4b48004e0c60321000004802e088a26b00003080420801655197a0c806208d03870000688006080039703a5948028634164002c74e624004808004a30052fc807e081049900048880300bd8d801600809167000348804802c8c800fc0843231000060800808125150001f0804e2e40140036081b8750001a8804e01f0dc00e809e381b00000c80b00801999008b2481da021bf8005eb8103402960803095004e20808e,
  0x100006705f640800803bb90003c3add2800100800a6f0295c8820604b824000a08002a54c07b880800800c5b001ce880040802b4f00141080360802ccb0013a4808c15888400100825f510000e4803208001e7014318805e1006ec00200819c1b00008c8036523d00000403802800240861199000030829430dff8035c05f150004208393df00008c805a096ced300002880a804dd98006a080059f00318c80180d281c000e01980800340801597016740801269a98c003811f1c4002a08001cf08004ff020ff901680397880028d34118005c080803f002c008094086836f000078813e0862e4f0000cc801a028828002e048864000c0681fc001a08003595c2280800608b4cc004c0688bc0170bdd87c02fe08000470800565039601042e21e764003a08039fb02ca308026080283100152c80160800c911cb5e88012303cfc002a080013908003b90453c10002,
  0x424c200002095ecfb00001480ee098b800024080032b2888288012080045d4a271c80065ff478003c0437d0000608003a180fe8c804e0800133115188802008013270f5138804e080d43b000164806c081c5c70002bc803a4ca4c000b401cd5802b40801511005a508520080094f04101080980800469087680803c0800b6f084908802202b11c00140802f450031e480180802cef000784801ca302b4002038fd8c00520806c550003f080261ddeb400840695bc003a080006b0ad388800608001cf642144800e0802fd1005fe0800a080b1070003b4806608002513c9780807416cb280028080095f014e388036080b1730003e4805653fc50003a08008690c63fc80023e8438004e08000ef025dec8064080181300d1dc8222080008b02613080080800fb300ad00831c088b180356322b4c004e080735b000c80801e0801d230988b4800440ab44006843589c000a1235e8000c,
  0x800dc900df7080043450780054080201d01f740806608029d70b340c800c635cc40006a72170001402be88003408001510800377030841006e080127900481c835e080af330024488044a0c8a0001625fd3405c018326c002e080bfcf0043088002170c24003a039c60002a019f440008080b989000604801258a678000a08009eb1336ec802c041bfc00460804aed0007208020080012501682080e422b1a8001206aacc001c080047f0e985c80608114f4001e3b0ac0007208003d700c3fc800202cee8000c3d85c0004638a8dc03f803ec0c002408029e3030a64802276f66800140803533000530807c08026ad00a6088014080025f06b9b08016080157d241074807e25f3c8001226bbe4002c08009a302b1a4803c0bed5d100000481027bfd90010805bc40005a0801d630209fc8028080815301493480080804c79009d7c80a6,
  0xbb3b90004e08013070415d48192080006b08000b312e49100de4fe27c02ae1f0f7801540805fbd000450803871b340004608089ef0020f4823008003b900415c80ba0854dbb0000a080ea0800cf100ca4c80360324200172165c84001809fd8c0012080477d0017e880142000005539e408022080481d011c348050089b03900001c81963437d000660bcab400920b084000480800607010bd0803a100001108001253c55d5001a0dc5080006183db40034072a8c00600801d21002fac819a0257e003a8661b50002208004c130eeec80540800db70050c48032082d937000380802e080de830009cc80ae0807dbd0152b88122080157f18196c8012378b6000700801381001080805c3ea838019808038ff02cc3880166aebdc00180803b2100180c801e023d00003e0861dc0018255e44002e080172700a48880481349e8001a048bcc005e0b45880044,
  0x80ecf30000f4800608001670133e8813808000bf935be883460802d65008d6c81e201de4800220a575c006874167c000c292e44001608005cb00acb080080820aa9000dc0802a0c45b8b000004804208006a1038ea8800a080013d080044302541d0078235a4c00060692b800240801f39007e908072080a29b001cec802608021950013a0801c0800bb70074b880a4080ec5d0052a0801e0800a3100adcc8004080084101ba8c80060801cf9014610805008016070188b080f4080006d4a1918848c0802b6d0042f08030080008908001fd026071004410b47801c80802d3b01467880580801279069918810a02695c019e0b01183000008800a08006a1008964804e0800f254f8828801808004c700eb08802c0727c0002a1af93c0052081a353000a688020087c265000038802e12bde40018080094300c29480ae08002599e47e0803e0808b090001cc801e0812f8f0001188018080872f0078e8807e08000df0800133015dc5000a08b58b9000078802a1fcb0c0012,
  0x8001c1293c70800208149990005b48036418780000a04e774008c0802a6b00682c807e080067f008a9880780800b65009628800a1627a4003c08002bd02fdb480aa3cd958002208007db0e82cc8038da53f40036080044501d2e8803c080a3f10004d0800615665c000c04e2fc00283e6724009c031fd40006033a0800420800287502c74803c8d2214003c3cbf7c001207212002a00804f870009608036080f1e7003a2c8050080092b0019ac8010080014b9e53a4817a5c19c0002a0801e4d00747c8068080011b01a3d481021420880006080042550c50c80544e6cd400160800b8994c27880aa08002dd0fb3a4801218094000a0b37480007e0b70cc0002022d800028080074b6eea10805a0817b5d00012c802c080e44900146c80880800035080007115381d001808068d7012e648026077a6800780897dc3000038802a26894c0012081a3d10008f0801e,
  0x802987011df0800c080109d0077e8806e080151103c1b4802848c00c0098d8760c00ae080010f01c1e0804c08090430002888024080000b15f900814431ab98008a080033d005724803008034af002e2c80620801fb5000a4080f608789710000a48076080049d004c3880020801a8706fe0c80d2080035500b9c0804e080a1c3000e2c835a08011ab01031080d2080052704f7a480f008009f5006a54802802f544005c6d42f4001603565800060801a2f01db8c80b60598400028081e1f3000cf0801a3335cc0070080021d09e034800e0800407025f408046080148d0c8d5480380800ed125a24c8034080163d088884816408002400e80805b3d0025448018080009708000e301c11d401208006b900f3f08050074b9000dc0800b5d00e388800c080010faf0e00802c6217480046d19ab4009808001eb24edd482820805f9500167883ca08018d923d51c801208001c9080250803c68bde8009008052ab00184880120647f40042,
  0x80040f0137948338080019901973c80340849b1300003c803658399800540801c090d03b08002080a7e3000b2c8036789f200004027a9800720807c49012d748044080051b08ee7c800490b2d400140800f67005cfc807e080006d05f780800a08f6c1f00003c80140801bf7000d84802a08004cf23def080100800043080014b0d5091011c3818f801609d9f38012c080086900df8080ec0616e80118ba5658000203d544001e08009350407d8804c080ee0000c072858001804cfc8000e90db44000c0824c2b000794846e0806c290135b8802408004a3056900805808016f7000b108054098a48004208d792300002480600e5014001a080043fae7e50813807dec00132091e1400400d3c2c00020f8de8008a40451c0064080081576b69c803e696380004008035bd00fc00806014ea4000ba0468fc002a0800047080030511f2c900240806a4b00129080c0,
  0x801d6904a1e480723aaa90002a0809793000bc480b42dc63c0056113348007c080c8a10002108054080189b001ea88024086ee0001a177b2c0012080017b1babc88006080bf5f0006ec8006080009501c250803008024430007f080b459e8f8007c0801c8d0521d0807e08697c00c04474ec019a08018070071c0805a08dc24d0000148130339ef4019e02caf002c0aad950019608001e7027c3c8002052e4000180800dfd001210807613ef9c005c45f5e400284867ec00080802abb001294801011bbe400140b61c4006a0855129000030806208014e300181480280800493a7c8ec80f60914f71000030804a08027af049f9481cc483ccc010a039c7001d801b30000080b9770008e08022bd00e6648050080114548540480368e3738000408071e100084080962bbe9400180454440006154d88006e23318c0100,
  0x801247001680803e0808dad0033dc804676945800021df0840024080118d0155a4811869d854005c080a3fd00021480340964875000024802608012310fbe1080420bd6345000004819608000a3080028d0467a10012242de402760811de5000810835a080068505c10c801e080018d014460801206bfac00b40813e91000444802008011d7362edc805a080443b01b2608054080010d0eb7d880120802ce900326c802a084c74b0001c0801e01a81c00c60800b7b0650788094264d50009e08018770015d480dc2e8c9c020a01a29800020800f5900263c80240802b31017234806410000830637bc80200802b8d02fe7c800c080c0290035cc80100819501000504806e08926a7000020808801f9b0001208006830081848098080163300197c801e08001a5104bc0811808000c5080016f0ad79100b0080103900109082561c6a94003e083a68000c0f6ad0002a0bd1807000004816608021a10396908038080035f183aa0802a08056710088cc801c,
  0x528a7c003408001330176c4803e0800c9d0056a8802e0804cfd0025d4804208009890020b8804e08009c70070a48206080041b05c300801639513c05c00823c11000304805839e3dc00200800dab00112c800408018070046ec800c080036d233a0c800c080002f080004943203d00020820485000b3880546bc78000100b4060000636423c0120080042d00dd34806e30651800480800949132568807031afb8002428ab80006e08051cb02cffc80180810f37001cf4801c080507100a1f4806e0841aef0000a08016083bd8b00009c800208000b30c19f0802219b1d400ccd05c540020185b4c01660800e9501be888080021b3800a00800d2b187c98809e0802987013c0c846007536c003c374e44001e080393d0044288060080265900ab48804203f87c000e45236800180531e80016037104003e032620002e08818d10000248024080049d2053ec8014080510b00446c806a,
  0x80467b000744803e3e9de800100800dff4e5ce8801e07ccd4003c0800cfb0011c4803808000d304bafc807e089ae9b00002880549f7340003c110b1800e2080014b5a4c2c802a0800427011370801ed5f63c001a08007eb00cac0801e0803847001bac802e4a02f8000e0cadab500000481da08006b93a7768822e05e81c009a0318180096538ee400240804ec100b8ec80182bf70400120800599896a008006056e7400d4c3f85c02d00cdab4002808037c002a080006d1359a880020c25fe7000004806a081231f0008708008029060002803da70000c08051a100052880660809c2f00c504801a12344800882def58001808001511441388092025b4c009008031190066ac80d6359088010a78037400660820753000118805808003e5537ee8802a080667d000654800e826c8800960800ceb3c6dac80a0b00e2c00ba05c508009e,
  0x80712100514480b2080015d012570810e08120830001a4803604f0f80014baa66000180801b5902147080100800f170428d080b008032d10181f0800408093c70001f880061928640014080385703fc1480285a9dbc00f208004c72a4d0080e4092b5cd000028805e080353b00b424803c0811b0d0031d480e00807ead00dc5480ea0f78b000ee080059547769c826010682c026e08030ef008fe8804ed45914003e04312000b4058c7800161af1fc0008080085111ba0c80900800f531cdcb4801808173570000a4801005a02400180abf13900000c804213c6c800184157b8001a32e46c004253fb10003414b758005c08004492032f080285f4fc0003608015bb003dd48056228b180024080022d08002e700cee100e411e0a8000408000a7180f9080444ac428017e0c9cb4029c0d28d4014a2498c001900562200018080045500381081e6,
  0x8023d5000a8c802c083a3b700036480d6082bbdf0003908078080014b080062300e8e100240800c7300b44880060801b2f002364800c0800ed50171fc80aa0806a67011320806008006490633a0805e069b94000653df48002a080155f00731480ae198a08009c080004708000e5038c71015624ea6c033c08011ab1fdb8c8234080013723a36c80140802a5500f59c80c61796500010080109311ce50801e08007f700c74480ce0bc67800722e5c2c00480800aa9c41a448012080571302bd60804008003a13b5c2080bc08008a50417f88018132ed8001857aa18004808000650800313034fa9001820c578001e0806b230058e4802e0812f2b002a30800c0804bdf01c038809208035c005e5c1198001a0e89b4002e080072704e3488026056d640066080026b012a1080360bd854033408000b508001af0305f5003c0805029001d3480b6081c6d5000c08801c08002c502f6a08068b457b0002a0f718c00d00362ac01f4,
  0x8038d7066d08803e0802e9d032cbc8030082b495000074809a081cba7000978800c080082914f430803c080013315922880e00800923032548810656a39c00260b2000000403ca9800600875b800140801b05099b90802a0800599002c9c8016021db000600801d710086d0804837a640003c080c25300679880540800a7f152e20800e17a394002a0801f5101225080465dca14006e0800175684958803008063f5002498805e4f152c006608003d7395a608044104ff800280800a490f6eb880320800443080055700a39d005808000650800337091b55005a0808f450003c0803c08017f320f14880140800727a14460800401bb28010e032f1c02422371180384081d36900053080b414040800960803091000a048084080283f058bac8024080004908000530dab9d0076a1526000b40808a490009a88050a3e4d8000c08005650eb780800a01cee40012080c3ad000be880aa08559eb00002c801e01c9d80052,
  0x8028c10bc1f0801e31631400f008474f10001d48066081b11f0001088134080e507001fa080b2080006d049aac8116071870001e080ce7d006a248100080872b00069c8078080729501947c8068b26da400420801915002870804e277d6c000c0946cc0292080211301705880485f9c28003855908800182f231800a00808b090016388026080127121f8d480d0081be29000dd48008423a3c000c08000fb08001f707f33d0004082c75b000414804a9aeb680004080151102457080bc1d2a1800fa08005ad004bb4801808005e701eb34804a01fa20000a08002f901c47c809c1cec6c000810dd34018c35fb6c00ac084fcd30002948246d097e800982bf17801020af2d400120914b003cc08009c7171ea8805808003e5007f08802a4a70fc0026400bc80040080591700040880300a0818000645e16c003e08003290bbb208090355e400004,
  0x800cb53b4160801c08026c300148880362c343c008a08000c56378d8807208029870118448128080181317ef9481fe0800287080062b008ea9010808000d301c358801c080006108000bf03fe110030758730007a086485900002c8010085f8e100005480fe08001fd0f5600806055b740009a0217d4013eae8a30018809d880004e04b104003005faac001e1964a8002e080658f0190ec807208004090060d880c0181c08004a28460c00640c03fc0018080033543e00c80aa0801eef0022e880520801d4b0b9eec807208017330065a0813e08008e1026b2c834a0808d29000df08036080018d01c83480368e10c80030080518f0003e8807806155800840d2b20001608021b30d827c8056bd2108013008154f10002b880c6081dcb700066c81f2080003508002cf148cc900c068d858005c080028104ed0080183322100018085651500026080160800d8500294c800603c078008c1518500070,
  0x2c68c002a098c900052081a2730000e480387a21b4001808006f70039a4822e5526d0031c0834b37000318804a08004b114d2d48028092b1a300000c806e082ae1100006881f00ef5c80050080410b02ffc880160800043b64cfc805a04ff38002ac2aa44001e0806c7d003fa8809e0c6e6c0064080478700038480680356cc00823dfb900060081f47700069080aa080107b009ca4801696b0d0000208009e303bfd4801207a4e80010080963500bf888002020fe4000a4148d000080800617108e6080e208000c508004630144550014102c5c00d802e0f405c20800e7d04f14082484267300018d1e58000160807c07002514806250a8b000280800607308c40802414fa480054080001d0ac4d080320801241008ddc80660800a310061a0803a080b2690001ec803c0547d4003e0397280078942698004e95ce24004e080a493001e508078,
  0x823cfb0004a480da08079f3011c6081860800527004a24801c095fdc007801d81400500befc4011208012470041588050080336b00b278801c0ef5b0003c0805d4f0282a8806618cd8c0042080047f003738800e080092b00b09c803a080008908000b51641a900c808029750bc0988004081de210006608008080035f9610708012099a15500001480ee080095900381080ea08002e301e2048672080975b00a51880320392540024080244102e45c80de0800b8900c85080460801c450009248002080314304b6a0809c474c98000aaf6434000c080eae500021c8012bc5c9800146219b00024085518f000038805848e028005c08010a5010b4080060802629024b448034aec03c000c0800ce500582c803c54fffc0018144a2c002c08013d52210cc802a08024af0072a080180fd7b0000a89c16c0014081fa5d0004ac801008016cf0021cc80f8293fe4003a144c9001d04d57f00006,
  0x8005093d996882a83bb4780096082349d0003148210080048b06ef2c804e0801a111b710080ac027e58007436bfc000ba0d1ec40010736e3c003c0e5e8400720822283000c90803c08000890265f881584c1588006606e17c00de2b8ca0001c2affa800209956980048a9ff28000a080035b08005650080f5007208004e10168608042080011b08004bd01932d01020800e355fa888804208013eb043dc485180821d010002cc803a08001c1292e3080680abbe000040cf408003808002ab009db8801208140770033648006af1a98006a0d43f4001e08004a90e04a8802408009eb028320800e1c561401540800d5500275480440809401008594809466bb74003c08015290056f48090080a44d000234802c02faec01a401a4a4006608004090eab78805e29dd14002408015652bd43c803c080010d01f7348080c49054000c08005db1375cc800a76bd800156,
  0xa2a90b0000108016c6726c001807548c000608237e5000708826c6c65b000e8992b800042080115f001c8c80200800049041f1480b202eb780042353f1c003c05a17401160815a430000d081240801d8900736881e60800e7d0de2c4806e080090706e3c080220693cc0006080189b0275108044145ec8003c0828793000170805e080bfdd0002f480120c3ff000482b428000260802ae3000adc800c08010910024dc800a08033c105efc880b004d4e8009a080556f0054e48278059f8c00dc080125300849c80541f23fc006e0806e030041d8807c4291b000745ba30801ba080277f0041dc80c60800bf5004cf8804a04cd5c00160800fb503c4f8812634ac94002c08156f5000614802e0800bdd009c4880180e3d1800bc080ebb7001400803608003c70086b4801e592f480010035a48001408000292d9fb0804e1779dc007e054e0800a0,
  0x43c0140024061d1c000eb0a43000040fea4800480810321000408803808030d103e0f880160800239c0252c8002080009767cbc8805804d0e8017c08004c15cae308258096e4bb00002080d008003d701770082dc0806d3900c078810a09c244005e080048b9e701880f80336f800280820b91000618804a0801bbf00326c801e0801337006458801e08132b5000ca4804e0feb10001611318400180800fd15bd634801a086c000028080214f000b70801a0800bcb002864801e084bc0003a0197dc003c080040f083ab481dc0827a730003ec800a08009e30039188030031d28012e080a11100190c806418240c002608008ef19487883ee080246700153c804a08003d7004328800c0807f19000e908120080074505ef30801c161868006c0a482000600800cfb1c302080680b9ab0014a25895c0034085216300012c804e0e32080002262bf4000a1e50a00008,
  0x801e2f002714801c081429f0003fc80080ab1b4000408024190d6f148044033d4c0072085ad450000e0804c080109d0018d88090082c3270004088078d32f7800500385780004ad2590002c08004a3005288819608001a51729bc83620804b07000ad88040765618002008000970800347043b99000c080059f002c30803098f3f0000c0802e7900218880300801c7303dce88018081e461001318802408017bf004a60800a45900c0078080081500c06c806e08001bb0244008300092200000c08003771c11288072100000d618724805a08011634e2a108042c129c4003422959c004e2d9588001410c1600004313f6800120801ca50ba3848008080276b000dac801c080034700843c8108b8acac00980800f0b0047b480ba08001eb102778801e06e99c00280800a6100ac4480960800e1707d640810406452800a8081171d004ce881800e618800100800593512658801e270474003c,
  0x800dc91080fc810407f84c005a0ead6000400806859000720801208007130c73bc803018012c000e0800a1301f0c08078080b91d00ab10802a090dd0500001c81b6080075704bfb080dc5e3c6801d40a5e100032080080f0358f48052035448001a080014b080016703d24d004c05a81c00080800b1b06fab4803408003370089dc8030080112d0d0cbc8410080e1f70014fc800c08188cf001244815408035d500e3c480080801bc500f23c8010139374000c08001df00d1c480140800b5d05495c80846200ec0012038428001c3139500006caf0a40042bb38c00048080003d04947080146594e801960814ec70020ac803e21ce60000c057c28004808ab60b000068813e0800a9700536c80e20800971001ed880aa0801f910155d48046080050b005d1881bc04b1200002082bb8b00021480107f49dc00b6080063d1e341082c808b20000508d27e000be739e6c0044,
  0x800071217278801a0800355a8486480400b99ac00a80801a03005e14803008000830b19cc80968d6be800320800a8b02b3cc81928aaa8001b49b0b080014344a500024080101f08d4188010080050305fc58803e15a294003c0b0bfc00784d972c002408067df0011b4807807c1bc01383cb98c02e2ab0db802646783b000180806efb0077c0801c2a2a78003c32151000420802a1d00312c800c04a40c0012080024104dd90803e6da72c000a080018d024540800c080007f0340c88096081bb5d00009c807a03ec68000408394e70006008020082b6930008c08036087585300013c800608003b90495e8800a3ae3b400906603e40132080637f0002d0804e080006b0c5a9c805c32c5e400be059a60015c2b1a78008647c80c00a0080ded7000954817a06916801d00d1a68001c08001070447308098087e200022,
  0x80235909dfbc8072894de0001a0ac6ac008e08010a3006f308024d19f880038080055700d4688028163c38003c01d310003808105730006e08052080011b48e4cc80840b05bc00240800061100006d03465d001e080565d01a8b08008095c649000020802a080274d03e40481c208006cd3a46488036049a44053a244978006c08002830145f080222a9d8c0024080020b00bff48054087bd39000054805408010f3000e1c809008076630071f4801e55f548004e08000e948527480540800de70086dc802c05decc01a80800a2124335480300801afb001644800208001a370011880100802b6d01dd78802c0801d6900d730803a0818df70010a4809008010932473d480900f02ac00027e4f7800460801c2d03177c800848afac000a0805ebb0005b88018080281f0be4b880080809e87000b68806c0812b230028d080828e659c0038021adc0366080319f077d1081a2019ddc0006080020b0689408114,
  0x80743f0012748028082697d00018c801e0800517016278807e8dbff4000608005db07eb40807e080006d08000bf07685500847c5c0c001e44ec80003e06123400120cdde0062e08a6165000084807208be0a90000608018b363100096044d9c003e30c72800040800935364ec0807a2c1f64003406ac4400b00800101057a54800a043650000e03c854001c085519300003c800e08004c1164780800a08004cf009b7c80aa0b98a8005e080035f004d648050bd2a44002408f94e500001c80640808f3f0018cc8008b3d80c00b20800683911928800e167e64009408628df0000548080c940b400783a1024001e947708008a080b6d7001cb4801e1079180024167590030c080015d080018d0a7df902e20801de1022afc802e0851b800420989e8100002480140812adf0041d48024d6c39c001e296788001eb848f4001c01cd640048,
  0x8003ad0597608042080009708000b50cc7a500c208060d9002888805e0800cc70668f4800c080adf900b52c804408021e5016d44841e080503f001f8080420804d2f002a3c8024474b34001a0cb980001e08e921f000064802808004e1005244808008002590800409027095000c073f64000a1be838024e08002bd00fc1c800c841d3c004c08640d900002480500800c5b008c54802e080062b2617808056080006d09ec148052080055d42183080fc0803ebd0007c8801808001750143888018080067900ce2880d808000b5131fb8801e01ac1c00a4080033d04f1cc801e070e28000c0800dff008d50802201f86c00c82ca74c00220878b80026b8386401a40800d8100b5cc81f20800871014fc084260e24b400406a7184004a0801f1b03952080482567f0000a0677640020035224003a08001990219a880b41d91600096080036d357474800e256ec800a80804ed1037388803c08493510003b0801e,
  0x167d14002408926c00d80d2b5c007e520af80238a1a2b8004a080051751db4c8058080019901ea8c803c30456c002a6127f8006c2a8dc000de08037c901cd348092708920048410000650c10688032044b94006a105ae000aa0857cd90001f480164006e00038080470f0128b08018080e6e3002e00803c08045a301ad9880e2038124003608087a1000378805c08006790111a08268080017b01d01080f8133d6000460800185063cfc804808643b700003c80b60801d0909bbd88042080f75500023c808208008150046b0800c041028000c2d95a00062061a44001e504e20001c01cff8006808002ef010d18800c52f48000d0056160008c0face80082092eea500000c809808005650120ec8006031c18003c8651500046080184d000b7c812216274000c0080072703cf4080d220029400fa0816ceb0003188084,
  0x48eac0030080149f005394801e0198a8008c086a94300004081b0096d6dd000020819854c110027c02648802f4255ef000d20800f0d0468bc804608013af042d208060081285d0001e080780595b0002a01df9400a205e1580012080a03300d68c801208001f3009330800c08015d7000d0880080802e3700cff880160278ac008408001df0386dc80241ce60c004e080026905fe50800208008292c7f7c80520800757032fb880560800c5f00226c801040c8e4001e080067f024de0802602bed4022641dc4800060810dff000ef4805608169a5001ff0800402f658014c3cd93001b608008ad016ab4803402b944003c3f2d8400320803c65000500828808000c7088c9080fc0800ed50078288064080048100bc70806c03ee08009c04f020008a1d74a4006c1a8efc000e207bf8001c5827e00048080518f0003308030b191b00032,
  0xaf204000c128d1401f20806ae1018bb0804c080008901ba38806e08813c001008104290002dc8072088ce57000108800608048f70124a4800e08000e316a57080a62938a403f20813ba3000740837608005bf064f8c805402a99c00120801b23023d78806008109790006d8800e034acc00b4080772d00027480120800c5b017de0801812b930005808022910093c080265402cc001671ae2800c002eb18009e08016330bc99c80120800f2901cc78801c03ba3000482b8ea0002a08026830514a4801e12bdf00008080230b0c2380804608094e700021c80d20aa190004808026c90039c080261f0acc00340801d4b0d76c4803c08018fd090fe4807408001c1051fbc802a03fea8001808018c1001178804602e074001e080060d32e0e080a80801b590014d0802a088b65100011480320256d8000608057a9013d4480b8080023b189474801418d57c001c992cac0084,
  0x409988005a0808c1d006bcc804c0802b4f0096248006100002f080004709d3810060080008b080009505064100b4080095917608880f00800241d0e288801e08002bd014c1c864a081cbd90000c88016033d4400086032a4004601b8a000080370900048080089b00c9408028080448f01707080ae66120c00d8087c8a900003c80260800b1b00335880220364bc000c078f8400427459c8009e080051102f914800408017f315fbac803005baf400260800b5d0070d8805e080130717106c801e0e8b90003e1d909c007c02999401100802173001b9480fc080107907c52c83c0a3240c03160807faf000588804208092ad00690c805c0800fd90e16a48022084aecd00004880142afbf00028080e2030026a0801808210730012f0800608000ef01c22480320801849094400803c0802861008c98802e08020a1069b7c80120828ae7000468800c0803eff041cd08054084a297000288800e065ddc003494758c005c,
  0x8287f5000208800a02d5640020404c54002808015c109264c8014084d1b500013c802e08002e343e570841a05a0cc02a2080227504b62880166ca4c4000eaeb9f000729068bc0012080787700f0c8800c3417700028080002f4c6140811a08001b708002ef01a06500180a1380300000c802a032208000e08038050778f4808208001a32c5728809c080a535005af080180839d7500018080780801bbf067fb080181d8ce00018080009708002a50270f1011098b6d000180801ab901952080060814f3900025c8090063fdc006608037d5052828826a08007cf07193c8234db1e7c024c8a77bc000c080121d023554807e3d8500002408061c901a48880c408000ad5f41508012080018d1d382c804808021b30e07cc800c97e4a400240803e2900705c802a08008150034f88062080841300165480060b8f18000408865190000308050019b100010080cb2900657080ea03e8740060080184301b7bc8062,
  0x8013df000bf480c6080092f071f58819e08000891513a4822e080076d036510800e3d2644000608000e97b270880362f7f8c00a6081357d000a5080080c9560007e080c27d000254804227d8a00040080098937a3a08024080003d0b5ab8801e043d64003008008bf003ec4800205b65800c608035c3007474811406a604000408000e50130bc805601d950001e0b6414000412f30c009096bbd400f2080018d3a1b18803a080e6750001bc80060a7868003c4dbcb00066082573f000dd4803003dc8c001458b5d4001e08b7397000040802a066c4c02e2054cf801900800a570018a8800e0824df3000b84805808000fb1906a480a408659a700003480ae1aaa7800d2080044f098554807884c51400f402256c0060080169f010a1c801819bc3c0078080090505163c804e08000bf08001b7253aa1001408007f70113c880dc08000e9449940800208786a10000ac8012,
  0x8000bf2015e88002080062309ec2c80940802353011544805a080003d1126c880320800557010fcc805a082d011000190803c57bae8003454c1b000383e37e0000a40b9b40048082fb97000384800c080082107dbd48002080247f047320802408004490b2f48801c0bd720000e08045af00433c80a88a36bc02380ec46c030e080475100a3e8803008d218005e0816c910000cc807e083e6f5000210800e061c8400340800e7d00d704819e08008410027f081a62059cc00a80803ebf003734804c11be0c001808567a10000548066080156731c4a0802a7f0b3c007a263cd8006409512530000308008080acd9005300801208011fb42ce6c8034179f4c0008043b34000a026250000e9b3bfc00460804fa9015348804408e299d00002080b4c9008801680805d67000cc882dc097a461000010802e08000590a14b4806608000fb8a06a8800608012291ae23c8054082a0410001148030,
  0x29970003c6542e8000c0800161383ca0800e083555d000454801603667800480e9a18002002d0f800d08ba1480060080016f080025103bef9006608003ad0097a4804e08097eb00018081bc01b01800246dbcc000380d189001fc08c0d57000018832634575400de08000590800119054011005808001150224a08018159b100026818bfc00360a5958012009ed7830000088010080002f094c38802a143b74003c0610bc005c01d374002e2cb7e800500866b450000b8800c0880a9100014080304540a0001e2a4084002a0800d871fc7f080285abb80009601a9dc002a0800fa1001200801a080e329004fac8010080064900282c808c8a487400102d95c4006e080631d0004d880540800871002890809408002390800287006d69057e0805bb100039482bc0804253001f5c801a0801d7b044d2080300818985000a40808e07ac6400560638080028,
  0x909c43000034847e080014b01711881b608018c701b1a4801287f438002a0f91bc00200814add00022c804e0801f01000868807801fe3800120802f5700f334803488061400244c1f04002a08001cf0926d080140395080040080013d728f2880568a6bb40096080b051004790802808001759515a0801e08002d70b2f5c803208000ef031100806c1245280016080080f0303cc8050080079d003a0c800c04b034000a08008db0597f08038080003d0800089514941005a01efc40042cc3388003c0805209000350802e080025108003f101647d011016b49c0012080016108003010493910016080050b092e5c807e08032f3000b28802008000c11091688084520400018c09359af000038839a080082903bb14819a0805e1b00028080124ffec400361ca270000605898400540800cc743667c804e91fbe000640802a2f09625880c2082248100007480600425a4003408019810014948006137a600018,
  0x6677c00460aad6001ca253b7c000c0808e8d01256c8198046c94000a08005a7a3d130800253c90c001602a1800050080009d08000b50fcca1007e085ce75000154814e057e58002c08051a702d83080100806ff7001ad080608ba01000024339b4001e08233a100017080580802d65011760811a08003c7031fd4810a093bd80216100006705f92c826a2b70c8003a09cb10700000c80361c7958004408010bb2034b080340d0998001e08001670be6d4800608005ab1cadc0802408052e5002cb8802c062620001e0a762c013c080cdfd0001ec810404734400240800f672932f4805808d8b81000024803c02b284000617a3d8009002830800023528ac0022308e80001202fd8400142913d4001c106c74007808454910004ec80300980ad900000c802a0800cc70047b880200804ccd023e18813602607c00ec63562401c8,
  0x445f8001287d20c00300800049051dec807225cd70004a08147c70001848052511878000c31eea0003245a3dc0024080022db9705c80282e44cc000208041090378208030089c74f000040805208011470034bc80d20800b1b6e14c88122080002f08002391c251502a0037fe400dc11c49c003c0808321000594802ac59910009e09a3ac003005d6ec001e481688004608014710026ac800831768401e01e3c2c009608042850097f081501f021000f610001eb013b8c801c86ee0c001e22cfb00024080d8550003a880080e3e480010080077312f9488014a033d00004019f3800f80807219013cb8808a081dff300012480ac08001c15edae48044080be8b00257c836611d358000c08160f7000be0801601b90c000c01e63c000811a1b4003a180000b5917f882300add6800040862f5f000030801808018430024c0804a,
  0x20534002e01e1e0000c0800191193e1880060801b7f0298448066028b90015808132f7000100826a0815d690001248078a79d040076092c70002602e86400040805a3b00707480060738900024080035b08008e1004d8900120803c1f00156c808001fcac0076080059f0057d88060461d7800120800eed0387b48026080016f1c3b5880a808002f5011498807e02602c00a608002b3010d10829c029998004c08061cd003900808a1c03d40014079d6c00060861a270001e88016039f6c000c08059e3008a9c804208013ff01e1b0805608017b30127ac80dc08020ab00147c80bc080681700466c81860801e9500851882da08075a700caec8092080010703a5508040080065308c6d0800808001bb024860804608000715f724c800e08569b70000b88076060bac003253bc5800300800e57009088801c11df3003a408085f9000668801e1000137024e1480526ded3800124358dc0036,
  0x80ce21002ce8802676b3f4000c0802c9304e7048040080065b00de0c80d202a900012c03187800d2080032b2524a4800208000252ef900804602d4ec009e081b911000628802a080831b000dfc8034088077100014480f24b9188005a08001d302558c83481e982c02340805ba3000a04813c080003b080018d201a8d001e0803a1300064880380a70f80040080244d0d3f388072746784007e0806d3f0012a8800e02a164000608003370a8dc0801e08113ad00034481d40d169c004c9b022c0018080032922ae1480140815a5b000394801c09ad940018080110b00768c801e08016f7019ab8800608005fb186b7c8020080137b003e74803c411b5c0030080049d049264801608033b9001cf8801e080c7d5001e2480126b61d8008405b05000241030c800180803c430017b88014699070004c0800095328d8880360800a97005f9480da08023590052a8829208023f304263c81a60808f5900cb988126,
  0x812e77000290806c08004bd2b60d8804608023c9042234803c08028bb02216481a40802ee701fbe48030051ffc0014082774004202c180001e080007136eeac80100800e95155ff480c82f62b4001240a990002e08001cd0f3294818008765b300009c842e027658000c08402a30000a080120801e1305d2e4804608002cf260eb080060f7944001408196f700023c804008019330095ac801a0800d79030998801008028970039a880202893280058083a9a900034880020800b03006e6c802806105c003e08003473adcf880880864bf700016880b60800f2910fc54814a0800bcb00a498821001d2b8000402343000180800269080048b01ca4100a282b48c00127f02180054080a5f70001b080b4080254b021bb8804208020b9014574807208001c13c62a0813878309002660b432c00045a1944003c082a2690003cc80e402af6c000e08002ef007c4080060801d1b004b6480a20800f670622308034,
  0x8000c7026400800608001f70306e4847a080001d080039707e90140200801a3f023bc08024084f577000038806014262800baaa15cc02080800f31008124804806bff400d24bde0000fc08007130800755001f39006c01aaf000aa08a77a7000074805a041f980030161188001e08004b1006914801e08055e7005d70806c08a308004608030670026dc800c080030108005ad00b61d000208008691d4370800c0800ec3053c48803603c6dc001ea96ab0002e080218500072c80860800565003128805408000a7017000804c08df24f00001880a408032cb021860829e08098b1001674850a11a1b0001e0800e2f001f14802002f57c0018af97d4004204da2000220800c11145e6c805a0de498000e080050300c6dc808e8da2f00062ae5eb4004832d0bc003c50866400302da0540030076e4400360800d8701fd788004080095f005130803e0804d2900dbc4800ac655200098,
  0x8070870069b4800208000f1779e1080700822d8d000090803047cc1000380802851043ea0803c025dd800dc080052f833070812eb4588400165d094800120800fd9017bec806e08005cf008138807c0800095049e9080d2082d9410000fc8068084fc5100022c8022081da3b000c488038081c49300167881ba088c20f00003c80ae0819f970004c88030080332b00e6b8806e082d001000074800a9902b8005c0801df9091b50805aa698f400ae080074f38c72080a008001bb01d52080e6025bf4008e7b739800c25537ec034611f8f8000608002dd03b27480b008184130007c4804c09f9fc001409f81cf0000148072d9c20800a60816ee30000b48008080b3c5000e8481aa126d7801c80800b1103c9888016473a3c00441fa02c00160803b2d00682880500805c4b017f1880640800679099210806e0821d0f0012f4802e5c90e8006863f7d8001c0802807004290809004adf00018,
  0x8001a3011724802c412244000a08007c91985b880180980ff700001880542e2d80005a50649c0002080175d0395c880221f4cac00060800a130d0c088050087eddb0000388004084db0003808156a90018a080280807967000c90803c0801afb001de8804a28a6fc004c08001bb0800449024a8d009008000c5012894807a499b9802ca04929400360335d8000aa4d9fc0066080544100034880de0809ef9009f548024080818900033c807e0802b130216a880320a0954015c01c574000c08002ef03d7a48004200acc002a08000672f4888803c75b43000021189ac00a60851ce900012080143f7cb802b804be7800dc082731d000630806e08015cd00a00480040807efb0054e4800c0811a4f000a8c8048124d7c0050080061f01031c80340491f400544464cc002c08003d7018ebc801e023e0004cc082f14f000528812e08052e500b22480100804465003ce4800c,
  0x80007108000e31f04a100801a28a0002e05b17c006802b4b400280588240014087437d00005c800a080138b0196f883b024d1a800b4080004708001bb1671210046081f86100027c804801a6ac00bc466ebc00640812b87000114800608043930139f8800c08004bd011b20800e3cce3c0058078e9400f80800e351e45ec81fc0812db500045c808c081fb0b000254800a080068501b18080422e4c040044ba7754002ec6e478001408025f9000970800a09b274000208005d1006068805e0800e4b003d5c80e05e3894004c080de4d0001d4804a03553000540800ed1006818801608000f110a04c8036ba363000960d8d8c005405ca9c0002b005d8010804bc6801000801307003a3881865abba400ec0871f3b000064803a0800191015e70802c08013df1b4bb8808a082a3b5000604810e0800c831d49f884f80800af129c7f88010027708000e078ff4001c,
  0x802089003fe0800a121dac00240496a4001a0a46f000580803aeb005e208024375e58000604c89c006c08001b7009f84801e3c136800140221b0026203c66c000622b90000425ad8cc006c080281300093c803202aa40002e0802c81000594800608002656a8a38805c08437630000e0800a080172309924c80960461a000bc26306800640e4de001e052e360017c0800c3104f26880360a85a4006c0801d5d00bc748006d2bd28006a36ce4c00380acea4007008026b3000a2c801e0b9148006070dcb8003e11ae540076b5fcb000ec09c4d3b000008818a04a6940032420bc000040764b8003c0801f9702cf4080c80808747000f7080dc133fc8006c08003052e8420805c08111830001e8804808059f50036288036839aec00400800e8f08add4801e080002f080017f04d5b1006c535f98003c,
  0x8001af03939c84f208092b9000b7080e00805dad00ee10804808042970059c080040814a970010988060080210d04b198804a08060cd00a84480181a79a40088057534008408068bd00e9ac800e01b880001c081ec3b000ee8802408002e700cf0080020365ec002208024af024c18802c0283a000281ccd10000c08010a5001f688032c5e4b400a80831a7500009480225df6000044457dd80018080310908594880060a70e4004e2f75200066080018d1304d4803608003df006578807e46765c00cc080260f007994802801fbfc003208007791782e0865a0838f9b00008c8192080121f0038d8801008121930039488036081135100248480e4080003505b9148026084bb1b00009880180800359511088805251a86c009c080021d00d944802a0802c2f001728800608006551907ac8006a7f0700018080006107f500800608031ff010344800603fb88005c0807cf70003b0804204fec40186,
  0x8ba7eb0000a8806608022670013748008bfcbf4000c06737c00120544d0002a08002933c521c808e02e920009604c9d4001408055ed0111f481900ea474054c191f6401b8080011b46b3a4807c08006ad0112a4806008000e3053e2c805c517354002208098510036f0805a0ad88c00501bc26c005e0802209000a208002020bac00125d7eb8000c0800db71b90e08028080001f080006b1e93314002d77a4c00340800ce3009bf480320800713013300800a08117ad003774801a080fb47000208802202883c005a0801b410162c0804a38b30c007e03f5b000d6080006d19683c817c08034970006d480f60801b6517c060815a080017b00b70c801410d36c0016cf98b80002085bbeb0001e4801208206030006b0801e089eb4b00004c808e1dc328013a080863f006b2c80520800119169e00801229ac54006001b53400620834f8003a0804cfd00a8fc8138,
  0x8358b1000440824008003cb005a40807e0c0fbc1000004800a03bcd00050080403f0484d0803c080c11900018880060a0b40b00001480168da32000261000047caf594801609fd9800560803a0300c51481084b586c008808007370075cc801866159c010a08a949b0000988004bd7a10005a08020e300543c803006ff54003608000951bb790806c08001f38dda5880300800713168ac880360338dc0038080675b0199c4801e0593800046268554002a085541700006080780843c9f0001b0800c0285d8012208004b14d94a4818a080023900bdc0809c01a688016801c038026c8c91e000a802ce1002740804a1d00205880440800a2127ade08046129a14009008008ad08aa4480380623b4001802fe9c000a08000594e8ac080260801f6704d774801602e63800305e5498002002f098001608002dd0052a4803208039bb0115b8801c2a76e0009c,
  0x8008cb17a234803c08135fd00014480741b028c002208072e300e910802a08018eb086ed4802a0662e8000208032c9004f6c806017afac002a080de97000170800a080a1b700420c806e0806ac90025c0804ed2c47c004e061e28003608001914778e4805a520bf800103b7e8800420800257011d2480620805da30007008600080fd31003d0081b408003cb008058809c16b660000e08028ed0005cc8072b80d20001607b96c002a0816f9300036080d808007ed024990801e080052f0118bc800e01f2b8004809af7800240805683023000801808ef100006080011908002870a6aa5004608033fd00f34880028ebdb4003a0819eeb0003c08020089d313000080808e1c9b54000e0bad5800280edc78009008014e3009b88808404a8500114080089f00d818804e086981500002480e6071bc000340324d8002c08013690042808010080006d2300a084a0080095500d0a08030,
  0x8000ad7b9fc4800408024850031bc806e080c385000260806608018ad0053d480ae2da448035a1563040016080259f0012a884e008005170137e8801408249430000b08010080008b02adb08084060a68006e0801ab103f4e4805a02b7c800124d11f4000c0620840028559ca40002085dc9d0000f880160801d39001a648080670004003c0c3cf40028080af9f001674801a87194000644a0a18000c0800067024ea0802a08003e5013f448006080631d012780801a08003f500c3a4806a0869295000168800c0b1ea000e608038b7049bf4801e08023d50019b8801e0f001c001208016690401c8802a15e3bc00121d998000640800be1010ba8809e0805d470053bc81560803f3b01a950807c08000e978a36886da080080f002354805a081a975001eb080343b0538004a1cedf4001c0874e6700009c802008521c00100805d1900297c800208013930596d8807ec16bec0064,
  0x3f5080054080083f68dfa0803408825f700016880480800665048ca8800c03b6d00024080ab5b000618801808009eb1e04088014029e30004608004273096b48036059d78001e0822ddb0001ec803808026b30074d48088c2a7a400127b01c8002a08e22400c02d64ec00240dea5c004808011c3002d3c805c055fe400ca0800ad90106e0802c080247f002798802a10f144003408002e750f39482100800f7f11b05c8270080c6eb0069fc81023eb5a802c40800d69004ec080e40801e1706e478803e350b4c0018080ab110069d4805a08009fd06654880aedb122c004608079c9001830804845cea000080802e37008ab0803c09bdd8d000008808e0800125058c14802659e310001e08006df0428148028080684b000c54801a080020b2da990801e080067900ca84802e124d28012608369290007a4803602646000920826d5300013c80185551b400040d611c0020,
  0x44b8000381952f0001008006c500c3f08008178be000a00822b4f0011a08066080008b12ef94845808007e10b0df4833c0a7a94004e0800ffb03d51080160caddc002608008530230d880700819895000168800e0814c2d00027480040ae23400360800a57033df8800608099fb0040bc802a0291a8003c080003b940a708012176124001e0810bf500027080060800e7501f43480d20801a111a124080120825fd900009c802a0808ac7000558803c080110500a1d0801a080ce4d000adc803a2e70280020080028708002a1015ba9002a27f79c004c031adc004808016d901a34c801e081a32d0008708062546d64005e0356d0002443f36800480812b690026e8801281c15c004808cd0c002aac06b0003e082027f0009a4836009ef44012c080028d0847f4801021c9b400d26b9778002602c1ac004608024bb0026a0836e0800dc90015a4818608001cf097fb88018,
  0x80588d0176008076082364700035480140838afb0002cc800c080263b0532c480960804bf7021718804255df0c001c053244035c0c0f64001e0801979021c888054162590000c1627d800460801a7d00cf8481c2080004308002a5043639002c0806377001b50801e119eac0064080b3e100408c8024080700f000ccc8026a9e218004e73e7f400704e6384003e0804e0b011840804e8d08e4003062299c00820954c000fe47bafc005832211c009808053ff007c1c8196081ff19000078830e06f1fc00780800727006184801c6af73400120cdfb00036080254f00a77c80020801df500292080600d53e0005ac1c3ac005e080001d0987f081280800fe9003b60800c032ae800060e7e2400340801f97013a4c8002080363100101080100b6b500050075790007e0800a3105b8d480780835cad0001fc80f608003c75b13c88016080099bd12e248006,
  0x3570001c2080454900065481f20807ded002e38801a0804e5f009764807e89ba48008e080222500177c8002697f1800ae08072d900022480660818d31000be080300803a5106cbc08004744dc8002a5f17a40006081f349000168801208247f1000d1480180805ba3006ec4802a0803b9b002190803808000970dbc40800402abb80564080156700f7b080180800a7b0906c0805a2a774c002c224eb400527bcf3000320800e1713c624804e7bb0f000580801d35005fa0800e11161c00600817185001f0482bc2d2c4c00b4080004f0670d480200803199000b9c80600800065079f9c800c0845f1d0003d4801e0800883002210804e07e9a400720801bf71196908006081ce970001fc806408008e10db1a4800e5a15a0000a0800abdcc057c801a0765b800341ae9b000200803127006190808a021ee4000c03de7c001e082bd89000058803c87d3d00042081792d000f1c8006,
  0x3b7e10003e080a4930006bc80060800a67003a4880c641bc7c00401efda4004e083b7f70003c0802a0804e9102e67480d20801319137e08804e1937dc016a080329903f7e8846682a9f401760800f31065c60801208059e900067c8034080021d132924804292d0f00048112b0000800803d37000e008042815d14009a0801b37005f588018080f077000768801208011ab00acbc80ae080cca3000288808a08001c1008d6c8062080004708000710eefc100540802185031b98803a08000c7084eac8002199fa0004e083c82d00019c800c07eadc001e254b10005a0825d8900009481260452500010283d10006c081141f0008b883d4080034707ac5082940800e8700117880240800fbb29cd20801602bb240030080210d00e514802a08001a502bd40803c3b94a8000c94ec300026080033b06c8cc80120282400084421198005e19fdf4001808011a50c450c80060800199484d408060,
  0x8e4cc00040800f310598d48086130bb8001e4285dc000a08003a9080040700d2d9000c08000950843f0800e08000bf590c84806a08059b3002d008002080129700ef3c80120800a492383188040086c5270001088024080122b0011d0806217953c0100512454006008000710794dc813409098af00001c816808005ad3bfd1480e207dbb0012601a0c400c208005db0c2d4080062dd934005e0d44a80020080701f00099881a21240d4009608005a71be958805c03c3b0009c080eb010001b8800408009ad568e30808008022f7000790801e4aa964002ed116d8000c0800d8d3042608078084b5c90002d08048080006b08001330698a1002076532003000a7660001c0801f01001d88801e080008907d3ac80620a7ad63000008800c423fb0000a02e4dc000eccf32001000800185080023b014821001e049584001e08016bd0070f8804e08732fb0000248086026e4000120800bfb00b0cc8016,
  0x6647005ac08010a50ba268801208014b700980c804e080043f0258c8801608012b50ac4dc802a01d77800326a853c0006080081538a9c880a0066288003002a2e8002408002e30800469012f0100860fc34c00e80800101013c2c802a0e8a100012b53a4c0012080002b0800049075c19000208001c9020b348028080061f006aa4801808003736bcbbc8086124e88002a100784003ad9d67000680802309040be080760807759001464816a3b40e0003c9aa878001c08006b905e6508084080462501dbf8805a0a0dbab00000c802405916c0108065fac00484836240038080aa4d0006f4802208d96c3000048801a080090500341c800403434400920800dd3504d588016080083300311480b4591c5400b00d8494040208062dd00494080b811d5d000c00800115011a308096053a0c006808e4e40064078a440206080148d09a480803a63360c0050,
  0x80013300b80881c402158001540744180078c3bad802f4080001f0800025639c014300080008bb26200801a0800fa100fa94803c2444a4003a0811ed900012080501260400012080448f00544c802a17483800300814f210000c8801e178b1c003601b2c000100800035164d6080724a1b640024264f6c011a1b0b40001e037d7c005697df4800fc8f7e6001f676ac1c01e602ddf8034a4949cc004861ff04001c080049d0456b4800c0801327001a6480d408016e5039014801e09107000460809e6f003cfc804208017270ae240802c3a76a8001849ae480070151a5800e00801795000ec880b84e0a080048081095d0009d8804403407000040eab88000831b6680066080079d008b3c803c0574e400060f21f8000a08458090000e4800e0e56e8006a08508e50000fc804a080ea7100239082d0,
  0xb2a980034080cf610036908074c79c5800540801b3b0277a0801c080de9d006888801e080089f061224804e1ddc3000420800bfb03e51480120800c91035c88806c08079b1000ff0802608047e1000b9c801e75d2c8003c684bf00084080100301ee38817e0b9dcc006c0800679250134802c1395ec02ce080acf900c00083aa086580f00010480641b38ac008608020a1004988804e081761d000ac480961a0890000c08000673e7a588072084a16d000304802e037f98001402f8900028080026956ea40804202d4740020080962f010d0c8096dabbb0005a03e2dc001c08030fb000fb4806608001751f63088038a551980028251dd8000202b264000408089f5000a7480ba0e6e3800020800c610027dc80160803373005d78800801dae8002a082368700040c805e0801c810a132880420803c2900f2dc804408341290000bc80c0084630f0004b480120802429000fe88028,
  0x80876b008b508056183d34003a051330003c080041b0243a88014081e8bf000e908010080281b000630805c07b2c8002a1ae7fc00b40817acd0013dc80580800281080081500747d001e09f6f0000e1632c40036081c3b50006c8800c0800f43048490802841352000f80a3240b000010844201d85c03620806b0f003cb880180802d1f000748800c024c2000820800dfd061ecc8012743c280006080004908002ef1e9abd40320e63a800d80590d8000a08088190050dc8012106e60001e084a881000234800c0831d770008ac80023bce5800120809fb300049c80be080041905ed58803c882570000c01f848005672e1bc002e084fd69000210803205213c04980bc35401740ac0fc030c080036d3f883c8028538a3400061a616000420a85dc0012069e580012080113908271c80120801cf90057f080ba2c9394004208007db0124088050,
  0x21ad401380710f4001201abf80408081619f0005e880140d0a0000580800065051bd0804a7d96e4009c171c2c0186080002b1bae688052080a00d0013d480560d77b8000604d6240030632d5c0048391544000642c7a000d0080064706dc80801e08511930000cc801402506400700800ae5006d74800808000c50f020c8054080025f00ce2480066c0f38001e8b88e4000a0801517012498803810fa980022059b44009628096800481f50180036080b989001e2480081332a40046082fd83000990800808056890064a080e423dec800241bf1d0005a080f25f0002248010082f635000384819a5eea480136b9a21c022a08040b7039838807e04449400ae06f83001f0080025101ae508108087eeef000180809c08008839c60a880a2080c4a500117c804808006bb013aac801a080010d070e40801e0838fcf00008c803a,
  0x80010109e5f8803c22fbc001d60963ab700001c804204de900058080150b0604e0803e0841d5f000104802a19ed70002801f74000141f20b8004c1e480000480800a932fcb5081bc0800fd126e15881e01179d800b04a945801da0801127107464804e0326a8001608007f7045a8c80300800dcd01da3c801e022bc000926ffc8c00600bfd1c006a0994f801167b1c3c02c82023bc00443de2240004084832f00017480ba08007790a2348803608007cd0655bc80260800083333a1080b82672a0004e054d14010e0801fbb014e0880260d681c00ac080c22f0006e481ec084609900011480b42d8a9c001408167930000d4806a0778f8003008012b5003e28803808102ad001c18803008020e3095e1880064894540018259d4400f0080166f0fb87c80580800d872a150c80da08004e10414f880180804aed003ff8806608028670181548088,
  0x8050ef000b048072080309102f7f08018029a60004808000b30a1a90800c0828f79000318802003eee80360080035b05dff8819608008f500e9648024080010f383394800c08024f5050f04801e0d8c90005003869000100800c5f04b330814008000b58e35b080520859a1300003c800c080019902aa748236080361100b728803608010e700659c810e20af4001243a2a68000807548800100803dcf000af8805a3678cc002408001e70e0ebc80140cf1240022080002b76dbe080fe0bdc481000004800c08ee8a100002c800608000a308002a5076341007c08004a90c53e8809e081c21700142483b2080032908f29880d2080061700b0c4800622561800140816c91000290801216508c001008000e52d545480240801ddb00162c80146034cc0028080f51700024c801a08008711dc9c880220804bb3007e2480e0035e0400520809d610002d08140090830007251a6b400d608001af00b76080d808002c50800359013a71003c,
  0x87dce000680da15000a81f9640014e080a93700509480900be2b401ce95dfa8019a09561400b2080122302bb9080020800eb75ea2f480b208b2a9f0000188068609f68006a03819c000c1800035091d34801e08128a10000f0803c080061f0808688032445f0c001808013c300741480f60800287011fa8804808015f71f0aa88060080534700050880ac0801acf0663f0808c0807a9b0004888052080b1110003548032080026930b77080660dfaa4005402a40c0088139e8400a8080275f00144c807a334a9805be083904d00009480040d31c401f4085596300002c80ae01be6000a08e2960004e08004a331e87c8014080d40500193c80720801a050023088030100000b08000c1a262090010359c280048080008b0b0ec8803c080021d006bd0804e115bcc006e0292880004083870100009080c6080037300ecf480360800a8bb2570880080802b5504cb38802e03ed0c000c,
  0x23ca4000408000df08002590bbfed0242a68dd003ac965898002601f184002a150608000c5a6520002a251d4c000605e4c0000409d5d6f00001880321397a4000a080015d2b4040804201b594019e080914500330080380800a9700c5308022080003d05f3dc8012058a28003e0f9e74005a08013f91864e88108080302300887880720bfb3c50000048154080238300687c83c281cf2802200804ce10077588018ad63b800123c747c001208004c100f420803e08002594cec44804e080263f0777388052083254900030c805a08000c1452a9081860804d83000384802c080099b00a54c805a1c6118004e0c869c001e63bec0003008079a3014960819008001c90279c08008080edbb003410801e1ddca4000a0800db700c720808cdbf9b80084a607c0001e08002dd01b56c804030f2c4018ec96608005a0a3b040046080d9430015788024,
  0x8014b103550c81660800a31217f38809c044b20002c12b37800600a1a8d7000008809408005f30b412080f25f0164001802f0a4000608000b3088700802e13815c0026bf7f58001e080017b0279dc8064152484013a08066310018e0803a080033d016a94830c080018d139a34808609fea80244080010f218ac0802c0999b8001608000a708006410233ad000c08478030002ac8026080394d0067e8801c01bba0002c061768001ec5969c000c0800053080012564fb954042b0f450000c4f6fb8000a166bfc0020080222b009e2480b802202c003203c8f00006080061100e2c480d80830f950002e4805e08175f90000a880360f1674003c0802ce9019eb480f6028bd80050084678700006880a60801871000a14807a01ec680064080090703bf40800808000ad3aea30800408000e3080022d07b9490056080dd8700017c80129ca7d8004c0844bc30000c0803803ead0008a,
  0x80097718dddc81c442904c00a808007d3034bd480840b581c002a01bb38005e0202a403ae080afb70043808014032b18003a4e1854008c0800ed50b608c805215f3d801200800a3d008838801831e6a800081050b800540800a21002000804601a40c00380cacc4012c1dc48c0004080ae49004ee480081990ac00120801733020e90803a098ff4004208000e5025818800e1d9c9c0054080b3450036a480d2036d9003e40a6e9a300000880840802f7d02a44080540800db749d038817208002ef020064802c43a0fc003639857001780801ae300150080180809af70001b08008404fc0005e080013d080026501487500365f28480036080799100eb74803c02750400c8085cf401189df854001a0800dff0131c0801659b26c00180cac44003208000711172008060440fc0016008000ef0145808096080189d26fb1480f8,
  0x8006f13c3d8c8030080bb69001a04802a0800a6101aa3080620b113400280c09cc001e080002b080037715ea0100141c586800b8080004908001eb35fe9900720216e400380418f4001e03c6c8002208002950786fc8002080008b08b6f080b4094fb570000288046080863f00605480b608019510028d0816008204bb0003308204080493d001c98802c080039702b9f0805408319310000e8800c08002dd0133d080761da66c00020800dc976642080340804ded008a78802a08100510000fc801408013af29a334802840d76c001e01c5f000b008009ad765f70805a019eec008a80c4e8007c027e1001380800a1300bb20817ada8fec0044081c5dd00148c8030083ef450002cc8042c7b200004c0841c51000168808a08072c7000c9c813808015b507b5ac80184895dc008c0617a4001208000f10e28e8803a2a38ac000215c80000300804087009e208054080051503e048806a12b13c012c,
  0x75fd8800340801aab0fc6908170310d50006c080595d00822880181d84980022024d5c00781bb5ec000608112610003a880560800185038e3c801c2b82f4007a58dbd00036082464d000acc8136100008b087cd8811c08001c101436082da080539500cdec81ce6f6d5001220800191027ed48040080496901dcdc807e080045506ddd0803e030134001e049bf8007608009a3022e0c80660800223046b60805a0809c2b00bd0c8042085a175000048805c045470002aa3ce1c0012080007f1b79e880540e50f00006080aeb900035c8016080368f009648802a2925cc006002f2ec00aa08fb10000a0800f4f001644803e0801c27000ca0800a08001fd08003fb00ba3d02300802eeb07d164807808d64c00240812c5300016c801010003b304092c80380804d3301659480661986c8007808ffa8048a081b7d9000ccc800608000b501a388806c0448b000241b24a80012,
  0x501d80026049fc4000c080842500077c801208013190029308028106aa00026a8d39c0034096da4017408002ab00d59c801408006070025b480b208011e70020e880c80805c750003c88024080045512f760800408001df010968803e08256ff00052c818c411374017a08009ef23af70855e0818b3500025c801202891000282437e0001e0804e37026a0c802a8b6710003e3ec1ac00604589a400160800a81001cc880060804a7d0076ec800608553ff0000908056080d37b0030d480760bc418005408001b7008e50802411bf0800060a0f82500000c808605da100054091448001c2b13d0002608001af080033d04b225003495310c00020b5cd8007601d13c000c080a56d009b04808a08005112fae40802a08014b100804c82580804fff00fe0483fe040b4000721810fc009a0800af30126a8806c08004c10800761004a1100120801df50027b4800e01ff70003c,
  0x83b7bf000060800c31eee80044573680001e08069f7021c04800a1b2df00020036d700028080139f2d74a080621d7ba4000a96e988004e08024cd01386c80a208afe1d0000188012080075500371480181545fc00c6081d66f0001f8800608008bd020844807408027e300175483c608007c9003cc8806408008c30210c0803c08c4e35000078807808005290228a88026080011b1049d4808808104ed000a74802c08080e1001954802a2cddf0008e08015cd00225c8026b5ffb80004080f937000660801405fe280078088fd6700009880780800b57059a58804217b4d4006c3ea484007c082ebd90000e4800601f4e8004801fe7802b408018d100b780804c0804549000fa881923a8dec006c916e9c0366129660006008008050077a08056088aae10000648034cf417c002640000027956f8c0820800883010194800c080622100807c805608012d1154408809c0923000064,
  0x32b1b401002b10dc001a08000a3087fe8802805fcb80044732c200010080034700fd80802417b728007408024f7000b90801808008db1479a08036137104000a08042dd0205208006074d0c00307f1484000cc902f40090a0191c00182be03c005c08016130014bc803a02af60001a080059300c67480600605140096080085d559b8080400800e9527bd008098144970016008ce16d00003081ce08032f300087c802410ece400548a56dc039e4602f801ea0c62dc0012080ebfd000810801404b688002408006b9219920802208006f100afd48002080016100e6c880220738e4004402f86c001c08190210007bc803e080099b1eae2880460216b4001e08003770844b0800282d1dc003a41554800240623d000680800a6f002fc082dc141da801fe2b9b640022088f7e90000488050080023300fd888004,
  0x39e880014150800002808001f7009ed0802c08079d50109b88012085438300024480280801a870024548054095cf1f0000248036080275f000990800c08000fb0d234880aa189f34000c086b54f0000c4803008008e100850c808a06e0a8019208001bbc914cc813e0800abd014be8806a0801f1b048f548032023c0002c40803d0d01c058842c080047f003160809002a700000a080b087000414800603c960001e04158c000c08024290024e4804e08bbf000120800e7503b0048054080a76500044480120801bd108d9008002081596b0002ec80280cef4c001e0806ac10023d0805a08002e382284c805c0806b93003eb4804c040d1c002c0d9b44004c238d04000808005cb007a2c8010712ecc00da1694180058096bb8000c3d56f00044080f9310020a880180820a8006a08008ad0959ac811a080101f003a50810a08017f30099dc805e080019151f24081be08406a90001fc848c,
  0x80049d04565c800a1102500038081a8690003e0804c08003ad0e3148805c08004550c42108048080025101cc408082075564001e0845c470001808162131a8400062038b0000e02f7ac00282da0ec002a07d190009e080dc9d000194800c40487c002acc246800d0047fb8002008387a30005a887bc03e8d0001608027550124ec805008013f30014e48010080033d1c733480180c0264000e0802ac500c33880640800095242130801409b36800048c9640000808003cb0b0b308040080d0330012f080121e59dc004e08030a308043081d6753c1c00d00d3a340050bb220c002405f2f4000608000bf14d43080122c1cac007c84a5fc000611dee8000e0815f7f00063480822ad18801a4281ee001f20f53ac03a20800641007a58805c0800db7004640802a305dd4001829e1b4000486ab340006,
  0x80298700057c802408008bd0674c48012080fb4d0001b081aa08009c70046a4800e0800859444820801c82d778005c08586430002f0800c061d68000a3bdcb4004ec70458004408051a1000be0805e08003ad028d4c804208001f327b8208018704eb000540a6c08002008001bb0c54b880b20806791000c8480f604435800b451ee50050a0cba9c003008012b903d9ec80080800241016ef4c01e080016100dbb0802a4e18a4002408152d7000f7c800a2aee20006eac414c004001ba74004403203c009623249000124c29ac003c08011f500dc9c8042982f30003a04311c003805c8ac006004f87c00180800833101b648036053590001c08017a51aecf880180800c5b0b22188038080006702b8b882502f3c28011024471804c80e69980034034da00032041834001601ca1000420806695004a348014,
  0xc45475000004802208005032e0db8804813abc8000e080a22f00043c807c0804be303e46c84e80690c401a2080009d145e0080800800337401f0080340804bdd0384188146080010731a2348052080143318cc4880e4219ae000c006bb20000c52f9c8000636552c003c0802db50a90a48086080dbeb003d78802a080076d15182c80104c3524000808437e1000044802a0802e930326e0801e08051c10039bc801e195938000c08003a101c6f080a203ad5c0094080675100174c803008527d100003c803e01ccb803482efe8802a00801ad700464880cc1a372001c808009e3007930801c081d6470001f880060800b151342ec80180c398400420823a2f0005b8801410ae1000dc0800d4f00892880020801bc509fde480040801feb023574807808029bf015444801812d35c005a0e7fa800200802b9904cec8800a140f64001eb53f3800302aa338003e0459340058,
  0x801613002a2880fc0dd90003420932bc000a08020ef001cf8801e06ccfc0012c572e80078038b3800740801145271ed0805e0802cb70066cc803c08007f700a9a4802a4de038001e080068500cd44802c58de7c007c094760100000c801a08000950393e8803409678000263129bc007c08069c10002ac8002080299b00d288805a0801ca304168c802e08003a91d08f8801e09351c000808001b709974c80c402127c000608097d90106f880c0080772d000c7880060800713007a34825224697801b80385a800c608187f700044c80660802089005290836439640800c80802a9d02e6a8800c0801ec1002ba08016081b47500009c803c080017b0c1a04809608005650101108008080010108003f1010a01000c08018e5006aa8803c080024100caf0807e0819b8f0001048064080082101145480324ab07800160453fc00080800185042d24805a08011c50034a880160804d950075cc8042081d64d0019388056,
  0x291400000a080577d010404802a0800241026928801208005cf1b237c802a080035958716080740800779003cc880820800fd32fe28480da08025e100a180804602370c002a0801609020ee08018080018d24585080440c9c680076080020b4acff480b472368400444ba60c0028097b3c000c1bd62c001208004270fa08080361e60fc0044038edc006608005a7008a4080c0a4a6400094a3ed6800a208005b30065c481ac0b9cdbb00000481d81659b40212080cb030002d882bc0800db7164eb08026a7805400120800bdd113140803084826000420807d3901617480400a04cc100000c80320800709002f188010080a9bb005c28804e08052c7007a64801e19dd000062055a8c003a081e21b000798801e76d9ac004a080156704c2c8800a02d48c00743b93bc00960fcb30005a0800dfd0667f480220d2eb8017c162020021c08245c300122880d8,
  0x8019b503fbc0806408004cf035c58802608150e300105480460820a010005a0802008084a900062080580800241080060700e79100500812ccb003f7080047c9f6800d2081dda700018c800e08004a301f1c881dadbe65c010645fbb800c21c363c011418126400040dee1c005c0978ec0034087a1490000fc8030080042700d14c800c0800c07004a94808c080074f1dfce480fa031ad00416080025f03f49c80280803d3f0071f48024040914000e0674b000b8b75d60001a084ccd50003dc80360804be900b3c0803a0800c83318fe4803048cbac001808121430035dc80de02988000c60296ac01ac081ac5d00094c80760800b930a1bb0802a081114005c088797700001c800a027ff00002ce858c001e082ad330005b0800408001a59ea648801e082b693000204809208001cd08001f701fef9000409ee20003c0801525028a88801a0800e8700151482f4058d2c01f209d7480234,
  0x801697005f4c826c080118103581c807008000e5150c0c803c0803d210067d48002045578004caa39100056081aee7001ed4813c03f0fc00180e7a5c002423a99c004456639c00280808ba900bd54801a09da4c7000008819602d30c003c01d574006e2644b80220084d36f0000d8819409491bb000020800a200f0400b044bbec00c6080095f089ba08288080179b05e6f0800c08003e50066e880240801f0d000a90809a252384009c23d414002c09c82c0028c2befc002a780b8800183832c8002c,
]

theorem S0 : RSFrame.seg 52065137000000 52065137997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500414104500101515005144101541000414544500554511555550114155554555510555554115555554515555555555115555555555455155555514555505544515555155514545155554515545454115555545555555554555554555515154555515555514555555555555555515555555555155555555555555555515555515555555555554555555555555555514555555554555554555515555554555555554555555515555555555555555555555515555545555555554555555555555555555555555555555555555555555555555555555555555555555555555155555515555555555555545555554555555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555515555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065136991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065137000000 52065138000000 52065137997826 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500414104500101515005144101541000414544500554511555550114155554555510555554115555554515555555555115555555555455155555514555505544515555155514545155554515545454115555545555555554555554555515154555515555514555555555555555515555555555155555555555555555515555515555555555554555555555555555514555555554555554555515555554555555554555555515555555555555555555555515555545555555554555555555555555555555555555555555555555555555555555555555555555555555555155555515555555555555545555554555555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555515555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065137 * 1000000 ≤ n → n < 52065138 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065137000000 52065136991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065137 <= b) (hhi : b < 52065138) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065137 52065138 RSData.cov b hb hlo hhi
