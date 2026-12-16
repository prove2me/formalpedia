-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065215
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:45.413342+00:00
-- url     : https://prove2.me/submissions/19795d15-7099-4f71-8268-1a2eb3b1608e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065215. Every even n in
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
  0x431c000463e65d4015e373d68001e080075711849c8090021d64017a080018d08001fd07b389009601d054000625ee30004808036e300b360801c475ea800540800cc7449e80801e615c3c000cd29dd4005a2ce3c8001a080082907f904801e1f23b8002a39d88c01209028c40546080990d0044488034080201100d380801e074f1c006c0800095044304806608018eb253ce0801e0813c7f00033c806c08007b532f0dc81f20824b9b000f4880b008002f5258bd8801008001c1080047f0142f9000c1a6790000c08020e7002e388026a91044001c453abc004a10102000180800251021050801008196e1000150803612501c00860ac498001619686c00120800265006ac8807a6a29d4002208001af3dc230800608001e700f2ac804a08173330000b0802417250800240800bc30033e080281c0a70001e3278640078ce53741636,
  0xd25ba800360886cbf0000ec801e08001b700c6a0801808082f90037d0801608ff49f00002480360dc188000c080001f08001df08b74100301b89a000840e1e88000208006fb46127c80520824d0017a0803983002de4817c02d07400347ba2fc0006022bf00002d6f9dc00d808019971fe6ac802a08006c517d6f88064080020b015900802a0808fad0024fc805c02e5ec002809c567300000c8054080151105655c80c008349210001a480680dfc240006080049d01d1a0808e5d531c01be08024c5000c8882865c01cc014629077000180800397029e40802e223e54007803645c003041bbfc00c24e7510006c08031db001ce880ac3b5020005603ac34033a05b1400014080578901595880224616ac00180801b7302c91c8002c6c220001c080c1ff0022c88264080064d019b60800e03430400069c0cb800464356240056,
  0x800773007bd080127a967400246c093401601555a4006c0821e2d00015c816e0da910002c053d280010080af2b006918824c08021a1015de08008080025700d61080700800047080015b074d9100140855f2b00012880940800ce52b16a080141f9078003662d104004208013eb004498800a0803a15000474800ec035a8005e041f0400b690281000120805bfd00e84c800608090af0002c0802e34937400f25cd080003408085a9003c48817631492402e80805c4b01085c80c60800035271e10803a080006b037d1c807e0801d23002e2080320d02a400460800fe9031050801e0805beb0030e4800e10000132bb008804606a01400560884bbf000020802e080e99500012c804e4f80480050080151f33a778804846b06800b408007d300311081ae694e8400a402dc7400580eafe4013803408c008619e28000400800551406200801a0800e5d06f95c8402,
  0x1b20400084080009d260658801a080f4bd0041148046080059f38d1c8800207c9b4001608044a5001a88801e747fb4002408027af049d7c80260821b8100014880160800833004a4c800e0800623003310800a08000e93885e4801a0800c0703e378804808059f300c428829e0937a402d20804c7f0006e8805a020564006cb0380c000c0801ec100bee48022391350002a08000a70800125085df5000c0cc15c005c08dd0c5000034803c24debc009c031f9c000a0801c99000ca8804808255730001f8802a080006d03efac809e084fc030000588028080040700655880c83f9668001608006ad002124810e0b5260009c0761880170080ca55002d08800424f9c00048080169300597080560800c310135c4809a08001eb1709708210282e10033c080028700bec8803608074b100414c805605492000180800049099b9080067c2f2c00ae083de710005388004080004721f600802a14382c000e,
  0x8077d5004d4c8024086d481000054803c08019a3001e54801a4026800048080285d00f89080460875f6b00006c804201abe000ba07fc44001e11b710005a080a1290018cc805a08195e90014e88014195860001c64fb48001e08001c902082c809c0800425321e04807a08000435f5000804808172e500013080c6080055d004aec810208011a500bba080c402af4800549c25b002ee4821e4003c0214a4002a01a56800080bdf6800fc0805f99016300803a08026dd00270c80ce02aeb0000615cbec002a028d90001609834f300000c8018080ada50067a4801a08012af03460080788078b00024087ae2b000028800489e740001e08121e10001d4801a080002f08000950675710532080417b007fbc800808031c30006648006080035b028ab0805e096e89f00000c80320859a7f00007080180816cc7001480806c0cbbd8000c03ee70017a052864021a08016f90062b88054,
  0x73f5180072083418f00051c803e8ed438001c0805585000390805c1db7a8001c028a4000200801c3d017c00800c08000ef04b278802809b63e300001880080800b5d06ac4880b208007370170dc80020801597000aa0837814b030000a082b3c001806791400b608011590029808010093c600018080177b024030803618950400b0087f39f0000ac8090460e44045a0801231002550804230665400141cefac001808009d902cd3480b4080577d0004b4801c087a8c00e4081c8c500117c801e0800517002bb0802433040800060572c40012050b9800ba01b41400260829b190000588012990df4008208002dd2051708068082d0c50004a081c2080cf9b00025c80c6182e3001fc717528001808021d701b5b8804a080308501f8f4800c0815ac30000dc804801b584016ed3a050033405c3e80018a4c208003c0802c570c2e808006,
  0x2c0dc0000608bfa4100003c80081ea9fc009a07d4f00006080038b00e6c4807e0861169000048800831bf98012402efb00044092c6800961fd284027608004431d897081a225ab5c005a080002b1bb3b8801876f1b8007e029964007208002dd15d008803c08017f3007b3080180d8e4000420800d0300197480740817d0d002a1c803ab36e20005c199268016808082150129f88108a7c878015c2970d000100905700050080252700e69080700800aa901aa9080260805a01000614804003a8b4002608000ad0800161021f99003a44b8fc000c0800a672864dc80180802f2909e2bc80080806785000fbc82d60a8920020225e4a4001a0801a11103778806a08afdef000024804208002a181f15081a60e93ec01c062dcfc00501e2cec0046081d4ad000bb8805c0800469288620804c0809151011178800c08198f5000ff08032571e440022,
  0x801877000dd4807208000ef012900801e080ad05000d44800e06d4a8000a0810c4b001d1c807a0cdd200030080099b002cc08036035a94002e104088000e08012b506bb94806a0800b99034608801404b0e000700800185055c8080440810e2b0000e880340800ed50020d080020800049bc225c8060097968100001c80180801517002dc4809c080074f00ed8c871e057288006e08004eb00341c80763811e000ce02252c001c080150503947480260800aab7aecc0800a080011902d12c80140ba6bc007808013690045ec804e08006530099c8800c0330e0002a080733d003454801608006b929aa20800633732c0002080010101efb0800631a1ec002a0806b9500d570800403af6800540840487000240801408004cd047b78816c08702c70000c0801e020c64006216abc0001e080010d0449e480b40803bf5014e4c80ee1aeec000ce5423fc009c04af74007808008050cecd4805e,
  0x80503500e69c801e08005ab7917b8803437767000120800089846a44824e080005904e970827a135a2c0044082924f0001548148c1e84c024e087f331000088806638d04c000a35f6880048080043f4cc8a880060800a99002a0c805408092830003e4800c080064dad55b4802c080d31500072480540ffc04002a252d48000a0b1f54004213074000080652f0005208005ab1dfa9c80fe0760f0002408008cb01128880040213c00056080bc990074a4800a0d81800050080514900122080120802c2302ad54802a0800a21001658801e080605300382c8034041c4c003c08004a31b8c048014086973d0000f48006c5015800041000043daa03080080808861008c0080540800dc7749e5880d08fa2b800b60e4af40132bf1d2805a40842371000120800e08003f10110cc80222badc0002608005ad02213c814e080cd63003ca880ae08821d5000024800208456c50002f8800a,
  0x23a3b403d40800fb30025348342080050b029020805e080017b92a1d4808c080f043000b0c801001cb6c00240801c190f9cb480068a48780008080078d15539880780802eb7016438805e08015bb05424c805a08e63a5000018801a0810b7d0009d4802a0801e490ee520800c023d6800520805747015444803036549c000608009a30084d8807441e5500010078c300048080564b0164a08024080005302d67880c20800293018f5c804c05d86400a2081000f00043880320feca400226bd7b0002407c3f803a4080141b218b4081f0080085d013c20837205d78c004a08009550066888010080014b027a3880120806b4100072c808c081284d002bc480a608033cb010bc0800e0800101080025f00e78d002833b13c000e9da248000c1d0120005a0836bc500061c800408005b30280a4805a705b10002a080017b2c4f8480320800b1b0094e8801c149ac0001abdebcc001c01ead400b0,
  0x8189a100071c801c08000e9080023306fd4500200801c4b05e114803401dacc00120801c8d16cdd0802a08010a5002acc802a1285080086080046300443c809a0800119547638808a0800595080060700693d00300c732c00320809feb00d69080400800f171848f0805c28b77800360b15a4005406073c002e080621d0005e8800e0ade9c0046236ac0001e08189b3000bc480e4080059f00daac802a3c23b8002408035dd035fa081100801139005c8081200b3b4004f60329dc02a208fb05f00001080162ffa84008a08003cb008910804803bdc000540800059080018d097309001ac9c2e4004e062cf8001c08171e50000f0800c01ae080026080152900330480041c1b2c001409d14400180800abd00295c80227bfe88009659ed94006611ca30002c02f9f8002a08001df53d4dc8076078a3800680801c1302a1588178053da8009835e378005e,
  0x11688800ac08006650d890083d205da7401084042bc00ce081bce30002b0802803a1a0005008237650001c0809c067838001e41993c000a08001e700781880140800bcf001e108012080156700b0448048080f01d000ddc801208ece8004808007cd031778800a04425c00140803c1701ffdc80183d4f44001608029750059108026140ddc000c08358f100044c802a0800b9b00162880fc1a2e20000a08000e508000f10476dd005a1f96c800181b7c38005680a15400428c52080036405d9c00be08000fb055fb0800e0a541c0060020b04001814f1740010023dcc00ba61d55003e013ca500006080026b00b12c8054080474d0003c48016080010d0207f0808008000bf080013304abd10028651b40000801ad100058081c931001b00803c2d952803bc97429000f40806157022ed8805c0b833000f00868557000050801e,
  0x82a13f00036880300626d800040803c1101e300809c08000b30777188002080204d0018a4800c05816c0010080011b091a648030082349d0000e4801e08004d50adeb0803806b38000640801f5100e7a880a40812d6f00301082280803095004f6080fc01d1f8003403d8c000320803a5b06236c80e408032e9005bb4805a0800e5d0016a080780805d1300377080ac08002bd012d3883b015203800de4ec9ec00281cd784002a0364680024081eb51000810801ea4ea94002c02bbac001e0d4d40001c0800257583608803cda3310004e0800df302a78c800c08002410b2a34805a080006105e4e8801808003f1050838801a7bd8c4001e068858007009dc98015e10a1dc002e08007570c56d080480800bf590df80813e080560f0003b4803208001a50178a08070080f67f0003c08002664f24003a0802c2303b448800c03c1b000842f437800260800167d6dc5c8042,
  0x80393d0083708008102d40001e83f9b4003c08006a10034e480580808f150001d480740858fe100013c809a0800a7f08d0c0803208007eb0dd03c801812dde400ba0bc258007e31cf3c007608000e301209080800803ae100203080280800c0731f380811c0868881000038801c0800cbb003870803808001c120bbe0807e088408900001c8288435bcc010208022e1002d508120080003b080004708ef11000c09f6c8008e0a0c30f00000c802a0592c8000e0801b65000a4c800a08004c102f358800208016690f97f48004848cc400240803109040164800c136a04000617ef20008c0801e89007ee88034030660035c08006470f9ad8808416e6a000be08054110013d4802a01b8100024080279b0bad38801e1746fc006e08018a7066ad080300801837177ef0813008a6675000030808c08018b30027f880460865d590000cc810e0244b0001a78564402ac2a4834000a176d900014,
  0x4e97d000308e7e700022026acc0008076cc4001e0803c0004c080111500a6f8806e081ba1300013c82d4080484700563483d4051a24000c27628c001e660b38004e08008331effec80a883057c000aa5e628005c19a6500106078cfc003c1eb5ec00300800301080047f015f9d004e19479000780801085017700803090e8200032100005997d99c8078082fed300037480a073f0ec005608442850000e08090080f8ff0003408022080010f080015b016a7d40300801349003d2c807a08308b70001588078080038f006028800c1658e00040559da000360817065001fbc801e08001a308003c70138d900381599e8002a08020ff000dfc80580800a21001c2c802008009fd008d2c801c0805c510039cc80060800059285d80803808003b300f550806602bde4002830e5a402dc08000d3080015101b96d040e080006b08002c50a0921004e080014b053fac806871f434008a72d4600028,
  0x3e7614001c08031b1097344803e080119b00a348801c021c30001a0800d2b00e224800a080042d01b1c88030080b7cb0009a8800616d88c0078019c8c001a08002690066c8800605e574004608014450259e080200b9c60002e080008907ff8c804208001cd0207c0801a0800b2944b81c80480800515750f8c803aaea3f80018080403f001ea880360813e8f000264803c0800f43000f6c801e5f7a98000c08005ab00df20800c081787900064880a2083c04003608016bd002da88248430d1800820297e4004806dfa400bc2d176c04ea080006d3e8848801e080183700dc1480142ca95c00340801c2b03243c800214eb98001c0805945008be080440226280012080006d0248e4803408000ef1124ac80440459bc0022080b687003180808008005ad00a78080160800b9300786c804408008f97a3c4480040b57dc004e080832d0001c8815602c244001808004250ecc04800e,
  0x8005cf0636f481f019fefc010408006c50025fc801603d8d800de0a908c002a3bdb580012788d2400120800ae50fcc60801808054910018f0802608051a700e744800a037cb0004e08695f30001a48062080472f001ff08052be20e400440c576e7000004800608001a302e208804629d33c0144080bb43003cfc801818609c002a0800fb307b8a080260460ac00be0800b1b001a58801a021bd40066041ac8027402c4f0006e081178b000b24819208003359a51f080700bf2b0006201b5e4024c3ce8dc009c23e604000a08009f7002388804a3820b40034080032b00bd9c80304c5804005c257e84002209656a3000030807e279804004e0947127000018803e080087103604c800a080138b017ef881520809cbb0022ac8010627a74017c01fad401780410dc006e0800061080006702a621003c3e9ba800640800bfb02e8608032,
  0x8000355471408006080133713748480d8024bf4001e08128d70028988014cc8920003c04db28006408000612996a080080220d0003c08025f90100288084127430003060b2f001320805b1901350482aa0807c8b012228821208011810030d48228080546b0038d4801208006491f766080221cf0a400180808215000e648042153408007408030df00c440800c080d15d003f388060080002f080038b0d9929001608114eb0007bc802a2c45b8008a02e89c0030081ba390003e480840800905af6914806c080181d1049ac803c6438fc00c8cc59cc006649d54000220800ec3000f5480620878c5f000148806c0803635000820800c0800d1f0b29d880883aa478020008003a1004948806608013690025dc8094c0d884001e08008bd1222f8800e080092b41980480366b1e0000660984e830000148018080095f01f84480c49bfd0c00300800373006834805a74314800a44bb920032a,
  0xa6771800080812dc1000da88120080036d2c643880ee09358ef00002480a2080006b0fa66880201923b80010080004705cda8802aa6467c00840844fcb0001bc805608000fb08005fb01b5f1005a080321d004fcc80a608059f301bb1080ea086226d00024c818008071590007a481be080116f0032e080060800f0d00245c80180801319034ce4802408011a13f158c804c0802e9300cabc804e0805e0700073884527107440004099f47b00000c8014037cc4004001d1540098080681702223480d6080e9690012a8803e7f673c0016080049d663db0800808005cf0bd38080220cfcfc000e74906000ba0db44c003a080284901936880084525b8008a0f8594000640755800221eb55c0036aecbb8010a0ef404009a084ae0100015080923678bc02020800dd300d60880da84c344002a0214a0004688016400a808015050636b4800808002a50058048034088e3c0066,
  0x851ff100022c806a0800b3f0826388014080016f0406308046029d6c014a0800a1f89e65080540800ac1004a2880027fea24001002691c005008003970278bc801808052c3018a648006083093b000398803ada382c00240804cfd00f6fc806e0800f290b2310818408023590c08b880060b05740014082d96d0000948022080020b076e9081a09d4110029e0746dc001a0804c4b00e1e084480800bc30339f080680800977991b80809a0808ee70011c4802c04bed40028080259d000c54800c0352ec001208088fd0001f8806e03f434004c0804f91000b34803e080095f00fde880045625f0001408fe18005860e8c8003c08000610800223067321003058b9c0006852e19000600808d7100037082dc0e3a68001e917d74000a080093501bca8801407e80001d42b6808002a0800da30473848238080040f00551480866c3da800460800aab60daac80248721fc0036,
  0x80025703eae48068080315d00167c80600800a210089bc807208d4c35000040802e2bb3e400023397a00024ba8c4800600ab938018408001f38352908302083b06b0001c480280801e2b001cbc8030cb3acc001e08000f10221a08066081d9b7000174801a08043e1015ee08294082d30100009880fc080040f10acc0801e08017f3000ab4800c0817d1100082c8070071c4c0060080026bd7f0dc807208010af160908801a08044090082b4806c488b64000a080399500457880f608056e701d8d4801808022390009fc803c15c33c002aa210200036488fac00300523ec0026080156b00287880221dc09400c80819e890000ec802ec5d618001808db4d30000188054080016109bac08006080197902ac3c803608085eb001ed8806e255a64009a0800c7301b5e881280c7c280136087097f000084814c19bacc003a081fe3b000150805a0816169001c2c802a08d1f802600807e6700b038819e,
  0x1e7a4004e0b9460004e5e6e5400ce3cb27803fc36cdd00010083cadf00069080ae08021e901542c80120800565680e50801220000058204acc02a08006fb03364880620808edb0003d4800a0800d3d2c04c0803001bea0007a04f18c008a35fc08036c081c8d9000200806c36d10800125d3f2c0022080b7950096c080180803e2f003f308020080ae6700019080a00800a9f001ef080260227d40040081196f0023ac803c080acd900b15480c00993ce500000c80300808ad1000354800c080452b00dcec804208000b3029c70803622367402120c7540022c080263f05c5f880861f89dc0006080aa71000370803a081fdb90012b4802008008410071fc80160801ec1002250803c0801df9068c28804217bd64003e081967b00020880ca05cde4004208131c5002fa08084082686700007880cc070a4000b0080006b080009707c6a101f60800bf53de054801e0800b15005b38803c080846500084080c6,
  0x805c77000680806a6eba7c01520800293302d2880280803d43003fd8800e04309c001208004ff01ca4880042f54d0005a1eae0c0042080007f0bbc388014228490002205ec8c00ae08097cd002190804a080059500e674811a0a2a4803fc2f653000280800071025320802c0264b800340800df35672a08018035eb00054057b580090080064d022ea8808c080241701ed3081aa0821e750009348046109cb00002835edc0034080010d03daac800208003a9008ec08004c78e8800240800125025290810a08364fd00071c802a080962f000ea8802a170edc004cdab9d4008a0905cef00001880420772bc013208001190140a0806608192590002c4834a081b0770007c08018099350001008002c503f4b08044080036d0354e88076084937f000384803c0652d4000208000df0800161018e010028080664d0137d080120701340002ca16080010080023b06b2088036,
  0x80001f080085f08e50102180820bc1000290812c609fe804b6085b2cd00008c800a5c31180026080b495000e44804001d634007460a06400100800a8515a8b480300a9671900000c800c08008e900483c803803a28c001208007c30075e88052080b2150099fc800c2a99cc009208015cd00e8788018086719300005880280821b9b0002b8800208104cb0002748046080364d0063a8814a080184d17c88c814a06660001da0775a401b20800ed10019588124a3032000923798bc00460818eab0004b0804e080268f05c22c802008001511c334c803a03342000660806f7d003ad480266cf5a800601784380018086088f0000888072081c6ed0011748094080006b7eca5c805a17d5b800980800f17004208802a494344000408001bb080034701b21d003809d594b00001c812a080006b0363488110080d74d000e98809c0801091027b50807808012df0ca6c080400414c000ba083cffd0000b4807231ba0801f4,
  0x80e0400464ab02001ac250af800b8080395b02641880065d4e540002023428002e080665b004b54817c02e03c004023985c0146023878000a01b56400023060b000520801bd700f66c8012080b599001338807a080ac37000214801e08006bb052d98800a08027d1067134808024a7d4001c08001cd0d629c800c08003b33fc12c8014536bb4002a0a1d41d000008806a1187340002100000b765020800a080317f0489cc82f634106003420800af300829c83700896a9300002480143158d4001008002f907f80c801e080006b05cbc8802008032b30006b88046488b2c000e0b177000180800fbb006f2080423809a4000a038fe800180800d87001128800208c4d7500001480220800af10015f080b0370190000a080adf900468c806c0320ac004a0807e2b001ff08076082204f00021c806e1e14c80118465348003602de640126,
  0x45967c0024080adf5004f1c80480800c4100125c801c08042d30036848078035814002a08002c5005f2880181e385800260e1764000c0801ff3005854819e08f82670000588282098ecc028808004a3da428c800409fe2dd00000c800c1f056c012872c8740040081e03100087c81ee020d580004080300d01eba0802009a43a9000020806a127794001e0805f3b000a50803632cd5400063f0138002c084c0f300008080be0a9c5c000608018430039a88030766d88000c08002d70a5780802c080269f03d708800a3c60fc001a0cc1a001ba10000491d18f4805037e334000c0800a1f001714817206c3f001dc032b18001c080006b04c92080420802c0f0006b480620801349015e18803a080069d0139d4802611999800342922f0005a08002b30229d480080ca0abb000004802e080667d001110807408060f5001d3880c6424b1c03b8080009701d9ac8020,
  0x20af0009e08000a70469948046086659f00004882e2080e23d001734802010c2940024daa8ec000607eeb0004208002e312a444801e4940300076080412100089481c82a63fc00140336ec000a08b3b0d000048801a08009eb0722cc8040088a5150001448008702304001605752800726cb0340002301420001e08115f1000e74809016220c001e080e5570001a880404f74d800384087280024080ff1d003f708034080207702092880d8080006508000e505a5e900aa5cc41c0088126c24053c08006bb00dcac80120b98a800060828d5d00022480160800745284c40801231575c001a5fa8f8001c0540f00042abb7fc008609a220001c1e8e080008038578006408005811706d0800203571400f408026c30674f48014089095f00002c8024121484005808006adbd9fcc81b020789401a60805a0d017e288096,
  0xfc994013c16fac4002a051c4800320803bc3026bc48084081a25b00221c8010080150500aa348032080043f2eb0b8801008002390113e8801a3b4ee4001e0945ae700002880480a56b2f000008800a04970400020800053103de080400800481a373a080660800dd30b2b9c800208006551b5b3080580801499079fe08062080794b015d7c8028080413f018354866008064c004a5aed98002ed13e2c00180800fb5001b9c803208049b50036588004080009d069a80811c08066f5001d08803408011690017a0803608006c518936c803e0c1688008420ed900034080644f01e31881a4080d2fd0089408008080f863000770803c080006d08000e368c1e9002a080349707be5c801c2100cc0044080020b0116d480360803e770023a8809a080018d08001d31109c500020f460000527df28c001412fecc0028089a78d00002480320bf78000ee08008dd00891c8032080004908001071d0741008a08010c90035a483e8bb91640006,
  0x23a3cc000608082330004b0804866efa000060808b5d00033c805c080112702326c803a0198d8008c0800119057cd0842a08001df010b848026081b7610000b0804c0886680014080111500c5b080160800265149a24800cd28d9c007e08017e90a3e90801804ba8000320801d7b0184f480846f9db4013632bd28000e035ce4002a0f7cd800340811317000210801e080166f0263dc821202d3b001840800139074748801213c92c0020051dc4001c0803cd102cafc8002080f0cb0002a8807008012970026588012042e64006e0800a9900935880483f8c18000a6170040062032c8000702578e005669da7140004080049d08008c30035dd005c8c729c0016080264b0a33c8808c157790000c054068009c724480001c36ebf80002059d1c00460801625057468800808000532fc6f88006247bac008874610c005c,
  0x2641200080080a3b7002020805208077e1000dd4803e0800b15009400801c05da98006c0ee3b0002c080052f03906880520818c9b0003b4800e1d20e8000c080dde70001408004080134f0026b880565c8ab4011220c658027208009f70781f4801696229800300818d8b001248801408006f709bd708028080116f21b10080020803ca70003c4800c07e5e4001c978b940002029908004c080f2f900519080fe080640100027480ea0803bad0007c08424080037300dba88024085e4530001b08006080632f001dc480302936ac00c004d6ac000204174000640aa0e800145186b0002a08052ab013bac8024080019108001a500934501740806917012f2c82d60807ca3004120811a237b84001c02d69c005c0802635064e74803c08513f70001048070123d4400480800425008154803c064d1c00623a8d48001608001eb12f33c801233c8e8001208002d701cd7c8054,
  0x80023303abf080660830433000174801e0800dc7006528803c032670000e080037300697c803c1dac4c00ac05ff6400180801d75002b8c800e395ee80016080008308001510211ed00540801319001d348018bae844003e08000e503c988801c08001913446a080b403f0a8008c08040a3004fa0816803eb9002dc0800d697406f8800c0800e2100da00800601bd4c000a1a28600020093da00064080038f0263b8806c080002f08003370a200100363d0ee40030080366d00099c805a019c80002a33321c004e132db0006c8fa6780060080016701828880420903e400180888cc0024080043f006aa4808408039bf00ae84804e033e280030080194504d80880060802c5901086c80081052ec002e049c800096080008b080014b1a064d000c08137530010a480680800773037c3481680800fa7001564812007f6dc046608007c30047d0812c1bf1380002080975100698c800a,
  0x800aab8588708072082ed5d00006c82ac03e1cc0030828e9400320800bf502891080ac08000d34528f8806205837c0054080169f003fc48010080089f00ce04802a0800a210043688080080003b08003f5048ff900b4403df0002808001390bbda08014320cf801b0080004709e938815006497800402a89b80014089b5390000d0801c029dd8001808008e100199880262d52cc004c0806c5500d884800e0801a4d02f608806c06c430003c17b4980054aef3b0006cb1cf980006179e6c0070064b54004854e5a405e40818e9b0003348036128f78002e05373c00148cd64c002219e120001208117ef0040448050080152900cebc805808015bb016b0c8012082366f000468805a0801619035ae4805c0aafb40016080232f021690800c080011b018be8802c08001bb00d400800a08abc9b00005480360800d87005880800c132558004a0801d7d18edec8022,
  0x8003056917ac80200663ec004808016e1015f8c8018081794b00056c8016117768006e0eb7e4000a0801ca30193988030026e3800320373dc003c080c803006164803408038c9038b44803e081b3530001e880be1a295c001a0808d290027f88048080092b0a48a88022146274000808007db04a06c81a20800043080016732c67101a431fb7801584c0da800300800557002a88802808020e711cd1880260807a2d00107c80581e3bdc01e208010c1407068835e080007105b74c8006316bc0005008022bd001060802e080210d0009fc80447c910c001c0b91540044080850900041c802206cee8000223bb8c001223e39002e60800833003d44805601cc280028080042d65a88880680800e17012b48801807b99800060802f09006b54809ca58ee4002a081cd6f001930802456fe48004c080010d08001190171910038088d00b0000a080280801795000c30808a080055d00428480f6,
  0x45ba4002e08000c10800277017329008c07d2f0001c0805bb1001f98800c36c6c000543ddaa8003c080032908006b900846100420803fbf004dc48128080042d1b360482206097d404e00800287960714801a0800335005278809c0ba920000408006cd0080588014b1d970005a080072702b4cc80780815d570010dc8022021f18002408000e59f930080061fc404000e611768002208009430b1b048002080079f181df0804e2ef024006a080015b0800551015d21001e080016f170b148032038780005e1bdee40038128bfc0006080314b0059c8800408047830048c0801a0803afd007a9c8028785c040080080006d0800101046f35048a08028810773b880380f13d80034084bf8f0001b080244069f8008c072cb0003602645c0016203f88006808009e30030f880be0803c890005ac836c644db4001a068d800012020e9c0018080361100246480460809c7f0008a0804e,
  0x8007e1019c5c80fe31789000060824c3b000b3c8084308eb4000c1dd7cc001208063d9000aa0804008009e30557a0801a095ffa7000014802ad28948002e0d47cc0050027e2c0004c69eac0050096e84001611fa18007407d1e00046027d44018e08002810ac7788024080376102b4508004080078d0098e8800c081a8630000f0802c0800b9b0289788030080a0d90011d8805a4f9ed400760b2818000c03efa0000208002a119786c805a08075e500ff38807601a27401380f7e2406fe0a9990001099fed0000c3dde380008a67548002208007cd005cac8068080305500f1b4800a48a3e0003c0a4148004a01f624000a08018c10027c08026080078b0064b4803043f28c00de4508a8005408013ff000ef080f6076f34000a888e7000442cc4580064029820003c0801f1b003e288032,
  0x801ae30015c08038208d9000043b68080024080031d013f808072a2e3940006080c4f1000330801a082d149000544802e0800199634200801213d8bc0042081ecf7000c78800e080282100182c8004081e4db0001ec801a1a8900001e08025cd04d5b4806408013f9000b1c80360800ed1063870806c08033eb0009d881e8080048b0112b88528080038f0051f8803c9a32e0000a1094dc002a0801a69095628805408003b9004ef0801808647ab00006080200280a0005801d190003208265af000134808408005b300bdec800408098b90044f480680806d0d0005a48028080206500231c8018228a1400089a649c0106080001d08000ad84915100060248f40024080048b063ef480ba06c228007805ae8800140800dff01a95080780801b9d0206c0802a0800b2d1f73fc804604626000560800d2b0072f48010d8918c006e0800757b5d018805e02c5a4003e027380018a0fb2440540,
  0x800eed070eb8811a414b9c00760831fa3000168807a66ae4c005a1d61b000a8080080500280080720801d411a539486c60e9dd000281a1840003c495948005a0801b3107782c805a0875881000060801e83bdac002a298dd0000202000c000a98b3380012b4e04c0008080055d08008150040b500fc0800be915589c8004041d9c004a084decf0001f08006081d527001804800608029ed006c98804e08003c782ba8480340801f01002e2c80126440700018080219501ea808030080050b008520800c08023d505f5f8807427afa0008201d30401c808004077f5b04801ecf39f0007e5f9c7c000c0a5a47300000c801208003fb0054d8813e068bec006e0770c00040080189d1b72c0801e1a9bec005c16111c010008026ef0114548086080d2c700034080d808011d7079e508354212818006c08000836401908012c5b924009045236c0046,
  0x854ea50002ec8052082db53000138801408012c10053f08006080128f0612ec803408096d3000b94801a080055108e9e880ae08017f50116548010120dbc01f80803413000ffc801a26df5800de8c31c4008409d9e4001210000d3325640822801f9300024054728006a2a6b04001a0597e0001208024430006ec80160800061254c70801e09dbfc00260801f39001fd8804c6290100042079194003630924000369eca240024080c98f0014948024080101f0205bc80d408001fd01a8b4816808082490015948148404dcc04c208018eb0226388078080018595b638801408005cb0072208048082ff00040145590005608001a300cf4480040804bdd001a6480360ff030001a0a4cec00960808dad0006108046080f1370008f4801418ff6400ba0a0e8800841c3a2000125b19cc0034081af9b00057c803c1aa0e4004808057890129cc801a,
  0x8a10b70000848008080089f68e6c4803a080002b080002f15ae3100244a11080012045b04001a080150b010fd080720802d89068e7c80d093e61c0134083887b0000ec801008094450025a4805a080222102e7d0800e080030100568c8070dc1f0401584b74e403a808006f77423cc806c024974007208001f30085a8801002a5b8002a621f240066be6cf800120803637007bfc802aa75ec000140804a7d01a258810608047230015b4809e09333d900001080168b33d4001e08002d72455f8802c288d7000067ed15c00f6082c0f9000578803c77e66000ea080b1bf00197c803a080083f00bf28807a080061700c46c809a22a310004808016550041a081da08017b916c4c48108080e85100015c80c0080109317e0bc80122b6c08030c08b482d000060805c080203307a2888004066060006208b1bc006c0800b6f002a1c8012080049d17d760802a167bb4001e08026ad005870802a,
  0x874a1900008480c047330403300807e05000564839c08003590315e48008a857740064083b4770000fc8030080b8270029f4804a08085ff0092c0801208007794c2de4800c0806c7700937480060741580018080e8db001a7880360800373005a2c802a08026dd05e628803c109910004e08022090016648022080041b008310801a08116ab003e74808208030b9001cc8803e0801b411d3cec80c60817abf0002f080280e65e0004a0aabdc002a08026d500210880100801d5d008c2880200800c07002e8880e4082382b00041080184ac620001808008f9005150805e08012c10163a4800c0800b2392eeb4800e080010f06eec080420327d4018c0804fcf003afc8246080155f0edc5881f00351a80006080322901904480fe08011ab205e5080e808006479a902080440f0088002e08018370f9ce480140812d730005448046030ca80014080fa9d0052a0801e061f3c008808016e50a611c809015b2d401fa080b4c70097408016,
  0x9be268031008117370000d88008081f34b000148803a080077900803480bc080107b03d4cc807208006d9018838803a080015166338481920804900080b6387000180638c000a8080690d01f910817263d494015e08058d3005bf0802e080016f8b92e4802a200000508000975825a1000c036648001408000ef0d2b208016094604b00000c805008013d91052e4803c08a15bb00002c809a0e5e78007808053f300154881e208093d7000c1c819c080089f002a8481fa08063050020d8800c0446b000e4080189d008df880520597540036111fa8007e080011b00cc2480c816b91c001c080294702a834800c08000ad025cec8014080029316d8fc8036027158000a42441c00080203740030080085f002cec800c08025ab0598f4809c080e04500013c80a008166bd0002dc8038ace48400180800cb50021948022080550d007fb080b002473000220804c0f0004d4801a0285380084035ed00016,
  0x1efe6c01904880c4006e07c018006a0800be1006c0c80180800fd110685480140811fab00094480307af00c008208005934572a880320712e4006a0800af36591c0801a2c4bb40058080013d0aebc480620e0ee80028082285b000618801436c0e00054170d98001c03fb400008071b10001808063f50007008018080045d0477b0805a08006070029b480e808024410012fc80c80800e751936c4801882ee3c06cc038dac015008029a70079f4801c08062ad00024c8018080326b00125480ba020da8007a06d6dc0016073ae80006082819b00009c801e6847b0002a08152ff0003fc800e01e560002ed35aa400b40d947c000c0afb6c000608100c1000468800e08003d108003f1005cb500c47690d4005005dd6400340804739000e4c80200f7fcc00a0082971900054c80382b59d4002a08030850494088070091c2fd0000488170,
  0x810a4b0000fc8102080008308000c501d809001208181d500054c805aa88d30001e080009708001a3045445000e080087111b2e880469f46bc000808011ef008b24805408050e302aa3c806408001c13059dc808006f394000ccc7124000a080e3e1001aa08062080139f002a14804808017b300149c807808033350047b481140812e9f00224c807811fa1c016c675a2c04be109d300018080014b07aa40804e0fcecc018041eef4000a0802ed300c57080620801ddb00fa4c8076080042d01a5e080300800053276600805a84f4ec002c793b4c00a0081015900455480420818d6d000270800c080521b001ba880e6083260f000064807039ef3400384dfe3c005a0801dc50116c880522a1fd400200800be900a79c80c60804789000b68807808009f701e488803a03c024000e3a688800c00803e6304f7f8802e080013300c3b48018080163d05fbd480c60801093333fc0822e080510d003d2c802a080017f056d308386,
  0x370fa4000806b52400a20801421018170810008000bf08001cf0b77510104350ea80118080aee90008e880e60aec7c00360809f7d00374080184e6b300046080028301911c8110b54654003a0800923010050803213615c000c031d6c0022080022d080071f00d4110024080207d0160f881da06fd1400e46c93cc02b805ae1c0006138a500008076420003c08006556dd9d8802e05702400861cb80000480802ec3003170812a08003b919efb48116081c9d300055081261b004c001810c8ac006a082ff6b0000608060080017f3cf1e0803e08787a9000094801c087f4b100003c805a08035d5004c68800c1c4fa0001a05a8a4011e1702b000145beb3800cc0819dd70002508108080092f00b12080580882aa70000f080200805d4100e03080580800d8d02aa8080122149d400fe114ca00418a37550001808004490d0b00815c080164f0188b8801e,
  0x23995c009404c6d40032085c100004092868003c0800c5b9c8a9080120286a4000c080227f001524809c0801ea103839480060800d4f022710801e080010f05bd6480320800b5d0deb508040082b1d700015081080802719003600803e08016db06253c801808002d721c16480ca08001d305514080120a7f34002a3481680050080793f004d08802208000a70c249c803808053b9000f148078192274005a085012f000370812c04b988021608003d163797c809008010c1139a24828e4bffb0034e036854000c0804b3b00c1848058084becb000054802a08a6d8004a247724000a08001e7063570801e01c2cc00240c48240030080568900219c8090080a65d000c848024080089f015f6c802c08b4bb700004c804609c00000780800d810b3af0803c132eb800800229e8001e081e335000104800a080047f04a088803c0800d87009ab0808a080062f005c04839e15718000be,
  0x60a60000720ea854004c081402f0001bc81c8138a44003003b37c003801ff2400242bea1c00184b304c003c8aa0cc007e0800ae73fac2880a0c56b38008c04dc600018093aa1d000010803a2f81340042080010d0ebe1880140b467000180800ffb0333a0820e0237cc02fa080eef10002d080260408740024ad1a3400180801b2f001b64807c0dc0740066b7952800080803b390376a8802e08036050005c48032344a280016771f3c0014080044300f6f48066515d98003c0757a0008a32c4f40072022be8002208005fb080061f004285003e19f118007c081eac9000150800e79f33c0528080254b0054148222cc770000060420a4003a27a6800086080f56300010c804c5bc6a400020300e80046122154003e087b29f000110805261746c00180800209192ffc8020,
  0x43ad8007e0805dc7018cd48040d608b4008c0805cbd000fbc8048291274006c05bda4000a08086a70001c880540800a7b0025b0803c080052f00568884760284d4009c0803cf70007e4802233b190006e02e8040004033bc4005a642f48002a02619c001e080020b2514a88030080492b000be8803e0800905411f0480485b29ac001e088b40000c717808002213812c000c084c9b100003c81d008cf0c0012038be800060801f9d003914800a08001bb00ea7880980800fe922b5c8800a080170f02ef2c812008a474d0000548038080079d00243480040807271005fac803e0800565bce49080b80800a130bd7808180113b8000cc2ea2c8031408000e5089bc0812a083413b0003b4803c08082d5005f048002080024b21895080400801ead024930808c121888004602c01c00080800ab5009d9c80300802ed300431c800a01fd8800620809ef50029ec8042,
  0x800239164e94802e080014b1df8b080240800a8b04e1f8800edb5764004c08003a90f7e3c80060800083080009d03220900200c7838000608014710ab9f4808472ca04001608c3d4900001880740b74c0007e0812d55000224800a080019100c09080b0083a68500023080647112b803ae02534400260c45e000409596a0003073bd80004e08000c5018984801208018671aae40801e5315dc00541cf47c004e0abcc0034203e70c000ea1d7a000a60a0bccf00000c801a12c820004816883000600226d0001808023330007a0803a074694002c080025153795c80ba080c4b7004060801e083f1df00035c800a2184f000260802b690185d48006058ce800180825f4500018880700800bcb0cba48801eb6a2c400080d0b04001e0db5e0009c080b989000d58801208007ed00edf4826208124b100210080aa32de14003c0d6c6c0006,
  0x8a6e4d00003c80320800c89007940803008007ed0144e0802a02051c019008008bd01d2a48048859e84009834531c00720d35e8027a82a1b400024917d000285a82800080082d80002e08019490059348138026b74003eab5af8006a081ee57000204802408018b9001d3483800aec2c003684b3f0001208013ff188df480c00800ae700aed480a616a1c0002a080c3d30001ec80e4062214017005c524000c3ca0b400b81ac1cc008a0800c9d0029e88008080ad5f0023c880340849add00003080380802fb3081940802402d9f800060dc51401662362e0004257a5cc00120555a80006080089b22c38c806e080aa830002f08006b51504006408033eb007d1c8038080ad450001f4808e08006790038708380080166d009530855e0fd5dc00100e16fc00780800e5971edf4800c5a38f40002080144d010918801e,
  0x245f0004e08003a900cf74807622d7d8001e0800a9900d05c801e08005cb00ad70804a99fa4c004c0594840086080164f0073d8805838479801a068628802e6026124001201c5d8000e08000e50e9dc4804608001517f4b508002081556f0000d4805408e6f6f000034806408006df120ef480ea28618801d6224a4c01a223bab80062055a8400824aa1b0005010000e30405508018028ae000a00731a000066761f40018025884005c0902d4000449056c00067d58780026780d1c0364081a4f100074481ee08019b500c538801e080035b0291ec8022080044300f138800c3bc310000c080314b062118800203926c00043145bc005c0800bcf00238c803a08009fd01bcc0826c080148d0118d882460bd52400120a3eeb90000088022154df40012073410001e0199ec004808686150000248030,
  0x2fc4c003c0800125053afc8072084d04500003080420801c450e00c480260800ae7001a20800a03c0e400980805a9d00420480b8073194008a084f62b000108800616502400201db56402e6080011b02ca00823c0800bb900410883824e165c00380803a0300040c80221dc73000324bb83400580803a5b03e2ec800208004191e7a7880769eb70400080801a4d01847c80344e5304001e0800d01002f58805a080166f00a9ec8014080098500975480040801cb71c8abc80380800209056af4801208001f7bae1a080720803f3d02806c80ac0802077001074803608005bf3902588050080562f000c3884ba0adb14000e03d86800640800167992400802a04f65c001808017b30a2a5c80420c14b8017008006a3004be8821408011810773108018100001142ef40800208000b3014884806408000530800095751e6d000c08044bf0047948024080018dbb19dc803e02438800160835c8d00015c8026080792b000aa08018,
  0x8f008b000018805a02858400480800d85014d0c8014080069d797584801608066950007e08050025100004e080006142cfd48018081f6cd000214801c0800ffb00231c801208099f100d3688068080251907b5a880c4080094f011580805408000c108002ab028d59006c257a00052a09422c00580814e1b00011480aa1d3ed80172080013303e6c4809e080022d015ab8800403b280002608015f7009f94802e05b3f80048080ddbf00421880365a9144001a0b4ed8008a0800115267254806049715c00240aa6540076080026b006d2080240800283015fd880bc731f20001c08006550047b880d40808333000700804c08002650800755007159019e0800a6f76b69c8170080199900323c81ec1e80540408041e9400a608002a100ef8880183022c8002c03bf50001eb0b28c002e09ac98005014e9780012080fcb5001b4c8028080069d006c24802604d4680028080094902ccb8801e,
  0x8228c700012c803c08004250174e48080080122900306480705803a400c6039b58000c0f8d900008bb8220007c0da5f80002077cec0046080077901fd5880a847c8380014030860000601e5e4000a080090739ca80802070abc0004604f3bc000e080243d02333885f40833c3d0000b0820412e768009008051f50069888024041e400012080bc03000af4804608000b504e270806e08045f50230fc8088080732b0021b4800608012c105b87880266139540016081732d0004e08012080012518a6ec807a0803b1b001fd88028379848001a08001a316e89c801227ce2000160807019010eb480120214b000b40807b3700094880b4080002508000650d98c100c006c84000180800b2309e2b0805001e7f0033a041fdc040a08885f70000388036080004704087c800408017410135cc80500fbf44001208003cb01b8f080663b1e84018cb7f56c000a,
  0x80094f003ce4803805b4a400040800d1f05f5448024019b3c00140f69bc001038b0d40006080015b11ce2080180800425058590801208006d90c908480081701ec007c0802a730066548008643e3400100805bd500162c81aa0805ebb0009c0805a08007db03e1b4827c08014cb27ad9480f208003a1080050b00deb102bc080201b04603882280802c9f002ce880142c224000121283cc001c0bba1c006e080007106fa18802a02f95c000c13ffe4009c08005e703163c802a133270006c0804d5101b4b8801256554c00520800a61014370803c106968000cb537a000140818e6f0000b8800cc2c1a0007207becc001607f8f0006c080142f0082f8809c08003df07d70081c80807f43004290806e08065f300440c84440801aad01c52c811e045030008c169958002ab73cac00480801d3f03b5f4801c0800a3d003c3c801410d1dc00483a2a9c001c,
  0x86932b00005480aa0837c9d0000e8800c08000290800101064a01040008008bd004e00839e080096b00472c801c086ac99000114801e08077e9000b70803218f2bc003c21b33c0064080b40d000dec8054100614001a058fd000280803b3901278080420888e4001e36e64000740803335000758801c1eb3a000241f4b08002c08000ad0800241027d01002a9e7244003025eb3c000c081ebe90000dc801c9f8064006e0807dad00d0a0800a065e440006080005902f700800e0801e2b00101c808403288400be08000b5080010f24efa1007a071cfc00880f34740146080007f080015b103bd1070208003c708936c80360c692000760bd6b4001807c83c0008047c9c001e080163d0acc1880580805dc70163c8806e080023b08002d700724d001c08061550034d480022f0d5000121b79b4004008008a501e7ec800604ff8000243e1ee8007e08000e5012f8480361c1250004e,
  0x8279d10008748154082a155000c54800c08014b103b2a4802c1af38c00041a2bcc006608005e700717080080e08600024082d2f500068880400800f070040c8810a0800d870012bc802e41bf6801a408000e3018ba080265c5d6c015a056820001a725f2400180400cc00648d693c004e080166f000b58806008198e90012a880140ee190007e080004f1366ac800608007458b7c48800a0802ba3003714802a03b340004e1b777c006208071510002e080340801b55121b7880c8080484702f468859a080013d01351481da080187d001f00802208009ef061d1c802408016c306420c800608052a50279a8804e082191300015c80140800a67021874801008001a502a0b480362974c800080807c930002088040401ef8006202828c001c0247d4006c08000a708000d361d035000e08004550124e880a613e0b4003e02f030001c080169f03c3a8802a0dc974004808012530010ec8024,
  0x7cbe2800060815073001b6c805a0815719000708804e024204000e68ea00000c20fee8000a3c2b7400060801b9d0d2078806e0821c6d00017c80044440cc000604d23800540800b4718f57080800834ac90004d0801c08002ab00c8288156080066548e85c81b0205d0402e4080ba7900726480ea080042d082db08322080112700585c802a2c7f4800240800779021ab08066080002f1c37ac800c080018d01f5e48012d291c80044138c20001e4bf1ac003608008dd3f5518801e1d40140016082f7df000210808c74ba48004208000ef0503fc805aada980000c3861080030080ade70003e882460879f430000348006080541902a250813060a05000020575b4004c0a466400300804f070015b480240559140044080d53700361480420800833072bc0808e0835b430000b480b40800089030e94801edabb000020080047f01f94080e8080018d0410d0840a,
  0x80035b0bbbe8806c131980000608013f93cb4ec80760801cc904987880800803b71002cd8801205b3dc002a9efb10002a65099c00340800ab50162b48026041c4800466757d40078113184003e0804bf102de5080100df2f0002c093188000a19b54c0086ce5aa8004058e1c8003801e21801800803209000a5883186a544801200800de7085d08801c0c35a00020080672700f8608016035754002c086f6c0016080aced00069080180805a0101e240801808005b3009cf08042d3407c004408044fb011464830001f5a40054052984001c3bbf44003caa5b24002008004190b113c82b808021d7000d34803aac009800180266e8000c080020b08ab40803008004c11df0a08096130c44003008020a100102c80200806e45000574801e08082cf009e788048020f680004080026502e5c0800c08001a30832988018,
  0x804729005afc800e08013670036f8801e07b0f4000c895eac004604fc980050080ab5b00819880241baf30001803488000241e809800c008003fd0416988012080033501e3ac804e0818cb9002758805e08504c10000fc808a028ed800b6080244d02383c80c40927c6100000c81b2042730001c08016690073c8803008283d500067880060a299c0150080026900e484806808093730003dc81d202a288019a60de34000a0800223080026b05b3b100120801ec50159cc803833fac400182ef03c000c0801b2f024f0480d0029c0400020800f070027b0804e2a62a4001608026cb0348788062c1d1f400040804e53000894805c105254003608011470090c8801608004c1003444806c08028670013a481e249741000640800e87276348801208000a315906c80240812ff5003cfc80860941c6500001080465f31540458080724301034c80ac978e6400a24663c800b0,
  0x80246b0022fc801c0896e4100006c8002080681101201080100800be957ec70805a0800a9f1a92bc800e3d7b40005808000e50800209035191002008006fd002630806a080006d2a993c80c80800f6b004eac814e1e23d00074080128f037ca88004080a76b0028e0801e080242900b7248024080ae7100657c823a08000b50d73e8816a03534400a0080f421003aa4804208004d5009810801a1b5c44010c01bccc002408005810800833002a0d0056080068302347080940800a7f7836a882582c236800080610a800120800b99008464809c04166c000a4d5f980068376e680172080025702724c800e0c75e8002a080161900340c802429adc4005210a0280048031f98001208018d9000b6480263183c8002a0823419000db480de162158005408080cb00c11082bc068d7802580b87e8002a08017f30d571482e208005d5020f1080201c5d900070080404505b170800c08003fb003fa88072,
  0xc861400e8100004f2425ec82d0080307105e6a48252862500028a83dae400640800ffd3c02648056080022300d6e8802e309ef4000e080065b175400803c080227500a838801c0801c0900459080060806a2b000e64800c0801fa5000a14805c42277c001e08043a5017b18800608026ef005e1c80a6080112714dae08024082fd17000078804e07b36c00320f795800480801c8100ec1880fa08003d7049b9c80bc080c1970008ec81ba08000490800265094ae901e203e46404cca1967c000c41b944007e069498005a1393ec000c08000ef08001b702916d002c1bb3bc000428d3dc000e4c9330001202a9f4008a084956d000068801009d9f8001a080082300265c802a085d12500013080460800359012c0c8020c150ec001e2cd488000a080152b049f8c805a030540001a029b1c006408004a35752ec803e08514802ee04fd5c00a208000a7053858801e,
  0x275c40008083dfb70004648040704d5400120800f17031f3880725fe17c00261320e8021c081cd4100034080c00802327000a40818c086c365000028806408006c50e86208030a8d80000380802c77000c708022080a5a90084848042080246706940880ba0800ed501c7648008081d06b001b64800a0800377021e10802c0a9a75b00000880520204240030bfd834003e080003d08006f10432e90100034788027e08000e51a47dc800408002770e966480c8383924002a0803e2f000a7080602a391001e48167c800800513b8029e0af0bc001e0cfe7000065800a4000e036aa80010080655700bb688014089f000084080d709000de880340ba750002a01c5cc00600800dd3139674808a080008308001f3147a39002c056750001608032170101dc804e08030cb048f78801e11145c00b6094f1fb0000208054082825f000068800c08001c10b6620802a0801f1b1364a4803c,
  0x8001c100c588800e4fe18400a0080191b010adc824c020634035c080017508002cf00d8a503660645a00054080042d0779d880100877bf1000078800e93b4f40040080013d07c29c808408003cb02dce4807aa858c00028080049d11cd9080143ab1a8002eb3286c0024080f86f0000fc803c29e29c00320817eaf0000e8801c0800cc7021e708020080138700199080422c18d4001e0fd9d0005e0800ceb0b96348014038e6c02200831e8b000054806801b0c40096027770002808003057565a0803e01f63c005e0811b81003c18802c1129100198080052f0040608046084342f00003c803618a8d8010265127c00aa02735001d433ed98002a0800b2305fe54801c097644003e0802a4f02cd208006bdcbcc00be3a6a28019e096d24f00000c802a01cb18004e084bdc7000144801e35b71000480813b6100072080122e8ad40030,
  0x8000ad080089b018561000c0804771000388803c4aff500028b99dc0002a2adb84005404c7940006784458003c080003b08000fb13b0c100123264e4000ca850940008021334004c5717ac00142b01e400184adb4400ca08179450007b0803212f2e4001214d4880006080551b00077c80220801a210975a880240ae4b000560893f190000ec8028478a34002408001c9041c1c80300470dc026c0808eb1002434804804856c01ce08000970800107037bf90396080015b080028700edbd000408013c3006804801e080002f04d98881041651d000061bbbc400040aa744700000c800602319000b405e128002c12055000060900c4005208001c901b360803c133cc800300800ce30082c8802a0800c9d0097d48014583dcc000a08013570019988044023410001202005c0004068c1c00449da33c0076094710003c,
  0x1ebb800180800985111b58803201e38c001201b770005208f51400cc0801cc902b08c803c01db7400540807dad000d74810208000fb01653080120803f7900dd34804a03b4b8003408004a900489080720822147000324801a814ac8047214a51c000c080348b00264c80120801115018648800c08001391c2ae0801e0817add0003cc805408088cf008b8c80022c24c8001608012bf004ee480240529740042084480001e0802ee70006b480440804db100847c808885fdc4019a0801499034028806a08016a90050c480060800527074568800835cf0800ae0389d4000a0806f83001968801a07a0ec001822acd4000a6394e00042044724001e080110b0769e080180817a1f000450802028121001b6080a7e30021bc804e19ee4801c60800cb901a5bc80ce08011ef28064080461a4b7c00181c64940080495db402c2080017b7ce90082f0,
  0xbe364003a2475c0005a0eb35c00c0080207701f32c80060801da7004680807e08622db00017480381558c4014e02ad98007e072c540242080760f001538802e080dc93000fe480a4216eb4019c080006b08001e702d0b5032a030f48003e080629500089c80a05b2564001e08004ff1d2e908024174d08000c322530002c01d818004e08006bb00928c800c635eb4008808cc940002325a9000242ee268001e0800347080065b009225006a01d2c8009608086a500291c807808005fb01b20480740800a670026d480ac0802e6f000d448182089745d000058803628ad04067e055610002e150324002a080229d00948080060b31fc001a0fb3c0001e0214ac002808ef89f000054802c08265f9000164802808c0b77000054800c08000e5115f4480c68fb9f8000e02c38c001e0450d0006a02415c001e80be00000c,
  0x669240062cc643000ac0db8e80054080002508001bb70d971004808018350010e080541528f800500849e8016e02f8b400d008022e10017c48140d72e5c03420a7158f0000088208080451302daf880060800371071b14802408008a50ada24805a0800ddb0741c080ba0810339000dd48002080480100a3a8800604e10c00488238040040082715b0004bc80ae0801fe1020d3080780800c830400e080de080395b000f3c805a08003f50daf70803208201a900026c807049ce5400020801c1900fe4880063d7714000408003b907710c800e25ba5801062b5b4c0098125b5404b008002ab08002dd0333dd0102080009d08002f5058b890070080e22d003e28803ea142240024021bec01daabb7800010034260004e02e614003c0801159032f94803e027bf000a80804ce700c880800a0ad9dc0006080238f004260808a08026c9000e64804e48c8d00032080e63f005b04800c,
  0x80004f031bd480166b63e8005a01995c029c1d3ad400169dcd7000c808003010ed40081ea0807d1d0002c48212d28ac801540801837267de080081010f000060801d7102e934803610ee980028b4e0b800aa0800059080092502d4f5000a01a160001a080022dbd33ec8060710aec009c080229d0042f4808208003730103b080480805d0b006de0803e2ae71400c608022b7017df8801c08002b3013920800808099d700c1908046089770f000024801850d2f40008671524003c080166902a134808e08003f15a2250815e01ab9c013e03351800f49b09d0000683700c004811cd840224081424300204481980a5b74001e0d0b40005a5b9984005404243401f2037a00002208078970035dc802c02c5dc0036273728004c08007371d68e0806008003d709426080300d7c4000120800d4f3f9d8c801e0804ee900ee208036,
  0x800305a7f270803042f290003408001c95c99588072143c4c000208000e91e316080660800e1702e8dc802a08005e701a800824077c68005f4035ab8007611022c003263e858003c086859d00007080340803707010d28803008082c7001728801a081173100016c800a08833230000c08042080176310fddc808c639374002e23f4d80014029c20000a261c5400020800e350eb2b8808e8d810c00560364c0001c236a78000c083af2d0000f0807208a750700009c80a8080163900366c8416080136908b270808e92151c0090235be401085734bc0002081def1000140806c01ad2802aa17de64004a0814ebb000100805e08001f306666c804a08000df080063d010d31000c08072c7006e08808a080d235000f44803c0814129000724801e057bb00028080149f148f8080120800cfb727914813423d164000a0820a25000f60800c08002bd011d78804a08363470001c48030,
  0x800af3001b6c804e08000b50800101092671002a501414002c024d64001c07490400060806fb50024008036081165100411c815089f8d405420328d0004c0801eef06277880020800125023a04802e0ce5f800d408009f50016d081c61bd644004263e3400008085e5a700007080220800293005c4c807e0807d9f0006f0800c6a92a800c2ac17f40004022b0c000e36da5000060806c2900052c800c0804879007cc48022094488000e08204cb000be48036080066502c140801c0800089046c0881160802e0d02c60c80f408001c930f84c83d46c41bc02c8076614001e02a6000006080032908007510065f5005a8111400044080038f0084c8805a2b021c00700b589c00a23833a000120804561002ae480260801fbb016f1080280697200002776f3c003c7240ac00460801f7b0019c8806c5276400006d65c84000e2884480024,
  0x222840030a122840012080000548000080020e2774000c14f9140064080b60900162c80080801c73000d7c802a0802309003148803c08017b30023c0801024e0a000a8080095500b550802c08303e90001a8803c08021b3041c008012080019100931c80340511a4012208011830da45086ba02410c0046367350004e08005f3004a7c80420808c47004d10802a0fb2d40080030e2c0064080968f0080f4802a080008b08001f70268e1000c040a2800020802c3901a33c8076080d265001d288024080029302ed708084621d08000ea74814002e0800287148110801e08011c502c574805a22dee000141723e800344ae5f00006239ab4001e08001cd00e658802c02d9d0004e3f2a140022080013908001bb013f51003213b164003c080ded7001c1c803a0801b9d13758080083f33b0009435cef8002a0802d4d00e31c806c0800709004bcc802c080cfef004b1c801c,
  0x9fab30005a041f1c00623033380102414314000c080028d0680ec801c04f83c00140f8be4005408019ab0010fc801e080009707e908807008005f30343f880723cdb6c00500803aeb000b5c80540306940010080036d29303486181366ec01e20801a17007f58801634a19c0066080088300444080264d7ddc0034030b1c00140800dcd00f0c480127fd74000160af1c4013e0806917000fd8800c08103a3000900800e08e91850000348052080f3d10012c08008213d900016025ecc00801f0c9400540801b2f0503b480303349c4000c4dece400660815221000ff8802895c2080030044cb80030080082100214880865b4d44020409d297f00001483c008024f7002134832e072978004e0817acd001b8480321730a800280800c6d3fd998801e0e9f94001201d448001e08003550069b48026195ca0002e,
  0x8009555aff0c80306777240008080122300b054808205bba8015208a99eb00004c808e100003d278aa880840856c59000030804408000bf080043f05291900647e57c0004e08015d7001d34801a539410013208e2e6500001481fc0803cf10041f4802a48b34002960803bad0063f4807e48216800280800419414348806e02404c000608004c7016be0804e0cdbdc008a0b513000280803109004920800808001eb080026900f3d10042037d44000a01ec1800741dfbf0001c27cee80038b7113800b8080007f029d188122094144001e2b8de80004080010788209080e608022e10012dc80160802527020fe8807862b9c80044b6b64000b208001010f65f480e004602402bc1f81ec021201a60000be24bd54001406b614004e0800305043ac0800c072fb8000a080495500264c810e192798008c3efaa0003aa9d61c001e,
  0x801df9001c70838e0807e9b00954c808008004072201fc80f608031ff0164a880540726200034080bbcf0007088008082a095000a48807c0a38f000606e5b300020029f9000280203a000540803edb012738800890e88801200681c8013e0801e7104046c8034050eec0008080310301069c8010044a54003c0b64fc00b427e52c005a1621800030082848900006080421fa1fc002c08007b5332adc801c08023a7006dec802c04a4ec004e1331a8021a080088305427c802c082f7b300018481c67419000096080157f02dc84825406c5440108082523b0007248186082d8e9000130801e04483c0004080033d11daa4801201a838000e064f34016c96ef9400660819c55001ab8802a08020fb09b0ac8066080048bb40678806e080c9df000c74809c23e9840046080582d000348802c05603000580811e1b0001208008d643900022,
  0x5a2c800240800805100a9080042ad1580014026d80003009b53b10000208012080b81300044c8016080065b0126f08012080008b08000df08fdcd00800800fd90aa20c805408004191b7b3480e408036f700085c80700803835003924807a035198003c0802291000b30808216e9840056080708d009740801e086059300008c8022080422904e540803801d830002208002951cc4acc2242d2164001208b78c50000a080407b96600044087291f000068802a084bcd90000ec806a080023b080030100c7b10140571b1003b808004451af580801208001c1108d4480440951d40064080751f001974814a021828005a0801f75014004819e0800ae510e2b8801a14140c007c0581ac005045125c002408003050048f4804c0800b2d0662f480240800f9503c30c801423d46c000408022730b2164802c08010b1028c3c800656b100001872a690002a0e1c1c000c0e9b940268ab303c0002,
  0x8007ed0528e480c8326254000419ddb4003208a5ab10000e0800c2571280030c799880006081462900014c80900800e17011a148028080136703e49c800c080016f407e8c80f808132cd00038c811e0804a6b006fd8828a081c277000394800a0246c00042b46f5400180805a11000414802408001bb4d3b2c801801be1c036e08046e5000f9880ee0803029025b0c803e0277a000a80ced1001180ba72000080800cfb009850800c080078d05a5c8800a0801c73000834805009c5cc000402d57c00360800617016f508006485934005031aabc001e4c42b8012a0800aab008a3c8024b77f5c001a080427d00288880100800047303b58800c038520005608d488500001c805408003770051ec801c33e42405ac08001cd0d3c4480063f0ab00002080033700a604805e184e90008c05df08004208003fd184f0c801ea02e1800460818ed500012c804a,
  0x800101080010f3f8c4100140a6cf0b00000880968df8840028080364f04779c84d40806bef008cc48006027dc80018080c01300211880024a7874001ec98218001208c9d4000608004e1006b18807e03fb7400120d3cd8003c080085d0b9450801808001df03b180806008013d50010c08006080afcf003f94801810603400a2080259d0166c0800c04b8780012089ddc00822c9700005c019868002a10451c002ea39b48005c3f12a00012295cfc0034496fa40056390db8009a08735400bc0807de90001f485020810ab7000b28803e2591fc00040b3a3c004a05cce0002a0d60dc0058c622d40038b7ce14001089535c00a413fb74022212a1c001e4080321501fd28802c08007bb04ce20800c080294700bed8802e042f54002a45c7c800304f9278003c080004708000591617010072,
  0x2192c000a0071d000026080349705f98c803c0811359001304801c08d71f700003c805c20233403a23b11d8002a01ed240058080a5f70054b4802a9517b0000e17b06c00281b7d34004208003f56ceac080bc080004308006fb05c709003c08008dd08263080be080469d000cfc801411302c008e01df700060db3b70001215a7040068080b82100083c802e080040901410080660800a3d098e2c809008048070024fc80240804633005eec8080080064daa56648150080e80f005224809636340001bc080014b03f80884441000005b2c000806c08000d30148b88144576920001c1f8c18001e0803bb90006cc800e0804aef001a50800a0800a810028a4800e08001a30095e0809c080f20f001078807c02f9700060d8a8f000060488dc00120803eef001440802006e7800034080033d4635a8804208000c708007610192b5002a3aa34002a608042dd02f70c8066080024b3b14388174,
  0x8000111f0200803e0a66940096080078b002a58808e08007bb00395480920aabe4300000882b80801d5312b3d8808235817c00f007f02c010a2170f000f00802ff90352f08090093bb00042080081500b1bc8046d13b2000f008000fb080015d012fc101081263f0006e08050c9011084803608008bd11b0b8800a035d2400380800223009d24802208c3341000060803208002d777e51480ac080059f04383c801e658b78000842a9180016b2beac002ab8d598009608009f50045cc849a0838ef10001b8818a080524b003a1480622370e000062a8f240022abd6b0005c080746b0007488022026f4c00366c7f38001201e0b40248090507f00004480ba08003a100f500800a080020b080050901b775000808000ad85122480180800fb301e584803c08395750000748028080026903189c80fc027ef4006c08032ed000bdc801e03ab18006c08001cd61080080c008007e17b4c808020,
  0x8009fd00453c80800802a9700079480340804b1f0012cc80aa082c6810004d080123f87d4000a0853eaf000348802c0802f83001a608130080005908000b30a674100d80800d6975fab080140805a950033c8801c08011453c5f70802a01a124000608003a9a8ea30802604709c00ba08034a503a5d08012038e4c00304a31d40052089eac100001881dc02681000244dcbb800420803fad0013248052080095500684080800664400018080337900259080e408f0c800661bf8a400c608005cf01c49084bc102b68002830cb88003608096ef00603c802477208c0054095e74000210d4e8005a0800869003f34807034430400120800b3f2c6eb0807801cf2001a6ae32e4011825610401be080041b0035a8801e080e837004b1c800408145e7000264802a26b1d000240553980032080025900a4248016025d58001e82185c00600803857000504801e,
  0x7e3298002e031d04001a0801e710048f8801c0892ef90000c08020042680001e080075108cbcc8054024ca4024c01c27c01d40bde8401745a0c7c03c608014e7072cf880160305ac00120893df7000018801e45e04c006e07c580002810000490a9e30800c08001a3055cf88002a1d05c0034096849100000c800e10c670003c034a68007c08041090052e08048080151f07c71080060800095080009d0f26ad005008e2f490000648004080023b01509c809007280400060800dd5146790801e0800dc70049a4800e080314b011728800a9d42a400140800089045b24800415042c001e0803cf705af48802008139970008d880242497d000e802898000242a71b8000617fb14008a052b18003c057960005c5394980004bb33e0007e1f7ba400d808000ef03ba2482a6080da7b002e0882be57329400a8080b07d00018c8018,
  0x80059f060b48803a0248f40006080362300a7e8800e6e5a54001e080147100161080820804bd90285fc801e080008908001011b09f1000608002570255b480600966840008cea8fc003c501214003a0800551041208800808003290800371022ef9003c08ada001140808a79003e98806a047c34001e080232f004e4884680807be9000498847a06000c005a08006c500a290802c109718003c03c620002a0802d9d00051480160248a0000c2887980026743ffc0016080bc830002108026080065500764c80161e3798004a080fbc50001dc800c0808233007b34804861fb4c00b408040bd02812480282b925400080809bf9001234801e080017b265598801206b6e4002a23852000340831f2b0002888024080017502f7f0800c28c788000808001a30556e8804208f1640024087cdb1000154802208009a9078d388008039ab800a836e5e8003c08002397fada0806c,
  0x4590e4002a08000250800083177871008a080cc41004c1484aa0818d450003788038080031d080039700bee900b4096b83f00001080d8080046901bb8080060800337038e3c800c08148ff0001dc800a080a0df0016388012080016f13ab14801256fa0000141be7c8002403f49000a608002c500558c80fc1b19a402964487e0004202731c003c083059f0003348078476ef400180800fd904a67480060800043057c388070080036d01ad188026080026b053df4803a08006ad002178803608012b30021e481284fc274014240ff3801d00800e35001468801008023ad00d9f8814a3e5bfc00080801a0305be2c802ad1aa60001607ce9c001210fb30006e08c48f5000014800a111de0000e084648f00023c803a1d1db0000608013c30768b4804a08406a900013080460dd2a401d6d9e3c804a80800d550a384880740800257034a808162080e13100182c800a7eaf0801b808013ff0020c88078,
  0x4f9af0020803a080001a028fdc00042af08400620808ce300038082102ace20001e08343bb0008d4802a03aff000300b49100040080062b2d8c108090365cd000668051c400300807685002d0c80b4080063d002c34800608193970005d08072080015b62e20c81a00800ec006c0803ba703fc4480300800269019334823a08007db002260801c08000355538d8801e34d8ec00840807db70006548032080003508002bd18ad8100ca20d1ec003e085ef1b000110800405cad8003c07fef00042081f55b0003548096080b5010006c08006080036d043a94801408000e966380c8004410a0c005a0e1e7000600800cb51c2e10803090eb50005c2256c800a2134414000c0cf84400403dbcb4005a8ad78800fe0e936c00f60800641003e00804008003df16d88080e464c00800c0086b1cd0000a8806c08000e5661f20802603337c0028,
  0x80103d0d2bac802a3e6aa800da0b657c002e06112800540800137080047f0172810098080044f022cf082080800f0d002340818209d18400480807a5700054480480800313080084100499d001c273aec000c01c62c00b404956c029c99f7340082080588d0005888006080085302af3c80741828040024022e5c00b20805c1d003828804a07078c00280a3bc1300000c8006080085f0043c88098080616f001748800c080068340fa308028080045d9eeb0080120800f6b003534802604cff0007208017d5002894801c100004f0dc26c807a087071b00008080c6080c2110003ac835a69004001e008022b7069880807c08311330002b88042080006d08000b314fbbd001a0803c1700257081d208001b1009d44803273bb08002a542624003c08004430e6174801e0804603020fc0802e08001f70b850c807e1552c8003c080048b0032d0806c08021a1003c18800c0bb5000060080092f10af40809643bb4c00c2,
  0x6564c0152080654b0002f8803408023350c68a08008081bff7000370807608014b1003ec4804a08038710015b0802426bd780010080079d0f508880c20804705017974802808008f946a64c81ee0a1117b00000880f0bad958006008011391e3338800408039dd000db080300803c5b001d10801e07847400480ba3fc000c080004f074a0c800e1dd1f0000675a65400406079a400f208001eb00eec083004d3cc00016905f4c006209109530000108004080029561be28800621d05c007e09c2400060080001108002090e10010072080bb09000174806e08005cf003140814408006df0ee5f88078036cf80064037e00001e6ee1ac004208cc4000600800dfd0115808066b2b1bc001201fd10000c08000c13bc6e880060800d8d1021bc80180801fff005a0c80602d3d5c003e080006117de008022080079f02c9648008080031d006e548012080a1350007a881567dc41c0028,
  0x1ad31c000a0801079320b68800208294890001848070709bb4002c0800b1b09f17c802a0800fb52410588084080642701855080d008001cd015db0819208000df18ff6c81aa18226800c80ab8a33000008824050e4f80030c59228004e8a64fc00164ef180004e080068501019480183a269c0008080016f03a0e480520802f4b005700804e900414001ecdc758008a02a1d4000e0801f0f0047c88006182a04000c0803607013454801c080027703744c80b608020fb06eef080a805596002560b5b3c00d8080b579005574806c1698fc009204ecb8005ebefa4c009208018ad047878802a043abc001608450950000a8807a0881edb00004c8082057b100042080161b000a8c802c094b1c008a08002810178c080660222c400101a8e0c000c0800329025c14803c080467f017544805a190a10018e02623c003a0801e71000d8082ca,
  0x800a990d8cc0823c080058f003cb8814a0815a990013f481600861075000234808636eff8000c09a33001ae9b0ba4002a0804e5f001260800c0800d85015f788032080ae9d00023c8054185dec00280812c13004044805c0997dc004008002e3009e9480501a84ec0018080b5ab002fa480d629983800241cbb70000e02471c00a808022ed134f5c805808000fb080011904b33d005a01d160007e097ba5f00000c852220b6e0027671115c00020612b0001665568c0026699538001202983c0018035194000a41a510000c0801a6b0543d880240875c430000f08078a2c6000054153eb80014080102101a330810c08001674d590880ec0801e89175dc0807e029dbc0006088b1d50000288018080373f01b4d8802808ad50d00001880442303300078376fc00030a8ce6000b808001bb080024b00b491017c080003d043d38800a08000bf0bbadc8074,
  0x800aa9131430805a080642102175c801a08001b70149a8804c059cd000060801445001b6c801e08005bf27b20880ae080139300417c80500ed524025e0802921002e908004080cb35000c4880180800d1f005a4880141fb7300036829bc4003401b0b4003c080229100081c80121c4a60003c165a3800fc04e69000420841c770001a4800c08011fb00180c80663c9018006008023530d6b78802a080187d02e4948012071f7000860800b4704471c816208004cd003bc0858808000df01e110806008005091abd5080b802af000062081ba39000cac8078080011b0479a4801e02c1b000100800b9b0020708042080a57700045c800e4b6c10007c08002772309b880300718680002560cb4003468175c002618b0c000880805f7b01c9508018081fbd30003008012085cca700003c80844c1cac014a30e040003e08067cd0021dc80760800ad9006a088026083af690002bc8226,
  0x8008ad00b1c4800a07e7680008081919b0005c88004d774800036795954009803fdf4002208008db006960800e2ac5fc002e08021c1030c18803208002c505129c8082732b40006e0803a4b00046c80400a8dec000e08013bb01004880460801ddb0171b4800208021e9000ba8830a080348b00090c81140816fff0005ac82d608000ad39b19080a4080115f080e1880b808002f900838880801b19a8002808007e10062e88014a15ae0002220af24003c04242c02360801aab06c818801c0366c0001a08a412b000094803008034690064e4803c080082700744480060409a800040800dab039ba0803c08009c7032688801208003f119db74806c0804dcf0221ac808c080025f18ddbc80460804b43006468802008038e303be4880480a3b58003c08027e3005e4081ec0807ca30003c8853a1a9bb4003008022e50e84cc800401a8140018c04c74000caad2640008080220300389c8022,
  0x80855d001cec806802cf2c00c40724bc01ee202228000a0a9cad300000c8056420118002408136e5001010800608115e7001fcc804608063b300061880445fc33000dc0dfc38009853fd68001204ee140046080025904dce8802a05e704002608013f3079148802208052190230ac80081e9d94003c08004b1327d6481ae0801693000a50803208009ad396c14808e0804ce70009f081020f4efc00800801223361f4c813817f23c00960800a852dbdb08022d49a9c003208002f908003a1004d39009a080008919ad54800c02a06c000802f624003408027b301179c801208032e90015c080140a98bf1000008802e082260d00009c809e0802a9700970080340765a8007808006a3003df880500800427029578854a0392f402480ca8d8100000480a66b6ce800147bf7900010080364f00dd1080242b7a78000e057754003a080004308000950c6f7900260807f150001cc80c0,
  0x38000037bca308014033f58006a084b0a100018c801e3d67b80026357db4024c08060e900add4800a081cd110005a08072080baa3000f6c8060082036500099c82120800a630478888210666058029a081e865000c5c80220800061066fc08020a8bb00000a0874e1b00003c800c080457f00066c8024083610d0003e4801e08002c52c18d080420c2e74003045ae3c000813315c001c01c64400660800013d037e880120868e1f0001d48006080368b001668804204266c000808049690007c4801808051a1002adc804e08002b3012688808a0b6d7c00460852a8d0001388098907fb800180800185022e68800a08004a3003b7c806003d11c00840804717001524801e4494f0008008000ef08004250171b100480814065001120800a0821e4500026480aa042b48004c0872217000060800e4053340034080008b080040f01cb3d0032080220f0b6f4880120f97dc00528f661001946ccab8038e,
  0x4848800520800b3f0029f481403f3e8c00640823fc900047480309d24ec01be418310001c080f781001f08801263810c00a20808f8d0028b0808a1c212c0110080f3770062148088080bd8b001c8c80a4085812d00005c800a0d1af0006059265000505d4ab0003425f0080032080024b008b24805204f7a0001a0ae0940054080031d00484c81600abaec012208000df08f3c080ee581ff400063eb608012c05ca000032085672b00012480f4080060700f0e480088c35fc005404348c0072080016f0553b8802a0805957007864804025e06c004a41a8b0022008003713433b083b652b16c00c650ed08005e36c7a400060802965002fd0802a0800c0701958480260401f0009608013930bfbe48154100001d41e68c804408018b900142480be0800a7ba56048805c128680000c080402b0019a8801c02e7700030,
  0x80004708006b9061161000a080128f00fef4800e08007c904a4b0802a08000a7080014b016635005a0b3128003408006f1021540804e01a1e4001e085278002c0804bb3000cb080180899b590000208048106b70001e4b6824001c0804cfd0110ac801a1044b803c4080a9fd00036084ee08306fd00006480480822f490004b4809632af38000608018711b298c801605703000185488200008080082107e230801c08007c300dbd8803c0801bbf0131a08032080d51f0009ec80040803c53069a448086605bd800065dfb0c0064080244104b864807208016751568108006080982900608480a8549c54004e054df80068c1e15800d66f1e0c001e080065b00450080980802ec100c850821008006cd34b3b0817208016af197e448302123598009608001af18fc948034080044307c254800e046c48000611678c0018061f24000408002cf08005c90095dd002434f23c00300809bdd002ab4801a,
  0x8094f40004080052fd2528c804e080048119d148802023f518000a0433a400d208053f5000b70802c093657f00003882fe1ca58c005a0807e290011e8800e2f49ac001608000c10a50008012a4b464000c080046306147c8008080a6b500068c80820800c07012090803c0800a3d0059e8800e17665c00489c87940078080023b00a55c82d408000f108001a501cd650194086911500002c801c080038f044c64801e08000e9011e6881ee0801b9d000c648004080548f00429c8038080183b00548c80c608002cf090c3880e205e35c002c080102b00647c80300824a3d00006480d60800065080016710fdd1001a0808eeb000fdc805a0801669001dd880220219fc0014080493700031c80c408004b1280e24801e08001bb8482f881f808001e70395b8829a15efdc005a0814c630005a0806824a0d0007208011ef003544827a080040f017448820408005d1015570800c080004798f9b88036080395b0047c48074801d6c00360800eed007b28803c,
  0x1a4fc00980801c450e4b74800c16e84400060367a80046306ec40066ccaec0000e0e7224000a08540ad0001b080ba08b6ec100003c803008035710005c4800c73f1f40086080e0e3001af8819008012bf007218812c8839e000ae0809aff000eac803e08016bd01a9c880280805f770016f8806208002830425ec8046081d0f90000a88098080035933e438804608000530800565096c6d45a0080230300567c80500c8f3c00121890580072d44c64006a208e30001a080258d000fec807809e02c0004081302b000b1c80380803c85003c4c8024024f7c0004852b3400300805855011acc80380817e31000764801808006c00166ce358000e084d11d000044805a01b1a801386286a8021408007f7973950803204b79c00880803f37000504800e081b4970004a0801620ae64001a585340001c08188950002288182b83ce4017a4576f00012,
  0x9c5f0015408013f3007d888044100040000c08077c50098988028083a4510005e8802a08019492084348026024668000a0801faf000e3480241ff524003e100001387ece0800a75a224004e08058d30014708006083f24d0000848060080003b07abd480840802ba501ba14805005692400b4a5f3c4017a01dce002aa0d098c00ba0800119080013301f9f900560497bc005e08006070122d0800e08006f101ef448016509dd8002408000890d61a080c2080527300176c8268080148d29e1f4802a8abd48001208000a708000f10b04b50012734bb0001a080de4100064c8018080baf100040c802e0801ad705745081500800067080010d054ab1003008008f97313d080320817c4003408004550256d4803e01f3a80034118440000e0c3fccf000004802a08018b30027b080d208002dd080044300850d01ec1c3e1c027c048acc004851a87400400800b110020c4803808004250cdb04800c080159b23761c822c,
  0x80586f000454805e65bbd80032080125f008abc8046080147100418880080800a3d016fa8800a346df400182a5dcc00240ea54c003631ca10002c01ed7800e8080678501ff6880e6080c6eb0048448048080005310680481ba0805a6700e65880540a44f006620c4a24007e08002572ce69080160817ad3000474809817f194000a7c0bc0001a0476fc0046080119b27e28080020e2ff4001260b4f8007208c2d2300004480100248ac000e08001371e3838805808086a5000438803c08009f71ac9d080502e0e500012080535d0003648010c82dac00780df704004e0805fe3000ae0808a0800209a504ec80500800397d5cb2c80300660ac00420800de70175d88012251b3401a42ff69c00e8080a4630003b48086080044f9f5540802a080032b100004814a21545802082627580008080521900054880166149640050067bc402be,
  0x759d38006c0801cc9185130807e0800b1b008cc4833c0801253344334802425a13c007a9349a00012080452b00181c801e049900000603e17c00244f4d2c0040bf385c03980805dd300ae2c809a0801dd70172f8814408001cd080051101adc1001e09339c900000c8026070378000c0803c4f02f8608012081e72d000a3c8018025d9c00220800a6f031ae8809218718400300e47c4003401c134000e080ba55006200800c080296900a708803a08122d10000fc80a423458c011a080259f001648801e27e20c00b808001a50494dc803c080063d0055ec80360a1b380050080364f000ce88010080017508001f300a81900ce0ed37400360874c2d00002080e808043bd014af080140801e4d002c3881ba0800503b8514480b03f0d3404d808026dd004c1480ba08117ef0012f080140800aed0018f8801801e598004c08004191611c080420809cfd001f2c804aabad7800060801c7313ba3c806c,
  0xad70c009608011c5002d18808008008e911e5b8800408021a1002eb080860804e91011ccc8142c9f72002fc080011501b72880ee932cac01e20240f8001024d99800480af9c8003c26dc6000064eb73c00860804b0d0009c880d053a408015808004ff0c1c18803c0aea0000101f9aa0000c0803c110005b8801ad621c4003c0749e4005e080009555f020800c180000bd8391880302381e8008a080913300bd9c80480a05e40062080023b00f280805a080086900526c803a080127d003fd880680800b030083f8804617838c00b68ede30003008fd9db00001080be080122902ebb4806c0800773008ebc805408002a10ba11483aa08005b303ef20800c0808ad1000388801c08002dd01e9f080600c2490000e1b1e4c001e16c68800060801ddb03e65480a008000b306e814802a0800bb93912788018271a580026796a74001c2ae964001e,
  0x23a30000e081ec0b0001b480180800515024a9480060801feb01da6880164e20dc00ae03a9b0003808008db07346081a2080038b01457480020812cd90001b880840a42f0009c0806ccb000ab883d6110814001e1ad5100048080457700822080140d6e0800120804c0d0010cc814a080024b157e808016ba5574001a0800ac1004a2080040803a1502ae888012080221b00b34c80c0022314009204ced000100800eb7001e3080140803a130016d88102aa3e8400760802cef06a7e880960800cb90921e485360800a6f02d380804e0800119016a0c801c81e0ac006e0340d0001808007d384a1608024080119b0b2598805a08cc73f000064805808001fd00939c81dc1df12c001e080101f00400080100802419000d20802a08022e10162b4800c08044ad04ed74806208d070004602c19c001a0802fab0064d080d6280000308000c790bf7d407a0800427003fb080060800355073bf4805208004490a7820801e,
  0x80b70d00a448822e081e0070000f480c408000131026cc80061c4b68001e0802cb3016434804e080028100c780806c689fe8000e1033ac002408b9efd0000148022b27d0000d801d5b001ac08008050183b8806408051cb0047d0801a08008bf001db4809c08004b103873480a80803c9704c4cc800c08023590b00a48004080383503dfec809009e5bed00000c8048065f0400667a8cc8001206f75c005a08000890ad7008050c41da0004e35f1d40010080972b0058bc81520ebd0000700800c5f459d20815c040cc8021204cf24002e080015b1ba45880ec0782b000c47004b8003218559c005e080148d001f08812817180800700800ae76282d881ac080004904c9a0803a080416b001a9480740800dab00338c80220596400018080004f03b910801a0800d0103acac8046112890005608016bd002f54804e0800d2b04be4880060ea794002a080074f006c98807c,
  0x8da491000024801208000ad107d0080020800823005e84805e0426c00006080c64f002fdc806e080fda9000338804e0c28e6d00000480ca8ea95800180845a850002e8807408004b1003cb080100800edb69da70800e0b827710000048054080089b0030f480167e2700003c26f0e8009808001eb080046301a7b9002a87c9ac002e0898ed500007880800801d39005ff8836c15f8f003f00807a650003108006080016108008ef00a31d0046d9bac8001a01b944001c02cdcc00b608002e3008a8080b2080052f02dcb480060b63d000665369ac00120c9f600042080b8eb0001d4803c02e29c001208080db002700802a09cabc004e0800c839a33b0802a16e06c003010d76c00326d52f8003c887f80000c08f50bf00003880541981400036082a335000734801c8ad9140020081bec0010085fcf500009c8072080011502db8880a80f106802060800e0905ab44829a,
  0x8002690a0c20801e08116b900342c802a08011ef00501080423308c40026080021d0080008028105030003e18f3bc0066826b2800c60805ca700869c8048080010d018e9c816002add400c808004630042dc824008ee2c0046080036d02bc5080ae083111b0004d480ea080015194e84081fe0829a7100057c814a0418b000060800b3f00762c804e08002f90800355023509001208000250d06ec80142ada8c00760a7f70006608022b70035348036233aa800080800943172aa8801e08010690028248042080016700c578801e082667700022480160800ad9006ae0803208082430055dc800c096c00f00002c803c0802fcf00056c836408000fb082d3480320da84000122ca3d4001e081ff8d0014e0808e10b6fc003e0800259080061f00b8a90534080202708d6a08108080f155000f70800408035ef06f468800611ba1c003c0800f4d0068dc8006081b74b0001c8806c0a8120005608003f100ee1c807008005290032dc8018,
  0x8000250b48b48168080bb9d0024ac806a6dbca8028a08040430007e48030099454000448e31c001a080691701c8e880540313600016696da4000ec500180040023d1800240d3b90006e24e34400164c1e6800140801231004420806644779c003a080520003e080017b00a114841a2da6d0002408004e10688788112099a44d000024800201f9c0001812ba700112080909b0068f4802a422bf800260800305005374802808091c100027c80320801307003748806a0e13cc003c082d5e70000848018c0191400443b5a24003c0803cc700fe9c80166bca900030b55bd0001208006a3159b4c826c0802fa5031e4480ca5af00004a0086b743000040806c2d8d0800961d17cc00826dabf80024080044f0035d0803c080181d1afbc880020800d3f0068ec8018023e34004608a0487000018802c04cd200040,
  0x93afb70000208190080041b08a24080ae1195d4000e0800269030c68800c6266b000761842240008080042512ca648016035a78001a0800515003e2480160802af1011e6880080800503008fc8806408009d98d99f0800e0829dd10000c4808a755620016208148e70000f481b427f3e4000e039f6800540828b25000710801808030010007008030363ee000be08011fb035034804a08011810010d080b80800a5700b2e080200fb720005e7c4e2c00085cbdec040e08012711c07c8809402a09000ba06351c0038093e54000a080004f080008b05647900302fa978000e08004d500454480349c59940024080356f000ce4805406e36401f813ab44001a080ba250001a08030080062b045b808010080094f0173a080200532a00018512450002e204504005408011a525bf24836c0835ef70003fc805c0b1f640016093cb41000030800e080b5730004f4809c,
  0x1ef3c001e080017b013e48809608025bd000b0480e4080a83700492c80565fa5d800f608002c51cf8f480220803275004368800e08001eb00fea4802e080026b1c2a20803808006ad142df0804608028d5005ab48020228bcc02760800053080012594d43900160800139080048101b2ad05d20801b05021e98802e08001070c4fa4801808039010007a4803c08039af01ef24800e080009d08000e366f6b9002e1c3884000e08008e13caf70807c0800095029a48801e131bbc001e2c79600006039ccc001a03a0a0000a29baf40096133c2000425cef2c0008123f940082adfad8001e0802a550209948038080f599000124804c0801079001824800c084f84001e03fa50005a082bd87000324802008006d30aae7c80060585700084036ab80066080392500a7b4808208000b508e818820408028970287d0817a095bfd700000c801808005a702909480020a9bdf900000880180529a800701e1c9802fc,
  0x20329800560800a1f0042a4801603bcd0003e08f6e4002408029d700094c803a080013308e6c8801a081a6090018d4809a08003d105247080b60801c3d001784802a0773f0001e080208900db2c800a08140d100324081ce080029308002ef017365020608010930016b880a204ab7c001208007d3042fb080640844b570001c88080080003b080022327fe9901ea0816987001be480020801a7d000a70806608000530608a480d608016cf000f48802008000fb2c9bd881421e6d5c00560803e0f003088806408a8743000060802aaa7b34003e683510019002ec50003028000030800083523af100089cae8000b408001612ead688042080c433000c0480460816637002b0880e00a50b801b4080007102f16081b862ee50004608a200500002480a407133c00b8262c5c002a08019ed20c11880ce02bda4005e080e6ab000180802408000471803a8802a025e6c002408010a5288954802c0801a03007ec480a808020b90038548028,
  0x9b1320009008005db005b0080340804bb503bcb88014080191b08cb9080b80806511000900800e11e60401b008000b51d034480a815c1cc0004081e3ef00023480120802f4b02299880120800481019dc4802a01f950003610676400ae099fe25000018824608071330058d480ae080009d9b03a0815e0ef76402b66ab408004870c128002608000491770bc80040800e9b02e1f4800c080b0470002c4804408000710224cc8012080033516ce70801e2d7454003c9a8a6c003408bceab0000248024080134f02e10480140f172c00d2080da230063e081b4080017b1ebc8881da120f6c009808029650010f480360808329014248800608002ef015ff4802a08000c501fef8801008001a5080065b00b8990042080055105f094801a08009ef004c9080c6093f52f0000348096080299b000aa8809a9085a401bebf4bd800960800935103424820e598ec000061056e4000e0801d9f00c5988022080026905d1bc8006,
  0x1f1c400d80b6a84003813cf4c001c081023b000144810a0802275000a30816c063e5800267f4914008a084b9a30001888022080116303201c80ba08011f5237d80804a08042cb0009f4812a0802e0d022c68802608008bd0057d481ce0801597001810800a0805bf3002f1c801212d188004210097400082be70400243c717400fa07c428014c087ceeb00005080fa0202ec00c20800065035698819e0806c1900084480660800f432ede70810e080385f003f34800c02b7d400d008050a1019884808a0802443002478803808046270192388010a6f2480012080010f3d7a6c802c01dd4c00822e1b0800060801549066ad4800c08030910025bc800c023964003c4b026400c60840f0300052881080802b4b08cf5880081d17e802aac938dc00c808002571aacf480ba1342a0006c0800859005158809a08012bf0139ec803e08005175e7a3880a808028310020c88174,
  0x80210d043dac80120801b4f00b868806608001f7b3349c860008001e757b3f48156080214900354080203cd40000302f2ea00088080011b00d050800e080c8a1006634801008023350612fc8020083663500080c80a80816a3300196c8022080008b080023b0871810026a2835c001c3f16ec00181e000c002608001670908808030080038b02276080360801ce10383b480a608431800d42038c0001c02d0a8006e08024df004d54800625906000be064eb400060800065041a78804408000ef08000f14e257100780222a001621681ac0178258684001e05bfb0007208005b300953480aa0801e17006c58804e08c1a4005a08005ad006dd880d008055ed0004088114033060017c080422f047b18818608325c10002148004080316d02da2c8002080150523dd9080361b1864001008001f70b0bbc802a0800b65036cf0801a78ffbc005a2600c8002e0800595d48f448056080015b0534808052,
  0x1e44c000c08125b90002cc80420809d150031488048080205f00845880360bcc540004b08794000c08332290001a480020af3ebd00000880100809f2f000d68805401e4e0004202d6240036864d5000c608000e385c80c802603768800ba080056500eb0c8028094c2cd00000c8012887a30008c08a1180034593a900120084b94f000090805c08c4c2d000038801202b81c004c08071f5003c6c8068080f26900010c802e080037101089082f00803745003070841a0800b7b005654802a08003470b165880c6757664005e0803a2700ba6080302845800024058f6800145280b00082080469d000abc800211d6b800520805917000c848062081337300032081127c0a34006808cabc0024080138b0017e48024080022d006dc48016b564d0000605f874011a08f2500002080139d01a1dc806a88b34800181b8fb8001a01b7ac004c,
  0x801a4d002c6c80060806c65003d8880405558b8007a08382400280800d0324f50481ca080013707f730805a0c20f250000048006224f9000b8080a8b500054080180800a61891030802046421000100800397111750803c0808af1001518804e13902c003e19bfe00004029c8800143be490009c47ac9800640801dd7153e70809604770c0050080058f372fbc82c80800f530048cc830c05a2f401f21671780048702198000270794400542376f4001649c230003211bb4c0054080032941a404802802bfec009c02916c000808f81c0028080b56700015c80028d7b88007208009356109ac80a808058df00520c8046081693f000228806601b69c004408120a900223480240609340054110cfc003c085f7c001c08b046700003c80fe08137f50009f882f20800a810037bc85780dd624001e59f078002a,
  0x815d630004d880ea187814001c030e4c001e184530005608034690004cc828e7de5e80060080036d006628802e0805fd50002c48014748604000408009f732ca9c80180801e49001f74801201fc98006208010b1001a5c844208017bf00cd8080140800305025688801806b488010010004cf009438801a083406300059c80a6516dc800180800101387528809e08012c1004c3c805801eb0400cc080028d73f65c80447b1acc002466ac6c002808068ed000bac80f0029034007222c890007a076f6c0042d8cdb8000c914080003a08001eb0b39ac814411d684001a40de90001c08038e1000a6880028e1aac001803959c003a01e390004e96396c0008087cceb00013480180695d4006a08005ab104f40869e0804159001e3480068869280078080443b0017788006089a5eb00005c800a03f46800420865ec0008,
  0x8003cb05d774801a0800aab006668804c02ea10001a080098f048c4c806cad4c8c00185ec2a400120802c2f0383b080e45d8c18000c082d4bb0009b0803008046df018050802a080c49d00832c80480801b59000dcc80120800f6b0cf6e8801617cf340014080980b001384806c0802807001b1c808402d13400060b20880040056d1801641ebf600294087cf3100014880ac1e3660021ec9686c0012240040003408025ab010278803e1499440012080015b0108c8803a0811a730005dc8018046134003008000a308000c104a33503624391b000520800d3f165e7c802c08067370033d48028080496900060c80560806f0d0006b88052023994003c0d0e540006080c1e7005970803eb74ef4014402b72403161081e0002421f0480026072b54002a63e9a80016082924f00060c803008047cb000f3c80200800c5f003b1480160800c9100c2408164,
  0x90a808001c0806467000480804a080276d0022e4808242e328004408083e7002260829e080e8370001a482769834d8000c0a6260014a08000c508003a1046315029001ea9c006a35344800140801b830008b0802201982400060804307002520802c08bec8d000058802a08000df03037c801e08001d314ebc88004019d1000900804be502a690805a346a64000e01ea40003c622838001208000fb03e2c4802a0c7f70007e03ae7c000c01f324001c0f018c013a30b270004208001070dbcbc80340800119080018503f5ad01ec0800b2918ef94805c6c8f8c003c080062b08aa9480ee769d4000e408006fb10e16882820235a401c80f566401140822507000fcc8026080009503ca1080060d60fc0036080107b0050f8803a4b0e4c000e080176304a9d8801e080c73900320c8078080051766464c8054080186700430c801008006070f08048062258950000a,
  0x2045cc01f26ec6780034081316300087080148ad2980016077d9c0024080003d0d6b24800618469800680a3af8005208072b3005244802a08002e3080032b004f81003004b960001eb3723403d2084a98f000240800e2a1904000a0800641012a5080a8180000b17a840801e1e30fc001e0787f800a4083457f000800804e0239e40030080df69000e74801c2f3b44003802ba14004610bf90008c0c96b8003a988fbc001a082df7100029080104752300030d217d00020080a31f00cf70803c9cb998007e0800ae5013dbc801e064be000940803ba7001ff88086083dd7b0001b481ec0801b9101d0d483a2083049300061083beae4fec003e080b01b0001e880220807dcb00081c8018048ad40006213cd8000e08004eb0790ac8006043250001008b07e9000030804a080232911a2fc80160800097080019101bb710054a98f180038,
  0x60aec0002080097102af80801c080189d10ed688024080034706a200801e08006478abb44809e0801777001208800601ccf4000403855c000208003b90087708012080166f00ea34801208000b508001b7018129000a03ecc400320801c99028e108012080169f0049248018080941300f74c821408024f70cbc9482903cd534001605e248007a080564d02e4fc8096100015d01fcd880c6080202900190c811e08132f1000c00806e0825cfd00013c8034080060d0156e48068057adc00180c07d55000004805e080063d03810080062208fc0266c747b801ae44e86c00480834d830000fc8038082707f0003d48028197094004a083078100012880040816c0f000420801a0800095080010703f88d004c082b4ab00012c80020568d00246d12ba40112080130d0b69a0803e0346fc018408407f300006c802c081d42b0012dc80be080149f01a3e88008084c4210000c880dc0800137189fc080b40800c6101dbc880e008020ff001228816e,
  0x810d93000564812208021dd009ce080ea080089b00697c806408358c00180800da32293d4800c391a34004aa1ee28001c2c7ab0002a08013d90026c48018429414000c0341ac002a080003b0415808026080031d0c99648066307b08001c080006503fcf08068080386f003da080640aa8c800ec080022d01fcc0808a080334103ac4c80a63047a0010803783003a4780a2800400800a2142955880320410bc001c08014e700630c805a34b2e800200ab931b000008800a08045c70003cc802c080fff100016c805e08058c7000ed080260801c2b00562c80280800f4f022ac481441370dc009001a604005609382001000bcca001740804919002ad88012080028dacecfc80020803aa5005ad0802a0542fc000a0800223092118800e30e0840048080127d02c434801e08e580001e67604c034071a9b402b2080006b08003a90821a1013e08020890341348030,
  0x2ef4a400720803e09002950803c0a7a009000008800602080c002a0249c8007202ed8c008a0801e130c46c081360804289003234801e0210d8005c1bc3e0002292525400eaa169e800480a46e80050080009d2162a8803c080057702656080a00334e0001432f5e800400804f63026b9880201d03f80084080857b0001d08070080b21300033080cc0800af300ca6882640800a9783cbb0805408f0b80026080092f07361c84f6080139100d41080600800293017d30802a10000350f3cb480620254a8003c346400002a08010790031c4801e291850001e1124fc004603ed780014080094d01a180800424f9180018a50af8003213a3ec001e2b613800180509c8004e0805f99000d84801e0801b050069a0801221298c00480804be3007e2c8096080003d0701c0804608005e759de7c80a402a6ec003a0800017080002510a419008a,
  0x11b90400540878be300007c804025a3c40008082b72f00044c8084080099b1830d48178084120f00042c802c33ab34002830c54c00c008000d30c0474801a0fb88800185725e800040807e670026408014567508002e6d92fc0006d9035000140800e1d0010188084754c00003c080056500375880dc08000df080043f027d51014c5d11d801e6b73874000402dc54004e2f6568008408029050050408068080c01100013081ba080076d37d64c81da0807267009318806e08005a74c277c803c080ac4f000d9480400830d430008dc8014080097104ccdc800c080007f045cf4800c08008cb01e4b4802e080189b1ed740801a2077fc001c5842a4002608014e70033688052080080f0083dc8222ac66e001f81a91300240062310002aa3ed8c00500814a29000d34802a023338002a47b0ac004e07ddf8000a24dddc00020856e070002e08036,
  0x80325901ed4880341cd760001e080b3a5004ecc80f008225c50006e480423ed840001803b8500006080002580540480563d3af8001008001f702c628801e080089b160b84801e0801ad7003fc0803e10b0c4004e09d468005a145744007008000df04d76c83e6145708016c363450006c0809e1700ed18807e0801c27021eac800ca8366c010e08007cd00e8f88026080102100e93c8082080689f000dc88002055ab4003a08001fd08005d100b8e1019e080059f08008050033b5001408010e701bcac803408013ff0019ec800e080185502388880960802a8b00c91c80ca6ad26800263b768c001e0dcb1000060800d0307c6048030080100f12bcd4808e0810c330004988096054cfc00fe0865ed300004080a208016150a26ac80120800db743c1d8801e080039706d4e4803606f910000608e198b00002c801042c234004e0800bf5019158801e080021d199c4480ec02ea8c01cc083a7b700015c81dc,
  0x81b4300072080013311fe7482ea080aa350044f880a2163bf4001ccb6d3c001e084cf2b000060800e025c04001c080013d5cf6ac802c4d5a3c00a82a6724008812a59c000608030590018a8801e83db1c00062839800026080b1bf0045bc80900803ec500199c8088bfada4002a081ead30000f0802a08000f101875c80ec0800eb700a4cc81420800bb7005a008014038338003403a1d00024336528002c080035908004c7006731021401cb48030208128cf0006bc80823697e00086c80c5400d25e5050012608011390203ec81d4080617900123480040800f31020acc80180f681c00180801471002acc803c080089f0020dc80240800eef1f4544802c0800bcf001bd480120577d8005223435400060899b770000d8802a080007108002b31cb36d003c0804f7b011544806e080007f01f90080fc04700802820800c2f4d8cdc824008005ab008d0480120804273037b20800c,
  0x7a1c0003208408610003d4803002aa3c00286717e4008c0c942400a604f45802e804ae08003e020abc006601d110000c0801b410f57c880ae2ea50c000a1edb48001a08003fb2e59bc805a0800b510019408010080085908ade0813802e470005c08002090bdb088030071a58019808005b3052e68829408021f5019b40800cba0968003a083c3a10001a4800e08061c9019ef88004486210002a0802273001644800801f4bc0024646a8c002809883ef00000c801e4a2a5800260800107058144809408087bb00558c80900801039069ccc8068082f4dd00034c804c70863c00060800295011fd0800e080a74d00016480100e01b4000cbee1a4004408003df56f414802aab4360005806bc100078069000002c081f97b0000f8807824617800300801afb0049d8836c080181d08d58080ae0a8a1c005201c3800018,
  0x801c4509474080541e538800260800f2907f9548054080a2f700016480360822133000ad8805e080274d000984816a0800a9f0021b8834208039eb004444802a09c590002853bb00001e080546d00d7dc807808000ef0614f4806208008f9002ed0802a0801dd707fcc480b20800a9700b14882dc080003d60702080c808050030027b080b8b880600030080022d0315c0805a080a5c5007f8c80140289b400060805c330095c8802808016bd00910880a40801e710010c0801008bcc1b000060802c3db6580034060660003c11491800140800d2d4447c080125ebf0400b20800a63028a2882c408006d9d4385080a4080594d003ce8806cd81d5000a20902a9700001c803c1a12cc00060800269013918801e08115430000d48010080017b08004a3021e65001a3b6938010c18c8a001eeb4252401420800ad902cac0813e080050b6a8cb4801a0810f070003b0802e080303b04c9a4803c08000a701a58c8032080edf5000268804c,
  0x6925f8002c080241702ac80803a080048b1604dc806208003f50249288058089b22700001880380800d2b0247888166080010f06042c80e60d1b70042607bf0400e2080127d0aa28080321cfa0c002a081387d002ee880280802c59005bc8805625057c001e08397850000708034124ff800128efb54001e08000b50dc098811408030fd000720803c08004cd0051d882065ac13c00ee08000e503d2c0805038ac20001e02443c00460244c800020803707000cdc800c0d955c0010080332b0030fc80b4080044f02880c8026080735b005c6880220e8c44001214c58000263a033400720805aa1001a3083c02faa9002080800a571a3040802a080006d080013d252c9d00540800be901ebdc80027f6ac0037c9e60b80002080055102497c8010080028301377c80c6080064d01b5e8800250639c00340801915006834804e5c805000480809161005b8080567d99bc000a,
  0x2ce9800268146fc005e40695000120800abd008e44809605fdc0004a1d927c007e6e09b000dc4bdae8005c08001512be140801c02c1780048062dd8004408001391978f0801c0348a8000c01b4e0007808002ab402450800c4707a8009c772b60001a06cd840024287d6400300f5bdc00360a0718003c080470f03ad608046080210d0355bc81820bc2700376951624000857d39c0010112f2c0038081340900349c808201c080008a2315dc020a074118018e115dd4013208001c9039098802254294c000c2742cc003806b04400280913d4006e01ebe0001c080026b4746d8803e08001fd01c4bc8072080d1810007b88136087d7400140f4054004c34f92c003eb00a20011859bad000fc0819f250000d880f80dfeb80058,
  0x82a67700035c80547a6c7400220802d9d008130809cccd99802c04b52d80048080013308005cb00da490028080028300b1a880de6397d400c808005cf0036d48076085127b0001e080200806bdb01d02082da080206505b3bc8044093c7d50000148004409a94006e1c66c000301c0e2000100800b5d0156c08038112390007e0800a8500dcb480402ce5b400182ccdb4002c1278f4004c0af6bc00c8080afab0016dc81a804602c010446610c00a00979c03000024803e080132d0015d0800408aaa3b0000a8808c080038b0ea4108114080013904ed58807208067df0188a48022080004925d9a0809608bc83f000054801a080629b0002c0801e08018d1030c2c80540810c8700032c8010080094d001854802a63238800205ad82800be08029e3095e4481384f74fc02541cb86c000c04d64402fa08048a10116a8806a0a51a40018081317100081c80180811435000cfc80de,
  0x800d8d0085c0801c080079d0142c8814a08000530305f4800608143210000d880080801051002978802408008a5113b10809a0558b400120804393000438803c0805e21001a40806608078dd00516c802408b711b00002480980823f8d0000dc8054080565f0004cc8004080003d1a11bc801e0804e050014d0800211d71c00520a54c800020da54c00b808000c71b210c807e081061f00079880a411f9f000c408038ff0151c88108067a5801260801e2f02577c801208001af04acb8803e0e705c001e0805d310021108006b113fc0052057e40002606b2f40028080a7c900611483f60807eb9002da8800c080016107fce081e608004ff13059c801e6e6b08013a0519bc00600fcddc001809dd8400120819d8f000c50800c0802231064cd8806401c0b00008031b200114081245b000218802a081ba7f00193c802815cda4005c080971500041c80580800851094494807208000970176e88056,
  0x8023e301b864801e0800047091050805a087ad0d0000b4801208017a5009f78803604d12400020804d330031a8816c08006b9123750800617b23c0042080074f01f0e0800c2e0ae8001e081cd150000e4801208060e90043088012047a0c007a60649000220801cb500f96c809c080a14100362480140da804002808000f1d5942c8152a25ca800840802c1702945080be080029301c2b4824208021d71471f081ce08008e16952e4817408237e500009480e80800b577851b4804e08006d301f7408014080032b00602880460dbad400060ca38000500ce56000066de224000a08121cd0009c0806c845f28017008004d52c96d8801208010e7024f4c802e088e480030a61208002a0f9bc400cc514a4c00b01a0da4004e08164a7001640806a0800e9b23cf4c80360800a63004e00801e08000e900f81c810a0801777005ad0817417946802be2a5a7c001c084be2d00029480aa,
  0x293ebc008c08dac6f00001c834c8227d403c2052b38002202889c007a080038b00b680800c071c380034080248501f5008012081763b00039c8012080d43b005988800208aff4001c0b7e1c00181649f4003c08002a5231ce480260801aa719d7e8806608109c90053cc81fcc97adc004808070e5004044800807fcdc002a08009d91944b080363bc4040060379fcc01009e0a0c03022d6c20000403efe800241259d000a41e794800ea0577340066080061100543882a60cb18c00280457ec0060189d74001e08045bb01a1f0804e0803d1b00c2f480380344bc00280801835000b4c80920800de7799d50823a0804955000a0c80040800883025284802c0cf24400160480f0000698547c00ae0a6c080018cb8fc800b408017ff0338d081880804bf100ba4080a8d77b3000423b393c0010,
  0x46bcc80054080050300a79080ac290178000e0197ec0018080025100c6bc80664f2dc0003a08027c1002cac804208350f50002b88002028e4c00160991ecf000018803e081cfbd0015d4800a080349d000f18802c0800d7900b11080820820d5900032480240842bd700039c80e66678c800580800d8b00175880780d8408017c0862f9900010080dc0807a1b00028881e802aff8036a1a8f2c01a0082fb730000dc8048064aec0034080341906216c8018080a9b100033c80380800425008dec80101e8b7400120810715001098802c44d670006c08003ad067d68808a08271400043fc2040038071744008222d4a8006808000d31dad18803c80c08000101d00a00054b92e4800240804193001410800c080336b0360d8801e0802c4106228c800208039dd001538806c08009596935c0807205947c003c08031990625b480402de16c002a08000e906bfd08012,
  0x35848021438478002f608279f1000094807e0800d69008ee8803a0389f4004208005cf0145e0807e02f9dc0018080d8d7001e9c805c3182ec0012167558009a080010d080047f01a94d0002030460004c081cb9b000ac8802c186a90005808007f700264083c0106740009e08049e1005ce481300800fd9000dec80ec3ecd4400644747bc005a0802d070ac8f080080802813040b408016080018d07b3cc805cb99cfc004c20c76c002a0802c5701ca70804e08012790620c4807424dd140022080a63d0005b882c6080375d009c748018081a7fd0001e481de08002a10ac71080080802627089ba080460437f4002c080071f060764800c0601fc004018b91c003605f6e8003008003f558b3a8802c08011ef08a3808090080575f0234208070061f80009e1e7c6c01720800b471f4ee0845216729c00362749900006087150300002c801c07518c001a,
  0x804c3300664880a403169000040805761001b4880064e9a1400324a5028002409c6b1d000010801c105a08027c080d32b000240802a08003d100a884805a0803bad001c98805c08004812fbd00805a03e1c4004603ec40008c05295800e80802ba90719b8836c080000d21840080e00394c000540802285085708801e71dddc0048080045d1d306c81620196e8003603cd24000c0228bc00340800c5f0044f4802484084c001404a1d400160d1880001829bbf000380800b230459208370080238f0069008014274a48004e04f0b400041a7e7c000293f310000408000e503a6c8800629a5dc0038080012500c3148106145860007420c438008802809801c8ae1c080270021ac8016408049b500b77080120e36b4000642a1c000420800f6b01a1948058143844001a0801d870110c88018,
  0x8043f103797480680903a3b00004c804c080002532265c804808001eb03b90480380ab32c00241c089400103bed7c00680b4e840004080097101cc44805a068d180002080a475001c34848c1ba694028ed8d1b0006401dce8003e0618dc003a17b15800720cc08400c6055cf80018021df8000829b888001c080004308002ef03bf1100300822ab700027080380808af100464080040802c09007b78800c08005db2a31e080f00524400020080294700128080120a0089f0000148016080203301cdd0808007e6d001bc0800e3b020e28819808002510d6c8880ee0800773005f64808623fb60016e0800cbb0620fc801c080042d01bbf48002080e8790032c8805e0800cb50287f4809c080509f007b0c82c608009555c21788048080139d02ad1880280801faf0aee58801e08130e10006248044334d0c002202262000fe01e9440022080026b634da080c0084138300006080b4,
  0x800fb5016788801e060144000e121ae0007629f0c4004408014cb25ea04801c080acf70003cc8002080055114645080940801da708a828800e080103d0236e4804c01aeec008610d75800a008042cb0223c88012362874002a08017bf00345083fe031cac0112080b6290001b0800e8dad6c00700800cfb01c92c824008006475ffc1c813e080052913d08880540c80d0001a0801f4b02a86c80060804813045050800a0827fbb000abc801a08053150007a8808a35ef04005208009050a27b0806222e90400185265c40058080078bbdb9c48048080043f03054c802a08023350097f880305bb318001a3770840004080135d00b4e4803e080007102fe3081182d198000a80e283003c808004c177ae208382a73a6c003208033ad000e08802e080001d0b0a248042021318001408007f703a25080040ba738006805ed6800360857ee300004480420762880052,
  0x3c01c00040831aa500006c803e0802ec1001a00807e0f7ae4010e023f7802aa0a9f13700000c8056067eb800700804ecd036588802a0801df50115ec80c0cadcdc0062073d30000a080ec210030b480260cd0f0003608314b70000c480e208003e55b6da084bc091a72b00001880060804e19000b4c801a056098006408be5f1000060803c080098f00c138803007c0980002067924001823d394001e080025f025748802e39249c002c08023c5000724808866b8ec00140800aed001db480360800f6b6266c0808e080191501b7ec806e0fe948002a47739403a86c2e7c005e0806983000288803c0f5970006208006d9009d6c80340802fe70006b4804408c37c7000014805e1ca88000da0801f9d01945c83a8145acc00040800be9009f54801e08141830006a88080080244d00f98880220802a65008664802c080994700032c8022080413500175880121498bc001e,
  0x5c5680042080161b022704819e0574c8043202208c003c080003b067914801a08078d90008d8801e045bfc004c08004fd0033548008d1e54c0078080027709a7fc804c11e1f400260bf05000820c732c001463b11c001e84a538004608c078b000054806e080346306f98080300800463009e208054089cb750000688030080134501a0f880960be354004e0813b8b0036b0800c080051717321880940811d1100087080360805471000f9c8050080018d021454803008020b900731c80122e798000300800bfb573b20801651408c0156080116f009af88326080062300837481aa20556802740f1d400110080038b285ca080282412f0002402a82800624cdcec0022444600005c080092b015a28801e05abbc00100809ba70005dc80128ece180078080050300f0d8802c08043cf00a1808010075ae0001e74d60c00200802acd0209548030,
  0x2cc6d4000a1d0ec8000e0808245001c3c806a2f7978002c971de0004c0448c8005408137290001208012080121f0038f480260be990051008372bf00035082586f68600024080074b0029688022080103d50f6648018051aec00020802fb302c42080340802c230008588020080163d002e88805808171b9000cd8802a093d36300000c8008133fac0034080109d008e74801e08002e30378008024102408005408413dd000270815c08003b3060e58806008029c300f1988054024930009609f2dc002a08024cb0016b0801e1f08e400562e7b88003c08000c70456508004bce638002408076df0030c0801e0800337033a2c800c01fd1c00560800c77017b40800a0e6b4400d2028368000e08021410013fc8012080287505f2a8804689b674003c080161508c064805a080856d0098d0801e2c5a4c01a65c3b4800be15e8a40084096cc3700000c8096,
  0x80038f06ff58810e0803f8b00af9c809c080954b0008d4805201aaf0008aad3cac007a08000ef08002a10180f9033a046fbc02f4c25b0c00560f8d40000a080a5c1000c6c8002080078d47aed8802e051e04001a080040711d51880060803d1b0097cc807c08003e50087fc802408000951111ec803c0806467012084800808047ed000af4802a080027706f1308048021aa00030080e1350005008160100008310a4c080080856c0300023080e40800989081ce881300800e59357df880b60826f0300021486c042a99c0030080082700c83c80289ddb2c0002044be8002e08002cf08002f5004ee50060068bbc001e0801e0101401080080800b99003b00802e01a84400180777b400020800925004270802e0d7334000c080045513050c803e229b800108080136d1f02d0815006c9100010075210001208000651ac7fc800e080035b025ff0801602d00c00680800b89003e0c801008009434c1784802c,
  0x80071329efdc805a08000950aa500803c1c4788003c080247d000730805e08001b16478bc800e50715800185e1a68006a0800191174114801e080036d77f9b8800608019ab00c30c809e0800a39067eb0800a022bfc0006080176301ebd080423e3d6c006e08000e90112f08004140ef800660800b8d32b4dc8008082c87500075480c0080064703b72c808208002d71350d880d4080cfb30030a0801c24d7b802780807e670121a8805a080036d08003d100452d0066147e4801780800e21017b388084080044904de8082d20805da3003c1c80be080026919626080184de650007e080042d0f9fcc8026381b68004e080079f1631548036080010d13dde0804c08010870034f88048080300d000fd880200802077006e38801008000a708001f7063859000202e46c003c89068c004e08170ef000140803012fe200042080acaf0013848028113a840018080003b17991c80060800d790048f0801408037d5000ec8802e08515ab00021c80c2,
  0x80346300468c8048080037302a5c4806c08011ef0a15a48012080b015001980800208075970029a4800a08001cd0aa6b88090024b88003008159b30001988006080139f0134f480029e57c801840818683001110804808000b508000d31719c1008a0802f2902856c813875d5b400cc080197900a4f480300bc93400d202fa6004da0801835000c24802c09229c00160806901000438801845868800d806bf58005c2c9f300088081f09300024080560803121000c2c80943ced2400620bafb80012080068307bc1c8040175af400320800883005fe08030084bc0004848cb30005826160000023bd974006c08242350003d480ae0823bd50000b881ea08005571ea9a480f6080006d02a7388026170044004002eee40014080f86f000824801212ceb001b00a2b3ef0000108132093ffa300003483ae080153d001810801c335418001e05103c006008006df35f5148074,
  0x61e86c00182e1fd4000a0801c2b1327c880b608006852e7cb4801208038e3003f6880042a37b0007e33059400380695e400120800025dbaac08148125bb0024c08009e35475488072080a27d001c4480147d89f4002404c714000a020e500014080011503fb788046074afc00420800ed5001b1880180460f8002a06ef64000c03891c007a09a52800360bfb8bd0000048042160808000606b1d40070080721101d364808c080059502e00c80160733680012082e729000084815e4ef6b80048276c38021008078ad001c58853ebe9494002c0f360401140dfbd400cc03007400c00fbb1c0034081dcc300011480083dae64004e08270bb0004d080182ca5e0003a112434001e080016f11de108048080e8ed0004e080083ff6100034080055100a8788008045628001208108af0003048034,
  0x801391001c90807e08002e3014384809a08003fb48ebe080a4824be80006080152b010a8480fa080059f0095e880ba08022e5000b7c80120800515363480803e0dbb8c00180860eed0000bc8012889cf0003ca473f8001e06df6c001208000711a20e8800c0800f59298cc080481273f0003008073df003c1080100801169003090800e08008c300a004801008004a30b64248020080cd570007948054020584007e080080f00479082f208007095a8cf4822208008dd4b1c9881260800f47001f5c80780a4cac00900800c770042e480780800989041acc814c08000fb57d4ec8036d9cfa800460806dcf006ad4800e08056ad0218f0809654febc00040801b4f085b54803e02924000040802047008928800e0f4f3c00a00801a6b11d93c808c0ccb240016797b08009c08015052549a0800e08005ab02df7480421589c0001e08000a308000c83ca08000bf0db33082760be80c001e080013706dd58800e,
  0x800047080017b052465005408004bd0f4044802a08000ad0578a08030026580002008031ff002bc0802206c9540006086723b0000f08014080257300228881060800151080037101b4bd003c0807c31001ac480063c571801aa2ff51400a40800287011d04850e080042503ca80806204ae840040082d72d00008480140800c83002bcc800608006d912c2f8801c327510006807d30000e80800449004a708042080cea7000654808608000e3022d608004080707500b89880321f2f7400660805471005348806408009f7003a208084080d211007b7881340808fc90018b08004097a28008c863e10008a08122d100072480120e355800280800c31041d4882d80802e1f0010d8808e1ecc9c002a09284a100001882f40805a9d01c080800c080036d00c82880660801c8100f054807e04dd6000028e402c003608006f100e63080be022b6c008c119ce4005408001151a0e4c81080fd814001e08101590004a8800c,
  0x8002650951f0803e08001eb350c9c800603a528000a0211bc000c08a7da100003c802a0800083022788801e8a8bec0050080762d005ddc801e08009ef076fd080d008002830177f08048aec600000c0803b8900e898803808013bb0025a8806c0a4c2000243d8a18001c7eb6a000140802513006098801209fe8400120804025004ed0801608009a300675c803e051818009408098bf000d208048117450003c08002f9007158804e076a3400b6610550004c080a5d9000468833e0f27ac01141373a4002219de50001a0ca6c400be0802bf90020a0801a077b640036367f0000d0554fa000800800bb928cb20806608086f50002a481982295d400900819a47000544814a0802203005170807c08002a53146b8800208077a70139fc803aa79dc000145f74d80010081dcb70001f8800e0a37ec002208006fd16c6f880b40472b0002a,
  0x800eed00235c8042019898000c08000efdac0e0801c6f655800aaadf17400340c97a40044087f8c000a080139f002670800e16774c00180808ba9008d74814a0800b7b0ab7d08234130c2801fc08015670031b080bc0816997000b78806608004d5061db4c0b8087065b000024801a080040f0400d8801e0802ac5009934800a080008b08000e32b4c8900440809e17005830800a08128390001d480541b6c84004e0804a6b0044e88036032bd4000801d144005208011ef233268802c08008e93837808006083940300065c8004019eb400200801c4b00751c803c08ac8cb000064800a0315600030394440007201aed400121414c8015e08001f3009ed480340800527b2e9fc82d6101118001a08014cb02532484b608003fd08006f700584900660970e400a608005bf01b270800c08007d318a21880440f58900048081125d000280804e110834002a08004190091f0802a1228640076,
  0x8436490004f8806c021570000821a040000a0801709001a64800e835eb0011801a0a000480802e2d00eeb08036443ab4004a565c30001ea2d1bc0060458adc000c080011515935c80e470c46c02160d22380006c8744c013803163c00720803e2901f76880100800d13008958806e080116f0091dc806c080139300302c817e080006d05ed58800c0800e3500498080de3447b4007808006ad08007db0025ed00600800757001e3c80da08545ad000160803c3a0b68003408003d724f18081b20bb386d0000048022080055100409880920276f4000408040df054c24806e3058d000400811791000390800c0802e37029da88168080006108000d305aaf9021208055670010b4806008001c900a4748064080080f13b03c80320801159017ae8802a0801e950389fc8024064e4400d808a91400a00328ec007824be4400c2080922f0003688130100001f080003b196819003001fd88000e,
  0x274f78003c9a3a200010080be5d000e4080440a6f580010074418002c0802f0b003740803c56dcf8001227766c003c074cd4001e080060d00d7f0803408866e700004880660800935140bbc81460802c41000730801e080609d00bfa4803038e024004c05b35c0162080012502bed881b841cea8005e08017e90ab594803c080120d01848c8078080010f08003a90498fd015608024df0d8d68804e1c98cc00020800c6112e13880ba0808fef000c448040439854000e0880ba9000038803c08000893b88d0802408022390006e8807e080013701642c81d4080648d000a84800608001af02a21880460821cd1000d2c80d808030950520448018080098f063e64803202c228009008016d900227880cc08003553bcbf083ac08a0a8005a199d34001208001190fee20804821bf70004206bafc026c0c9dec100000480e805d8f400360808a85008aa880380800509016828803008ad72b0000588040,
  0x81d65d0000e480900828d8f00051c80200801183017d2c8066080020b008090801c074bf800c61275e40036072ea000300800047080040f0a1b81002c08062090071a880060800fa7015d9c8046080019938f4f0801487719800b21752fc036c17c31c05be02e05000500807bf10025f0800a080030500c08480086a3ae4003470ccbc00421248000012080c2e30009b4801e080008908001f31b3f61001e08001d30800335013765005a0809299002d3080140ce618006608491630000dc802a2cfc78003c080076dad0350804e2e52fc0012080051b178f708078084483f000040802adaf354005a08000e904ba7880402b0ff800e40232b00002080033d08003a900a22d00060800827060fe08012080e0e300040c80221100280038058268009a0805a4d00ba24805008005e70800853002df5006065db540066080098fc2ef4883ac081c80b000e1080663b97cc001408003fd018d64803408023950011f4800e,
  0xa3b78800600c0f28000a09324df000024800c22bd5c001e080061701da60803c08004270281b880020806c5b003adc80125fb900007c08011c50063188054080009d0a87e080660830bf90000b480320252b0000437ccf8003608021b500285c8002080099b0f23788052080044504cc2c80aa08014b7003a40808a0800cf7038284800c0812ab70011b4801c080070900210c80a20800827ad629880080800977024d88803408023c900072080a8080008b080026b0b13f100180c1da00014080040f005a688046096c4d100002480bc117854004c0671dc020c080169f01e6ec816008000a708000c758601501fa0f9dd00474080033b3dd1c8800c01c7b0002e0345b4002a08000d301482080129770dc004256572800120de75c00481302e400420d3e00000c08008050f3eb8800232fa0400280800e950cebd48062208990000c0800aed0352d8805a08049d30039f4801e1dcb480046,
  0x801d630bd2dc8074080100f02065480a60800047080028d0390a9006802d728008a1c0694001c035bec0012129ca8003c992ca0002c158828003a08006cd0cbf34802a29cb8000d410efb800101321f8000e08004fd00980c807c08006a3ac3254812edbe8b8001801b8d8004604bc3c000608001070df9808080129b800022080072766c7ec808c080012532dcbc807815e63c006054702400b80800eb900f51c82300800bb7038c24834603d7e8005a29f61c013e38d0780002b8a72c002a08046c7008ef0806c05d2780124081070b0014d08008981f200018080033550797080180808945000b00801e0cad5400be025d58002a08002d724578480180801229008fdc800e0808da7001fd8802e080143b00276c812c0832ecf00033c841085633c01c2080078d94b8f082527aa0040016039a8000181e4b900044,
  0x8000d302ae5080060807853010c1c805e05f2c8002008201a1000548802e06d3bc007a08008e10077f8800a0801ec711b35c80080800067032a8c801c0800a1f00293480849ebe0c000e045638003608023e30018f4802e08027b902c610800e0802a4f02fbc48136080096b68fd78803214bf0c0004080009508001370319bd00060420f0000e38984c003c08006a3008f6c80160805d6d006f3081580375e000e808011c300663085fc01e2d800605acfb8002e06ffe40012096a647000018800c08006bb00f0c080240800b99188148800e46d4a400bebe94a0017ac7b6b4001e08027e3000ab0800c185238000e080d49300019c800abe7fe800563c5b6c0004091ef39000024801401d2c40024296174002411b2dc002205c208014009c86800ae5e0e7400a2887048012408013d900189081be0852bc03f49f978c0030,
  0x80033501551c805a080016f080038b02f1d90002081b6470000a4808ab46880002adbbf84000a450198002c9ecbc0000c12be48000c0800107080019103bf310012400984001c059b2c005c0347ec00304ffafc009a6a9c68003c08058f900063080a2080004392c6948012080021d08de8883aa08013d9000eec80640da214059404ee64002408006230200dc806808002b37bbcfc8046080055d014160803808008691e9e50804c0802f290036d880020800139080040f0148e500101816d4002c0393440010080a0fd0011ac803202732800360802719003cbc800608010f102416080100804ffd00a980800608002e351c2dc8020172b5c00a80801c19005bcc804608000ad080024b017ef9001e08005cb008dcc800203c518002a0356bc006c08d0dc001608016e50045c0803c0801247045af880c2080060d041aec811a0800a97020ad081421e5cf405a208027af0052e88046070fa40026,
  0x8000e903bda880144136b0009a0828f61000dbc80240816f390005dc80260801223001a3880f6362b3400060bdd3000180838f710004a0806455b858001e27c8640042080f82d00016880480800e4b00256880bc0806fbb002170807c3271f8002411e95002d80803235005ea084b6026234002e080116f0bf388800e0805f3b0004cc809a08013f9002fb8802a62721c0036027918001eb78724001a08019fd005de8803c1d9f20002841faf0002a08001011e525c806043ebf4006e08792a90000e080460800a85194f7c8018080fe09000714805a019e30002618b30c00167fb5580038080078d0840988004258d8000201ca2c0005e26b97400baa406d0006e1a4904004009f4bc006608005e760259881ee0816e2b0004b48558080023b013bf480246dc9f4001608005110046c880e40856159000060807e3f633c006c,
  0x80be270015d0803c080335f0004b8802a080370102875c805a0811de50002f0804208001eb080031d01912d00040808d29004584800e0800b99001ac8801e0801ec50009ac8016080cca70001e0803e081c5dd000094804c0aa21400ce07453000240cb5e800a0bab9b803ec0805455000970806a08023bf00210c835608002ab04d0908006080be07002a44802a0801c810007f0801e0801d53006764801081c474003608001e707fb188032087332d00014c80107b138c00fc16bb4c0098080521900296c8016080172305c6d08036080309100612c803e080eb5b0002f8802a04c7a40012100001da91870800a09ccfc000808069b3000b6c8064042ec400a4080064d096a5480240851a5b0001c480100801ead00a95c805a0280e0006804103000d603a044007a08003054b5710833c08009fd0017c8813247509400a002d7d400722c95b0027c081c58b0001988086080079f002da4800a080325d0014588030,
  0x1ce50400c6036af80006083af150003b480aa0803901005f6880540801ecb009ee0803a6749f4000208a1d37000098802a1c880c0012,
]

theorem S0 : RSFrame.seg 52065215000000 52065215997790 0x410400000110500114000114100000414410014410104104010410510004514504514004514104010514510514414504114110044550145410555544114545154555514555155554555555555555145555555555555155545555145155555555555555154555555155555555551555545155555155555555555555555555555555555555555555155555555555555155545555555155555555555155555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555154555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065214991808 0x0 D0 7653 = true := by decide +kernel

theorem F : RSFrame.finOK 52065215000000 52065216000000 52065215997790 0x410400000110500114000114100000414410014410104104010410510004514504514004514104010514510514414504114110044550145410555544114545154555514555155554555555555555145555555555555155545555145155555555555555154555555155555555551555545155555155555555555555555555555555555555555555155555555555555155545555555155555555555155555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555154555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065215 * 1000000 ≤ n → n < 52065216 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065215000000 52065214991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065215 <= b) (hhi : b < 52065216) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065215 52065216 RSData.cov b hb hlo hhi
