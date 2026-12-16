-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999908
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:14.917593+00:00
-- url     : https://prove2.me/submissions/77abf86a-da4f-43cb-8a30-52713712aad7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999908. Every even n in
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
  0x99fa4007c5799fc001e08006831d941880063e4d5c000c0800a1f01a3c4803c0800089080009554900d000c0803a2700096c80ba36b1f0002424c9480038081a7ad00048880120803ae1000bb4803c71275c0036378cb000241bea080034080fd670003c080960804e05001e3c80fc081c5e9000f9c80b408030d70872ac801408064010003bc876008004a9cbc85c802c03d17400ba08184fd002800803a0800c6d0039cc806e0801a35032950808436b1b8001c0800af1218f10800c04a08800120800d1f003294802c14e654003c093531300003480100801c4501470c800c08002092cea3480200800e8701922c80121bd7a8005401e2e000180c04100028225a200078080037305c3d0800e02e27c00580800985004bb4802002fdf4005a0801df5002690800a080002b08008f9059d250044082fb5500008c803c02f24c000a0802add021048800c04fd70002408002830823c89638,
  0x548b403120801f1b057758807008011ab07654880200870631000158802a3b3554005e081e97f0001f8807a08016c319936c8004080009708000b30ae0cd00300800f4d06086480d2080027769913880661879d401ac08001750186f4801edb58b8000a080014b0800281019ac500209fc7e4009403df4400420809133011d488392114fc400068c61b80100080232f00109881340803e63020ef0802e080065b186d1480200800c9100c1848016b630e8000208005bf0087f4801059e23c009e080c211008a68802e05b8e40018156e4c007a0800175043af8803c0800d1f8132b080360b18d400466b19d800060802ec30013ec80300801e95038904800c08000e90a5ce4803eaa81c800de026f74064608002594ed3b080a4080b413000148800608156a90001cc809a03f2880060080153706100880b4a31c40003e0804e37033c44801e0800edb0032d880340801fe100072080448170e80006,
  0x68928007e080003508003cb158a9d40120c0ac8001e080074b0f7fa48018081bddf0000fc806c0801867007ddc8012080000bba0c008002c76564001606aa7000120559ec000c01b57c003c080af4300015c806c0841e9d00003c803e09d991d00000880ca0800377069204820608073e501d4f88006080055d00b9a4800a0800607491028803c1f8e1000480802d4d0ab9008048080b713007fb0805c084339d000428805e8c34cc007229d22800140800a3d00c190809c14d87800dec750ec020208001c94ecf18826c087e137000020809a24456c001e08014bd00d9b0802008003a900b1d0800a080014b080023b00fce5003008017b306708c80020b55b800b4208af00310082e8b9000270803808128d5000a00804e7c2e2400341dc52c00360dfb30000e0f06d401080804eaf007f3c802801e774010e71971800380800f2522a5a8800403a380002608001a3049cb4800c,
  0x39224001203a1c000521955640018134db4004e197190004e1ba044000802ed6c001608000a308002570f3d6900120800823032b14802a080bb4b000780802608011050171948160080f193005604802608007eb003788825c08001f72cb650800cdb9288003808001a508b9e8806422b5a0000e0800bcf014fe4801208000671791a080601aace00052100000b080020b240c8500a8147924000208143470006688016d093a40002080028d17a698802204b3b4000201b170002811346000960800dbd01953c802a0801bd705fa60806c28a2f800320800fd3006fa4809a0afbf0005014303000d20805c47002a8c82520f46480642080acaf000154803a080cf6d000150800e69613c0012c9adb0002a03151c000a080010714bdb8803c0800cbb0e2890800c7e00d8008a0801efd01baa4802a08003370481b0802c35d1e800340d46700054,
  0x80325d00603c805a0803e090049e080240802417000d9880082156980036a241a400842a3e5c001003cec40002080b0bf00b750801e01bc940058080015d0ba8c48008080004909260c80701acebc001e03abd800360ef97c00d808011c502c8bc811c47fc74000a080074500a890802603d8ac0088080143b00171c804808001af01467c806e6bcee800787bd388044a04309c00a6080220301d65880802bcfb8006408002b3045270801e080221b0048cc804e08062db007d288084080251300687080020801d5d1b59d4808a0801e49062c38808244a7d40030080285100e5ec808c0801bef01032482be3ff5e00010087a0bf0000c080b007ffa0004008016d90733e0800ed255fc003a315150000803f8c0003408000470518888084080a0b70002108078080012509b3a080480344d000e00eb27001800801c2700d2108124080038b04fde88272,
  0x4bbc4001a0800035081538801c2f6640000c080103d08f1d880325a148c0048082a9bf0007248012080011900e650801c08005cf006228802c80fc80005a085329900004c80a0080070930eeec8062080130d004628834c0800869039ab081084beb20018608086b300069c810e080031354280880c008001e7080029500ac0900e60de7c4003c080264b0a1554800a080d745007da080080a1890002a08474530001cc80ae080020b008ae0801212edf4000603fad0000c0802285019b68801e080229f003d04802a088148001002d3d8002c08099af00d790800c1abe38002e080179f02de4c80720ca908023603f8cc005a0805a110002a8800c0801f7500358080120800ed1611d0480460800443146310800e4b214c0012c6aa50001eb84efc0010041664000608001b7020e988008080009508000fb05411900a03a582800502d4118033a02105401a63640e80112,
  0x80003b22e8b8800c0823ec3000de0800c080009710b4c88038080038f00d9a8806691b4e4001c08020a10c18cc801408000f1080020b03550d0046061da0056408003d7004308819e0804c4b0085ec80300813969000dec8002020fc8001809fdd4d000008802418b980006408000a794fa5880360430d4004209a980d000018807808300230000a8813208000e503276c808a059820001e02e67400140847fcb00007c800608042230067d08030052cf0004892750000063bfc540048d89a240060402bd4005a080017508001cd0787f1000cb28ab8005a0800d8b002ddc820a0a3f3002dc056878023e080033d00660c80ae080135d01698080420800b8d17052c8024086dab100002480088be34c00c0066a7c003a08000c1a5aa108008080017b08003fb0399e100700844605000240800608049d300c45c8066146568000c9673b000421e960c00180ebc14010e09c300002a,
  0x800eb14f0a10800e080020b6643dc806a08012fd0389a080300800e0901d040806e17144c00060af838001c08000a308005150184e1002407666800f013c3f8002009fad801540800bc3a9d490809e080247f0567c4813001d0f400500e5954008217553000aa08023e30c46c4803408001d3007b2481b201cfd000042e183800a8080009708005930182b900968a4b84000e080068504dc30801e080434f00055c802e0801fe70025088002c94ed40046d6ba680074080b6e3000e80867c08004090037f880060acfd40012080035f00dfc8801215921c00e0b072a4001851b09c002a080003b0fe290801e080015b2cbd84801829256400240800449013d6c807017d684001a036028001e10030bf0005ec804608002b308004cf00b8e1003e0808ecf00975481b63642b8007008002cfa492c8800e01a0e40028080b14d000a2c80541c9434002a02cb50003c,
  0x8a927f0000848014080357b0403ac803008022ed009c7c80460805d470008e8800e20ca1c000a08b06cf0000a88114080075700a5f080120800833005b8c800208200f90003e880481eadd800061232a400181d03a40024080015108001850a894d0052080611b008250801480b498003a080175d0d7cac8020080099b031b8c801c0802f29001fec804a08000c5813db880520847d4002c391c7c00041f6a64003e14b8f800880fd728014c41e40000240a3a1800a0053088010aa07f2403d008013870039e482e408052b10173a48004080011b016d34801a08003df022c40800c08130e1000598802e0800bb701b36c800608009e300a44080ce08028db00b7d480040800d4f002bec801208001d3051ac880560c44540066b9e1000028080069d1e6db08020b85670006c4342e80046080011509f09c80aa0b70e8004811c9a8003a1c580400c04cc9740012,
  0x802419003954806607f78800180809af3000fa880140800c73027b608022a5414c001408031a901004c80060802b990009b8804014fbc8000608081bb00ce9480443bcb24008a080004308b880805487671800040937d530000308018080108719296080388452700036565d6c0088441b4c01c4080501d033f7c82523134380576029954008208000b3080030503df39001401a4b00006080ac930001c4803c078f94007c32ed7c001e17fc5800080803dc1032ed8800a06eeec0012bf74b0001a080521f0012dc8090998854000408016cf000b94800822bcbc00220802bf9019a40803c074988005408017330185a080480805747004dd0800c01c60800840e3e50006008000111d9bb080c6080013702d894804a148c7000160810e4002608018eb000e68800608004cf01259c80165d67e0001e21609c07d4080692900cfb48030,
  0xa58fdc002a1b0090001a0800b5d05227480700827db100017480300218f400c808001f31a4a64803a083bfed000228800c080017b3c168080300341a0000c080183503c25880629ff24400360804d65007fd8802408000e908004430414d1008e0802fdd000d5c8276080608500e80882427e77bc0072954da0000609af040024602c5c002808030a300153c803203e188000602f8dc001609b6a0034411ed1800dc0805fe7028020807419f7c8006a0818e8f0001a4801208005172f43c08006bc63dc007e0291a8005c0801d3f036a00800a08001d300843c800208072a300c3b88024080065bd361208096cd74f40054080ca93001294819003002400ba08003291febb880441be570000c8ab6c8001208005ab0451cc805e080004708000d3074da900420817df1000ffc84da2abe80024608002390ee7c480560801de1024f88802a0804d5900607c800c098144004c,
  0x8051d3001d6c80066f34600024038f1800228826840018aaccdc000e08a1b2500005880100823bf70001c88036085d8f5000204804e081420002a0809b6f0063b480420801af319798880cc0c7950001a18805c02140800517004e0c80e02506dc00b43134b401140905ec0324082a90b0000f480302e11640064261da400120a3890002a08007f76c8f4c80a8080067f049d7c80a805d02400e0082a4190003ec80240800aa906f71c80160215e8001404c220000a0808b0700f12c8068080025f00764c801c8a590400060ced18001e0ea8c4001e3d1100001e0acb3c000e080003d03abc880a60800b571339ec80d2080016f03ac988018080006105cda8800c08010c10dd7f0802408026d506de48805a08079ab001af481c40adf44008a080010d0c8348804602c6dc000c080510b00042c807e08013af0051a8805a031e3c0090,
  0x8008c3109d34801e0621d80030d94e380018b6c1d8003e0925bf900003480cc52327c001608025cd038658802c0801511002050801008004e10b4870804e08000ef0699cc8014098ee4011e20d03002e2b777ac00920425c8009a0801ff30063fc82be08090170005e8804401e6500066080c763000c8c801c02715c004456b2ec00220817d110000c08038080141b000d708040080065b8fedd0800e785fa4005a08085a90128808024023428000608000e32dbcfc80d0080048b10b44480b40865b6d000024801a08067e5001030802208032d1003924800c08020ff040fec80021d257000060851bb900019480820815ad9000180805601ace400f6085e39700002882b202812c019208002690c7ee0807805d01003ae100eec00061098e800460800185035214801214b30800780805a95000498800c0800295091f508108080094f33c6c08024028b180026,
  0x8001f77c0130804008005652077b0805a0830c31000624821eaeef0005a609c1135000014800c8d0cbc00ca08001eb1029788024080001d080006183f7c1002608003f50250c480060800e35008668802e08007c3639f0c800e08002950087b0802e083d78f00003c804e08010390f0498801e080010d01d4cc806008d1a40026080012508001cd0a62b100280800013144a20803c0bdeb8006008001d3039df8800e089732d00001c800644830000160800133641c348090081215d0002ac8006080050b6891d8802a080872f00027c802a063900022445860800100c0e5805ca08002a12b9a9480120800fb301272080a20800c2f0129e480d2052d280030042eb800240b81d00006080c4d3006d74804a09492d900001080040807ef70144a8800e080032b008f3c80a86ef26c0070080163d0070ec8008080001d08002510a7e55003413adb4000608003e504ca28805008001251102e880ba080ac9d0002248024086204100008c801856ef54004c,
  0x808bd500029480360805dfd0074a08006094764006e0800a9f0261388022040ee400120801de10095d0802a020f7c00620800abd0018c88016b31a4400325cd8f8001c03d7d0005601d7140090080283d014f9c8052031500002408283df0002588014080664d000410800a080004908000f1066b350020080ae4d0053bc80de182f8000900927a000b80800a85001890807e89706c03a408001af08005f3009cf501d4c4ef940082080085100330082a8081352300011080700801d1b0c16b080320800805201854801c02ed94000c08000430d5804805a1144c8002a080187f000bdc801208003555bdd30802a080787900aa94805008019cf03c55c801e04dcc0000608008a501dc44801e0eb298000c080224b0c95e0803c0800fd905bce8803a08031610026dc800e0800c2f035d088118098178001a0fd27c00340831e2b0000b480960801ca50014a0808a0802bbd00053480540802da105be6c801a,
  0x5f83800a4075b3001ec3ceee801062bbfe4002602396000be080006502925c81260c18a800ae0801241085794812c08002ab0081cc8066080065b0034f8804a037784000407163400420800373080047f005089000e0808dd300aa6c806a080074b002778802ca1beb00054080159b003d58800608045c00161800005080003bc240f1403608000bf056d3c80540bdf8400600802b8d00161481160800cc702a070804c0822d0f00085881c40813865001630801269ac7c0042081b4fd000cc880120a6fb400d20802a89082600801e080033b00772c851604cef801f2215294000a08020a1000720803c08016c31c1ec880120814a130001a4803c080033500f564800c0d1a3c000c08000b504de8c8038082ed390006048004c8d6b4004e03913800240805cdd010500820c08029e30014a88012080040908004e100a0b500160e7948000612a04400b00847b87000044800a0800a7b0032588006,
  0x8069f70056b4807c5b1f0400607981ec00ce6cb8c00012029024002812045c005a08022730092888062080178d00625c801c6d3974000c08086c301424480501692ac0076080059f047fe881aa01a58c003831bc1c0018085bd6b0001e480180204bc00700801763063eac80aa0f8660024408008ef0020588210d4cec8001a060e5c001093bb740020021c2c004c08004d500a044806e281c9000e20da16c010404b7f4001c080585d02202c8026080d69d000be08028ccc27000320804b43008a34806608002870417e0823808001b702283080c8080004908001a30b662101d40800c770012b8812c08026cb00166080601b7d20001c080058f089a18801207461c003c01e4ec00080e7cdc00100829903000ad4809208032b706cdb88046080018da9e3cc821208001fd036178806ca1ebd00028080535d0194a0801e080982900b0dc8006,
  0x8000d308002cf0778a1001e07a89c001226c0000058080060700abf0801415c9680024a1fce0008a0800fef2781a480460802ce101bfc0801208019b107a4cc802a0800049080004f0766f9000c0a8150004208001d3053dcc80540543cc00120801c1903c360800201c514002e0800185208500801406a478003a0800233805cbc800608034d3003c4880740801ddb009dd0807003e2500024094c98001e01b894002a0820f57000ac881e2080061f08ce6c802a08099850005e080100800dfd38ce808018080111508d69080ba0800fd12402ac80e00ce384059e087de0000611786400020806ebd009970804008003df007d10806808005bf03b780800611486c00421f5ef000121f169c002e0324900042080116f00236480320829880034a48b60004202910c002ad00548001403796000040813d83000198800e9561dc00820822a750005b88032,
  0x4158c00020aafbc30000088370323178010e0859a4000c0729cc00e008069b50096c480340800b7b0184d480140800c9d0012d480160821a31000b288042082c3c900045c80424c64d00032501674003099c994001608001514e83a080c2242e8402e008002090266ac802408008f53b14ec800e08001191be3c880606ca4a80066080366106ddcc804208058a3008ee8802e05679c004408003a10545cc801c2299bc002ccccb2c001008089110005dc80d208078590022b080780210c00188433030011e08035410009e482be065a180008047228002e084a94b0001bc800e0808e1500193080340dd478003e0800827001fb4800608163d9000980800c0803983000938802a03277c002e08bbd8004a0804f070042bc802806ab9c0056041968000c08000e5048850805239aaac00604a9e8c007418ef140564086f0eb000034804e,
  0x80145920f580801408010a509c0b88022024fe4006c0801639026784806608005f3009b1085b21ca4b400200811c5d0000d48064b61d44004208000136e8980800e0801bd700293c80d80509740036047c08005a08788a500002c80040a839c003601f3e0003e0811c770009348148080166d11384480669010980122083e95d00041c8004036c6c000e2857a000300815f79000c8080120800cb911c3fc802a0865083000208801e65773c001608025f902af608014081ec43000238806401b270002a0809ded0045e48062080033b0113d8800c0800199677080804c232788026408011f500126081100800e2f00e800834c7cdf88000208004fd31649c80301fa594006a080045d3130b080240803e6500967880840803c11036720803e43102400720759800066078cbc000411baf40096080033700b58080ce080317300170c805e08012df0d0b48801a083111b00008c8064,
  0x1b8bf8004803c528005c08000e5061160804602b59c00066b96b8006003ebc80006080013900f4ec80440800b57121afc800c08000bf08001f311cead00660804b3b03aa90801008003350079b080240297a80062426b7400d20809299000740806482117800384b5068002a0801a4d026ee4803a09684000240801cb7010bd8804e04afac00060800dd5016a7080560688f400d6080e48f00028883d4031090005208026c904bfb4833e080039701135080700804e0503003080480801b2f0426c08086535f54007c3dc62c003895e39c0010080cd3d00024c801e0802aeb02a0f080186648c0002408004a9538788801a0633440034057cb40048074c7c0008496d74002e08000fb0865e0805008007c901b4c0804208036e3007664800a080094909e838806e06f7cc000602bfc0000c080f7870003c88048085792300023880043fecd00048,
  0x1d4bbc00ba08003cb0684888186084fdd700004c86940c23f40042523590000e02513c0064080591b010b5480480831aa700089480448bb0c4002a08006f701000080220800ed50ba684804a08092870002688028148f3800081e7af80004080035905cac0800608004634e22bc80806f41d400060803c6b000e68802e080014b00af8c801e2e59f000200f3dd000f60ffd240046080070913c45881ce7a0724000e15cda000a00808c6f0082e08132084f83b00012c80c6080010f01977084fa0800dc9069a94801608000b593627080c808b34000280254d0002408004fdc3ac08803c080007108001c908bdd1002c080038f05d7a88024138850003005647000240e9d580042b3a1dc000408187490000e480180ecc7c000608018670166e08014830468001c08089cf006840801a02d47c01c8043f7c06903b543c008208027b3003d088018,
  0x3ddc2c000a08004c736b820809841f3b000ba093dd6100001c8028c6b55c002a080006d1ff7e880b642f37c002e08003adc59730802c5dfde800282ef96800602357b8003608074fb00522c80e60800fa100ad50800a087b340038080092305129c809a08024d90488e880563078a4000c080023300652c8004080279b01473c803808f129b000014802a294e680016b93fc4009208030b9007d78811a2c7cec00420fb960025001cd4003320cbf140022943788007809166810000488044080076d028d2080400800dc90506a08026080881f0003648096086c1b70001788064021c600008090195700005080900ca37000040807db7010db8803e0ad354000a080943f0055c8802c027bc000242bea58003608061910039ac804e08021f100d9f0805245c90c00260800407399800800c0802d650023688042080020b0a544c800a117330016a,
  0x8006110604b080ae0810c67000f24802a1bb64000380fb7700048436b40007608006d37ac5ec80c629bcc800062ac7bc001e08010b100eb8083480802fa505ac908086679844005408030d10022ac8010020c9402460800a9f02b89080180800025baa3e0803608021a1060d8c803208a33a50000d0800c08096e500386880ae01bcac007803cefc00d60800f4f20868080d4225e48000408005cb0800683005131002608227b90003ec804e09840310000288046019f8c0012080038f23d85880201f2818000c114820008e0807efb006fb481328f93a000b401d53800200800a850038f8804c01bae000b035104000762d63cc0260080f403003b74804e08008f90040e880660800c31644c548352346ae8005c08004cd0a7390801616764c009c06462c004808009fd0289bc801e07c6e000320809b1d00845c804801ed9c005808035dd0016ec8044,
  0x2b2f001a602c38c000a080052f43fb90803e080c3ef0047e480900804e5f00821c800446ac64003859f17c0004080062337d2d4800680686800ba98cf34002408007e112636c812e08036af000d108010080007f03e970802c080130d001b98800a58b42c0012080029521840080865477cc025e0cd8e804aa69de1400e21b80a0003c08000fb014d488084080011b080020b010b61004408010393f6628800419a9d0000602c7cc00321caa2000300e924000180800257ad479080340800377039e58804403c1a0010278661c000a236ce8001208001a307406480060801ae303406880140802a1305d3b08036c90604002a083e1c7000370801608009230067a48012080147101ffe080300800265028bc0800e080637d00255480e808196c00f8080189d000bbc824c08002a10648ac80180587d4005a08001910427a8802e0840e9100012c800e08097d90012108040,
  0x7e5f4000c08004d500752480500eeaa40042923018004608001b7031fbc80e6a747f000549f21c8013839d5f80114041f5000586252c00128080159700259081aa3257bc000a0801fd30007f88018c11208001208000e30242f4802608000e90594988112097b1b300000c804e080664100442881e80806c5f01a9c8800c08044d7004b408028080057709f690807897f980002a03bbec00d806aa04000c0800a9707d994809608018d9000d68803c08052ab0045c0807a08bcff3000034820208020b90018a88018089607f000018800c080031d07de8080420800ffb009ccc80080d0ed400542230f40006027c080024086066d00007080e401ccd8003419a7c0007e080023901674c8140080025922eb74827a0800f1701d6d0803616ebdc00389151640006080b70d001388803408001b1014700824e0fc1f401680834c5500086c80de0800f5306318880c4,
  0x8003a90311b880b0080758b000ff8802209d05b700000c800804be9c002a20000079ae5b0c00ac9941400500b73740016063810004401dbd80046080097101f3a480840800043080006134eb05017c0a232c0148b7ff3c01c804359c01924d500801b2023fe4006a342d80001e081d789001a048002080035f05aac08012080259f04126c8030081fbfb0001ac80180db56c004e1cdf90009a0b472c00e408176a7001efc80443e0954002a0fde380012080043f00d96c80160800359697d5880420531cc00aa0b1310000c08038d5000668804e0800d8b01a63c80724ba7380100a6f578000658766400b03b39a40082080007f3106c8829c0a1570007e081f8b900013c800a280620015e07dcb4011e0829fab000168800c080cbd50034b080a8080022304e0c0813a122054004e26dfb000640803db50006d88012,
  0x801ca3177050803c08000653dd498806c08013570f3320801003e640009e2903d400467e78480032080785900032c800608003a10388b8805e080012559ac84802a5b294800860802d9d0162bc80ea047f080184080013708001610ac71102d20803eff0049248142735e58004208025e1000f3c803229b30000520801247047604803e03b860000a041c4c00b40800a5701de44801208006410122408254080eab9001558802e150e1c00627210b8000602428c00bed484700072105dbc002633e8c0002208003d1008bd48026080317f00085080280800d7901782080a8082a7fd0002d0802a0336fc00380805b2b001bec800c080454104c8c4803c081ad3100008c805a08002d704bfc881e40800a492412c080f008038cf0120608132080002908001eb0b598d0096080cbd7000870816208004cd005cdc80aa219ea80186261bec00900800f310021a4805e08024cb01bcf0809e31496c008e,
  0x2328f4006a128040004a10841c0012965eb801905d640800e61b61e401200fd5ac02080802965000ec4800c0478bc0002080060d063c70801860538000ba0804d2703ef748018080017b056ad480f6080224f0916d0820e8d813c003c030a5c001818606c004a0276e8000c6a92800022361c8c0008080211300609480fc2faf74005e243f78005008035d5006cf8805e080109d001ac4802408280570007a480720800b6f012f9080e40d7d48004808000ef07fb188062080446f000794809a08031c7007560802c08008150137088006080e6ad0016f4807802ad8400400802ce100decc81bcbd609c049808006170039fc80320804d8300bd4080fc0800047183d788018080108005a1b0f6400180206a400a6080644f0040f8807236086400249c7134000e08007c3002560803c09659800dc08005274d87108020,
  0x31d2f8000808066730039f8809a0803745021c6c803c62957400060800a93a1e140803e0800b470473848012080350903fca080780803f670345d080480bc1e001540800a5713eb2884040ec45003e8080024b12d860803255657c003002d37c002a08016c3026908801c030b700002686f8c003c094d7df000014801608053f3004ab88014083e6b30005808010080cd15005ca08006080013d00e88c80320800d210171d08010080091d01f950807241a23400560803481002e40805e0804e9503060c808c5a921400b41c192c003c117244000a08003590049c883aa064b8c00060784a8000a080127927480c801a08011c511c7d0804c0816f510004388008080366d085058804603e994012608018eb2169308084897d98038c7fd1d0000c02d8380004080388f021210802c116498001c08008f50ba1808026080050301c2d480040801aff003b1c813208004bd006dc8801a,
  0x800773090324806c080450501a5a482600828f81000874802405ffbc00100800abd44eb84805417fd9c029c08116170001948514792a14004e343f5000360801ad50f8fdc803808030bf0067fc800a2a3b40002c08001e708d7d8800601f1bc001c412f2c003282cac000c401b708002c08046b1004d20803c09e7811000008805e0d7b5c003c27f8ac004ecb590801021529dc002a0684c0001408009550031d88012080504700101c808e080029508004eb0091c902f61fb9bc034e080024b065650825e08016bd037ba4802a38c540004e080501b000334800a0800a6100ba9080fc083f11b0004f880240800883003870800c0801f850150188002080008b08002f5036e2d004c5e1e5c0036080dcbd001c50804e0804f4900542480a8c00504002c0800cb32514c48064080d0990004a48012080051708008a5002d01000e08010f10e4284807e1ff2e80016080014b91ec0c8006087942f0000308054,
  0x80a295000508801201af8c003a785a00003c67e828000e0801a1700ce448448096a1403aa08852310000388088033858002609295c008a0803e63007378802aaa8784001c080021d526e6c804e080cd310048908006085dea100009c801e080007f05c4d8801a08000ad080017f019515003a1f4d00004a32a70c000acdd568007e2862b4002008350fb0001f4801c048c54002c08014e3148bac8012777a18007087d5a8009c0afe30002c042958002a0808f2d0010e4805408212e70002a480c04edf7c05b208044c9000448800c0801c73000a0080040804c0d0300188038272b580052093bb1500000c80240d5b7c000cb1f8dc0026080214100102880241e02f000460fc39c0018039d44007a1c7b40006608007b500686c802e4398a80048366ca8006e0800167b6ea2c800408024d90349148026093261d0000388082,
  0x8008bf21e4f080a4ce91e801ce08000610800305069e75003018f65c000a080025166f7f88014629c50005204f52400660452a0000603015c000c024234002a060a08001208000ad08002d7023fdd000c0a9e540014284404003a0e9f70006e0d753c0046081eabb0015188062080536300b594805208021f1016800800cb313a800061349c400240821f190012b480441786dc003c080835700e1c480e4057ecc0094080050900bc0480ba0c47100018080015b2f160080de29b0bc00a818501c04b6081bb510000a88152080332b00473c802408004cf07ecbc8016080017b00b4f080300818e63000630803208015c507195480340801bf7017e44808c080059301db3c803499155400a20800a8b02da808086080049d5a1b7c800c1d59340016070590001414c5b8003a03861c00080261f4002a021a70002808000a70800257022ce100a4,
  0x8004e1022668801e0800397025aac801ac4e7e8026a09e98c034e080178d021a88803c8a75d0005e0800665006714802a7fb060001e0805a9500057c8012266f40004e1af5a400780cb28c003208d77001440800251061078808a043eec0006b43ff800720800419011564802e0800955079fc88066117d440072a63518015008001bb01024880503391b8004005ca48000808006530923f8806c086f221000050803a20aa8c0150080716900db6c804e3163e00020a86c20001c080371b0018188062413d2c00ca08003cb00a71084d0080037108007b50062510078080089f112f0080cc0840ded0004e88006080b3c5001f1c80063f5750000c0e7038000ac92c7c003c0806f1f001944801e080004f10a9108020080092b06ab5080220479ac0002080328d002648809684ad3c000405c6dc008a08016f907596080440804efb017d688004,
  0x804b6502a778801004e4f800260eb93c0010559bfc002608002b301fc60802808004a30079b0802409cece9000018803c08005174723b0814608033a3008d3480101b3d5c00b6081fd870016e880fc080410900374081900298e000320833be700029c806c054bec008a0838a4d00073085640cd11800280808e25003d6880720806ee900249c808a246b40003008000df04a2e0804801a1f0003cda2ba8002a5a2c6400380800d850026fc802801a25c00a40304fc005e0800e8f003240806808003df037bd080660800b8905fdec806a6c255000301d1cf000480c8820006c0b5d28001a1c612c00940804df90011dc801a08443b90003688022065ba4003212a51000e20e76240006080399b048000802408002cf2618588012084e75b00033c80680800fd307d9cc816e0b21080304080179f17c0a08008080051104e8f0802e0805e49000a448036,
  0x55064001c08002ef028704807e08229670003188036086f9e5000024801e80ef500038085c16d00008080225d2acc0006b8a49000680a016000480802ba30005f0805e100003b1e714c820c4535b40154080009d08000c11a76e50342080059f009f90801a08045bb00037c807008057e500918c80120800a21001ea88014080016701ccd080100810e1f000bd0801e0800469199dac802409428e900003c80aa080023304d648801c0755400002081cc030003d4809008004191121bc801e0576a0005808ebf00006071c04000c0328d4000e0800443022430804c080894d0035e8800e14c4ec00ee4b25200014080be790033c880de081d75f000184812c0806901004aa48288081a0e70006ec81f2080006704b55080ee08018eb00101481d00b4034000a27f7200012080050900f1a4801e0800013080003d7335c1001e08011e706264c8084095036d00000c81200804ee901ae1480620800c9108556880180bec280048,
  0x8018d9052cb0816a873fdc0084060eec01fc0826dd700015c809603933000c002b050001e0896bfb00009c801a0807a0003609a16c007606388800443ac3c0004e16cebc00820801ae3023b2081a004fd20004c16b6d8000e17e75c001808053ab01513480220b65680014045050002a6ab7dc00400366540140080828500c6ec801008000ef073a9480b42c712c003608000f101b10882184c0da800ba0800a310dee5480220800dd32ad86080c80800d2d0015d0807c89bfc8032005f308004055cea80042080010d08002a50112d5002405e2e40026080076d0b980081060296c4006c184a0400240801d3f02c3c4802093d244001e08003df08005ad004c190036270a7c0064660984013408001c94c708c80a208cea8003a083b6030000e480202bad1c015ca53cd400c00800821867e448060,
  0x8001cd046e48807a0886cc006008022390acf94800404d49c00540801343003dbc803c064a7c0006bba13000740807027001c4880960800167139da48160c4d52c001e0821d3f0000c0827836a0d0012c203428001008000c13a45f8807808004933f9288803c0803f3701c8908014080109d00aca8808202277c00446313dc000c06a48c001808009f500433c843c080be8b00104480020800c2f1d12a880a808673ab00017880400484f800660468b4002c08006850b6dd48028080c0400b019645c00f004640c003a080012558b900804208003554ece7c802408001b10d1e4480740c0a1c00823a969800b426d72000660801f4b08bf5c8008082df9d000064803c032d340136676560002008063410002e0803412d0f800780805f7700178880080800449003fc88006080305900129480a20d4738001e05dd7c005a080096b008db88154,
  0x831dc90000cc809608974450000d880203ee88800fc08005bf458d40802808002a100ea9080260804db30061e48034134814002a031c9800060803d330003fc802a0800c91021df88044080149f0de08080480280d0032a080049d00adcc808e01a88000c80eb63005320802ac507656c80140800959005624801003816c002a43a91000060a5e1c00961bc6a8001e0806dcf005d9c80680801025008d74801e66b950002a184f24002208016b50013f8801e080395b00ad4c800668c7f000080cc5800060080828100d640800c7330e8001c080ab11001290802a080351d002634800816391c004c08ca99100002480b46f85d400ce0802b3f00ebf0803c1066e80184019ef001b24abacc0024030c7c004808004e1012fac800408008cb41e71c8026080058f085be080844d5da802bc080004708001370355e1018e9dd8dc001eb283580028,
  0x59418007a080042d0a24cc807609c4080002095a549000014806608010910c5bd8825008001a3255f78801a08247850008fc84e60ba7b80046036ef40008080015102ed8c8010092814002008004a300832c805407c88c0012080503f0249e080242a7fb80036d1d16c000c6ecb3c002208002f90fa3508014045fe80046080092f00624c808409540c00a80802195001a1c805c72d8640012028a38002e021d7400e00801f1b07cdb48036080179b006da0801c122118001808227d5000c7880180d8ca8002a080455300d2b480a208010b1273ab0800608360400b608002e7038ba880be21ab24001e080015d18b28086b608064210003c4807c0cbde400060805b1f01e27080380800e6b07fde080180a44d0009008243bb000df0807e082c10b000254801808000670397cc809c081ed1300029c800c0800a7b010f54800a01dc4000300803275000c60801e,
  0x80138b000f1881340de710000a099354006c0d754400ea081f60700033080fc0471d8004208000257d814c802a083705d0000608008080110500d6108082034ddc0002083517100006884f801bfe800180825ef10003f88024717920009c039c88006c6c0e90002a069f14001e080006d458e408028080024b02f490804e08002810f3a14800677ab88003608052c700b01c801e08010af0344a0804a080321500e554804808040df0005a4801c08004a300408c80320800bb900f6a0805a0d639c00ca0970c8000865edc8000c08018d700b150809a08011ab0088ec82b20833fbb00067880e00800355013238800a080087100278480440800b6f08f2dc808208024b5005e38800e937f7c000a080103f039228801e0800ae700651c8050055e8c00d60801a3f020f40803208075910004cc801804f18400a208004c71f3cd8801c046a100020021190002803a6e00054,
  0x8001d321aaf8822e0800067610264810c08190610001a4826409ec7c002408006df04236c8054080e4cd0005c4804e9f141000680802a2f0bb3c080240802605002288801c0800bc3088740800208000bf07001c803a08004070f42d880020670ac002a080b33f0033d08010c3f750005008002cf0125b08046028a9401be087bf8009c1e569001f2080087108619480220b194800625954fc000408018c700204c80247852bc008495d20400140c994170000048012182fe0003a08000ad1ad48c802a08013f9240888803e0654ac02286a11bc0360059744002208f699500001880060806a2b00a05c800e050b60000a03bb440012482f88001e10f4dc003c08007bb7f48ec80265581e80070184188004e0800db70018fc80ba04dad801d608347410000a480300800fa100bccc810e080023905c81080e208101ff0002c4803801a81c01a2,
  0x80016705d9588012081446700331c801e16b308005ec89034005c081387d0016ac800408048a1002ba4801a02397800369f7804002404a674000a2351d0007408007cd04d1e880406f25f8000e8bd17c001e08003b303faf0801e080e101004a8480b40800de5008554804c0804ad50041ac8302086e7e3000130801808137e10008e08024071c6800100800ce3005028800e3ec174002828f40400e0080350901ed24800a3bf0b8007a02617400a8080214f02cee484060800aed01276880486cbbc80054080042d0311d080ae08002c506222c80360827dab0008588026036344001ea681a000640800049042b588026240ed4001e0800d8b0056308034082d6970008e880480803be30063a8806260f16c006406bc4c000e08056750090d0800a1000043290604800e41e90001ae08005bf100bfc82ae08028bb002ab8802e080671f001284800808005cb04ce7c8042,
  0xfa99400100806b9500084c802c16113401c60ae10800500806bef00a1088058080002b080026b123e29408008008bd0b4178807e3dea94003608169ff0005908004080044997b438803808002b30817588028426858002008012bf0115a8806414d48004c40802ce300840880523dbf0c0042173d9000020801e070d2c44800a08003d7007b48809825af38002e0802f45007284812c0800d0f684b9480ec03e1bc029e09444000421dc1e4004416757c002a08005cb002da08004686478000e8ac97c00360316d0000c1126b8005e49d724002417022c005608003550a2788802834d20800d40803085001cf0805219889400ce01eeb000160a0dd6f00000c80380807195000dcc806008002b300efbc828ea0092801f6080c7bd000654839c0800d8504a0ac80120868f53000150800608024dd017acc80848c508c00120800fd35329c88098,
  0x8071870017908006a93a8c004c324f9c00020802593060448801c08000fb575fd08008919280002408006b9004bf880540803b03001f30800408005cfd9d8f880f808001f7016508804608009d906b9f48012080329f08920880380804a8700bd0880c60804eb500c59c81aa45db68035808006d3005ce88012042024001e0813607003d988012dc080c0072080016108001fd00be8100a425c64800108322a8006008004fd2e21388050080199314255880ee67245c000e0801c81065e4080420bd62d90000048006094a8f500001080124a79940184089987d00003c8020220f3c00f60679d80034080a4d1005190800e41a10c0024627a6401ae080026508e170837a33d024010c0800347028434801813965c002002bb8c001c08305cb00009c806e08e1d87000020803008000ef03a34080580802e2d0a00b080182b6aa00030080ae6b000780824e0800b5100364c806415cffc0008,
  0x8007db3c9f988010084e21b00007880321d6b040066450bd8003a080025730a49480189ed18c00188ef2b4000c02cd6c000e02bc40000402c4180068080010108002c50a947900840800e1700536080900859acb00004080723984bc00e802190c02a23f096801da212b6402a60800f0d001018812408003a10885008008080073700d2508012249cac007008003351bfc9c808a08000df049cf8802c10cd8000700806f61002220801eaeb1e4000e080016700fb98802e18c63c0030b14ac4000c080001d146c4c802408023bf06a0a4805c080e275000c8c811e50a49800560ea3dc0004175d34004a08009070060b0804657ddf402640802b4f018a2c813e08016e501e120807a1aea0c004e02a7f000e20f49ec000202fa5800220800a8100d65c839802e04c001e080404301d638801c2d2fa00032082335f0000ac8006,
  0x41cc40006080009d3d1aa88048080652101585880260800281080030500eccd0028085b8670000b480b6c4b3200028080bb090016b0803008014210683d080440808fb7001148803c08003e51471f08070080036d05037080501dba50005a088be230000648192284198051a04dc7c009808011390015f4803408003cb3e51c4800c08020ed002f04810a1153a000de0800acf009c1c8114081cc8b0001e4804c2fbcec001e5e0fc8001401e340003c0801feb00125880241bb980001c080009d11c388800e0c2e5400100e09c4001808005f30060e4800c08001df0af7c4804207cec0003c08002dd4eeaa8802a080010f73da3c801204eed0007808087dd006360808c0801093003db88084081626b0005c0835208136430000fc80420802135004548841a08000c506e814820002fabc004e080478900131880220806539009294803e0800e09146cf880540803871000f208004b9a3a8000208019b10028c4801e,
  0x80496d00c764831208059ff00616080ba086656300007482d008006cd0284e4801e0805e9f0021b08028081b4ff000240800e0808e1f001f848040358674002408008f5b3708480840806ac1003b4c802a08037a905a48081641cab18000c022f6000040800067163a58800608008510142bc80140800abd6c18bc80400800ce50031448012080015b038940806c08000ad080028705eb7900e479cce0014a1dcdb4017608023330069e082100800fa314bb8080465b3ca400c808000ad06a784806408000e3080013d17bc2d0050513a9c00160319b000f80805b9702cba0803a08004550800c480500201bc00180801edd00f68c8046025f50003e022fdc00820809e3300021080441200f800240813fb70004c0804c080a229004c98802608000712048b480c40352d40020080006bbb1b4c85680800577004b84800e01d518000a05b884008c33a04c002e08001cf53172080420800b0300201c811c47567c0190,
  0x8024a101b33080361a703c00142af3ac002234e498008cc0c3e000d0025f80001e10020c001408011e73ff23c803006b2dc00cc080f305004f1c81980b2e94003023ba84016e270c3802a61356bc0222387248007c0802a010086d0807a2a6104001e643400000a080020b06f72c80b41e97bc001201f560000608b4bff00009c80ae35c6880060080003d15d878805c0800b6588f180800a0800f4f07f4048036080037700b1008012971394003c06ea6c00240ab81c005408002ab07ae74801e0802ba9006bb881be421604000a2752f8000608204490003e48032091ee8005a080121d030a04802408002935beba4809a0800191177588801e08025ab00129c800e080012502dfd0804007281000266dfb140028080332b001f2c80680c4527100000480229f7c80002a05193c006608034c906b5e0806e,
  0x950cec0054469ec4004608013d9001da080669c381c005008005cb003584803608011fb004738801e090f6f10000348022098bd6700001880240801cf3024840803208302b30000ec80300e779c00c6080013d61e1d0828e08588f500004c806a080146b15018080de080afb7001b548042080170f02ff40803208969e50000a480a60801d5302f370801e8840f4010a083989f00014081e408086a7003a6880aa043dbc00e43493ac007001e1d4004e1b68a000140362a8013e080963b00026c806c69da24002a0e79500012080074b9e593c8042bcc6c8004c0802ec10310b08048022bc00006080094f00183c801e0801d4b00fdf8803606ba8400301594ec01b008009ad11d2ac82120f83d802c80801877002fb881980ad89800020800de5008dec801e01b4a800100811989000168804e0806fd3000a2c8014081894100037480d218d220000a0801319011514807e,
  0x36cb800360800463004c6c801808027af060fec81ae4d9070008c05e318002208005039185c480080de6d400405a80dc001e0800049080023b099559003014fbf8005a08008053b994c806c080036d004d1c82300306ec02dc0360bc000ca6ddec004003a1040024101334004408003fb01067c802e523d400014337ee800460804dfb0252b4801a08029230902788198081b34f000478801208ca71b000014801c090e1c000202a0f8002808001153614888012159edc006601b0a8002a08003d1050d54804e5cf238001e04a4fc00304f5c9c000e08036530030e082500e46c0028403f788039a08098510001a480200845e2300010c80420800a1f097b40800a114c9c00380800f4300140c80040800907004c74803e2548d8001609cdd400c64b9d80000cb4e6e8008038cae8008e0503c4005c,
  0x4cd80000240801d3f000e38803a03df8c00aa0a1acbd000010801e01a5b400040665c4000812b5c4000a08000a708000ef1f0159000c080232f03c6f0805c0c75e80004080103902b71080cc0915a770000188038080e58b0000f880be146c6400380a52ec00c60bf990025008f730062618aab40022080008b046200806e0800727023914801c0800329037794800e08005b301109080d601cfec001e080273502a1688006080e017000144801408021dd005ecc800a19a520000e032ddc00221614c0000608d30c001a08001eb018a008012079a8c002e077b8000d40804dc9001f18805a0802b5501115c801208f50000b40800089068af8803c532a2000160800f4713068c804e080026908002770103f9005c0800e9b34846080a8056ed001b008096650091f08108080f42b0003e0801208021af000d048028065094004e29577002ac085cd2f0000488128,
  0x20ddc004808066c500908c807e0865e030000808066137b6c015408048e5000474818e022db001e47a8638002a083a2f100054c803209cfb0001207087400307ce82c001e080151100587080720800a8b00f0bc800a08cef801b8080049d8c054880e26f9294003e058928000616487c001608012cd04b87080846921a80008d7c1980016081a30900159c81140801a35003234800e01cb98002a0801741001394800a393ea00056285adc00b803c06c008c080025113184c802808033830051e4808a411f78018808005f30a433880100f5d480002473534001e0800e87001ac880e81139e800d808000e52405b8863684c024002c0cb0a5d000004800618edb80048b000780016284d3c001e6b4330001808001150424e0802009fa60006c705c28000621d754000608012230283708018,
  0x801f0f014e74800808011ab005254802a0803ec50168a080b88194b000120808f2d0001bc80e408e5db300003c801208014cb0d9f20801e08019b1006e1c80aa080169f0282b0800c0936e80046284a24004a08019a91054b880041d68b0003c40e3d8001431cf70001e081661900012480b8085689d00008481b8a5a10c034006d17c004233c1b0002c08005e7711e388130080010f08008dd0111d901feceeb3c01a666a7b0003c08007c3025af8801808000b31dc0088018081c763000128800c080834100cda08004080153d0275b8800624e334004812ed9c0002080064d01e0988018033238000a08281d500015c802a45bfa00030080332f08b50080200481c0016608089cf00a6ec81c8080157d0042fc811404d6ac011a08b7a09000018804e08001e70140dc804a083070d000818803a026d6c005002f12c0006080109d2d2c08804204138c00ee08015170127f88026,
  0x802f6f0399448076080033700a140808408003350c6018804e4dfea401940805afd00940480b4080017b04482481b43395dc003e097958001c080134f03561080200806d0f000d9080a666e304016e0805ea5002178800e0809299001394802a08011631ad808805a13eebc00040801d891433ac801e080002b0bf0a08030082341d0000c0806c08007f743267880800809271002ea8819203f5fc02b609ca3d70000188132d22454000804e7340036080074b017c98810008078e5000498809808031f70012e8801631aff401860921f0000215335c0006080230301bd0080040800a2100bd7880380800a49008c78804808094c300960881780852721000198800c1dc310003002b830000c085830300007880260802867004dfc80900394940076080023300d02081700800c110bc3c083ae9ebde400de0800071db9a7881500834915000058808e023f64003e080bbcf00025080640da6580012,
  0x82197300105c801e080018536fa50802c0c0ab800240803607013b7080460800bcf0019ec800e08d1f23000038801208005d500341c8136080060d00304880140800d3f00d5708072048eec0132b3e7c80342080829301527480580800305080033700609d00480800fbb09215480562b81a8000a0800b5d066c2480669c95b800060511a4000edc2830001c08173ff000bb880120dd5d40050042124002e082a3ef0002e8821c109e00013422971801f0095980b00001881640841ab30000b0800a75a824004a08139db000278800a060f24000c01b06c002c08098090009048012077da0000a0802f41005a24802a03ad88009211330c00d0080b00500041480c08c42f40044348d5400428eb5c800b208093c700582c80ec0809c2b0004b480d6021300038608001e700dcac800a1feea0002608425150002fc80700802849004aac8018080bdcd000b4c802c,
  0x84ac4d00003c804812684c00d80802d43003bdc80020b8e98009a0386ac001808003f5008bbc805a0eded002cc08002f519b96881f20c186e1000004821c039b8c000614ed90010e08079b1017e2481864b9f2800601bdf1800400800e57003168803208012bf2becbc802e0803dc90008288042023c94006608009eb011208800203c3dc0012080ce0b000170806608008bf05c944801018ad9400320801ce100190080040800e170035288030080051b086058803808000bf030338807c08006410034b080140838f1700006880700800b8902eea880420d7f64013843dafc009e08028db000578809081d49805e208000e9026d7c805a085e2250000a0800a08075a10049d4800e08106070004d080b27df1fc003e4925b0009c0801979087758807c0800aab0c85e08012109854004e0805aa301b120802a02e5e4003e0a2bedb00001080fa08033730087cc80c607b5100042,
  0x80319f0014588036079bfc003208014e7155918803001aab8003a15b6c40002058700004608007cf1a601c801e9b99e80050080045535cfc880041ab05000320804177000fc4806008027a70a09248004097d1c007e035ef80050080a72d000c588040080c41f000c48801a08cf2590000648046081359b0017e8803608005a7007d04801a08fcc800121173d4002a3423d000460803bd100369c802c3b34c400100223bc00440578440072502a000094080d2110016f8801211ea94000608000b303f1988074080040900c940809a080016f00ec94809e0800b9b008e90801608009710ddebc801202a90000620815ae7000154801e0800a8502f80083fc1925080004080017f08001d303300100e608000a3d9e38c805aa32e800042080ec0b00238c813e08005a7070d80806a0800b0300267c801402b01c00780829ce10004cc803a080224b001020803c080b48b00a638804e,
  0x8021af01f9d080221566e4006023c4b400f80840f030000ec8006608cb0008e08549350001a4804893a0ec001a080014b8db510800408001a500c9a8800c03dcb00120080060d00567080c008002839573f080500801933007370800a0805261000dbc8006080165516ebd0801428ee48009608156070001048174080d73f000d048198884dd404d208003d108004c700642100381a6710001608009ef0c8b14803090531c0080088e5c002a08002f50084d080300799d0001008001bb1f6c5080124d3ed400389b37f400280805e2b00ea0c806e0803259045b30802e080204d000f9c804e790578001208000bf08000d301f02d009e0802875000d88803c4eaf0000460a9044003c080011548e42480420801d9500af68802415ab30004e01d37c0128b00dd400c4081176700189c81b2080033d034598802808fb680030028f0801400800e9b04ef08802e0802b550847bc8492,
  0x3b7628005e0800dfd01599c802404641c002a080008b056a9081f4506518001e080c9d90045ec833633fc80002e0800acf00618c801a0832a0b00007080100800b030fc990801204d6c400540a7b56100000c80120808a0b009ba080260800eb7003f7c8024080b3450006ac807e01a1d0001ca0d5c800060a80b4000608000a3667b00800e16502c012a1000049277bf08050b11970003a22aa240152080a9eb000218842602420c005e81d230004e0575c4008403c0240018080109d00ecac800e2c50a0007642b2ec00e608085d300e3f881860801de100170c800c14407c000a0a60b000320593ec001608032630353a08072080877100174c80380802e0d0028cc8054aeb15c009a64c7d0000607dc34001a026050021c01b59803e408009ad590bf080b2081054900011480540891b2b00009c802412633c0056,
  0x410580050c544880024afe2e0003c326d380012749f54000c2f371c000404c974002608003c70ab178807e08024fb01e0348084114fa4003408009f700cdbc80e6080e401000c2080c4080c96b001038808c8e3600003408000610270d880b408002e3026f7081fe4b227405720802eeb006dd08012080fb3f001eac808a08020110020f8801206c064000c0822f3700017c80340810271000e1c809c059bec001e08331af0006008038037c70003a0820f830001d480267b40d000520e889c000608001cd08001cf008821001421aaa80064080d2350001508048071520000e08002f535a5248024080391d000974805a244528016c08c21cb00003080864e29fc011e08059ed00e0b88018065b68006e06161c001e08024a1016ae080e8798ab0006e0800a7f008bc48036113e58001002f32800987928a8038e2e6164001a,
  0x87bb9f0000dc807008017c91f1d84800c9950940018b8a6340002080073700abb8803a0e7534001a025b500006080397d03703c8016290208002a08005db00c5dc801213f0200044210ea8004008008f9004278808008010c903d448803c2c7e60012a083efe700003c823a01d7180398100ce80016082580b0009e4810e0800119020160803c02b5a800bc0c2dd00018080077902978080640681d801d412b9100008121600001628e6540060080044f0761dc802c13951c006008151c300055480100e8adc00146531ec001e34ee48002808005f3026f288006082bb610000b480aa0325780036080153d0591a482e208002dd11d53883b801eaf801580313b80034080118d0a0b90810208017e1019ee48002080002b08002f9115649005a08113510000dc8016080002908004e10b90b9012c0ab6f000240802b4b03e2f8801e0800fd300117c8042,
  0x8003d178f46080660801fff001ce48726150778000a4a3a3c000608007db0053288060080035b00436880440801d950029208012080147505b414803a08225890006a880500815869000518802e083bfcf00009c80060800ae77c038080d4973408001008001750225a880cc2216a00080086bb0d0000a080220ab654004e080c893006fc0802008020e700ad00800a080062f07b774801e08092c5000930806208009a912719c801c1262f4000e0808c3900987880180800a7f002b58807e08010a5007d548022088c0800240e18a0002c0801a35004208807c0803463001470874608003050062bc80b24ab3e00174049c98002cd154e0005e080085d01592480246e87f4002a080142f00895880540815e51001f2080140954c8001c0807cf70051008008b612f0005a38aa04001208001d300bb888046080112d00405c800e08005fb138410801208029bf00a8ac80540800e091dd46c80220c5e20003e,
  0x800377006e188016080038f01062c80720802cad007ba880180800329014b988020080078d016258802808003a10074288006193f5c000801c3640054be09ac000c0800f0b0010fc801c080422303b334801402ad24001c0883f7b00003c803208008511588d0801e0dc38400220824fdd000330809211c4ac001c10323c0056c3b8e80006c83b4c0022080134f000d68800605669400540801e1304eb7c8014d8934400a806e62400be08016bd0e71b081a601ce7403c40800bb704a82c82fa08018b302839881440800e2f001620802c08004b131dbd88034080749b003de0801e062dcc006202d0e0002208022b70ff9848008080025900b05480160317a0004408845b3000028801c08000a301ce60800e11e8f400600f28fc004808003f119dc3c80280800a6f50e164800c080084101284c81a64576c0009a080076d016f74801a6c6dd8001808008831d2dc88084,
  0x416b0001e0800f4f0056148022083d0bb0001b0808a0806d7f0010a4800c080001d08004c1131a6d005c0804dd70018dc80180802acd05a6d48028093355f00002480840800737045e3480300841ecf00006c800e0806c2900e878809c080c577000df08028080009dd3470080180801c13027690803007ac100008080014b080036d00b12100720800be100794c80c6080468d00041080fa02edc4014c138d04042a08006b9123c30809008032a700dad08012036e34012c08013f9000dd48090082d6fb0000e4802608007cf006f088028080062b08008e9002a79001ed4a36c0030dd4d5c00083a0b340072080316100383880ac11df30002c08016ed005d388018a338b80070080259f0686b8801a09accc002808006f70130ec8078082c3cf00021c804a01a560001e080f7090001c4806008023c90c7a74801c0800b9900b2a48014080ce650075dc80520800a7f288de0806603a4c4015c5eae5c068608066cd003e30804e08008cb03be0480ae,
  0x815fe9000684801208024a10219a881b28683ac00123b306000280801da700c15080060318b400140800371010834802208105cd004968800201f27c001e082e080042080043f2c536c800431353c006c0816aff000954804408005e7047cfc80720801ae300497880be5148cc0008080015d0142cc8042080201b02a578800408009850023d08024057d98002c080d5230004d080600c383001da080377f0014a48088348324002a66b3b80020386ab8003a0802a1d084b3480bc0804d6500f5e482ee7cf4300220d8681000ce03b3b4004c0b0b5c001a080069d00f20880040806df7004980803c08019b5002658802408001510800287030fc1003008009ef44172080060800ae7008874805408abac000e080da0900013080c00800c070328908024081df1b0014c88052291744008c081e3ef0000d48160081679300231c80800804c99006d6c8088d073c400f216406803b4,
  0x80ff650004cc82dc0801a93001084808a0383c80526080539901674c8012341bf80018080001d0aa1788030132a68006e080247900148c80b40802fcf00440c80be08007ed654078800807085800060808e7f0050fc80640800035080041b06489d001206cab0004808072430004808030080864d0004e080621600940022080999500f3d8803c02f46000300805fe30006c0812808057a100157080d8080a223000ac0801c0805639000af884f20806c9b0003e480200801c4b01ef1480b208000bf080023314b08100600804e67019d408018033330000c08077350019c8808408005d506db30802008001850b2a3080a00354900024083182f0003488002081295b00061c801605a978000e3196cc0066080003d080035506e0f1009a08000533b2b3c801a080019900a07880161ed1dc007e08366d300060080060f726c00800420ac002e080009d0598c8807a0800a4900204480c006f76c0094cbbe840584080253d006a0c8154,
  0x84cd800ae08001c94727f4802c0c2972d000004802204aac0005c0800f5b159298804004cae80024baad400134c04ca800de09a37c003603d49001929b008c00043f91140012082654f000060802a1493f4000608011c5000f00802008018eb05ddc081ce05ec3c0004080092b001d64804a082277b0000e880940856a910001e0801e080065b01d664800c0f525c005c08b37c0022040890001a1e223c000a08007130050e880cc08001b70108f0816a0800ab50e87ec8016080014b0e61f085be08016970014f4800c078a74000e01a4800010087f600086a7e54400c0080059900394480185eb13400040801c4500749480c2081435d000ab8800c93d100004e12f9d40012355fc0000a03bd6c0018080051b011e14803c0450e400360807835014ef8800c080013708004c7017701007a020ad40064080003b080003d0c23ad0050,
  0x5a2224008a08021730098b08054488908016008715b500010882ae0844a9100026c80640601bc002c08010b100ea048018056f44000a069e28000e08003fb0169c4801608054350132c0804a050c9c0010080032906e91c800e76565000a2080e09f00044c8348080cff70012ac812c08043c701221480400519240014082261f0000ac801007182c000c080894500093c8030081824d00012c80180800115010434809c26b77c002c0819ab1000164840629aaf8001a080258100085c802a07f090001c0242e8003e080dc9d0005fc80820f8b680014946430000c087ec8007e080fc65003584804049275c004e1fc620006008500bd00036080840daa4800720801159002994809c036bdc00680800c3100a2d481360800dcd643e0081020800b6f0b280c80500800cbb00a7fc80883e334c00020c0b480138160d38011402aa10037c,
  0x8013273817ec801207c590000e0ae364008208001a50cabf080600801229002f10800c9aae98024208050b7003d1c8022080eaeb0001b0805c2f5838003c08424bd00004080d234cc0c01e46a2b04011a84c060005008000e901090080480800a57005590821c0bda780030080038b00a8e8801606ea9c001e08013570129f08138080a76b00090080f0080144d09f5a0805093ba80003c4134c800120800de700bad4802e0823c6f000c7880480800779692c88800c08027e3006120805616ebcc0042099b6d700001081a8082f405000060800205846c03240603dc006c05a82c004608031910005108006098b16500000c801459111c000a1414680168080059f68c32881fe0803085000bdc80c008029690c02c4801e08021af02b7a0802c080baa10001488054d0c76000180800b4717f9508058080006d03de00803230a8f4008208000e91b082880300807af900aa58807a,
  0xa12f00002208001c9009c3c834e080017f184c20802608781fd00004c807e080011510bb0880520805077001284806e643a9800e808177b300085881647034c00060146600001e041bc4001c08009e30017c4802a04d98800261d4d24001c082195f000384800e080031d00ddd8802ea77ccc00a8155fc4021e08001eb013ab082820801181003f4c8006080080f00b7e0801014da80003608453bf000114802c05ee940016568e3000121f182c001e0800a13027f9080800df6100046080006d028a6481e80800305036f5c8298080227f0163a4802405cdfc001e08003471ff9e0807e084c7150001148014080020b00925c80100804d5900d05c8014080590300277480300800c4112e80c81cc0593340156080069d55f7d08170068930010e03ebe4000a08001eb39f000802aa879ec000c01cbfc00020b75f0005a080199909b0ec803c09a99c0088,
  0x6234000020800ddb00985c801208015430e1c58804e08017f3005fa4807e2454800040080172305e500803e0800a570016e4805825b83400240e438400a408de7401b0080064d008b2482c80840cbb0000e4802a080001721ab008206101434017e3aada801aa080003b08000712a498d002a080ee09000b70800c08003d70800409003e89004a080d1b1000364801e091df8007851b038008e08dc9e100003c80440be2740022036930003c03bb980032083614003c01f11401181fb87c010401c1cc00a208003ad075ac080a0080565d002e808068da6cb0006a080028108002c502ae9500b4051eac02de3e40c801060f1734000e080009508001990fa3d1003c084f5070003c8809608053630154c480040490ec00660806971000438804e123a44000e083b7f70000e0809c0a1d68000c08004fd2106b0803408efa41000018805abab55c0060028df4001a,
  0x1eb24005408000430800151095d7d006002605400a204d030000a0800223006dec80360a4850000608052b1005fdc80140801565007814806403e36400a808078830005ac802a030b1000300222f0006047a570004208001c90209f4800e89d3d000220c7794000c080006508001d304b30d00a808018f5078fcc80180865629000204804e0801aff204b58803c133da00018549150001208000e305f7b4801408001df019ebc80120804177000640805e080312d005afc804a0801e6d16cfd080400806e03005fd0808c0824de5001148802a080969d0001dc80280934897000024801a080008901e50080344675980188080030500c848807c06c990036c0482b8001408013450b55b0801004ba50000ca12ed8001e08c094d00006c8098080559700253480b808014a105ce74826c1be6cc017e0845f95000348800e0706e40060080006d03ed14802208220df000588801408080f50002e08010,
  0x2d03c030c080008901c76484b00805dc10173048014080b82d00481c801609e8455000018803e0800137080017f055d75002408001fd0fed94808ad41920006a083d0c003013d7540002a28048003c080157f008e90804e0800fd11ee93c801e09d4c800e408005290063b080400c3db0003608041bf000f9c803c080281f0941dc8006080004f2197e080240809a0f000528808691796c00d6c2fb2000a4056b88001207bb740030080795700a684803c0563fc0036aabb100078080061700520082ee80125c018c080277304a32481ea08000c5080026901bb29007210afc40038459ff40034597b1c001e918fc0007208002e3032994803c0813b1f001d9480120801163117e4080140c4b680006080954b00809c8022084f48002608c08c005208006ad16fba880bc080083f8575a08096208ba40360080319103f9dc831216391000940801b7304276880e6,
  0x8a62b80392080020b08002dd01415d047808c1b3700006c802c7b692c000c06f8b4002e103f38002008001df00b458802e79a6ac001808023f90e05448026080010108001b715c111003688663c0072080134300e300800c0777b8001612f33c000808009430080d4800a080259d04a6288036081ab330019ec807401c994003a01a190000c0d65d8003608004c705817c808a08095f9004e18804479cb10004e0805da9000e4480c408000470679148392069d78044408003470198208030022e80002a2ccdc40046080061188e960800ea0ff1c00dc33c72c0036081b1c9000120801e4b2b7400380806c5500022c80541b6fa4008e0817c8f000690800c1c9c0800020800ed500ead480540803c850321d48022080016f02f92880306a051800a81255f8000c0f10e0001e29cb74003c080e39f0008ac802a07ae9800428d13ec0048,
  0x80ecd7000bdc804228f1a000142186c80060080014b08003710100b900400b6688001a0801e25005564805e5b02a800180d3a880066080023b2cfc04808608023350161808064080004f08006d30505f9002453e35000020801105000e5c801e0204b00046080016101f26c806c080029303906c820008033eb00606480060801d9f000ec0864e0800301005bfc811a08003e55ed510800405f17800061cedbc0092080363500c5a88070080019903d368800c711fc000120800eb709dc5c8024080082900e16c8014082e72900070c809608023bf09b300801e01b91400521000097766ce0801208017cb004134800c080028d1b885c802a30975000020312d4001825a1f40066080004f2693f080040800233017f58806c08006a12873108012bf0f7c002a160d58002a0f3744006c6a026c006e0834e1f000350800c0800095020078801c0808777000360803c097acbf00001880420eca0c01ce,
  0x80059f01bbd0806801ee80001e08012cd00293c8072440f60001c08022ed00142880aac953ec003a080018500d26080360801aa7000894805623717800281cd9e80018080092304eca880c0051678000608006a10048e480080ead340046094e600020080457f040420800408029a1057e28801e084b3a900020480960800d2d002e5080cc08050e302470880180800f7f166cf880260802bf300251c806c161c2c0064080007f08001af3c2e75045802bdcc03a604cbc000aa253b640010080083f04d4cc8012080392f021a08800e08ba0a100004480160800d13008ee080300800e5700270080086ffe500018c5714000360899a5b0000d4807216061000d0052e900044082ba5d0000e8809a5b830c010a0800049079000800a0804d27000b64805c08002bd728bfc800c08078fb005ccc807008003a1737a0c80ae027a20023c276b18028c06477000c8080006b08001850dfe41002e,
  0x476c400380801cc901c10c8046081c385000d6880560803565000d04802e080004304f47080080801c451be600800c080049d018c68807209f73c0006080070900390880180800095039bc88010065b080048043f98007a0800089089884807eb3841800ea08008bd04970c804e02bd48008e03758400a81109ac01a00838d73000074802a0801c09001b0880902ef598033408000c714d21080300c4350001a08000ad08006d90200b501927a2df80052080036d2ce4c48008080a3090055b4810e080425b000c58807008255070010088066083346f000054805a7c2378006c0ea570000c0801583001c388006080115f0f119480200809215001454801e4452b0002e031cd4002acf22e0006203896c0264080017b08003350331e5041e029e3800120809299009c3c801a080016f22ff00800a4668e400de0800fb55f1db0819a16d794005408447b300004c800a0800a390050408078,
  0x9335ac00200800a6f0020bc80120814f0005233ed84004a01fc18002e08004810042cc805a080022d2e2318802a114ccc002a080337f02fdc0801e080715901038c801a0800f6b00a4b0808208a78c03980804a450013c4849c08b62c700003c802cb7004c000608008bf02c60080180827e990000b0809a080010701c11c8054b8107c003e08967d90000f8800408df30002c080003b067d38804208025cf04012c801817978c002e2aa9f800ced238b40058080003d045954809c024d440066080576d0180d8804a08204a7000a348076080009d021bb880020800b154c06ac804c6b92d4000e0803a2701b280803a01edec008008001fd00a384801c0800d8b004fbc8014081392d001574815a080b6290021a880ec068ba0003008aec000820dd3940048c1659c00484ef4d4008408203330002c4815e0800b03002608814e03f56403a20805f350035588072,
  0x724380024056f70001408af8a3000068801c0824dc3000210803208155e30032fc803a087d3950000788018027c4801ca0396740030078e74001c08009e3002fdc80187ece640006080af9f00036080203990e000480800773003cb0810e75d06c03f40804ccd00138c8182100007f4909a882200237780006080189b06e154805a096e88004a080c385003d94803a08018c1000c0080020c331bf00000480180801145002f5c80040800acf004c1480380800f070015bc80221a32b000140fb0c8002808910310000a880066cf744002008138730004248012080052722392880280800259022908803808034af0005a8806003ef08016c0473d006b60815f290000ac800c08005cb087c7c8078081d4a300022480281415dc00140801381003eb480240805c09000d34806c08af5f100004c805a095481900001080240a1f78004e08008e1002c14800a092eb73000018803e37a8940004,
  0x5d1b0002c08570730000b88004054b1000b6080030126fe6c80180804ce10005e4804e08068090106d88034080195b001fb08014cadae800120800d3d001dbc821008003b90112248160080271700a9a4857e0800eed0033f880060365bc001c13c32c006608008e9035b988056080269b024cac801c037914001a08004cd080063d003401005e080067904a7fc802c0800b1b00ee54801e080279b006b508016080161b145e0c8008080099b008dbc801e0829ca10000e8800a0243b400a801aa54003608004d500853880680826e010005f8802208330e300009c800208000b30bb39080422adb040016023b20003008003ad0af140800215d064007808021a10462ac804608001370c5f4080de08025d9026394806c08004bd006f3c80ec080051b0034dc80a604dc2803c6080002b080010d07641d01ac085c7c0054a9318c00520829b390000d88038735028014a080016fc239a4809009d440700001c80580800d8571ad8c8006,
  0x805e85000bc880f402a27000440802395000a288004080085f32aa20801e023a0c00240b4dd4002a0800251bd9558805a025df400c002ae4c0120092966d00000c836e166e58018a0801e0b071c7c80e00aeb0c0016086088002c058fa0003002c200000c08031d5010b2880f00ab548002408009491700c0808e0809a8b00033c803808139bd0001c480240803b9f002b7c80040b88cc000e081be8f00137880880c5ef8001808061b500a5a880080805b010026488046080327b06d9d480660819d8f000ea080ce0804d0503d924800a08022f700099080240806a0700a518804208000971f449c855e080062b0b7ac881eed4b7740006081432100020080220807b9b00f42c808c14e8f4006406af440066082029f000a5080c00804fcf0012308042080dcbd000144800c080063d002f94802608009f50340e8802401fca00030041c00002a08012233b8f0480240ba2fc000a,
  0x80094d8dba98826806b8c8005417e380003608136490026648036048678003e0806d0d00943c80302998f4001608003350133e0807e0800925004614800808169fd0002d480f408010a5048e9480601f008c000e56f870002803fa80021254f134017a080a7b90003e8801c053790003808005653c31c0809077de20019e692254002e0806c55009648805008078610014688016080871f0031ec802a0795a8000c0825723000990809e080993100a2f480a207adb0035a1cf5a40030080368f019d5c803a0bac1800060812acd0012cc806096fce4002a4c61b800321837cc000a501ff0004e080048b338b8c802a08092e700f6c082d8550c3000280801fe7000b40801ec2fc0400b639ecd800060802f29001d3c807c0800cf70094ec805c08002f9158bfc80cc080ba5f0023d48154080155f00608480140803f91015afc80ea0ea4a00024,
  0x80161b16f1b4806a0801fb500349880c208016250011ec801808004cd02a4b48006135668000c080046902bd908018047f8001960e5ca400e60818d8b001a188018080fd0f001208801808027d1002df8802e080016f26fdfc8008080124700928c808408f6fc00940809f3b002e8c801208001fd0430f88062085a0670001dc805e02a9480348031d8802d21ad7340024080017f080020b009a4d000c5bbaf4000a29de40003e063824006a082906b0002d0802008a9500016080033b06cbac800608001a305d048803e0800f0d031abc80520804e9b001458802c080b82b00250080721979e40006032db0001808002e701d4a080341ae8780050080069d1abd38820408012af0020308120080041b0aba1082640804d650021e8802216f86c0032757c6000280821a670005d08014139888004e2c5084005a5c68d80010180000b418a8880240802f0b000bd080d807c74000a4,
  0x8299ad000af08084101bd8004e080e449004e348054327824025c0be92c000ebe4cb000b208002b38684048008141764002e080013908002a105d00100080801813006490838a0a85cc007c0821c610007d4804e0800f67382368804402ad4000de08004d52bf00c818a052f50006e1c0b94006408008e10d3f14803008002e70111cc80b608021d702ac80802e48489c000e02c108000a08012df02847c804a08049450054e0807008000c16c7c80801e0803f0d00b4b4821c0822643000bf480a20801de104a0588002137e6c00300a87ac0064180000b8808e4804408092b9000ab480305d6e24001e08002ef01514880a21640cc008e080035b061248813875ef8803a24f0eb4006e0b61b8001008035a1017b388078026958008408004b135ca30802408096d300b8f8804a0812ff5002a1480240800e2100f7dc80182fba2c002a0812b81000ff8801c2c9c10001a,
  0xc1b6c000367ba1dc00b001f8040660090792900001481b00c79cc005208004e100f57080440802f8100107880703fd308004e089d331000024800c19293c00240800565745734804a02b1a8000a661374000e22130800240800283d220c0800609660eb000014802205259000380800d69213e00800a73c29c00b4082b5550007bc803018e1cc005408005e7022d64806019158c001e8deb8000180800aab0f4350806c081008d0030488192080015d056244851c080017b2a3b7c803e101d200052024834001877b76400240800db7001ecc8044081ab4b00029c804e125b6000780803f0b005d7080540c5b1801662179a400480bafb4003808051110087dc801608098510017d0800803c640002a1708dc003403a974001e08009590043c8801a0e900c00360833ecb00053880220b59d4001a0801fff003c108060,
  0x8000970b84f883900d34980010490f98004e08003d796d464803c083281f00009c8018a6cc44000208000c50160a0807c04ea68000c0802335017d90802a0721ec0074082366f00091480220801c450ede70802445e208001e02a21c00205a0ab40012081a0ff000ec880480806b57004538801e080009d114d2480b808002e33325448032135488000a1a082c00260820f69000c68808203255c01c8080099b8d0f24814611e048002808169d30010c88018080041b2416c88020080092501f9288064100004346e9c0808c0800265111908818408025bd0d3ce0824e15082c01860916e2700003881420804d6b00a26c800208018f500ca7080120809a6100ea74801205e32800660800083080041b05a10500480800bf5002d4c803a0805f09024a68805a067944004808ad94d00006c80080802ba3009efc8046080637f001c98804408001df087130801808001e73ed4408058080c6b90004b0804e17c9dc005a,
  0x2d03c000629b80e402bc08001d30559448176080b5a30060c8814a0fa9040010080079f184734802a28b81000507b0bb000402d3db000380816c8b002080803a080017516ba748138080029300f294802604705000ae0464bc0190080df850009fc811604c928006c0cb1d0000461243800d2417ad400020805ced004ca0809c2f5a08001e832f3400160801a21079c80802689d884007816f77400b803b5140096bfce680006080153d021da480aa1c63a800ee093833100000c816aa0f34801d408001f7bd3a90800a0805dd70009fc80b008dd60500001c80880800617156e04808090f10c0066080094f0541a0803419ee5800060801d9f0042e480380800d3d0276d4801c0edf2400060800355008f58802a7805640072080002b100005907e6c100a80803a51000b708038080262907b38081380900b001da085e96d000134817a,
  0x8001cd00c6e0823208b8643000024801e0800e17001bc080a8082650001408047bf001408800c0a1d50001e8f6da400d6340488001a01a68400d2300010016c080094d01630880e60398e402025fb87800e402ee00000c080067f013c9880500356a800060800c2500190480160808c81000690801828e12000062dbe8c006e06f7e80018b4e8d8000608247d300067c80c6766db001ce7fc2a4024c082528b00018480e839588c003608012310498c080129a1cc4000208028d9041f18807206d744000c065914018a156a6802900803c85009128816003dc08001e080035b098afc8008080894d0027ec800a492e88009008af87d0000a8800602b8cc004a0800923109fb88010333678009e26d04400540808cf30001b4806a08f91000500801247002510801808027b300f1a080780ee8d00058,
  0x8081df002d4880060805ca700087c8092080276b009668802208002ef00b13c8050053b84004c043554004e08010a300a800824e027c1404240828ebb00033c8006909f90001a0800f6b001274802808000d30a7c64807e02b110000e07daa4000483dffc000c080009708000a303f71500540804c570012cc804e48915000aa1735ac0156080348b00d37080360202e400340802f51045eac80540800acf102744803876636c007204cac000287b8fd000320802fc300412c802e0800251023730802a080539f01f4348008080009d06cb74802822f3bc00121000047381f788096716afc007a0925aa100002886121b51dc001008008330484a4800c08004fd02d084801208005ab01cae8804a08006ad06fbec8022026a600006ac8cfc00060801ee30048a880120800d3d749a84803e080ea4d0029188040082bad100073880800800251018f28801e0803af30011fc803011e0f40156,
  0x803cd1000440800a08008830ba09c80b0082a4ed0003d480d008002a502b8b4816408007eb314eb4804208012b5004a6080640802fb30008e8805c05c1a0003c08005ab8df2188034080a5e300030080ce193ffc00a030b04c01d07a41fc0252026ba0003408001c104e5e880360806f9b000444809e6f9290000a0282cc008a082d865000078800c4b93f0007a0810e2b0022948012426ab800a008516890000d8800808005f30bcf98802208002c50ae48c83d8080c4f10004a4801a08003c700ca00801c0800d3f151218801a08076b7000df480280800dcd0a488c80060846ce70004c880140828bcd0003b080280dc7400008d99150004e019fdc01f2080980900c97082c20802c5900ce94805a080d34b002cb88062057b4400760800295076ea881343e33e000c00800281031420805e0803f650004a4802612efd8003aa15a04001e3c9df800625d1f54000c2308340142,
  0x80858700497c804008003b9b51c94802a08a57c30000188008761d9800340800f670e1510801408109d50001a8801c080051b378bd080449ff4e8003c08000ad03a75080220fee14001e0806cfd001890802c0800b23006e08801846f32800a2057a240078080444b000434812001ada400584a7054000209a78ab000020801c082ed800320800bf500c4cc804679ccc80036411b04002408004b1030ffc805c03187c01741e3c5c072c53391400160800ab500b76080241050d80024020970001e16c3d4005607a64800340a7880000808000ef0800233011711002808002c50d1e20800c080335f0112988012080480b000564802003040c003a089bb1b0000f080020812347000284804c08030670073bc80ec08034e100345480640800ef9002a24803807a56c00e80804417004a7c80020809c2b0001d0800a1a418c0032076798002408006c5049f708018,
  0x80032908003e5007069001408020e70db490802e08001010ff234801a0a6c400030565820000608152b7000184801e080f40d0022b8803608048310022fc801c080038b00684c8078080009d508a348018084106f000054804a08000df53f2c080060a6ad400060805e0700bf1880280800011776b68800e2d641c00a0a9c1ac0038d1e9e400c00899eb3000034838a394b9801ce0804429033be482a0080539900478c80280296640006080019909f540802c047438002808c1cf3000018801277efd40054063d8c001414d3dc005a08035a102c0308096a83dcc00640400d40042d9159800122e767c002404cb3c0068095fe400164a90700014080083f001dd8804802e1c8003a0821d0f0004748012080005908007d3035641001e01c224001e3dacb800480f5c5800781425a801f80800175396e888270080015b2cb21884e6083a19900066c8038,
  0x800b6540e7b080204cd2d0000608019ab0ce66c80220800eef0bfd0080783aadf0001e08007e10234b480300803e4100caa4805a074dc004440d02a802b246395c001a080010f09ede08022080448f0009e4806003195c0014073a8c003c087392700008c8058088e06100006c80a21c108800020c0d2400300800f071084ac800c34a53c0006080065b01b880809008004eb01cee08060222e60000c170818000a08a1d7300003c8014704fcc003008069a300be948060080132d000bfc804e80b550002408004cf0043e880221180ec00327380a0007616ee6400320802f7d028730801e080034701fb44800c0804d5101ed6c802a09cc2d7000008805e0808bfd003b6480180348840026080177b000cd0816c08015c12b861883009fe29804b009f6d80012080103902d99c8014080062f95881480761e03000056bbdb4c004e08003d1189c0880a0,
  0x80103d0fa820801208021c1074fbc802a4737b8003c08001250203f0807217ffa4002408019a3000fdc800c08afcb500005c802404129c000615f4b8001008122470016f8804808003cb0436c8806681f414008a0800d0f4042f8805c0807267000dd0801e5d9794001008dfdcb00003c800c0804de10008dc8026af7170001c08b09800920810661004dec8042080a22f007210801e7a4af4000a084f2790001e08086080334104f12c828e2a29c8008e0800257184e6c8476080592100f7908228098314500002080a80805cd7019ed0802834aa00005a080326300158480062231400006080047f02d5948036080116f0091988020080224b039e18802808004d54a6c58801808003711827d88030164358001a0c7852300000480280819d21000d4480200b8d4400460968e800327faf440022080119b06bbb0802408000a71029a88002587b240132080222b0cd30080ac02fd78000c,
  0x80061f010c60807808008dd001d50801c107ef80012051bac000c08017f5003f848018080012503f5c480300276cc005c0802afb0005a4801e080dbcd000968802e08008bf048a44802a4579380002080268300bb3c802e0800a8ba62408806608097c30093fc80302828dc003601acd0015001d5b001200801aa70500d082a20f823401fc552c24002c0c421c000608462310003708016080554f00adc4800605518800200df688003608163070001dc807208002390a58f8802e08022b70148bc80e60228e000d00800c730e5140810a09674c00be09dfb0000208000f1080043f0173a5009035649400100803833012444800e08004c7004390803a022ecc00202a7ebc000608011c5001a90803a034614000208001330ef768805a0834cc7000064803408012370031bc8012c6cca8003c080010108007c301086100c608013df02421c86ea2b950001080801675000f308008,
  0x8005cb0370008070080052f026b20807eb16c6c006605ea88004a070edc060008ce34d000014802808006f74d03648012bd0a50001a12f9dc000a1f3bd8007408099c7001220801209725ef00002c8040083d24100005480120504d8003603ddac0024080016140caf4803e0827d7f000748803c08030d700053080765a470401747953cc0138087cf57000024808c25963c001c080047f003bac807e08042d3003120802c05a4e800106eb968001e0803bb900243c800c080006b2082e480361b0d38000e04fcb402f80d1cdc000e08009a9102640807e080a5110001c4806a0e4e1000925666d40120080904300037c807843af54001e0216200054086ce65000058801608029d5000ad480364ec120001e08001cf09d26c803e0805f77000d48801c0284d0000c3db82800f80c1d3800de0800cc700292c804e86df5001f8,
  0x13a9bc005408005270332cc801003749400060809d970007f88030080224f0010f8800e0d876c01380800047080035f1217b501307a9814002c10e16c002e080010f080019100f8890018281d7800141606300024084c73f0000e8805a3147d4061e0800c73015c58802e12519c00087bc2fc008201c128002a073a640018626c64006801b464002a08141ad0001408012080026516be8c8004a06b24005a8bd8e0005a088224001e08004cd00ce10802a080019108002bd017905003608000490ff7b080240a40e800da089068b00001c806401f80c001e083032b0003908026080004308000673b617d00dc08001c101665c800e080480b000ad08054067aa80034080010f08005c9010e010066060e340012080093532c850800ebe13bc002208012b50236d0823c8e14080130081a9a70001f88026083ecc00244b20ec001e08009590112a880600805deb0020d88024,
  0x806f65001198821c0802345023cb08010080077300b8508032080529d00091c803c2acdf40072081d30b0001308414080089b07f1d8801008007c90f2fe8800e4efecc001004e9b40006080640900bc408024080ffa70016f88026db4a6c001074a684000e08011390067908172080625302067c80d808004a3480bf4807408009ef018fc480280800c7352c7048014080040f1be2fc803470ae74002008141c50014ec8064c2949c006e0f859000460804fa5002a9c80723cb1c000b00800209043de080d0080075701ee40801202e82400aa080132d0010b8802205712c00900800025208ac4806e080935500fbd885100800cb33d854880041120e0005a07e27c007201c6080002c9f08c004201a54000c0080b213000440801c080011900dea8804e021a2c005ca388ec002a08003cb2219e0806c08003f5011be88054080074f0021e08004080d96f00130880ba8f322c0014,
  0x8000bf48d53c80ea08001fd0c3720816e080122900b3c48186080011b2a1bd881f20503c40038082aa190000ec807e08020690097b88018225278003608072ef00c8fc805a080361103bca8800406c5d0002008004d5003b508024080103900953880282a7308019a02829400a008164030002948102024e40010e02e70401860800f67121db8800e080043f0e2bdc802eb077e0002a08001cd14472c801408b95990000648072080016704f1c080040800067080008938ff590060080009d1afc58803c08000e90d0c8080140804bcb015e6880960dadbc0024080658f00215c80720800fa705a7008018080017b01c790809008004fd01a530848478b9e8005603c7cc0058080248500090c8012080031d1d8a58815e07c54c00460805455007da0800870a870000408000fb32a2b8800808064390115588028080009708001510639490086b836f4006a734da801ec083ed01000150805a083a0df0002c480b608020e304d4b08054,
  0xcdb5bc0048121a8c00fa1c4f28008a08011ef22b4d4812e0800be10019a8803a04701c003008004cd96bbbc80aa7e1490003408000110f8da88138080071302c41880ec0800427132a40807608010210148ec802c1de1840030dcaadc0004097fa2300000c80184c052400b0080395b029fbc8148080077300348c81c45c94d400126f21c8002a0811a73003014809058c9640040693e64004208000350b241080380800101022d60800a0f06840008100016703f014804c08018a7000e94800e0805a7f001858801208047a50010f4814e0f889802160800185090504826c081087300235c80462d7f68010807075800980800089080031d023ea9001008001c90987d880501467e800480800ab50191d88028036f18001a4fd894009c08001a32cb3e4800602a260002a4a341c0042080092f00f148801808071cb0018f8801608002ef017a9c80140803139000f7c8088,
  0x80013701f6c8802404c4400006080061755b144801408097b100026c8076080062b0055e0800c080004f08001af086bc900121af45400c0080004754c144805408023dd03b34c807408014bd0029cc804e0800d017ba8f88234081fd000e425b6380058084e7bd000318807e0542c4000644d810001e0d760400180814def002cf4804a08008ad0096d0802a145ab4003038062c002e08cc40005a15a4c40038250f1c0034182d0c007428cbbc04f008002f53938f480060805b87014e2080020362540046022a10005404096800604846080008bd71c80006080119b0420ec803a01c518003201b14c01c813a78c02f408036ad04498c80582ca42c000208127790003288036047c74000a0803cd10275e8800c0287d00018080036d15d200809008011c501e120809c2f0c580116044e3c000a0810aff000498806e,
  0x3de080046529a6400120800347080037301fab9000808018eb001bc8800ab1513c00560800067051ad88024128590002a01a9a4001601a55000f00800c071755f0808c49a3c8001e267b5c001c04962c004e0313f800da0800b7b0af91c828e08189b30000f883fc08004ff00428080300800eb90988a080340801183055f68802608013490018748016080094d041340802649ddc4000408001fd053d2480140840d45000494809c299dac00ca434418002a032ed40074080a3210034e4801c035e8c001804071c000c08007bb0871bc801a080048b216038805808000f108001e706ae1900660ffbf40014080029300611c8034085adcd00015c80600cdcec00180801c2b00c1148012080017508003df034ff900121c53e4000c10aff4004808001eb627594802a08003cb02293880420801aa7075abc802008006ad00b7dc834808047fb002ac4830c080046908b924806608006dfb90cf08004,
  0x801a0500f4d48002080645d017470801c080012502ab58802a08002651c901480308d61bc00060804f8503dd28804a08030fb003394801608005a702b06880e008001f3080033b04abe9002a0c551c001c068bbc00200ba43c007808002950800623005d5d01c607f890006e3da6cc00247cd954005407706c024c082809300013c84f2093c9800160801f9902045480320598a8001c080003d079b00804808000df01617080080a74a0005e080110b4d3f9480264beb2800340d28100024a6d1a800026cbe34008e1ab6c800660802d07004a1c80f008005930031bc819a0801b7f006878801203ef3c000606a64800340d3ef0000cb950f8000c080178d2a636080440847fa5000058809401fef00350439970025e0800b2904523c80f608004cf0b7278800a083c89500003c803c080026b1372d48020082089f0000c480fa080997d006828801e090af6f00005480aa,
  0x802e2d00676c80102919540066126d3800080f129800b408000ef080025700fbe100ae50aa3400964b9d28082e080116911707c8016080138b0368d0801e08005fb322a94802c897d6400280801b8301551c8018080028113875c801e3cedc00002080187128a35c8034080108541ee24801402e40c001608015250ba7808024086d98b00016880201b5d9800a8923128002a15569c001c09c234002008005e701c2bc80882bf404001e08002390147f08060a38f300080860f30000ca4d098004c08008ad009f60800c03af08003c08003471c227080320800107016e648016039900003018b5e000120800c2530c564807a080f7b1000bd88084080195101fe8080ee0463ec046a0802ab9001ff081180801f750031e08026080004719e3bc8118080035544fbec80aa0800133043df08082ba05f4000e0803b2300f5b080c4a69ed80018020bf80012,
  0x833d490000c0802a225e7c0024080059301b06c80fe0a5b90b00000881e64c140400ea0826d05000458810206ea2c022ed7a3980048083985700005880300800097023f7880a00804b1f035e08801e08002411dbdac801e0802ed3023a0080303adb2000d21874ac00060952b0008608028750c8e848010080179f01004480560818d0900020880544c1ff0003a03ccb4000c080aa950004d480121989c000d208007e1102894817408004cd566dcc80fec597c8001e0c17c7100000484ba06f0a8007231670400020810d270000e080b8335970002c080042d0157b8803a36c48c005408014bd254db4808a0800607002868803017d4c8004a0b54bc0004058164003e0811737000370802ada0ef40046080081508f5b080a20800da304dd2480600c3384000864348c0006080adff000430805808310090001808014dbf098001e080257302f1ec800c,
  0x1401a4014a522dd0025808042890019a0806608678370001e4804c411f6c004887e22c0020080290306630480300809f950053d482be2b82f0001e08002ab080055d0087bd0052214050004408b7ae7000068801c0801c81131eb080f20e701c001c080118106b27480120800a672f1630801e08014e300f7ec800e0804723002068802808dda49000048804808076850068e880121eb67c008c0ccbec00163760b00068080028704b980800408018a70248b88066430704003608001eb0f60c080480b7930003602eb84001861aeec008408001390188948048269d540030078ce4004e401e800084080f2690033188104021890000a212c94003c081acad0000b4809008000b5016f748012082eb050007e08014081c4890002488016080153700824480180802e5b005784804a0800283c800d880120818de70021d48078080010d05e36c800c591524007807fdbc0316,
  0x50d24000e60800f5b11d7f480be0803565008fb880360827f5f00069c801e064530004208004ff0135fc8020080429d02092c800a080064702e338800e1c3684002208021e501c938801803a0c8009e03e56c000a08002b31313e8807208003d1009d2c80381792c40018080993d000fac807e08005ab08006830032c901a808947801b6d57fd4012c080bd95008b44803266b720005a0817dc100050c8076080179503d68082ca099df4700000c80e4080075700c474807e060e88000e080872b0001c480a80804f0901778c80a0294a14004e084d3cb0000608054080014b09ee3880200aebd01000008801808026cb00146880242eda80001e0800acf00bccc809c1a09140028085b51700003c805001ea64000c11071c004c09b8a400320800b8900fbf880c008000a308002950320790070033f4800200dbf98001209c63e700001c8012080141b0869208118877e90005a0802225007ddc808c,
  0xc91b0003609e519700000c806e0f0f58002e08005db0047ac8192080092b7196e883ec2428d003e808000b308001390f1741009608001cf080027700900d0012080103f0058b08032081643f00298c801e0806f830005b080463719c4006208000ad0494808018cf60d0000a3b8ac4000865fad4004816e244001c01a5740032080028d030d00802a1064bc002e080001f080010709de91001e08002e71de49480200809fc70033d4800a08151190009c081c4080059f006268802408028d908b970802a08111e900040c8058087b4730000b4806e080033d271e108016026904003c95fcdc002a06aed8001208005ad00776480320800b230da170801c08000bf033a68800e06b1c400360801d3904f210809608032a700056c8492081e1f10003808144295e6801b6223c9c00120808b5d0003688048080394102c218800496a110001201dbbc004e02e590000c0c1e78004e2e64f4004e,
  0x5dce4005617aef80102b0292400c4151c5c0012086160f0000d8806c080013d0664e0810e0800de530861c8342088690b0000c08120084bd1300018081a4264e8801aa080754d00e334807a09e9300036080010f02074480060800f67614608801c53ff4000020fd534000c0800e9b001f1c800a084f8fb00003080200801fb515c670805ab5a2e400460319b000187b3060005608206c009c08085630001f48072080ee090004e880a0081b36b000828804a08006b9002744805208071ef0023a0805c0803dab059f48819c05eb30050609ab993000014808e08004cd0049688060a1f7780018125208002a08041770029c4801408005ab04582480b8080838f00024c806e07507000820f876c001a08028310036e880120832f590000ac80280802d8902cb2c8002c0c9e0001808000970574f08054080163d03c4e8801e0825bf5000944800a0802b6f0470588014096e6730000108010,
  0x804a4100339c802008074ab00a12c8126023638000a057474000eb92f88004c080033b0f86d08024084be800e60e284c004e0800ae70c5de08006081494b00155c80dc27735c005a31d83800140800035187000801c0800e57127f68803803f87800281cbf18002a0801e0b000e4c801e3e72b8000208023ad0164e4801c0a3584003e0805ddd000f408012d6b1cc005e08042230043e0808a13e02401b8084d4dd000034842c0800b15022b148300083460d0004cc8006105328006c0800727004fa0800a0802da90063cc802a08008cb0062b88072080cb0900309c802408044f900156c80060801e710bce80803608324fd000204803808139130009c4801c0800097080028302b795003c096b64005608018e5001af8800a32883c001e0800c413be3f8801e0800f7f0026dc80500802af100083c800608000b308002f906d1f100220362ac001e0803ff10045f081340800e4b15a94880ba08000a302b8748010,
  0x1a0f8003a08301250001bc800808000e908001df0162ed00ca02565001400802fe701697080e89efb200054095f65b000018801e080020b0224f480540800da3025974801e094db7700001880383fdcd80004080ae4f0019e0830c44c59800740801b3102786083a80805dad001df0801c0800a2101e8b8801409ebc59000010800a08092470005c4807e080153700a0e080ce08001cf012104808a08088370152308010070d100048042180000c080227f0006d88012aff26c004a08008f960af10801e65bf34003c0307fc018c081b54d001004800c080079f0ab224803a08030d10006188026080092f0baafc8028035964003c5e440c00367db81800a80803a7900052880f2115acc01540b742c00b09b656c000c2c3a44001e0800eef0179f8800a080020946e63c801e08006072f61d8802c08004a9905e6080a008007610194a082220808cf3001b6c82a808004b1005bcc801606af20007e,
  0x809c650012b88054081e1ed0000d0849e0802fc3004eac80ea080074b0e6300802e0800f5b0040ec801808022390020f4800e08000fb244d3880400802ddf00e1d880308446f80012c3f5ac0186b14c380066080193106f23480540802f5100483c8050025dd4003a213840006e08003ad028f0c800c0223c400540802659010d448046080009d03cc78803c58e3600018080b76d0002708078080078d091200805a080060724f9e4802a09f798001a080092b01c2dc80ee08005270aafb88002093728d0000148012073240000c4c074803e20306b4029408001df8a5094820602ac7000e2084640300041481260feee0002401f2780032651a24003609bd2800060817437000124800a507048001a0808945006aac802408002cf0100f4801e08005810504108054b57c180028080044385303880aa08016a916c7fc802e362568002c0334d0006a0820593001554804a,
  0x807f63000c9c8164082a47f000cbc807808015c5021d5480a001c85401b608003fb1758c084b008002a535bfe080060800a3934d43c800e086a5710000e8804204da6400060762c8008a080081519ac848046db1db8002a04239c00a4ddbcdc0010026034000e08028df01d5f0803608005db14f4f48042081e661001940802e08005a70ed2c48026170cd800480804e3500525880840801e2b002000803a080309501fbe4800e08000a33063b080360d3a9c00c0080060700373c814245270001a6080729b001d54813c08002bd007404806607785000aa0d37ec00ba05c5b8014e23e2e4005c0c301c004608012b90bcce88008084469f000298800a0800b933acdc4803802ea1400cc08002d70c6604803a0806d2b0008e88020329a08001021e028005c18cd10001608010fd00372c8060080bd170001d4805a080032900c69081920801237034d64803c080026985b9fc800e,
  0x758b8802dc080503f008b10803a08020a101817480a20bb4b8003c100000b08000973a2001005c08015910012c8801608005bf14628c801a080d70b0025a880a208008c316e25480820bdd20003c0801163010bd88032080468d01d5b4803a120570003c08007db07cb78800e019fac004edd16a0000c080124701e65880464efc8400aa080040701fa98800622cb440016d1403000ba59bf2c03ba19c8a8008408001df43f200821c1fa23802c47df340003e01cb040072080184d010fa080061de99c00600bc0d40004080166d1c9974800e080663100af70802a0822acf00071c8012096248000a070a64000208120f500032080902719c000360200fc00220801afb044f108050080022d167d50804208a194002408197c900168480d6080007f37cf38806608001910317f4805002a7c4001259a098004672b13c008c0803b03000ebc8010,
  0x81b059000c9c8032d761e000828ed934000268d448003c2654e002fe035fac00260828c8009c0800c770025a080ea025d740004032b74001e4b157800740804e67003ee080160c770400127ffa1000060805ad3001224806c0811173001074801a08267ef000068800a279c0c009c081af8d00008480ec032474006665efa8001c0805fd50002d08018080c3170061208030397f80015e080c69700046482641abed402700826f65000b84804c02d51c03bc0800dd3017084800a0800d1f0028c8804e0c7404008608000710613d0807008027770009908018080001d1317c0800c080716300151880141d2400004608001330a3854800e0caf18001035185800120827a930000848048062034000e080095910cc48801008018c100868880260357f400c4b7bd24021cc28ca4005608137c900019080a80800709002740812c,
  0x8023c500283880060803afd00195c80ae080013d080016106ed01004e2e2a5c00984ce11c019008000a3080017f02898d01147068e4002008000470800755047285004e088a12d0000d080220796ec000c080050300479480261a4b380012039a1c00520803d0d011e2080e6080365901a32c81ba080012500e46080560b0a0400720800eb91543308024080217300f5c884ae0806ef90007d480421da168000808000fb516ad8803a064adc002a303210001228779c00180844cb10000e4800e2991a000362cd664003cb3f23c002e2bb36000380803fd30134908030095fdaf000010805808000490913208296080397d02415480461867c8000c080dbad003150805604ebec0030034cdc00ea082e3f9000430806608511ff000184801e6881380060080016f08001cd00e999002208415c90001bc803c0800c253a011c80120b42280008367dd800700b63e8029cabaae0008e,
  0xd61490001803cc000078115b90000808003771dab00800cbbae8800060800c83092c548054080bc030003bc805a166780017a0906fe500001481c0084367b0001ec800e0802ba30039b0806c01e668005a2be8b4007c0801ec100267c80320805bf3001e98804608016d903e7fc800625f8f00068080a30100022080461b7e24000e080082902a0b880480803ea101097880f42d9780001434a7f803d2080107305fe3480a008000b3037a7c808a08654e50001e0803008000a3030f00803e970c340070080079f761c94802a0815bfb0001b08072104ed401b808027c50044a4804c08002bd0d08e4800806cb14024c1c93dc000a1047a8000c01b330001e08075b50002ac8020091f5400120caeb0008a0800301077a7480221164d8001e0628d40038033cac000a903a08004408200b3000d9080a0b57c10004267509c0012,
  0x80199900157c801c05ab6400180807e47000234807a089489b0000208004080148d008bf8802c0804417047a80800c07d1380004081b3ad000720800cb85768009808015650f6a588010088728000e0883c7100011c802422b3dc00b82553fc00e4080059fad6de48134200000b4d6a7cc23a0808ddf00428080b414a878043e1b527c00c408cbaef00003c801455d534001e084b51d000230801802c180006401e378005461473000247eb6b80090080074501e2b88002081b4fd0002e480281456a4006c0800b5714c06480065d1a700032d005f4004c056694001e08003b90cf558801412cb9000180803ee7002f2080880801607002a308032bcf9bc00282f6cdc01d408006a101025480fc0807c370023dc813e4f410000541045f80042080078d25c80c80021f08b000160818b290003e48080b0203400120c06800028,
  0x8006d300d764802a084171f0000908020080007f2c14d08004d378f8000c0802d89001b308048083082d000180806e080817d00a06c8048172054000a080004327e400808a0800305881bec8002089beff0000f8803c0800551028ab0801808003fd00a240808817b41000e6080ae61001994809c2e174c00043620c40086081c2a1000aa8813609765c010a659d280594140090001608011a100303c80120800c2f030960805a08034970571bc8008b0110c00180801cc9014174804c080043f00e484802a08107fb0048c0805a105abc0014bd5e5400160911137000018801202b8b400500801a4d000d6481480801529001af480da080025f01f730800644d5ec0022872fa000020801fe1008f8480040664bc011608015c5000d588034a9c5c001fa08006bb2419cc80ca03e4480098080220f0376d8833a080112d00297c8194080022d0481948046080316100222080600888600032,
  0x80031309ea28802e89f97c00181000185024c54804208000fb0a74188018a32738001209d4f4700000c80320840b3d000080804209ce54b00001c808e5366a000260411c4007008001bb01647c80e60800e3500647881d404da4003d80377b0006007d2100070080007f08005ad0267f100440815cad000fb8810e0801159009d64803408136c001208123e9000540802c0800139011b8880100800ceb07e0d880de29d18c002a8cd4380024080576d00531080720800f070ae39c800c034a04001208016d3034bf0806ca55a780014858130002808000077447808066080178d0945b48048080096b0a4874803635c358001a3010b4006a0801b31027330801208006f761bdd4801e085b70300021080240821f47000be88032028c4c004c02996400aa0a034800f00801a2d00543882e60803a1300bab4847c060c34000a02490000082190b000104475700006,
  0x84fdd70000d88008083e077000098801608073e7004d4c800608057a10002d0806c080015d0140e880180dcbd8001e1c30bc005a0faff8000c021900001e0803275033d5c806232d400044e513ce4026606f71800040808fb30107108048464a00004e06d74c00062eda78006819056800060803ca70159a4806a0807f6d001638801e08030ef000c9c804407ebcc01aa08014b700dc90802e08002e305a98480cc08003cb1c0b0c8068082f7310008bc8030080116901138c801c081228f0009fc80560eff4800600803853007fa880161735740006084159f00027080205965f000162384c4021e256168002233d32c003e0375c8023e06530402400800071042aa4830208004bd0245688058266148004a0be1d40028080b8a5007014803e02c54800426d33b4000456f394004401a7140042081bea7000080809c,
  0x8170e90000d8800e1aaf5c006608000a303e660805a2f8b64001201bf68007e080110b0138a480107e3c84005a59dfd800247bf930004a04b724001e0233600018080142f0065f0800a080080502cebc800e08026dd06364080420e63e4002a080060d01362880122c381c00180bb4431000004800c080037308003c7010215003a65f058000606888c00020a6dd8005a023f1400840841dad00028c802e0800df30010208036080009526dbc4803808173c000a0805d6d001dd0800208020b10064dc803001f7a400de080a5d3000730837217422c018c99845c01a4258704017408008cb003ee48054cf6c5c005e0b0c400054022068001e08016750040bc80020800d2106d168804203d16c00480800e7101a23c808a0801367003c50800a2f5a1c0066029bb00048083a73f0002408030080349d01dca0807e0806c8f01e5348006,
  0x8001e724ff84806808051a7002e84800c5f819c00ee12b280003c09e2f80050084e77b000068807c0800f5b006cf0827c024498001408068ef00ee10800406127800320fcb240010047ed4000208001f3080027704aec1000c2010f8000cc263f0002e080424300fe4c801e080138702050881260863b7100011481160800bdd00a480847e03e2a400020804c61000880801c0749e8006c2ce2f00020080020b01d2f08046053b8c00ec08000fb222aac8010db369c00080841dd300022c803006ac34017a030e38013c05b170002c08002831a32a8800c0bf360001e0801ff3004114806408013f304e35480443c1f94005e4734d8006c3852c000180881ac7000030803616356c001a0801e3d08f47080ae3c467c006408021970c8dcc800c088452f0000b4800208004c70030d08058080003b0800265314e81035a0826e4f00039c838a02bff801f8,
  0xbd8958003c0800cf10f1aa0823003448000c408000e5024ca8815e2b103c001008236930005dc802a080307900b50880480e00e8001402b2b000240801fb5015928813008001af03c948817008001f300a8c8801e4f31ec002408002ab70f784803c08003fd61d47c8070080a0f3000a14801e08000f1018c908036080202d088d1c80b4ae6e7c0054a64574001a080005308001070bd1c10004063d68002a0bf8740072946980000626ada400445b2254001603444001100964f9b00002082b0080001708000956cd2c1008c0802d9d06eed8800426a12003560acf24017e080051b0035e88030024288008c161000002266e2bc009c073ca4001a0800b11003ad08010080468104cef08018080002f08000470eb201001a0802bbd0017848036073ae0004e0800949003e5c801608001fd0277f88072081870d00042c802c080036d005024806c0800593002d6480700bc72401b0,
  0x800e1d00523880c208059db0003a4805e0804df90040c8800c1a4b10007408010f302e01880fc02bd50003c10299801d40801e890007d0805e8157840060083788b00030c800c0801d5307cd34801e0821d490003608044080075584c128808e08122890002c4806c08023c5084c9c803009039c005c080094d0a20bc80e4080497300f9a4800a0813f1900015081100800e7102ff3081b6045aac025e08029d70235e8800a0a9d63500000c800e08009fd0083f8802231a8140042080acf70072f080200800acf02ef90803c39c35800400952c8002c080038b1022608028080003d08000df0c98d1015608000bf01cc8c807801d04c005408021af002eec802c2ca52c002802a834000c082218f0005dc80140805f11000f648070049a0400ec081037f0015dc80b408025ab0037ac80180801e010051ac819808025b1013a9c81ba08017bf2b9c50805c08014e30507c8801c08007eb00888080480867e01000030804a08023dd0a13a48082,
  0x4b8b64000cca4a7c001c692e5c010404ca24001008004ff0d266c80142f48140046044bf8023608004a301159484141e188c0186640738000408000c509f630803691e8dc00b40809e470009cc803015b79c000e03d7e00042080d687000f14805a0800f4f589f58801605808c00060f6690000c081d7a1000258804808020290263888014081641b0021e0801608019b1000da4806c080005308002e7074575001a0226580100071208002408007e10023a0815e08008f9079b9480481ff3ac01de1f22280054080001f1dd5708014082072f001058800608001a500a21c80160805399000990808421aab8000e0800b150050748276024100016e0235cc0060080637f01fb94805208430c30000c080c06a32c000180205b000f2080013903012480a8032624019c02646c001e08001b109fc1880026ee7b4001608023030043c88078,
  0x80029308004ff007f8100800335800718081a1d100027080e408027170009a88008c313880028048af8001208e627500006c800c053c6400a41c369c00060230c8008a08000df080041b05654d005408045f700040c806611405000060800107080016112c0dd000a1169d0003008019ed16a9d0801a0ba484003a08004cf0032b8818c1e8790000208071e100026c800a0800481c1d6588020061958002a177aac00462ef3c80006080254f00344480146091f40066038f7800a00c2b6805303fd3d8005472dc90001808007b52d36e080ae13d7ac001008002a10cbe8c82be4a3418013804af58006c08189dd0001e08012d996140018605424003208006b91bf4e8804605492400200800aa9005d4c800a08002bd008c5880261bb6540084c7d0cc003008a038700004480480811abb003dac805808005170067ec802604cbf80102,
  0x949d7d00002c803a080001308003710ea4810038054d90002208022391102bc80bc076ffc005208003f500507081641e7658049c31ac10018008043f10413d0801a0d1fd4000604e6d00004647568000603ea3c000e081bdc1000340802a0828d6300026c80521b83b8002a0e40cc000808006a308006bb0033750048026bf40078080a0790032a4800a0e1c900030080514700bf708038557480001e0800c4139866c805a08017f51d027080540800d3d0012b880e8080098900de488006081862500021c803008765f50000e480421865580528080205f01339880f8065588028808012af0013888066081c8c014a080010d034e5880820292ec000208002698a9af080460800e9b0018b48032080bd17001880801c0800eb70a3c6880140802fa502b46080060ca87ff00000480400800301087804801a064ba0001608003f502f634800e080632f009158801e9ed5240004c182dc002a,
  0x801ec1000f8080d2081c427000094805e32dd20005a0823d710000848018155304001201a8380048080010d0d4fb88074686620008402a0f8004e080094f001c04811a33114800160ecf9400241c66440006151188002688889c003408012af001584803013aa0c00320805ba30006d080120f5d340016080184d07ba80812e0800a7f00f574800a0800347156cf0801806f8a0008c77f3c8000a2512bc00980684ac01681e29540520084697f000264817c4bb6540006b496d0005ea8f1d4002a63c2a0001404e8f8004608003a9bacbac805a08002cfd6b6a880240804ecd00087080860523e4003c04216400280802e37034014801202ebd8007a09034b900004c801e08fb52100005880760896b0f000024802638441000120801da5000ee4802e08002f5239610800e60c2ec000601ab88005a,
  0x2cc34004a0a1230002aa9090400820896a0100001880440805135021b50814a3d1a740010080b377001e6c81460826e3700017080641474f8002c080ce15000df0836a3e9dcc000804072c001c278754006808964190000ac8198080003508001b10585ad017e08012292c81b880a201a4e4009c0800c9102880c801e12c780000e0470e4002e08005150146b8803604eaec007e08165c70001e080020b7724000a080064113c18880d408045c7006a60801008026ad0459c08012028fbc002c9f90ec001207652000480804549008a50804c04ddd800b602eaa400be08000e50f609081040e5e980108080a29b00e16883f60831e0d00034c81c2c87c2800060a730c00064759f0006403bda8000c08120e90009f08060080077903a530807e080036d01149c800608000431996c880085c7b180046080017508002930803c5002a08008f901e258802c,
  0x806c97004adc838a8eb528002c080161b0022408016053d84001208016a9259f5080660912a77000024804459fb4c004699ef70003008006cd06e730800214767400780a267400ba38f5780006080bb6d004ad480460801537063690801a080364d0441ec802a08000e909dd08800c0802ff90029b0803608027d100b98480403666b4029008002a500700c802a092bd00036080015b08001750cec45002208072670010808068080010f00f13082820807be9017bcc83d00805b190168b4806c0810b9500057c800c525ef40018448efc0080178eac001c0e3724003608064390044888086080c31700014c8022022ff8006615cd140030080826100a2548008080006708002332f8425007208391c3000178806a0e38140122080c3250001408040080098f56e440801e0801f7b052f2c801a08026050764308012043d440034080086931d7248002081e7930003408046080686300ebbc810a0593e000be,
  0xc3f520017408008410e4458800a0260ac001208016af0f3f00803608009d90397a480020802eb100f5308040023d30004808000174a7180803c0804445011e688014080022d03bf60802205d6e40042075558000c0802755038a008002077aa40012441db80034c764d000a8125fa0008a056c3400d20fe268012687bc6400da0e40c8001c08007c3017d908134029be8009a0800af13a9e3c817a0659a004080803b5301e990800c29d0a800083075980006138524002e080025902460080320802b3300395c8018080264b0b55948082058b18004a0800a6703227c80303513bc01d40802fed00290c80161e10e000205bd860007608042dd000a8c80021e48700016b5ca64001e0805fc50005e881aa0800abd010af4822805340c00147934a40024080585b00034c8052080cdf10002d0809e087f70900001c80f4,
  0x7c41c002c0800cf70c4fe4800a0802af10020888048080dcbd0028088038080103d009e98805e0800d4f02c604810e08005d10def608018080159700315080480801a4d1878608002091534300001c804886375c002e0803167089a308026bc4d1c00e281e9a000061c62cc0014080732b002b0c8028080611301da24803c08010c10267b481d6100001f4625f882bc09d440010808013450060f0820c085231b0000f88024191350002408004cd443a68810c4d0010000c0800a7ba664b8802c08009a93a8980803024efe001a208c064002022b904008a0800c73004808800c0805d550033b0802e087dac50000fc800c400074002a09187800660800b3fbff01c801e08000c702fd608036080433900d77c8018080d91b003b1c8002052400005e080004708000a307761d00e008035bd00606480e807a64c000e7894b80084080038f0113f0812a080006d1311848074082146f00007482c408082d5001eac82d6,
  0x422c3800f419c950006208002bd0151e4828e08b35b70000b081360805945010aac80320800d3d00dbe080545bf7a8004c08000650350a0806008000b513e6608410080003b05f780803401b588008a46a7e4000201c300000a0a1532100000c80600801b4f060444802a081abcd00025881220824e1100062c8004080204d006e348026037240002e21c48c00b60800653045bc8808208546830001a480542a14ac00c6080044900504080b6084ad290002d4800a0801f0f10efc0808c080089f80532880b40906e4d000040801208020ed0dd264808e080028d02bb0080ce30d9dc05e00800be100306c80440f8d14001e0800b150018a0801e0809b6f00023c805802baac0062161ab0003408011050074b880300805083024078801408002ab00c2c08028d172100060080006708000ad0543f1001402dff800460f705c0018019e84000c08000b508002f50463d5008408f424000c0b4aec0018,
  0x808119001cf88174ac6980017413759803b40800ce5768db08210080041b00a2f080060800c31004ecc803808e0e4000c08011390036f4801e0801051013340805aabc49c007608002ab03af2080260266b4004c1fe87c000e5fcde0002808308ab0000908024034ed8002c0ba6b00060080226701ca30804208007c3015fa4803008859a900002c80421f9ef8004008007610976c8801e6f0624004a05ada80034080002508005110a8ff100aa01f88c00223553c8000e0e632c000609b758b000010855008001191c97d083860806d0d000974800a0800125093f3080124de92c00603db56400080827aa90004fc802a0807441003f8880280800f0d009ca8800805ef280042080037715215c80068b434800580802fdd028c68807808005e700d7b88024080413f001050800c85e198002a0876e40038080e6c5004f0c808408001c9009fec80540bae4370000048036,
  0x80030502754c802a06e628006e15659c000a1a47c800201495e80004657f000038082c1bb0000b080109420f000180719400056036e5c005208522730003308024080001787f8b88050308fd80082d4dbdc0032080020b006ce080220c0dbc003c0808a23001fd480840804919035e14803c02ce740014081d58100112481087f643c00180802a5f000724801008005db7a5284802008029a70046b4864c0800d2d66f7d4806c0363e4030e080a9fd00017080fc39e348001ed7e57c001e08055b100aea0801c0801ad70051a88066080d49300048c803c08010f100a6bc800e08007d36cf5c88004080003d214e0080600800c5b0293408024080580f01abc88012426f540026080101f001d38805408053b90006a0805e0800209080038f006f85006e0ba32800102ac7980078dc93980014097483b000010800a2176ec00900869dc01d008004c105525c806a,
  0x259b9c00480808c47006f3c8006080095f0021488084080071300f1b0800608225eb00006c800c080024100981c802c21086c00b208005bf12b7f08192091a34009208000fb080033b022e990054166ae000040802a9d0011888096080220f11e94480b00438c4000431808400920800fd10028608036c21f1c00460801349002088805ab031cc0002080eab9000410816608023e30092c4828e3656580210081afe7001c98801261aa9c003611c328008408003730062108038085738f0000a08018507af0001008023a7000870802c083072500033880123f0d24007e46c318003c0800ce34e4820802a057bd4005a08005513be408802843b318002608a9d9500001c804601a7f0000208002d70089e4800c1551ec008a080013d051a40801e200a94001e0802ce103a31880d20800c9d29fa0481bc02525c018c02ceac019895641400282b3f5c0444,
  0x6eeb7800840801e950a2f00802408016bd002868800e2627ec003a080035b04d7d8803c3acf50004a09d15400120225c8001e06fddc0024128d2c001e6bf3f800240800f470096b0803a76bbc400aa0801549027248801c081576d000690801e0802a6d00a014800202f510004208021b51241b4803609274c3000040801e080061700499c806c081e9df001504820ab8c80801fc0800d0f18d9e0826008003e50057208010080007158794080540804955003618800e080baa300079c80306d63fc00227623780042090dbc005c0811a9100016c8046080023908006a100ce110066080007f08000a703c9e5001a08001cf08002dd0228d100166d54440006080020b8314c8827224388c00c462189400660802f750038a0801a11babc002803950400660800b9900159080aa51ba1c021c100003da0567c804e080ddf50010a880a20800edb0055dc801e080fe090002a882884740980022,
  0x1189bc00747fd41c001e081a4a7001238802e080023b00d854802608d23d30000208024024e680010a77498000e080004919cc3480580801025025a34800801b4f40070080025f1fa46c8038080eb9d0046c480420800be90024e8801808003f5034ac8808408029d50455b0805a08001f718df1c801e32186000360837f130000bc802407a6d400160800dff6f6f0080060801079003bdc804808005db35a5ac80aa2a2510004638ab94002a08000b50800119017fd10008080019100e1a080405b1e200050080035b011f0080e40800493005218831c17670000d40800985580ef8848c15df400078084eb81000070807e080018d05619480286bed4c003012894c00140801ea102f26c802a080017f0d2488801e2491040048080305502ffb480286e301c000c2c1ef4002401e654001e0803c7101d3d0804e0800df300135c80146784ac002a0800dbd0034a8800a01a07c001e,
  0x10d264000a459900002402df48002a0808f9900eb8c800c08020ab00276c80a20801aad00f5e880120816cf300062480380800de508531c805208035b700cb70806e022b64000c0a1bfc0010080240b00435c805a0840f030000d8804201a4fc004210001672ad500803c08000139355f880540c3ba00030080246b10d2808318080016f0800223012f31008a0801aa70421748542080040f51e4c8800c080c09b004ba08012080821500029c80643f72fc0024031eb400060800b7b18ace0800203853c000a08004b19e0c88800808009f70105b8803c0b0a40000a046014001e0b1d50008a0800cf103597c80ae0803cf1000900804e0802ea508c9c4803e081b9a70001288012225434000c0800c5f02acd480b40805d0501367c800c01e19400640800d3d01283480120233400006080ecf500018c802018dea4006c08036530008bc804001b5f4029608003470bc150859e0802fed008e2c8024,
  0x800071beff508002b0dd340034048f5400960e041800360843441000174802c1800011311d4c825e08016192f4848808808010fd4940e880367b024c002a881058003208005292fdc1c803a1199d0000c08149a5000168803e080692900d54c800a0800167193f6880602ec3980084080035903dc2080480800bc30124508494029818009c08027d10124d0807c1b60a8001a0801d2309347c804602b458003011ca7800200805dd30002a8803a0829a0d000204801402a1cc000c039e2c00de080021d032228801e080064d05938c80460805f650176a080623cf17c0028251cdc00480802159000dbc803c040e3c000c1857e4001a08007510036888058080031d09ceb8802a90630c000808e304d00001c80180800907002c3c802eaa1d6800d8080f86f0015d8801a0801ac9191a04800a0800095962b20802c08010694831a88058084b39500004880b401d370006e,
  0x5471e80008c9f7e8004e08f4040022080316100055880aa0800ac10080bc80100a14e9d00000c805608002090197d880640802fe702025080301b4b90003e0800c730de1c480281f293c00500800d2b00518c80048f850c001a080002905fcc8801808108a700044880cc0804d4101ab40801e0800f0b0086fc803004103c0076055b78007802c5f8000208000c7398384801e0801169384118801204034c005a03c3b0003c0b6beed000008804602c0dc004a32d2d800b2100002918b85c803201ecd000a220e65406fc0f9c04000c06c604002e0811a79000420802a0800c6d01ba448002080224f0203f8808e5b7bd40008081fdf300032c801c027aec006605e1e8001e0800ef90162e4801a1a67f8001625f31400440828e190004e48054080239500f3148172080782b006618802478f36000180812ed7000270802608025f90036c4800a,
  0xfadcc0222aa2b80004008005fb57ae00800c087fd210000788018790ea8002c08011fb0010a0800c08051a7020698800c08006852544d080e2d966a4010e080032922a6d080b4080017b0f75d88002035d7c01a29a2060003c0800283861b5880a408006b9016960801e5fa214020485db4c002e080ac6300d140802609c332700001c802e31fb4800d40e1230000c06ec480064b2ac70001208008db01b684801e08340690004b0800802216000540946a800246c1bd00010080006bbb69b0803608004270cf1148132091ec0029003ec6000300804919022340802408008a5069878801c080463d0006c080061dfd9c001a08018c1001880805a08009f76ac21c802473d41c002a08009a9008b90803c0803c65020ed88010080295d0005888038080917b00cbd8805ec0977400180c79bc00e40828bbf0005dc8018082ba0300006c8594543504005a,
  0xbd924001408261890001ac808a0bfc20000a080263f0a619481080422c400180803299000f6c802a2d62e800024a1e6c007841dae40012360e200028080d261004fb08020d7a8b0003a0214bc005008002771f8efc808201c458015cd395c001b008024d9005be0804a19b85400220809ebf000468802a080015b01091482345ed6f402660806ef3001a80802416086800240229700012056ca400420800455d5a1788042048094005e2354b801220800cb3213c8c802e080021d0324d88036080fceb004bfc805608164fb000190803c0802cef0083688064060090003e29bf9c0028468b34000c0804eb5018a14800e08001371a98d08006081251500095c81000800dcd0212dc80d25a5be0003c02f5f8029429694000f21c2ecc00160800269011250803c1ffbd80014092a1f9000010802e0852eb50001a480f8,
  0x8053230024a88026080047f1c9634801ccb9844002011105c0004080012538484c801a08001510800425014bb90028080028d08004930083b9009608003c701101c84222e96e8029e0aea1402ea0aa9f8000402dc90000c080ef2f0013388050088c12b000118803c0801a510319c080361b938c0054433b1c00240822a6b0003a480064ab258001c08000c50254a0806008013f92434e08006d9e84c00780800a1f216f248014026b24001612d2300062083fb0f00008c8012706838000a080095f045c9c802008527bd00010480400804ce702988c82ea0805e1302210080180800b1500d090803614df04007e0800eb1002768804008009f54ff2488458080121f0022d8802a0803e5700088c80ca0800c9d002550804a03130c00c404f41c017604ff58001808009fd001b68804e08000a3024964800a08000a70be398800c0803dc900f03080120815d45001fa4802a080163d016668801404ead0000a,
  0x647f4003e0801ba700370083a60ba5ac028425e76c0022087b58026c3871f001180802e79000ae08006080d711000534800e0840e1d0000b8801608790d30000248008080008308003550616e50030085b8eb000154804805b4e4002e08014a1001ad0801e02ada4000c03eb5c000c080a7e3004e6c8096081b54d00112880569cddfc007c09104400320247d0016e0bb66c00f6095f78002208006d30cefac801a0800acf002830804c043c3800122e410c007a0802d4d0028a08004a6c0680668048cc8000408004fd00e940809603d70400020ea470001609609c01460801b4f1ff8088010041b98001e0801af3002b8c807e080769f011d0080180804b59001290800808014cb0011c0803a05baf4003c6c94a4002002843c01a2182e50001802a2a0004a08011a53f5d7480181c993c00060239f00004,
  0xf990401aa08004e14dfa5881cc034530004a083705b00014c80760801b59003e70807808008f50202e080980dd51000d0133fb000420cf6b4000ea55c50007608b74cd00003c804e080013d0800419015fd900022a2bdc001e0fed5800520803023001944810e058218000201b20c001c7eebd4000c080184d1b8cf4802416ef54002008781610000ac806a080fd2b001788803c08001f7076c8081ce08003f5023c9483560a20680046086ddc300005480384db034008a0800cb33021388144ce2b2000100800647009a808024080014b0800503013069000e04015c002e080823300d74081a00800b0306248081182b7190001408bc1800360809073002eb4808a080230b0042888064080289f006120800c054e58002408000830800443035e81002601a05c0016080149901f518801808028670178988026080093500c62c80160e4ae000080805245000ad0801c04ff38004e,
  0x337c4002e0920eb3000018804408066d10009d0804e059ccc005a4cc160002a064934002408023c506afb4802808007270303fc803808000b35460ac80641f6b9c01d40811cc500014480da9bc12000040800bcf00cee8801a08006c5c8691480c60801e4f0016e8800a3b15f4032a10371000cc084db3f0001088014119c30008e0802bfd00294c80080fa9b4000c083c14000a08ec68003808080650070a880280550c8008c080003b0cddc080ac0829083000d3880500c4da8003c08009000fc080215b06c71882e208032b7000b2481c80800a7b02479c81681c24b4005e2f41980006080247900066c80240298d4004456107c002499df6c01180800313adaeac806808ad0c003008007b5002e04800a268fe0000c3d8f18007808005b302fbf8803008000a7495f488012625b54001a030220001c080070900d4e880b6,
  0x8013910035d8804208045550100dc81b6344458014a0878af700005c808e0802e3f019a88801817e098003c080636d000510808c1d525800c408016f701629082120ef3fc000637ab4000824f65b40012080016101f78880320cbd1c00b80800ddb00602480c00800ac1002754800608036ad000e88805007d398003a62349c025e08002dd0202688206094234008e0afbc0005a080013307ad0c805608019b1001ea0802a080112d001714802e08000c73a5bd08038079c40003a080b7d30001ec80380800ab5053f4481141680a40042080107901e9b08048080026900ac6081ae01b7d401e60803e8104315880380a55a80018081f235000ad880400800737005088803c08004550532e08056080056501c0f4801001fdf40050080006707b424805e2ccf8802640c8190017403547801140800823944520800609c27af00000c800805827400960a0d080042,
  0x8203350001c8800c080008b086c70807e080817f001be4807a080049341bd208076039a440078081d4ef000e4c805002f4a4009a36363001760d3e7c00de08000d308001d31bf6990058080305b0017b880240800fa1005d90801a080018d02a74c80120761c80004080f21d0034508060802e3000f2080055d01dccc80ca0801933054d98800c08005b304d0a08068080aaab000bf0802e08006f700423c80320801dd70de470821008038650113b0812008004b1015a908084b489680034083e1b50000c080da08001c194df9c803a08003476c42d8806c0213c0002a18decc00020805381000ab8807001b85800720ff4a400ba0800407007b3081da0803383004adc807e0800b51101880803008235cf00036080300800a6f0047408002adffe400060800481007810805a0810c8100259c80340800a13001cd480120b76900078080066503468080180800c955ba6708050130550006c08186290001b88154081f80d0004b081ac,
  0x80bab5000258802008013bb0055a88016080023310362c80240805aef0122dc803623dac80068080163d00a85880360be9b4001e1f6f00001008043a50016e080380801051188590803a10305c001208002594b45d8806205687c0054080177709079c802e28335001e008fc70035c0838281000068831808bebd70000288022080127301410c80080804043000c148060081b11f0007648066049228005e08049e70009548008bf68e4009401a43c001808087bb000594801808001010b271c805a08051970028808056082aa910000948040a398240014086a8ef00002c8010080ce990003e4802602ee40002a66986c003c11d5bc002207c7d0000601cbe400081d2c4c0070080350900f4448024080049303f534804408b26d500004c80e208001f7080022303c061008a05972405d218a468001608057c50210e48018199854000e080759d0007708048d22b60001c,
  0x800377128bbc805a149358000c08009fd00a0208084184d28003c0800581370f20803003cfc0036e07c40c00300804b310010248024061dbc0046081e2f5000090800e27007c007e535df80006080567100256c800c0800989005f74809c080004716d95480c004513c008a08001190299688048d59e68001c075f60000c51e5c8000878d11800180803d9d0147888042080094f0cbb6c8046080007f026f58802408002810570f0803861e2c0001608b2e7f000054804208104bf0059d080202be0d0000a08008dd002094804e019f200014080997d0009c8801e08102df0004fc8154937f8c019a08006f101832085c80527d000f20804cf1019ec4800a3f52c80012413f7c004a042f20001e0500540010051f8400020a76c0003c08f48d3000028801608001df00ef34804408022630496c480041f02b4008a0801079296ef88030,
  0x805ae500067880c21d2c1c00520a2420005008000df0800167021dc100962d30a400280800f0d03a1dc80184ae0140072084d13700009080aa0800d69010364856408083ed008dac83c66f56480016080835d0015cc8018201e4c0038083f941000244803408001eb017424803008021f101ad9c800c08001c1bb422c80fc12588c0012080094f002340802012fb000018080326f04ab30800408007e10a30088030080028301b0a8803c01f1d0003604134c0032080f4250002e080120800d870a9c64803a0800083024798800208008271342cc800a080026955d6d080420826e570000e4804802153400260696b00010080c4d300765080120806d0d002f7c803218296800340800f073a4a0080360800abd0027cc8072101910003008011d113da30809e74b04c00960b34f8000408000d30d45e0800c08062ad003d088012025dac002602aff802b0080157f01258880f25148340154,
  0x92b9e0004a04a7ec003c08300e500010c807e08000d343e568805a109fb400726f2e00000a97d07c017604cd000070a064a0003008018df03fe4080c23ae16c01d801e8c400440802807000d9c8046035748003e0801885000ee4806a08047e10064c880260800d8b015bb48042080029594e778803c6572e0000a032a6c009608116b900042080240800b11002aa8804a0804d2f008e7c80b22e902000aa0e35240048080011b080032b029a75011e08004270b3c4080027d5e34008208015c500e38881700679a8044201a0f40036080e6c5003648801e080035516442480361275c0007a0a989401fe06d790003419cbd8003c738d50005008008e100c010801e08004b10c1324801608006d900ca68800e0803127002d7c80103e28fc005608006a1215c0080b21606bc00ba08391b70005e880420d9404000e1c11380040,
  0xae2c80342022154013c1b7f440012080268303c97880300803e33050d48800803c0b8003608003011189ac80b2019ed80078087f103000078803208006b90061e480220305d0003c8049a8000608880610000b48096,
]

theorem S0 : RSFrame.seg 52999908000000 52999908997160 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414104104114500115045155540455411555455450515551555555555555555455555515555511554515410515514555554515555451515554155555515545551455555551455514555555554555555555555555515555555555555555551555555555555554515555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999907991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999908000000 52999909000000 52999908997160 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414104104114500115045155540455411555455450515551555555555555555455555515555511554515410515514555554515555451515554155555515545551455555551455514555555554555555555555555515555555555555555551555555555555554515555555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999908 * 1000000 ≤ n → n < 52999909 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999908000000 52999907991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999908 <= b) (hhi : b < 52999909) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999908 52999909 RSData.cov b hb hlo hhi
