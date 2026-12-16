-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065045
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:24.892496+00:00
-- url     : https://prove2.me/submissions/c39c67b6-e1cd-422e-b23c-3969c2edcb1b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065045. Every even n in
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
  0x80ca070005a8807e0fe38400be09d0e000ae025464000201db00000c03cd5800340803001000a8080060974dc00ae09d5180008080363b0484488012299924002a08621ef0000b08006080838f00c874800453658c0008425b9400902787dc00180807f6100055c80063d73f0003c359bd8001c080008b063a2080382592100126080089f1d0d4c808808051a300045c81e208001cf415870838e05dcb4000e42cb480036080015b2f7bfc80240802b6f01208c800a08013df0018f08026104a340024080496d00118c80460800ab57870b080c2080283100830c80100805c29016cbc8014479554002a0801db703377080d2142c4c001c080082706441c806608001b72314c880720989ac009c40b12c00320830b170002088016084386b00017480f622eb700018b3526000240803bad0383e880723acaf40038c4cf941606,
  0x8019970019b8802e080758b008a9c801a05025800180801511008ed880420801edd0014148016538db8002a080064d0d11848102088e6030000908030080045d12813080540806d3901ef1880260813c6900031c806a080d5f50050588066080068515c17484140808ba300089480320807907007b10807204bbfc000c080833f00026c805808122110000e4843e0802d9d000ee8809c089f7390000f0803208001a343916c800c0803d9d008744800a0800607d5c60080200808fad009d40800a08311bf0000fc802608085fd001de08024d422f80078081f8590016d88036080503f0027f4800608005931edf308036080048b0a477480d80801a21000bd4803c04057c000405f814000c436c44002c080010d05fe34803604074800ee046cbc001e08016330e33a0804a63a85c00360e97200048080254f0a1630809403e478000e080340f000f7c8046b90f40009c08000ad448cc8862445114000c008006f16423c08074,
  0x9a0d70001e085d07700015c803808011a5052234803029a494007e2e3a68024008224bd0001e88102d4366c0486080049d00bd38801c0800b03001500804208008ad00e6f4804e08224090004e0800c080050b01db688018a47c1800320809c2b0014bc800a080027700f660802c18009800480801625005ee8828008009a3367c08804e034b3c00061619700024747a38001808002a1018108800c080012503c000804e080021d025fa4804a080166f002810800c047f48001c1e3a800056522194003c08011f50035e48034080e83d0002948108080006b4fd0ac801a08002e3012d90804e0d5a7c001608000bf08001df13cd8900f80800407066a1885285c5e3800040800fb5108ae08026083f86f00008c808a0a1140001606a5cc0084059db4016e0800dab016650802a080040708a534800202292800660fcf2c00240804fdb00b1bc801e080e963000988801208001330285ac8096,
  0x8ea58000e1f2dfc004608575fb000210801408003df003928800608006fb008a3480181e8f8c00d00803e2f00041480304a97b40018080a223002ff48030020de4010a080c019001f8883c4080037718e1c081ce21cedc00423890a0002a18c2940020080018d022d148028081546f000444803663d4d0001401aa8800180d50c8010027c82800560802d61000f5c805808017630044c481dc04e1fc006a23ba70003208018d70093a48006080050b005e60800c0804e5f0017a88012086206f000104805e01e1f802ea09775c02f2027030001408000a30241d88010ab2b3800144f5b0000161f01dc0032022850001c04be88000c0801c130f5520805c08008050069b8804008031a9006258800608003a1006834801e0800757007b60802c0ad84cd000008802450000026e4608c23e29c22c002a0800821169770801e0800641b977ec8012,
  0x193bf400166512580410080158329883880a63bbf8c0194080026b2a845c8040080637100f2ac806e0803b8100e10880360800a81018124802e08b0200006080181d207234801e080e3510054a88038a58db8006c08054910048b08006080e95100011c801008008715d63e4803602cef8007e05634c002a01aa48004e080485b00254480620800a3d01d1e88010020178000808004c701cc488034080af7500b1f0804408014710083088030086e480034080a0df006f6085b4081ad050001a8805a2a974c030022e23c001c100002f5a9fcc8006ae3cc000cc08028d5029da880380800d8d090338801c08000b308001bb126f010006080001f08001150f6fb50072080089f0043b08024b9f3280024100001f84ca80801408304790008688006080013701c5d48028100006115dac4803608023c5036630803c08020770021a8801e0801145165e648060080341301eb04800c0804c5700096c800207270000765b281c004e,
  0x274b300620080146f00e51080580800853014520802c08003e506a28880309d9018005e080e7550003b480060800a8b59b320803c599ef8002008165bf0002988024080010f018aa08010080dfa3007200802608000f101fdbc80060807735003118808e08008e10087b4802a5dfb580032d7845c00e20817b930013508048082d72d00078080e60981dab000014814208038c9010e30800805866000347d1af800200808dd3000838811e064d340002a29c280028080c8530005b88008082a82900084880b808005ab5fb1e883923c7f0c00ba084279f000070800a01de440008081b3ef0000ac805208002810554e880aabcb68400f0080022301c3dc802817f43c0006043b480014446a1000c608006790042dc80cc31c8dc002a080059900cb6880220802c590529bc80989be7cc0034080430f002acc807808005fb01d8ec804e08000250a6ef08018080010f02e5c082100801af3004b60806e,
  0x8005cb131670803e08000ad01d3e48022023fd00006053ebc00260804eb3009028809a08004a9003b6480960800ce503a938801208000470e1b04800c100d64002a099da490000188024d502a0000c0682c8000841129800b801e64800cead98dc00b80800d5501b6248038a65e8c00845f23fc05ee0808df700048880220813c790002c4807e03aae8000c0806d250003f0800608001eb012c9c802408000d302e68c80bc0304ac00520256e0002c081ec3b000158807008001190a552880300ec6b800141b826000840832cb900039880340495f0000603c78c00064f01e80044083425f0000d0801608009d93d2f54802461065c00020695f80028024f78000c0a5b7000620808333014a048010122ae4002a08000a70800199073fc9000208001d3080029300c93500a80818e7d0000dc80040800d8b049ecc80381fbfbc00180bd53230000048076,
  0x1bc5f4005008001eb04d08c80183259fc004208001f306b4c880169140c40014080170f08fa3482fa071080011a070f34006408832ff0000e4803608498790000a884be6c72d4012001dac4000c08004930d832c802835838c000c0808189005f1c80540daf94005a084883b000180803803e69000061f27dc003a0800de501ed50803c09354c3000018800c0800007080001d2a30010068080028100b0f080040801543006e88802a1bca74002a1bd68000bc080f1150051b88040399468001e080078b1596e4802428565400840800bfb00216c807e08002690dc200802c080686300eab8800a03129c0030080f9a30006cc81760818ca10000988058080041905c958801a0805d650055348028a7d18c001a0f09a0000402ecc80122080026b00863c848008022bd00215c815601f438000c02f110003001cc70003a087dd650000b4801e08002391467c080a8,
  0x623ff0001c0800a218b5c18805408c88db00003080060803c6501abbc8072991320003602f2bc00b00809fa3000b3c8042080033500aaf0830a0800b9b13638c80de0804f2500438081ee48acac001c3014c4000c02076c0014570b9c01ae08003b307cb908074080038f2856b8800c1f7590004215a154002e300450000808005d1045e608136028a040042030ff00020080005308006b903e351002a1a5a240012080510b003a48810c08068170092a0800c07690800300800ae5005448804226595c006e0802635002888804e08086d700088c865e20613000420801a7b000ad4800601eea00050080089b0041c081980804847002690814214fcf4001a08048e500ff288066080030101693c800c08069170003948006062f98001c080500302d3f0802a0800dfd1c1934803c13df94003002d66c004208004eb206100804e09b5ee700000c8008a1b274001c,
  0x55df40006086c60d000078800801ff4800400973e1300001880421752e4006008016b51c617c801a0802e2d00b0e080180800ad95dc830807e1f4564035215d65001340dcf88007e0800653028fcc807c6bf304006808051a102a6f4801c169b6c0008080039796c68c8018032eb4007e2b7ef0004c0800095043068806009ad58002614aafc014a5b172800b4080023b17f3b080a208000e3080011504798d008e0800c11055710800608009a306b60480ce052208001272526c0016476658001201ab2c000808023ef0281548046080002f145a2880f04479d800840381900246080201b002f648108080363500554482c00746540066291ec8004c080021d01c6b0802ccc7d18005a0810c8700038c805401a24c00fc605b6c018a2dc5100078080035501b6608062080021d0f5bb480061e20f0005a08072cb0003c48036,
  0x8443b700005880ae2e8b9c049804a23c007c0810c8d000ffc804208000ef06552080ea0800f53013d6480120ac2d8002606b14c00160805e9f00267080c87f7920003cd82728003410000137d3880804208126400240f30540042080001711c3d0801e083af1500012c80660800a8b1a575881f421a940001c05e6c80080a850a80042080146f00158c806c08023d511c744826a059fd802320805c2f02301c807a08000490dfd8080ee0323f400e40a9b3c002601d1b00024067b08002801b0480012080001f08a23480380805395002b4c801855345c004e02aaa8006cb1bbc0004008018eb00984080f213148c006a08001f3027ee8801409e2a0000c080aa3b0006f8809408030b900186081260800b155c217c825e080006b080080f02adc902fa08001cd08002230468cd003e08002d70a3388807801e608003008009c7002a688024043690002e,
  0xd4cdc000e0800871885610806a08006410088d4806804ef440028404274001808010930017f4803c0800419086cdc801408026d5019d3c80169c756000606a1760000e0802eb7025c0480960806f11001198802408000973223f080180800329031de0804e10000d302c44c80e208047fb036840815e1e304400520807e910050a086ec538948001e0807e6b0070cc80127f9388001c080721900c2d0802a080546b03276c800808065e301a084800a08012731465c8800c1775a0002c454bf800184450b8009a0800ed5106e248024057fb400ce080551b0016c080640544c8004e090a8c0020090d1e900001c8006035a70003c080f0d3006068803a08070a50009e4803c09378db0000248096080002905ac0080660800f5b04b1a480200800eb102fc0c810208001bb080027700bef1008204707c006e1623d000760808a3500138c80180800313005a0c8032081e93b0001d0804e080003b080011b48cefd00c6,
  0x986d0007408050710003e88040021d08007e08723f100003c811a04b0a800300800175b1b4a880aa13b2bc00c6082b0ff000388801e085e2cd00014c804204b3c80042080006b08000f10d3b1d002a8280e0039658186c00ee0803161013b1880600800f1701a7d8805408637000540800f672661a88060080f44b0007388018c288a8008c5c2640010008000df016a4080b60804445002b348012080fd6f002ef0800c0827b2900093880340800e17014850803ea92314005401cb5c0022080d3c90004f8813e0b98d4000808094970022ac8072061028002a22902400d608003f5003c4880420b69340012060150007808004c1064bc0802a0800f4d05afe4800e08092bf00cd3080181099a0027c080df804f0080037301801880da08019990185ec800c084e9070001fc8030d64b9c001c0807e7100be7480022cbfa000400804e9b0263a0804a04d8f40010,
  0xa2183c0114bf7e04032a4682e8000608093110073a480140369a4003a2cfd900030083f2a10000f0804e0822c43000114809256c5d000060cf83c004e3f30e80004080000b150000801a0801b65005efc803c080004308004a3045a0d0054080033d015afc80240810c330002a48078080d591003c5c800654c4880064080dea1000660815c01b0d8003e08242b3000074818c23ee34027a0801a69131220808c080390106a8e8803a7fceb400120258f0001260c0e40006080032b04728080620caab15000004801e0801ebb03ad8081aa080b82d0002d4827c0800557010d0c807e6a29080082075d8c000821e4940004080586d01cdac801a047b8800ac0348f0032007c1500246059a34001c07ca4c0012080011503c3788036224eec0012036d08004808008db0041e8800c26eb90005a0a1c7c0014027d0c0082,
  0x80886101414880360802e6f004764804a01e41800340f9bd0002c0526a800400be548004219f6ec000208000611b2dd080280800053080006b0479a1002c0800709181af880600800ad9014cf8802a486ddc00dc05ec8c01868448f002ea0981e1d00001c801804fc1c002a080521b0049a880180204c800065c3194002e162240000c0984a800200800e170ab4e880460800761094e0c806e029b00001008015650b2f20808608003970050a480a6025ff8029608002830072148160080030500daf480b0082501500076c803c080020b075f44800a0800e2f0195f0800e09ae4c006413d8ec0090025b24000208000e90313a88022085331500006c8032080006524da00807c080008b66bce8802008078dd00327880300a2b3800fc100006d3c36b082b008004550e83b0807e027d8c0050a8fe2c003c08000e508000f105da55006409e507b00000c806c1c413c00b4,
  0x83233b0003d880980807e350135088012094635700001c800a08023a709c6c0809208002a100a394802a080b0bf000758822e08020ff003f1c8088080121f0b69ac81a028dad4005242b898002601999c005e039e10012c7ada3800c21f39e40048080022d05e36c800a020c100086080098f001a7480400800d691e1b5480fe0809e33004dc8823a02780c00482e790c000405a90c000c080019900918c800c0800709002d9c806c2b4d3c001e278238003c080061f645d20800c0b81e800480805ebb000d688036086dd89000054801a080163d200de88064080026573d010807414232802be1e87c4001608004e105c88080600800463008ac0800e08032170108f4802e762e88001e08002516c9b34805a08005279cd4e8800208b968900002c810009dbd0900000c805c080234500862480220585a8000808010a5009058828634143c01d631bb50000a0dbc3c0042,
  0x5034001b8080465d010fd0802e080019901317c806208057b501a9b08048134560003c164f7802bc043110008c0801efd08628882b20808d9b00518c8082080457f01b270813e080303b00087c801406f424002e080015d2c71b080540807f8d0006a882120803ba702f55480102223fc000e59f4f8008a1012c40034080052f2297c4803c080038f00e5bc802408233fb000324800e0818365000350804808005154b6bc0805e080385300618c807a2f3e10009608000b50800355057a1d0346080017b0b3b08815019f87800141587d000061e256c0072089c2c90000e0809a08000f10800529025435000c1931c4008a2535c00020080078d050f00808e0a4836b00000c804e042978002c030a90003a156564006e080074bbd6a60802a080012501248480c60801345118fc0801c080f847000348804a0803cd100cc8c803005164c00960813d9b00260880120828903000064803c080e1bb00166c8052,
  0x1d516400c62f10a8003608003fb034b6c814608000e304693080fc08002d7008ae88258093e1800a0081f769000078806208b9c7700004480d8089dac00e208000c703ac508002080025f080033b028f0d001c080069d00396c80542f391c000ecc31d0000403bf5800260800eb936ba64807005ad44000c2bcc2c003c0800133795a44803608006c50059408020080009509a60080840800fd10ad3f88058080047f0065b88012080122b005394801e080080f46b7c880960814ee50000e48254080167503a2ec80220804faf000b7080a4080013913dee886a61791cc000808003cbaa3914801c0804f3f0004ec804a080059313cca0800a089b5570000548026141a000064b4dd880008090d7f7000028801c0806869000450801a0e49c4000a08000b508002f90b1a39006e022e64001e080110b00103080222aa9140006181d40004e0a392a300000c800808086210031c4800a0800d810d818080800801231040b8080a0,
  0x306fc002c080294700086c802e08004c7032e808006052b0c00681000125087e6c80a6224fe8019808023830284e8800c0782d0001e0819db300030c80320800133018dd0800a033c0c00140803b8101223c80160999d800200800bcf3a1f688046080096b0035f48014080161b01c51c809c088c4a7000064800a080033d007ff880300803c4f0017b88098080062b2da898801808067910002688310b758f8004a02e86402100800137013ed4814416d31401680801993005e34819e08038d500a520802e080033bca0194802425b264005a0811d11000168802a080074f1d7ad4804208004070501f0800601e684005a107df0009c08029d5000708805a02943c006e0800923004588801208012b54538d4804c093a3bd00000c802437ccec00122f1cc0000c0b38f8004808019970037f8801e08395d10001ec80244f4e14001811a50400083a1bdc000c8d473c0094,
  0x56ae8400a631605000020859acb00005c804e080095f00235080462f76b4002002467400480805149002f2c800a710220005008025bd0fb80080422ed72c002208037ab01a418800605418c005a2c1e88001447bfd00018080608501d9e080c684d06c00d008174e500012c80483cf00c003c08026590031148002037748004c0800053071d90805ad9344c00140803bff036664812a08048cd0007e084ee08004fd00481c800408037070315fc8030080025908002a10360b500240874f3300002480360800257107568803021e148002604bfac002a0260980016998e5c0006080028d0075f080f604580400ae0886d310000d880240532e000140f37a800180800cb9004f188052080051b064974802609a2c8002a02b9e400a2080036d2487808120022240004e0800b65395af48028080204709b10c806e082351b0007b8841a022fdc0088,
  0x8093010020e480d6084342f0000a8801808057af00067880243b685000240800a970b0ec8801413178001de0223d403f6080010f0195d88152080758b00071c806c08165470002ec8004080021d071c1c803e0800e5703c2d88054080079d007370804c0800e2766ec888008546ae800be073a4c00300800b7b14f4248078080006b0a7724802c1a5c24000a60f5100062080247d00285480ba08002653c40a880b40e2c30003401a38800180833b80032080014b1bd1bc80580800a670239948024081300f0000cc802a080c211001338805c0802a4f003fd080ca0820e1500033c80921a498800303d8238042008021c7003f88845c07d9600022081830b000bc480060801e4d06dbf0802008018c1000a108076080011b0120fc804e080031d451e78800e2d0c2c00100801a690044c480180803923000864803c080c5a100372c803c08000f101be3480060d0920005417ad380024080047f22fb90801a,
  0x826fb7000f588006371f0c0042626248002208000df26580cc05a05b71000b60800d8700b57c800a08033470004b080a206198c002a08003e51a4b28802c01d20000a209392c010601a0d00092080033500974c80c4080266901233c800e08010c91314b881240664e0021e1c5dc400b2100001308000c71680010108a49490002c08023ad005ab88042249fa4005a0711e000640409c800ae0819c3900057c8032c8c6d800ca08000c508000e30ce7fd0320082a33100008c8018080092b17efb480541ea93c00b895208c00140801c451d470c8028080649300107480a80805c8900477c804409becc300001c800409a978300000c803204870000ba081a80d000094806a100001d499ba88062080982900c32c8034080112d089994800e080325d00169080f60801f750174dc80360800d690076b8800c080170909f1008096080b4c0058354cb400480800c8903b1b480147d4d6c012c,
  0x1e98a8000a01a5a40020080065b06b084804808146c50005ec804208d3529000050800ca1eb2800ca081833b00069c8012d46d60003802d2f00018080103d4660c0801c336eb80054b40420007408021a10b24f8801829ca580024a942000028156030000c08009d9003f1880265e200400520801433101d18806208d1e87000014801c0800eb913964482b80801a23000a2c802c25159c002ecde138001208056390179f48122203a200088039cf0040a08000b308003010964650052779bc8004e2150dc000808012df00ba7c80300625f4003c0801c3d174e3c800644d3c8003608ddbd900001c801802f0ec008223c4a8003c64f3b00038080177b00f1c080cc0801511005f0880100800685453b5880060805d190043a480620800c890a20b88034083f047000210802c0df498005e3eac54009e0800ffd08d400803023ff600054,
  0x8f204000a16d1300084080684d00043880aa0d70b402ce681b58004808f6880080080002f08001eb2ad8590034080033b05cee0815e86d4f4003a080025f0133b0813a080220300fe8c804c60bd8400d21c4340002a08009fd00812480c0080045500c5f481460270e000240807967018398808a0769cc0024cbf03c005e9720000030080004f032fa08008080a829000d3080600801fa50035b0803002cad0052e0801e3d001d148150080032900529c80280800469011bec8026080060d002b88803c08c076100002080460809aff00c2f480060837bd30003d88024027480001a1d531c000a0801c19000bb8803c0729c000360e2584009e081a34b0001d8821a83591400725d1800001208005810416ac801e5d8ee000080801675115b7080300df01000a2080bff30013c4808e0800329016b9081dc085323d0001888448091afa7000048803608017b9025e848002,
  0xad5e080144079e80016e0aa744009a372930007e02fe2c002a08952000060729cc00184f1f0400740c396400220803d030008288002756974011e3830880018348828003608018c719686c8006080881f002af0803008a870008a080016f365e5c803e03bae0001208016e5078c9480283f81e402eebcfd9000480800dff0ed900803e0877f6b000184802e94531800840801c8b1cc2608008080028702d730801c08003b3080061f00871900028e37e4002a0801fd3080380801e03e21c00a00812d0d0002c48044080252700242c80f0082e12f0001cc831e662b60000a080010111109c80360cd92000600c67e000060800a13791c6480260804e1d001df8800a0804d1b0009b480020801d41005f3080b8150fc0005a0803cb5005ff4800c73e2f400840816fa9000a5c809e080157d0036b0805489283800640809dc300cfc0800e,
  0x80205100196c83060ddec000c008016cf04e640802e08000b5080015d0d841500300285cc0054051714002611387000d20f17d4012008296a10001ac800a080016700e2c8805a3aeec4000601e2e8001e0801147004fd480240838f6b0001a48054080b45b000d7480626cf118037608021af08892c80480800cfb003084803208000f10800125052c8900460328d4002006244c006404be0400a808003cb048abc80260803d750008a8801635901c003c08000470fbf04802a027360008a08013d9010644803001e14401b80829d8b0004848208c6c7d4002008013bb0157ac80fc08007c9001d2c802e08034d3026268800e099964005208211a90013c8802c01a84000d24941bc00240800755017d64801c080157f0038c4802a776e080038080132d0c2588800a08004c1086fc4802a080048b045450800808dfe0004609feac0048022d04001469757c008a,
  0x6379f80038200ea8007e11460400d0100001d904c5c80da180e48000ad3ac3400b60801ab90008f88034085fbf1000030807434fb9800ae0801ca3002464805401d8ac0016a547b800540826e570009308018067e60001e080812f000234809208018490a8f40801c95b2d800380cc6b8000c090b00000c08003f1156778807e03e05c001008003fd08005270070d501d022ac44007e3c3650002201f674002008313c900008c801c080247d050f1c80ec08013ed0a690c80580802c59006da48116080205f0008c082ca0978bc0064988b6c0096080189b213d08807208001b700c14480ea080dac9000180807a080b81900023c81960802cef0178e0802a10f62c0006082f6d7000300804a08000f108000fb0161e500520952c800ce2eecbc01740e85d40088084f4ad0000fc8038080025f080049d00f0bd000608084910001b8807c3f27c0000e08f594012c,
  0x3edf2c002e08251650000608014082723f000458803608003710d3f64807208168430019188010030e280006080034704df4c80061468b0002605b46c00780803b1104ba24800608011d1000c688060081f23d0006b88118081e475000258836608020ed00297c808c08013f3004d44803018330400060806241022f28802408259ff000320808e080c3490011f480080809f3b00238c800a0801855009ba080aa06d5c402da080002908000bf2a280900c808022750023c8806c08000ef080042502cd11000657593c00b408010a5002adc8060080229f074eb4801c0272c4001a080028308003010123d100041f3fc80024080021d0c5a0080720809cbf0002f4803e038fe0016606443400560824a510000f881c008e084f000048801a0800fbb481e64808e074658000c043ec00014acb5a8001c0806a670014a08020b29660004e08004270139ac803a080005925e8d0806802d5c0006a3c8f64017408008e102952c8426,
  0xbeb0bc000408015cd03ce04810e08022210710a080ba0f5274001a0ecbd802160370fc000a08037f7001848808402d2d000b6385db400a20802ba5001880800a02322c001e080038b2f51d0801e080e1890000fc8012080540d005bb08008080026900884080ac080079f00a6388042020664006e46fec8004602564400cc135c0c00ce08060ad01b7e8823a080413300380c815a04f3200042d841f40036080013d08002e700c0f1005008001610117d0811e0800fa700cbac8048080014b0357e4801a08006fd01e4308142080262904338c826a08002650832f8800e08031030011a4808407082c001c0800af3002f3480320aa7b2b000008800608010bb0017b480220801727009078806e030ecc001c080003da53c3c80200803ae506d0f480109c966c001a0800f4f172480801e08024c50008748094158acc00c80821d5b0001e483ee028a700144032058001a0803229000484803c,
  0x804dc90010ac81f808003f5093d34803656900800dc3000003a19ac0806c080016f080018d0490990018a7002800a4080701f009b908028045720018c02eb7800621ec1cc006058114c015608007c3739b28801e0800779be5e7480c0080098f01fc04803a0225d800a80219d800020800a850088cc80160801b4710e6a88006087727900002480068abe50008c08004cf08006d3005d39002808023ef020d48803c1bd830001802208000320811c77001ab4804008011ab47a60c80020311180028090a5cd000018830805313801480801c270372d8830608035d5017cf48110082bfd500014c806a08001fd017fe880127af82c001408f8ac00240824e7b000f4c803609de28003c12f8f0001808091f3002f00807e080085301bca4805e08002b308004eb00aea900027cb4b4009aa7f430001408099fb00f7888040418668000c080d1410047708008057ac000240804d290024f8805a,
  0x800e2700407480ea0800af326acc08006366924002008026830025c4800a047820001a080045d0036d480100804f0900081c80f0104e14002c362d2c000c0b820400122a8c6800180802ab9006a8881323b4acc000422550401dc0775dc02340801697071344808a087b5090000c8823a6f9a64001e08000c519025880ea045d3400101f3e0c006603445800a259b3bc00e6159638003ab0646c000c0800cb3014d9c801e0805b19009000800604167c004808004a304334480961f75380048080101f3662e880080801f9d005e78806a07827c00060800a7f004098801408016db0146b081de08041090012b4816e4349880042080adf3000264801e16b858001e080e2c100087c80080804f3f03b7bc80d20801c4b055bf88024080152b000b00801002cbe00008080011b080018d01ce71001c078ca8000e080349d004964817a78da78011a,
  0x407a300050204b50001c0803901005a788098080430f00035880300804091001658801699570c0074332dec038456bb8c039c0c0d04003a0800139451500802a09857af00000c80260353e00040080eec900012081ee0801ee30037e4800608011a100599880045f99d0001e0800b1544601c806002a3fc003c0b30340006080075506ced080845c69e8009e0a04feb0000148090c7708c001c080080f0380ac80120abf90002030e9b0014208035710008dc8018080038b05f19c804801a4b40012080161b010368800e10fc4c000a0800c9d002538806e0800115080050b00d835001c08cedcd00003c80780801f75003bc480c27fd8d0042c09df78007808002cf056648801009c633700001880481b2628002a0515c4001a0827b7b000350808202eb3c000e01c49000160d653c0006080138b000ca88102085967700009c801e0a9ae80192,
  0x80187d008538800e3998bc00c608037a9001450801e811d0c0052080370700b0d0800c08003050f75d88006081118300030c802a08ee06f000048807e0808717002154801808667cd000234807ad419b8014e5bbe4c000611ec50000808000c702b54080420803055003914803408000c508004eb021b4d00d208009ef005eb0809e26ea8400d608113570024a8802606728c000a414ee8000e1a95fc004216bef800400801bbf001cf8807e085354b00021c80140802d1f0081c4830a08001bb03c3f081460802a2f00c8fc809c0801b730e2b1c802a080e3ff005248806408005a70091b08044080047f1199788016080045d0156fc806c08007bb0023dc802c42df6c00220804f81003b28807e0805917030c2481f408a25b300003480a802689c000a08032630041408048077c70003007b33000f21b30f400c4067aac000e08005990646488028080413504a5f8808008019b5000ff8804608001b7068c64801e,
  0x800d2d0038b8801817443800060df32c00da08353fb00014880040801d63008a9080383cd120002a0800ef942a25c801c084151f00036c80180805c510006fc809e1800005cb1da880340814bf30000c0806615a23c009e0831d8d000088806a08000834cb00c80e623dcf8061c01c1a0004408000590300e880764a5aac003c3e877c000208797ff000050804e1bc5d4002e0829c450005588006080011b00f30c803c08007cd68d774803e0af048000c380f6000300dcd0001cc06b2c8000c08dee0f00003080080803b81009940803404dfe8001a0802e9d000c9480a018531c00260c8ee8004820b7c80028080099b01402880120801a110095ac800c08001af0800335053d55001e0801d5d02db4080a4347168009008003770669c880061b7dec00642b803c006204d8c001cc02ecf8047608007372df4dc805e0801025001080803c0803491081f488078,
  0xa3ed00048a8b3c0011808012b9082530805019df30025e0813faf0017ec800c08012af0dce7480fc01e5bc00a00813e7d00276c832602ae380018080025100d6e880120800b2903442c803a01c950000c080013974f568811a1144740062100004f0b7d40808a1acef4005a0e2ac800060850a6b000034801e03425000041157b8003e36784c004e080047f01495080280beec0002c08363250002c880b20800097088e3c803608001911349e88038080c7310002088046dbfe3400083dcb94001660d92000204b4160000a03aa1c004404a27c00b80800949007efc801e89719800c6081a2c01a60ada800628082d700020083a0df0000d080240802429008488802408011810041e08088026d9000620803373004a5c800c06908c00760722880084c6e5800002080074500223c800c1be90c002e,
  0x26b74004a0082399f000580802415867800b808015110e7d6880260802b3305464c800c08009ad02c7ec80760ebae800086184d8001c080051746f110800c08010031505b8801455465000521d24ac00c013c3a40054358adc006608c87b500007880780800dcd03de78809e041d2c00041534ec00326d3540001c080035f0043088020080280300195881900800815009eb88050080085dab1da8802a02ab14007e3300b8000c0802add002360800c3468380280028158045e03f4f4001210dd080034064a40000808057af0299f0800a0803b2100819c8102080448f0356588020d8cdb8001e08008dd0885a480780800139352244800a0800115080013d085f99006601f3a40024080629f0002f4804871e74c0020080078b01234c803c0a5274002e08000bf01f560806647589c009608043f900034880540800f670708c0802c0956d8000c,
  0x80092b0020308084051038002e6ef634008c080a5a700ca5480040a992c001e080125f0a6f508002082e79500021480040800f4f0322148018788fc40066d330c8008001bf28000a01b144000c46dbbc00563867100070038f70006e02050403a80800c5b268b2c8028080085f001ecc802a0800c4100f5a080180800acf1919d0801a0818b3f0000dc803a05f2c8008c2afa10000a0a335c002a0236b8000c0801645003db080aa0ba19c003a09ffd8005c0807ced017710839646f76c019c0806faf00042c80d2080014b03ba48800c080063d0ca830800e080040705650c80240819a6f00025c808810fa04001e08000430800089702f61000e0deab4003c080326303868c804616b5400036094eec100000c802a24900000c0080166d092580801408109f70002c880e4080018d6c0e3080a830b440005a08001a332d5b4820408009f700163480e2,
  0x81397b002cb480583d448400ba08000ef059940802008000890d2c80800a080040f003cb4800206e338000cb341d0008208080db0002c4802c086974b000164802835571c006e28ab780004080099b200640837a08341c01f00800419019ee480240863d09000054801a08000592a175080122b99940004080115f003b7c801208034c900492080620e76ec000604397000120adce400843a7624019e080036d08006a3007d49025831682801060800de500189c80360af5c0009c7c576800125b2864003e08004cd0122788034662580000c08db8800386bd1b800341d4f90015244d89c027a0e8188006201c424004c1199ac0056080017548f0108046080087113c0bc80441fdb6c005a092cf8005a081141f00194c803a0808699008700800c5a7068002603640c00de080963d002a20829208024bb07dc1c80e6,
  0x80896300249c80240881edb000054805088d69c000a0803af3000c00804203564c000c0800167080027701b6b500620524e0000a080006b08000d3303c85003e086b43d0000b080ac36faf800140800a7f382970801c08000950b8c988002080063d17980480124ff370001e0814c630005bc804c08002930574148098080d8a10001cc80160800161b166008032040694001e0d6de00012080078b027484805a080198103c2a88058080065b0ee428803808100730008f8803a0801de10188f48200437ffc04246b8c8c000e080469d001150807c082227d000858800c0804e95015d80801a02662402da0802b7b004308801e10000710d86e48026a1f110001e0800dc90027bc800a08014e7020640801437d1e800284a73a8007a10e8d4003a08000d308004a3020a61005608004930388cc80040812a8700015c801a8fa12800224b27e400e63b5208020e28ac0401aa1a4438004408039ef00c1d08006,
  0x3900000904d2f200090907ec0005c8c41d800b20804cf30005ac803e8be088007c08001cd0e8110803e08377870002e48012080269b0006d0800608057470007f48018080363b0011fc803c0819f7f001dcc809072401c00420801d0904a518804686f01c003608017ff000fc080c80801d9f0af01084b008001a3080048b008b9101fe2a6424020a0800257269240805ebedf4c00181c01640056bad6180040034398003007cf380062080167504d62c80641695fc003e02e04000280803599003cf08026081e515000224802e08128dd0008b8802403c780001e2ae0f400200d51dc00160801139220878800608009d900ea248014c7e214003a4ac610002408015830090188072040fd400720f52e0001a09164c0052080009d080035b076099003c08160f10011d080260848ee300004c80d60800623002f2880ec08077ad003100873008020510ad22080d2,
  0x8032090026288056065d44009c080055d38c224805e0801c330706f88096039564019e080004f08000594f19410044080052900d6d880d6525894024801e7fc00600841c8100028c803c098026f00001c800a080015b07bdb0800803f2e0000a080198100285c803808309790008a480642cdfb401c806c8dc01aa91d07000200800869002330803c087316b00005880460803edb01e36c8080080011b116d04802a39e7680048034528000608019510046dc801208207bb000868801608032b302f4cc803e03fd70001c08008ef194f88804e2ad89c00e609adf001540c89b803cc08000b508003d701a6d1007808001d30d9620800e08004c70ed52c8076052ed8001a080072705f9e48028080201b0016d4801a0800827003560801205833c00a80801ca500085c8064067f5c010e080064700403880321b295c005e020718002608202750000ac804e080a24d000280801808019791819308028,
  0x8c772d0000888052082bbaf00032481340811fdd00014c811e08003ad3ed09081b0027c9000146bfe18001608003970294848012237af800142c87b0007208257b900018480064bf320004e270d9c00720853a290000e081320360a40156080085100875081ae0801a03033c84804a0d8e20000a08021e50006e48014cab574001c1308b4002002da7c005e14d690005c15209800580e6e6800060808bf7000f0c80ea09a51800740800dc906f34081aa94e4f4002a06f208022e045b14009a09e9b80030080152914488880242f0e20005608002e700901c8100080035902c4fc8086080303708b70880b20800377068d8480620800ad900b680801c65ca1800480252d8009e1d2394010608001cf26a570823c080986b004198803008015d7000d488052080a3550071dc806603bb68001403da00000a1df6340012,
  0x8002a50efacc806c0d4d5400382338b400180800a1f01ff9c800a08005651bb820801e080340f04776c80aac441d000300801999030e30808a080048b00608c809a3ba88800480800a93003d388006042dec000e08c170001c0753a8001e08022e1000fcc80660800bb70137d0801808002f5bfe080800608338110001448012080380b01b090804e0ca134007208254d70009f0801e6890c40026080684b00db58806c08001e70082f080580399c0000e08001390733c4801c08065ad007bfc879e2be990003e0807e2f00ab44800c0891b5f00005c802208021410145f880720801e9500aa1c80bcb0606c0076119f700078080048109a7a08096080bf6b0054fc80061e4878003c08044a500105080380800a8503c50080120800d8117363c805a5ea078002a116624003033367c001608ac70500007880140806b27001d6080f401c488017a3b7714003e0818b570006e88198,
  0x2fc55c002a16e39000360e73b40090252dec0056080644f00033880460812d550001bc80483c08ac01584dda1c00c608002577953e080d8545c300040080089bb9751080662cd5ac00069e87e8001812d5a801080800c6d50866882e413b8b0024a080563f000ad480e0075df40006080222b05b430805e8643fc007a080018d02954081083676f000120800083183974800c3b92e4005a0869ac1000040808a0d1ffc003a0233e800a20a3adc003008006b900279c804e027888000c08002b36bbf2080200800bf500196080340808f9f00373880320805c47000dcc80420810777000f508034022f08004808002c500a1e8802408001af08001cd06c571000c080435701063880aacafc34004c07406404b20800ac100354880ccaaa3b0010222c1cc000a09c528000604140c012e0880279000050806c08008e9020ed880a6,
  0x1cde50003e0ec81c00960801139001208800608788f900005c800a298158003808002e70124e8807e08089b9009e0c805ad8ad3800181882e8001808018770843b88052080170f0021fc804a542fb0006cd45538002e08001e71c4ff4803e08001910134208054173618000a08005e709573c808a5746b0000c492948001a047c8400227312800080064a800076080014b0800209010375001e0526980080081838000a04b45c0038082ab8f00018481fe3cb728072c08006551551808028080001308002a12e6ad1002c0dc8b800420234ec003a083b261000060801e080052f009774801404a7d4002e3a3620000e08018490caaa48034080065303492c80080800dd5018ebc801020283c001a0805ffb0020a88016081d12f00008480c608000177c128080147ea798001cd62f600024085428001208007e1014ae480320fb9b00046,
  0x1ec9c0090080038f71f16c804276381800420803a67001c5c80620801f9906c85080040ed7f800260800577006e8c801c094097500000c801a08049e100077080580803fad0068a080140800cbb01b98880060429740016080002baf5000800808001cf0165b08034080428501baf880627735b4022201f48001b608009e300164c82d608001e702bfd8800a079d34003607e28800060800eb70020ac800c080a05b000ec48036080004f080022302f4d9001e08bcb39000054806c06f1d4006608000470826388044080cd570040d0810e0801d41011f5c81660809e53001248809608005d13e01fc800e73f4c0002208029ab09a53c803c9b702400024beb000016a36fa400380802e1900a31c809a021e70001e080006d0800071049a4d004403f7b4000c080c97d0001e4807610000179a46888020337658003418bf400012082079500008480f20808f9900a088803a08008db004b0c82b20acfe00468,
  0x818f35000c88804208008333c12ac8012a7c900004008000e309a080801e08098f500039c8020080011908004cf02914d00724e6da000ac080004308000a708df1900480833e71000288801a08197b10002cc80c4096cc8700000c800e6a65a0002a026354000a954c78001224f684001e080198100e3e880c201e364007605c8c80198076b7801b007aaa8004a048b74009003367c055202b34000520800b8d0a245c800237ac38004252e2d4006c080461300cefc801608000290800047b3b9b100020800d135d8134802e08009f700a8f0800c08002e30092b8802c7528c0002208007c9002a248006080999b006150802c9fd6580042080022308927c80040653640110024cac00120a756ed00000880660807d8f0028b4802a02e268003408006cd00abc0806e08005d105749c8196081675d0009d885fc0d9b400030080009501e820803c4441e8008e08174fb001fec8048,
  0x800409032fbc81da0831589000070822c992c2800720956e0300000c8006026148003e44b27c00160802a83002a60807a0800257077444800a0302880090080531d0022c8800603a284001485fe5c0046020028007257258c047abb4160006808068110024b080a60802479004d7c80500802173000f4c8012020fc0003a2665ec0014023744001e028ca80030080715d01a94880720800b8963c544802808646af00009c8062ce905000280927c0000e084ca9300010c803a23985000083ebde0000c0800dd5023a088006073da400be0801843000c00802cc1be680060080112d0936288004080018508002ef0725a1011a08c60b900002480780800b51004b9c80ea0802b3d0010f880200550280012375b9c0144080472f0005d4823208036f7003198819409cf501000010816ea9aee400304dda84022654bef8000c080006d0798f08014,
  0x86c1db00004c803c0803659000de481f61391580056080020b0af8348058cf8a0c002a080001d1ea2a88030055a580056080160718b15c800601b1c0009406bc58001a08095e30003a4800a080003d03e1f0806c0800e3b197b08800808160b10001b880821cdf0400f20374800084080008b05b9b88366080434f0004cc806006f194011208016db0025c881400397a800400804be30006d8805001b35800160800e75002904800c569f4c00560ec58800480a9358001c080033d350c108140024b900064080481303f588802a084fb430000b4802067e964004c200bec00a2080038f00b298817a080014b36b8ec803201bf2000528b761c0008ba7a14027c0dc0cc018c0817d0d00017c803c0e21bc007608016b5056e388006080d99100113480423fcac8000e0804609000754806c0801391000c34803c0805e39006c2c801c08005155486348080,
  0x1c662400be14241003080801cb7001f40810c0802f2900c9d880380805f95001948801c0be680004e08460c003c08005cb06fb94800202fbb80088080014b08002f5066619000e02164400240468c400a0080fbe3002cdc8344084454b0003f4808a080349100e828802e1952c4002c021e54003c588c74002e083c23900009080b001b770007c1a11f8004808004cf0a93f880680ea578000a08ce2a900002481f20cee2001fa37f2ac000409a10400421ce5a0000e0801c3d03d15c8034023094005a1558c8001a080048b2ed254808e08003a10528d880480821a3f000858818255fe7402aa08006a3047f7080080804f3f0006e0800a128d9c000e0e237000d20801b05000b0c804c0800593061314806e0800bf5082118801802a118007e080d50d0003d4802a9d6dd8000a085792300006c80200318a40030023b4c003c,
  0x877a13000160804208000d3017bac804c08012d1002e2c803e0fa23804d80800a81005508833214116c004602b818000203091400100443ac0020080006d067264800c0f8fbc000c080010d213e5c806031e1c400040807dcb00093c802c1af044001e0803a6d004e2880840802f8302d7d0800444a7f8004e082aca30009cc802a0801ae30013f880541668300006081357f0004a4801e0804f1900fe58806008009c7084fa880f00800115080060701678900861ffcf401c201f59801cc080035bb68b00806008039b30012c0804a0802ec10511f4804608000c108000ef013da1038a020bd4003208002831de77880780800f4f03ecd88016cd5e04004e04b0f0007a586bc4003c0802fc302531c8046080c6910005e88038084d081000038800cb6df50001608709c900018c8044080fd7b00079480720a6625100000880820809df10044f4802c040e440028275acc003e0800c6172eb108072,
  0x80086901449c802607f5b800060d9a54005426c9fc0046043428005408052c3008460800671295c005c8890dc000c611bb4003a1d88f000780800fa12da6e08036081ab130000cc800808039ef00056c800c41e74400400807853005754801408031030004fc80408d572400d23e004000243880080032072dfc00180801aa700f9d480601235e400b4023a1c0004080107b00f75c8032080047f0043f0801e09514c008e080156b00814883660801a6b000e94853a08026ef05a82880a2026c4c000802373400a60529c8003208c0d21000074802805e32c004a055b500012026d040046066120001408002931a6dc88012080bdbb00019c802e0818697000fa880145287700072082a4cf0002b480160800649034bc0800208001b7087eb4801cc685a400440802e79000ac4806418000134e723c800c7db374009e,
  0x8071cb001560801208349a5000654800c927e64000683596800360800b03016af48002100181d0025b88024080008308000d345d8a1004608002690b2b9c80026bc0300012488a6400160803ba5008880807e080dc930073d48014085341900007c80040806f8f00438c800602dee8014a1adb1c02360cbb18029e08000831cd3dc8096029be0003808dc4390000508070aabc5000300800527013bf0803208059f500141482625a63d800802913e80028080085901e0488042080e77f001c8c8062082b14d000070800a033b04003c0800ed11a8494801e080003b08003370452290048080153d00349880140815cf10029b0804e025cdc002a154400001e01ac74000a080027700e2b080180800419024a808036083e44003208d3d00048094a6001f022fec0003208001fd0281a48004080166d10659c80e408008e9734544803808005ab0f181c803c104d7c01e6080005910a0a884a2,
  0x20e3d4000e06bf98003408000ef0956a0802c72b5b80054111d600040080348100a620805c080031d111f28801808020b902f6f880040910da700003081160808321002c74828e08032cf01acf881080801807004fa880d808750800640b2260000633a11c0044080f82d00307c80be080035b00fdb0800208189b300026c80300800e0922b6c4807e080106905b0d080be080afb70002348222080015d08004c102a7b1000c028ab8000205632c0006080010d2ee7a88094080509f0029a0803e327ea4008e08050290055f8803c08009ad0c591080600800cfb0227d0802c8eca48010c081861f0001e080f81c7710003c55ef980022080059f328e0c80060800e356cdd28802c044bd0001c08001e7014e3880bc080127d440da080ac823ea8006e2641fc0252071dc804860810f3300110c80340800b3f012b64803008075a10034ec801e475698003e16a02400d208659c9000058801c,
  0x800d810172dc8058080215b00c72c801e07c2600074084915f00008880420807d3300026c803a080f079000840802a0801ea100281480962018400068120e90007808007db214700801008439610001e08104083479f0002a8803c462760056e0216240104100008379aa7c800408097d300042c80360800137024f488018126138004e0812b6b000bf4806204566800220408b400920800935005db080900ebab0000c0a670310000088028130cc8001e446d84010a08044ad015f6880944022d000360230f4004e0a67e8000e3c043400a60b6b20000e08009a90029148004d7b26c0042080ce7b000288805012f718002e41ee84006e08013c30038e080b408206590006b88138080553900108881a208002090ae9fc821e082bd1b000178817208011ef000e64803208001df066c8080dc0800067080008b08ddc9006608014b7001d1c80a808043f1007f1481b6260ac000ae,
  0x800581d0de3880067c8dd4001808b6bc009e03e5d0001c0995f8f000018800e080699700ae34802e0742e000e01690a00042080068501db4c805408038cf001624802a0802e6f001a608096080044f3560e480a8abb71c00b40800fa701e37c803004fe340090c0967c00402d8a9c003802fe9c004608015651c284080600800013080011b11ee01003c08067030013388032090d56d00001480cc0d6f64029a08018c100098881480955d2b000018823c0800e35005b90800c18c328019c08024d900240080080800a3107df90801c0800c9d003138800c0361e0005c02bb98001c3ee830002404eb58002a03609c00480805d6d000b948122285740002e08399110000cc8002194ba00034cb9568013e058a3400da0865fed00005880d80a62c8021c081e557001820815a200000737c8b48012080184d018eb880180800161080038f0545e900140802f4501dc308012,
  0xf9c10003653ca5c01609504fc004404ca740052d8376800120610ec006e08002ab007df88018022be8007001af5800140802beb0191c0803a5070fc0098057e24002408003d70164a4819e08042e300d26880ea08007db008a6485a024fbd4002a80ef30000a08013bb02736c800e3012800022080392904e7ec803c09ceb1500000c807e0913d3b000018800808003c70d0f288010084140d000108802a08000f10e41ec8012080036d004da0802a0bb92c005008012310020e4805408036cd00550c8010080143301109480360801169001c08801201cf74000c1a6a8400c629fdf0003008042cb03f570801e0800101080026b030175003c0800191016ecc8002080143b084ec880281a2b180008072e48005408514850000b0807c143ce80138112998012207dbcc005e08a438d00001881343d24400436080380b001a7c803c080051b02dec4802a,
  0x80eb6f00064c807e080031319fbe880b808154510002e88188095938015a08051710005dc85120800883013cd0804014c190002a083541f000714807408001f3015dc4802a0886c0003c0800f435dba088028081e121001638800c08006ad06f1e0801e059244001420390c001016d49c001408003f13d68dc805a10000138cb90080be05957400020801a21003b80803a0899f4008c0458bc003c080127d204eb4801208013810f06888004b4cff0007a080788500367c804204247801a208001c108004cf009e4d003e0afb68004008005170686888018080202d05b038801408007d300d7c0800c08021850010b8801e0800b6500786484321017e803d066d668003608000b53035ac804a106a6800100803f3d001488801e4ee4e400300801bd1126bac8012054b2800180816bcb00076880080802a130272c8802a02048c0040080975100018c8014081b4cd0000ac800a08002ef00b0888074,
  0x87c51300006080cc0222d800ce06d60400cc81c8fc0016045498000211613400ac29cd3c000608088510003c0804808016b512a230800c0800b1100c4f8806066c1c8002a02205c006c0520bc003e080008b08000c5087651003c080277f012388801c981c000050084d5510000a0803c0ae5d801240eeaa0004e0800b9b009c5480140e527c0034080125f007c5c802a0800137080058101f0210006208e9c004e0804b3b0026b881f8580d88005608002cf0e387c80280824c1f00078c84020397c80006081437b000bf48014048184003601a66800580802e0d000b888152080636d0015f48012080028700bab0803c03acd8000608f95c00ee08000a706de908014068908005a080064d4792ac80ee0801d090e9598800826e528005a06826c001617c5c8004a08003a1005c5480a608001eb080028300a759006c071df000420801db30049a48044,
  0x800745003400800a2a119400020800e7d000f38801e08164f5001ffc81aa1caae800780801cf3001c48801608003cbd86b94800c2867c4000808086d1001034801c0314ac0012088c507000138806825c11800640247e0004e082cf7d00012c80b40800f1701c94480300ee1ac003808009f7140c24800409c0e4001a1eef50001c7df9580038083489d0000e885dc0802c9306a010800408241630003a8803e0800611005eb480101cc44c001808d49d7000054800e08004cf04c3c0804c0801a3f108f1880060800727009024800c080050b00978c80080800f95001e8c80be083b113000078800c0801c990572a08096306b04002408000e91756d4801e08090fd006b10805430000035effb8809671ee3c014a0800d0116aa18801a1008640006b8cc78000608006df95a074801e0800511027c4080be0819f750000b480bc0311fc00cc1a9d8c03ae1f5c6800940562500048,
  0x80091d007ea0800a080040f00cf84831e1f287000020816f3700083c80067de6000018341d50001269f01c0058080023b04778480020844015000058813c030180003c087c5610000a8800608000a30b60048062083ea610000e8800666b4a400ca0810ec50002588014080010108001511b42710012025d2c000608001a5027a40804c08020ff071958802a08095bd0002c4802004fabc00dc04d784007e05b4a000080321d002620800f67001e8483b6083479b00056080b4a7cd3802320800a93016314801408bc86f000014805e0800067080062f03c75100967489ec00720806ddb000c6080022fc4ac00121000595004af88022080012500e5a4802602762800160800da300786c80020800aab0101c880780800a31010dc8802408000e901a2c080840800de70135e8800a0806bbf000c84806c081f4ad000384813808001f7034f7480980801613001bc480220802ed300f3a885720bbcb401aa0800a97006b908018,
  0x80040f154500803e080f779005a4480840f5ecc000404f2e40020080999500017c80540814ae9000b9c80a80802ea30a24948034080016103ad648290081bfef0002e483f41eb8a400241148dc0020081fc4002a058e5000120800a390cf1fc8046080006108000893447c100441c2a1800cc0c8ea0007808014b1008590801c0be2a800c6db5dcc005c0811ce900238c8018329234006a13da30003e1492ac0016080266f000768801808063670068588066080033da4fc7c802a8c81e800420802911000c2480201f6ef4007004b41401a0c5a95c001008234e3000aa4801a10108000480802e5b0006708016d8090c001e08039fb005808803c0801d5302c2b0811c068a9801a808c8ab300001881f271f46c00e608000df0411b8801c08060df002d60802c080004f08000b535b4f900280800061080028704cb4900560813dc500095c80a01a4d8c00320810f750012888024,
  0x3aa274007822aae4000e2feee000be08014e7001344807e052ab800060800577501c848012081212b000588800208001e7025544805e0801ac9000b28809c3c474001ee08048f700333483f008091ed0037c4801c08034bb0145148032a2366800223e684400903abffc007a08021350109f0817408001c11d5658801c0289b00012080a86d002424801a0800653035428801c9a476000420e4a8c00360806e9301ec90809208041ef00298c805e082dac100051080bc080042d00d868803a08009850050ac801a0804d81000fd0801cdbf6a800240802717002f10805408001f3080023b0263e9017c171a9000b20902bad00003c803eccf73001c0db993003140800053032cd8800603e7bc004c0863fad0000b480180884d810000548072d5fa500038119f20025c0ee008009c08011630014d08024080003d08000fb04f5d90014615bc0005e0801fff0046a48018080043f89e2cc802a,
  0x801fb5001458803835f72800760216cc003c080095f002b14801e0800665003768802a02e554006808013f90d133c8046020d180008a4dd480010172e78001e080cc9b000f5480420801d710014b8808c08ebd000d60413f4037e0801b4f0019988198087e8800ea0828c13000084812008168df00071480f60801cc90055f8801425dab0002a0800859013934800c03dbec001608e87410000188008080c8b7005f388076080349d00f654803e0800a1300b5a0801c07fd28005c0814651002bf0801e0800dff00388c80120ac2b00096080006503163c8022080a105000660820c085574d000058805a08000b30f96bc806008021130d5244815008009ad04577c80e411cee4036c431a1c00060801c09000f28800cb3b9d0001606b5ec002c03ec2c000436ee14000601dc8800320805c510002fc805208003552dfc30803c080199901f8d88014080285d01ed708022,
  0x227d1000280835c1d0003c0801e1c0df40008080b1d300037c808e0623b800180854e7b00004880420ad3f402e26a962000d46b8d480096048d6400041b996c002c0cf67400180837a1d0003448016021a5000120800acf3be59c81ca0802b6d06c0e8817e080727f001944818c08051cb0006b48006080085d006a988050084229b0001d880360808a5f001a84801608004a31629c0803208000ef0d5ebc80161a75d00002ce0ad400180cc5b40066080089f0048d08004080543b0149e8808c080076d06c3d0804c08041f90228a8802c10c220000a080064904fd04804a2adc480046080c4c01084e495c028a204ad80426084dbd3000034809c996b3c00be01df88011c08007c9004a5080f0080472f004610800608005150049ac8004083959b00005480180809f89000d14802408039b3007a3480300800089080047f01d365003809a9c4001e080276b0f53c88010,
  0x800133080014b2ccd81000c4656e800100808d0b0009d8800e0801e4d0e182c801e08002bd0196d080121f4bfc00120800449396908800a080032b00f294800ec86488001847ff78003c33c350002a080017f02623c80540802f09042c1c80600faab400300800be9005194800a080d50d000a20807a02d3d4000a0ba5b800c20803d4300083c804c0805047000b0481bc0803e1d00462c806809ea1c009c5d9764004608001af03003080e4079de80542150aac004804fcf4005404d6740022080263b00a30880860802fe7006794805a0cb00800c467e2a000060a6cec00080806265001894802408008f502ca8c804608005ad0425d0801808000656d3140801208001996c672c802a060588003ea2fcf400881b3a1401c407ae6400780800f5b5bacec812a0807207002c10814c084861900042880341dfc1000380b5400004808022870811308030,
  0x80005912c41481fe0802ec3003b5880260800e710014148064080273500738c80c2080474d000670806406a6680014a1f7e0003a080368b0098648098084f6e500010c81e4080170f019fec80aa08003b9032f60801608f3f4002c080ef9300401c8028080008b2d705c80b4b547cc000e080040f02bc58802e0800883001e54802608000e30f22a0800682b9ec000c08014b1203744800c0802d6501310c80a61391b8003603018c00480807e35004404800ea18700000c08092ab005de8803008005110074f88052080050906dd1c806215f0a00048023870001e38f48c05bc080006b76998c80600800f430143dc806c6442bc002008015c10035ec802e079ab800a208283c004e08011d70be9388018153228001e673f8c0018080143302340c800208045490004d880967b80a400a07a4b9400624df4f800ca2ffdb40018080ab0d002c6480a44ca47c0036,
  0x805f3b0052b4801044d3fc00500801159001a84801e074af80064275580004405946800a00801c330859c8805a080215900273c8066080146f001ed88062080089b14fd7c801cc5d474002c080465d00092c807808047a503287c804c0800449006e648020019da4005802b9bc0030080340f00a05c805c6578cc001601b5280014080569b001a00814a0800a3100895c815001a12c049e138df0006c3b2aa80186080028d02464c800c26c47400ac073d64008a084ec1f000168805a08014cb00fdd4808409c1d2500000c800801eb2c004808010210c42a4801c24f66c000c080285b002304801e4db740005a3aef240006080033b0fcd8080a2080035508006bb005515001408003fb02326c800408085d5004734803c7f28c400b4080002f107844806208033070007d8802a023cd40028080092f48cdd480360800a21003468801e075fb4016a03c7580232,
  0x801e8f01569080500801039002ef0800608004bd99544c8010080b58d00030c801e057be8006604c4c4001e080029308006bb008101003008001c908003710085210126080094d063f3c8072080842301047080367a1bf4001e055ff8001a0dfeec003608073570006f8802acc9fec00dc08056150039248012032568000219709c001e0801b830d4978805e0801bef0017dc801e8d06c0001e080009d08002a105559d0036032fe80042088eff90000548060080006703c68480787bd2e40252062f4001b0080fcb50001e080c00801319003d20802a026b44000808029870006ac801c080149900396c80aa08037c90016308028081c415000d2080360fe72400bc0805f6500799480300200e400484c5dfc0078080142f0639dc802a080da0f0054e880ae35d5840072080076d02d9f880e4080828500320081d80800199107670806c0802501004128803008000a30e9c5883f2020414000a0ee0e0006e,
  0xc80df4001801e2cc000a0832257000468807211613c001a0910f6f000020804808031ff0090b0808a10207c00d20801597000f58801e691f3c004004cca4005608005f3006430806681f3bc003005d6f400cc080d7b300037c8184336e0400d2080057704d1c080aa04840400b201e01800f2084c2eb000064808a0800c9d03d8d08028080fe9500174081460b579c001e08000e9080045d02de1900222291ac00d8041bbc014009295400180805c2f002dac80340a93bc004a0814da30000e8802203fa44001e12e6b800480280c800620802e850857ec8022081cc0015246d80401da080217d02bcd8835a081300f00097c805832cf9400260801fa5010bc8801e0800bf5006f94801608023630539d0803602058c000e0cef780046080116902922c833e0813a1700284080900803a87003ee080100800e9b1e0c00800c08f2c8006c,
  0xd8cac4001c08012310023648078080215b021f84802a0801433001ad083f83a20e0007008059f301a040800c081cc750002b881a0139198002258caac00926b0f00000c4d172800ae0802135001154802e082faef0000f08066071f4c00e408000ef771b04809008000a70571bc80804801dc0006199690013208d749500002c800a0802a13077208804a08132cb0022b480907483c400102cc67c01380803edb00074480260b7698002e07a8bc00b4b69c64004424c49c007808005ad008414809c83a5ec01382c01dc001e0800c770141b8802852690800a8080050b12f768800208002a10370dc806c021ae40118080114507ad2480b604ac90019c086568008a07d8d400306dafac00020821b3900028080543140680196080013713f164827614b2c00008084bb4b000110807c0c5f88000203bfd4003c,
  0x80080f1b58f88054080041902c310804203fef400088425b4002a0246e8007e08005770800989002b0d00040836031000054806208004a9549140802e08020ef00dbe4802408013df1d8efc8162080adf30003788054d4b95000aa037e34001c08055d9003354801ebc7258000808014450dc1a8800c304940009a0800d870e7ffc801e0801b91000bd08062080085902980480340d1f7c001208008e100738080c068b20000240800133049ea880f8080009708001b1049679005408113270000e0801c080667d01f6088002080017500d2d4802e228e58008656180c043605ebf000c6068b44000e0807703000538801c080157f000c3080080c62e00042080008308001e70a7a4d011232e87800985abab802980800d3f4ab81880080815c7d0004a8801208012410056cc801c1dd9fc001808007c301178480ec0afe140024359804000608002e7027bf080580801b3719272080200800b7b002620802a,
  0xe838c0020024814005a8478b000822351940038066d0c00427c04f8001e0806ca9010bac829886718c000e0804783006250800611d40c0034083f50b0000b4800e516160002815411000ce08049b50007948030ac70b4003608227e30001a88094080090507e180823a080dbaf00189c837208ca48001a416104002a080393d011620800408011fb0159a88032080866300627480e208012cd003ed0804ea6e27c0024081f1ff000f6c806cb25dd40014a471c40034080001d0aec3c800804196c00060a8e8810000088066080051b03f944800c080378d0006ac808e0804d41000f4881e0040f0800d208022ed0144fc80ec1879dc015c2d1894000a3d350001b808004090b7eb081260413cc01ce08012df0041a8801c0800a6105b290805a22fb2400ba079c68008c5c40b0000a08000a7080013301671d001e3d2ea00024,
  0x80028d01fea08070080010f0800119019081003008062a50014a08072469d7c0006081800d001770805428e738003001c3c80008082ac6b0002a8803a080181d122dcc802c084330100004480ac080577702db4c8012080130700a350805608000bf0c4244825208004550a088085880334d00016080166d0049d4802c17cbb4003a080592100baa8800808025b10165f880280d4d78003e080276b014efc8046080075508a810804805628000320801139018224805801de7400020ccdb8001e053b0c002e832e300018336de000ea279594003695b7a0003e0816c4f000b24800402f0ac00d4666a84003ca6dd1c000a08020110769f8804404c420004c2ee58802ac8ef4700054080014b08001e70f3c19053402ee6000ec08000113d84e88018100001f36dbc88018580d98002e08523030002dc8042081b6dd000168800e085d1370000bc802215a09800a2,
  0xc29cf80082080cb17003954858e080037346483880a808008050021188008080032b07b36880120516ec00180825c630007ac80060803fdd001f58800637cf64007e06e050005e0b897400600804045043bfc808c0809521000adc80e80800dff00147c807e2de310019a0803437003a6c800610c55000400819e0d000090802a08023dd00a0148054453144000e071c48005a08273c500050c800c0d343c002a080183b23c7b8803c252ca001ba25ba2c01be080131900131080e80804207013f20800cd34da800080807a570063288006088f55d00002c801608005cf007bc080a8086c7150000308096ae42cc006601e34800a808002bd0b82d880e60806e7b010064802eb72100019e0805c0b0006e48014080b61b00081480882dcf0c00327624b800300802c35002ed881384a94c800ba08131a10015f480120982400150bae420001c054c780044,
  0x619a8001e049ba40028080013d3c77f48062225f38004608015670f353480121708f806aa080664d000304823a2b225000540800a7500adf8800c080dfb70045b0803abc2ca4006002498400241ba04400729e2650001208002590138848006080080f015f00802a080055701359c801e364e30000208068690006dc805a08000c12146188024055c100078080006709db80800c09bfc8008e8b36a40044080037114251c808a02e01004de048d5c00fe080166d2b10088024080860f0003d08004080023b1cb528802a08043af000f3c802a08002ef080033702eb010030060360000c08957f50000a8801408174f70004a0804e08000bf071fd4807008013270059948152519140001803f91000a80856245000040801008003fd0d76a0805408b698004202b794000e938278000a082c6ed00006c803808467890000ac807c084276300033c806008001eb01c6d480c2,
  0x804ee90283c8802a08407e900005480628d745000a60802f830005c48002080161b13240080f40800fa705d738857e23a3d40030080061102896c802a038248000c080240b014ef0801613443c0054080c1e100446480065279d000545b4388000e43b314000c23289400fa08008830cd0e080a8080265300a710802008079af002650808808000470d9800800808009770240d080660800e1d002bfc807008000e517dccc814c27bdc4004208008153c9b7884540800683002e8080060801c2700b99482ea24e5a0000a0813b6d00012c803e74afd0000a0f810c002a080004f08000d30573490032b39104004e0807de90013e880300f98a8000adbd4f40036080085937dda8805a080365300351c806e28f82800603a26b8000a0800fe900f21c8002086e4730000e080280801db700aa1080060806ef30067a48024078c9c00360802735003e70804a084484003a0205080098,
  0x86d3570001d8802e08001b1080045d01317d001a08003f50281188012040d3c004808011a734786c80fa080028d1f2ed08294080006d080070902e339028401de40004208b42ed00008c800c04e484000c18fa0c002208001bb4f9c388024037b000026ca451c001608001af0484f8808c19153000fa65352c00e00801fd300169c801e08042cb01a780823e5d1e9c001208032a70097e080260da474000c080082100305c802a02a27800820854ca3000084806e0800a990fe4f8802e08026dd00818480ce5d0d70015c0803eff0006e8835408000490b911080e22574fc003c08001b14f6dac802033d1e4001c580494002a0473280006020b440060080316d07b03c80780274bc000e2869d0002a3a7b04003a01e31800a408008a5018e00800a08a885d000024800852e3ec005408025ab027d7c80062384a80016413c1c00f22ac5680058,
  0x2c6dc02c608008f90037a08250bf75400056d01e3c003665ab9800a22d44bc00a808001cf06c3ac80420990b0000a93087c0020080016110edfc800a04cba8000211e86400820800bfb75fba0803c2bc8d800264cd54c000a9af3f8000208085a90004b48030080312d05ef248112080fad90024c080120800c9134e00c81021f93980096080413500119480266980e0000c35cfc8000408003f1034e00805a08016c30da3dc80180a3c9b900000c8074080024b016b7c82e00800239015fcc8126080b069004c3880ea080017b13ce848302080064100d97080ac088e78007a0800b99422cfc80280818e0300081c801e0800a9f029b68805a069ef4008c0817e3300029c808a0800347ced0888108021fc8001c0800d03008370800c0800727031c08801a0806bef00035c802a0802531001f708012517ffc0034307b2400a208005b3004da080920800955039274808a,
  0x8010910025a4803e080276d006608802808136330008e8804408013f30048a081320af9e400ba0800a6330d2e88018569ba8000444109000ec0800b9b0073b8801208017a50023cc80460800eef011b38800c0805a5b01a490804208481f300003c813a080149f1fc0b8801c1f68c00006033e3400540800df3257e8c8038623c14002a080090538ff6882980800125080079f0160c9019432dc7000ba0e9fe40094071724001e08020ef01183880a8080023b0a723881920806db10018e48008083898100010480520801613003c308002080475d005824801c047ea4005608003fb063ce880540cc520003008002f91e8c0080a8085e92b000130803c0db7d800423a09fc002202583000d406e9d80004673ec000740800737002648803a0803217007dc4833008162d9001dac8032080ff710000e0803a82e24c000c08000e5035cac804428bac400160d212000261edec40094,
  0x81ddd300179880dc436020003689aedc001808df6c00ba080011502b8f0802c042a5800600f16e8000a2075dc001449aec4001e7237c000be0801aff0a39d4815c0922a71000024814a7224a8000808b687f00002880900c986800240805a1f000c808018456ef0001263c2b4000a08074890050888030080319f0056b8804a0800c9100a71480280867aef000054802608345eb000328801c080405d053bb0801808001cf0082e080d208002a5664bb4818210f0b800a8080152b180a18832a4c98940072203c9000340800f950189a880304422d8017c080574d003370821a08011d10157d4802c0bbaa40010080002f97d7548012290520002c08003e550e8e8803c080ec0b004490801e0807a6500c8fc803008001eb034954809a08001df1623c0805605530c00280b7e94012608000d308001cd0301f901860803bd7005484815c03de9c0044080279d05cb34801c,
  0x4653440010080563302ff1c800e0805d13008498801808024af0c0638802a0986e63000014801e0804eb30041c8803a0800dc90078e480920a37569000010807c259488002c08045d9001600801608010b1000dec80260801a4d0a5388800c0800b7b004e5080225fad4400c8c1b1e4038eaef18005b4bc31b80034b06670005008000a705ce9080282ea040007a03ea340046080006b34c440800c09a39b3000018806e0fcc04000420211c000c438ce4000c08137e700018c8062080753b0030708076080ca07000a448048080010d0cb28c802c56e96c00069609b0002202a35400620800a4930a16880de0f83ec004e046570001c080179f1b0918800204780c001e080a3e70002d880580defa8007808000671cbb28800c2cf22000080655900028190c8000260800eb900f58480a00886a4f000024805c0801613081fec82f8080035908190c819a,
  0x18adf4002608004cd003d1880660807633004dd48058c89b8c003c080107b001554807a23e4e0000a0801e2b0a1afc8042080010102830880420a191c005606402800ca052f14015c028c4401a6080041b0071008030080071f00dde08052080042d003d74803e080e1bf001d8080fa08001c90082448170080b33f00023c800a0802eb70a8dc880920800871115a248126083e6dd00062880d0b5e078007a08011ef00182c806020fee4000c30e1ac00400a437c00860b291000e80802afb00f1e080a40829f1b000958800a0c041401580363ec00400800ed5005cdc803c080edc5001704802a29f26800a88a66d8026a6d877402b2080d2e300168080800802c2f01f280802e47e85400560379d8004e025cac0036b69350004e3bb4ec00c60800bdd0138e88022635514002408300a100006c80903491f4001208002230144d8804a,
  0x27b640062080427d0025b8805208071590007448054080fb8f0030cc808a081b9f7000be880fc084a10b000180801e08098cf000ef4830208002f5012bc0821a08b30cb000024830c0800ae508b14c801408137cf000274805a0da018001e03cfec007e08752270001608018086770004608002571c404c801a080010104ad70800c080069d02a6e8810c27a440002a19800c009e01e670000a05bbb4000e08003f5021400800c08054fd003158802808000ef854a48802620587c003c0801efd1421b480060a1bd250000088046081d8e700009c80505e0fcc01320800427033cf880040800761109890819a080013d041ecc81420800c0b04f218814c24776000a6072e4c005c23515400780807f6d00a15481da08001255d63c8824c25a72000a0080c12b000a2080260807033009cf480280800c7309036c801208009c73e98e0802a269e2c00205d8fe400a008001d308388c81ac03f46c0070,
  0x8014cb06be2882b0084ef0b000228833e02ec9c0034d0b99c00620863a9f0001f08060083e62300007080ba08032ed0021ec830ad656d80056080096b280e04800a6b5b7800143ae6a0001808007790b1010802a02dc34003a0800d1f01f9f8800c0805975010830801e08005b300fa5c803c08001d3008ab4802408021e906093c800c08022a3000a748024534ffc003e0801ddb025dc8803a093c70f000024808c0801df900374c807e0a33f000280463e000f6063aec0018a729bc000e05e6e8000c429eb0001e080057700422c80de08984803c0a326e803000968b210000288076872a0c007203db180056080293f02cf5c81140830c3d00004c80240801c99004ccc80b408003fd00409c801c0802443010d04800e08cd100052080069d0164ac80260802e7900c200801c058ae8002a33beec000208000e3353cb0801008005cb005550801208000d308002090de93d0048,
  0x2d82c8002ca9f04000c408007792140f88018024a080026162994002a2dc4a804e00801c190498e880128c8214039c8978140004080003d08003470c243d002a0800ac118cdb0802a0800b5700bcf480620800b8d00147880b4043df0001c0dd178007e08000fb08006fd012c0d0032081e83f000608800408012c102fcd0809c08009ad0027788030084b26f0000d88048a930c8000808032a701cb68804e08016cf0462bc802a080728f0008f8803408069f700024080066357cc0018080015d080016f01a8bd000608001eb066648801e0800a93001824803001e45c001e01d0a00042a43e8c00ba0804a5d001d8880960807d1d00198c801e0800035080004f0adac1001e08010390f4f74803c08003730330548014081f183001004803408030a300177c8024080678100d794802a1eb5e0001408002f50952b8802a08b63ef00002c8028082b9310002ac809c080120d0013a4803c080062f00447c803e08004ff00557880640810a0f003de080a4,
  0x800053267f7880020805083007c1c800c07a8e40004369dbc009602440800060806b95002cdc82ea086c52700002882ac08004cf00e02081fe38e4fc0012080008904a980801c0802383002aa8801e0806a3d00281480320802b99000668805e0800f470014f4800e09643b3000010806a08010bb01efcc801a080064d003b388046080003d080008b48a92d00480802291097e6c80b498922c00140802875003cf48010080226300840c80986e792c00160801723220c20806601b93c00b4338c340014084a9e700013c800a9f6210009eb9794c00dc08000ef080022300f955039808011a701966c82080800c0b0110ac8228170db400260b94a0002426dc680088080024137690880060251ac00681a171c001e2a0bb0007862d200001008000bf0187e0804408038b7011138800408005a7002af08008035fc0004613949400141a1cc400300c01e40010035c1c00ba,
  0x7b8240010080763f0012e4802c086748d000074800c08015170fb39c800c02627c000a0eb110000808669d90000a080160800de70015fc803c0807e4100b7b4802408004a3009f6c801e100000d88cb78800684d524003808128a500161c80a8081810d000f44805208012290073c882fa0820d2500006c82f66c11c801fe414e5c00840800e7502bdbc80e80607740080757534002e05b218000e08017ff0012bc80340577a40014081095b00013c80223e188800060801d3f0049a480420800a6f0071e8800e080d69d001e94800608011d1455ab0803a080060d01563c800222067800480cdd7800101c4358002054bf78003a12b37c004808370970001a4800c025c440002080187d008ed8804c08000b5013a10807a0867369000034801e081251d002000805ab62174003c7bc05c005a080008b24d720801ccdf578003e041d1c003c04f3240166,
  0x122afc000e08021dd009dc0809c08006bb1a9d588004080004f08003a107980101689a86f0007e08000c12ba6348054080025f009e4c81e008000490fe49c80d408006f700213486420802735004d2080240f03c8004c13c740004456d66800160200ac000608000432b2000808608045a300fc4c809a5affc000e001e40000060800f250258a4801608001cf0129a88002063e6c00582fff9400029581b000480800cf1655480804038ee00000c0801a2d05476880660833b0b00009c80662951100032086999b0000c480106d7cac003c0802b270006cc8018080108500360c800e3cbd2800dc8746b0034a080032901a14486300802ff5026fcc80042154840006080014b080020b0a1e9900060801e8900272480361e56d0001e042864003808171e5000104808e080b59900634880260800737004934800a0800cb3039468800808561800340284100008081dcb7001760805a,
  0x163f24003a3bfbc80002084351d0000c4803072491c0058040734049e081b2801da0bc52c00561684d800660aa224007e0805ffb000440802212b2d40066082d6b5000990801a0809c6700724c802ac4352800480800c2f004318801008018c702b1888068080623b00108880063cbdec00d208016332557d8801e08008f9001b4480700800c3118350480981118bc00120801a93004978802808004690e6ec8801408249c10000d08010080010d08001b7039c3100720804e8b000444803e4120f0001208155d700011c802e0801ddb0cea30813271d6cc017008012fd02ad5483fa08028510426a8800c080016f7e6540803c0881d970000a8812208009a30b2f2481e0386254025008da63900006c801a18c770003c0807fb5004678800a08025ab00855c8032044980002a08004811740d4800a1835e800120800059080008908262d000212f3b0006003a030005e0801f7b005694800c,
  0x80005367e030822e35858400660802cb30018d8803e0800ef900100c80060800089114d00802409dee8000421ef7000202dc850009a1aed040150080f80b003f84822e083a6b70000c080020802773009fc4805e1b3180001a0805003010504800c08082cf00082c80340fe7840018261edc003608048ef005fd0806608082bd010c2c804208000b5080038f017ca10068802930003c08071db0020c8801e0800167080059300b63d007608002f5011af0800c213a9800320b4f74004e0320f800240803a5b001a50829a13113400a85f13bc001208052ff021548800408002cf4235a080f0080026b006d8080180802da102ecb0803e080035f8a06c482f208198bf000c90806c3556c800da0800f6b00260c8052080008908001150c93c1001a08016e5023f2c80b8064e5400c0368a0c003c877fec00080262ac001663b268005003c658000a02eefc00120767d00032,
  0xff4b0000c0817ffb000288806c2a738000660815d4500027c80260800e8f002f0881380ce438008e71fcac0012029268009c080224f0010808036080017fa107248030080028749023c801230bd9000840800db715ed4880a2082dcf700051c803008001f31d9e4480620800833018320809052070000120809b1700ef248012380a5800965ae774002a82d908006c080ac63009b20804008015290071a081463ce0140360032b9c00d801d9bc0034037dac0008080035500ca2480ba083ade7000278804c2b16a0002c08002d70a2ba8803a1299e401100f4f34003a52ef00000608012df000f84800c439fa4002c0804fcf00244c804c08002f508008290078b500200421f402a4198e4c00060908c0d000018800e081bd93001c9c800608017410173f08072485d74000a0801615000eb8805c3b6c800016081432100087c806c1307040366,
  0x8296b900055c80061c31300016081d95d00116480d80ca764000c080025114b20c814408628e700026480080206540028067d64004e0898c8003008b4cfb000018801a0801fd30469dc801c024d2c000808035510004c480160354f000aa37511c008e27ebe0015c080058f055c3881a6227a14014a02bc48021a7716fc01e80cf18400520807e2f004e60800601de7400143edd24004806e21c00220800821005178807205a0fc0024035574001801b27c000205a578001c0829e970006c0801e08001073e2fa4801a0800a13171350806008def0004e44d88c0072343e50013808855bf000020807e080276b02c614801208005170b78808034149088003c080709101cb60801e03afd4002c0260b401ae08005570238508122ae664c00ba08002e33e1e08820202ba64001e0490680024,
  0x8001b701b5f0803a070c740096081963d000c30802c08011390018b880900c63c800280dfcf800020802285000d848016083e8810004088044c79390003008002b305db30800c27fc68001c0e532003da080a59d0009a483b4088474001608001df02adf8806c5c20800078100d7000564036b4002a080080f01a810803a0800d2d03150c806e086527b0000408060080042702098080040394f8000208003d7005a6480789f4f3400288b275c003c2b6fec0032080155f0675e8801c083495d00006080420334d400360800a9f3fb490800e08031f701337c80d0128bbc00d2038130023c02fac801060d491c00061de5c000263bb8140082085b5790001b08020083b3230000508034080177b015af880f64334ac046a08ceb800060b0254004ebac220002802b350000808023e300f280805295e8b40020,
  0x8001071dbe6080620805da300f50c802e0800d1300f90080060800b89003804801408055630016e4800c14155c00120f9790019c02c4d8031e18beec000208004a300360880060800dc7002e64800c080026ba40ca4803603e1080040084f7800322a2c24009a67d55000140801b83006c6880700801e07003378820c0804db30007f081500800d0f027f50806a04b4ec004e08001fd009fc0813a06237400580806d0f00120c80122a3e28011a0809cc1003a5c8008a5d6ac000a08003e51a73608050080008b029b0080042b90980062244dfc0018080e16d005264803634d8880022080ed6b00023480080800989009b3c8084080179f00f0ec80485735540022080040900472880d4065a4002bc02a64800b61fbe8400c4080292103d10481b8aafe34008e0430f8006806fc0800a8c890a80082c606cc019808001a31d5e848002,
  0x8011051621ec809016da6c003021f00c00c808006a309c02c8028c9f84c00120d45c80002166e440076080470f000858802c03c520003a080122b003ad48012085a28005ad9518c001e080151123a138800245ea5c0066894fc8006a0dae1400360800ffd001b1880140803eef005ce0803408000d30941b881145bb99000c608758bd00018c80b40800acf0967a480b604ae70008403ab9800b4080004f0800337042d41001c080039701a74882780431f8008eb4a074000e0eb6600046044c04001e080dde90012a88356080a56d00019c8006347720001e0aba4c00040b268c008ca11cbc000c4983ac001eaff93000224b08f4000608013df01f320812008007b5305d60833608000e3658554811468c43c0044422e4c0010067554000801b074000621e4f800b85e2eb8015c,
  0x83e5ed000264807e08000fb0d23c0802c080a625001c28803c02f2d0000a0382ec0042080004908001cf08af49007208019db026a3c815c0208ec00f6080059900e910820a080009d080014b4252d5022e0d39e0005c3027080030930a180006cfe4c40018043ff40018080243d000d4c8042052df800060804de1001bf4804e08026c30d4a10806608013c3009424810e0802add01c7a88198164038009c0801ec50129e08028625f50002c0846f8d0001588010cc2238003614d7bc006c08000b50c3f3c800208000b3115c70802e2d02dc002408009ef12012c801ed0df10002c08053ef0086c8804c0800043341a008012080084104cb8480ba646e48009601c914003e02594000cc08004554e0178810208005656fd2948348037c24015c08024cd00fa3c806c1382d402768bcad80004081c4a70015f0801e08009f763b45480301d31fc00480bcdb4009c,
  0x8000ef1749f482b208006850037f0800c49c3780088048f78002a11385c008c0800e7d0303a4803c0802ce100a514801c094c195000024801a1f4e48004008001f31131d88054b6289000300d0890000c174f48008c084c7f50001c08030199ba0000405af4800242528d000e064c9d000760800abd04f1f4818c020a0c000c080065b0deb34800c2f3f94000608009fd008fd08036065fc4006e0805437001118801e0899d404d4a646440046051cd8008c26114002d633ee54001226cdb0001201b31400463fa5c00018080017519adf08006082138300047480120804e17001aa0800e09e65c004e0801bd901d2b8803a05e644002427543c0036532f8000b03056e000283904b0003c2a8148001eaae11c006c0801e4f05ebe4801a8bc850002207e5340048,
  0x802bf9019190807c080154100d7b8839834d5b800ae08197bf00136c802e3a52d0015808012df006fa0804c117528001a422da4002a16c540002a24cfdc005e0801f75004e30803c080040f00d008800c49746000aa15cdf40004ac200c003608034190309d8802a06ad4c00080840ded0002748018653a340100081126100014481dc08030370008cc80220fec5800c02a3ca800f20f70f4042a0800dc9005310803606fd8c006202e9a00016080370700042c804207b6f0008608060bb00fd6c814208016cf016ce0801a03a91c0112055338000e15905c006071926c00060800a3977966080160807d590006b4801e506f88003205f9d400100800c830faac480560801f4903c338800a080179f007c5c8062080afcf000a1080ba08045130013f480220802983001cf8800201a834003a0802ff9011640807e080031d0076748278,
  0x80bb270044e8801e5aab5401160800c89001d508298080083f004c8082126daf2c006c0800083080010d07aabd003405e9bc005c01ee5400221471e0003c08028670008888006080c9110005c480bccdc44400100801e4d057ffc80060800287052ae880a40811cb30001f08042082647d000164804c55bfcc00ea08074b10059408018080006502505082840804d810113f880060c08cc007031419c001809be5c004e0802dc502e4d08026080041b10822c8052080147500a020807e27249c005a080056500e8b0806008014d50644d0801e19b4a4005a080b819001c80801a02310400220800d2b0030a88078c86e08000809aca8004c08010af3f795081740801051006978808c080100302909080b86cbd00006010000df0198c08002080828500412c812091184c0018027e2c00547b4b04002208030670254a0800c0800029059b38803c28b6f0006203a24c004e,
  0xc171c00180800269026b2c815236d1200078668b90005808001074d700080382fa5f001d2080b7ef0005648096032dc001b2080274d029bf4821608003e51160908018080001f080044917f901001c08017b313fe48804a04d7ac000a0640e0001a09b3d40034023cac00300338c4003608030e5000798811c0800083080028107118100ea0804207001fac80880a40d0f00000c80321007f80022139914002680f4f801c0080b46b000d3881260805ca702c9dc80120806343001f68806e0abe8c005e2eeea0006e08067130242cc80581ac7fc004e080ce0b00205880140857b7b0000508034080fe05003498809e080018501cdcc800a08002090129a8803e0a6f34008a0800199083e288234d4c720024a080079d0345e48014080010f04ae848072062f80003a0800e8f00e16c800209c4580004080017f137700802a080336b0016bc80200834879000314809c08210290001fc808e,
  0x55948018608129430015d4801c08047bf005e74807a082a485000250807804a840022ea7c164023e08817fd00004880140802c93003a40807606bbbc009e0806b05004f888054089c35f0000b0823a0800841175c0480100800175080044f018f25004806de9c004e08003fdca0710802a0800251080044500aaf500801800ec0078080085f0055b4803405813400121982a0008408039cd04aa18800c0818bcb000fc080aa8a6fbc001263545800120272cc009a08001cd06e250805632f08c0462080029300818080a60805a5b0015e48048080263f018b64800c313d7c00240e9cc400607b7b6c003608776800320801d230037948040083dea90000cc8212081535500193080700ed870000e0800ed50039d4800a080e663000300806e0800ffb0035a4801e080ebb1001348801002bc38002c1172b000d60d7bd400081323740054187db400e408001e70f95b48268,
  0x1aff38006aca578c004e0506280008080122b002f0880eea9896c019408778400125866a0001608019ab052fd480240801855006aec80540ba83401220c80c001a208003470067d481040801387005e24804e080020901edb8805a08097d3001454800428895400800807e9d000e7480460800cfb10a130806808a40bd000040801808011051a8130804c080059f002f288018080064d3e79d8809004948800121bd8fc00123d8de000fc2cf358012605ce1401c2cfaa88008002a128004808024410007e880ea06e5fc0034158fc405400800a1f007be48074080220900d2dc8018040b4c0006083b5df0000c88018080017b0a2fb880580800d690026588030a2f73800180836df7000198804a08015bb01f85c8004080745d010974800609e4f00020080052900c67080846c2e28000c0800d79006890806008012290095b08058319440002c,
  0x800b4700817480360801fe70ec7b8801e080224b035d94803608011c50017308082080191521fa148056080387d036a00800402b8a8007e0802653046d4c804a0800f1702c728816e06e15c0004d288bc0060c4d49c0018080074b00bd54800e0805707005e48827c08001c9014480819c767d48002c0465b0002211a5ac002008029c3006cac80221b412800180b518801103dd30800a8140858038811f1d8000c080351d00252080123342b4001e0800a9f048c00802608edea100001480122e2590004608169030016d4803c20052c0204080142f0012cc815e08004270058588006080048b57c07480e402a604002e08180d70004f880620800167080041900df95006c079a54014808027730071f4802acadf28000c08004c1006f008098dadfb00018042e60000c0801ab9000898800a0809feb000e4c805030e92c001e080f1370011a8807c08015b51621e0802c,
  0x11aac4000606bc48002402c30000288cb5f0006008000e50771f080660801d7d0476dc803e0b16c430000088058037a5801f4a6b61000880801df5025500801a080129706c49c8018089771d000034802a08009f702f4b8802a036964003a1759800014082cf450004d880e8a1f8980150080013d0b4b88802a080036d90773480020800e75190d5080300800a630023f080280800dff02076080bc28c438009609024400dc6f4fec003c08d774000c08053870006cc805c371b9c001c0376a400140800853004024807203d528002e0809f7d00c59485ac0bea34002a0823a650000908092080075706b56c803c90d3b400c0d23c040006080d4e3000598801e24264400049718ec00f608032630184f880549764100024b9f0e8001e080307d000f6c80900e2b9c000208050fb0003388022080154100c7bc800ed4aa180012,
  0x452ff000529a877400c01c158c001408003c7c77b0c802a125f50006a1024bc029c0801ead00172c803c58f70c002a01ed4800f4080a91b002eb0804e05130c001a26da60006a1b98f401820800223011b4883a0080102b05c118813a0e3b7c005813f9d4000e085b8e9000038804c14997000143437a8001619725c005c0800a3902bc1c801c03d17c00120809b630028c880080825fbb0001d8800c0800c9d2c8b2080488854100076085353700003c805004e4e4007008003a105e7ac80921277c001808e264000fc6154280004080003d0bed40801e0800161d4685c8018b9c03400020871ecd0000d08010080025f01ca708078080d823004740810e4c8dbc055e08005a7068148801808040b10194e88014081b10f000ad0800601c02400120374e0002817a3f00050087a92f00017080c60808040048,
  0x800b472c6a98803c088a523000020803608045310004b4807e08004d54629c8800a08006c501ecfc8006ba8898001e9e2be40056188350000c1205f8000c0800d0149a500805e0806f1f0003cc8086084c7d500027880ac080015d0800427037c210180080124700a620836002136000124f743c04bc04fc44003008069e301197c805006b7c4002a08121e100289080240800e270ad96880161510bc0044080128f00c074805a0801ec7036b80801608022db00279c8014088b94000c08068b1008a1c80120804879015ef080468fd054002a0804505000390802008165e5000170803c0875af100003880180ac6180006080040f009fa4801812515c007208003fd8bfc4880580808c0b000528802c0b4d00005a08ae5d70000bc800601d7400018a5313000420800eb713c7fc800a084193f0004388026026e34000c080079d00517c8028116ebc005c0808bff0022fc804e05c8f00030,
  0x802f6f00177c803c08004450106a480e643fd3800780805aa1003bf88102080010d1c1f448354cacbbc001008006410a5bf4800c0c49ec007883bcbc00060542580042080052908006a300348d003808156830009ec801c49080c00060bac3001b608a5793000024800233f9800022080007f08002870328bd00421f97280032119bac00a009ed42300000c80860809d270006c881544544a000840807c93000708805c72eea0006c080016f3738b8800a0802e9d000744801208088a500111080200d3a90001c08020c3002208801808010c904960880aa0338b40012553f70002808000ef14da20801403da680106022bcc047c08007ed00850c8238080341b030aa4801e04d29800321021b4007064b7d400e6104f78002a0c3c73500000480ac08019fd000abc803208096fd002338800a0838fdd0004d4807801d7b4004208003470113a0802c08059db01bbf88018,
  0x4aebc00140768d400420800b5d00446080820800ac1002de4810a1e236800ae1afe94019e341030002e0804d6b015ec4800c0800a9900378c809003d32c005601ad1000640801d69004f3880bc0507b0002e08011a1028074801808000f119f8b48002091be0008e243e1c00660802a830010f8814601abe4013623f64000aa080052940e124808205fa78023a3c59c40098080691700b3bc800c0823e6700007c8024080645d00689c80fc0809007002bf4803408006d300e94c801a08008e1001a90802a080020900d6cc80123790d8004e08005ad011c2c808208000c1020868801801df280294080070915f06080740800b110094a8800a0a49a8100000c800267f520001c08000c502548882a2081b60b0003ec80dc20c69400084c0c84000a08c1333000078801805e0f8001a5735b4004808071f5001b5c807e08043cf000688802473cff0000a,
  0x820eb70005f4800c0801a23002c4c803c396174003605c790004abaac94003602c27000640800071199188803c5a2a90002a08003f5160aac805a040c0802a80202780004080010d0ac5908048080092b036ba0801802595000140d1a2800a80a0fe8004e0814d730012d4806408009891d89a480e6177d480034086d963000120805608043e100be4c808e794f2800b40818095001d1082d80800313016f00807857469001aa01dd14005a7463d8000a123fb4001a075bc000be201f0c0032080129700dde0801c0800d2d004ab8805a10989c0014d554a40016080049d15cde080540b4a98001a080107b039544805e0821df300028881c808001bb018678800e080023300a88c8082080468d00373883d4082420900067080ea0800c5f04100c80460805bfd001650803c080004f231c78802a080132d0013ec80a8020cdc00021fe5500052,
  0x813faf00023881aa0801541001bbc85343a658c003c2cf32c000c0800c910b4ca4801806a1fc00041272b4001e67c6c8000c080019901d490803008004278e5e70803c0803c8501a6288066261b7c00124760280026080fc61002b34801c029334005a08c9029000030800c08038dd00205880ae0f17c40006080103d01d01080120def3c0018080c27b00015c8060a869540002314048001608010c1033714809c097a94000e1329880294080220900cd308060953ed001da9a21dc0070080049d01662c800e0800bdd1142608046080425b004b9c804808005bf00855c8030150b4c002a2b7190000cc67a88000c08013810017a080060198fc008c0800e1d02c344804079d6940012174f1801e808005ab3d93e8819e1d1d9c04780801d4b00171c80240800a670025148080080199900122c80240815b4700064c8006988a80009a,
  0x806751000a0480d208000b33017c080940801f39131088807a0810d93000a4c804e0800ed5003a28810c080064d3fb010806c08014cb01e0a8810e789b3400c00374c4003204724800480807577000b388024080259302fd4080160805585004344802c080010f04408c8012067948004683f1fc003e141610016c080038b0366a881b8080e0d700017884300800ac10124f880122ac12c000e038f98001008bf567000018807e77e01400142e66cc00780800be95fd8e4803608008330e7938807e04b5e4003c08018d904630480400302c400600800bdd00444c81b229f39000226e43fc000256a6880058080391d001ff8806608000490800097117fe5005408018b900843c801a08002a500c230801008000fb080035b01ec31003e08075910004ac801c3da00400146b07ec001c092eec003e0801d350047e080480842143000470802a83f6ec01867798f00006080091d4fdecc819e,
  0x4f5ec056411fbac0012080480b0153b8805e080470f00072c802a080616f016c08807e1ff6bc00300812fcd00122480380808ba30011cc806408318d70005ac8062080303b03ae40806c0c465800480869fc100012880d0023e38001e520a94000802d034004608000e301a0a08014081ca3b000908808e080442300288c80a808005db01f9d4803e2cd49000fc06f75802f4080028100a3f0805e856cbc03b64438280024025900004608022750011ac800608100010004688054460740001418f45800460802ba902a57c801e080baf10001b0803e1621640022080139f00621080120805dc101134c803e0807e290065b080f609554c0070088da570000548060088477b000024807ec985680008042968006c08de0000fa03431401440bd9cc016e0800049069708807acbc76400d80f0cc400d808000a3080012562b8ad00243f00340054,
  0x8001bb0e04a880060800fe90804e4800e0834e55000080801008005ad010c2080480800d8500657080420800a8b16c6bc8096028c200060583b6000420802abb0022ec800874fdd4001e082040d0003508046749d3c000c080006508000835409850048080068504784480f218d2f8008a08047230007b480c608031a9028e888118089238008a5b517401ce08000f101399880080802c9f0a25788006119e9c0018080069d0cfa7c8046080d3c90007e0803c567a6803c627738c009c080010f04167c8318080127d05a17480487f8bac00603800003cd4a24c00208017410141a080480802fed0a8b9080060800b89064924801201aa20007c3dbe2800080a6928000c0802065029f808030082ee85000320806c0809a1300eed880163e565c01400800ae5007724805802e9bc0114134fc4009c0e2b6c003e080abf500265080ba326b54002e0993c000440b154c30000088012,
  0x154ff40214084f0b70001a48198080025700c39c802a1bc510000e080139d371a1c80600806b23008084808208006ad802f5080140800bfb66cf8880300303e8000a19b834005608008bd00d8c8803c1f1db0002810a4c000ba08eedfb00003c800c1ad2c4007a0835c00012085f29f0000348048cd725400360e6020002a080005308001333614ed00e8081174f00050481aa01bca801580de24802880804fff001838822e08000e3080016f29bbdd0006100300007c0e3b6800b40f07e0008610402400d82adb1c001024a254002c0813ddb001594801808001f30077a4806a45c3780018075618004e080003547bb84806c090c03f0000248042080035b00abc0802470c128002c080164500b660800a080059900f024803c08009fd43d484808a080009d080010f3090010038d602d000dc0deb2800200c6db80186080161901a41482d05c37940022,
  0x8091990040888034c6f69000a811094000309940e00042024d5c000e085efa3000040800c0803db5000cf8803a2c0fdc009c6bcba400300ac8e4002a2d9ac80018065da8000235b2f4001c0231e400fe081bd6f00016080520800c610203ac81a00807d4d00517c809a080049d24940880440800611003a4080100806b11002220805608016390824b481ccc43c44014408013ff00162c82ca08019db006240801e0801537036c8480240c50ac0056080264b02aaf08054080010d0e1e688072289384003a0800bf50da7f0802a080ea4300345c8014080050b86d8e480060bc0f8001808100b1000e78800c080139300b8c0803c03efc8006c024f700082080004f19e86480c00800b6501623c80240bfd240050081c7c00220801349076a4080c808009f5147130812a73155c0260ce494c001c05529c00200807a9f00024480120806c5f01e68080d2,
  0x801e890026dc8002080300d000f08801c04a1900012084840100003c800c08004eb06630c804808004634e6aa4806008000c508000e90c597d001208072fd000600802a1a1fe4001e080067f007ad0800e019cb4005a0805e0700d8a0804008005156079e0808609a5940028080faab0008f4802a08003fd2211f0801408024af00573880b401e020013e0801091001a7480be080469d00376883a2080268100a25481f2080025fda7b40813e7c8fb4001e046098001a0536840024085853b0001cc805e01fa10003c195be8001e080040901761c80800804e3700d60c801e4b36a0018608002335ac5b4800a0800cbb00fcc08048080254b00543080782df9c0000e0801e4f0012bc803c629234002402dfec006a13f650006e08063d9009614813808009050614148060081770d000374843e30a1c8008a080337f00279480064279d80022375d2c0044080059913e50c80b80800c1101932c801a,
  0x21917001189b5c80018e0250040072080013701378080fc1a465801da080394d006c448060040dd4000408691cf000054805408018d102bd34800608000b57dba58800e152404006a08084a9001ed8800eacdad4003a080061f01f6f880180800c0b2f75e880380818151000b68801e0800a9702308c8046169590001e080002f08002cf2fd4ed031a080082702e0008010080008909b0a08030067f8000660805aef00df5c831a08201ad0005808054202d68000641e66c001c04bedc000c39f7140032080076104b59880400805cf9000e588024080017b078330807408000650800097241649001e1960cc001c080045d007bcc803602bb48006c2bf2f00050080003d17b970803408000c1080019904dec9000632a5f4005a080009d080015b037cc9003e0803ebf00498480b4064dd4006c0cda51d00000483c00800fef0350b484bcdad0a4001c0819f6d0005c4806080b3d40008086048100002c80a0,
  0x16bd68000207576c0066075c68001c0800029252000807408010730143f8804226767400c421b574003e1583900016081ddd30006b48072080009d1f188080020801a35001cfc802808001e700f0b48072237b28004a0367240024080174102a3ec8010180000b46071c805008038410144ec8030080a12f001c4c816008012712ee4ec80082e856c019607c41001342b58d800be095c9f5000024839803681400280809e5100024c803808018df0f310c8004025aac00020804c1b0006d080040800f25028f088018104f880008080470f0007a880a8a00198003408018770078f0804a078ebc001008006490099fc800e09fb2000400800e4b021c60803c09040800c8046c18004c112c80019e080467f02af84823608009fd1c1b18800408001850625b0804a0801237000c64801009af3d100000c8050080360700eabc801e476540003408000c108002390bc0e90014,
  0x3f2ca8030651d60c00c401cd7c0020824e9c002a08649df0000e0800a08003ad00e34c800608000a7080010101b30100b44ebcb8001e01fa040032055118001e08001cdba12c4803a0cb658002a0812839000834804a01cc6000a03c1560000602fea4004e04132800780800337024138802a0800089064adc802c04669c01c030987c0012080074b0fa758801e080c371004704802c0ed91c007e08003a1029c48800c0800ce500d630803008000d304fc90808a081116d002b9c800a0c95280084080082100780080cc0802531002b68826a080009d01ae2c80de081d6e700019883500808131000bd8807093a278000e081576d001a3c8108081e5cb00014c8010080481900096c8006080aa47007200801a01b01c0040080409100213c800e0800d013759d0807208797fb00002c809408007c304743c80202c0bac004608cf29900001880483f8958000608dc84005a,
  0x1d56c0004c7506c000c0804f87000c8480560823cfb00011880180800871017c98806a0800e8f011e2c815e29222801e41bb04000382d34d0003008049e7002630801808018350040c0807e165a9c00467c47a8002c08128bf000e20803a08003b301a7fc8116102f4000d208024a100099481b0239434017a0800b2d0018b8803408000f10800509020b210068442c10002808041ab000fc08006080742d005d0c8020029974001608013ff011d188006080016f175c8c805a082195f0000788002b6af3400dc0800409102d44803ea3a990008a08007c3041144800a080d939001c38803021c7f80012084f8b500009c801e23257800ec08000a30420b080a80801e1306d54083c00800f5b00eb408028acf1d000120804f2d000bf480364b246000240802e3301c098802a06015c001e080016f080028102ab2900425a7944001ea3dc88001e08000e90800101105e7d001ac1893801c8,
  0x45abdc006621a61805ca083bd5b00055c81022db3e0008239d7dc003808005275a06648022080264b00139880480f16c800601da1c800326d045c003402ecec00300765840036020a00001208008710202d48006080059f81b430805c1a24a8000a080b8bd003bc4802c08006410972f4803a08004fd0b4978808c08116170000e08012236edc004e02f5a0002a05021c004008054e900618c80240800e1d0801248054080ed1f0033848090034104000c08122750006548032019f00003c05ddb800580c751801a008f830500003880425ca65c000a0801069018600822e08006d3924aec8656a62ae8000a080035901be7c8014080099b06fe8c803a08007c303eef8802408000712a000080380800125080028702297100660830a5d00004c800608068ef0100a880043454b0003801a240000c08006657b30b8803c21c91000180801145003c808036,
  0xb3bec03c20804dc9000d308028081f6eb000720801808004ff5dfe10800608001c1024ffc800809bfd4007e02b7d800065e2c94005e0801f0d000810805c08156a7000938805a044e940054640084003a09afe8d00001880d208000950bd33c8030020c4c002c46bed400100800049098e2c808a6dc398000608025d90445ec800e23da3000420800a930014e481ea080193101d14884fe0811cb3000624814a080247d000a6880849e09a0001e080103d000f0c80080851ad3000364802e563838003e08015b5000f8c809008057c5011d94803008e5a4004c0968c9b00000c801408003fb2f7db4800608002391bb030801c0800b1100a6f880bc022c40000c01a3c80046080006102a2f480260804e170013108018080f0cb0002e0803603a8c40024080003b062954c0820804f2502bf68813408016af020480803403aa88005402bf50002c077428002a08088f30008a48060,
  0x201eb8008a0801d4b003e94801408058b5000514800a10000176bf41880c608043c701fb9c80180803ba50195fc804808031db000774805608000130fe29082201e6cf00108033960014a080668900033c8002084e19d0002f880040800067080009d1c7d01001808020650008d080b40800199009a98801408013ff006d40808808034190009f08038080002b08004a30da5c100a253813c0046061dd0005008005bf0345b08006d02ee4004008001eb03a17c800808496d500010480720831fcf000490803008217030000b0807808000b5aac380820e080599f00303c80600819007000174831208001a337fc808096b9b6440066a53e8800020739e400243f1ccc003a0844951000468805a0f5f7c015801ebbc00300a265c00722202a0007674741400381af38c005a081106b0007f0804201abfc00b2084958b0001c880840800df3785a60829cb14708000603465400d803779c001c,
  0x2c1d08002608001c995d7c48378080f4ed0013e4802a0544e804fe0805c890022cc80100cbc3400561c58e000220800dcd00a824801e08000171fa7608030080125f00864080260809f950088f480340800b992a4b9c80069ceb80002c08068170004b880ba08513110002a48004c6435c000c6e9f04005616aa58000a082be1f00021c802a0800dd5001c8080246598c8002c0800b8d06c92080060800f0b000fd4809020cfbc000a0800edb001620801ed9fc8c00fc0801d5d0037748038080002f080009d0b1d65001c236d0c00421323c0001e16698c001e0801b050015a880600800c410f83b8804e08038e10189cc805c08007e100c224801e909638003470d5b0006608ca81700002480560fc5a802760800745410a64802808000ef08004cf01ee4d000807274c000402c27400064ee9e80038083a915000128804e0802221007ec48052025ea800785524c80030,
  0xdb9f0c0144068814010a0203c8004008001190105d886200801d3901a82880102d7e48004808048ef004a88800e08087bb0139c4800a080008b02f748801a08002dd07b55c802a2f87200024080022d15ed2880dc059d6000ce01a1a4009a080013d080026501e151001408015670f5e7880f40800083285300801e0c377400607fe9cc001408011c5004234802a081bd99000cf88012b5bf2c001608037f1067278805408005092d2f10803804b3200054080118d00168880a00800ddb160998811cb6b40003f635e07c02a40802e7900861c80541acdfc0012080015d24ae008062100038f009af4802e080016f06e160800e12185c00060817ae90000f880d808001af02703880a0080357b0005288002080094d203a1c800c88064c0006b7aca000164b239400420806be1008730801e07079400540820c8f00050480960800c61283fe0804e226014002003796c0046,
  0x800a210038808024080035f1b9f6880120277dc000a606600007a0803143069d0c806602ad4000300800e273a57a0802a3af6940028083b875000594807a026078001c087c28f000090803c035da8002047c918004e01b19c001002be84001a11ac2801020808909001cb48034080101f003e0481be036380003608ff90700003480120802383015d9080606edfd0003c0800e874023e8837e0840e9b00055c831208022750e6ba880401dde8800300801d7d002058800c08000c508001b1013da1003c0800eb7009708802a3fe91c00080803215001f1c806a0805453005c70803e083c23900006480040bbe84003204e388000608016a9002a448066080c4eb0008f0802e03c3e40038050b6c0024080013706f4dc801608004c1bcea1080d80800b29009b40800c08024290027d8806608018a700422480620c1fe80034097f5000380800f31000ec0803440a268005a,
  0x80146b2caee080600800ceb2df6e0807c07d088007408000536ae1408030080c4550015a0800408044a1003c48803c1a71e0032c0800737007b28800406b70005be081f9b500144c80320431e000a22bb844000c39782c005a18ac1000060800eb70012c48004081e887000d44804e0800095080041b051361403002e8000006080132d0c834c804a0812bbd002860807c084ccdf0001f8801a0c052050000048066081f741000848801208048310006dc801608000bf080033d01fc99001408003fd01ddd0807008d87000260b51bc005e0865af70000488008219ed800280815061000468805a0800853022bfc80060df0c800240805381018ae0802608fb8d500002c8012080051b4f76308004242da80014487300002e86a81c001877a60c0474081876f001494826a06019800c0083c895000228832408003a901a850801808007ed5bb54080021ff984000a08357070005b880082c56e8000c,
  0x8dcb18010e1a9c0c0040c68e4401dc08015f722eecc84e008004070ed514802a1b1fa0006a080085f0bf70c801408001b10435bc801801a0e4006416c1940054c6f8940084631a64004a08cd8a1000038800ad49a24006c0800bdd003a4480240800ae700c53480021a88d000460801a3f003c3c80720805035002c40800608149b7000bf480320833463000410803a08003df10e024803e08007612f9ae08040080021d0f08a080240d6b78003c08458b90001e0801e06c804003608001cf073db88032341bac00546bd3ec006a04cc6800e49de0300084030c18018c080258d06b2b085ca081276300036c804208038e3004e18801808073ab000378800208015110a2ed4804c080014b080076d0142bd0050836e7c002a05d17800120801df9024e8c800c89053c002a30df28003a387c5400086343cc0022080006b053b80800ed013cc0042,
  0x1678cc007e050288000a08210490001bc802407aae4002a08049d300d7888006d6fdac00e6021cd0000408000fb031ba880380f2858000a647214000c37d6c4003c0801b37013e0c80840800d1387ac8c80480800ac100219c803608005a739957080a403393800340800b1500ed60801a08005b305d12480a0093999f00003c80120a0098005009c817f00000880220d944c00320800dfd00124080761b31a400445e9a2c015a18fe2800cc4006800054080178d0111a8850008003ad10b2c8804602bf8c0038535aa400a2080107b003c2880300801499005008800a08135610016748078cdabd4002401bccc00062a9ea0004a08023b1000efc80120800bf588da0880160805e1b000a5c808008017cb009d9c80ba08003d156bda880cc0809b17001b10800c0853e250000b8803c08007bb041920802e08002a1c0ae5480cc08000530800115443905402c0800959379d3c8006,
  0x80018500f4f8809c01fd700020080748d0052d080d201a5f400280800d0124e1cc80140a58fc008a859de00042080006b06415c80062a64d0006c044b28003601b64400280800d4f0771fc801e0800427008dc0800c0800c1100316880325b7c84003c04be0c00c608277930004c0802408287590009f8803601dfa401860803a15047c8082bc080009502df48836e05a0dc01660803cbf009a208114080d4ab0005b8800e020014000a0800869096fd8805408006532cda20800805e510001208170e90000ec803402ae7c002008008e90c66ac802e3c45180020088c40d00002880dc0800233041370804406c998007c08006170b9e5080380800821091540802405ff18004685b57c01dc06935c00c008999c001003d8e4002a1377c0004a08182b100038c801808037f105f20c8124080089f417d8c83c203563001d4340328008a,
  0x80020b08003590146cd00720814dcd0036e0802808016bd00d7d080e408000610a07e880d40a8760003608000df036d84802e4b4cf800380809ff50012e88016080d631003c5480060801583009570800c08002950063d880183dc5180062080addb00192480280802197031bcc807e08000b5023bc8803208001eb0ce09c83a608197bf0000a882e401f4200012080015b010c0c80540802e2d01c52c80dc0804f7b0189b48054080cf5f002874801e08081bb00391880145b8d90003c2207f8008e01d5ec00662063d000441013c8001c0800685a8d35080720ac05c0002080421900062880300528e800120831e4900071c802a080539f0011f08010541350001e0809a5700d6a4800e080387d007b8880f69f5ecc001008001610148748012816648012001f7e802b20807f3100021c80fc08005770055ec84220800cbb03d478801c100011b00fe70801e094b2d700002480140800eb100e744801097c71c0012,
  0x1111a000d81071500018080005308001df0e51c100c401aef8001a081a3b1000154801609cc4b3000018800c6d854000920801f01000ba48070081cc25000e0480380810a6f0042bc80b814f5bc002408000ef0d5ce48002080099b007850801c12061800920800815031e6483844b040c02e208002c50197d8800a034efc002a08003b3007c80801a909ee4003402675400080800985016954800a08005810468c0800e0817aef0002148010427494002ca6caec000608038c905d1608070067bc000300800067060ae08098080096b00bc9080126b2894003a0801855001b78802a0898e010000b480c008007eb00320480024c3b4000b208022030ec79c80c608001df014af0809008004e10a485080740806409010a688034080254f007f2084a6207154000a08009f72c9b80808005ed80002a57bd340028080046300ed9c802408000c756ca3c802a11904000a8080032b0800551005df100b6,
  0x82296300018c8194089f14002e3358c8005408006f1005b8080a25d5b8c001e0ca200005008031030058a0800608037df01acfc81066a76280008059c68006c091fa31000020801e0804561002f8c80a608003f5007278801a08000472977648052080048b6ed0008038580c1000460207e4001e08000c10127f880140800827002fe0819c0802cef019b1880a8080080f5f7348869c045f6000120637bc003c0806c910004bc80180800089504d5c802a080ed5b000fc0803c090378002c12dd50000c0801697002af8801808033f1036dd880181884580054083edb30000b08024080135d035d988036a87894001cc26f64000c0800a7f0016a4801e08000a7266670801a0800511003a4c8022b810e8005c08000c50733a080360806aa30027bc824a13da6002a80da170002464697800460812475000294801e08000a3189c0080026c655400640808eab0072fc810a,
  0x802063000968801808cab4700006880240328d000400fd2900098080010108001c901f52100c4080285b00115880c808001cf0ed698807c087259300003080c8080386f0007c082b24c51ac00b2080052f0193f880ec628420002e0c8b8c000e2c24980018080038f080042d004c59001008044d7001db880d402387002be08001af4989c4802a080059f61e56080be08005ab0343bc80060802bf9081df8803608022bd00603c801a080003508d478801c0579000074087df21000148800408002ef1c5f90805a08000b504adb48036269f1000c608a425d0000b4800c153c0c0060080017f009804800e10d030014208000df3fdbb48056080045d0664408004081f59b0001c8807e08241cf0005648030080668b000d2c80540800f0b04359c803207ec100052080684b00156c803c08006830042b4800e080264b00537880160811f7d000834804408003d700dcac80220801279006a2080b4057ac801a602dbe401b40800c6101e474806c,
  0x805273000420800204d8b400de8f75600024080041b154ee881603751680288093c5c500001880c80794f80034170610006c4551480138315678037208256c1000e0480082c7694001e088f4a9000028807808011fb0add68803008025430462888024080fa9d0042808022080031d004a64800c376644001e08007135e1b688044080013d03e2a0806a37a45400c208002bd01296880240800a930bbb40807e08000a7017a34801e518498001c08006df0123f08092080103d0ba71c803c08324c007208633830001108108080016104f1c08136083e1fd0000e4808c080244d036cd48042080fa3f0057b88064081d7eb0002708054250cf8018208003c720b0c481d2080003b0421e082ea07ab0c004e045f70002e01dbbc0018080286100093c80140800c9100cd3480340821f190001a4800c20f9dc003c0687b400ba08029a70033f0809608055510009b4800e2c31380060,
  0xe1884002a08052bb000388800608008dd003b8c8042022078006408011a50012308204080ebfd0009d880300820a290011e8802408000b3029820809660d3d400080800eed0014bc800662627800243f4870001e10adbc003008cf29300003480240802fdd00aa2c802a08012410c2df8800a080883700210c80080aebe40072091227900001080480800b1b048a0080228c0cf40036080015b09f2d0801a081fae90011fc8078ba768400060803c53004be080d608022910041ac807e0811ccb0000d8806ece644c005a080de1900030880b208000c501403486e08c5aa4002e028d28000e6fe734003c0801b41006f1c8058080063d2f98ec801208010f3003300802a357f3c00260fc460005a08005d5006c1c8040080151f000e1c803e033cb0007c6bfad800681c8e180016030d14000608000610ffc30800834ffa0001611d30c005a0657c00030,
  0x176b8c006c08003134c745480484250f4003c081d44002633145000fa06b70c007a080146b004cb88034080156500b88080442901f8001601e9cc00441a92e4000408003ad00c7d4800e080002f0651e0823a080349101b7b485280804c21000754809a08002e3004e18807e08016bd06c23480020800293043288801c080061114d87080244d85d80014b66680006a0803ca70161ac802a0801c8d00640880841eb01000120801cf900f4a480140871b6100014c802a08001fd0c023080060804ed7003124800a080002f080007f0c61b1003c08000e533ad888126202a64000808070a500176c801c10000bf7b62048048123264000603ff780024080c1db0095a080620800b3f0035ec802a0813dc5000508801008000fb0c0dc8800202d0c40028150c54002633cf98004033cd08004e07b99c00122efba8009603a58406f608005c900543080c008003df0765f0801a,
  0x8000a3052f04802e0336f0000608000c717bc1480180801afb00143480204f171c00160801a2d183a38800208049e7001cf4802e2fe0680036060ffc00080801697005a3480282d20c40050080b2c3001fac80160802737002610800e080548f00055c8018086f70300002c802a03143000060800923021124809438f2a40074089b9401540816ec10002ac80c20819d210001a881f8045ec80064082a4ed000390808a08174ef00254480980800b8d01425481982444240144080184304781c804e0805eb7000e0882a6080118d01534c806c08f3ab500001c80060800175016628800a02fe44000e452cf8005e08bee910000248024080077929d624803c048b9400240224c4006053b4ac004e029d180024080d88f0025b08078d8456000ba0c02c400f8293d1400d8176fb400a00281c400e00804fd90051bc8010044eec00aeb5b690002a,
  0x805bf10002b0803c0e02d80034072570003c02509800566f4424004e08002230e03b0800601d8cc0036274c18002a0800b7b00529480120d38e00048148f70000a0814155000b048080086469700007c8022c7f1e800260801105005e4c80cc34f0fc014807f0740326afafa80070080020908004a900bb09003e080015d018ebc80520882d800080802ccf01a75880e458d4a0000a08083e7000c6c81380b8bcc01b63d707000da08002cf0244e4809c079a840054087e8a700002c802e100001d983400800877635000340812bd50003d8802c0830af9000130800c1b195800bed9998c00361c0ad0002610576c0012080ed65000dc080186c3eb000642aade80114144ba00318080067901341080b6031aa4000a080018501f6b0804401b0c8002e081773500015c847608000e905212080120ee16c0018,
  0x8004550217c8800c0800d3f02ead0800c038fe800d808055fd0007f880a408002f5016c0081966a2f8400121ff8f0003206451c001608058a300a320804e021144004a0800f310213b080280800071080017555dee1002a041a0c009e080013308003f502dd91001608002ef008cc4806005661c0116086be97000058812615ae94012a08033ad07a05880205fc818026e0801ead00db3c80a80803e650061a4806c058aac00680c7334001e7e6fc8001ed659f40012080243d0011688030284a88000409bc40000e0800a85017fa48064c3b19c01041c7684005a08005ab0036a0806408026c300091880420800b8d0036e483f208004630292f080100807efb003ed0805a080098500344480c6086b84500015080501ab1b00004080006508001a32cc02900260802d4d03f2b4800a0c8e380086714adc00460811a1f0023708038080002b0f0a008046100003d2ad104838408014bd029004803e,
  0x7781400de0802ccb0075a880142c46b0002807e540004a94ae0c00240800fd900a94c801e080112700773880ae0cce3c014e09640a100003080720800815037224805001be3c002e01a9d001320806b1100215482ee08006d936b0d0844a0233dc001e08793730000c0803208008f902a914804608000b30f16b0801404f4c8004208020770285bc800a080585b009b70802c080167500669880060800cfb02251c803651e74000300801f67002c60800a040ca400140800b2901f5f481480800b9904d6dc8050082de7500047c8046039f480038080648d000268809a01f5b4001a09574d100001080060800d01003034801e080b58d00138881f266800c003c080bd350005ec800a080394d0061c880b6afdd7c037808074b90079fc8042080282100c458801008005b321d15880aa0802c39022aec80a0080001124b544804808031c30110ac806c0800125015234803c0812e050001a48018080029302559c8006,
  0x1eba800041615b0002c081daeb0010e8800ca079c0001008016130010e0800c0800f4f004d88806201ee7400be080033d015a68826402bf80021e08010a311569c80dc42885c00e058760c00421586d800ba08025cd042bbc80700af4ac0030080684501638c8012080089b001c50801a19528c000a0800449004c08804a080055100760480361e4c580058076818005c49a54002a6080068344c6548036022a1800c408006533310808072080161b126e94822a32c2a802f80884ed70000a880900801bef02b878800c26ee60001208006f10de36c803208035b702bdf8805808013f9001608805a08001b1080051101a005000e080166f02ec88800608127a30023b48070080094f0132b480082b74ec001208009d901278882686db588007e0256d400840293ac0032080009d19f84080060320740036080010d364148803a15b3dc0020387dc40010,
  0x20c58004408005a72d0d708198080036d2ad2e080100801159050400803c06eb980006412d64000e059e60004c04d7d8016a08147a10001fc84620800ec3005450801008000979a7c70800801ff00001e08900c005208000e50f6ea0801e026034000c072a8c000c08010c902fb44803c0c774c00180943ec001e0800c5f0018f080ce080280700384480224f3470008c08003cb0183b880360800d8d067c34808808000d360045c810e11b2c0001a835cdc00c608000c54dab8080340800b5d0056888056080060d04e46c8058080254b0d4214800c080048b40770c809603dd88006608010af005b8c8258080002b08000e310e1750152103498002208034af03830483da01fd6000220801ab1142c44802608050fb018f70803401dce800680800709002ea88018083fc8003a0b5cd4006c8d597c007a0840f801c60800f530046bc802c080009d03f5248006,
  0xa583401160805cc90019c0800c08003a90174f8805408000df019600801cce3aa800c008001b102614883c64dae7c032c080044300419c804c083c8150000e480320809931000a88800612191c00ba0802c81001ec8801cb3271000140800233080032b0176c90082080a6e70037bc800e30bb58006c27c4f0001c0800047080004f7901b9004a1a6734002409fb9c0048081178b003214805a566be800280846957000258803c08000ad8d90f0803007dfd0005402089800200f72680040995f28000e193fc4001208002b36f0ba880fa03bb8c002c080051501671480282004b40072080024b1c0ff8807a0801bef01232c81200803847001b8c80b43efad40046083ac000f2081e83b00033481da0805747001a3881fed7b684002408001d333c3048064a9617c001849827c0018078504000c026994001e54ec28003c5255d0000c,
  0x802209093b64809008006a3014724800608000c116aa78809201d9d40040083a3ed000684804208acf00012081dc8d000aa480740800abd002dac804e92d27800a20800599007d54807258000027fc02ac064080cee7000948801a08022a3002eb480d205fc20001e0802353050684810c59b20c005c33a064014e1c26a800209c0f6800122193d400060a2bff70000088042553354003608013ed001b6880d2080016101577c81de08091f30040088012062e4400181ef00c00060880d85000168806e2d92cc019c4d478c015c082a3430001a483d201c0f8003e1732ac0048080738d00523c80a80800ce323305c80461a43c000620801b65001d148006080020b1460b080220920aaf00002480140800c89019274805e369f1800081617c8000c080017f01b320801c081548d000168806e0918e730000148076080b7ef000420802408027950024a8802605ff2c00d0,
  0x749cc400d208000ad01aaf0802608028df096244802208161a50001208008019930001e052a3c009c115bf40046080077976f170804291505400bc02394401363ddb38003011c9e80080377668038e080049308f004800c080033d0c90cc8036080020b03f70880300804945003738801a0800bfb5bbdc4802204d19000440801159006ce8808408707a700004081d8087dee500003081dc080d78300372880ea456164001c03d07400780812f17000264806c062a84003e080017509c5a88052024ad4007e083cedb000168808609da9c00d005226c00120800d0122e318804e0800f17036bc4800e07586001382fd650003002a910003a0800f7f04e69c80e6084e017000050802208005bf00c8f480e408005e7005c3480301c87d40044d710ec000602d1d0011808001851d5c20810a08001750a83048096080102500abe080940800529023268838a,
  0x88aebd0000788002085ceaf0000a480b2080010f19ff50818608001f310cf5c80a80804cf1000a2c80de084e113000168800253e99400060800e8f0055b8800646b9ec00060800c7325ff3080ea0800755025dd480280804d27002b4480382e6094000c080095f2b013c803a0fcb7000300482d0008608007b500803c806689bb58003608046b1049a1480340800dd500b4b48032109000004e7042c40084080024108002b3035175001e0858e0000a06e8d400200802681009c74800634d740002a080392303f23c81240e3f4c01a011711c007c049d3401321570c8014a0b5a64037a08005b300ad0080cc08020e3001318802a08933fb0000448004080055716c50c801a0e1298002809dd583000018801a0800ec30016e48078080ab01002fe480400800bf59d581c808c532da4003a188f88008a0273e4002c0198140036080009503c080802e08006070059dc80a8,
  0x24ce40054c703ec010808002ef07e0248366235f38008401a8800008063e500012080283f016904801804ed0c00100805f95018b6480500816d2900193c80e40812efb00021481780801e3d000a748242bec66000420517e40046080135d0bffd080020821c0b00008c806c5a5a5c001601e438001425bca000822ee7bc001209748800146188b0000416c188003008057890145c88086080195b22afd48196081dbbd00069080983bad4000300800aa97761e080186420b00240080024b00bef080a80801981017fe0802e080acbd00096c80240800b650cdcbc800ccc13a40060080033b00d35c802088a93c006c8d824c0010da1594009e11851000520803299018cb480060800025080006d0a9ec1400e0804645003ca4806a08004cd0926d080302c739000140891880022080008304b8dc83c603ead8025803a6c80048,
  0x1ae88002a0802135001a8c80dc19f0ec01b8029d8c00a8142cb401ae620a90001e12a7c4002a0de000001a08002770e719480120eb0e8000a0a2ffc0020080a7b9007a6c800ccf0ff4000621365000460d14b40096744d38002ac8957403147f9f9c0070080044905175c800e08039950026008030080013d06dae0804624b61c04b0b9379c0062b054f000be9de39c003e01ebd800100805ddd00c2e880200803d910015b8801e08004550a585c80340801f39000abc801a080007f0277c0800c27d7d8000c03163000e8080016107a34080240802b6f06a428803c080128f4155008044080067f00512880c408019cf0052b0842e0800185027f8c80820801b3700dd7080060874ec000208003f10ab98080160c78b40008068e4c00120802417000e608064080d1170038b880080801da508fca88118082b60d0005888006,
  0x80059900a1bc803a3935a00032082242d00008c801cc7a3c40278080f595000d0c8012030790005ecfe85c004808130cf0002348014089dd4000a0800d2112dde8807e08013bb11d99c8054233a5400860e057803122008ac033427a8cc00620802501006728801e0384f4000c08018fd06a31c802e5873e8004805f748001e08000d3016df4800803904400b8080f0f10000fc8006061260002008016e50167e08156082d19700027481dab885c000527de68c000c065d3c00146493b4001c08012370047f4800c01cfa4001e0219f00012735b04001201c6f8000242a6e4000408007d332a6e480da57f9e8003a0803c11059754808c18469c001c0802543000fcc834a29621002200922b00006080011508001b10632f5000809758c00280d1ea4005c08014cb2602b480160827cf5000c608014,
  0x810c790015b4804e08062e900028880260800355a7eb1c800c080ae8f0003f4816e08005a75c18a8832e0814263000c5483e00800329030b14803691324000223194040002cc91b800063ab13c0028080b22d000bf48026080007f07aff0802e0860655000114804e19aec8008c2d43c0001c0801843000bb8801e0803e2300d23c8054110fc400140879940036080aabf0022d0801608010850025448048080034702e2b4813812522c00260810da70020d8803408071870060f080aa086ad4028008330430000548014027d0400600800e9b03230c809a089543d0000c0801a08007cd0bbe04800a0800139080028109382900aa0800d87011e04833620ef8800060801273003f7c80169bd48000321b0814021a054558001808008c30070c88020044108003a08003d7008fdc80740800d550305748034083afeb00003c806607a4a80038124658000a08006f712722480540e22cc0014,
  0x38e7800360a816c0004080289f03819c801408003df1cca2c800ab0dc4800cc08069b5009990803c08000fb018e28820408232070000908266201274000c084e72b00031c801e08001cf013390805e080cf890006b48054080152501c2cc801401d91400a227c380006408f810500004880300991785000018801e08037c901313480201173ac0024080035b092d74800a0a0c80004a0814c2d00061480f6080002f1a0900807008049df006c6082a80858b000583377a000e0a273600004080020b024ca880020844dd700006480363297f8005a1f637c000a080016f010260803209910c00be08000a708002e303b7c1017c4a525802f2080040f013b2480de0ae2b8001206e2d40024100001fd6a4248018115854004a0658a8003008024af001ce880900808ad700035880f67efaf400b802eee400126e41380014080258d00c590800c082595b000508800a,
  0x56d13c0028080af8b00a3d481043c251c0072638b100010080274d001b308036080134f02fb8c801a0800ddb0550f080d64e25bc001e09052ff000018802408001c96f810080fc05ec080006080a8b50033e480680800edb00da24801c08015d7041c1c80b6080015d053a3881840800209061080808a08004fd07802480e0a94c0c014809f5c40102081ab1300040880cc08000590283808020080044f0047c0808283373c00ea08093950015a880500812239002d5880ba08001c10189a4805a0b05a0006c50505800160816e9b00153c802608079930078d081e60a6ab402d42246ac004802412c006e04021000400800617c896108014bc7b08007807a668000cabf040006c080132d006f58802e1fd7e40044ae062c003a0392100048250e00017a080013300cf6c8368b22f04003a080675b0022388032080016700feec8052080025f3569408044,
  0x636d480064081d197000c308048082f315000a8081528faaac00340801e2b0283bc802408313ed0009cc8006a478a0001a0dc30c001202c8e8002a2a9824021a046ec003800801f01002b408024080010703e698809a0818fd700039c802c0949b3100002c801807ed340046080029304fe30804e5295cc000cc2e4dc003208075b5000998817a06c82c00de3e7ea80016080179f001ac4803207f04800043567300024082a7f3000108804a03b65c003608098dd009fc8802808012371ff4b88002080bee5005e3c810c0802d1f002e44807ed4e6e0003c78cac801940800a610713008150080195b07bd60819e06767c0318080240b000af4801c09df2c000608008dd1b60f0802a080008b1cca64801e4c6da0004e503604001807ca340012080013908002ab01d5b10030777e10001e0199d40002081c8c1000190828e0294c40024,
  0x8006fb009c28802802f74800c008000d326392880080809bc5005c78805e08009eb006f3c80300800e8f0013ec8036080008304dbe08006080067902ea04813e08008290117a8800c044ac0000e082af2f0001c48042ac256000340801c550c63d8804e762bf40030082f17900036c807e8094c0000e2b814c004008009e300177c806e059098004281e77c0066080421f002b48803a080735b0085a4802a081577b0002d0832a0800c0b0112ec8360019764002408026b3000654801408001190100f4802a0ddcf8000620bba4000625fc4000425c0c9c000c08008710738dc80280def54018c01da8400383d2f9400120b6f4b500000880a8,
]

theorem S0 : RSFrame.seg 52065045000000 52065045997736 0x410400000151540114011154111400415410014451545105441010510445450415115551515514411555551441455455455550554555451451551555555455555551555455455555551455551455555550555551455055551511555451455551555555455551555455555511555555555551555555555555555515555455555555555555551555515551555555555555455555555555555455555551554555555555555555555555555551551555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555551555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065044991808 0x0 D0 7632 = true := by decide +kernel

theorem F : RSFrame.finOK 52065045000000 52065046000000 52065045997736 0x410400000151540114011154111400415410014451545105441010510445450415115551515514411555551441455455455550554555451451551555555455555551555455455555551455551455555550555551455055551511555451455551555555455551555455555511555555555551555555555555555515555455555555555555551555515551555555555555455555555555555455555551554555555555555555555555555551551555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555551555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555455555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065045 * 1000000 ≤ n → n < 52065046 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065045000000 52065044991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065045 <= b) (hhi : b < 52065046) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065045 52065046 RSData.cov b hb hlo hhi
