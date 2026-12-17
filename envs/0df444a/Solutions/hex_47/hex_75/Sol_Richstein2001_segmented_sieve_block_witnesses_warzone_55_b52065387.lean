-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065387
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:02:18.374866+00:00
-- url     : https://prove2.me/submissions/b0528a79-2b1b-49b1-bcad-9308362bafea

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065387. Every even n in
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
  0x8007eb2157f0803e28007c003a4d076000320531ec00300808c7b0003bc8022080033b08007db004b1900240801a93001170801e101154003c6e99040006093326700003080380800101080022d026a21000c922888001c0800ef900483080a4080314500072880060807ead01336c800c0800869003bd4802e08005112c0a48803e08007793489ec809408047b103066c80320803373000800804608399af000114800208005e7003f7080dc080166d0090d880f008003f504c518806207180c0496080635f002f88820a91ee04016408000c102146c800c0dff640028080015b08001f301d4cd001a08000470bffb08084288ea8001c0800b3f002250803208087c5000b44802201dc580062080073700805c801804b674000a0f7c80001a0249dc004e0807bef00e350800a08001df01b6b48038080096b00dbf4802208001c92b5b5880600b8b48004258b3e4000e0eba9800106784c80018080023ba536789560,
  0x354b58004203d4dc00aa0806f9b00a87084f80800599007a00803a02259c0036080003b08001750c46e1005408756a1000048805a0805449000c3c809c348534001a08003a10ae088801c0816417000de0804803723000540813d2f003a08803008026830216a8800cce0070001238691c00060800295024240807e0800607054354805a6b05b0001e080008b1bd7348012080349d001230802408045f5007e78801abec174006a08018d9008160806e080e377005a64800c0809535000524800a080565f000be8802a08001b1080036d012685004a0814bd300085080040873c970000d880062dac740020080011901f9dc8018086d2670000d4805e02f070003e0800a61001ff48070080031d02c34c80aa08002390d190081423e76840108371c4c059c080102b0082cc803c03619c0064087abab0000248008084f34f0000bc80660813ddb0002188040070308005c083f7990000a080160802f4d011f4c800c080044302040c8006,
  0x80b07d00b50c85ca080055d12d5d0809c0800133028c588030059c08006417c67000180800e4b00720080a802eef0004a01d23c00240820e4b0002bc802231767000300800e1d193650800c0804e67007cc88030361098002a1063ec001e080045501be58801a08010f301327c800c131734002e072a8000380a07500046058e9c0014030394000a74d01800240800017120c00802001b640002801dc10001eb7bb440024499eb4002a03847800e60c25c4034608001a33254408032080adf3003a9c804608007273def9080c059d030000808089ef0001c0827a19737c001a080f8590000f88042080043f03bd7c803a080005308001af2cd1e1003e08a37c500007c804c0867dc900003c800e08026c9004a90801c04e198000208000e50216f48046080007f467f888042080067900a1f4804a0800e3b58aad0803c32d1a8001e04ccf4000a,
  0x80110527b1f88046956a54001a0800067998ee88138818f0802a60800d010a7b7c81bc08032b300b354823a7fc5a0002a08000bf14f56c80280778a400428aadb8000e04457c000408045af00e9f48050081e64d00011c800a08000c501ff20802a04725c000c08055070007d480b40804f25000b4c80080282bc001c080043f00669c802a0825fbd0002d0801431a948005e01c56c001e080949f000bd0808097c37001ae082afd100033c8038086ddab000034807c0822e85001104826408015170884ac82e228c1400020080169f007c0080360856f1b00003480100805c4d0005ac802408090c1006aa4802c0de49400240803bff0037b4800a08048a10007f8808a057f24002408017f31218b4807803123c000e0564b0004008006a1003870801a66fd940072186908004846baa800a825d798000c080103903838081000802fc3007f80808601b3bc00a8,
  0x80098900b5e0803203230c008a27a2f800a6080112701e00c81e802a67c0082aadfd80096137d840056705d30039408188050010f8807806bbf8007208011ef007d34801a080015b0716c080ae0e651c004c0804d0f00180c8044211d14003a08007ed2f67f0800208004bd007d7480280802f5700eb5c803e080011939488080100646e0006c05f838000e02c2c4007e080008905c8d08130774d5001500800fbb1a481082ac088de6b000048802602425c0052041598000801f928005a08019cf1520848424067aac003c01a61c000e05753800400827b51000cd8802c080094d08df10801c08000430800239273559004a375fa400180807a9f00055c80060800493044078803c08164030010f08006072484008a080138b0090d0803cafa5b80010080178d03dd28803c08060df009c0080265ea02c000a122520001e091254006e,
  0x1aa6240014082a05f00050c80060803be10280c080060801b5900b54c804c080004fad67cc803c08001eb0800241044a8500204e47d400e80800b0358f1dc83ce43e268004c08001e700ebe0801a78ce2c0016080004f117000803e026b84006c08058bd00356c805208017cb037f3880560807c37000e24802a154648002e0801fe7002334805c45419c001cadb5840006080728f0007b0802c2bc8280010081c5a30003a8802410000177d95b0802008058df000350808808193ff0002a08050080346d003d008316080786d0008c480ea080a715000300829a0317640192080775f018588803c0d06b0001808000df45180080366124ec00928051f0001247d314007808dc03300007c80100803b8902550c806e1212a0006003d9600010080047f018d808026080bea9002204808808015f70018cc801208000c5080078b012601004408de78002a0d5784008a08009251f0090805a080020903cd0c80be,
  0x80045d31f9f8803203844c003c08aea1900007c804e3973d0001c0800b5d214338805c0801ec504d3008018287870017208006110091ec803608389c500018080920802507003e8480060800515dbc6d0803a082ba8f00018c80568a6b30006008002238bd8f080281834e00026080120d03b5dc80c4b79804010a55755800cc080038f0151a0830002cc60006c3873b80046080013702fae4801e0e010000484c37100002d1e1cc000a09de48014401b3300050082b4b9000a1083060bc48c0064360b9400064b027000cc1661e80030080d013002c88800e5f3b340004080591701f32c801e08000fb072528805c4485400022d58b14001ea5e940000e08023c9000814800408022b70053f4806c080fc430012fc8086085d2590000388088c3dbd800260b4e8400520802197001428818e0804223002c8c801608002653a3d1082be,
  0x8002cf83d4d0801c0800305008e3880846896d0008a0800071080035b07ddb50092081c40f00062880a20a5424006ccb92cc02fe080dea1007980801208060230042848020c0240400c6080076d753e50802a089c0cd00007c818a0849961000048807202834401ca171dd00052c2e4640020080511700113c80460c30c0007e080155f005ab480025759c0004e08013271302a480ae34a45800180800035622df88004080071fbaea9080385324e00004c2d018001249bb64000c0813f0d0023ac800808004a303337480d60800223023a6080148056280120206f78001c41dc00006608002dd05e5b480207bcfbc00880800a7b003cb481b83a14d40172080044f10761083d20800191106bb480061b5ca0002c080358f00095880960316040088082684b00009c801210c87800426cf57c00900800d0f00a7048044080079f0040c48082132b580048,
  0x13009c0264080149f0275e480664b7c5800423376c40054084622f0004b4800a08021e5004ed8807e08f267b00003c8026083911f000430805e0800509007e24801256de7000120a78bc00060800e8703cc6080e40802a9d040ea88024080095f2e9e9080ae446f1c00240800de5001164801416bfdc00061ad05800040837957000270802401b108000608008db001d4c804408012b51f08ac80880805e85000bac80900226440056080048100bac8801c087bb270000c0801a0800ab512cbbc8096080828500026080e80c189005cc06af78001e3acad4001c100002b3b042480e6019f58001c080079d403f808008080147501859080284769a0002c0807075000db8800a08063c1000d8c800c01a10c008c08004c168cee48012080125f0063e0803a9d66ec001408011050019dc806408039230004ec809ebb0240006a08003296c6594801a329998003020a4a80024,
  0x801b91000c2c80780802e3f00e8dc80120359a8002a0816009001bc48070080015108001b101056d0116080065b08007b5003bf9000a08018d700801c80080d0a0c00ca0800eef5440b0803809afca100002080f60801541001b4c800a080005906ee2080080800cc706c7108064080876b0029e88024039600021c10000e94e7728807214fb5c003c6def3c0044080257300b5f4805e0802bfd022e78805a144d7403021c47d002a40801e01000f78800e080010d0169c4804c16d3ac00021ae45000520801a1107d8a480260801613000b80807e13d28400480800043080063d08e5bd000c2be53c005855dcdc000e080026901a1b0808a18163c00c0080cad9006dcc80041bd14c003c08008bd00c81c80a28ac07800a208cc82f000024806c08004271230cc800c08005cb0b86d4806c080027705f06480200800119043f848012069d4800940800d011bd0e0809c0800607ac2bb8824803afa800ea080082341926c815c,
  0x8000b309a52480500801fe701453c821a03f5d0004aa2757c004e08003d7019280802208001750742148030093c01f00000c803c08112e500138c80240a0be4000ea9e100001608009230296c480080e42a40046ca30380014080220f001df080282796c000426ae7a400360802231000db080800ebe100262053ebc0246712980000c242f28002c01c15000360800d872331ac80785040f400240374140004081c763000324801e01f78800240800a1f093d20801a02c0cc001e08009d9006970801205e4a4000a080006703e628803c080017500e940808c080005308003010999b900a808215c90003e8801699ec0400243f32f4002a080003d07daf08186080187f0182f482580800a637361948008a49b34002408000c1021a248312501568001c08017d509f960801a082f86300005c80880833d490001a480fc0800a670c837c8006073788000e,
  0x8012af00160481fe0800301334cc080ea08010fd0015d48016693840003c1179480002080092500245c80489dd534001c3d0a4c00ba55909800060812599000174801e0278400074022f88004e87bfe40090090c7400b2080243d00223880728b103400560760e8012c082825f000eb084ea09ba6c00de0800653005640803c0fe71800200800347146e58801c0800611172f50802c0c23480022082bef5000a5c80141706440018080091d04d26c80de08008e90757a0805a097a140022099f180036080033d004c74802a08016692af228803c082e95b0007508008080366100c460809c080b165001bc8805e52b8c400e63015a000100800bdd1f2a80803e84b8f4001e080feb300075880360803853045884802408016330055648054428384003685f300003c06bd58041a03aedc00180802e7f0038d4805804932c0078,
  0x804c010003748004080008b0aa46c800c080421f03a6ec800e096de750000108040397110005a09a2e400140858ca3000044804c08427c900033c801e08001c13345c08060025f80001e08022630aadfc800c2ed1fc00660991200036080a3fd0014f480480800047080004fa2b5d500fe01f89800a6027e3401340833c3d00016c800608000c708001191ce7e901c06df63800260802a5f011c9c83e20268c80050080215f002d88801e08007cd00219480760896a9f0000308006080ed55003aec803c08010b106c984807e359e5000180800eb1001f20803e08040b7002bfc802a1b0410002452ca4800780806f8f0004b8804202251c000a080683900030080380801e0b047d10807608005934fbe64806e0803055004a48810008002930481c8823608001e708009f700800d00360800f4f0024d0801e4de36c003a08000b3017f4080300800af303e76080260297bc002a080b3f9002e40807208012710368cc8166d2a650016a,
  0x91b9c0066081686d000f7881102024a800a808037f7065ba88016032a0c00424e1f08004a08021c700248c803a080069d02b2f0871c08249d30000c8802a01a1a40060080e0f900023c801608000ef01f428802616651c002e081c41500045080360d2d8c003611b4b800263e87bc0040703aac001e0802f29001d7080500576d0004203ceec003a080c1450040f880600a16e800060e18ac006806e02400580800223008394805660000028f4d34c00a080148d0031d4800208709b70001188036081a95d0000948004083b2330002ac801a06724000420801e07002bac820a054ff801565eebcc0004037944001806aa1c0024080d03300135c80c2080029300fe48800c031a20006a0804553001734803208044db048a58821c08dd1000ea27ce54002808000e32aab9c801208039dd00082880060f177c001e44b9e0001a,
  0x80039703a9a0806408031730004f8801a0849631000094800608006fb002068802e08020690049d4806266b128000604acb4007649be40007e0616bc001e4c9ea8004a0800fa1292edc806008002330d0e8c800c0801db70565f480fa0800083025b488008250f48002e08002e7a0580480bc2ced5c00100d5ccc003208049e10367c0802e02b3d400560821d3f00089880163a172400200e717c007c4b73bc001e024f78003c081d13d00066080b0080040f3a904084a408514801f6080d57700141c81ee07b590001009236d3000030804248d1f4000e09b1d0000405ef080002080018514de44801c0e05d4003806fcc400306b0f0c007e64e9a0005e5b6b240032080022d0365c0803a0e9cdc00020f04a8008808018d9004e18800c0c1020002a08008bf6b36dc80060809535000840800608000e508880c8018,
  0x8018c7002b3c83fa0801f0107b0008024028c98002c040de00010382bc0000ecabb6c003a449c100018080007f08004eb06ac81000608074dd00030c80180800d1f002a5480060800d010246a8806208039af03c214802208002650800305007dd100440801c8b02af58807008023c5011a7880140800b9b002960800c080050300e578805818d938004208004cd281c048068152dec002a022bb000300a4186500001081b02520d0032e0802e930190ec82fa0804b0d00186080bc01f4f80004080091dce51a08012080050300378c806e084cff10000a080700806d3f0200408044022cb8001e08f01eb000014800c02879c000a320310001ece41d4003e08024cd0a9eb88024080435702a710801e885cac003402b5cc00120800409022a88803eb791e4002408083a700028480600a3b8c00280ba33c0014465f2c001e0b47700064080410b015eb886c20dc9340012,
  0x8013d90a0450801c2d73c801942240f0001808fc94700002080a0080122b04e5a0800e18cf94004c02657400020330b800288b7658000c01cc80004e08000fb2ac114805a0800acf5defd0807a0800d01001904802a0800cb30086a88010178ba8006c08297170005d0802c0332d8009c08001c904796080ac2e9a2802ee08002bd00594c81b6080236b012540800e08041ef000784801e080309106872880a8080adff000488811208004630252548302080177707043080300800199080029506a7f1000c080745d00bb2880129f05a400820aa250000827de40000a08009d92e4064801206f4f800180c96d8003c717ba000440e567800120b0884008208027af003270805c1ffb58004684b3f400501d8544015601e1600120304760003a35e8cc00aa080037762b38880220812289000714804208000e501eb1080200801693007990828e,
  0x16f15c003a175ec0006808000f147cd10803a08e6d40096082e0a30000f0804a080cca70014748006019cd00018050a80001c15b59800960800167021a2c804e0800287a5f780871408e12c50000488200068f7800cc08000490e78c080040846a80006039054000e08af62d0000b0801e08768c001208036b90007d08028080002f051360800206e98c004e08017bf02abc0805e08120d300267c8060080609d01d22c801408003c70edd3c8004080534b000984806208414e9000070802e08083ff00051c803e17abd801a8c56a78001a5bdd1c003a6ace0000b401d958002a081a245000474806e0804cfd00570882b02bbeb80330080015b0395b880360801aab00246c801a080136d0053d88082080006d065cf480320f16a0001848991000040619c800d408004fd4cd6c08010c001200066080704f010cec8002c649f000240801b91052828800c,
  0x800515066a74800808069890081ec808e080005343117882cc04973001ea100004f1c800c80863c431000160800b93020de4803009cc9eb00000c8026055b6800580800e2702a52880b0080012500cf8881300801327000dc8802c08036f700c1f080e80324c00176082a2890008e4805204bff0002a973134001a023c4800540805c1d007c0080520ba114003808008f52018cc8076080b82b004e0080200808293000640803abf1ec400609598ec004e6c80d001b08bb7b0036208be5c0046080002b921e40807a080b2150007cc80240f047c00060ddae8004e080010102c0bc8148687dec001e05bb30015e080ab9d008d04804851e164001c080bb6100396c800e08011a72cd790801891b4c0000a0816b4100057c801a080008908005d501de290054073450009ccda3f8001c080095f1a83e0803e080246b02cc8c80060801d8708d6088052080068500a05c8080,
  0x800b1b01987c80120823f0000608006fb07c30c80820803f59000720806801e2b0000627f4f400d216e9e0004689ce440072440fd0006008019930f82b0801808a240002608005950d451c8034203c7c002a080a5d90014b880a81d57e800c80800a63003d8880100592c800066e787c001a08001f33a6c1880d008000c1030858801e08028bb04c47c80320801c4b1d52e880240801237378f50814a2372e4030609707d300001083b20a48de500000c804e1fa91000260801ca30026d4802208008f52703c080149b17d8002e0c3a8c000801f3dc0138ab19f4000a0204180068c96bc80028080049303de488036023964003208011c5024f888016080009708000fb1279ed0066080083f002dc080064aedac00185d2a84001a14bcd000186182e0002808a4b000aa08001cd1582b4802a08033c10006c880dc080227f016ef0804e,
  0xbdea8004ca987b000540963a8004e080006d08000c107866d007e08065c50003f08036080296f003c9c80060800b6f0032b8801a5625ec008a053f9000062aba8c00960609b800660451dc004008016d9000a2c80ba080022d40fe488002831c7c024608000892bbe088004080159701e420852e080025f209a848006022d58007808003f5728c88801409e2a000340800d131e58f8801a0801dd700a77480604e3254001c08a7fc900008480740800425080050900574d00049048240014c26f0c004e241eb800f4080125316eff080320807f4b0024bc806c080281f001f4c801223eb5000040291480074bdb6e0005808007ed0d4430803eac2b8c007639ec2800c808124cf00012882ca04160c008202c8e0003008001371ea140800208138730011548276080015d145a90825608001df08003b9036a7500180803d91008ff4802412bfc4001808233ab000ad48014,
  0x53abc00720927a00028080016101d43080080db880007808013c3340670821a0800a9f05ea94825404fc1c03340838a91000054801807686c0032108ec800a00804879003ca8802010d2180072083b09f0000d4800448a44c001805b77c0012be093800362e21440026080051b0923c08084080050bbbdf9880120805a8500a214801c404e44003e08003a10291e08010080007f044dc0801a01a1d40072040f18000c3f1790000a08c334000208808a3000038808202b194014c08007f76fd99c81140800a573d2ee480d20836de10000508054080014b0800251092ae900c60801807090f44853a053098001c080472f0100b0801408a6a0f00008880040cc7800048080031300d5308054080648d000a38807e069f24002478b07c000c0800c5b106dc4801205fc5800120800ad901ef848018080c349005e2c806e0803653000c6880127667540036,
  0x80016f00f688802e56639400483a68e4005c5b89ec008408434c0012080101f0e6b48813e08005e710903c801c0838da70002c480600809eb30002dc80067b53b80002080997d0068a4801c0807b55000c6c804e080ef45002400808408005570597188078541b18036e2b42ac0138059984001c2bea14006608007790170e8802008008a500eea8808e0800e0900b6ac803c5fcfc40024080c5db001554803e080017f017620800c080024100887880180801709003d78800c0247c000280804d33005eb0817a68a9cc001ed0794000209f9700001e08011a700571c82b00801a11002ed48318cd1f7c01560811ca70016c8800608210b5000aec80780c61d400d8080134912b8a4800608965cf0000f0808c0801549001a18802a14a2cc0024081647100038c800c0803ab70208b480180d958c003c02a9c4003abf8608001e0807883000e1c802008133730003dc8054,
  0x841f3300010880d838e54803f808022f700e128800aa9338c00261d32b8001808005d50029f8802a02f6540030481e5c000a1b7320003845e71000700800119080040f013471002a0800a990fec4c80a803744c00a808034f1023e8c82b40346fc005e1135f800240818b59000a5080080f2ce0000c4a3dc80012080f6530001848006aa6378015c08008ad004720804c10cfc802460801327216b64802cbb7fbc004e1152c8004c0822a93000810802409467ef00001880922f4694002a08059db00fa908064080080f01a4a8802008007eb3e2868805e080574d007fa4800c2ebc24003208004550bb210806c45aaa805b00846639000048800e0801ddb049b14800c06c1c4000c19a87c0030080025109a18c8052081692d001f08809c0800329080039700c331001a08093a70003f48028476d6c002cab56840004100002956da4480060800959001980802c,
  0x2caf58000c278300000c9f156800240dada000c00dc82000d00f3780000608638ef000024801a08457d9000140801c0801159001908800e080032900fc7c803026807c00581b009c000c23e3bc004408319e100025c804008118cf000174807a043e88005a01e6c400c4096dd401584db42400540c0c4404aa03c6a0011a09f07c002e080dde9003750804a1b2e540076635df0003c0957d17000018805a111c6c00c608c8197000078800c080005904a400804808017ff002eb080180801e01005940800c080045d08004c10050290008097e68002201f4f40044080052902cd1c801c08030a9004b9c802c0ac48400580800029292854806608080ab001140803008000df053ca0803008002e34dda808078080a5a9001470806818d3c0003acb288400080800a3d00b49481140a738400ee08a3d800da0800f252d8aac8076,
  0x3c72900024438918001a0800f9541a76c80520800823002730803c080040f003a3884940e2670001008021e5018c90805a08019cf05de9480207c245400460c9e100050080030501f19080be08007452cc01c8030ac64940252061290002c080a46900c688800a080399500078c802001c124001c14b614003247df28003c08016e10015d080460801ad700345c801a080006508000e54ac0b100049ff7980024080a3a9005700805401ce1800067ee274005008001b1080048100a4d500122821880006080033b0222ac8018031cdc0012822968002a07a32c003c08125b900028480a008accd900002481c8083f2db000054800e5f8370000c080148d117568804c080d825003840803e080097109b224801277f42000f4072a9800620800a49d7c0a481cc2534ac02060817143001db080b208028d50027b480602e67dc000608008410992a0800e046a0c0036,
  0x80340f00af58802e080025100dd7c804a08013071cd6c883b20804333011634837a0e2c70001c080074f968bc8800c08000532437e08026341914000424a1c4000808001eb0908e48036a4bdf0002e08077590008348002080016f207d9080d00800d3d864cf0800c08006178817488020080244d04074880363daecc002201fb78012c080049d0032d0801e0861fa90000fc801a080467b004fc080361b8114000a079ec000440389c8002a04456400f049962400660801279003f88806a080110b48b46c8072080de97000c0080780800779216c30818e0e647c00d808061390006c4829e08001cd0266b88002035cb400940800833002d8480142e9484002a0831bfd0003208040080285b02cfa0809e4383ec000a03a770004e3c21fc012220f3f0012c08012af004a38807008157670002b880380805419000788801019f4b800680803095000b08805a26c284000a,
  0x4b03000d20800aab00489c80560800161139a2081da03b474034c0abd61500000c803c0531fc000c10e6cc003e457ee8000ac8c19c00a80814b8700111c803208000e98b024080120800da307471c80220800959008f588030362b080072080e01d000b94805608000b508003b90311c9001808018b3014f0880a6080003b22c464802c08041cb00310c833a08000b30373208048024750001a0800923ac486c8112080351d00f82880240800d55015870802c080052f08007f700380902ee09ef14006031af140048b0893400660800d8d0398e080061793d4001681661800a235e9bc003043362c003e3659f8002e74d24c001e41bcb000980802263038e0080220804e4f000b6480d208b368000601a3c400e481012c013208007bb001ce08068080006511aeb080060970640046567378003c080092b042600804e5333dc000808004d502e4b480ae,
  0x29775c007e073d70031e080ca69003c6c81ce08009891019b88026023284005a0801237203f188042080146f006d6c801c1c16c4002454431400146de4f4002a244e880036080715f00047c801008004b1007a1c804a08001610100a8801c0800095159fc0806c080128f0c56e8800c03f3f0004808019c70311408044019718004804a61800124c7af400580800db7004a4c818e08040b70026d884020c2b6c30000048006101be80354080003b475300804c0800161080025f00acc9001806b8f80024080d4890001b080b6b319ec001c0801a350188f480c80740b40016081eab500195080360802f5700cffc80360807d9f0005e8800cdc1d60000208000bf0a775c802a55c5e8002e080be8d006edc800ece49700028080023b00a38080125d207c002a0800e710eb3f880060800c0701b7ec802008005932f0b04802aa42048000a08094a50087fc805408016690087cc807e,
  0x3b790003608008e94e0384801e08025cf00da88801e14a2ac00fe0800f4d0485f0809c051008012a16671c002a08021c10008d08032080254f005fbc805467636406ee0ea918000c080025f064ef0805a2e6e0c000e1c3e80000a08c4b4003c0800ae505ad2c800c0812ff50008ac802001f094000a09e6b2300001880200801e010147388040d13bc8003808004fd07416880100802ccf000f7880720987c6f00000c8018056c4c005a08040bd00baf080061c118400360645180002080038b00b57c803c08022b7000c4480b4033d9c006408021b30f558c8012080010db2b468803e818864000c3c5c8c000a0800b7b082080801208005b31411448080080049d0090dc801e1cdba000180800dd30ef59080c608032a7001f0482b636e7480014d44230000408000d307e858805608006fd03baa48030083680f0000748016085ecb100027080cc8606e80006,
  0x8020ff019d8880266eb43c000a08004bd1732988036080e5a300242480303e0f040120182cac019e071a60038a08007eb0084e48002bfad480012296ef4008a62d290006003c4f000580800185015060818c054eb800aa08634130002248010080269b00f66c804408002770432bc8010080016700eb44804adbbf1800280800a3119d898806e08023c504043c80960800d4f001a00801c08007b500ddb88086080485b00097c8010080123127f4d4806c08034570154a480380238cc007e080beb70016588070aed038002a127cec00b00e95fc01029290c004e6080d513002e6c801c08087f700792c8048080135d005ff480140c61003000004804c08966400aa08001eb014518800c08001fd016d0080220ed474001e0800773002b80809630f9fc009c08122d500099c80fc23018400320b2dc00024026348001608009ad441a7480120803aa9000648800c,
  0x7d290000a08002e701fa64800c0800e21008e5c80260800d8517985880b460da500016080099b00219c80ec080259f0011bc800c3423c400fc080d17d002a4c80b27f42f80024626a3000c20848e9b0002d480b2080022d4df7d8859608004c70c978482b0032364001808006fd017c4c8042088904d000048802008000c7050528802a0808c5d002f5c801008006b9038664801a08d8800064021fa80056066224000c8a62fc00169e0808002c0b53d0007c08001eb007ae88002080da71003d3c801c09b2a9d00000c8008080015d080023b029d7500045c631c0024037bcc004414f5cc00a608b5ab10000a88054300000397eb2080ce15c85c019e080dcd500468881aa0809991000a54803a0267c0002408052930007c880380891f0100006880a60ff7bc0002028c28002808001f700ba78801a08cbaef0000348010026514003007dde4005a08017b9255f00803c,
  0x405ba800060e9794001608099bf0028508032080015101aeb480300803b2d008594801816330400060957fc3000010800c028118001e0c682c010811bde400b20800fd301e10881926743f403ba08695a100009080025974640066080328d06bf20800c08030ef006c5880240800515830e0080125184a400187c11ac002e08001c1080028102fd31003e20937400180818c7d00013c806a0d101000624b4d2c00788fabe4000c080fb4d000e2480041e513c0032084d899000038801c08005f32c29e0800208010870078d4802e02fd000044080055d0a5ea8802a0391ac004827bd04007808392b7000364804808f4b7700004480101ecf6c00360800d1f00475880084c0b28002e02ab7c0002904e08000c08002e3014900801213568c00540efb0c000a08005bf61f4a08056020d6400660801cb50347188030633d78000c,
  0x8020ff007aa480340802267005dfc80ae08017e9001140801404b688002803ebf800b4080069d008b2080501744c004b608007f7006b4481b60b0678002e0806421003fb48090082aec30001d4808c080cb09000274801608116c3001ab880024a3b9c001c08000890e211c80120807ba101909880020845d1f000334801c01f2240032a39b08011822bd0800180800d3d00ebf8804e0e2a7c00a209c98e90000188078080317f002718800802b4a8009408041cb000540809208009ad4dd1c4807624b3100032080a8050053b480ee0813091002c1080da4aa61c017e08001a5b39340817414c208015c0800829004560800806c1d0005e057f54001a063aa0007837711000a201fd24002a08adb370000388060080187f0342988070080ffc7000ac8800208000c708001cf0146b5004608006790327d880300edeb801380801039007de882940228f0001226a87c0002,
  0x80015b00bb7480020800655005ab080280803a270236a08006453c9c008a080026b1a10c080540800851260f58800c080a6bb00330080720804d8303d56c803808011c302c824805e1a3af0000208002e3009a4c80460813a570001e0803c0803e8700133880320228440022080025741724080120d1064002a0352080074085fee10000a0828806fdd0025808001372727a08028080070913c350802c080a3490096e8807e08089510002cc809aadf6b8001e07a934001e0844b0000c5c2e180014080c18b000670801c63532800060802d89000e04801a3731c80010083575b000168803c08000e908005c90223810002080120d0022548084114ed400300806887000614803a080146b0014a080181829d00012080006d08003c702ea4d000c080230906986480262ee598001c028d70000e1fc79c00460f77b80054084c4c5000060801e029b14002a080030513a970801e0b1fe40008,
  0x800a8502a900801a0800f6b0012448048487b8c001608001b708002d700a89100140ca868001208fad630000148052080881f000360800211e3cc00240802bfd0134fc802a08007eb179c8080a8082367d000230803a0800be9019b9c80d408032b700268482e656ab880264080076d001f8082d60807b4f00111c80b40800ae51d400c8048081069f00023480140800f0b00124c80064a6f9800180802543000b38800c03fce000240800abdcbbc1880525729dc006c080395b00a794804a040a18001e0bea54001c8ed274001e087a73b0000a88014080055d0a97508082081804900009c8002d9af480030080069d0204c880880816f7f0001f8804a08003f501f244809c08a805f000034801608000470800097049d4100140819f030001b880aca58dc0032c0805b2b017a0883d8080d1b1006cb88060101488005ac1a42c00d02bec54000803b45c003a0b412000140820047001408800a113c4c0018,
  0x6ed68001208004cd03665c801c080f281001dc4802a08005118ab92880080823fc50005c880f408007db001e60800e01c1d4004208001f33a514080c40265980260080446f00177881e616fc1c00464cdd60006c08008832fa348802a080202d05e89c808a08001150355e080fc210b2800240806e150005a08014080002f080016f49c07900040808b0006208b51e300001c80060bc62000042643480014080033b00a030804609aa74900000c802a0662700024080ad3f0007f880aa080016700a604804808017d51df03c80100728c4003c08018d117d9548024573fcc00120d7e200078080016100e730803808003a908003e5012801003c0800e3502fc0880e8080132d075468805c0ae500056208001c901f5548170079894018a14f47800240800fb500840080240633d80032c15c5c00040800c110029dc80ce0800cc7060af0801008000b51a46908002756e84003a0804c2d004218800c,
  0x8044ad00ac9c800a0800335012360808aa831a40134098d89d000014822e0808851000878802a080317f06ab44800a08254290001e080b4a03098008c085a5590000a081bc080036d00765882740801b55000d808038030af000160801f97004fec800e63ed580006082231900015480a2080b9e7001348801619652400e0022fac00720801a6b008e28801608001af0464648006ab9e10006c488a180048081f6eb0009d88030b12b08004a08432530002b48046a4e57800020801c8d0126f4801001b2c4008c08011d100de94800a8ea14800da08012fd016dd48034080001d08000c10cbf35003c091c0db00003c804808066310017dc801a031ae00174080037702a3c8804e08001d3262f8481965a6cf0004408034bb0059188084087e5d5000020812a080038f00a854804208007c3002a18810e0819fab00078c80687ef32c01ea021d9800bc0800c1130fe308112080568f00b754800629f9a0002c,
  0x71702c001c08724c001208003d11e0870801e08011f52cf6dc804e080036d0099a880565575840010080dd8900378c80180e40e400f0080de4f0004448114032ab400aa2892e0004e08076c300a78480ba081106b0030b080041f930800ae08004b100f2dc801a0a3ce9d0000088018080059f0794f8809614d5a40042080023904ea8880160a8e1c000e0803167007070803a0803a63004e9c812011a6fc006c079ee40276271218049e080227300b43c808a34a358002008017e90070a8800c0801ec5000fd08016039b7c000e0370880024083d8230000e08012080893900092c800c0214ac0018107224006408000355dedfc801a08e1f8001e080244300affc802210de380036080073700444c806c0800b230411cc80e610fbf80012892cfc00780800b51002764801608418e50001688066c54e34001a6ce2a800600800f4d001aa8805a,
  0x81b518008a01cccc0034b1bed4009208004eb9a13988108084c20d000268803ab1e2a40020117c9400d80800313019c1c805240de20000808025e1003a7081e401dd7800aa0829ff50000c4809004b4f4000ab9b800004a08845770000348006080152b006aa080160685ec001e08a3da5000078803009ebacb000018805608009892cca1c80220800cb9034f6883fc08008c32934f0813a08006a32a5b6c804c080146b00527480420a6260000e08b05a5000034803c35c40400a60812cd9000540802608033fd00505c80beb0a94800141748b0001c0800419080047f00d8190002514e94003a03d8600048080125f0014d081a0021af00070080004f069c3080fe072f5c00060809e3300e76880a804b0e800181e5278001c08022e101a310808a21da1c026608f9d1900001082c408027e30b6b4880181ac338002e08045af0009248012368ce80056,
  0x80281f005d3480400800269773a848090080094d06870c805a22342800060800bb9027ef480b408053950023c480140806997002d4c80dc02bcec009c083c73100003c8018081316f0034d480c60807e470009c080200815a5b001700804008002410607808018080069d00aa10803c18310800300800101467148800e7eeaf40046080147123f670814ac0470401986fc75c037208009430032e8803c054090006e08016d900e714801c080015d051a8c8240092a89b000024816808003df0041ac800e0803e650024d08010bbd070000208129470002e4802a0800dfd0013b8804203c5a400600823e43000fa4801c08000ad1788b4801a7dcdf80016084fcd900003c80080812dbb001714800c08000bf03b09c802a01e3a000d20800f170299e48016095c93d0000308120080033d008f108026080578900139c83a008007792f3fac800e0800d3f00582880063866740006080327708f0b0801e0800e4b0037ac800a08002f90315c08014,
  0x132594004208135530014d080d20800a3d96d6d4814a08006490240d8800c0952e000320801a4d06520c800a080030501e528800e13e81400600883fa100008c80d001b474015808021dd00be4c815a0801391049488805611d12400100802f6f000b0480260816bd300067080a60800fa742e724801a084168900005080a0080017503dd1083a4128408000608001cf02c39c807c080006109c954802409f65400180801357000e0480380800dab009e248016080000d08001f31839910014100003bd401e880161412c4001a0800617002d08803c080c91f000130803c08008712bdcc8806a080078d00270c80500b466400cc0dd96c028e0833877000070826e060d44001aa9a1a0000c100001d827c78800a08001c1034944800c02e08c002c03bf0c004608001850189a8801e080013701563c805024bf24002a081424b0020a8800408001b70ddd00803c08183770010c88008318c68000c03f8600042,
  0x7131c0024080146f00411c802422d40c0092080e879001888801c0802975001c5080380800481009da080cc080f82700231880be70716c0146080038f05cec083640db888001eb5d904004e080064707d820800c58ce18002408001d3086640800e08005930057a4803c080078d024e748048c411bc004e0583000024656d6800a61e88d4000804bdb400125f76e800780800fa10bfab88054080030194df6080300800c2f0c43408034048d68000616b354002a08004d504231880e40802e850019508008080aa590030e0814a18aa3c02aa582528006c083078500006081d608008bf01568c822c86b8e4005002075c00222567b8003c080010709a08080ae0802bf30043a4800c080017b08001cf0b076d003c0818f6d0000fc8006080025192fce88012095fe1500000c802c03478c0076409b60002c089ffb90000e8802440df80005408021d70031a880b2,
  0x8001cd054e7081e008003b90069f0800c08007d30180a88080d8aa680018080a2f7000508801008412af000078802019ebd8008a022204000c08048cd00407c800c0ea7ac0046080026508002b3010879008c84d520003c22c7a8000608045310075bc801e50faa000780800f25009830800a080092b2c289c800207fd3800280c2fe8009e080618b020e54805a0800e4b125728814808006233f1518800608086ef0042e480063077d0003c08003e5218ec880260805fd5003f7c80a64bde6000e42c83680062080102100481c802a9be640002808366670001b0806663492c036c080019906606c813a8075080028080006102869880920800119a8316c801208106610001c080ea312b24010e3fd970001220c7a4001608007bb0696008030080230901572080de5c6004000805fe2401480803bc3042864806e1c01f800520801bd10251348030221e440054,
  0x2589fc000e082156f000868800a0950fbb00000c80622e43c000b2080a207000b6480604d8c8c00e60805a850006108028236100001a080743f004b14800c080044f005224800a0800cb300ff608074075898018a9fafbc001208007ed006180800808000ef1c0690803638410c004608084a900544880b44e6db000080800a8b26fc00805e08006d900357c806e080e22d000c28807e080ed3d001144857608207ef0000808004080017f00d7e8800c0801feb03fc6080080fb33000a6080891100108c801e1451e80006080024b008f1c8030020b140078070b3c00142385bc008a080031d00efb0801808017b30ad6008012023aec0058080021d00891c806208015cd1ac7b8800c24bb700028080000b177000803c057dc80108cbe2480068a5fce800c41a9520001e0558cc017a085364100003080c6ab80c4013e2b3b18009c086965b0000908240,
  0xd793800583a7b0800380800043167338803a08032cb00090c811a090b86f000030826a120d44020a08006bb103d88802608002950090bc80128b661800701b0ca80020082abff0003b8802204e8ac005c080085d03370c8048081088b001b64800a25fab8001250f6f4002a0831931000180800808044ab010e508004084467b0000a8806804e0580054080b2fd000e5081c8080018d00e0e080fc08008dd0088b8801e4a51b401ba13138800840806d5d01edb0805602e07c001c08b70cd000024801a08034af000628803c05f9e0004c049ea801fe08aed0100003c80b6117860001008067c100060080840b73180078089d889000078804a08008e9017b8480ba0800067380e0080de0800a673881e4816097ecfc006e4e6c58003a080006545e4fc80560d48d800345c8e60031408494c90000f88028080139300d008816e08c7e8300002480740a66940058,
  0x644dc020402160c00600832acb00030c80200800e3501aaac800a035508000254de4c002e080ea7100214880120800b890019a4806e28358800462f9bec0002080025f02ca8881d44e127001380801bc50019a0800c091ea5300003880128e42ac00dc027114006c680acc003c03990c013a27263800a005e51801280801d41001688811a09f5c4f00001481449a259c004003fc54006035319c003009738c001a08002cf01319880040801df5141300802408055ed00cfd880240670b0002408002c50a3098802a08006c51408ec816e080491f00361880a40844c9300047080303c23f0001e034b5c01d4174f7400162aa44000e60925f4001c07d8ec0302025f480004080143b03c7b0800808000a3c504e0808208008ef0077c4802a7796b8005a8b5c3c001a0286600042080b15b0067248042,
  0x23f940042080042709dd408068033710007e388ec40004021a14006603f2a0006208022db0146ec80044ea2540008080023937120c803a197730000201c084004008004b1003f9c8012080146f0841c8809e0829dcd00006480360af6000064080b45b005088825808004090ee2a88074039760009a0808d29000fe480da0800e21004be881fc0803d2100f3c08078080042d070530805402c2980014151700009408019ab0035b880565947c4003605c5c0004e080899b0056cc806c430dbc002a14e498000a080046300a53c810208002930145e080840800167011148802a036384004e046de8000e08020b1005314804e080010d0639508178081320b0000c080c0080069d04ca40813a058234013cb88774018e0801aa70026c8802e0800dd50b3b2c806e990080007228693400c407b6cc0008080b7d100615480300801e1300418c80d0,
  0x8024b5088814804c085b62d0000b481b208009eb00bd508082080403f02c4b4832a02b6c8024e4a686400ee08017ff007ec0800808061f1003f708030080027701f8d0805e0767040038c54a9400640800e1d001b84805a01eee800020d86bc000c08008cb1ea2a480880813f4900252c80060800dc90014d08006066bac00800800a63a4ef54805a0496d000e808016071103a0806e0800e3b00b5cc82ca0f1f1000cc08019490e0918802809810e50000188014081b7c10003a080100801ac905ff40802c239f68006a080d69d00732c817608009c70034e881444bd8a002380802173003ed08012080188f000ef4802a4df508003032ce9800180805b1f00037880061f83840060080151f000e9480449302bc00300802e1f006e1480040800b93008c7c803c0800067048dd4800e216b180034080005308003b305ae1100e408982d90000a88050080022d8c5d38802408013930361c08210080ec5d001960802e,
  0x8004e15aae008054080cfa90002b8814c08039ef0499408040446040002a080244300560480120860eab000108808630f02c0016080ece9004e9080ec080b8eb0040d8800408000a302c3708234084fd63000048812c156150002a082598700021c80680874533000044809c385a540018080e243000a9c803c0813caf00019c807c0b43cc001a0802947007fc0801008006a3031560809609ff2400540836fcb00008480da08004fd00e488811408f62c3000010804041fbb0008c081267d00063880ba038594026e08003fd004218802a080039704d7b4835c0ca07c0010bb383c00ba08a468002608005cf5841ec80760819a930008708044080040f01cd4880402b58e800300801039008598801806cbb80068080826f000b788082080538f00144c801808002872a3aec80080800b5102de74807c080210d03981c8060034044000e11c890002401f6a8004808003ad219d88801602ba940050,
  0x35bbc0018080009d04647c800c364b24002a0804f6d0009a880120809749000f3c80360800059080023902923901b80b21080178080009d02e518827897e65800be4c875c00663026700006080002907ce0c803008009f70bcb2c803608010a300b1d8801a080ad3f00248c8016ab0798004a080028d0129a4803a145a10007828eae0002a0808acb0004bc800e083be4500047080340f1f68012e06227c00300800277635c2c80160800e2f00d0e0801408008830b9dc880247255f0005e143b5c000801a48c00d2080215901b580800406d1e800600860179000258800e0820489000554803a06112800ce039394049e081058f0005508004045fa8004e0274ec000c08fc34000e1b8608000a08008c32478b4801e08035ef024ca8802a0800b0300290480020a27959000010800a080062f0fe10c80aa082a499000ab8817a34f8dc0012571a300028,
  0x100000d080003bb8a67100140817b87000278801c3a557000360a52f400cc0829b0f000174800608019ed02a0c0809ec567040052036ae001940f803800e20c7a6400320803e2f012c70800612370c0096080038b00615880183c25e8009a080020b080046301c6bd019208000290b5ef0823c171ce8003a08001af015aa4810e080514700232880620806fb500407c8004080052f223f2c801201f158003640a4cc001a080003b0d9b988030023f4800060c442400ba095f55f000028801e082122700062c801c085e17500008482900454e400600564dc002a0800a81034f708010080033b00633080a4a72468006404050001400800137252f80812008010f10053c0802234a5ec003c30b25c004403ef74000a08060e90011e8808408000e50b21a080800801a21016060817a0804fbb00a1a480720a139bb00000880960814879001e7480548daabc000408028070717fc800c,
  0x21fd50008a0dbb0400c0080634300c87c80560804ad5001310801e080292301552c803a083945b00048080420800407014afc802cceed5400165bf518001208020b10944dc802a08016b5047400806c08063f5002e08801e081876f000c24805a080026b253f088024a0461000260801e4d150ba48012080025f01fb80803c0fbc98001e083d57d00044c800411bc7400780801ad70048cc801e0800b1b04b9a8807ed0686c004a03713800121c4654008e080ce99001fc8807e044124022e99fa50000e080289f00d0cc805a0800be900c0208042080c8e30027f480780804847000f74809a080009701b7f884920b234401740809e0b000864802c308f7400060804dd703b4688028080170f00a0688038359968008405edc0003c0800e3b0ab368801e0197d400780802821015ae4801e080041b0278e080160800e6b04f3d4801a0801db7053980803008107f90004a0800a03c48c00ae,
  0x1dfdd4013e08038410010a881480800515a1c86881740800a57006480801a08004c1024f44807c15d8b4002608fad8f000028801c0d35f00014a0c0b800f61ae45c004c085c99300003c80a40801b25008cfc80582d3eac00a20804a1d000468809e03278c00e41979cc0096942de8007c7437c000922f83ac005e0800a990016e0803208009250057a4801c04ea440006084391b000048801a080103d00aeac811e080017b014e3880840808927011340816a08021fb13345c83de0801b6b00473080040801a7b005fe880060464ac00124639980014080812f0013f0801c0800199a953a880140808b5700c0d0805419b3b8001c0f1050004208012fd1fe954800c0800a7502691c807238571000060801a8700e4fc805a080136908f070802a08005cb00456c80ba080007f020bf8801e35eadc005a0804b0b000378800208014590012d48004080015b080016f019d95002c34260400e2,
  0x8000c5018600800c09348f700001880660807361000f9c8032086d219000188807e08064db002b3480846cb7ec005808202370000b482e8086132700027c80c80800dc907352c80120800529196d808012080df850011bc803c08002c5021cdc800a0685b00008080b4e30002c0802a0803d7300f71c8048023cb400280800853124644801a0972c80004a05cf000500818af70000b080be04431c007a08005e706634080240800151051b0880340800ae500897080386435e000660b624c0028081405700012c81b80801cf90058fc8048080019101e3dc80420805347000980800c080041b15aa68801e08046b100049c801c08092ab00bf34804a08003fdb0b420802403b36800101505880042080ac8b000a148102080013d080015100b97100b609c13ed00001480a270aa4000480b42b0000403a0f800860800abd5c14dc807e08065a100a660806a01a9c4017a082b23b000b5880de0c90e4000844ad24000c,
  0x8005d515ed9c8062019d48022e0843e830000ec82580801f0f0052cc836608029f300dae0816e080b1730052c4804008204e900014480020517c0002a081ffa500040c800a081aa710000d8807808118a90004f880022607a4000407f14c00180800a61192aec80060807a9f0161a0800c0b9d480012080033b0075cc80020e38a000040800c5b01195880360800fb5125c7c802a080005362d978801813f788001a052724032204797000425ae0940084c35c1c0032080177b000c808046080008341904c80b4c5e7ac003263b758004e08030e5000d4c80c40638dc0056094688003608008bf01b97483ee3466b0001808031c3002520800e080045d060c8c8036314968004214b31c002808003c70b0fac803e0b08880016020934006008066b900c7a4808c17f46400d608015f701072883cc048540002606718c001c08258290000b4801e,
  0x8d590001e25360400280a5d5c000c080112700399c8042080aa470008b880900800c9d018f18801203d374006c0810c1900033c8050020194002a081273f0032c880be20ce5c0012048978006003c8b80086ab4bbc01bc09a41400ba080bb27007f60809c08057010065c8819e02acbc03c00e843c0028080d591004eb4802a0532c8002ac5e5b400240820d6b000e34803c08385c00020ee250000401e738003c080029524a4d0803c01b61800247d93d0008c08003fd0a9fd8811a06d9c40016777c78001e0535bc00b0098a1f90000148064082a3df0000b4804808008cb003234800c08123710009e4808008015b513a2fc800a0800337195eb88008080422304dc38807208004ff003b3c80dc08009d900552c803808000a70288d48046080de83000c308002080025100f8ec80a642c4e0001e08004550081e4800c08000e308000e502781d0048,
  0x80c29f0027408006080a0bd00dcb4803601e908005808002e700aa588014b46170001257d83400720800e4b005a8880dc0805c4b01afd080f00c33f0004a08624b500004480240d588c005a082c76b00094080240ba8d8009010000119b8418806a08003b92f6f34802c9c21ac011e0800bf50c4590808408003fd331368809e06cdf402100802b3300199c80480800481144cf48106081c3910001b08062080050301f6e4801816d9a400060999d0009a0216b4001a37e8a800040806c2b000a8080ba0c2c7c001e080166d007530800c087d80d0000d8806c0800035080003d05ffa100487c8e7001c40451a80238145c98005012e9d800160b5fd400080449fc001e080610f01f9c0844e08009230e8a048086704738000c080624b000c80802a081833b0004ac8024080015b0347a480821b9d20000608015cd004d4c8042089c10002c0c46480024,
  0x8172d50012e48062080008302e63080d6080069d0699cc8008080c5950067248070189474002c88269400286c3354003608014b700264080080d5110006c0802f7505e028803c081799f000e2087b61e32ec001608031a90227e8808a081f849001794802408001d3094c448018080690100291c80080802a2500076c801608155c30001808002733db4002e08007bb243ba0803c0801c5504792880120800bb9055c2c800202af80007c0800427005478805a3271a4008c01ab0c004001e84c0068aa2204002a0a69683000008802e080120d3cc2c4803c0801bc500137480080803d75000574806a01d760000808e450007009e67000a808000950800347027de105a608bb96700009c807a080005908007d3033221008e08626630000248032b10d60001c030048001808003d700454880381ae168001228ae7c0066080328d03a95880649848100216080927d00dcbc801e059a480014,
  0x7972f000301039d000161248b400bc19135c00460807a4b001140800c080023929ad38806c08041b702b8f0804a0800577554fa480d008091330006cc800c08006f784a164806208056e70008c081c6245fc400da08004ff515c80834eaff7cc00a02cb314003208012d13400c083540800161011c388016b4cccc00080802b27003a0c80280800ad9001a04802a066f18001e906cfc003e49c700003a0800565005ae4800208059210206f880100800503d93b18803e0b8084002a0800d85005d58801c1db8600012a7709c00540800bcb0054fc8050080de6d0006648078080121d10d294811e814ea800026c96bc0052c9b0a00024080036d004c68807808000e908001bb12b44900f2112d5c01e6080094911495880e8447708025213e92400cc0804b3100b91c802408001010d017c802608412b50000b8803c0800f1723b52080640cf6d8007a0833e6300029c8058,
  0x80013928e8f0801008173f30004b0803088e81002e8064a40014a0800119080015d00f7150030080006108002dd0eac5500c2080016f4da3e8800608008f9136f3c80ae087a633000160802e0801dd7002814800e0828c870000f880304334480016080019904f02c803c19395c00120800061043ec080aa132014005826c7e4000c341c1c0024bcc09400f208026c90090888054536110037008000299c8fd0801a16243400160a2a5000140837c010001788078080498001c0800ceb18a74080980244700424020b08001201d31c00020802bf3031960802a08156a70000ec80fa02db580014080071f040cf0801c968c5800123a5d2c000e5275280022080078b16a46c803608023a70131b88032080d27f000194803c08000e51576fc801e2db6900028080003d080015b46386101160800259512cb480221d0e5000120800c83001ca480380270bc005e0cb5e00008,
  0x8009771f4148804a0c5b50300000480520800269568da0800676b9fc000e0801dc5128b488040080263f04420880140815d9d0003d080d6080637d001e548062684020017408000ef080025910bc29011808003d700e5c88024080031d12990081d0038b60015a080cae50050048032036e0800520803f3d01ad24802695e8c800060754ac00100801c810116ac80624cd618002e19dbbc0056080024b080052f00a0a100660802a8b058b2c80100800a392e2e7c8072a1f5b0008408000ef08003f103aed901d002a42801000239e8006e262754006a683418024e4d308c007845383c00583e99c400320198b8015a6324240030095b84f00000c80320805815010ca08064caf6f8004e10b2c40026081b6a9000790802808002b3011fa0800c080181d2033e88032066b0c005e08011c5007b1880620568540174058c040012028e98001e340ebc0066,
  0x809a130004a483bc0800281080052f008345001608003e500ebc8801208a84cd000054800c030ffc00720a1f88002c08819910000b080be09f5aa500000c807a112d80006668da4c00643b681400020800f6b00a1a8814e094a640006080097101764080267b250c0118026544015608330250000488042080018500bf7c80540800b650259448026080061700ab20801e109174000c655094004c08547190000b4808008028d9003b5480ba08047dd00ca4080cc0800ed104bf0883880578e800ba1b861c00600800607c2fdfc80300803a15006bac806608540bb000048800808009f5083998800a08018e50055a4800608a3477000018800e083bd4f00005c800c0ccd84005e08001e74e6f48800e08015830059cc805a080467b0013a8802a480dac0024124ae400c0080d5ef0002fc807808003df0139dc817a02f1e8016808031c706146880220c11dc008ac84360000607af64001e,
  0x1b0854002e080041b02b068801a0800d814ea96c80042fd624006007d67c000ccb1f3c0012080005908000e502c101002002c44002280c88f0003a0800175bb55c480143c86cc000a023ac000261bb3cc00042812bc000e081780d0002b08004af0878004e08018fd062f348012362118000c08000ad01545080720800e8731a09480140807063008cd480040801c73004e6c80720c196800240802947001a708066059ed400bc086a35d000034810012fbac01b60801cf306af8083146be2e8005e080079f0df794801e081a543000ae080121c20cc000808006ad4a5024803602f3c0005a7568fc0042080017b0295b8801c080370014603268c00f409a581100000c80841137e4000c080d04f001014800633b310001a080a2130060748030465c4c000609f77000b408029bf003838805a08020ab0cda24806a0800c9d008b20808a,
  0x80bd1d0030548030508a34001e08012bf001ef080660805d41001b0c80f80817549000154808a0801c2b016e808016080616f00a44c80120800e2f01f110803c080146b0321a8803206db5c000a080016f01f5c0802a08000e308002930330cd0054080023b00fe648014048a2400fa080059f2ba0b8843208000a7015c3c82fa080098f001950803c02dd98003206451400040301440008023e0400060800b29050810804208006fd0038fc803a0809fe5000d38802608226b100042480520d95d8001e023e5c0024132744000e1a8108007e02fce4018cc00e6c0072080303b0006b080660809fc700535c8058080018d1f8924800e409bc8000a0800445080055d004135000209163e1000020802409deb8004e0803ec00a608005e70e9af080080803af300766080d82a889000160800ac100fb7c803008301c7000714805609ba9850000088028414d98047c08004b1003ef082ee0801fff15d01c8060,
  0x812e27000514804008002f9005bec8014534154004608aa73b000030801a08014b107eb44806c0770bc01620800de5684bc08258879a9000c4080013904a83882ea08008830848d4806034e98c000a080023986b320803c080552b00106880660803631000c0c8026538f90003c0338380018059668002244f87400240800d69096eac800e08011a500658080460800be9358ac480360201180066d6af940026080663b001690803c081b4e7000158802e57ea24001412eaa40024080260f02f3bc802417b04c001e26e828000408063b300102080780802fdb0052b080900a4490000c0bda3800b436ef70030ec99b5c02be07daf8018c3ad4a000405cf6a0001e0801645002afc8006080003d0405d8804408005bf13d950801e0800d8d03a10c80360801613000f98800a02e68c001408001df06511480122083e8005e080302900c66c8030,
  0x80006b24f48c8020260d14001208082df0003e8801c0831fed000270803811650000cc04e068033a038d3c00361f3c98000e2d820c001c08010c100210c804a0219a000600800a61bfbb20801cca4fe8001816cc9800629d37e400900801c19004504804c0823f5d001194812e080249b03082080840c04d802bc994b60010e08003f1bdeeec802606c038000c08092ab000a60801803b6b0002208003d1004a64803008004c108f8a4800c05a42c005c1a67f40018a71104001e080b4bf000c70801e08264370000ac804206277000361c81dc00720802ddf003b80833a08001df08002bd00a46500b460ce7c0036100008b3b8c98801208002691def5c8020088b9db0000f4802a080024b23558081de35e80c00de1d6cb8006208019a30f10fc813208045610008e0802416d8d80010580ea8002a05e80c0024080099b006744814c,
  0x80048103f054803e08003b38fa350802206b30400360800c89911340804804a550001a080016703fcdc803c23c56c009008000a308007e101801d0018080062f00315482761bf4d80240b790380270080ca7300240880f66f521c009c0803e2f00170c800408dd8c000e08002cf009860800ac6b7fc0024080010f1bccb48036080044500cca8802a08031c3039684804817c904001e0803fcd000858806208036e3000d0c80340316ec009c28b834005a0800305015120803808000f108007c9017591000408030df034128802a080004714d0fc80181e20c4000e0805615004aa8801608017bf000b7c80140807ea700053c800a08012fd41cee0801e091239100003c80301a28e400421abc8000b00800371004a60806408052ab004128809e4d4d7c005208026c30215e8808a0800239037efc80f008062ff0002c4808c1f7b94011e0820195000c9081e008064c9004ad080740800c11001bf8804ebf8c4c0070,
  0x111a7400061aaca80038b95118001239ad6c0018080c655001b148012080004f10a9f0803c08095e90004888016080283104614c800608004d509b76080a40314180340100067f002f2884e26ee814002e08001fd3aad1880140804d6b0005f0801208755870001b4800c0804043000dac800c080155f0148cc80e204960800187a9f580096083433d00006c80126e27880008080570b00fec880100800aab00bfe88060080045d034968803212122c003667b7e80004080b9e7000930801408004932a1898802479c4c00090c84f2000420800ddb2e5e248004080193100d0bc805a0289e00002080db670002e4805a080014b50606880365761dc0196054c9004140800de5001d5882e8080035b019f38808c46058000162f448c000c0800ae5001e6c800208015970ecbe8804e3d2ae4001e0800b7b0ffd60805208015110206c480061dee30005c080017508fd088046,
  0x80002f08002a1152fb100368b91b4002a0804d6500287080280201600054080bc45002c5880060804a4102946c80a80800ab5002b2c803213eb98004608040f7012b7c807e08035d5033d508002080bef3000c44800c080147129ebbc801e36f5a800f008085d5004a988052080028102af3c801a080018503d22080220800e8f36f21c80380807a9b00cd64801c0802acd004a64801e080887b002ec8802c3333a0001c08038050014288018080085f02dd38807e08169b10000b4802c08185c0046080d289000138801e080309102c52c803c0823c51000ffc8032080059f10150081ae0803e810055a4827208000ad6f25c080dc0800fb3002328803e37cc34002e08072430027f0803c08005cf007a28801408016c300b170800c42beb8003a08020ef003e64804abf2a90007808005274d048080e808001eb00ce70809208024df001fcc8120080023903fe0c80400804f670046a480de0800c11003d50804e0ffb94007a01bc8000421ed534001c,
  0x805d19001390809a3340a4001a8dd9280042886c8400d206f500001201e9ac000a08007cf1806a8804ea5029400680540d40010080008b04860c806e08024170024e0804e08064f70038e4805206ca20008a08103390019448176084af9500016082e0080062f01206080920839abb00004c801c08027c1001344800808004cd0b836c804e9095c8002414bab000181d2ba000100801003022bc080060808ce300cbac80120800b155f6d90800c080230300b5688036080068302175c8090656cdc00380997cc042a08677cf000078801e08000a708003fb0724d5003603378000506b4620002808023e3008fd080080803623003c808042080c15b0016dc800a566d4800140811ca7000340807c0811261003288807408002590b0920801808044bd047b90800608b3db30000948024080467f009514800a0803b11003d9880080816c630009e880340800eef0cf9f0807254195c062c02fe9c00d2,
  0x8002950a3ba4801c06d34400260842f650000f880180800bf503209880667549fc000408017cb0030e480d20801c3d13ac10803e04084400ee0276180014090cd230000108010080594d001e30801a05dd7c0022080014b25fd5880a8080035b0c5ef88060089f1f7000018800c080019111d0f08012023afc0024096728d00000c800eab066800247cd900000a7e4df400080802c77034ccc80060803bd10041908064074118001408000bf0174e080720800239049cac80520803ec50067c8802c08035bf0008008010cbe0e000140b04a1b000008807808023dd0c641880286b1df8006801b09800480800269047a6880fc07ab60014208016af2ef50c8450080199900a1ac815e0af9400006080b23f00235c8012080080f01f330803cb6cdc80034229a1000500844ae50000b08010080033b023370807208204110000fc80269229c0001c479f2800120808423005ae480aa,
  0x800c830230dc802c11e2c4000a080112d0164708012021924000c27fc0c001e0615480026080653f000254801c01a87400aa36c9a0003a029334009008003fd00fd2c80020a6d9800189f0238005402fbd00088082123f00036080d8c911d000800200f000241e047800540800833037040804604f23c002a080013391692080545b543801620812e2f0011f4850a1c8f60001418a6a800060806fbb000274800c08f3527000064804601eac8004408000710aa6808010080071f0031208128cd2850001e080148d0022248012c4e4f000100c0750007208001f300d79480aa098f1800480803071000848802808003014aaa38802a080b1f100b5d48002047120003a0800199080031d02721d004e440250005007e3b0003a080c24b00042c80b0080712100146c803c0aee1401661dd408060c0801acf0128408002,
  0x20000030800151929ec54014081002d0001cc80360800e3b142e20808a08008053a3b14805814939400080c0e74001008049b50003cc80c608008f9bf74e0805603da9c0004080146f00404480ba75f01801500800d3d20bcf883f00802db3009b888014b92e70002413e448001e08000c108000c7186fa5002a08005f366e5b8801e0800f0706a144802a01d2d8000c0817abf0003b080360800481016acc803608002c5080038b01ceb9004e42ee9c000c040c840052138720002c0803f5900e8e8801008010e7002988804208011c30016bc802a08000ad08001cf10cbf1003205392c006608005db064ca080360800eb90019cc80240939d400125014a80058080ce0b00313880480800f6b002c2881c40ffc4000280801bd70b5e90801e0800e350175ec802401ac34006852327c000608040bd000550825008005ad0026d08140243c5000f00809d01002f50836c0884917000098800408070bb0003f0801e08005db0135e4806c,
  0x40074800160800115013fec80480801505001fec800c081a605000c24809c029694002a05482800262876d40028080032b0099fc801e08011e7001860800c0800e8708c2c8804e0be88400a208026cb01b618812e2a19c4004c08001bb04a04c817c08000710872e483cc028abc001208053ab000500803008001fd00a7e08040080006b025320803008001df3ad040808008000d3080077901e441000a2db3f4001a72a6b800600815c2300282880340809469003d50802a080f02f002fc4804e13b2a0009c08003df13c968802c080121f001190804c647538011408003550073b080360803637024fb480681c01b400a208017e900161085e008b50c10000308018080107b04f8608074080007f46d5288006bc08fc000a0d11d8009c04c4a000620496cc003c08043af00d07c801e6c7eb8000ab3d36c008cab30ac0028080022303c3b4806008012c125e12c80380806839001c848064,
  0x80136d01a878805411da10016808054c50012e08046080092b0ff86480f20800223026a10801c0d45c800245968b0000208441df0000dc801879414c0024080a75900049c801c08001510cf92480781c5144007208006fd01d5688128616bf8046208027d1004bdc80040a8ef40056080003b694ba08028bbebd0005c1ccb58000674260c00e80800cc713778481100bdb5c002a084180300006880220851f40036080359b001308802a080015d0800167055945007208172e500246080189fb6100008083745d0000a081540800a3d05b51880d408013ff0015d08058080d0e70001e0805c02364800c00c4a7800421dcb94001c080edf5000204803c22c83c005430bf0403c00768e400aa2f92b80088a658580020080263f0158d88036080067971bc64814436cf7400640802ff5000dbc8006080151f0e0fa08008080205f078710806a0afa1c0032,
  0x33bf0002208002ef0af0bc8012080036d1966088002080439300868c802a08000e9067af0800608067790004c480a80c2cd4900000480481bbffc0004080006508000f12ddf75003807a3b4001808016a9007eac8078417e24006c08001e703049c80520664b0005007a4d0005808009ad00372080ce3eb7bc006a9290d0053a08046390011f4802a0806e930002888036080008908000a70642b5005a041448000e29c27c01428612b80012080072700a5248062080058f03d18080360b4afc00240808d9b00058c80a880e12c003c0800b65812b5480183aceac000c08601f1000124801801c70c000c0272540040c04a940054087436900014480560c3f20007e08009e315b29c801c080094f00414c800e039e300006553b5c00060a302db000008803a080042d102954807a082225f0002b08040031e9000360a8f9c00a842fe64004802106c0056,
  0x80930b008b0c803608001390800337012719004c0801795002ac0807e01a57400303537cc00080800cb307a2c4802208001bb097e90809c084456f000348802c0c3e80006c08003130800683004899001e0800503004ff4839408066e30053dc80062b8ac8009c0802fcf00d200801e16650c0176080023308003b302fd39008a08183c012c083c5db0002fc80de080074f0060b08082080026913427480620801625001b98802a0803a2b0021a4801c08060df003e64808a2c6c580012080416b002a9c802a119a90008c080c011000b188078106d78001c024030005a08029e3019b3c803818d76c0018080010108002570de43d02b69d5e1002a60aa064036008035c300060c800e075fb80004047160000c0817a0b0000a8805607c894001808042d300179c80460800eed004620804408043f10104d88010337308001e08005cf03ed0c801401f0840084080014b0137cc800c0aae34003acbe0800008,
  0x4e3f8000c2c5a9000185d8d4000240db2c8002e0804bd901287c800e03d100008a9d42c4000cd30c4c00121e6670000c07e988002e08046df00486c804404e10400160801307000f788008b9f1380040019f6800de4a4f24009002bfbc002a08051110192a88008080cd5b000d28805a387b2c0004080094d070734801a0800a13006538800c08000fb00f5508054d6a0a8006a080276b00092480623f1df0001e080026b0156d4802e080033503eda8802679da44010c0801163001be48020d0e53c004808010512c1554802e0801cf30220388104080056500cbc083161543d4000e08002dd01839880540807fed00067080880842e330000c08212066f8c007e0800be1091fa08022080065b034974802652e0700094080ae67001d88803e6adbc4000a082823d00067880560c46da9000004807808004c1006fec802a08039bf03f0988012,
  0xbb7d2400180a01adf00000c805c16db7c008e080065b2795a080140812dcf002758804e078a3c0004051f0c00da058420001c085dd21000078802a208c7400480817c75001b24803013668c019a50fe90002a080ad6500031480122062e804020800259399d6c800a0800f25437be081580c4e7000460eb5e40020135ecc0024080099bc66434803608087cb0006108010065130003c024888003262ee7c000a45dda0028808018d70da4f0802a0803bb70007bc800801aec40042080c59f00018880280801b3701c69880f0171978001808000b5080033703a4e900500aac161000008802a02784400525e32300594080134303e9b88050080006b030e0880120265e40006762368000614adac006c045cec002e0943f8003208006df04943c80640801d41070b54800e0fd2b0000610425400060d7e880048,
  0x80067f002d24801e5744b800200812c530005c88022031bfc00082757ec001c0807e2900f384800c08006833e007c8066d204c800240406500138080875900efa0801e0815bb100042c83fc0808351003294818e08013270c3370805a04b1cc00c6a17970011408001a50113d8802e8afcb4002c080030500598c804c08007c90520bc809e08007f7003ce08028080143301ccb0801a080263502a1c4807c43d934001e08002c533676880245fb9e00018080010d0155108098080f35b0008c0803a08e95c0038080959f0002d480287196c4001e1f7af0010a09c97e100001484aa0805a2f027778804004d7a8003c0c957000480853e00036080098900720c80140812211001f6c800a02b7b8001408008a5020810801c0286f8000c0800e59008040803008003f10047a080121faf7c004e080061f03b8e08036080004904c35c800801ab6c00280b106c0018,
  0x8e908c042c08795400ba08036af04eeb880540945b71000030801208046c9002f9480200800925cac9b480480801a2d00979c80420230c801cc040ce000360838a400320a3bc630000108018080157d00a4208004026ce800145286b0005a46932400a808018d71747c48078080002f138cc4800c0801f0104e734803a080035579d5b08044078f58003c08006837b6af08678ce32000010085271b0001e0801208002f501da3c801411fffc002807514400200802e6f03a6c480340875f4006c0800b47003534802608007bb007018808408008bd0074908004502ab800181b4cf8000608000c502dbac809219fca801380801511018608801e08011ab1fbca4800c47bc640010080059f00e7cc80960800c5b1149788054080de7d000c908056080095f04d134800a0808eab005190800e0b5b34003a080004f08001c91b63010030025260002c0207e8000a5a54540018,
  0x800c1114092480ee084def70000a88084082d3590001e0804e01a84400141bf3ec00426fa418003a080ded70028a4801ed503a8007a0822ae90001b4807e08161fb0001b8801602ddbc01b62824e00020abc6a000fa01cbcc0066080015b0283e0801408002ab04bf68801e06936400182bb55c0018134644004e08001397a42c080b208008ef3a38b480321ff82802160803b810044ec82fe080e87900105080320d97b4003c080011b4ba2c4807c025344000c0803e870005ac805a080afa3000330803c4b2ec800420b93340008057f7402140f50dc00320801df504e1d8800c05ff80003c05e7d8001c0800cf1050af0805a080011b45252c806813d3a401365dd1a00012080041b0468cc80120800551077f88806e36f48400cc2d988c000a080018508002d701ee7100c67a4d2c00300218f4002c02c2dc0154,
  0x80090503a16480e60809cd7004030807808016b504a2c0825208004d515279480349088140012032790000212ddec004e040cd00118080a91b0009c0800c08005d110c548800e08028d902b0cc8022027978002408114b90010808026949034003a0803445038f408018080284902a7508014082633300009880780800593004738806a080008b17253c80200801ae301d91480e40802a8b059ca482980920dc0036080018508006bb00f6010132080944b0005ac80ce0802069161200806408002d703658881d00825b29000688815a0555b400480803a1f0516fc80566e83880042199ab40028080176300153c804208008f53efa3080085383c00046081be990008dc8038080029304807c801c182d6c00560c7760007e0492bc01e4080131903e51480cc7b6cfc000203580000060a36c4000c0806c830023448048080032900fa4c80e2074b08026477c6400002080013d0e438c809c,
  0x800265008a4880080877125000038800c080013d080020900f8c100780802a6d0034d0807802c92002340ab3c6d00000880be1ca1cc00080a6954001c380000380852cc03006bb44000c08d41400080811fcf00389c80d8024ea400cc065134002202d7e000620800dd500f49c800a080139300886880360800c2f018e1c80aa20789804480801b3b051e28801e9a79dc008a021918000e0817c590002a48006080006708600080100f732000bc050d58009608018b30009d481fc4d810401440802665001a64801e0800329b6e380801e080678501887c804a08007b54621d0800c3d6e680046380964001e08001df0195f080260963e7f00002c80ac082ee7100021c8030080049d01f4ac8002d54918000408002930bd6c0805a080251903027c803215b66800cc0794b00048080065b00578080120ab4e40018a8bc3c049c05b58400c608009f704fe488036,
  0x80305501de70801e3c7864001208068bd01c270808475d438004008001a50165d8804408ebf3f000040801c1db39800184ca5c80032045cdc004c0800e4b0096b4803015294c001e08001cd0e37c0801a70d8c4004c080002f08002090cc54d002c0b6b3c00d208096fb000298803c080050b00c100803c08004b10579e885bc0805d17009810801e087978f00009c802008435470000a48040080017508001bb00a2cd01260c02e8015c080096b78537080501726900012a0d56c0064080023305004c80245bda840074080177b062d2c8016080049d00a24880080801e1303d92880188080480028080243d000e5880440800ce3035b90801e0902440048080051b42c184807e43efb800220430ec000608003132dbfb8802c080ec29005a2080280803f8b00b73080c608ed655000054834408385c10007348066080017f1bad508186085a98f00026c8072080183700f880801c080bcab002d48802a040be40006,
  0x8016c3002204806008011c50020fc8046080014b2bdd9080600801741002130804e115bb4001e7f51c800260800db7003b74803608234d10000e0803c080032903a07882d00d1b18005808011a5011c288038080013902e86880040eeaa000240802e330073688072080013d06cd5c800c03a1dc00367c3a70007808001e70a9680819205256c01e21c643800a62f10cc007a08001c90476f88070241c9800022f127400540817ed90003f48054081d98d00007c800c081790f0001dc800a08250390001c88012cee1ac003c080050322902c800c04b2dc00c209eb40001021ace0002408022db0090d880180e10a8009608009f700e784808a057678001409a6c000060824fd300014c80d808001cf6a9b4480a605fe3807500afe78005a0800137162234801a0806e75019a30800a0405840032080e72f000148802e080e0d5003a44802c0803e290166b4802a,
  0x80e22b000374804c08091bb0003b4806808098f50001c480a808007db0d963481e4080096b0028d48008940d24000a0cb010000c080016f00e508801a08059b10275ec801608000df01ba68809e08072cd0100cc8046080019121f3908104c3665800f04fc018002a032ccc002e2150b800020823e550000648058080061f03d7c480c2082afb30009a0801e0802c9f0012dc801626eab8002618c5b4001c0802fab00300c812e1e1c880012081b7db000154825809465cd000014800c0394ac038e08000fb0669f0802a08007eb003d5c8018080dc930008f48006081edbd000900803c992358000608000b309b94c804e414c60000c060b5800960ae6b400660800a8100eeb0809808021c10ce7a0808a08001d300d724804213f3480016d0ca64001e8dac2000140877d550000c880ae090824001e2cdce0003c63a0e800ee0cf0cc002008009ebaa78bc80a8,
  0x1105b000180850e000020801999002404802816f314002a6471d8002a057a1400380858a8d00008c80125355500028081165900174080181d2e9000200986b0000408003a14c5d68802a08006a10a1bbc805c0801c3d003004802e03cf6000680800bcb00b5f080e20805ed900573c801a0806403023cc88054096350007e0800071022b948090080006b0b5e9480ac5923ec00e6083646d000050807808000bf048440801630c414003c0801609000da4800c0800119080013701544500541df49c0656080092f0af19080041709280018100023301cfc88060080055700d398802c9da4a00006080043f0189748036676c28001808058ab01bc088030080013d013178801608067e500312c801a770a28008208137c50014ac80061c71a800a808019b10625f8813e08000e5080026b02475d00e0272efc0028080002508000b31d1abd001802db94002a0803b2d01c458802c0800b23537170804e,
  0x800f17037f40805e24ff8400241a865c002c04cffc0016339e2800320ff1fc001e0e0bb800120800dab69e05c805a089e0cb000040805208022e5001cec80c88967c4007208234e300083880e8080008b08000ad046669046853a7f80032870434002408041ab004cfc802e01ef0000180803dc1005c7080da0aeadc01de080580d00a320804e19635c007808007d30020c4802417c4b4003c080038f04a0ac804a08ba1cf00008080244d535801320798c4001e084f58005429e010002e042b1c001847b104004a0803437002390804c041c28002608005274aa41c80340803e41001854801e0803bff0004688072112044000e080043f09273880d2081a1b90001e480340804f090003b4801e080078d005100808c06c26800be23c8d4000e0801a3f001b70811a08085a90083cc805e8fa4e0019a34c30c05384a77d40036,
  0x8002510b3330807c08008330c0c788018080036d0bce68800c0235500050080050b009b50802245768c0044082f7c000a205b30008408001df00a12880540826800098add77002280800a49001d0082100802b13003520814a08005152758e480c00a0934000a0805a170020b8802408000e901bf9080aa338eb400f608030910014b080820723fc0014026194001c04638c001a5bd0c8002208656b100006c802a08006a302e500808c0801855079948800a080c20300233480069d5198009e0c7414003c0802ab9003c0480e8080016f1e657c800c8c9154004e08005cf293010800e0c2734002e080524300052881b2a49efc016c0800c0b0036e48138080092b0022748152080063d0345c881e4053a00005a044f040044080042722b51480280802141000f3c80080b464400045bd55c003c08003cb007a64800608000b59585488036080010f00ec648056,
  0x36a7b00070080175d1639b0806208018e51049b4800408009f543c32c80440800be900292c80722d34e80078087ee590000b880f691d0fc00707e21fc01ac0800bfb01456480dc080019908003cb00d2b5006c1c6f5c007e338c58000808b97f7000038803a080033b0061bc801871ee6c0038080220902e43c802a0800a97382d60804e1e1edc008231ce0000cc0ebf9802240204a0004e0d68bc0084080440b00069480580198fc02a00806d930077ac8006586080000c08041110009d8804408055d9012aa080ac080010d1c4d78804a1cfc4c011808030a300126c800608007d32d679880140801da5002210805e09ca8c00620c5ff0009c08008cb04ce88816204e3d402460800ffb01748881d4080003d3664a080d8095890012c4378d8000a080170901968c80840800f4d011d3c80300805c7500b3dc802a1331e8006e08008bf943edc8016079b000008,
  0x80686900d31880228e518c000808005810029e480280800fd301cca480120801b37014a00803201f43c003c080004305f1f480040928db300002481dc08fd92d000014802208007ed01e8a0804208030710688bc80362550f000721f569c002074c764001e1799900036019d2c000408004cf0086dc803e08000c7080035b03e261004008003b901a160801817db7000aa0809f37000764801008011ab123654806008015c1001a0481a6080e9b900341082b86983c001e4296658009c0cec4000680800f0b002690804e762b54005a08009490301608054074df8004e0a144c007e08002d704dfe080881e8c100036080973900098480480803b810017ac8098033c4c0012080020b022d808018080009d01ce70802808000c7016b00802c0364a800040365a0000c0d23d8006c0800d1f393f30800201db04014e10c71000fe77aa8401b40811aef000954806e,
  0x800269751a7080a4080181d069158804e6cc184000a080021d08d348801208000290800067113eed003c08000b5022a4c80a808014a10075548024080f68900036c80780800a9974a4a480260800529452db880600810a6f000ab8808e0804a5701ae148054080e8eb004df48044080016738b504806c080003d05218481481c911c001a0800649002d8080100800ffb003a20806c080f2ff005f88814a0e66c4001408f7ac500005c80662d190000cc08018eb07554880b8080af4f001398809c0801a7b000fc0837401a0d80034080075500cd508020d584b0003456b81800ba154b54002002f734006a08011d7025140805008030fd006a608072089e83900002c8094039abc005a08045c700c8a08002080161328b55c8042082731d00006881aa08000d3080017b0136e5019e080015b8e773880100812521001fc88038080033d02537880160804f8700144c8020083bc1700004480420800dc902e5b88046080008b080011b166d7d0260344f5c00840805f9900035c8096,
  0x802c590049b48034086962f00002480120806341001200804e080015d0132cc8002080a4b90039e0801208018d1003944801c4ded3400540870d1d0000848024080387102d8c4800c08021130372e480fc2a045c007e9ad98800ba08044fb034ca480240c7ac4001e8403f000084991000024af3ad800222ebe4c001808000c70800377020245001e0c30480030cf5b980084038fa000a80800f25017bb08108080006735cac0841608360d9000334821c080003d7057c4801c06906c002c0807bef0003f4810245f9e80090072de800a807b65800100a4a48002c02bf60002e082773f00048c8066080036d0093a8801202e0bc0018125d0c006602080800320c9fe6100000480580805827000504801208002b3006720800e2989f4014a025b5000100674d00020080030101295080340b7f1800120801f99000ffc829608025cf0862a880c4,
  0x80074f049648805a080269b00373480060800269352348801c158ac000ae289014003008001cf10e12c80a4080577d000b8c802e0800da32ac7e08026080017f03925480100800abd041274803808000ef03a46c8034080093553b5fc802408005e75fc784804208000b505787080e6264ed4009a080049376545080060eff9406c00803b89003954800c080021d080035502dded001e0589b0000608003b9013e84805008020b9001a2c80300801f8500146c801e3c8a38005e66834c004810ba74001202d0d8008c0806bbd009f2080581275f0006e08585ef00006480644ac8ec003207ece80018080069d4bd3d8806c228b6000160d503c001a08017b900208080a801c510018c0808b130089d882ac03a4c002be0801b25000b2c819244c86000100800cf12c3700803e43a4a40004080074b00561c8024080152b0fc51c804429aafc002a4b309800120800d030fe8c48054,
  0x80408704622c801c9737ac001e04984800240800251167df0802002fcb000720802fdd00106c806c080619100697c80280812340080081f6ab00024480120418000174080b8850014c880180801c55000dd8806485c4a0001e69e9f4007e08107f9000348811a08003a10ec6ac807e081258d0000d882ea07129400401a910c0036079a8800301653780014080013303287080340358c800da08003352f7a4c81cc2a2a9c000808160970003048090a6c93400300810e1d000334800c8df49c00ac57308400721b51d8006608031a9000564804a080451300fd18801809e83c9000008807282690c01780800653021dec80ae0dc4580314055e1000220802a1d01f14c800e09755b300001080361ed5dc0034080ec4d0002dc8050080d721001b7c80280803d73002a54801808009ef00485480aa0cbf38006008016931b01788126080078d21cd9c8042,
  0x8016f70272808108094734d0000108144637cd8003c08103490001d0826a0800b570b426c81240c8c4c01640377ec000608022870f0e808012080a4d1004fe4801c37c0440066032e98002a080ba610044f48026080017504160880460848a0f00036c801208009eb00d36880181fa8c8002408000a708000c50b9cd1003c06f1f8015c080a6b5001020806008019930181e08006080194904095c80440eb124004616f980005008001b779fbe08088b974b000620808d9100089c80ba0c08380060080b569002bb880280800de70768488008080b9cb0052b8803401e99000c20851e390000f4807206027800820a04dc0006080427301b0188150080b639000ee8839e0862ae5000244815c34249c006441cbbc0006080028dda99d0805a08055fd0232d4800e08010790186e0800a0d443c00ea1e2538008c184120002409bbafd00000880e2300204001208008ad0320108002,
  0x1df1000fe1484ec0088080570500aadc82a6080089b0074e880141b56900048131320009a080029506297c80aa08095050079d880d60815ffb0001ec80140800283026ca480060722f8002408358af000050805808000ad22e240800608009712cecd4800601d62800620812be300046c800624edc8016608021dd000b4c800808005bf0119548004080033501cb6c8026cd9ef800581aec0800e008216230000b880060efaec008208012b31b703883b008061f101cda8834c3c4e90009c08000132da6c88024ae19b000124bab3c000c16ae2c0014591cbc001802109400421005b80046c207540008a3ecd4002e08001510fd4a08090080030501ed8080181975b0001408745800340800f29004a408030080026b03ac2080507a8540006ca74298006c029330002e0b0de400d20800301c433b080780328e00050,
  0x836755000614807c66bba40018129024009e080009d067c0080e4080016f172e2880340800f430f11d0816808003fd60bd0080b61eb24c0082084db330002708020083f0eb0001d080c408002690331f88044080142f00af40828c080107900769880fc042030000c66d4b800e60810a4b001114804e9b2430004674bdc4002a0616500074080080f004948807608091c100036c83440800cfb79a314807e08001f708006f100bc490064729b10008415c1c80020029bd80042080024b080025101a2fd00040bdc24001a08000b5080032902e109003a0800d0f382cbc800e08627bb000038802a080003d27a6c4800a0804f07001470800e087b80f000124814a080003b080035b1430010072023f0c01860256d0019c1933f800320874bed00002c801808253f700036480040297e4001e763800007e31ebac0006080002f08000651278a9001a08022bd0008848018093c075000034827408020510011f4806e0800e1700349080d0,
  0xa6794001402cf54001e0802d3b003ec8806c05b5a000580800043218e5081c20806731002094834a082f9a1000088830a0acddc003208012530713e0805208001c9088614811a080263f01da1880624d4974000608d780d000068801008b7ca90000a8800e02512400466528f000140b55880024780f40000a08553c0018093cdd1000024801a90df28006c080157f0044b0802e06527400380803e1d009244806011e0f4013e08032ed029bb886723ded54005ed6447800320808df7000284801009521d900000c803c080c30100114c80240800bb77d47ec801a0800199b2b470800408a76b300001880500800a6701b488801010ba08005408004936a5d2080140e6df8005851481800ce080026508acbc804613ce60005c4f422800460802f5706048c802008008f5008b548034080016f01038c801208013bb0010b0801e07a784000601d2c80092,
  0x473c4006c34acf4003609100800140801a7b043550803a1328c4000c086bf5f00002480261253180018190888007e08005cf02c524815408002ab0e426483721b4e600084080065b003df8803808013ed094a4880a21bba8c000608001bb0308f8800c0802c090abe00826a08009ad0864c4809a08091c9003468800808221b1000118802808003c706808881860800551016b8480682676d40024044944001c080023300a8b4804208011d10091f880080623480060036d280006a7528c001c080534b000abc8042080067900ba60807a08e3e93000014803c0800e8f0061e48106080cf5f002cb880ce080059304c294849c080202d16278c80aab7b18000281915b000180800bc324990080921a84ec00be0800c830035a080c22acf6400160c7530001e080c9cb0097ec8026608818001208197c900132480581cdde4002a0800125627f00803e080044901c52c8034,
  0x81adf5000f8c8054080868700e0cc80307473d4000a080029500aa7080140801f0d0015c880300f5438060608018371c44ec80162aced000180802113000c608024c16278009657a5cc003c0800ef9009b04802c08002390869bc80060800b7b0037d0800a080035b75f1bc801a31dfa80040080520900fa9880d801e5280080044e48000408008a518f0908038094455f000020805207a364000e080232f03a42080a60800c2f14dc3c80620800aab012910801069a830003601dc1c001a080157d03fb3080606cc5f0016604d8740056d8e248023803bc28020408014710d46a083380800239038fb080160a218c000e080008b037d688010653f58007408013df0074e08030052840000c0805219002878801c08001250185d0802c08007450215d8803a0819b6b001af4801e0e47c80032652da40018080b867000434804c33a464007a0528080076,
  0x18238800846c90f0001e08001253a4f648006080881f004758803c085ae8f00009080fc3bac18004e080591b00248480b408000a327f6cc8002080058f2b7b9080707b14d0044a16155c003c08004490053ac824e0800c89078b68807c080074b01a7f0801808138cd000a208014145dd80028080aae9000498802ca55bd0001e086c91d0000bc809601f44800123de53c001808001df00a73c800a080132d077dc080260805b2b016bc4808808032c9020e8c8050095d7c0004a9e1d4012e092433d0000208018080249b06ed1080780800257065d40808408016d9002008802208002bd1ae83c802408001511bd79480e40299ac01800f7f2c030e080015d080023901f6e900280a00f8001a0800f4d10ec1c803402541c0288080097137ca948014a0d50c000a031470000e080327b009e2c80240800a1f32279c800401b5f400320425c0006a187a7c012e0800101046a308012,
  0xa3988002a01ae34001e023978008211fba400240801d8700e1b480080831b0b0002b4802408010f3052e94801808003a113f70c803c0915d400240801ce10116cc8022037560005c0674a8005a0803ba500dda480fc03a1a4006a100001db249888146085244000a675b58002c03a3d00010020cd00050080085f00d510802e0d4d3c00ae08006790217988072096ef37000024820c7e0a9402400800a390200ec820a0802e2d00d6d880840800a3d14f3e080280803e410009308012081b4f100030c801e0800e7d093990809e080c07d001564801008036e3002fac80300883a850000e4804408012bf03875c801602f040006c0801115004038803c08008210197d0803e09ac4c001e083c38001608053810049bc8056080014b0ce72080580800dab0b2230804208007cd1ada8c802c51de7400c41b096c0018081897d00213c805a0807e47003ee8800ebf360c003a,
  0x68230005e025d34005c08067c100d06c80d6025590005c0804efb00dfe880dc23af000002021a4c00420803eb900104880820801d7b010d948078080122300d5cc805c020044009a6a027800862ee5a4001e08ac02500007080186ce1a0000a08041350006fc801a0a85ce5000008802808074e1012a68803202a7e40018080356f02daac80280800b1b0051848426037c38015008027e303d15882420adbdc002a05c120000c0acb26b000008804808179290000b880960831667000824801201e068003c0caf10000a095559100000c80080ba734004678b040005a080b15b003f0c80541011e400260ab95cd00000880248116f00064084d7490000d8801e081e5b700024c80d4d81c240058045e4c018014df240062273850001602787c051c08001bb013344808a23f0b800cc0cc6600048d193d00044,
  0x800167198d74803c0800e170047c4802c0820575000124806a38ab8800600800e57246198803e0801237025564814a16e058004e434dc4005e0800bdd1e6f00803808002a101649080fc042f380048080ca4b0045688046080366b066bf4804208121cd00070880540800a99034050804e0800cbb322a04807808040db000444800608748af0000488074039bf0002ec71604008a08006d3002fa0800631443c000808006f708291c80520370e001460802ce30a3124805201f110005c082a88d00080880065bfb9400042c7e1c001a081fc15000230809a080377f00044480b482c80c02f4080075706cbc4801204d868000c080035f34107080260801d63006bec8006021328003c87fca0005e08007450021e480a471fbfc011e0830db5000120825408007090f3b9880d6081bae5001104800e0802f41016b5080c64186c40028266934002c08028130c2cd4801c0d28f4001a,
  0x60bc7c001e080637f0045008014080077913716880a0080002f08001756905b9006e790e44001ca16934002002c85400a80835cf300014c804e081cf9f00057881bc0800287a08560808812345001200bfb50010a0806fb500406c80a0080952d00485480060800a81009ab080320800503002c248018080bc330027a480b80800a1302436c80240800eb9004014803808020e700d994801c08010730b5344833874a65c000a3c2568000c0803cc70029a080720ca0ec007408007e100916c8030081627d000454806a080026b14d420800606018c0042080349d006450806208006493c2c8480de4f3490001e04dfbc00d606c37801e80804db30003b8801c080016708001750ca9e1010290ed2400321257e8005e060e3400263ac5500040787d10006e4dec1c00942486f4002612bba000040805a7701765880b403c6f000c208064f900034483889efc1c0048,
  0x18316c0046020c7000180800bb7039cc08002196744002293787800183fb6580024080055d100980801e77fff40032292a60002212d9ec00781d8014003c080521b00063c800c277ac400306a7c04004e45a56000b42b1cb800263d0f24004c5f8cec00e431083c005c080245f001a0c809c080332b00b6e48016080296901f470804201bc84008cc7bf7c01500800a31047354802e08038e100cbe880c20912e35000044806a08001d3185100802a11a03c001e10aaf0001208594bf00003c80ae080552b002f10802c3ab638004008006851b2598803c089a7c9000060804e02f814001e08048010126d88032081340500071c808e057a38000c0800067080006b0795310096c0441c004208008414fb780808408002bd13a2f880bab8e7bc01ce0800f5b000e88803260fa5400f0080928d0021ac807808017d5012b9c807c,
  0x2662400540265b4002e08016b50282a880180800b5d028e48800e64291c00460dc800001a10b4fc009c08006c500445c805e14bfc80030c1dda8004e0ee85400c80802ce9008a5c827a136e4800300800d8b0225a8808c0803dc101c1e084f208220db00014c810e08003a10065608040080021d6fa26080420800529023fc4800e080015d08001af024c4100300859a3b0000a08028081b97f000690800e08019b500610480220524d0002a620c640014084708f00035c801c0802b3d000dec800608014990019b080180a50c0001e082320100009c80180808189000324803808025270025ac80660800f6b012278801208000e30154c4804c080091d05640c80366248d0000e08330c00a82e25d40012080e33b00062082280800515029590802207edbc003c50244c0078422a3c009c97395c03200d550c01561003c001d408021e9002918801e0373340030,
  0x2b02b4003008003a100c38480a2080002f150090800808014e30891a0801011e800002401abf8003212e29c0040080957500138c8024044afc024208027b30005f880041d5e00005a16dd2400260800443005500817a080f0bb000d5480b408016a90c122c8132080275f021ec0803a01f5b4009c52b6fc0024156edc002608002bd012800804e0800b9905c1d480b408057c500503c803c08050d50217dc801607f8a8001e080011901716c80fc2369ac00360800445156b888002088e06f00006480044672a400a4083c82d00031c801e0800eb71d4a1880282f0a1800660800e21565af484da0445380290080bb1f0096e8800a481d1c000c222144008c0801ae30a5d84800c08900c002e08007cd01ff8080e05d7ac00030151760001e033b6c000c0809b1700046c803c08196390023ec808a08006b9154280803001cc600016080b69f0004ec808c,
  0x8016e1015604800c0983b1d000014804608016150169e0803e080ac8b004ae4805a080244101cf30808808081df0049e0803e2a5b8400580805437002d54800e768538004208021b50042ac80100816e5b0000fc80d2100002b080006d1444510272080032b00aba481f2b34ce8002208005951e6bac804e127578001e89d21c010839c9b400e02633d4001808003cb0c12d480dc0803f5f0005ac801208002770f0c3080185bc56000e614c08c00240815df70000dc8058080405d002eec8002080154104a12880280800ec31108c8803609462d5000024804405bf9c00763fcbb8008a08046390041f480067436b800060909e1700003c802031c99c010c080142f008e4480360814b870030d880240a0f5004460319dc0094082996f0000e480c849f00400120805c2f00e6c880360801b470c67f4807833396400a801fbec02887123fc00762196600042b61d140024,
  0x80002908006b908bb3d002c081d8730003f4800423b0ec00325a353000464743e40038080737f000fc48010080038b0094d480140800c2f23e204800a080006b08001c103bad900208666980010415968000c080510d027f60801e0801a3f0b9c1c805008005bf046a14803408001250f2c1c804801a6f4000e080002b0f4f90804c093730500001880ba0802acd09162c804e0800347080049d006df9002a24d344003608009591c5678800e2f6c2c0040080be210003e480a25c40a8007808028df000648803608205ed0000cc802a3bad08006606645c00486397ec009c01f98c00f00358a4008c080036d0da5ac844219d1d8005cc72a100028055b600008080884300037080ca080981500519c80020248a8003a080ce470010bc801a0352d0002ec8090400900803b9b04311c809208154430001d0802808007b500af2080784dca300092080074f009a4c80c0a59d9c0024,
  0x138e180022241d3400320800047080026504e651001c0801c730e9e9880a808000490bfbf8802a0800f4f0171cc8026080174100d5e880120813019002b6c8028080042d7a43548024129ccc000608000a707eae080024406cc002a0322280028032da800920c83d40052080035b00543080fc619bd800fe0ba3ac5000004806a2b1b080252080008354260481760396f8004608004a3005ed48020034844001e080204713a5d080060474dc001c64383c0006080003d08000fb401941005008005d10089608076080016701a3348060080109300c2dc807e08004fd022a288050080056501dd88806c1d078000300361a00054a8ae2800a6080002912dfa4803c080582b0309e4803608001919380b880540857b7b000060805c1d5da8001624c684002408d06d5000084802a0800b29626a6080140820add0006688474080310904baf0828e0800c25014f2c80ae26d5380046080120d393da4800c,
  0xabcc0002c0819d17001288801e27492400b2080033b0ffb2880842132400024080038f0233e88002080003504a5348010080007f4204bc802a0a410000de0893c4003c080076101fd34803801cd2400ac082570900030c803616e0a8016e08028ed00d50c83decd500002f608010e7003ca48010080c6130001d4801a080002f17ee4080226f1a04001e0802d89040d40800608021b3000dd480085a40dc000c08190f30004c4804008037c9002fac80080805afd00041c8066080e08f00017080940824dcd000108806c0dc230001808000e5049380804a068294002a080049d02a0f880125f61040066309968005a19e77c000c0422b4000a0240d800fc0800035080010f8c90d1005008017d500c6d0810207d714025608003d7b119808036257dcc004e2066280044080d7b30007d081d872dec0018208029c3000fac8060080266f01a67480400243fc0002,
  0xa71f60000c080100f002508801e080031d1e21fc804e08003010bf0d080960338ac005a0ac0b0001e0a90d40050080083305987c80064c85f800d810a7e800ac080094f043f20825e0557340408080d45900030c80b4b7069c0014080b92f0036c480120481a000060218fc007201ff10009608eab3b00001c8054080043f3a8bfc801e0994833000020803a080982f00387c802c1bc554002808023e304c31480081c54b4003c73f9dc0034033384007e0cedd8002a080b9e7002cdc8006080132704540880e61aa8d401e6080045505a6a0827c17bcb800305d4d98000c08393d900005080160822ef500069c802008020a1002f5c800408001250421a4802a7122a8002c0814a4700289081622396e401922364c800700802aeb00148880320e6cd4003c39175c000c088c2400100800a63030e1c804408107c0016,
  0x259bc00021527b800060b77dc003a0801979004b4880ba080003b06c4a480060801d3503cac88050345f0803ea0806c65004684804c08059e900603c80540a2426700000c811a080141b002b508018080019914ebc0802a080020b9173dc80080802113000acc8036080035519dfb0801c8618e8002a1c145401a02bfc3400d608001af080048b01a989006204739c005e08f8b490000188054c002d0003c08035bf0013c8801a0572a400a0080015d03540c80600802e5b094494803208003b332f8c080700800ffd0028208024080a2bb000198806e03446c00d217b28803180801b310b759880de082069b00098c80a2518ea8025202055400040800241425814802a08000976275e8805008050450064e880120800b152c1c3480280800f31112fa4803c08001912c640c8038396f4c0010026ed40006080a1050012c080a8080085fbc9d308048080033708d72080ae08000b5014c7c80500f9c740022,
  0x803cc701701880100800cb50022c880380800d4f28ef38800a23ed940032080038f004ab0800c080181d0879e8803c080063d0ca4c080120803847000ba4801e08011c500122080400803491004260800603cec4004eaa01a800ae8abe740048080910300024c8006080013d00c6c0800c977268001e093464d0000248062080641501eed8807c15df5000440807993003a7883120d11ec009614db7800041be9100042080483100cfb4807258309800d208010c1004c1481320800959712c20839008007f700e4c08020080e97b00110080944a2608001408001010f7850800a1578cc0002023e780010080156500946880321de3fc002a02b340006608031030019e4800c0c61340060085b8c10002bc801201fe380010080069d0029e8808a080d8d700831c80920d63a0021408000a308000ef35e0f90008057808001e244c3c009024bb64001e0415d000fa,
  0x80061f4df1d48018080085104ef4c805e080253100af80804a925f0c005a0807e01010d18804e08005db06d09c803c080029306bd6480ae08010c100cde880cc08017b900317080040800617330348806c0803be3059d3080480809751003cc080380801549003eb080425fa0bc0012d0d7c80100080320901ec78811405aa8000d271ca540050a310cc004c01cee400a2021ba001b0080006708000830270010038080016104763081c205e04c01ba0812c2500334880140970251000010801203a3f4003a082bc210002e8803608206630000e48020082660500014c807e08032cb005c3080120327d4000608001d3017600801e08002d7a45d9c805e1cc27800fe080032b034b04800a080269b0ed048800c080031d080059900dda100900800e090323408038080244d002ed08244089aa9900001880e6080aa95008b6c805a0803db50061d88064080417b021180802414ee48008408018130a58d0812e08083dd001c1c824a035ac00134,
  0x8009e3011ca08006145b54005c0f15bc001c1ead3400020801cf91afda0801605370c0044080373f00ab1c80280802033035e14801e1306200014080c3e3007b68803001e208001c080279b05b26080540800b1b0114788026043f1c006608e0f23000020815c057d7800fc2130b000c6080a07900051480160804a87003f18806c05cee000140be2f8050a0802a5f00094c805810000431758b4805a149a00000e0800e090257fc80700975fc000e3eb3280096386b1c00421703c8000a081c62d0000cc804e080023b02a1388024021240002a0806f0d0004ec80180800293080032b008bd5001e0805c4d000480800e07766c002e0831319000918800e03b804007c08011c530702c801a0800985071240808e0800fbb031efc800c083535100069c800608002570ad580801e97edec00b60800137052fa883e80c2cb8021602523c00149db0f40024,
  0x80a3ff0002b080480801e490007608012873dc4000a058f38002a08029c3001614801e08003590566b8805008383d5000098801008004cd7ba278804a28900c0036029858001e0800c5f00e93c80cc08023c5128134844808000f1080017f15993d01dc0805f0902ad04805a059ab8000a56d7d40072080069d146970802a0809af300030c8036080191b00c6f080380a6720001c08001df51eb38800208318b3000064800a080023b08002e3046231000e30446c001c023e8c000c10c20c00d8083632f0006548030081fa6b0007ec8002080946d003610808208065fb000bf4801e0805897000a5080141a7a480018080102100bf78802408001fd029f9080220986dc00061daba000841148b80084080014b147b108032080d283005dec8006080130d021f20874e0800337468bc48080085dcfd00003480a00800c0b246a2c803801b2cc0060180bb4000410e3b4008a04543800080ffe380004,
  0x8006f1035ac4802208000df08007cf01089100180801147003f608012061a940012da18b8007e0800b9b0050c48096c09c30008a020d540128cc054400880801145001e54801a080162500ad488460036768002c08000b5080017502a7f1002805e4a0004e6abd2c003886e414000a080001793b7c0806007fc80007e080dd0f000744800e08014e30025b8800408002f5d69860801a02b474000a03e658000625119c0026199fc00072d7adb4001208014d50017488036082b1ad00005c80240800053131e2480760800b5d018828802a021f84009009ce4c002474aedc00e40d511400480800e4b002094804a33e03000247cac6802760bd77c02701a5e1c013616569000f80800eb117510080100541e0003c08022db00c168801e0807a230001ec800c08009f7002f1c80480ad61c004e08003dfb870b8800c0b60100230,
  0x80194900780c80cc0807b2b00d164806608001a503042080e60800e570d837c8042083df5b0000508004080307d0011888044080011b00ee00808412e12800040f53d000200810e8f0002308034080042509f25880300816efd000168801e07ab5c0078080f52900030c800c0801b4100feac802408003711c47cc802408f7fc004e0800be90ffee880140803215002ff08010435cf000068e3b6c002409a86c007266763800540378f00036080a41d00a314806c40f68c000e080041b0aa1d0804008011c300171080380801597002b00800608ea07100001480180ba2e9f000004802202b68000540573a8012808137b90001888798080ce99001b288010080010716cea8800e084b7730001dc800ab959680030080049d0038b8801e029c34008c080035f0274ac801e08001c908002870464d900ae9dab4c00100801c4b0125ac802a08057b50028088006080f1b7000534803218d898002808000c706a8a8801a,
  0x27980003a01efb4001e19983000b60c19c400280801ea1002c94807a08909df00002080f00365c0023e0800b8d054b7c816a08018a7009dd080042adae8001e27966c00240800a61a6feb48002080003508002931eb7a100340d5198000e17fcec005408061cd02383c804cb3fd24001a08004cf003d7880d0359b6802900883df500006880180800191056348801c0803229076d4080980801145005f90808e08000bf076cbc808a1b30600050121840003c08006d9008678802408001a3010780800608099bf00296c800a0e4360000612609c004e0800a31083208800c8b8c60004409f891d0000088010080033d004668802408018710a929080d208002a500eb1480a20418080164c43c00025808098e300107081ce5de33c004e080139f0066b88016080013701fcd480180802e01013194806e025ca000d8a8f250002a4bac34000a0238680042,
  0x9c78c001a0bdd9000820428dc00560802ba90022c0807c08004074f86a880fe05cccc0262a5c708008a08015bb29ccdc807808008e1006234802016360c0102080103f01f7c081060800f2905d02480385ead5c00644cfc2c001a026e280004080031d016d4080a20803d21000564807272e7a8013a025e14006ac5295001fa080068502892482d4154314001402eec400be5e41f00024081a50f000528802a08008bf00267c80aa08025190007a0808a0800da3010e648018080be93000d3c806c0800833001c9c804e08007450395f88052083110b00006c805c01d294009a080089f02554880480803347002c88813801eeb80012080329902376c800e231958002408001510fbf90801802a32000248ca118000c0800119080045503454100e2081e031000f84807e081167700030080e602ca0400ba0800e9b05e9c08058168e70021e08031ed08b484802a,
  0x20a28005408021e9002fb0803608003c7006d348576080004f02e56880640800acf014cd0804a025bf400460801d23005f7080120e6f4c003808007090669c480280800dcd005274801e07ffb0000c0800a851a48e88068080023903b4c880400801da51367e880180941b8007e080868700024c804a08190f7000148809c5bfaf000ca09900c002a0800043065e68801e080033d0c504c80120800a130ea76880540804e9100084080600806803015900804e0800be9029fc4801408383890005a480160c1c500002081b39500025c807e080b41700671081ba08055b70112ec831e01c1a00192080295d01703480fe0257c0001e080e95f0018dc802831cddc0030021a44000608002955c59c8800e0cbcc7d00000480240cb6bc004213b560006c7ed79800d0081e3a9000348806604290c00082aa3640058080ce0b002c3480f20917f8012cc1a020000402d1f8017a,
  0xf446c00520808c6f00acb0801e080082100483c8042b3367000120802a9d00054c801e080035f045ff08068228d40003a080035900713480123fa1b8001408000a302480080480662b00016080786d003a7480263fab3800160d3d94002a2bf3f8009c1d9ac0000c02b008004e08001eb00d2b4801408e4b7b000014859a0804d3300095080364d73640022044b80007e0817c150005ac803606f94800240800233713cd0800e08073e700284c8136086a8c10000a8800c08008830551d0808a032c4c010408000a308001df054a3d00a2073ab00004080335b017a78800244807c001e08049e1002968802209876c00ae080eec9001cc8800c08013070352508104128d88000408024b5014ac08012a5719400800a9574003402b71c00320274f000160836c2f00006c800609a5d8009e08005fb02c62c81780801d1b0053f480360d9b000074,
  0x828085000210802c08002390090b8807002bbd800140801297003a70803009643a7000010801604b834005c0802b6f028bbc80f01a4cd400460904e000e40515b8043208d195f000024807448551c001c04e7ec014c0800737b90b0480de08380ab0000808070063360002c0887b2f0001288078080018d08001b705c619002e088322d00008480261bccd000100801a3501d61080909da4f0002a23228400600811953000c6c800806de64002808fab7f000024802a0877f8002c082a91f000110802208002092becb4804808025f90032648032032ed800d208002ef346cdc801e08007eb006ba880c60a6b74008e01d790005008000ef039710803608001cd00efa4836603656800540a598af000010802806e940000c081acfb000168801eafe2f4002a2b1ec800140805e1301ebb0804c0811509003c1880de8a05ac0242080163d008ca88060080df130012388102,
  0x8000ef00fd2080141f844800584f9e7800140d1e60005e04bd44000208001392ef82080300786800046080085135c5ec80244aeadc00720709380050062288004e080756b00814c80220d6d28035603167c000a0803f670003a880024cea3c001c01c47c0018065dfc00380800581007cb48034080178d0033548036360558002c08018c1006e80800408043390050e8803c25e600006008000713e66408036080008b15906c80420801fe1002eb08032080013d00d484802a0800eb115f298803403ee5000740800907005f9880420806fd700dd3c801208011c341e52080a039c8a0004205c16c00ec9cd42c016e0800c77007fa8853a03151c001808005b318391480d021cdd4006850750c000ac13200002608008dd3d5e2c8016080285b089c288042080062b07731c80260800d8b00a498807c0800175066b40803c0803ec900fc48800c,
  0x804f250018b8807c08017f30424b0802c0db02800b42a9f1000a602658c000e08005650d7a88806419b120001a08039cd000c2c808808265810006b4805008009c701d84c802810b12c003602dfc0001a08035dd00f32c800608051a3032780800c03ec48018c080119b04d3b0830c080319f004478805408002334f7050803c0807a590008688070080063d09df988008080ba1700023880160800b8d051abc80369d8db00002415d0c001c0801df5038634805a1cfc20000e080026b01c9cc808e1234080212080681701e0c481de0800089080011b132439001a0bf4040052080194900465080021c480c0010080003dae85d48042499ea800420800ab57e19a4801808193bd0008c4800e2982f8001803f478001c03e850001e080039702dd5c803e08cccc5000068800a0801a170024b480244aebfc00660802011006f9080e406bda803fe0800f6b0e42b480401c53b40006,
  0x8003cb0053cc811a080096b48e49880220800199009e4c8014080100f00770c80180804c210017e48010080018500c3e4800608005cf02acc080060800a6f05760c80660800bc300196880c00800b0301540880780811813000978806008005570679f880143b669000345232d8007a9ca5ac00fa08001d303abc0818c06b148014a1981ec017c08005170e293c8034bc44d4000208002e70278f0803c08058ff001c58807c08008bd03b64080020824df30001f4800c080519702a86c8028099b64f00000c80e60800c0703e218803408000e3046620802c081e9670009f8807010002771441c88012940efc008c08011e700b78c811e192cf0003c825a3801764511fc0024086850f00007c81ae0806ee300157880426ff6e4009e0800e09003418842a085d98b00006c806c080081551c6b480200800c6d0014d480a60800d85033810803c5c0238000808022f7032df8800408007cf8388608098182330009463eb980020,
  0x82b92800340ca3e0000208031270005cc802808224b9000f54801a04431800c61259d4001608000b5390120806e124c9c00400209ac0092291b200084080187f04b448804c0d650000ea490374000c08000351ba0d480260804bbf0005688060080336b0004e8804214240c00e4027f9404f80e800400180a9e0400ba1e1ef8010001c9080030bc1a98006e08c69c004c02a294001208432730000908044080013d04b848802808001e748d848800810883800160800175037cbc805a08003130bc958801206f954005408004c700e9f4805a0c4c680008080842500c5f880521056fc001e0804fa9003918802007d82800940800c7309a3b0803c438978000809260800cad01454009e08005ad058d18803002beb8027c04a26000d00802eb703054080201a1e00019e03fdac0144,
  0x3e724001808003c703987c80780a7b8c000e0528e0001602c13c008408018eb00384c8002080157f001dc880ba5ea81c00769724c800200806193001ec883243a45c00348080443b022e1081f20c85240082076668002a05f3c4001e0558a80054108450004a0801ff308d0c4804239b39800040800949004f50800c0800f7f00f37880440800529002f50802e08016bd000e7c801e6bfc2800240800f5300e550804e0802047011d9c802a080009701bc008030080179f000c6080060801acf0bb794801808003fb9927fc8006080031da184888020080051b0184e880720800de51eea64802e0434b80062080c37f00090480160827859000618806c0f759000e008fab0013c1a212802eaab1bdc01c8037c6c00ac08036e3027fcc8044084ebdb0002bc807c0803edb02c034800ed51e8000227cbf8401681b737400ba09d9980098,
  0x802309000a8480060d52900010081f5370003f0803c080181d00394880ae08000df41e38c800e08040db0063e080e80d6d1000d808099fb00096082a8080009d0800359021f710304d237f800ec42e81000360803db500536c802a04ea3000040800269005fe88074089c4e700008080120800bfb0014e480280807d4d00150c800c03d1f4000e0351080034081361300195080300800b7b91c2f08078082f54300006080ce0801835002fa4804201e500008e08074dd00414c807408069d300188c80700800095562584801e085a9530001e08020080134309946080ac3bb36803200a89ae1000008818cd1ad3002b20dfc3c0012080655f01fe58803c08031f7003310804608002e739881480245c71a4000608030d1027ab0800c0800f4f036798804e2ef644003c0802197004344803c0800071080014b03ad7d006208002575a1c788022081a9d50000cc80480cdaac000608000c1473718804e2a681c003608001eb7fcd408012,
  0x800d213ab468806c082f281000690800c8156b8001a0847fcb0000d4808e08003a900ecb880d4080062368b060810212a7140022080160f001ff88012080b2010007d4800280dcb0004c0802485007c38800253887c0118083cb2100009c8062080335b000e6081c20804d2902c20482b29cf06800344d88f000c821c0400046144264002a2014e00126080352d00054c8006080025702e098802c080006d0d963080b80dc2c000300809a1b00366080180b47b0003c080205f085398801408434f30004908028083e1a90000c0805a03ac2c00ba080045d089238803008004ff010a28805c08032e9000a00801206092c0096033830004c080c3a7002448800e0801e07002da481420800c070250f88444080061798bb9080ba02a9b4002c979f9c00300930bc1000014800a05faf000440290f8005a08a92c009c21ffec00b40ad6a4003c3a259c0030,
  0x809409004ff8808a0800337009f24809e5df6c8014257105c0002080085d00637080300801af3002cb0803a0801ac903f8dc806608001d3080022d00b8b10018080041909c840804408089db00036880240800301006290809a080048101e33c80a2080151709f2e8800e081918900040c80a00d347c015808134ff00013482da01d1a8007e3a22640212080047f00be188042080253d00d8bc802e08003a10065b8800208005cb0dfa54801608023d503034880a408002771be440801803e39000a6080199704c6ec8056080089f002e78800a080010d5f01fc80720a3e6000140a8786d00000880a008069df014b08809c08002930fea00804408009fd2665e88024080d8550012108024080476f0031a88022080011b08001a503f42d0036082cd2900076880ec0808edb0005e0804895dc10030c0811ed9000118849e080239501b55c801c0802ec3019f8c80122cc6a000060801d390570b48054493c8c00022e41680022080bf330001d4803208005c903cf40801c,
  0x852a87000174804e03e77800205c88f80042afd05c001208048a102849080060800fb50023ec802e08000110e6b68831a085982700005c811e0800065029ec8806c0810c790003608024043d5801400802a01027a78801ea3958c019008021e500525c804a152848001608001f30b2d04803610d9d000180803cb50004e08020080152503a2a0808e0800d4f047604802410d76c012208123df00413880360801b310020ec807e0800ce300c9b0811a084d1a300010480521bb0280102080030501a70c842808001670185cc825e080048b05fac88004c0fd20001a0899ca7000064802840482c001408000c7135d948004080153701da848012080508003c08002658bf350801208002f9009f9c801ea92f900030080005905a9f08048caecc0000c076c68003006de48005c080667300a1f0804c0845697000048801e0e0d84001a0802b4f009368802208006cd03e694802c08b34c0082,
  0x2e5d9c003a1466b800841111b0031a0803e33000584827008006830a2394802a080f175002cd8806608001330106c4800a072108005a06cbf400240805827009e7c800c08025bd0024cc801208008ef001a10811401a86800bc08053470163d082860a9c94b00000c8014081395100025c800c0801eef0ef61480180806f0d00061c802251d110000c080285d00205880900802d610005e8800606a98c00542713a4010204d0a004d002ae8000220801d9f0ecc7c801a081e3550007b880128fee1400581e1284001208005510442b0803808003f10606a0807208013f905b2748004080077901035c802a08000b33db1e0800802bff0011a02f8ac0064080156700ce1c821c080062f29a4bc801a0801433002fa880642990a0003e0802a2f001e348064081267f0000e4803c080115f03bd8480da08001391aa590803608156010003c48012b4f6200016027d8c003808013af2243548298,
  0x6a074c007e08001c10800241042b590008082218d001198802a04a074001e23615800b408000c70c4ae0802213d064008608007eb1d555080e20a5b9400562f1f20033608010f30d3024801cd64a0c000827c2bc0016076200005408075bb000c788012084a11d0002dc802a08014e30487e08050080007f54a64080181a05f00018476320004c01c5d8000608002810cdd1c807e08105230003c0801408006ad002558802a6cae74000a47af3000a22073cc01dc080108500238c8118080069d02b2b480667f3068005608000f13d2cbc805a99edb8015608040a301f5f4811a2f3d3800280369d8007e050ebc0092024db8013c08000ad080011b0600910030bcdab00054068fe800061d6e5c000e0a09a000780213d0000a080102506d9ec80320420c8000616b22c00900852993000094801e5cf9300012,
  0x50cc4018e080350900466082d608017e90c79cc807e083541f00068880f008009f7003e68800a0800c6d02d4d48012080057710f6e0807e08021e9011e14805a0800419066bd080500800a63002750800408007bb05c178801e08226810000cc8066080100f07d1c0802c081c1cf0000b880e80a138800c608000ad080025903542501620805a2f0007c88014048fa000ac2d5da8001a02e784004001f35c0008cfaa0c003a0681f000fc080003d517fc8802a340a6401f408fa2c000608002e300ded0801e0800e3519652c800a0801e95000780800c200fb800924d2a3c0054030f2c01cc08004fd01178480081ba9cc013608000e30109c88252052b6c00180802ddf0256bc804208cc9730000908014086b35d0000888006080024ba3c334805403ef24001208244810000708088083baf7000060805c1d0948000c080130d00331080940800a9303e14882ca0800e3b0019a480120800fa103d9b08066,
  0x8005cb224444804815e054005a08098f90002008030cd50a000849464f8003008138c7000cf880a0080236b09f3a880d4080039700a5b082940818e630026d880060809e6f00083c81740800fa7032b5480041a6ab4000e045e900040084acbf0000308030086e7b50000f08012031914001e2581500024bc8ea800061d02a4009824a5dc03541f652c001c080232f042e7c8008080037101ef648030080319900252480280808ac700857480060803bb9001620804e026b1400200416d4007e04ca18027a0800287026b5c810a164cc00184027408005a70914c00ae08016751013b8803c3011d0000202915c00060803541015220801c0800071080016f081d99001408000d3045340802a080006d08000f10c524d0018080086901a44480d0081ec7300009c803802aff4025002d03c006e080007f080009504259100280802ccb0014a0801403a408001801dab80046,
  0x81d3770003a880140806ae100788080344a3508003008063ef0007c8800e0773840060080263b02dbfc801608056b10002d0801808014b700648080cc080008b1b6fd880d40413c001920804799005494817a400d08002208028db0025748006081f42f00016880480800653014328800658e354002c080910300a90c80162e753800367e69e40060170484001218a728001208016f716d4248018022104002c7694bc001801cbdc0016251fa000300817fdd000300801203ba9c03567c847000b8080044f30c54081a0080138b00ce8080040800b0300a308808c2c25a0001608059210005dc80140a562c00340a2a5c00263d2d180004080087100abf080427a50bc007808006a3a48fbc804e0801537005f40809801b670009a0801085003fe480d208cf9230000488090c7d9e80156330e64000e068ad000040827d630000d88002,
  0x8041930004e0808c1fed1800fa08003a968558482c60475e803be3dd844001e0801a03022dd0802a0860ee30000fc800201bda8006c080481d0011208012080023908002570197bd016808101c9001dec80120e642800460800b65017364802008033ad05353480d014223c00142270bc001073fd4c000e073b08000c08036310231e080040800e6b04213880420807ef7001eb4809008ebb8300005480124323f0002a0802d4d08c5a481a40807fcf0013a481580820c450001c483b24186e0003808002f9068ab0802a08028c10022948030060f2c0004082298d0001ec80500caff400360a9da1b000008800a08053db0007a4808408008db002724805c0830ce500009480300807fb50035fc803a0800a9f4e1d40802a080002508004a908d325002c5a259c009a08003df08005cf007aa100a20281f4002a084a2c9000228808c080ecc90016f0804e09545c000c08015d724e4bc8028080051715c9cc801408001b188b95c802e,
  0x8001010800115011671001e080096b0025bc802034b4fc000a0446a000fc080061f0035288030070d8800123e69940062065660000608068b100097c8036080966500042880180a3dc800420800f670010ac807008000ef06543c80441e2eb4005e080010f109b30800c0801c55029b3880566352f400b46d379c001c080c56b001494819a081f5d300170885283a75d8000a0c5cac004808010f10022ec80024c1500000a6242dc000c0800a9700ebec801e01999801345e2f70003a080528100c8dc8030044de40042080ce7b001bd8804408edeff000010801e540b5c01480810f79000c6c800e0801e3d0264e8803002f858000609b18c00420815647002a688028080114542ca68808c04ad1000100806ebf000870809808cd4000600802417074f0080180f91d0001c0800cb51c23488048115a28003c2e7a90004223b68c0036,
  0x80a5d90001bc805c08ba9b500001480cc6e9bfc00b2080201104225880384b2b18002401b4f0000a080008b08001bb0409ed00961976d000f808005152db12080fa02463c004408009f5b0bc4c810c0259140470027f1c00400800a3d002e44803808001c100d3dc804608000c101b510808c08008a58110a8806408074410010b0800e04421c00160801aab06c4f88014080d7db001720806408008ad009ee8801887a968002607883c00763f5bb0000eda1cc4000a0800755021900803c03637800361c3b9c003c080206500edcc803e08064ab003e0880040821a00012080023b01e9b48026080001d11495080040edd08001e080109d00356480180449040020080bee500161c804608136b10000f080180800685518040801a080336b0010f480040871f230001bc8054037b0c00e0151f2400240682ac00361d8b68007652c2cc0104524fcc0622,
  0x4f58800840800fd9004f70801e065a1400a6080247d06eaa880b0c0c51801c00b6d1800080b18780046080014b0177b48014100002f330f7c805808015d700633c80320820171000250806a08096a10046d48102c584e8008408216ef000090802c080a6cd001528801e76618400960800b6f09edd0802e131b5c0014080047f07aa8c807c0fae6c0236055ef80004080059300c240809808085e1000910811208094e700759c80740800737044e94826e034fc800020a71a4000a08028ed004ad0801808013673ea360805c089aea3000028802808000250d3ab88054023a3000380800059157ac08018080161b001370801202423c00160ae840008603892c00400fb4e402dc0f18e40060130d940014080142f00251c8066081069f000278805896bec800260b47b40006080bde3003a408090080020b080032901f821007e080214f0021c480600812cc0094,
  0x3f54d8002a08010a315f84c805a08001250cbe80800c0d97b8004205982c00840800e2f0047f4804a0803cb5000d888276080ab7100022480460803b230680d08036163f440066080005304738881b808002770073288048daa6c8002489d9700016166fd40018082b5830009cc803c71e5840006457d10005a02fc4c003c40383c008a0403b0001a0810c19000cc480d60806e77000210802c08004b11d0af8801608009f5002ff48062080135708bfa8806a08056390004bc8018080015d00bd8480242f36c4000e0310a0001e053384003cd6ffac00940800295185fc4802a080025913d250803c080554f000888806601bf9c000604c0e0005a08005bf0a592480d46fa87c004e0800d3f09305880820e838c02826d60e001aa0800061080018d06f625005032fd14006a080876b00cb888014c00c70006a0801d6900344480fe0c7ae00024,
  0x801a3f08ca448012068740002a1b710c003001d4d400b41c807c000a080008b02cb5080020801981000c2c801220cb2800dc080035588d5b0804808008bd008820804808002510cc4b08030080046300afb08062080f65300035c8054a4bbbc003c0806467000b148012049618007608003d7005d0c811a0a8dc8001a76def40124080079f06a64480720706f8015c161df0002a0801f9d04e75c83300e76e4013808027b306842480b608dc2e5000020804e2d790c001e0801499047ca8808408149ef00248080046ab528000e080058f004aa4801e3961a000ca080080f02aa74801a1a8c18000a084aeb70000b4804a08052450009d0804e087ddd30001248010052efc001e029b68006e0818b2900038c808406dbdc02a00814053002e6c8030080008908000ef0e702d003a0825b130000c0804a02d6dc019209e95ff0000088022899c64001a0809ea10020508004,
  0x800683003864804a922fd8001c08003c73a7a00801834c350002c05e14800360800c1100f0ec80dc08007b5008d3c80b6794858018008015b514db68856a3e3074012c17e144004208001a300c69880283b3f58001e09eb7400140d0afc0040080010701a37c80081a909c00280800b47022314808008026c3004574802a080089f0996d0800a245db400060367500036080378d0016a4802a0d143000189be2c0002a08002830fb7fc80200800a990810ac80587ca9ac00140801223009754802279ce900024755238000e08d8c1d00002c802408003f16b77f4803a0800233064a108018081497d00144080fc0aafb802d6080033d011f1c8192082473d0009a8803e0800ed14b0f2c8010080011b0233348050080c2bd007f6c80ee354a2002c00800fd1047020800c0800b5d041f1880960800dbd0205cc809a0800dfd052458803e11ecfc007c080351d01c1648008,
  0x8003fd00bec8801808001c10111a88030083e37100013880080800a97528398800c61fb400010082e1390002a080aa27b6fc001641f820020a0fb3dc002604a7400012080002b4416c4800a08003a9027ac880147d026000664b99340012080b17f0035b080240b1118001c0800529005f70804808189290004e080320824ed500021480062d7fd0000c0804ec1001708805a0800fb30017cc8012121d80003c1bdb680034205f20003c0254e80084ae486000780804c33031110818e0e87a4004201f030004c08001c9009078803808016c3109348837e948ca402d00800a810047e4802e0800dbd0251708008082998100038080180b5370000646b32c000a0810651000db080025ec50400040800f67002f6480249b37b400cc03144c00120875e83000060806c08009f50467588066568e6c0062104fc80070080139f0656288006,
  0x80e969000ab0803e08f21c0010026d54001459dbd4001c0854a0300006c807406748400360223c0007e0b6674012a080048b08009a30030f104e80800f7f06f2e0800a0478bc0006080067f76da0080560812a01000104801e0572d800040800e2f014bb080300b9a9000a2029dcc00f8080297506b67480300800ad901ed34802a08008e9172508802e081e14900027c80ba4cd2080026c6a81c001608038dd000480809001f0200038081f80d000070802e089a07300003c804e080015d1f1d4880560801e8f0e747c801085686c00f2080be070009f880840813adb0002c08006080010f0101448022090ff000960800745034014806e7864b80088080017b080025f030319000e12ab5c0046080904300093080546a4238009608002dd0055bc8002080341900084886b25e10f400080803ae10007b4800608009a9058ac8800a4d7a2c002a080006508007d303b791002608022850048048016,
  0x80027701728c805ca21904009c0800137027bfc8036080510700ee288012081e5210002bc8084080d5b900029c8168087658f00005c813e108dd0004002cc70007e0800c3101d13c8030080010f0a8bdc8038080121f0010fc844808001f3a07814806202b5d00010080259306aa70801e0656ac00540800cb907347c800e08229f30002f08012080074500508c808208041f90016f8803608042cb000aa48102080074b0762d8804202a4ec005408675ad000054804258bfa8005049281800280808d5b0006d8800c0800175080026b013ec10026082af790000bc8060080152b083d04804e080033d1add288048b71a780162023f2c00104d75dc00060805777001ab8800e08050d5009b548130080046306ceac80c8198bb400060818e6f00058081902750a0000e0801e3d036784811e08344c300004881340801c091b5420804c0803925067ab8812e046d84003c080bee70010f4800a08002814ac5e08002080467b000dcc8046,
  0x9c2397000018801808014b72b0b18807a18c464000a08009d907332080200856ab5000220803c0805d3d01aa58801c114db0001e080246b00e574805019ff640016080e6f30038e880420803497045fcc8036027be8009801b598002806b388004a0800347996ea4800408146a500339c8096080004305c730813e166a3400a8081dc410008f480ce08009a3012ad884d808011fb00a608803008318d70003788012080013901d2a48018098fefb00000c800822fbf4000608055270053a88084080ab0500208080582efa10000e080a6c1000b8c801e080179f000c38806c0803b71000460805e44c9f400260534c800664f573c0088080919d00dfd4803c08002a101eb7c800ecc33680004080052f0056a0802041f5a0004610f914000802a66400240802f2900165480a00805d0b0064d480629c3c88002e08024c5024a8c8050096ed4006408001cf01fee4800e08018ad03e548803a,
  0x8011d10010e480f4083138b0000cc800c080565f0007bc800808b424000a04d460006037c920008a045b0400207db274005e080402b035d30802008080e700b590801c5468580036081d25d00009c803208001cf03c968804e649b14003c08011450028b4804e0a73ac700000882760dc13c017808009490018e4801208012fd0cc618808c5000002926ce4c1e6080a8370028f482fe080078b003738804e13a1e4000251d5f8001802b5580084180002b599de0801c0805455007548803602ee84000c0800c898d069c801e08009a90825488026746aac000c080044510447c8022085216f000240807208003df04c32c805a028638005c2472b000c40800eb10345a880a4080025f0062e082b20c2c8c010802c4440060080079f00c41c829414f9e400245381bc000a1610e800180801697170268804e080878f000d448050174b24004c2ce47c0006,
  0x88ac1d00008080040803a790110e8803e08001fd012a54809c2f2204004e080052704edd8801e0801acf03c3ec8010080240b013ee480f00837f850002ac801ad03798002808000a70800653022a89000207bddc004e2bc168001605d06c00480802e2d0064ec80c81341d4002257bd480060080037300ece8809e027d0406d2059438000a03e7fc0084080006508000e95f3afd000e075ca0006008002e302602080840f0e48004c01cb0000481aaf90002c5afbc8003a08001a3694e24800669d4880002107c14001604f6380014080013d01b2c0806005098000880804de100081081020802897028b0c8006080b33f000ea0802a528e4c00020269480012080042500edbc803a08003f5005c1080ba0800481759ccc83c60807091001590841008006415f29908012080215b00524c80845c97d4000c081a9a10007fc8006081068d000200805e08001cd279c9c8020,
  0x8004490a8bd88012ad704c000a45e1f000c007cbf0006c08054b300f79881a6080766f00071c8504084b6a30000bc803c05f5e400367f0240004008070f901df40804e08008ad4060148018081a0e100015c806802ef64002e080ef4d00433880540800c950fc660807408001b101cb08803a0800c0741f7248048080385f000a2c8042510bd0002a0800ef9317c1c803208003f101b9588150080038f09b5188048032348000a361e9c00180803a0300179480609147cc001846b35400121c70d0003c08547510000a880140804dcf000e90804c08000835da60880360808af1001344805603d8e0003c06884800100574f8001e2fffdc0024d9c95c00840c50ac022210d4a800cc080023304bf6080600c9960045008064430075c080620804955001b94804e0807c930087e0800c0848f190000c8804605e95c0044080763300151c802a08000c70211608030,
  0x27cf4002a02199800240ab29000340804dd7009a3880200803b8100c548800c0a2061f00001080180806079001640800c0800fad028168802a080079f58c87c806a08011473c588080920226fc003a0b212800b603c8440010134214003c080bdcd0006cc814a080480b0397b0804a0800e2f5ca6ec80420800b031112c88012080fae7000ed480725b3f3000600b2b7000520800f1717dc0c80b60804f2d00ed2085b2094d20b000014801808064db0004dc802e02247000320806fbf0014b480041d7354003c0e5194009c64779c000cbdfe04000808031b10086ec8048069e8c00b4080ce8f000a54803a08000df0290408018081ccc7000270809c081237f0006188012083599b0001ec80180804c6701053c8044d6919c001e059ec000ca0816fc700186c800c1f7d9c006c022fd4001e08018491a4a80807a29cf9c00047ae44c002a08010fd0013b08014,
  0x803a4b012ccc804218c8a0001206918c00060802beb002eb0800e02d7f40012080a3d50066d080ac4e7bd800a20800647193a94800e08096e5000478816e0801223000efc85a608005270356b08040080062b007d1080441c66480016066ec400060801bd9018ab0804a0809133009194801205d7d8002a080085fc4335480640806dcf01734c80263a7e70006a4912440006080116f014010808a08685d5000054800671f730011008009a30282d0803c29b9b8000a08000e503ba2480140802263000b54807601a2500042051594001208092710002e8805008001b114e9d8801c632a90010e08051350006cc804806b75407c80879fd9000024803cbf265c00180800233008b8c804a080015b198148800603556c0016080898101158080c805a410001c05fad8003e10ff54000a2f63b8002c0802881000770801808022210007a080240213880006,
  0x959ac000cca233c001a080040700fbf880ca3e0274001208002d71ebe80801808013ed0319508060080085d14ba70802c0feea8003a082155900012c8032080b27b000320801c05a108000c029c70000222ab9c002e0800581016890800e082869700055480461287a800960800dd5722604811608001c159ba5080300801867006e30803430dc9800300801dd702e0c880b02f2a0807c6089dfc0036080093539abf0802008004c7752e70803a080a1350014f4800e0800251012fe08030cbed00003a080135700beec800608002650800355018781004e5a861c001e080016f1286b880660544a400260800277007930804c08000e52e981880320898e9300001c800c08f2e5500001480760c7ef0000639d92c00fe0804fa90003388006c3011c001c0dffbc003e084cd5f00021880061a0dec002a0800b150015c8802e9c621c003808004e1005a94804c01d8bc0030,
  0x3b5200042080177b044b8c808c124bc4007208008bd0139a083f4082cf802a008017b3000e2880060800f5300141c802c0800259080075700a005005808038350510cc803228b0400036080cd150009d4800435ae3400681ced6c02260c79b000240810a830009a8800c0fdc5000b6080483d00b4f4800c304664001c0800853001b3c8006080003b03fc18801808007db0bdc488020080037118f8388006a23cbc001c080062308006f1003d75001ea53558000e1b21340030080382100175c80660de910002e08006bb00338480fc0804a6b01f7ac804a01eb38004217014c00120772c00060080615b008a8080120804ce10071448016080438d000e7080261b9fec007e080b9990007b8825e08001cd01111c85dc03f3c4000a080768b003ae0804a08003e529a3dc8004023c4c002408069710073d4800e080010155dea080340c8b38007408000a76381708004087e0530000d88042,
  0x805d3d0041c48008b06b94004608001a30800335008c410042041214002009d6fc0078080159705e63c8016336ba00056021614001ed660d80016080a6bb00ad34804825f4ac00ec0800c0b07b89c8018099b8c002406b3fc00100801ead00d434801808017e9008d84801408003971ac15c800c197cec00120858b670000588040080099b0033d88020019c1800100802b9900a848801435b9700016080028d080049d00c36d0044019d84008a03c3c8003c0800a9f009cb087200800e8700457080a2080157f0152b4804c0f71ac0014b6b69c004614a1e0006e080295d000a6480520866581000060801e080152508720480300804193005ab480540265140024a7b8cc000e31a138000a084025b0002ac801e09f708005a080009708000df26c5d5003809118cb0000148018080017b03534480720800dfd0042b08096080025102d48480166b2d5800fc08003771d14208060,
  0x168b5c0030022ea400be082ede9000060802a220e540006053e8000aacf9b4400403f3d5c00265f5a60000a374cdc003e080251901d4508024196928000a191f7c0018030294004a080d597000f7080cc13aa5800240fd090014a080a1110013e4861e7dc60000465cb7ac00420802e07000ff0800c077fe800081198d8001c080010f05e590802a0809247007ecc800c080147504e0b4805a0a26900060861db0003c07ef78003804c5380022027bc40020080164f001784802a08021d700e77080700839e7b000150800e07bb5c0048080011504310c80340800907002b74805c0395b40046080060700bc28821c080001f17418084d455c008012c184980003e1076d400120802ea5001d60802a06b3d400a27f0808003c5a3dd000180800c890048a0800c091660f00002880d6,
  0x51a380012021f6c00aa0800293005ed08024080071379220880160809d9f00e574803e08200b300026080de0800a7b5f5964800a080424301b4508050080215b00a5b08042082eab90000dc80040813241000d14802608001850caa3880280a2978003003559800a40801633022be0800608018eb13bf8c803408043f9018234800608098cf001b608054c2644800f66eab4c016e080012503e07080b408056e7002fe880140fdc6004cc045408007803ee38002012b2e800425b0d2400180331b40024080134f006cd4801e8c97e0000c080042d130e58800a0800b1b6d9b54803808003fb080046900d7fd0006946ac8003608016f901cf6c800408003a920c184806e0800151096b38804205518400042bd3dc00aa10e068001c08055fd00e010803e022f840030242ee400cc179ccc000a0265c8000e06eeac004203e308003a0802a010c1d64805c,
  0x65590049e1a326c037208006cd23a61080180c06a000160803aa90170ac8030059dcc0024c390b4004a0821acd0010e8800408002ab005fd08006080616f00234c803c0800035079104805651f80000582358f000560b959c004008009a3002fdc800608001a3035f888032092164002e0800427046788804a080016f07106c8066080085100a7f8800413bbd00018080ac45006b408024051d6800a8080010106e658800808062ad00f758802808021350008e880c00800b47b1061880f20807e6b00226c827a100000b080001d3a2271003c0814be700109880321e0404001035c7cc000e0801d7d001538802a46fc1c01a408004270aa62c839c080358d001cc4801e0232180058080035f08003c70195d900740a1b1000060412cc002807f89c00121fc650007a08923530000c4805e080004f08000a7123a81000e0c0e71b00000480120800eb7027ec08046080008ba57ddc800c08018ad001794802a,
  0x80046903a80084d0080759d000da080b20800443419f94810208000ad08001370fc469003c40f3800008167cb000841c9fa8008e08011c5000cb4801a293ab800340cd2300008074ce000240ddfd80006873aac00044f062c00141171940004080963b000954804a06c6800088080006b1d595085fa4443e4002419232400080800e2f00145c801c0801b410dd16c804804c794005a04dfe800a802cf88000808018770085a88046082b795000a2c8066080047f0973b08008080269b0115a0806a08061e101bb04804408005650699dc800c08025e100b314801e024d700040757530002a08017ff07e48c8032087da6d0000288036060d640030967a8c001e718e10003c0800a2106cfc880420830f7d0007b48004080609d00045c80f808009350fff64802848c6b4003c0a4fc40044087af5f00002c80d801d0a40006,
]

theorem S0 : RSFrame.seg 52065387000000 52065387998212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014114000001505101540505155014014144500144501055450104505514054500145544415050550504555504104114040115514155510514504515111554514515515115555555554515555514515555515554515155455554115555554554555555555545555454555545515555555555555555555555555545555555554555555555555555555555555555555555555555555555555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065386991808 0x0 D0 8084 = true := by decide +kernel

theorem F : RSFrame.finOK 52065387000000 52065388000000 52065387998212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014114000001505101540505155014014144500144501055450104505514054500145544415050550504555504104114040115514155510514504515111554514515515115555555554515555514515555515554515155455554115555554554555555555545555454555545515555555555555555555555555545555555554555555555555555555555555555555555555555555555555555555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065387 * 1000000 ≤ n → n < 52065388 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065387000000 52065386991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065387 <= b) (hhi : b < 52065388) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065387 52065388 RSData.cov b hb hlo hhi
