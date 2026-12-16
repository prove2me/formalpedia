-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999744
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:46:57.476489+00:00
-- url     : https://prove2.me/submissions/511e58a0-cd11-4ad5-9274-9fe8d8547511

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999744. Every even n in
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
  0x5010c003c033b4c002c08215c9000184801c01af040032081ab550014f08016080083310c5b480420807db70090c0809c01a7180008081e2e3000d28802808007c900df08802607ddac0016080085f01809080500ae59000100806817001ad080060808851014f1c8018029b1400062e2be800b006c9f8003008a3380228bac36804bc08727a300016080162639040006080dee3002f58801408000fb012ac080ca42c5640098082145500045480580801999001f8c800c265224001e08235f70002b8800e13250c000406927c002608002f502537880c00803167001988802a08001bbbad76c800a03c720003002cdc0006c080760300a758802008000e900f4b8804c088a7000020801bd70d84dc8012080059f0326988016bb245c000e1b36a000227d2164001e3cf8a000542744e80038080050900339881364d6dfc1412,
  0x17c8d8005408000d3012490807645d4f4000c065a840020080098500c14c80060802737000640808409cc5a700000880c0b321c8015008ad75b000028803c2634a0005eceb0d4000808138010003dc8058080101f00d32c801802b284001208483c5000270801e08008ad0f1c1480bc175b7404c8060d6c0090bb8c7400f44bb5bc000819dd04004608001070800133029a1900120803e1100ab8480420492c0002c140a980028d400880054080013d0b313080126bff1c007a08209cf000188806008003010061b8800c9c8600007211c83c004c0a9d9400080800d553db2a48028080085100417c80060800aed0269e88018033288009008007cd01f5d880081196a800ac0ec1600096b72bec00120803139000690826064aa7002700840e7100007081e698ff9c001808068ff0078ac800a96a1a00024065e68001e,
  0x800dd500194c80220802da10267d880202781e800340800679013440800603615c00780c3e1c00aa022ff0002e0802a9d00b4fc80120a96b000120800c6d1fa784801808016bd121014804e08002a502610081e208013930cf7f4809608014cb000bb080281f8fc0005408012b3010c688048141b5800121381ec000e13a06800b2080151101197c80260605d800d608095b101146c80f624cf00043238cd3c002608003f1009470803c15e668003c082c9db0000a080300805dd70071008010080016101986080500800665002840801c081d55d0011b8809c0806caf002f7081683ea00000140260f80010089fe8001a0804d51002ef4802a081dae30001308016ba7a040008080039700aacc802ad6e9a0002208401c50002c4802a3d2318002008054fd004a08806c079f90004610451400861440b8003008008270f6778805a039e240006,
  0x988654000a08015b500b0b8802a4bdfec003c08000ef0188c480506edf44008e039ae0006e0800b03046d1480d608028bb00bda88002080fe1d0001048036285fb8001c01dc7000c6081853b0007bc8050080281f05071c83b808019790182c48008035854003c080010f148a8480040855b4100005480a80800dfd01ab8c815e0800061080011902f2e900640863700012080551b00056480325a9d58008208007cd1f2174805a6f2f700014080003508002f924290900b812b6880032080076122f9b4807e080006b024568803c8744c00054027488000a334b0c00680801d9f007bc4801608009c70361c8802c9e3050008a08066010023d48492080062f0314c880a20b85bc0010080db2500288c8032538bd0004e1782f4002408005150e2db480100463d4006608001bb00a7a08060094560012602403c00b0277b2c00160859deb00007880080803f910004a88006,
  0x800083056100801808003fb08006b9004d71000c08002510e4f48800e080008b2c5f64801008008c30363e480300803fbf000d44809608f396b0000308036080148d2529548066080074f0021d881fe083d9df00008481d409b9bc500000c807a0805381000ca080543dbf3800be0979740066082e6b10000f08002082422d000d94801e0808ddf004750800a02c2d400140ead3400ba2ac640001623e86c0036052d5800322e10d4004c080031d09f9fc800887c764002a0833b4d0002f880345cdc60002608000c101d074849e01a5a8002a86863c003601d3480078451a9800160803d37004ca4801408018e5002ecc800408005cf03dca4803608521bd00006080240803dc1000eb8803667e5dc017c0800083080010f073085020408015370dc784805e08365b300015080900801273333270803024ba3000680804dd701ade0801c081048d001578807e190a7c0002080597b000de8801c0803aa9041d90807a,
  0x8001bb08002bd01f7b900240802b7b003570803c08000ad2abef8800e0862e5100016c80120b253800700830cf10001388018054f18002c53ed90008e080325d0040d4802c0a0a2c003408016d91c500c8012067b9000200ef29000040803a6d009cd880443764c0005205c1b4006211d728000a0808609000234801a4a8150000a6ad244001e041c40009008f792d00006081c8978ed000b4081034f00046880020802ce9000c948054034e740028080105130e5d480360800b2d68f1c08020080002508001750d660100de0800239209ddc801623a378006c080002f080010f094141017008005db0177a080ee08029110010d4805c08001331161ec826a3f3b180004080121f010170803e021e1400460804f850057d880440822d77000160802a080a5dd00088c801e08016eb000e3080466e2c5c001a0800d8d0688d081d4080aef50007788090080782b00078880420801efd03c8b480b80803659000714802a,
  0x23c3c4001e0801cf90105d88068bb29c800540800a813654b08006080c317006d848048080003b078244800a2c7720005a0808dd9003264800e061730001c0801c2b002778802a23348400120d8c60009e0819be900184c80be02dd9800303fc64800060801159024564803c0a99740036080326b017ce880840803871000e1084e25a394401ea080025f32be7880140803d7900041080540305d800a0bcdf4800060838f4d0003fc802c03ebc400a0139eb400320800d210f65208030940600001e08002ab252bbc8028081a3f5000504800208001c911c050805808006df0237c0800211e424004c02dc6c000e0c4408000408017c9000c008002080146b08ef6c805e08000a3080018d01c8c1001a08009430d29748066081b16300044080a20800185080025f00abbd01de08003cb65e2c0804808499bd0001508018080007f103980846a080b23f005594812c0818af3001bd480040800329004eb4802a,
  0x8020ab0025a080a07efd200012080cff7004c1480080845e400460801a4d000960800c8ca0d8001a080306700430c802e08019ed038d4880801b3b9800160804261006fe4804a3e2fa8001608011050010a4802a1a25780084065f10008c080065b01404880780a03f7700000880240808735000320807c081569100172880d8080060d002508858e080006b0f9bac8006080340f0014d0801462c8a800acb3df3000980804b3b0031a080160ef9f4000e4b65a800100801999023ce8801a0bb904004e0802807058af8802e236f340014080009702f3d4802408001393333448064080007f080010d0e4a5d001208061c9004530808608010c952219c802a0caa90000a0223ec000e02cde0001608000c1089b5c80180800cb300152480140739fc004238f51801ec05128003fc084e3dd0000f88084080274d0f0980806a08000df02f094803208011c5011378801602d234000c,
  0x8206300012b7695c00045bbb94001e038a780036080958f0006e480202086f4001c04746c000e08023ad0069b880c4080684b0002408018080001708000b56dc89100624d533c003a0acbd800b0631fb8001008017090164b8803203b7a400120c7cf0004c09397650000188266035ce400c4108294004401b8ec004e20b340000a080277701e6cc80500b307402980aa78401d67e1610001e03052c00040801349006654800e0800cb3268430801e0802cef005504802e09f8b8001835b188000608024fb0140f4805409a2fc005601aeb80028100004735e5d880b66381ac00280801faf02277c801202533800360800d13003bf4802408017d529187c80200d90e40046200508000e80648c02c4cd80dc009c0807dbf0009ac8226080014b4392f0801e100002582da24807407495c0186,
  0x8082b10014f4806608072190002a0803c08a86850000488030080028d078af8803e08096a1002a5c80108fdcfc00800d2d64005a08009890c6658800c08323270000a0803a77904c00860a9520006c0801b3701ae28808e0801c2d08f4cc805c7097cc028603adb8030e088a1930000d480d0080dfab0047f4800e14b5700010027e70000e08263c0132716470004004e33000188a33c0002a08002dd00675c80ae308670000e0805fc5001814800c08011ab22d47c8016080205f000ed0800201db04006c078bd400241d70dc008808001b7013a048050169d6c003c04e35c00100818d570005dc8050bad36c003c055564005802ba04004a22fbe800700802dc5027d6881f4831020021a24ac1403f8080007f08001d30290b5000c0c5abc002208047e10136e08018080f0a90006f080380800397022b80804c08008f5d3e348805c,
  0x80092500ede48084863484001a0804b4300e1208070803400002a080049308005d1003f25001401e13c004208003b328b500805e115ac4005c0807d45016b448666255dc000300801a930c9220800a0802b3f00de6c804e61fc5000200821617000730801c08168d900220880240802f050064b08018d32b40002028e380004008000c1ae1e00803808003df08003fb0079910048080127902a70080120b1ea4008e20c7c0003013b1e00048080033b01221080380800355005a20804c0813e37000378801a0804b31001874802a028ac0000c080668b014cd8801808001e70e3708802808721ed0001c8803c0800e3b011790808408004c10c4248800c080009708000ad2091f10026080078b1023a482160801d4b002e48842a01e1a4002c0806511007204809009751c01600873bcb0000b48032080013341c3c8800433e9a000180bb0b00032089985300001c80900800d0100214c800a080023b242c58804202208c0054,
  0x800a3d00c60083080804ac300a370802a0801d89004afc803c1e0b24002e1ed00800b60808b9300076c800c77f41c002808009eb001d348012087ea570000f0800808000e31748c080c408002ab9028f880620800c310696c4800c0808fd5000e2c8018082a145000164802a052aa8000408000298523f080080a9040004c2318e8007808001c9008118802a18962400021906a00030080017f01ce8080162bc7dc004254d6b000360800125016d3480c6080065500c6488168080a18d000708802c080328d006890808a074134002a26d938002e080044900a3d48062532d380036089abc70000c4803a21dba8037408043570050e0816e08030290073dc80120802f5701e86080220800bc300192c80020801a2f0187a880220802cad0052d4800208009f72967b080540828f5b0000b88076082ff2300009c804e9227a00048c51db0003e0840f4b00004480184ca74400f008040670120148034,
  0x3ad680028080af43009588803208da065000014800a0800551009600804e0800277007914804a0a4f31d000010808e0810e77000144819403ad6c000a0802fa50429188014116150000c64acf8005e081cbc50002f48012080fd2b000678801406a190001208008f501999c803a199428027208013d905263c811208029d5012d50812608004b1213084822e080006121fe5880800cdec8000c0801b73000910800a08004bd00ac44800208020270d5a28803c080013d09c8c0801202dfdc001c0802ddf000e7c803c080009506d494800608ccdcd000060805a151b9c00f008352570000fc80500800b5d4ca8ac8072085238006608012cd00196482200417b400a82f6a5400920800095023d3880600800649004e0880100257880032080002913ff4c80480804dfb019cf4811408008f9001b5c800408358330000848060084c3610000fc801e08164fb000408801a0a705c00e208002cf00753080620391e40286,
  0x8d077c006408004fd07a67c806e83e3d800060821cfd00059c800408023b1000e6480081c13bc001e08ce183000028807637d7e400920800107475ca880d00801949000af88044080018d06c020802227176400600831ee50000b480e00812c490013848078080a04f003a0480f40512dc00c0080026500882c80f23902e000f0081386b0004c08186080a5e3002edc80944f464c0014080038b007c9c80762715a8003c080074b1d0a00806e08002b3008ac480040802eb1000bc4809c081faab0002648110319cdc006407e5f400bc080263506077c80540dc7140006023630000457f1f8008c08075eb003bf080340800161167c588008b90e28007001e8b8001a16d8fc00a80be9cc02b20800a636863f0800a110d5400b408000433d34f4803c01f22400480ed8dc0008a58ac400720c13e8009408005e738301080f2081e02900032c8012,
  0x800925003700804858a050000a18717c00200802b9700055c80c46cc99c004a0aa600007808002a502ad10814408000ef08008ad00f53901fe0e08c4022808002bd0301c48004c2f8d400440800ed1000f34803a080061f735078804e0800bb9002604804808001c1045894808a3255a80020081267100192880ea0800f0d00115c80405da7ac005408007b541ef8c80080801e0701edac800c02168c003a08100f1002b20803c0800f6b0cfdc88018c53fb8005404fb3000860801f850031ac806c09211c008e0800821aaeef080c008000113d0bf0805a080014b02870481168b9e50008e080082700d194802605bcd8003c080067924d990800c0803b7b00b0a8806a16a5bc002a5d6ed0008a08013ff043a94840801a0c400062cbb60003c02188800860f54ac002a0804ffd00189880d60800833001e8480900801ad500d6bc8026b38990000c08092ad0108f8801e,
  0xa3c2401781d4b4c020c3ef4ec016c080092500b304800c0805cc30047f480141d513c001808594170000348024441d1c0018024e24001c0803af300543c8024081763900165c8032081d15b000338803c08016250123b0801045cab00042080014b1febf4801e0800905003ed080080737e0005a4d6fbc000a08005510034c880380357e8010c080a9b1003870801a02d164005a0800083080011514db9900f01025c8000c8ecc90010c08000e30148f8834208062410155948290080397900155c802a2b17e00012060a6400660817e570027b08004080fef5000198804eba240c0156083da29000120805a08016eb01260c8038080015b04504c8036433130001c03a1e8003808076c30018b8801e081c91f0000f4800a080183b00e778802c08000d303a300809c0b0ad71000008801608005bfdc376480180800cf71ae0bc803811deec00224108c8008a023e140152,
  0x80c8030009f4805e5f13c0001e0800529676b9c8098080bdbb00017c8046080066500d278804e74f3dc02cc0b5774004c08001f3007b84802c0800c9100fb3c8010030bc4008a30f27000360805b0f005814800c08003e5043eb4804a35f488004604f23c00200377e40034d4427c001a8d5c30000c094598004809f610b0000088142121224004a080024102509082b60809bdd0004bc822808003d168cc64801a0800097038540801808017230a871080780800347005720800606d0c4009008001511aeabc807608211370009a880980841c950000b880a6080667d0029f48080080804700048480180808143003a4c801008025730113ac803c651eac003e15ad3800160801ca3154d64804e1000007080001d740401006c026a78003e080b4bf00242c803c21d84c0040080298700101480142c6a9400249d10fc002208008331bb100803603cf9c02040800ffb00699c808c,
  0x13fa8400c408001750239048036271f38003c0233d0004e0c669c00f208015d71a2ff080a20806f8300e32480580be86c0320080a9c10001ac82580801931002d04800a59d018001a08000e3028fcc8016080226300c288800c0800be9016380801e08012b303c5c48030051324000e0807885006968804008086cf0001c8802a16a274000e03f3e8004601bb0400300800b03001cbc8078274be40026080022d0285508004080443b0017b8801e0809d310035948032080cd310025d8801c236190005a3d06ec0008080010719058c806c05c704002201d2b0002a081292f000c84801e1db0e0005003c4400004080062b0041b8802a0800bc36f840c80480801c5500167480f805035c01b00800f4701292c801e34dea800d208015830022b482740800e8700434480300abe00100000c800c0b5a040044087a6270000bc801008002575ed21480300800c5f003d148020,
  0x19e09800f608009e3130c9c80ca08024190238988030568ff8007408fa501000040800a0e0b5c006c08001e7022e6c80120800bfb001950802a081385f002a3c804408024c501203480640816cf3000474801e151350000e0829e150000d4801e08062830076888004054f900096080165504631480a20800cf710d100801e080562302a7ec807208029ed004860800801a5700006cbfe3400223d9380006208039bb006784820a080010d2341d8849001f15800180fc9a800320806fe300371c80240800a3d42ec6c809408598c00140802923006164802440d19400d8680f2400b218f000000e01c4b40030097e64001c081117300159c80180803bcb01389c807408011a100b09c800c0801d4b0019dc800a036588005008021b50048f8804001d6b80056c0a8dc00520ddad80002085bac005e080ce2f00235880f0080976f002928800221ccbc000c,
  0x2c8200001e0800071080047f02b6a50030080febd000bdc803e085e087000068805408008dd00af40805264fbcc004a08001f3018de88018036bd8005e02c19c057e08005c90292a08048080457f0345d08022080203301b05480240805491001be480140808a6d0004c480360ace10009634b11c001c08008ef1c605c80140811cbd003c4c80060801b65001b3880062147cc005e517b90003604113c001a06bb30008ecfdd3400020806da500103080340804061001368800e081b8db00064c801615dce0004e080312d00d56c8006207d38017cb5df000042080269f00150480960800251080027706ae51006688d62400d00803e1d000ec480c81a4d84001cdbd6140048bc1204000808e9ac00b40f1b0400060432c80046c35184000808fb0400465bab20006008132650001208086283cf404ce01ce280058444fa80020,
  0x80058f1bb610802c08012711a030880cc085da2d000080805408033fd00906880160801091139c74806e066a900028080021d06ee8080360220bc006021a35c007e3d45c800c8044278005e0890c400ba08010870065b8813a0986a40132080003d08000c5071d4101ba08291d900090c80f60835797000120805a0800335147aa48014080933d00686c8046080045500a5a8800c756a2000440801c8b0c894880220800a7f0a3b54803e0640480028080a0df0004c8802c080539900d09081860800f7f001b7c8112080027700624080420802ce1037ecc80140800af10a4fe4800c14fec400300809fdf0015348040080018550819480a2080036d0093188038088294300002880722b75f4001802247400720678b00030c624b000b80ea36000b008302570008c080580811a910030308018080006108000891931a10066081949f0001ec8036080143b001728807e093915300000c8042153ee80048c0c7f8000c,
  0x29a9c000e1520f80034022a10000e450314005403168400280718ec021603b490014608003e50c778c806a0802a83031d70800e0c02b3300000480a253719001fe080017f0bb2ec814a080285b000dc0810203007c00403b9d3c006008006a1562f14802c08004eb004a6c801209ce0000280800043080015d4c4371004a08009a308cf84801e8adf60001c0c21d8000608010af005bec8020245cd4003a3a5dc800361c0af4013e080002b1437008266080062f004b4c80048154cc004208036f7002208800e116ddc004c35a47400120804f0903ed30800c6580080026042f8c002a08010f10095688064155df0009e0800b6fa8ef74848608005db2e4168801e15d72c00460800049080009dd58041001e0829aad000d5c800c09dfec000608000e9070020802408008f9078e28806225d164001e0c1e28000a0de4bc008a,
  0x53424001a08003b9003dd080226f768c000c0800c6d0043ec803c080135d007794829c0b26cc000a08000d302f370803210d38c002803324c002a08051b9004368801202b464003c0800a9306696c8092080102b006e18803408001b16e1180800833a51000180903d33000040818608009252d79c483f02acb8c00a808007f7045d7c80105b2a2c000e0a6088002a22f27c001c0625740002080badd008cc8801c080028d008400800608001a3095dcc804e08318c50002e8805c08000c5080010703ed21001c080016181faf8801e08001b711847c80120806571002148800c02121000120808495008e44804e1273b000184a6d0001560804307005e5c81c808000b305b6bc80080803c8900ff0480060b9d6800100801421165fa8803c080036d7901d08078080005308000df156c610012080112700285c800c01ffa4000829801c0006080b1dd000a5880407ce79800500816b9b0001e8806a,
  0x1c0438001c392310009808001b701366081b43bc38803ec04202000183cecb0005a3d5334001608013eb000ff0806c0a11780042095e68700000c8024031ac4001801b39c004a1ddef80016083817700021c802641da300010080009508004a90282f1008ac33b0400d808af21300009c801a08006f71a0fd880a808000c5012ad8800ac22bfc005025ec64005a08002e706eae0806a1d02bc003e954a70000408001e701039882420618d401f0595df4004225956000060811d250016bc801408e8ad1000014805ad4f918008a4eb4bc00b80810b130001ec80620800bf5010bd0800c080025106cec8801c08043c700aaa08062080224f01aaac8010a0617c004a464dc80078080009d0e5ac8800a05d30c02227b34e0008608007cd016bdc80a24fe4d00252062d4c0022c159d8006803b788000a,
  0x80385f0023e880240811d670048f080060807d1d000fe4808c9b02cc0036a6b6e00004080013d1862e8802a0c6bdc004208006fdbdf9c080080805029000fb0800608004d500db2c803cad3e94001e080a74d000f1080040817113000288805c080013708005a700ea1100a808007ed0699a080220800397215c3480200596cc002208005650030a88086ce6974045401d934035a092bb000180453000002080108506c65c8010080742d006a2c800827ed94001e137b90004041e230000c0800cb3012648800ed43ee4000608001cd07457080dc0265c800140805abb00a9708064080025f0be068800e09316c00287c125c005c080057719b5548028056f04005c2ddd7400060800c1105bf7080c0082847b00023080e49c11d80022086a6c00087197740018080246b03832c8010082303500119480020806d25000b00805ace8c8400300541640072,
  0x802507000858818208004a32573b4800602cee800540800bdd001750804001a2b00164ad4c68000a16806c007e0816123000708819e080357b0011dc809081c99c00601972d400240800751a7c6dc803c02e11c003c0801543003ffc806808af2dd0000348006080276b00b1f88028082e5bf000528812e0802e3f004fac8006080010f0117d0800602fa2c000a08030230007b081169f8c8400580800083044304817c0800b1102d2e4807211b41801f80802a1d002e58800c12d0900028080007f2673c0800e080002f0ad22480040b6394003e086c2f30000a0800a080011908005b300e31d002a0800655022ab8804205a0fc000208029a7003070800c08016bd0133e8803a08031c303c294808608003d1004b38803a08013ff0517a482f008001190800137025ffd006a081e9910000f081440e770800140873a3b000040804008072cb0033c0806808000890286d08028081694900012080d2080bdb300023480080801aab01499c81ba,
  0x801d1b0102e48060082c7e30006fc802008004fd03b36c800c080009708000c70dbc150006071720004006c72000120808a35007044805c0804bad00057480700801ab10055ec80080817c6b000664804e0801139080b8880220370a40014310334003ac02d180002080aca900b294803c08000e50189748058802fa4009c08004d5080074f0053f5001a0804aed026540800a09158401d60800e87006c80802e0800d010183e4802612a16800360800b4700145c807e0801615000a9080240804e8005408dd55d00008080c0080002b08003370b2c010048171b90006008001f7009910801e33ef0c00c008023a707cdbc826a08097a5000c208004080005304ffc8806608549a100026480060800e750684c0803c08049e50343c880b6080aa6b000cf4802e080227f03ff00800609d70c500000c803c080320903e8d480444e3b1400940facbc00f20812b99002c98801c0804f250002d0800c081b08b001848803802691800885e9b180018,
  0x6bc700092023fbc001804819c004e01cca0000a08020a1000dd48072080007fa85448801a0806745000244801604849800300834a87000528806c08002d7014df0801e01ed2c001e08003b306d4b8800e942b6c001098133c001a2367b80088080039700511880b608031ff0004f486040802e19008844801e08015bb02bc38803c067f5000240ba58800240800d3f0025208078080017f0eecb08054080011b0190f88002929bf4000a08016ed023550801e1f7c640014393ab40018080015100fe3c802e08001a3111c0080a2a9409400380800de702bcc480061b4b40001202c01400c6080016f4ad2b0803608006230201a4805e965d7800180965f190000188002167fa4001808000c50800859016acd00ba08023290517f0800a08017410c4134813228ad4804ce0829467000294823a0425b80044080013902f180801e01b824003c36688c0004,
  0xd9f34002e0f8e08000807d9c800ca08002f90a7bd4802a080015108002e7039631005c0525e800241da3d0004008000615ffdf08060081b905000a5080660ff08403aa4125d001ba08194890002c4806608006df02fd308012369324004e203af0000c0ac5d800300d81f8001e0800bb7016bfc80bc0800841348fec808808193e10000e4807e351588004408023330eaa70800a08008f95bac7c804a580fd80006080083f010384805e08005090054c08014cfe128005808552a7000078806e1d38b40064080011910abbc804408006a300659c80905b027c0052cf4c0800500817bd90000b8830008181f10020c883660a0b34003a08005952cab28805a08066290002948032080109d01fb80803a08009eb85134c80360800829002220800c0802d1d0b43a880140800b9b003be0801c01a9b80002080e831001ba4804c0800aab03753c804a0800b5d160478807808089db000728801c,
  0x8007730040608082378cb401040800bb91750848004026694001e0800d2d008eb0801e08000ef080023301bad5003817c03c001c66ec9400c00801c13012f8480180a3cba300000c805619951000760808351000b1c801e4f1b980024080028764c3e08014080b2a90005388004bfac90000e084dbdf00028c800a154a4000624b4b140028091c440086080079d02e3a0808220b62c001a080042700c3c880640800dc90023a080440803e11001a78804884852800660801381032fcc80880804b2502e314809008005cf0038948326a759c001f00800b6501eba0815e080bb91001fac8006441cb8001c2d5e20002c2fbe38000c24b6f00040080080502b3508078080ba7f000a80803e080970d003d04802a0800905003010800c0201f8001c046fe000300800d55066300803c08004fd06ef2880d20800377054ccc80141403d4001c13cdf4004a2b31900066,
  0x80038b00a054806018293c00180801f9902386c80221da79800a4d2e45000340c4908002408006790025808044085466b000058804c05f760004e08000b5196ecc80480800a9f100f7483a80800c5b0408e4803e14de48004c08008e10095708048080025700dd40802c081058f000238805e080e1c100017480e0080062300a5f482e00803299071a3c80900803445053094801418288400060805053039368802e080244101b48c804e0800f5b02c3a08020082e68d0000e08018080085300abb0803c0803c6500a448806420f4f0007255acc400020801c3310ce88801c08026ad00129080de0899ac00560800599010a688108080094f00e5488030119368008e080004905ff94801e025e60000e27686c00347661dc001408038e1001ff481900801a8900b07c83328353d0007e0800e5d021b84804008167230014f48056080048100dd7880040800043198600814c08156470000c88120080017b08006df00cae90084,
  0x6b8068006003cfa8001e0386dc001803cf84002a01d53800681dc1980024080015b00e15080340cf678004e080160f005b2c8062080163311cc488204080434f028ba0820423b478003422c7d0006608bcafb0000548038ac2fc400180802da100380c80ba0e1b9000040800101080016f019519000608792400120800355c48378803608019fd12165c80a2080039708005ab004f0900e008054370081988016080044f2dc06c802a0800db75d0be8800608836230000e480180814b010000cc807a29e6e80136080228503ebbc801208015430021a88038080adf5000cc8807208008e104c8dc802a0800bc3189e0083240805da30029d881c20800d0100437c81320805c8700e59080048cf088007208018b300cda48042080017b009ae0801e0801a0500e99480020803979037960804008006d9005ee080060800409033cfc800808019a31047648046080041932bc0880a20800fad00a9ec808a4d232000600806251002820819a,
  0x8035c3000ef8804ebfb71400340804417005b5c80080c8abc00600a6e4400040aaf7c00143e69fc001c084aa3500003c8062279a1800d8080018500b8188244081314d000ab0824219cd44016802785c001c039d8c0032b525c0000a34f7c400900cb79c00600803103056694800e080097106d6d0800a01f614000808002879404b480600809d3d0001948022125328001208003f1004344806608096fd00496880060366cc002acf5058001e0698ac00120800b1100a6988042655a94001a197c60000408005bfb107f8805a096ac7b00000c804a08009e30038f0801e080465d0012bc809c0c6d9c00720806ebf0007b882865e4a9c0194114b540318183f44000a1ed2000036031e3c00260800679015f8880760ded8c002a080024b020dd8801408001a5023c2080120808a5f0065cc801644feb00024,
  0x80500300831c806c0738fc00120800233013350802a080335b03bf4c8018055f2c00140801e01034f9c800608027b9011ff880300802f830688488052026994000c084d74f0000548026030bb000400549f00036083758300053480181a5fbc00200806e170003c4804608061ff000288802c6859f000ca16eb1c02b408271d900005c81b4080267b00087c800c1a5d4c009003a1ac001208001cd080033d00c451001402f428004e08003fd0116d480124760d8007c080035b009ff08044080023b00c0f880220850c4700006c8056164ba8000a0b69f4002608000bf08004cd04358900f6087c5c01c20ae658007c080024b164070809c080de6d00013880b012ffe80160080727f0005588024081032b002d9080a201f3ec0018271d6400420800e9b02695880ae08004fd002f04801808001a501314c802c18530c000c0837cf900056c804007620c007e178800008c,
  0x12fbc80028080081541a498804208024a100ec4c801e080116f1f9ab88014369830000a08027e3006e94804891431c0062049b980036080029513241c80640802bcd0ae32483d2219b70042e083f9c5000064803c0804577002d8c8016072db00026724084000a0808cc5004dd0800e088ae4700003480540483040004a121940020080c181000f748042080008b01acc0800c0420e8000c0a5a90500001080106694500008080006113d9608022082209f0009cc805a0c70680026024f2c001e01aae0001c01c7b8002c09280c3000010801e0800eb92a26a4802408e895100001c8046080bdbb00054080501092a0000a02e254003c08020110078cc802a02cc4000a4080030514828880585ac978014603702403060800f6700cf1080b40800139108ec882d685537400280800e210085bc801e941f70011436ff1800080806ceb0005188046,
  0x800c2f30ef8880020baf2c002a09748000120800851008cb480360800cb3017530815a07d42400080801709001a448042483ab8010001beb801100804e3d001f7880f02ed458001e01d7140052080018500f648801a0801cf900247c808e7da0480032b00104007602bdb8000e9c9e5400580800b57002e14806214ecb8000ada7bf4005a020490006e080446f00169483c0080076104e0ac8058080020bc90a1480420800089057240801201a3ac0080d678c400640800137080095900bb45000e080370700201880b208000ad2a2f94802615f0b8000a01dc7c00500800d7973c33c8064080e16d003444804e0802cb301a1f080f20801aff00530c80e807c3d400b608000f1010d508030094a4d500001080240230180016025b84000801b9140078127d54006a4e5e3800500803d9700b66880040802089003f00801e0f7df4000e,
  0xc9c188004e01bd6c001693cf60003c08000f10897d8829c0823d0009ab29f2c014c061eec001808000b508006850140ed002a0804739004420803408014e30027a8805034e3e8012a0254f4001804aeec001a08681f70000a0800a08001a5022ca4809072ac8c029a08008a5028758804e06258c00200806bbd002c9c802a029a58000c10c3700006b6e43c00042503740050086ccbf00004c801c08015f700110480c0020a9c001e076d58000e42748c0036080169f0011008042205444008e0800e59148f2080c808000a302233083340802f0505e6c8801408014330085c08048080039702d8b080060801d4101739c802208000ad125a60802a0801c8d02cfdc80180324e40066080c12b001950801e080f5350002948026080a2a90011c880e20ef37c02e87b6144005408207550001ec803e080adf3001fd0803003a6900010080025f66c210803c,
  0x801085007730801205d8cc031e2e781001800d8670006a03be74002c080474d008aa480462476f80012083070900021c800e74b7f800420699c4003a080440b0074a0800e0803f79028114801608009a90b3778801e10b5c4004a01c3a80024088000001008000ef56b260800c15037800300806c8f0013388018ce7ee80060080003b1280b880020802851005d148208062dfc04340800623018bd480040800edb3bd36c803008089230131dc80180b3a540060081d285000dd4800e0803bb9040b88801c086fd2b0001b080600879985000030809c0800047621eb8800e080909d0018ac800a0802173002028803e921ea400cc080364d023ad4807c08003ad005b4480068a9bd000308f5fb000260746bc00120567400006080bed9008974809a053d000050080041b30c9e0801e15f404006420c16c00200800a7b007f1c802201ba380038,
  0x43ce0002a080002f14939480180341c4006c08011c3003474801408d5e7500005c80c40841515000414828e0800935d0024880c6080018d105fcc800e046d90006c0e844800120800a9f111214805403d68400180cf5ec00400803c5b00867c804208203a1000f188002080092f0500b480340818fb9001a34844a0f7d28002607f244000c080011907914480040fbbd4001a08009f708ecd8801e2add5c00189c0e540030078a3400304e410c0012028358006410000673dcc80808c0800283251b58804808000d3018538801ebc0e6c0066080c6f10001d080240808b2100e1e8806a08220690000e4805608001d32aeab88058027d68002a080cb87000e4c800229a80000060901cc0004080cf070010ec8024080195b0696fc8038081e5b7000314804228d6b000160800c9519b5dc8014c561bc00c4081497d002064805c653ac4010809033d9000034822e,
  0xaa76bc00420801a93002c90808e07533c0012089d3d900009080c008069650020d0800e0803347001b0480043726cc001a08009fd067ee880040800d21003bd08050077b70003403298800320808f9900c97c800c0800ffb001514802a05b70800300801b371083e8804808003ad76b6588024120d40001c01b4980014084cb2f000160800602cec4001001d7cc00440801e0b0ae9648052080022d00ccd8829608029d505fefc82a45294ac009208025cf000710801e40115c009a3af50000360800cb500933c800204a3900010080bdcd000e10807a08041b700b26c802808000bf018cb4803c08001f7019e0c80960800199009e28807a0802e79000994818a5abe80000208030bf0031c4803404cd1c0050080f7bb00013c803c08128a100041c80060801de1018df08028b77920000e0c59b4000a0801e890495f08012080102b12dc5c80a801ec84001a40686800f4,
  0x80061114e9b480cc08000df0dd06c8148080dd35000bf480180803d2100054c804e08001bb08002650092a100142fe418000c0800dcd0033a08022145f440078080006b0441b4807e072ed0006ed6ac240022080189b0777f082de085194d000044817408129fb0000f480420342880018c8f018004c0846c430001e0806e08251210002bc80460800083a7a37880a42d3bf0003ad9446c00063b78d0000c081b1b5000168802a0275f40002044a80003608018b3048154800a105000001408492fb000458800c50974000700706e000080802e330023508004081ba51002028805637396c009a521f28006c080c5a1000cf08048080008b040f80806808021350006d08016080015111529c80300805deb001a1c8138080205101971c80ae03d2a804ec069180006e09d00400368f97f8001608007db1e722480860801813000e0080060eedcc00122c5a3000ae,
  0x805f35000fd082d608024d70010ac80240800cb5001f04802209b0e80012080121d040adc802008072550002d48064080e8690005ac80780ba24c002609fa70009c0802db50084688046023e1400960805cc30007e0804a080ef4000a080079f011ec88038938a0800100803ca70053288042082b67f000564802c605714007c080a87d000ef4800e06b528005204c4c4003c080026500b6c4806c080041900a68c802a084e9f500027080265362c4000a080297506b0708038080073702f6e0809645bf6c0022080062b04e3f080964341b40044081288900024484c6143fd0000c080850d0136688014080013d00ecf080220c6c5400206955b400520801e250026b8808c0803517005b7080660fade4001e09004bf000058800a081ed1500068480500f6a6400220800355080043f005c7100a20800e0900f4ec807208004a384d248807e0800a9704fac4804808bfe010000248024036d5c0050,
  0x6b82800040800cb50114f08044080042501b1788006080d18700520480360801d3918b7b080242c23a8006a080e5a3003f9c801a096140000c0800af35b5898802e0f6c2400243893dc002c0cf0dc0100080610902337c8026080005308001010aca6100120d618c001e0803367007300810808fa7f5000010803612bf5c0010ba16ec0038b9a71c002a6609200024635f680028092958012808090950001a8826207302c035030b3fc004226b91000ac0802af104c158802a080059936230480480815ba5001a4c8108080038b02b164802008001fd00dcb4801e080008b08001a5056ba90004080253105ee008012522c6c001a080014b00b5288066080178d00c5e4801608003b91ea110803e0801ebb000b24807e0801eef01d2b8806408008add6c1d0800c080013302ab58804e080fe4d000b04803e095d40001e08018fd00ef1480f602d08800a00806ac900c8e8805008004fd19fa388384,
  0x20d5400c85b1ffc001c080425303daf4806ecb38100048080303b0246a0802a949dec004e08001f70133f0805803c780009808282f70003108498081263b002ae081ce82472c00280801655001c5c801e0800c250037c88018b809f8000602754c001e0787800072080871d004aac8036080b6330066f08002246d64001808287930000d480780820b690012dc801c0ef01c00304709dc00020fc610000a0800d218ab94c80c0928c74003837783c001801a06c0018040c64001602742000660811fe300135c801e080011b0303788048080055d305238802405fa00002c49731802080805cd700064880e43abc3003d208001cf03bde480140800cb900134c805e03d2d800080801505000d588006a8ce5c000407c08c0096080035b00dba8807808002392c7be880200316d8004628445400684fec1c002a,
  0x80d159000a8c80481c8ef400385cbdb40072b8bb78003a08005fb0e2af4803208008a5008fc0803a0801aab009b348018a09b84007a9042680024976ee00004080002510000610a9549001a05ec54005e0bf2f80068080319f002c9880420807ce5000914807e080002b61eba880580800fd901a2c88050a71cb8007eb96dbc001c080e0b900771c803e080071f71e8888028425b68001a56ee7400340800f590156fc8012080016f00c91880860800b1503757481680310ac0088080fb3f000654808c27b21c02d40801529008334803808012af00d21480580844ff90001d481080803ee100078c81161a590000540abe7a500000880221d9a3c000e080fed70020d880a001fc08001e0837db9000774803008648ad00003c807203e8f800260369bc0058a2fd8c000e08019ab098d20802802865000420802c5700e0c4800208062dd000f0880960835aa10000f48064,
  0x83c4730000f08084080fd0f0029e8803202df4c00c40817e5b0003b4832a08ede800020b372c001608019150015a8803c9b964000060c2dfc0014083e0a7000044809c0872b4001e0802be7005b58805a57c89c0010080035b028e9c80366906a8002c0800427006200803c080078b09fc08802aba7f0c009a0a5c00001a08000e3016ea4823408ba5c03a208c34cd0000208132195e9c0004066f8400aa0596e00072085533d0000d480280801b7303ed84802a1a5e78000c0357c0001e080010d00d70480129eb560003073c200001e0e82b400600801e0b0cc03c800608022bd07cb78800257fcdc006c0ff2e4001c080409100168c8066083f5cb00007880329a7284003c0d5aac000c568cb4001008003a101611c80720800b9b001f2080240808023005dd88018092f0490000188308602158038e083304100017480c0,
  0x80f001004f34809a080038b00ff18802a080351d000f3c804a06a2b000580800fa73fb2808048041f7000a4083d4cf000338812c09043ad00001083a8080463300ce0081c8339b900012089c0bf00001c804c0807ced0018fc80920800d2b011d50803608032ad003a1c803c0812ee700016c80220801169001a288018673b48002408079b7000db0803e080730d00051480400b1bc4006c01e45c00500a0c7c00520a80a8006c08007b500270080021be2f400462bd1900006100e3c001e718d88001201edec00d4231b440084080856f001ad480d23a89d0013608008db0732b4804208013df021540803666a1f401101993fc0022080310305b1708048080003508002bd2dae61017c0820dd10005c88018080bdd10002c880ae08021b5001984802202323800120800d8b2529fc8122029810019008000b5029e50806808038e101a9c0802208000df02f3948060080003b0d9d048006,
  0xb0d4e000ba0312e40074169a0c006429838c0008059e24006608020690009a0802e175ee4000c049f2c000c080038f017f9480d8081a1a9000294808601e9c80280056ef80120080012510fdb8801e1351a4000c08017ff0055748072021d2000240c6f780026045c5c001c080002b08001a307d85d404a0801979009140809a080003d370fec811c080062318ac1c8042083000500007081b0080b5ed00055080d00803037001d7080501b1990005e59e91401ac02bad4005a5a13d80028080020b0bce088012041394002c0801040094080009d0914c481445487e400620226b8002e8203740024080025f58a574800e0d45d800a61a226c0068699644000a08000ad020da8809674d504000e08000970a6690804e0801a9301f2ac804017cff400cc6cc0fc000c080031d431b74800298e5a0002a,
  0x80001f7fab00817e1aee0c010828482c03de0805ad302161880144d9030009c081cbcd0001e8801c4786e0005a46cc44012008016f700828c800c0800bfb001df48050082dc790001dc801c0800dc916c86c8002089a380024bcbf30001e0800bcf0414ac801608006c507fb48807808014d5018678800e02f5dc0006080041907ad5080a206dce4007e0802681004e50800c040f88000c0800fd3008c808010069f6000200262a0002abb00c4008e930c3000180800e5752668080200827ccd00014080d208027c10b77b48018080d177007bec8046080007f08001bb2530e100380815f67000f508090556d3000180999e0009607b824005408013f3001ec480820815f53001308807a080067900d42c81129c80d000561d0f8c00120480a0004e78dc3c007807d974007608003df618fd8805608013df01706c807e080008901a2c0800c5ff8a80064,
  0x8003010064e0801a0887fb50000dc8016081381f001080805a1a65d40060084655900005482040800751048e4c822e44f20802c4a105e000500800c6102878080ca17bf44006614772000320807807000c64801c08080cb00123c801484aad4001e0800e4b00f220801c08003cb26b128800e098ccc0046398340009e090210d00002c802e452448003c0801655130110800e0800eef0013b4800a08024cb011a008044080007f0800089301769001805c6f8001cb7c150015e08001bb02305482d604e2f802c8080152500133880120801b23054444807e09e088000e080477100b65480a0080a4e10001d480b608002e303a250807810a540000a08000fb35244c80684f46d400102830d40026639590001008000f15f0d30807208e1f400020801541335518800c0223f000940809aeb000258800e0d30ac001c080eaeb00306c80120890d0002c080501d000748806c,
  0x34ec3c0020080b8c700062c80a8024df400240815bbd0028e4803c0800bfb070e8c803c0857bc00464429c8000808000b531a4f88012080013901677480180802a01055b44802208021e9076a4080140814765000128800a08006410168fc80a413db64004e39aee0000a083c731000654800c7c76dc00a8080029342d68c80541a10fc00240801387025e54800816eb8c01e0080118d006ed484b63f07b80030083b68f000068800608024bb000fd4800a08e27dd000018800602c9dc001e080004908004cd07ee71009208008bf00f53c8040059064009008279d100089480020408f8009608081590009ec80960304d00028080067f0dc140802051ef800012080199307132c801c0639cc000e066c68000a74f1240012080263b0e8170805a0823371000294802a085eefb000048801e3a1874004417767c003a0816e71000210803c08013f3001fc88024080b39b0020108078,
  0x800685079e1880020803c110036ec8016029898003809d5823000008807860ee58000608002230612dc80580de00c00500817abf002b7c801608001c904ae5080f052839000186a92c000060823a470005f4801e38ff58006e84bf440076080161b1c34d080c612a41c066c69305400c60800b5701c1408032080954b00086c804808000e51f0834800a02b0f800360801c3d0013bc800208001f7011c388028080017f00df98803208039a100053c805a080020908002810073a1001634b834001e0803b210093d8802a150b34002608075e5006818803a08013eb00201c8002080100f021ee08012b52b9c006608000bf0561b0803c0801ea101fb8880109346c80032098d7d500001c802a080b1410004608028b828100068512500001cc264a800380808fd50047388280a321c8031a091453f00004c80dc080016108001cf03789d004e161f70000e084437d000134804c080051703b0c48030,
  0x8381cd000444800c080021d013104802c08019c71a876c802208001e708001f308f539000608009f50707f4800c08032b309171c801e044a480044117dc0001e0800b230013fc80780a42940034bd4944007a0804ac3015f28838e098fb2900000c854e08006cd011a8080160a2c3c00120429f000021e109400060827a730003e0801003000000122609ac0006b23b90001e0e730c000222015000128d2f9c004608016330025e0802008016b51969a0802283064c000e0800c5f00a240803602189c001605f778004e0803c01005d548042080024b10c93880f008003e502d588802ac994ec00e60801d630013d882f81c2258019408031a9000c50818009bb23f00001080420d6b5c001c080067f1e4f2c806e1fbdd800580243d80044080004f080006d09bce1004c8dbad80042081097f0003fc800e08029d7002128801008007c9170e088014080215b0024e0801c,
  0x819fc1000cfc82ac080013d103824808015601c001615acf8008c08054e90004a081660800a8102ff9480de23be480008099fe800520820c2f000114803208002c52b6b408078075d1000120800bcb00c92c803a7f64b8001e0e5d7c00b608018850027b08030078a9000100801345030270800604266c00080968e8100001c800c08003050188bc8036080618b000e3080909215f000364fa69c000c080018d00b23c804208008410050c880040f2c4000500989d91000020800608003474c697c80122e67f000f008009710025f0805a02ec6c00100a9f1bb00000c804490c04c003a0800c77003fc08032080239501daec8096193610000a0800e3b003da480141602c400ea080af7f00b8a080e4dc34c8026408002bd00b750810008000ef045ab08440080015b00bad08006a1f69c0030080022d080033d01e04d000c020f5c00040b583c001a08000fb080016702d471003a,
  0x80b66f008ee080c2031b94000c0802fb3019204803a080337f006c308096080251301e354805601a7f8000c080050b010ae0801c0803c6b001998805627fab40024080db6b00080c80348c50ec005c081d5630007548010909b4c002a080031d0296a08008021d90003c1fa10800d004d628000e0824ac900014c80c6081eadb000f508168463840000a0804393000a14804e0800737bf13908014019fb8002e12f81c01045e55bc03de1865f801da0801b4f002df480460807991000d6880060394d4001883088c000c09239a700003c80305c6f7c0042080013921645080180815205000ba08002080010d07d5dc803a0811e3d000498801a0800fad00184480123d3cd0001c080189b0fafc8804403adf0000c0801777007c8880f408b66d700003080420801c4b00155480020801ac9001238800a117c3c004e080a153009588802608005ab08563480700c0ef40198,
  0xbb033c00481219c4001002133c000e9069a000101116c0002002d280007c09db1800142889a000464af19c0078080718700329480ae1f27980020d9fa08001c23ecb0004808002efb6d78080a808001c9009630801e0357cc00e608002950098d88438084cb9500012881e4080018d00a89080140800259323d08803c0801459029f50800a05985c005a04672800140971a4b000020800a092b33900002480265800002afc670c00c01bbd80046080003576224c802a0800ae5003d08802c0801b83007f70800c080094d077b28808203f1ec003601d778006006100800021800ac003c02800c001c080021d08005d500b0f5004447ca74010608000610aeba080985df5900016940af40012229e6000060800d2d00d31480ea41d240010208016e500515480f82aef6c004808110830000dc808a4bde280244,
  0x8166a5001bd8800205d734006021fa34001c080877700b3048024080b2c00140801b6b018c1c8024081d47100080c801c497bec00020804c61004da88034a694a000a8486ed000180aae20010a08003c702cccc823a33a97804b0080cdc100075880cc08088f30001a0800a73002c006008012df019f14804a209b78000608008a50034e48004080440b000a2c800e075b38000408001190800137028d41001e080055d26603480420809883002100801a08008e900f394802808022db00351c8012089abdf00001880326c99ac001e08003fb006868808221cc840032095f533000010800a658cd4006c08006a309dbfc8066a65e8800d21c0974013204059000b008652e10000d0803009e4cb1000010811e080011908003c700f175005408003a900e304803c07572c002a08007c900222081d43b1fa800da0839d4500008c80fc08008e10247f480ee08011451518f080bc20dbc80066,
  0x801237005de08022080cbb9001ecc803201ac3800100800577331cf8808c07f880001e1bdd24001208003a9004220800c02f2480046080080500476480540a9096500000c8002902270000c01ac68002a01b86c0042080139d001ea08054080020b059668802e0807ead00f03c804408003fd00895c8060080002b4d20b481fe0289b8000602c4d40022080069d003fd880540801d630941a080240cfd98001e0800c61081d5c816808002cfa940dc80e00b78240004080068300eb44800208145e7001580806c0808ef70008c880ba03ccc400e208001cd08a450804474a95801c215a94c01b40801b410009fc80180804cfd0020ac802456a2940018125f9400120817a130000f080f2060df400100802da9003f24808c08000bf8a006480165df5e8002c732a10007608a5641000024800203a120019e080038f00502c80b801ccbc00020a3b70001c,
  0x8001c9080050301d901004639e9940020aa0c6c00340801f4b11c244800810ce440018080c577000d54800412caa4009085c29c024e08000b312d9e88070080016100c1c8802605f16400a256e0a8001c0adb2002180b0030007230aed4003403ea54001208029d5010380804408002571e3a48803a8306ac007ad7131000220837045000084803608009591ff260802408002a101e6a8804a10531c008830a11c00ce08000490800071090e9900a899bea800fa03b64c001e7d2a2801ce08010af02ea04801201ad780024080042ddd2b908050087189100007080040cc64800062a9b4c00560817dfb0005f080120d4eac000c021304001208025bd009950813c0800f950224b88204181b9000ea08016a90101f4806867c45c002a0800fd11d4d18803a0854f6b0000fc81bc12d77c010a060d48007208fd925000034802a,
  0x19ec0000c0601f8000808039b300396880241bc6b000d60855dad00027c800201bb200012083d3990000a4800a0817afd000588805a468a8c01805823e4000c035e5c004207e79800140bfbd00034155f2800020804c790005fc809439c624001e080002f08003d10e4721001e2495ac003e0a0b08000a0805777000c54800808037490007f4804e684688003682a95400400801237082ca480020801e8f18dbe880400249a80012080c917000ffc80b6027de801180802329044628801208364c002a3754800018473850005c01f79802fa08046e501a104810c081b5c30014dc82d20800e2f09f4188052084660100006c800e549e18000a0800ed508586c803609afe07000018805a086cb89000084805a083097d0000c080840819f850019f8804e0918aef00002480261efaf00018080208900466080040815e9f00019880841e3ed00008,
  0x80027713138c80302ea084001008017b900eab480140807b8b0004fc802e0801525245af0801e0a3afbb00000c803c08010f30c875480140800c11002554809408007e10d89248030083db9100029480482834f4003008009eb16cc2c80360802e85005790800603bb140002081b5d70013c080940805d6d004d5881040800a3d005e1083720800cb30046c483be0800869216ab0800e080247d0b31ec80180b2bbc0010080a5d300ae6c80081e04ac001043203c001a080f70f0020208012aa3434001008000b307446c80020bc36800220801faf00e8ec80ae185a7800020804847000b548018081a9d5000224801c03e844001e5bbed000440805fcf0003e88052080006708000d30374f500120800eb9569280802a03d3d400aa3d1df8000a0c1c2c0012080023b013ce0803208000e308000e502e2d500526047b800385955680048080006508002a50546c900340808dad0094b080bc0800f0b011cd881200818cfb000358849c,
  0x1c9ff4000608044ad0115f080c402bc680008091ad800c00343e80178080326b00b4788096083e8c059a0800a850458b8801e08004b1011c348018080a07900d8e4802008fdffd000014801e08009d9029fe0802a1f77340012082ad490001b8801814da580028080590300f6d8807202421c001408006479b0f0c8072088988003a255c2400120814f8f000ae0802042bda0003a08031990322748002080944f0007a880ac035cd00078080007f0afda08024080011508002231099f900380804be5002b788018141908000a02ec8c005c0800e4b192904808a080ab0b00099880466a29cc028e08002b3016650848e0c6fc4026408000df028fb48028080175d0b1d8c804e6dad60003c0285d8000206782c0016080067f004b18801421f0d0000c04e878000608059ed000424802a423cf8004803155800060db2a4001c158bec0038,
  0x8022a30012fc83c008009496f2a84820643cf4802f40800ef93f6d1080180800059043de08010087600001a0800dff006cd4805a0f02f8004e9b29640004059db400260800241014fc880120400b4002808000df0198e480020802185041ff08064080205f125868804e08013af0082448014080413f0428e4800408013df012ec48050080046305422480120800cfb007cd8801e022c5400ac01d724000c08009fd3e6cac801a081507f0002f881080361b80046080061702bf74805608004ff00aeb080220800ab50b3cc481dc01ac84030c080002b2dbe3c824cb52fdc002a16a710000a0803bd700774c8020180b840006080fef50004308004080015b0486d88014082f6dd00022080465b9464000c08003370701dc8006412cb000180800e8f15ffc080120ed354006e07a0c000a808003c7080067f005a51002208005d1025b3c805a08001993a5be8807e08179290006cc8018080aa150017648008,
  0x8010f34080d4800a092e20007e0350f4004e08016d30161b8801e08009f514e10480200802e9d01a71c801c763b9c00b408018b900ee44800c0805ca700045c80241bfd8c00a4080025904d9d480049a7a3c003e080e5a3000280805e1a7a440090080cac90002ac802017677c00840804e530014fc8358082aaa900005480180800067080032b04b11500202c363c0012122548003a08011a101863c803c08a3d9300003c801208013810ab52880aa0590bc004201ca5000940af51802d608002f900c1a480a2080009d080010732aca9000808225b90000888006080059f01db24800403f45c004a2165e0001208001750d019c8064080040705c01c800808006ad0070dc803c08001191118fc801e0fb8d0000608007452c258c80060800b994fa218808e03d104001e080003b080014b0aee41000208e3240018367444002e26bf5000380802bcd001540800a08213e30000b4808c02cb640028,
  0x8b2b7d000054800e080060d02fc188028080c1e70021d8805c08007db00c85080b2a7552400325af328003434e3600014086556f0000288046080970f000a8c801e080009d410910806c080249b00370880a43c27d0000cb4560800ea084bf4700032c804c0f285c000e038c900022093652f00000c8014632d2c002a0801fa5000e5080100800043872670832c0802cff00a92883342b9590015e01bcd400dc081413d000774803c0801cb7002124800c080029500609c803608001e74cf3e080480805fa1000e10809003d11000080ad56000240800565008338800c0800db7008fc08004081082f000468800e0801697000c34805208002a16983b88018080040725c87880440800a818d3ac0803c0803fdd00f7e8807e08000a702d4f48034080007f0576848044087dfd500004480a208fb0cf000028815c1cf1e000520803d1b001f2c81347c646c015008029c30c455c8132261b5001ec0223880042,
  0x346d4001402fecc001c0801b55005964802a03f3180032080b2690012d4801202e280009c0803a310024c8800a07b24c0032ae82d0000418aae80018062ad800660801843039fb480080854c6100002c808817b0bc00503dcd84009a01d5f800300803bd100430880201bb678038a02741c016208a985f00002081c8514fd0005408018351a9a5880708112d8001208017091d1d14803009262c900003c803c0800d130228e48014080b0e900044c8034bb2c9c002aa88b68001e0c22bc0060080018517988c8026082fd590009e080040804a41016758808001a4c8006408006d30c5670805002db9000b2c9ecf40108081f3a900018c8138080016f2a0d7480188bc56c000e120c800030080006708005bf066761005e08043b5000c548068089e90b00007c800c080089f002954821608007370053f080360e4e0c00e25c26200096,
  0x9d5c9300001c80061a25b80042081e36d00066480d238a58000ee972e7c005604a6d8005a025714000ab277f0001a60314c006a08074e7003a98824e0800407228b84801816f0f4003a5b4d1800060d443c000e040640001008002931846208068081484f00011080160c492c004a0801c55002ab0802e895f7400a40800265080038f006a85003c08041cb00075480880f7b24033055d19c006cab30e400f6027fc0000808004fd15d0f0802408001eb007c28800c0805d670013108048ce7140001c08014b7033f18800c0800101080040700eeb10006836a24001416670c0034080037101c854801408007e1bc31bc800c0802d4900565c806a0c2ac00056060e7400247433e4003608004a9084e20800a0da784027210281805c8033c48002618000112b47148028374124000e0805a9d0183a0804808018b9015d70806a,
  0x49b71c000608001af5a2a0880360800c770090bc8006080127d00b4a0800a0807115000744803e8f527000460204fc00420807105014040802a08016d9000b7c81340801dd7160d9c801e7fbe68018c08005ab00eb3080304acff000e808013af000d80803c08004b100f3a8815215841400820ba5a001b609360c009e080031d0052d8801608002ef6e67fc80260800a31023540800662662c0004080b9ad004d64808608047bf0071e080de20680c0010801eac00b64f9cd8006c373c00005808019cf16ab50801e080634f00cd5c8020388c7c0084020ccc010e0800125080013700caf101485a10e000aa337c3c026ac47768003c0f5d800004080075751bd18801e0807ce50069e4801e08001b103c600802a1d0afc003617ab40005c0818e9b0002a880460800b9b002f1c800c0208440084b4060c007e0956a002843416680012,
  0x2cb98000e0801ead000ca4802a080d9a90017f880040266a0002a0800035080008333b01d002c08048cd00e01480ba080312d003ac08034058b480030080236b0083b8800c08006a3010620804e080015108004c101f19500181f7f64007e152e0801bc02c9a002580228900038080905300e380800a026ebc00200a132c0084475c4c00880801381000d5c808c040f4c0040080010d025b5480500d55bc007c080930100144c8014071dac00821c5ac8000208030e501264c800a080003d8b93e080200ebe20004215fdac00520800061080028d051889000202b5bc00a608735f100004880240813b1100012080da07aa64001608017bf023340809e4ef4340006b487580036072d9c00b408032a7002d7480ee790608039608080bd004dac803608011a100b610802608008bd75e464803008001fd00eb6c80361297a8004c08002832fe980800601ff7400c8,
  0x40a50000402ed2800420f62c40050080014b00de2c801037dc640002083814700044080240802acd001e688004081801300027080060800bcf003fb4805002f3bc000a080298300b5b0804208016d307f6bc80b485e62400a808079af001fec8002080c4bb003df0803a03f63c0012c2d288006c080068302fe80800608072c70006b48014080038b080050b004bad0054082fb190004ac80400ce7b4000c08001df115164804e2ac87000244c0ea800d208133910004d4818021ddac01b05f582401b208084130007c082c2080172326934c80120812341002088803c0902a00012080173302b944806c0fc1ec000e080062b7e3238801e080025700d054801608151ed0004e0803c0801b6b0030d8805608030550004c480360308b0000602461c00540ce89400460800bdd003150801a08013eb09eb248018128ddc006c252034007e813f3800ea08000b302e8648376,
  0xc0832c005a080a757004e5880400802f4d008a788002a67a5c002a09f2b39000010801c08006fbc525d88054080491900039080087bb80000be0814e2d0015e480b4080055d6252fc802a08003970050e880240800035b1918080e4080063d5915588054342810004408000ad080051501d21900ee23394c03cc03a3a4000e8cbb28005e080008301d97c805417b35c00500801c090216ac801c03ec4c00080b9c99100000480700807edf00030c800208066eb000dd880fc032e70008889ae40014061c9c0006608617c000c08e9d0d00004480040809739009e4c802408005abc4254c800e0819de10008508028053a60001e029094003808071630033bc805808086d100141c81d608022bd0c9fc884a4029950007001ad900020476ff000280800abd008e2080742e13c8001e0800e950132a4800a08008bf3bb758811c0809e470040d0801008004fd005370807808000710b54a08068,
  0x44a26c001c1f590c002a081ed130000c08060632b80008008000a3187880802e0800557177c9c800e12fc98000a2d0c54002008028d50011448004080f8050029ac8042080069d0035e8802c09807ab000010809004de30001608540590000b483140961eb100001c81d808005ad002814800208000d3087148804c080b1f50012f080140800db7041af8803408009ad0061808020080251904d9c08058080062fad43f080020803661057c6480be080078bae89d0803c080096b00cac880480696a80044adac80001cb7b62801e008276b50001688002083136900010c802a02fbf0000a1058dc000e0800c7716ba00802e01aa6c00788d9f84004a0801ee300116080880800e9501bf90819a08001e707d044838208152a5000f48801408452390002f08012027efc00360800e7100f7a0801e80cb4c000a0800f29007950801416502800400b7dc800140800b93009500801808002410cf050802a,
  0x100003b77d89c804608114610015608068070b1000220801979033264804e0800ae5b2629080360804a39007f8c802408000e5080035b02fdb5003e08001fd08005650077c1002808001eb7d4450805a1555ec0230499f24000608174f7000130807c0807c6700cc788024080a2290001b0801a07ea0c006a229ae8001e08001fd102cb48086081bc0004c08000c7082cf8803c08008db1ba71080200808b09000970804e0800ec305b4b4800a081196f0030c080cc081755d001368810a080ac7f0070e4801c491bd400a208170ef002d7880141f153000a80805e750002e0852252531c002a080afab006358800404aa0000c00805a29001680800c080013d08001850fdc39006001ae980020081f943000488803ab6ed1c00a20806943007350809808024fb05ea80801c08003fbcc922880500800059080040f032a29001808091bb001468801008004a9012d68802ac0a28400140865db3000044801608022f7001e90813e0802e9d02cf94824e080a4d10019188066,
  0x4856c00340800233011874802608005ad3c09b080281eb22000f80e1df0001608000710a49348030080189b01dd8480900d92cc012e68c278019040c27800129b1894002608018f5000d4880041b73500008080013700d940801c64ce18005a189e1c006e633c8800f09a175800400800c6d030b5880540800bcb0126f0817402aeb8024e316ba40034080002f080069d05052d0002088d4250000808072521a9400063dc51000780800581003d608018080c293005dd0814a18d96c0208080012502c7fc80020800bfb019c58800a15a4dc000e0211b8004208000890925cc80b208020c502889080562b3d44000a08000894d3f7080307635f0004408052a5000758803410fda0003c522e58002a0800bb700188480323b7e30007808005fb14db80828e08058a900919c802808000650a641c807439b8c40024080b1d300107c839c,
  0x8008bd01b8a8801e4187d4010808179ed002384805a0834f8004c01ab200038055370005e09d88e500000c803208009ad002d1080a008001f30800407015c91001802c460001a08005770800755002fcd00280802c2f000cfc8024080229f013c2c800c04e7a400380800f6b033f1c813c9e35ec00e028475c00480800f4d0a5bcc803666ede8000415741000363029f400020801e0101b8e08042115904002844ebfc03f0096979900000c80cc0821b0f00023482580800b9937f8b4801208005c943b84080320801003006f04802a04f8e8003a20637c000208029d7000c10802411705800061e9cac001e04fc00002807b8d001fa01e154000c080341b07fa54804e297db80022403cbc001e08000c1030c1880b008055a9002878808a5d047c025e0ba4b8000424cf300038b5bb60000a08043bd01bdbc80600800059080025f150a2d0014,
  0x10d19c006607daf0002a0802d4d000e6480b060bedc00060817d89001390800a46d8d4000802fd5c00340a0c5c006008000bf086a2480d2919b00002c089fb1b000098800412b760012208019ed00593c81d20800083049cf880440818f0009c071338022608002590306fc81d60882f7b000100805208010c10e5d94802c08005a700a15c803a0810a3300363080500d1110000c032228002802b7e8008c0844261000110803008021e50bbd90800c0800e9b17b9a8801c080058f020640806c0800d3d0019c880080801bef04b238801608002e73c1eb480a4293bfc002e080129726ed28802a0800097075f0c803002ca24003c91314c02600802ab90078f4807c57fe1c0030029e8c0084080babf00204c807801b3240050707374002e080143b00e1308020b39cf00072081241b00076480760b3940008a08239d700012c816ab59b9801b0,
  0x322c10001c080042520d22880540811fdd000210804201bbf4006e033850009a225e1c0044080c3ef0018748004032b74000e08009354deaf0800408030c7001a58801e5949b4000637e480005c0800511002d28800a08004bd12348c8020ae59bc00b201a310033606432c003c080013908001af015f25011a0655080014d560d0003a0800709050d54816e05dd80010a08003b9127acc8096080006d06b0c0800a084b89b00006c80a41bd864000408004d51c1ea4801a389ae8000608049df01a54c800608365c30007d080a80a3b40000c7d4c68009a1987440018081b983001f7480020800d8b0ac6c0802a0bf1d4001c080c9970043bc80e6080184d00782880a008001610ab1f881d070599802ac07c430006402c5c8009808102290007588004080005345ff9080423fbc7c0014028ce400404829dc0026080a4d500dac8811e,
  0x80529700234882d0085426b00009880300806db701662880100229c8000608005db0091a4802402547c0036080d10300208880680846f6f0001288010049a28008059d568007e1fa204002888cd94010e0817fcb0025e0802083cf2000168f55e4001e0253f8000c0801241002ca0804208017410bd7a4805027d06c0084080446500043c803a5328c000480959d0003217e93400640802e1f00066c801a910930001e07337c00480801fb502478480a008015250039e4804ec8a6a8006e088dc6d00007c814a03af5800cc0800209071420804602523c006008001b105cc9481b008002f91006bc824e08137c50011a8801e080a4c50024a48028080090500560480120800335080044f00b4a90056081580f0003f48126080bcf3008ef0806008003d100559080fa080d711003234804208006df456708804e8ffc34003610ecf0000c08001df3a92a880060826f3300021c806e,
  0x27f2b80026033f94002a425f6800580800e95030498806008055b70005b8829a10ea14002a0807eeb003240807a09a9dc0030072c94006a080069d7e16388032080089f0327f4800c080282100085c803c0806c290092a4801c08010f31fcefc8002b09cf800161706ac001e0800a57016500800209d7a4023a364928002244805c0014069044007008011fb124134801426a9bc00967344e8003a08000d37c344c80d2080006d02bb90800c080827b0011588032ccfd1c01d4035cd4008e08005f3026250810812d080001a08003ad01c804806608007731d068080342389680038ba0b0800220803cf1001b0c801a894ef0003408006fb0ceb3880240804ab1013f8080540833e80026081f89100094c80300a75f400341000293009a7480182308740060270984012c08001377f092c80c2147f280018c040e802b8,
  0x20025000680801433156fe080340800e3b0951d8809259bd5c019c080064d1b36b48012080010d080047f01baf9006c08067e5000360803808046b100287080e2080206913bfb480e0054af40004084780300011480aa4cbd90007008023dd000e1083e04c9270003c080332f0153f8805a33947c0052100003d05dba08018084ecd3000030804a2dd43c000abc75e8000808000b508000f119c469001c04fbc00020082780007c0801d390009a88008760bf80034a02270004e0800653015ccc801e0829d89000288808c08015492ecbe0828c5ce908002c3295d0000c037438001c027ea0002a05c6ac005c0808465010a3c802814988c002008120df00083c8030080a597000704800c080015d02f0a4809c080094925addc80582ab13c007e080f9b9005538805603145c0070080108701d6ac83b60804d05000790803a11c04c00260804f8701f5d080a0082ba45000510800c,
  0x5f3a400f60218b0001808001cd0800277050a81017808001c107b15080b41a5e48045c01ae5000a2080048b004314800c99c09c002c0805f4700c9c480c08f4a6c003415674400060800df30024d88036080c6a9002f6480020803ea10016b88030718f5800242612b000064fe4fc000a149430009e08b2355000044805a0802e97042f20800a1cbc8400f00800925018c0c801e0c8a30003c08016e11020a8801408006a32907508016080288100e334803c0806859009bf4813a3051c80060084089d0002d8803607c384002406cd1c00a8080238f027bbc80960b633802ce02054401560803d1b025380804e080ed6b003b4c80540817cf30013a4800e0d2e200004062028004ea4211c00300a0cd3100000c807e08a3955000060800ed013a40082273600003648b7fc00080820ab5000104800c0210dc001e4b23b00100,
  0x33bd3c004408005f3017d6480601ecb74003a08005a73d13d081c2b76f0c014008001bb04399c84025a5798001e7c25ec00040834a8d000204802a2aa110001408003d7008c98801008006fd008e088002080a8c10043cc801c080df8500047480120801aa70418f8805c080050b0084d0801e08045af01edac801c086f53900002480b61f685000126a7e9c016e09b90190000108010080b45b00069080141d4c28005e08ab940086041b0005a40665e8005c961300006a08118c001208035a10060a8804208030a3000ccc801a081aa9b000410800c08016ed0b5da8802e08039fb000c2480140a8b54000a0f7f2000240ae3d8000608008e110a07c8048306f6c0030080071301926c805409717c0014a7db7400be05fa3000184643a0003e08758c0046d49dd8002008803890000f88016080047f138ccc80122530380056,
  0x8cd288002408005811906b080240809167008c288014080035b033b80801c0803d03038cb8801803d998000c0800815197400801808004e101a7f08074080032901bc2880b21e9804010e4e11b803c064dcb8010208026290f236481a608000670800115162ba9001c080006508000972a5ee10030080002b36c600801e5ca924002008026ef006a54801e0801a930166e880345fdba0005c080071f01ca788022080019901392c8002082d3850000a08064080075700b7488026081191b0013dc803c05dbd4004608004c10188e880980800fa1004858806c080cf6d000c40802201d3f401be2e4800001608001df1582a4821c0800d8b001eb48206673ff0007c08005bf003258820607cc7c00360801f490345e080100803d0d01860080683eb970000aa907dc006e0c2b40000a080038b00510c810a08003fd0284388028290568003e0802c0f00074c8028087903f00015c80241293fc003e2c64380046,
  0x80110b11fc7880060261ec00a2080028708002bd045549001e02e7bc0094080042795829c800208016d30037408064084d9800b4308730003e0cbcbc01a40c04e4001c08f71bf000024800c0801b910014948108604b0c00200801dd7002c2480a00817065000bf4801408006650b7a8480400808dd90002c480721ae8600098036dd0024c082226b000ec880180806fb50004b88094080006108000a30468c10090082e0390000608006080183701809c80480825bdd0009b48012a52b20002c0801ebb14da88800ab1a71c001202bb300042080080534767c802a0800185049368811008493550000888066023be4001c08308b70000e480422e5d50002a0330cc000c9c4eb400a808028db000e4c801e08001cd0252d88008080011b057ad8802e7dbbcc0006083be0d0001e08080080eb810005e080ae0825caf00014c801003665400380802807000ff4800a080521b0004e0801a080002f4382e4803a,
  0x8007510daebc800c080006d0800071029b8d00a2080052726760080d236588c008c080047f00d1848040081090d0014ac80a408005b301d75c818408000610eac5480f208001af00de10802a07291c032403df3c0034083bb430000b480660c174000240afd88000608003055c028c803c0800fa70a443c805a070d400086080653f000fac8042080191b0015d080180805e85003380806408950170000a8800608027c502060480360800409006840802409d1d150000188008032ea8029e08030710129cc801a2860580264579ef0002a7d1634002e080090505b500802408002a519132880500800d55007fb8824a08008db0f756c806203b0c0000c08586800fa080094d00e40c8012080077900567080380806c1900aca08040080040f07cb6080063fae9c001e080064708d04880ea0207840002b87180000a080002908000890bb56d001233da2803360800115c743f480d20802cdb032a78809e01fa9c0042,
  0x8064670003f481ec08003a908007bb00655d00f04925540054b3480c004624fe58001e080162501071c80242713140038080170f000d84804e90c39800103e11f8004e080b49d009fcc8012080143b2cb93880781d08f8000c080015102c9d0801e2eb4bc0060562a4c007244b890002a08570ef0002348008b9be1c000603da000028080993d0005d0810a01e2a4006404a2bc04561e4de80012081414000808064f100724c801818f83c002408000a7225efc818a3e8ff8004a04c94c01608e7394001e0802c410016f881800801591001368801408060730038508030866b10001008016cf0010b0801808000c7167700802608027b302b1ec804689c0880008080109100635880520803ee701cb248032080de6100037080a2053144005a0811ce30001d8807803dd9800600be17800340be500004a310d5c0088,
  0x35c7d001bc0304e8007e08011f5000e9c80044196ac004e0801d7511d198801e0473ac001e3ecee00024054bb80108039ac80008080394d001888804605c454007a0802795000ff880a60804b1f0007ec808c0802777003e1480400809a0f00a37480240800fbb007dac81140800eef2c5a3480d808050350007bc800215ad50001609345c001a04a47004e02f15f000ca080098901c8cc8062086cd8000601c154001e06f91000a6080187f0012fc8014083c0e50001f4800462f8740012082c22b00027080b608003b91015f4806c080306701739c803c0b4254004c0807ba100026480ec04a264005408041210006ac80460829c0f000930800608000a303a3ec80e4080201b05a5f4808408ba46d000024801a080027726a3e08004080072715865880140358d0000a1eaecc0024080015d1cce9c802ca3fccc001c4b8b44005c30a03c024c,
  0x8b5fc01701732f400460756300012038ff400180817357002cf4803c08011fb00372c801876ff7401aa08005a701ca4082d6a2f7ec007a0801e07004360801208c44c001608000b30d00508020080042d0203b08018080057755dfe0805a080025133196c800608013451249a0807208132eb0005d48006021a30003602138c000a080d933005250802a0803e6300551480e4074fac000c08401710001a48122080c8db007378814808017330013988042146bec00740800a93002314801229b388003c083956f0002e080dc328488000639e73c00e02ae2b4002411f4640058049dac0026088a059000028800c0825ebf000bc0843808061c700e7d0805208000c5315744800619bea000548fbd88003c080015108002bd033d8100360800a6f145c5c800e0b437b9000008801c327e40000e1908dc002e08022730027d8801e0814e870000b481ac157dd400a2,
  0xccc900048b252400062562f840052a57cf80012080101f18eb748008c61cdc00460801c3d00f0d8800e080124100502c80640800aa926f2d48048033bac008a03fc900002275044009408003770ee0ec8056a46d68002a08009a900652c803a1be97000560800f3100a7d4807648e2c8003c342960002a0802c3504d55c80540800e27004c748084083d37500021c81040809fc1000604807c032bbc0032149518008aa2ec2c01a42a5fd402a60803fad00a0f080a80808a4901160080100800b3f0c0060801e05f22c00121de080005c37cdf8001e0f4a6c003c0803001003814800a080002b078c0080bc09f07210000088006080366b05fdbc8040189edc009e0819955001540805409c02dd000008801c06d620000601b3840072214d1000026b5d54004c08004451e6fcc80482eb7d4005007b1ac0214,
  0x8409c3000040801c2e2798000c080220300153080bc205f180034080004908001c91c89310006082c8c9000a1480365e67280024080003d0800199054ab10062c29104016c15618c03000f32dc003c080145906831c803c5384dc00120800223080045d008b210038080183b001490800a080dded0052d480240809fb300021c80141dead4001208006ad0278d8801e31ee3c000c185d1c00340800c9d015f3c807a04cc18009a0800c9124b7b480385a49540036081609f000178801608000650951b48014080048b008df48036053d38009c080005908000e3c9a8b1002208007730022a4800820073400460805315000cf0815ed30ec401aa080120d001ba08504087548002408002cf0106f0801e225fd400280358bc0066077cb8001401f130003408307bd0004c88008081d59f00057880220810d930006fc8008080094902c97480100b508c001a0800407015850800a03b37c0006,
  0x106ec000b0080954b0103a0802e53031c00da08005cbac1b70819c42616800501ab79800d8080b21500624880ac48fed000260801e710008fc80de08004b106875880641e04e0003c11ca78002a0a778400aa3e3600027c08000b5080057704751900160872f950000cc805a08004bd835b78807408003010d7240809c406af8008208030230084548006d989d80008cd2f8800040808db50013208006081317b00066c8038032b6400ea08049e1001df081ba080074b1029e481b008004270037d480a214dee8001a02397400120800a9342f620802e080a65d009264802c0821e4005e01ebd000500802717007c70806a0800fad4f62fc8266091a43d0000108196a66fec007a0243b0002207bdec002608019fd004fc0801608013ff03da64800608003cb011238802c0801c1901849080400800a81047d308020080594b01793080c608ced8f000034830c08001850df52c8006,
  0x9ca74900000c801e08007e1008dc080380802c870034f08072092248b0000348046080134f0062a080ec0801e8f01f05880d60818d5b00009c80501707a400420ac6d3100000881ce08041f30006f480b808003738d323480240837fc000e071018006a0800df3069834802028b7e4008a08008230028a0803a2131ec000208001f32bd15880ee08004eb00408c807e0495f000ce07b8cc006608081af00f6c88028100007f0826f8801a080485502cb94800408077ad00498c801460470c003a0800cc704344080500f0be000640808da7000e888044088b331000130811a3128ec005a20faf800fa3b8a94004e08000df014058801e72bcf40056080337f044470803aa42104006e0800115083a2080100a9800003212b7ac01ae6849c000861aae5c000a0800469009de08042131214003c08006fb0101ac805c8676bc000a08002b306e20880021beddc000a,
  0x8001c114a9d8804e0806b930185f48020080007108000e303aafd001e080819d0025d081060800407005cf482d26f640000885536b0006c08029bf02626880320800335004fdc802a0800125839e60800a08003e5005ba48090080946d00417c80422800003d626f8806607c3ec000608001a308005c9014fd101884decc0004808000fb08001b70759b1003ad6db5c00260802ea301abf0805a15b5fc00a20223a8003001d3d8000a0800d21001fd4808c0800883006ecc801808006c5026f4480465be270000616f824006608031c301b64881380803bc30006d880bc080080f28b1308174080d1b1005a888034080a10b007fe08060100fe0002a080406702fe5c807e65bf50008408099af00430881380800b2901b3188066084b4270000cc816e080092f00b6d0800c39f49800480803b59001938805025b7a8006c637690009c04f64800480800ec304c838808e67e50400260bac20000c1d8b380046,
  0x92748f00002880461b491400c895a2cc000a035a48007a03cbb400284d931c005008079a3011aac80a80800a1300b8c480121800007c685f080428da57401720800259043278803808000b3020648807008002770e4348802608026c303495480120805f6300b49882eeb2001c03ca080690d0127f88018726978003e1b63d4001e12f3100028067ec0003c6e5b78004e118e54002a080028300bef8801a080a75900a334801c0f4c8c002408000a708001cd0402fd000610000357c1f28802c0802da1046c4080040801247004ba8801e059c94005c080079d004f4c805e03a848004a08208cf0001348006041a580042d4cbb4002808096310101948018093b45500000c804e638088002408005cb011280802008006ad03afc080360a9a5c0022080ab730023d08090080795700033080741d7f08013008000351c9428801208064f900c9cc800e01f7c80010,
  0x26390000480801c81014770806a9b3934001e08009a900afe0804a080050300ea04804c075a5c001e9d51c8005c08025cd000640803c03dd3800946c5b20002a0801b550329c48086504040008a0b9f8401920804159001c28817a0fb5fc026e08005bf2392388036080011b00e18480060800b470204c08024080556f0062e880022002dc007e2b1ba800b8536ef800120800907b9cae480a2080329f011a60805a2dcdbc00320813099002578801e7e22e40028044b2c0006169b900036080164500a614805604db88000683ab2400100801393001cd4808408006f102049c807a080738d00dc10807c5f1288002c0800397321e2080480838dbb00047080880807a1b000b40802a5c408400aa7dce58026e37386c012009995402a008006b904218c801808002e74558ec80140800745003a9c800a0507f0002c09c6b80030,
  0x163cd400244694040014093c3400820e4c90000e80ffec001c0803d97000ec4807a07caa8041a18706c02460c4ca8007c157e90003216b2a400403c64d400240f12b400382c22bc00a00892b3300009c800642a608001803082800420802851012f0c801802b974009c08096d10004ec802a08004634162f8802a13eabc003808001fd01ce1c801c0809e5300116480200683e4000c080629b0102bc80160800fd904be288072055f5c000c0813e8f0000b48012129678001408009ad025910806a08000430800923040c8d0038104b0400b40800ce3011044807002a924003c304bb4004e080015d017bb0803c08000a3bcc988830c080004f08000b509e70100d46bb2e80010848a18001886bea8003e9b9444000a04942800c8d8b4080088080a213000258809e0804061001e5c817806df140056,
  0x80016f4312a080e41f58c801e0085b7f3000038804805a758000c0800139080042d0154d1002e0822c37000084801e050ef8000c080c22f000b408002080010d0800815013dcd001208004270800469003ae90034080644f0015f0805a02622c01c808078ad0071f480f247a158004013e0d800ae52302c00180800af3001f4480064992f0002c0b4f9800103ccc18006e080051b06397c804802f4f400b40c088c00b85777ac000e080092b02e11880166e643c002c9d946c004e0876c510000688016098f7c002601f70000121e76fc000a08079ab012e5880d20817a402520800623002e80810408045d9010898804e080187d01d4bc806018c4f400707021140090170e74010a08cbd29000028821c05f050001e246a6c00040dd2bc0008080c385000b0c801008021e90013d4801a02b538000a08885a1000024800e146728009a,
  0x2109cc001408004273789a4805208000430566b8804203294c00080800b154b85b4800ab02c2000480a9a10004e0806857000354801802e3bc003e0814369001418802e080492b00a35c802606ef2002d60639740094080058f2ef65c8062882f9801bc042bf000f019475000100357f000626170cc0028049c5c00ba080426102be78803032bc380060080160f00277880180ddf58001208005c92737ec8012749250000208001e700add48066291020001c08011812d949880305a0dc800320802a4f000be48004080023300ebd480385cf674000408101bf00318c80e602a358004c01cbc000720800dff04ad548030c963b40078062bec009e0d861000247c88380406080067f01140c801408003d701c024809c08008bf04d24c8022080009d025068803008002b300e59880303f51d8006e08005d10553fc810e,
  0x862315000040829216bda401ac0812c770000c4801e4e41d8002407eec000043481f80036080078d0bdedc80b00802e2d00327480040621540134080109109c46480300801b0501f444801008011ab010254801a08ed983000028809a0808ad100e28c80860800511020ea8801008002a5919458802410c7a00030080c655000240800c0812017000ac8801218282c00200834c99000104800c80be7c01180801a7d00d3bc80aa08010fd000d78802486e720005a21c09403907727fc004e8cb910004cabc4c8000e08e21c000c08000c10d89dc8016082a84d0009488030084fba30000788018725568001408002a101e440800a080a42100917480b408000890ad45480360800a750017888078080157f274f3880680806d0d0010a8800623504c004008759530000248012080634300043880c07ef6480134080003d050000817a635edc00662984c0000aaf41b4000c,
  0x5bf280001213a1d4003a0bbd2800b616cffc0178080a1a5009774811c198f64005808030cb0053348012220080016404a818003c0800ed5002b4080a00800b57620a0080560800dff00535c803401ab8c00d408001cd0c715cc1180866e75000174804e08283e5000288807e08000c108000f12253cd00540a0898700000c809608006170145688074081ee350010c080160802f050005dc807a100a60016e0820fa50005d4807c4d35ec0020080327b00133480303fadb4003c080047f05359c81240803d0300e81481b814e0e402fe100000708000178b290100020800a1308ed74804e080095f0078a08016023e5c003033831c002656571800820807d3300075c801e080305506cdc88024080058f114c00828e0808fe10034a4802403bb74000e08008694b0e80801e177e140084080040f006b6c800a080015d020328803e08009f502ded480280a78ec002608001250c0170801e08003f500aa8c820a,
  0x800b0301ca3480fc814e54014c083813d00004c80960203200010517200004e08000e504d49c800c099cb4007a044c080028dc6188001e080095907d25c8008032014001c029e5c004a09217ff00001080a674b05c002002245c001c08040a9000edc808c0219340046080f835000a0880980826eaf00084881ba0e32d4006008026c300426c80060801fff01a2c880125b3d6400320811e2b0012d080280800161a8204080a808004072aa53081560805e21002b4480920803e230346a0808808062d701aaf08042bbfddc001206d158003e565acc005a03bc18004808000c1ade4a88076080035f00f03c8186080010f08003cb034ad100fe080074f005cd480b808030bf0197dc804a081e461000290807e0801f5101cea48040080085108a9b4801a080300d0125008018080b8c700089080660804f8700185c804e0800b8d001ee8801c08000e501725080360834d3500081c80900801fb501239c8092,
  0xee0e004d0080286707d3c0802a0803ab703b11c8042080222104b3b8803401e78000180801f9d0c5790801a080048b00e2f48004080b43d00093c801a08834f70000a08090191240002202016c003c0805539001d04801a05c8100018080599900ba20808e08003fd32373c804a0802e79000c10801808002ef2a94408064080094d019f68801401f210005208054fd01b684800c0f9a8c000808097930001cc80a0080e6e90003fc8044087190f0001dc8004114984007e08003ad0646f8800c08007553ffa20804e6d4ea4001e080c29f0086e880de0474b400a402feb400880803f3d0010a480e0080431f0230d4800a080135d007e60801a0e329c01d408021a100160482a0080357702759c8046168ca8004a2761ac00463c56880018080099b39760880a203825c004808001c1b1405c80480555fc001a080035b080069d004971003c0800ae70015688040074148000e0803a15003a1c8070,
  0xa19d40052080cf890007f8813a083610d00005c81980801105046e2c800cae217c000a0804c0702f3b8801a080207d000884800a080003508000490d1011000c070908004e082701d00021c80360b98500008084a695000040800a63aa040006080f679000420805c139d68000a08020c3059f4c803edd48d80106080ade7000f0c804e01ef30018c1863d800140807b77006d9081cc06115801100804a23030818840660c71400482b737c004e080008307da00807a11741c001602d720004401e158000c0302c0001e02b544004e0c54f80016068334000e080243d000ee08010080421f015f00801a08006ad04f894801c08000c7080013904bdbd0006080153d005868801420afe00046048174005604fe980022080007f08002d701c4ad00bc023024008e081095d00015080900800c250079b0803e0842ba10001048040080326b00267c808a08020ab000c608060,
  0x41bd00012022b14008a080b5af00189880fc01ec8000460c0864005a0800065080037311cc41000e17255c00240342c4003c090ad6100001480361cc048000a080266f00645c8042080fe5f001fe0808409f8947000018803008014e7022128804e080ba290006fc800c07a274005414816400140808b0d000484803a0800101de0000803208026150bff3c811a18e70800c408000c70a82a081b0110b8002240847525000118805208002e300a05c80ba080811d0029a080900800167264900808a02ebe400aa080008b0800161022e99001c08001c904ad60800e5e0184002e1bafc800c0135ee80008094378009607e74c0042082ccc90001d8803018b2e8000625ccb4002408002c52807b480040802345008a5480320800ab504ffb881e008001c1148d98823e08004c719f23c80980803e29009a7c80108de85c005a21aae80032199b64003c08023090011e48120,
  0x804c2d02262c807ebc55c000cc08016b52f818881dc0805d17006310801e0800527060a04800a08002bd0122a0803c0a7f58003e0800779009cec801208000d30212c8801608041650015e480b00800a7b5dcc5c802ea067a000b008076df00adc0809656cad4004e08002b30169288072080214103cfa480a20ef2f001c609f5640032ab9220001e080a7e30003bc8010083ce5f00005480060801d631b96a88044083064f0002b080a00244b000660800617784254835402d09c004e0800bcf0b982080120a69bc0020080022308003b900fd3500d6080011b03405080080801c730051808060080e4f50004408024024488003a11145c00140803aa90005e4807e08003d701592080042d2f28031408008ad5c19d0801804688000401b9600000e0c8404001e0833f8006a09120c001410323400720801163037ee881ea34fa64008a0800191015720801e07b264007a,
  0x1eca400fa23ff1000840805abb0014888036cc2fdc003e082dae7000140806cb0e5b802d4082ef430000c0809c025608008415a68001d008000e381032080a6a46d0c005c2e2b6c00c0080011522a9ec80548883d400043e7c0c0026258320001e257ca400160800db70df33880420817995000dec80420800f7f0058b0800ed75934000a08020770a6140800c0800dfd5dd7e8802c1f8d10003c0797780018063d4800481000071029c48801c08001cf01eae080660802fed091adc84461838f8000a01e444001208312110003308008080146f00604080041012f8001a2faf94000c0800ddb02bf64801e080603700fe908046162714007a0800097088990802808019db01e1208038080275f03be70806603f3d40030080067f00562c803601bed8011e08063670031ec81d602c0b00016081698700162c802a087bdd3000030805a,
  0x8610cf0001bc805a16a9700036220224041a12f450011608008711c537c80b4083150d00010480122ae9d8002a080aaab00094c80042735dc00084f8964000c0486a4004c080078dd94784804e0800a637a6a608038080060d066f7080be080203301d8a48044cb542c001ea24030001008002f9038d30800636de84003208016690278e0803c08002e70911d882260ade2c014405e05c02f4080119b02d6b4815008007b5003084808c080ec2100080c8040060114006c81ec94008408023290014c48008081c06d0000ac802a08008dd003370800608294c00360940a80054b23ff0003c0919cb300003880040805293000f30800602c34c004208002cf080048b014d01003208001df0109ac804201ad880012080051706898c805a089fceb000040806644b4fc0058054b7c007a086d95b0001908066083294005a025af000420805c8701b14c8054,
  0x8bc98001408005bf08005d1005a11007808f9229000020801e78e6fc008e0806553002568801e029a3c00380817671000334804e0a15c000720801aa70031dc8052081b4d9000c188042022344009e0800fd301ed188018078dd800e40800f5b005f00800408000b5080010f136879006008035810004388002087df6f00016c803006d13c00040802f4105c34c805a080035bb410088008069d78007608004430038f4806c08002f5006abc808c03d46c03d60800025adb38080f81bf5b00016080587b00030c80a20809deb004f20808008011050159a0801e0726dc005e08000df0d873880860800515008ac4801808025ab012314804604ef60005615355400f4a1de7c0014d49e04006612a658002e08058ab00236480c0125cc40014082aec30008bc802e3cc3a800240800209011550804a09a01c002208418090000488008080378d025aa8800a1b7524005408027ef01e63c8054,
  0x66e6800220d84a4001408127250023cc8006080010d0cf71080703e5a70000c080107911491880a42b55f0004c08356d10001388056080161b07c934800a080021d099318808c0803a2b003d40805e996b0400e408008a51d9ff482b208045050003a8824e04dee400a02c8164001e0800737d503c0801a080564d001fe4804c08002930066cc802608010a33626d880120803f5f038d4c802a680f90007008010c9033570804408335b9000748803a0698ac0014080020b03055c803004c384002e0350d000320801393036df4818cb04014000a02b7a00018080582b0164d0802c0801f850085b88016080076102d47480140894225000104801e0c87f80004088e1210000c0801e081d9f500084c81e62fd43800de1321ec00020ae4849000008801c080074b0ba9c08080086a73b00014084300337e000080800f07011990803c080007f080035f01fb09003a05ae1c002009cba610000148016,
  0x6a992400120389680048181f780066596aac00240cca94001008051e30130bc82f4080048b125afc81ce08059170019b08020919ed00078080036d05e6408018590810001808059d1004ae080280806dc3000cf0800808000430451008054039a280010080007fd0c1b880200801e6d000e7880760802c8100cbac802c08000bf080031309d8350012081a53f0000d0804e0801a51000d34812a43e960002a27962400ea025d8800bab46c84026a080010f01c7d080c00810a6f0004b08002680aac002a0861bfd0000388004b7ee5000180cbee000140eea380042084d6530000ec804801e8d400ea083a391000070803001be30042604e2fc00300c0e493000004802a08008710058f0801008052c7000c308068703040006c020018008e0810523000114804e089610004208008c398be2480de0801aab011490801808017c9055a4080e60c223c0006,
  0x80db8500299480360207480042030954004a37a240000a080561700303c812c08006a100420c83da08005b3003fa0800608079d90012d4800c7a350c00b2db7068001e08000c703710480c0080033b00e33480bc08063f500033481540800595029b44807a080276b048758800c0b08f000364117e400b80891ea900005480420805281000db080060800d0105268c801a0802f8301d650802808005db026340800e0217e4008a08653d50000b08010080c3cb004ef080380800407295300804cdcc968022a3d3b9401da0800ef9011c20816c08000bf032358802408017e100114080020800d030220c4803c0801da7000ab4802a0808eb1012790804c083758900013880360d932c00607726a4000c08006110267b483600806b570007a4801a08001e70154a0800a065694000208083b1000ad8800a02b2e4000801bc4c007cb62d7c004e085f99b000030827c080260f0221e880144758d0002a,
  0x601670002a0800c9d00d36c80520800cc7009138806808004192cf2d8802808010a500e328800e080044f03148c8024080696b000b9c800a08002ef69bbe0805a0806c5500129c81260fe9a000f618dc5c02703a78bc0290080febd003b54802e3bda9800242df87000020801307007cf48070082296d0009548044080580f009d548048038a8c00060da0980018080352d0173388030080069d0434f8801c08001b70198c0806c09a9b0d000018800e0835a0100007c825e25b4f0003408000ad08003b304b9d9006608084e3003d8c800c0803f910003cc8018080375d0219cc800e0b427800120812a51000dfc802814bf2c00aa08073ab003a70830c08009351926e880fc080055d02ea60801c1a3628002c35d3d00010080017f117ab0806808005770db020803a0841c950001d480929dfda800102b4f28000e080043f031e74800478a9440006099df8009c711000001808383050001508006,
  0x90cdc00407909ec00ec08057a90007b4804e0800883015eb080480808b21004d6081a41fad5801bc0340a002e008005d5005220803808044db022f10800a02c1b400322565980034080585500ab3080120487ec0098071a64001605af30002408011ab10ba08805a05e164002a080438b00330080260801c19006d4c801848934401ea080804b0049b0800e0804b4300665c802804a154003c1e21e4003e04fe70003405f2c80024080149f02b6e080680a4dddd000010801c051798002c08064f10154408022080166d00669c808c0bc6a5b00000480222b6c2000b60806d25015fac83d20808341003cd0813e0cc8e4001e0b36c80028080055d026ef8800e0b4a1c0094080008308000e31ccb25000c082f16d0001ec803c08010e70030cc800601d8f8001208007c9135ec4802a080013703f570800c07ccf8004808009d90729d880181338d800d4,
  0x86627b000080802808000ad016ef080b60824493000c4481b633125800c0080577700098880460821c31000b048002058b280028080222101ba98800c0800ddb00612080300801f8500af80804e08075bb0015548054080091d1922dc806e0800d0300146080765b356c00020801d950015d0802408000ef05b1f8c07008005db08836880560809f73000fd4803404d88c00200c77701000004801c5150040078080010706a734803c080060d5375dc81220802d890221f08090b03ef0006c0c72080064080f209000270815c080016f017a4881e008118e50010688252843e1c001a01ae0000ca080431f00618c805a0800e4b0032b88002092c54001851a7a400420469000012081e23900047c800c087c71b0000448058080981500057c800c080010d0800359011d2500540847b0100005480381977f400a83cf5bc001006f654003809b3b40004117f54007a0800af30073288054080202d00c5e0801e,
  0x2c9fd0002c0264680064080006d048cf0801a080d38700029c80220800313129a388020499378000c110c00004c080109109811880485d9648000e080060d0800805002a7500120800ed1009908800608004b1013f94801606bb200080bd40a00004097d3c5000018805608021c701d87c805e086adbd000150803e080059300cf8c803c6b95b4004044d3e400600a08b4006e0803d33008420800609536c001c4a51f4003608f0dc7000030807a0802f11003d94822e08023bf017ce080600800cb925406083d6080db55005514801e080011503d518801201c1f40056037e2800240e4520003608011ab00176c8022031c5000020800517431f848142072f48002454f960001a19ca2400e40800445015f8c80be080035908006bb005bf9004208007792f2dc4801a7f36f00010080009508001a507bed1000c01f5d8000c080142f03b520803c0800f4d335d7880da0804c7f021fec80ba,
  0xfdacc000c338984002a0878aab00008080be093cb77000024804e08002810800337033799001460c5c0002a02e2c40084083c7db0000ac8028043a4c003031ff4400420808ba9000270801a01ca7400d80804ec1026e1c800c080e63f00036480108c8b840048080277f00a44c80181b9ad4028a4c2940011206347403cc08041f901b3b480300803d7b00374480020801565065fe08004a3ac88000e08029030013f48024064c34002204887000e008053f500385080760806dcd00a6a48078080015d080030500eb150044410ef400282cd624000e083b8970000e080060800a137e367c800cb11cb4001e080004708000b5490c0100520801b410180fc8002033e68001c3542a0002601f84c002a0808a190006808078039290006c01b1480066083b311000164802408028d5001d2c8022084573d000120817c080036d00de38843601fdc402ca08e9c7b000018803c,
  0x2684400540801a3501215c80200524fc00580896f4002ac5d888000e080008b035134801608150790001e080680580300028080009708002c50228c100180801a21000db0801a080db73005e94803a08034570018a880121068b4003c0598bc0054032e8c009208091ed00280081200801a51015d40800a0800cfb0f27b480240804db3000414805404ac6400c0080637700ed6c801889415c00500807057000b7480540b46dc00489d204c001e0803b390005c8801e1f29bc003a08002650281e88024080099b0540008056c6b11400820828ebb0000f080260b3d5c00280b2314000e2a210801500c76e80006adb354008808005650173f4838c080bf7b002744815a08005d108007370032d1018e095dec000a0641a0000808000e50372d0801602b014001e0834ce1000198806c08005bf152250803e0803c11010c04806a01d640002cbe3748007e,
  0xa3595400181301c400260290680012095c7cf00001c804208006cd07433080420c3bcc000409a074700000c80120c924000e6080013d018604803402fb14020616168000120801343010f54807602121000ae34e27c000c08cd03300006c8072037f08005a4d1954004a08002695dc0d0804615579c000201bdc00040080008304a1c0802402f5680044087150d0000b08048080a729000e20827408f771d00001880d40946143000010807e496394000a0800047084e40802c78d438003a08040250014c4802608000351d8fa88004087b487000120801a08074dd00067c80340800313079b0c805a031050001a20990c006008053810004b4805a0810cd300293881c80c767800b40800e711e9bf080580802681014700801e8c5dc4000c5179bc00782ca7a40026080dd5300577080cc0802cb7026608801c080079d0090608014a905380472,
  0x8001cf062af08054080022d013a58800c050370000e0801c450482b4802e0810dd10046c880722384f4001a5cc740004008042f100f5408086081a96b0000d4820e08ea8c500001882d81f4c4800d80cff38017232672400200800b9b00d17480460800241a048088048080006708003cb0796c9001e3c81b4002a0802d49010de8801e080023300ecac81580802e190175f4805a080824f005f6880220b45c4001208008ef0032a0804a0df6f4002808002651a20a48080080144d01cc9c80300873dd7000064801e654aa0000a080022d080035f00936d00020b8f18011e29d57c0014080fda9001bd4801608060f500a2a8800c080823f0086a08078080742d000cf0808004871000ca080359b002e1481fa08016e50046d8829a5eb004002e08006793af818806808015970012f88006497dd4001e0dfc00003a08001b102183480420587b800cc087157b0001b0823008004e107f4f08064031398005a,
  0x8a836700001c80ae0801ec5168ac08006080015bbf869c80100800757053d0c801a0832c890000a0805208046d50076bc807404807c00e208008210151b082480809539011380801604b8ac000e0b3fa8007c0800071080024b0249c10158080665b0060d082080b1d80001238cfac00083c8f74003608074b901a420800608000ef26f16480042a6fcc003e0807fcf0033d0801008003592be9908014066ff800400227e8000e08001c1124c3480900e719c002a080051501ecc880b80801bc500d4e8802a4b6aa400a208010f324c3f080b64a90e4010cd2ec4c02ee80cd3000300372300026081558300088c803c057c1c005408014bd0eaadc80ba2b9ed000066bfb6c001008006b90256d480620802f8100ae20801008032f30081c0801e188ba400bc06d63400061b8f8000363c30dc000608007f7015c3880660800061080007103ac3d00a2a8c5980034,
  0x81116d0014c88012080503f000b148018087190b00016c802e080083f00c528806866a31800101f58b80126081267f000f9c84ca0805d65000aa881ea08018e5000d2c805403081c008a09e2c8003e3310dc00168eec00001a0800199080023b0134d5005408295ff0008cc800a06f330001a0800989002774805403214c001008019a91118f4800e0846f8d0000588006080699701e6a4802808013451d2464803251eac800180801271075a78800608017ff003c148064624a44003c1953fc005c0800c25001e4482e0080017508001cd0a533d03cc47b7c4001e552f3000440804d050179d8802e0283bc002c0896d510000f480a20868fa70001908004026268002c06c37000060818efb0000a4802e08004ff0fd458809608000a305508c80300800af310995c800208005778b82d880480805701000298803010da38001e080028304487c80127c54d8005a16b044002e0802485004638800e,
  0x80031d01d0c4803632d6900038861be0004e020fd40568c7c79400780825009000c3c803801a354011249b6900026080004708000951dab8d0066080a7b90048c88048114bd800a88a07d800062d8d5c003617ef40004c957bb8000c0800419010d10805a02a2c400502a99dc0040081df81000084801e080238f048f00800608017cb006f5480023736f0000a0801d35008e8c80207bfdfc00069b02d000280738c0005008233dd0000a0805403bc38023e085aa6f00009c82900372ac019e0802ce10377e080220fc72c006c268284003e03bd88005808000b307bb88800e08044fb024de48024080024b025bd4821608002934a2b88801c0800d790016b080140821c8001208cc5cf0000148046080160f060b5880200496a80052b539a400600705e4001e08015b520d70880360822ae90010d480120792780008,
  0x2452000940800eef551328803e08026f500536c822217fa980120423658000c0800be1057260801ca7638800060800c8907d6ac8060070134000c026cc4009208128cb003d6080600800d3f00166080240805035029d888004023310005a0802a9700c93c802408001df46eccc8030080046305d75c803e0806221009308801c76770000200807151006a40824c071c6801e03101d80088089aa8f00001880120802ea5094254808a0800067154aa080180800371004590800e08026dd00a0048006021fb8000a0800359dd12f4807866afec0012054d2000020801645075464803a071ad8000603d53c00140809b63007a54801003867c0078dde824002408001f3080045500d23d00260b1e50002a0801faf008bc48058cc75b400204531fc0004c984cc0042080040700f780803008076c3000f608050294b80002a08001fd0a2224804612fa2000d2,
  0x890d51000050801206a54c000a0748f8002c0801f010376c0804208011ab3aba94800c08008690021d4807208003e50548c080fa0801fe102befc801208010690def18803208005ab8fffbc80641bd76400380a595c009a3b8278007e0804d0f00134484880c70353000004802208000b33b55a8817c097748b00001081ba08006792ff93480320c5b88000a21e43c002408278e100030c80120800347010c68803e08000950892248016080011b00e850805008009eb008950800608003a905877480360801025171208800c0800757004460801015a2c00026056224002a08002953396e0800408005ab20a94880120555e4006c080102143632c803c08003010286a480d2080da8d0016808096080175d02e3ec80020cad3000666c3674011208001010157e080c2ac151c02ce0800a5701a04080de08113cf000c248002080134309968080280c159000120800f5300132c80060811bc900120080500813f07001ca08060,
  0x800c0b0ad414818c035ce40132080014b080017f0307a1001e0825c3900008c800a0804ad50004b0804a656fb4000401d424007a03c28001a42ab63800d60824bf5000c848072082366f000108801a02bd9c00360800bfb33a588800a05fe2c006e0805cc30005188070144fd8002a01a5740030084b75b00012c808002f644016c083813100057c80c008001f33366cc81f809ad04001e2cd60000c03800003b1d280800e0803bd1006224807c7e4fd4000e0803b2d00493080780800971003e60800c080013d080017506794900180807f5b004fb8807c080019113de20809c0802f290090a8801a08024290af91c805403ad0c0064080042dd196dc80ba08029050006f080180801ec10d85a08038d1035000240800653033478805e08d8ac00f60800a8100384080da0520040048084949f0000dc8018b75dbc00180804c550110fc802812729c000e441c100012731054001e,
  0x1a99c4009e059288027a08001390fcd5c803c100001d98241c8006035c7000141000025080009d0fb5d900de08001f308c03c80841e06d4009608011a7059ea883400800d0300175880860bbaf5f000004802209ba18006c118230003c081a93f000258808c240d600018081f7d500157080420802225006a548004238b3c008c0802e030012448022b2db68000633eb1400360805d95003f30801e08017bf0a893c80b00802ee700690480be0e75e8014609b1463000014814e0fa1700294316f6800500823fc90008f880d60fd44c001a08509a5000218801c0cc1b0001a0bc2fc007e08219970001c080280800d3d031ad080860801ea100100c8034084414100030c8032080543b00f4d8801e30850400d00275f4008c080e5a30032bc801e13bbc8000c023e1000348ae538002a0800a1f05108480180803a630395dc801e0810d350019f8801a132b8400cc,
  0x3b580001a08005ab003854800c08054df0012dc80660a4b88002808003cb01a3588006080d0ab006b1c800c08003a10a5864804eccea48004802e4e8003808070ed0002688052082a09500092480da040400038e08056f300438c802a080cfb300249080180807f1900f360802c20a6f800d803fda8003a080380b06ca4480b4080518f00180c804e7162e001b208063e9000b6c80941364640024092fd3f00000c80500801da703c5fc800a04baf8003c0842e8d000120802c0808fb3000638804e898424001e1314b00004025de8006230532400c6080534b003ef880540625f000400db99002b4148c2800ac01cfb0003ecd7c84001e0801b8002241f5740050b206e40004080089b002a0c80020800cbb0049588010080058fc4aec880e0085e3800362fab6c00641d850c000c080102b0029f4800c66180c0030,
  0x80038f005a3c810875852c000e080b3a500017880480800115154168805408025f7052e8080a008001c101314080a80801459070fb0800608000e9080010f0da1e5002a023910000208005570045048082b1e418003808002a500d298808429ba300018089185b00002080540b6b58014a08019b50039a480d6b3acd800d808066b9000a08803e299e9c012608198000d6d42a940248080ad45008f3c8160080004f10cb54807e08004c701c0988032080016103c3d480402d4b540030080121f0225fc80080806d0d000c1c8030caeb5c00220800607026130801e08031a902b62c80062b2a0800560c9bfc00ae0263c0000c0f40d800dc080022d01df10801e084abc0044923f2c00420afa68003c0816b0010c08006d301a6e8843e0abad400ae080004903f3c0808001b1c00192080618700c4fc800c0d3c0400220975c000380819cb50001708028,
  0x3b94e4001e080016700d6b08036080003d0800607089f4d001808022bd00080480723789f0001a8b145c000410ea44001a0839ee7000560802233aa4c008c0802c41007664801602908800084d3fd80058023b680020080005904b12880dc0801837016c208470165740000608099e5001e44813c08001518a71f481100280cc008a0598a80040080708d00661880320cf7b4001008006fd0eea34808608004a90049b88010080906d0025f8803608000c73fdf74809e097f46d000010800a0802fdb00078c8026120250007683f31c001808009710028448012024db00048bf508000060801159113a9c80060800d790310f880a4080038f02bba08066080044f08005990042a5000a08002a53d5540802c0d758800280800a39001f388014b15c90000a080563f002cf4801e080e37d003ae08050080e447000b80801008045ef0196e082c0083ac7b0001a0805e08036af0006e480d805192401c8,
  0x9bbfc007e08008dd001b28802e080060d0564b4803c282b3400120ea87000900800529015d5080240800989063048803608002dd6019ec80080d168c001603b040006e079fc4001e08151190005d8801c08055fd0208508062080031d028724807808011fb001ffc820e0812a2d0002a080426062c4003e08006df0068e083de080313900057480600788a4000a13d55000660803cb5001e3c80200801a2300406c80640800bb71576bc8056080017b0dc07080400baab0003808a001300002080220fdc2c00a808019b100102c80440800a210571648046080006508001b13c553900560ca7cad00000480b80a0c8ff00000c803e08007eb0029e08028081522d0000f0802a5519ac006c080877700738c803e08157800a8080f599002fa884560802cb7017d7c80e4085c0db00004c80cc1a9a7400106dc4ac00aa0806c910008c880282a7a58000c0803445002df080aa3597ec000460b49c0024,
  0x80172302be24801408009f503022480222b9068001e08000a30ac824814608000a301f370803a04c044007805784c011a5adf6803800879567000118817a080aa390061ac800a08551ab000270802404e5280026025e44004c0802149001224801808008059d48a48012080166d02c5b080320802047113dd4803c0800f431688d4801e08024d7003868800a40c7ac009e01e2d8002e08004274e252c804a086fe75000038800a252b34001809209370000248014487d5c003c0802af1001724801608036230473288014100dc0001c0803b1100226880a23b4a74001e07888800081130a8000694978c002a0803eff050708804e65d4e400ba0814321002a68804e08126d700398c818608007d319f8e0846808001fd080022300d751001c0591a8007209e6dc000c08000d30a69d4804e08029a7009cc08096080009d0354cc8020717dcc003a0800115057960802a08000a70517bc80a4,
  0x47e41000143789f80046785eec006e080028102cd80807008001c128b2a080120800377db67bc803208074ab00020880125b3e4400040800745022be4802608005db02fc608072070ebc00c613feb000120807e61000514802202aca800500be1f8002810000c7060a088014080b3cb001b10801213edb4002e082b40f000210807e083079900009c82a208009490499f0800c01cc280040080014b0187f882ae08009eb007c9c80400800f4f045cb480320575c800d80800c77081038801c08111fb000270801ad32e54001c50ec5c000608005175118188032081a5ed000f2c804620d8b8001e1e2fc400b064a374000a29eae80018080363b01d5c8805608022b70007c480040a27d40006080587b0042a88026080106925217c8012080065b0893c880040802d65030a50800e0800d4f1b41cc801815db2c0012080018d464ec0801e0fb5cc0018080060d01ff948118,
  0x80006b08000712f3805002a080146b005588805a0803d19008bb4809408000350561cc807408495c007c90213c014a080020b04321881e2084ae4b000094804e08f87800ac18e970001e0800083080062f0473050024080051708f55c803e3d3850003463c558008c0809e3b00095080060800b658c7b5c804e08b63ad0000588024080070954bf60800408005f30072a88020080027700c5f880f00801079006c98829e5923740072080a793004068800e08003fd653e548004bc223c002408f49c000206e8480034081167700414080020342a4011e2a468000c80872e4500005080ae08016cf001fc48036081c93d000508804c139590000e02c7ac00540880fc005a0802987000e6880280d4ce8000602bf8c006694af7001104931f0008e0801a69174cfc81a0080028708002f5028fdd001c16908c00482b956c0012ab6d38046e0804ed7007d1c80202a5bdc002e,
  0x49bbc02ca0944d80004383a30000208009fd0088dc803c16ceec000a08019450037e080420c420c0020080377f03f17c800c080702701364c804208229eb000a008040216480002655379c002a5d3b60005e026b8c000218b6e0002a096764001e60d61000520b30640086d5e42000f4be1358004e14b02c004a080fd7b0000e8802e028e9c001e080004903cc30806e0820cd100008c83fa0800a6705b02080f63a9344009c08068ff0013ec802a080125f00862880260935e33000014800c47c2f40034023634005a023dd8006c7acc1000443278c8003009c3b07000008803c1d7bf0002a1e06a4003471e80c00080800d8d00600480541e0484002e05e560000e02d0ac0028029bec0030021ef4012e081f8ad0001e880061704bc002808041210322bc8098,
  0x800f7f64a58c80660b0850000838fa40004804feb0005208000ad4e5a9c801a080782b007fa8804e1e73cc000a080243d001a888038c91138000a080364d01353c802c080006508001b71c09f50028087116d00009c801a499a4800f00800dab0060588090171ef8000a0800c310020348182080133700a010818413cbd800560802f270ada2c832a0b6b059000008800c0800a990ed350802a080148d003f1c803a080075100a1b880360815f3d002a5480120801f9704cc38803ecebdd4000a080011501309880b408005e70053408030080063d110160801209c2ac000e08003f10261e080460f75840056080a9a30007588048080038f0166b8800c080a5d3003f40801ec73a84007e0808b9100377880520a899c0024024384003808004c123f0a48054084d51f00005c803424c2dc00180865fed000024804e060b10004208006170171fc81380802b69053f34803c08004cf00396c813807746c02b4,
  0x21ba400dc080175d000bac802008144e90008d480c608026650f52c080a0042c0000ce10f064001808017f300098c806a0248a0007ea1dc54012c080a6b500c15c80d40463b40238080d5b5006234806c08618f100011480ba2b8d68004eb1de3c0006080025918d500804a080052708006bb0036d5000a1c54980032088e5d700001c80100800b9b005c7c801a08044ad0371208042a83eb4007008005771ca6dc8026081cc1b00019080b40c014800b2080024b0106d48048153d44000209e270006023e550000c080275302c5d8801e156544002a49d2a802ce4e5e440306080009d080014b02f881007408007135ea3a8800c0800257008680804e081f43500049c800a0800527021930801212219c0038080526d00883c805a0b64d5300000880222f3c34007a080019111981080841de0b8001208003290207748076038f280176042b74001c032ab4003c,
  0x3cbf8002a7c982c00580800ab52ba2bc801408002f506a24c800a0806aa3004d28802a0801f91002b5c807809267b700003c800e0a21225000008802412bf6002d4080064901c4b880064367dc00500801181001e8c8004083131b00048c8008083dbc50000f4801e03e188031e62986400fa0807d53003048800808001af00ef48804808001d30829d8804e091a83b00001c8046080181d08b200802a1bffe40108080277700cc3c80aa9b0b8801680800e950055588012319dd4001c9c398400120a43e800240800c4111e830800641be3c001810569c00a808013af0014048006377fb800360817bcf00015c801408000fb0d354c808208000ef05c880800208f7e9b00002c828005d18c02244d9b34009c0881a400660800599005b90802a08082cf000304802808737590001d480065b5d80004808000f1d953f080300800f29001cb080847b63a8005c08008bd0055308006,
  0x231dc04742ba63c0024bef03c00280d8324000c0804ccd0176f4804e08003590eaf60800c0974b1d000018800c080a1c30003f0800e02260c002206f4b0000808000ad150e00801c0804db3004a2880b48353200060082da000142730b8009c080013984f940802a08b48e10000bc800c086f29500012481cc08619c0128080f2f9000f8c80340b126400060801231001128801e4132d4000608000ad08001c1033a5100fe4dc6bc00463bee780038046b98002ece6814002a080016709b9e88044080391d001900802a01c0e4002406cfec02500800b1b00e75481ce08003ad0081488020080fcfb0000e880ae089208700007480460805f09009000806823e730009c083be2b00014880060800779009bcc806c976e440028080914f00158480243bd47400560800a6740c5b08100080009d11f67080800a30f5d000010807e0850675000034805803560400ce,
  0x253968001408030d7001df0804c8c6298006611d2ac00c608016690b49608318123cf0000c0800dff0012d8806c08004690048008050ca52e000c0080031302ca2082920801999000aa480b426cafc00080fad0c002aac15d000300801af31713d08018317f6000240802221000c088004085623300003080140800ffb0029d880046ad5e000c8080082797fd90802808022670c5400800c08000f1011d7880200bba780006080306700077c802a08016f9039058807008002e303151880c0023cb801b24f13240334080051704146c805006a63c007208009ef0253b8804808e8313000038801008028db023208803608008330073d4801209480ff00001880080804645000c58802801eca8005c7eb840008a916dec001e697f3000ca06c7bc007e0800c7383b7a0805a04571400360fef4000060800d8d25383c803208005f3021470800c1194280072,
  0x800c0b008d848078080c0b30010d480bc080040700730c85260800a93002490808008057890007708006079b64003c08009ad0b0ccc803001d954001608008c301b180802c1639a80010080032937bf788006080428501e7bc800c0800923015624804808e7e59000024800e08008dd583618802228e4ec002a08000e5080015b05c2e1006203931c0010080022d0275ac800e08000f10284e0804802ccb0008808006410800737004b01002a08010e701bec482f6a2ddc000700842e570002a0807e080221b004b24835608915fd0000388058080092b001c98801e04e804004a08023950ce278805e08002ab01e87c81585e6b1c001c080a05700396c80020812235001430803c08098b9005c98806c03f34000129d2004001614aff0001e06bd3c00863e5a480022084d833000144801a0803d79001f1080180800043092a80803c0315e800640803173003b4080cc03c1980038594fb8009c4369000064,
  0x18c9000014756368003a08033eb00144c801e02f9e8003835a08800540802c4104eb9081e602bcf400640ff4a400367ef8d0002aaf74cc012c06444c001e08000ef00f34880c002f0b80002080139f000fbc8042023e6000303a34c000a2100003d8370d480520821a670003d880082f1958004e16e3a4000c4e2dd400546bce24041e07e93000d2154c7400722bc7e8000c080017f00b91080360820f89000894802009b50b9000014802a08009f707c91080be06e21400501c1d6400944624a4006e77105000040800191009a98801a61d1f4002a04d2a000960800455004054801c09dc74000e08000970329e080cc01d15800220807f3300c024802008a37ef00001c800408030df0007ec80680801e710008548078bc2b8c000a0ba168006e0806d2b014f6c8028081cfa30000cc80fc,
  0x3126c001e54df68010aa13e6c00280328740006080bcab0021d880968450f40072080da77002178803601c974003e2e94e0007c08e765b00001880180a3f6801400801f99001fd8808835fd78000643c71c005401e42c000e14379800760802975016134806e0992f0008e255ccc00b00806b4101d5f48054085ea030000bc817a0802d1d00a6188028081658900016880620800a970062ec801008240bf000edc80120805f650026a0802408000e9391518801820b4b8006c08372c50000f0800c119d18009621bcac008c05d7cc0010080025f00f1ec802483754c001a086daef00002883001d9c1800c40aa49001940857a80022218c4c00e4080016134eedc80300800089527a6c80c03c04ec002c08079070056bc80a60800c2f5835188008083750b0000b88054046520006a0800a99aac664802c081e38f000314803a,
  0x36bf000944781e800060800d6915ec348062040468005a08000b5698044800608343c100087882321b3744015803395c001208003cb19ea00800a080d0a300011480f21479f80042088c3e1000064800c0801b9d021e0c80420801c5504cc788016100007f0d4c4c803e3250c00034080abdd0013c8801e033aec003608611b7000030800e0825cfd000074808a759400028e0800cf1001e94801072bba4015208000e50479608072802ff400100802e7f0024b4800608000713f0a50808008017770046d0805a260be400160801d4b01aeb0801202c97c000c3fbb5c008008c0cd100005c802e08000430a2ee880600806c5f0009a8800836d118001608049ab00914480500216ac01000800f0d02d56480260e3390002441b318007683909400320b4ff8004202b96400a0dce744000c40f7f400320802c2f00d04880a008001913ef508802a,
  0x80425b000430804e0e9d0400ac08005091442ac80120800a99005e388002080010108003b3010ab5002e0855f450001088072081302b00045c80a80807d390003fc801402ab5c014ecddee001220b907eb000004805a1ffef8008a0355940010080024100ba6c803e0bb05800120801021025514800408001c105004c80300932c4046201dc880002094110900001c80224769a0001a080605f0011b480307f8f44005a0802ea5014ab8806a08e4ac002a0805ba3000a50809e08088d30002848052080a475000e10802c08000b502231880360800301a32f2c8006084ab0d000040806a0803b390022ec81ce08015c1021f308104081497b0006388034080118d0605a08054080032900d128811c0800445006080803408012b9004f9883300813c7900061880300800aed003498805a6ed6e4001a0c45500012080016f02dd7c800608013c301d140804c08003738ddfc880140800c5b001480815495a9d8006853b618000c,
  0x2ce720001c08008bf23e6088062080030100aa8c801208151550001c0802202b704001a0281d8000c08080150003708036080059300a93480d0089cf5b00009c80140800745003c7480a208024f70007b880a06ed37800fe0803ca70337cc810e080016708005c901ca610070080005308001d309600140fe080226300082480a6058818004a0800517003e3c801e08009f51bb528807203aec4001608000c1080016f0398290044080080f6e48f081540801003077b9880c229bff400160803e0f0095e880060800f43011904800e108110000408008c30d0e7880ba0800d2b0c9954806c196c1401042d6d3c0058080000b08001a35ad7dd405a0809bb70002d081580d89e00220080021d08fd6080e6236c6c005208015410b22f080961b62dc00140721b4003408088930002f4801a56ef400060080110504340081008c4600020a0575f4000255a1080006177d0c001208000fb08001cd00fe190024c2bb700030,
  0x2df7800e00802d3b0a33e8814e080157d005cac807e080010d18a230821208006f702125c802e08039e506f9f08050d90850003c3431680052081857d000204802637d138002204731c0036086bde3000198806e07e86c009a08010872266388026028bf4000408001a507ff2c80aa0800f171a0e6081127a901c003c99b90400980a378c001c080dcd50038dc805c0800eb9010a2c80404aa3b40014080221b025ebc80ba0800049043b9880be03b484000808026ef000ebc8100242fdc00aa4462d8008838be180044080445300263080d80800bcb014260807e025bac01cc080362301566c802a080ca9d0001c8801a08c292700001c8028080266f00c39c801a9c6e800078069590001008000170b7b10802a4f61ac006e0aedc0001686a3cc0032090b865000010806a2f718c005a0235c8031e209c4c00cc0d89fc007a,
  0x800943002ec8806e0275e400060802c230049d0801858ad20000c0800313004c588012081058500088c80b20805d79001a40804408005fb252fe880f4081de7900009080fc0807a590008b8801a11272c000c3de7ac001208088cf0002088030649dd8000a08003df0639e480380800c071ce4ac800a084c0b1000090821208397db000524807c1a23bc0024073dc4003050475c00800803e11004f4c82be08004cf034b508012080a31f00670c80460800955185880808a080112d03dc4481a608005d50aa1e080160800ec311346c801a059e40001608005171e8b74803e3b92b80078631dd8004607205400742c932400ca244320005c080962f008b48806c03c5f0004008039af01fe9081262f594400a41f09ac001c080103f05baf480ae0dfed8004208e922b00003c804425d5ac011e08018eb12ace080420801f750026ac8002059ac8000c089200004c,
  0x4a3cac001e0800e35004fe0801e07467c0006080005908000c51b5da9001e72acec003e080018d0ad660801c080153d003df8809cbade9001020b2164001401b25c003a028f500050080033705f8708034125058025807e64801a401e9f0003291259c00a60801cf9003ba080901b69c000060aaca5700000c802aa167600032080a511000334803c086f4f1000064820831c0a400f005849400300802b310b8734800608004fd0697c88080080069d0030c880060820c2f001514800c024964001e3bfe48001805f1f8006c0801003089a408030041aa00036080b40d000d9c8012080e6ad001a50802e09cabc003e0807f31000898801e08013d5002fbc800c08385eb00004480600811a910013cc808808fc28100002484f217a570000e9716b4000a03024000560800d134534048030080179b0190cc80060804fcf03a71880120800e1d003a048046,
  0x4fa138016e0db9a400ca0635880288086d1802c60892f7d0000d480060819891000a60801c0997980008040448006c080726701904080a621a7040024080857b0051cc806e08015bb000eb08004044c88004a0381c400520a85700002533e540016080050b006420801a2570ec003a0806745001b78801405561000363fcf1c0016081d839000e58800608006c500533480660800dc9002be080a80a983000620800a8b1a5a148036442220009c08002b352af1885f40804937023980801601b81c000e041428002e0800751009e4c8032039278003029129800100801f6700dd58800e2d232c003a2d44e8003009d758900001880780815a5b000a08802a01ec6c002609c29e30000088010144468000869e0080006082bce50007048016a6a31000ae447edc0026080f4a3000818802e08027c1005ea48018,
  0x800107151a1c8158080586f00401c800a069210003c0800ce300271880300956fef000018804e06f23400080c49f400460ae660001a0295240004080399505d5dc807a08020290ea47080cc07a2280012105164003a08220210003c0809010eae0003608006110250ec810a0800da3003e20830607e5b402d608256c7000788800a080003b1aec2c805a71ce20002c08016f70a96d8801808430f70000588094080205f002fd080aa08024790b1e2c80160dd9d0002a080134f034644800608b290003c083f9bb000078800c08006230387008006080204d00179480180589ec00960b2c6800140807c07001970801608320b7000084807208000f11398608018252030001e2df87c00023f43d00036088b8c002e08207f500013880a810dc58005c030a60002208015c11b2d24800c08005d565b65c802c0c5beb100000480642cc4fc00a80800829038154806e,
  0xbe798400540562f4003a080074f0021c0802c0800d8100cba8801008002930070088002081b09d0000f480a008044230025ec80060800dfd6c21d8802a0802fdd03348c80c608023450067388006268ac4005a0805293003df880c2080079d03087480280801229006ad48188078884007213805000a008004938e7070815e01d6e403760e38c800202ed8180012080403f04999480280808609000384807209366370000308026a36e04002a19535000180804c570004c0800a080078b12fe3480069e9ca00014d124180040244c68002a0801d99042edc8054d2c18c007208293d10005e8802a0fcc2400a4082e79f0000d4819808006fb00a274805a0803623004f58800a080057706a164802a08002a1025a70803608d86c700006c803c0b33ac004208056f3001ea880c2149e3c01bc6b081c00a00801d7112854481162928e00004080031d16f0c88092073ab400a0,
  0x5b97c003c0803aeb03dd848070027114000e9d4528002e093abc000e0897200018080055d0d4c3080dc0800cf700db7881040807bb30046d083f6080689900043c80d824c394000c0805df100143c807c08001cd07413c80601adb64001406019400348d7614001a0801fd3009a40802e080570500039c814408a1bc001a363548006482ffe00012146cc4003c08007451800b4801408000e90442fc802e1a5440002408000d301c968803602fc1c00482d67d400440389a400280800305064164802a0803079001770803c18000074bfca8803008000e908007370119e9001a01af24002208004eb00360080d20805e2100dd1c801e0800191066a2080380808d410004308040080388f014d90807e25be34029ccc4cc402e054dfd4002408008db00ec1c80562f325800760aab7400027aa418005808002e31d11f8805c080078d010a90808a,
  0x8129e50017c48048395184003c38958c0012080118d167d48806eaaca74000608026050040f080f614918c003a08043cf000e7081320800f170d680c801408049e5000d648042206fc0005a081ea9700193c800a08008dd0071e8805008001a31f02e8808202691c0012082097b00033084146fe9e8000201befc001843e91c001e2ad5b8006008097b100c8d88010082d5db0009d8801408023b10abe50802a08011e7072c5c805808028df00b3c4806808000e50c19dc801209c3980024080015d662b108028520380005c080136901c6d8801c0725d0004a0dc7fc00120800233020be880546554b000720526540018480adc004e080230300fc80807001c9e000740cd2b800640824583000090800e28ea6400064412a800a008033fd011fb8803e0814227000c1c801208032cb03c4488046080258d001674804a0828d2d000458803c02b2d00042,
  0x7d012c001e081bd0d001d60801c0504a800b0019fd800180801e2f000c9880100801e6d0a0248801a08093b30001f4801608048cd000a088014206e90006a0805e0d0043d480183057e4006208002a1070dc8801c1a36d0000663ddc4003601e9a8011a080432700e13c80b608001011896c8801c046e60012c08000832e2b888110080130d0b6c48806c03a6100058c02d60003e08008410044848030accad40220080563901aed4801a39a5700082080933d00315c803c041b140038080004f080014b0b34150088080a0c006e080009d17ff98801226b994000a080003b144300801e0803ee7022d34804a080510d0101908052314e5c008073f9ac00a603e34000e608005bf0301648226487a2800c0080042546b5b880500800d2b017f988046230eec003e0806631003400800cb2c8c800220805f33000f24800e08008290031b88016093b19900000c80cc,
  0x1ba00002a081c171001b1c8004021684001875681c00740801d21000f3482da03a0c8004227b24400545260a4003001bce400420bbe48005a05844c00e0083c9350002d4807e080134306518880b441c4d001f8764000000a08001d3100bcc801a08005f300276880540804561005b308012080307100781480b808189dd00009c8036a5b910000e08012c104196c803410610400560ed9e000280800eb70040b0801201abec0002a16fa80040080084138db58800e20342c00040818dc002a080b9150015f08108083fd930002a0807e080042500d10480060801a1701d1788044080642b004810800a23d414002a08000650902b8800e026abc00a6395d0000de02d0fc001209ff6000181000025800b5080080311e0003a080017b02727c806c0264fc00de5b38a800e00c1018006c08001cf09e24081f2,
  0x800449077da080820800b990426cc80060800b47018b7080180803bb901bae0809808011c3000f50801c11deb8000e08004190046c4801008016a90e3dfc80488ed6040018ac43ac000608019a9055230809e080040700ec9c80ae080292105b3288034081cb0d00009080065e55c4002aa9ee7000260893b400760800eef01e04880180807dbf00181881140be44000fc080015b00c378819e4da2ac011c0803ae50014848006081cc810000f8807e080011b08001a5076a0d005e210f90009e08012b90149a4804e08d0141000028805e0800dc708496c80600392c400fc08019ed0b8314803e03f47800180809517004288802acca63c00120806d610058a08034046668004416bbf0001004aa9000ea01f76400d410c3cc025c5dc51c00320898e4b00003880720815c950005d48004080da0900108c801a0801d4118c998806408baca3000030801a081242d0006ec803608273ef0001f08078,
  0x133710000808010e7001be080340f0f78000e0817e43000c5c8006207830007c0800c0b015438806e14c4ec000a0801bbf006b288032080038f060e24800a08140db00081080e40bf71800080307780004080025102db70800e49448c001e1b47080024080183502465080b2050f4c0024086ba3d00014480980f1ff403360805bf1001918800612b2dc004202445800040809ab700297080cc22d83800a2080348b00054c81761145d80040a8dcf8008c9f4c90008e08000c7065244800620000056521e88008cf4b680060080872b0044a8801c080033d5dee808030080023b0270608008022070002e028ca400060802be7000528808401a0a0009c082ad570000a8803e0801f9d004f9c80ae29e070004e081b7c700025c83360801567000bc8814408002d708003010065010022080201101f29c8030248f4c002a080d8ad000648806e0477bc01e6,
  0x5d594003008019cf00762c801a08000b302ec40800614c27c000416095c008cd2aae4000609d596d00000880049f0c00002c082494d0001288046185c1c004e080014b7ca880808c7095b8008208004450f5ab480b40800713011f1c803e02f98000066fcd3c00820c64b001760c86d400a6cb6d78026c080040900ed20808808001750a3d70801810c860001a080059500d31c800a08002594a9ad880384265f8006404f560008c08069a30011f8803a0f311400d2080160f000db080ce088fdb900001c80360803d1b0004a88036d0228400480801b4f0036a4804e0801f4b000f70805808001af6bf3a0805c08029110017388048080e375002b28801c080390103ac208020081008d0001a0802e42e334003c0800083be0a64801e08006d9176f10807a8faaf404c0080326f00063c803c0228b40050080009da931b480040204e402600298240046,
  0x75d480022085cd40008080368b03b09c800a08265f9000d2080440800e1d0a355880f008115d90002d8800616c82c000a097e8d9000018809001c9c8000608012732c57ac8008080202901691c80842670040276530de8042a0bbf4400f0080142120bd7c80200805db9016534802a0399a00006080020b0c029c80520800b89002430802459a048001a0b8d84003a0800e09005100802a0800a4907a22c80148383f4000a0df590007e09caa4000818442c003c080109d2f7bfc801868f564000a0937bd9000018801e08023590022a48066025c20003608005cf00a854801a080253d031f00802208360e30000cc806e0564e00010080021d037bc08024080016101f428802c094960009c79c9a8009608165c70002e4808a08007c90033c881e60804bf7001bec804602b9b000962ee5f4006e0800dbd00225881b4080005904b96082e4080074f138e188022,
  0xf7f580028c01188003e0391f400dea1dd00005a04dc44001e0849df30000d080460837a0900011480624484c0000c0f5c3800180ed038004c07f560003008239c5000180800c027288001a08000c105210c801808003d706adb4800a08b13ef000030800638c7b4000c080031d00f624802a0221e8007801e2b8000e080e287003ac4807c02a72c001e08096a1001128800608003354dd72c806608034ff0113a0800c089358025429d5e00078055d500022b511240134082dbcb0000dc83a6044058003607ec24001e08002e3331110807808035c3005760802a080071f0338c480200801183299e54805276add8003247824400120803ee70018a0801e3382840064080043f370bfc802a038508006e25f67c0030aac2fc00288c451c002407872c00661000007d2c82880e4080b993003960808c,
  0x93f04001c5ed364002a5a3e10006e0b459c0052081a1a9000ab0808a047f64002a08005d500e65880ba2d657c000e08010a51e96f8802818a2d80024080187d008e80802a0802c870a70ac809c0803c5300048c802c090fbc00280800a633de2f4803008000b308002cf01fd4d007a08027af001f4880c6082c64d00097481b6789a0000180861b0004848a040004218d33c005203ab78004808000b301cff88026080080f81bd4c801c080204700daac8018082419700017480120803fbf0017d0804e0b54dc0078062cdc0098080c42d000cc4801e084375f00012880485cba18000608005d113219480280800115016314801e08004bd3aabb080b406f97800622d7f4c05700804c6101fc34801c0805297003dbc8042080110500fbe8801238dd74000608004c111a49880c0046de8005a9c3aec00187a775c0014083628300031c8028021ccc001a,
  0x396c000c8080050302d9b08072080251900090480040800713002844801408011a10060bc800446eb340006080062f3a24988036080240500531c8012b2261800300ffc18003c08013d906c120813a08001251c43848046080e9ef000f6080de2a7fa40062307a2000a6080047f00324c800e42c5a8005a0808245000a0480060802e2d00069881e6372d7c02b2082422d000158801c34f89000a808004ff0099c0805a2c7e64005c0f7cfc00580801537005a3c805006415400160801ebb001818800c0800115080029301df41000e08010390016ac8004081f23d00018c802a02c6e8001a22838c00220800683006330804203195c006208002bd00f1d88042115534028e12425800ba1fc31c02d6241288003c01d6f0003a080577d00077480060207f0000804f7c0007e09721c0004588984003008006df013164800c0f37d40014,
  0x831b2b00041880669f17bc0034083af6d0003e4807808159ad0002c4801208000a3056130802064c450001219463c004608052c3021c00804408002c50242f880400800665091308823a03930c0170080694f00067c8226080006102a738820c080016f00df408088080013900fc30805006c2f0000c0808d0d000688801ea507c40052080094d0a135880920800ce50012d4800422de5c0008080246b01118c801e080a1ad00dae0801628a184010e080046300dd288060081a869000168801e080026908af0c80200809f61000d6c8006080366b00a9f0802e4a361c00260438b80042080328d002a4c803609ce48002808117a90002e8802608008e905a9ec810820656c004e080addb0001d0801c080008308002ab0711d9002a0c59dc0060cf8b440098b8991c01ce084214300003881a208012af0a51a482f607902800ac08002390fc5d0803e028a5c007002586c00780800067161f648042,
  0x2ed808004408002a145aff08060080022d054ad080a60801c190034bc8102080368f004f8080a202b584022892c3c401a445acd400020802ce9001c608036b36e34002a0800dd3749e60803608021e9006094808208000b508003010d8f3100680804ea100e120805a0800397006034800a08000670733f8805404da9000440866b7b000028806616046c00e209e6e800b6aa91dc004025caf4003002dbc40116022ba000180836107000170800a08043570003e48006080032bce17b0806e70141c00040805f0900f3cc80440800a810016f4803a05d1b000980804a57000f40851c1598980048923c48001208b7cb300001480d6080059300d15880507d0c78002e080621700396c805a0801d5d0281b880780800f0d007ff8802604d08400cc022e7c0016081d38001202dd44000c0af1dc003c1334940038141d2400220810ca3000330802c,
  0xcfdc8013a4f91cc00880804c0700dd7c800e0809b6300018880b808023a7031f98800c080020901f950801e080664d011ae4801e08001a3014d4881fe0841fe300003c80c808012c103140c80f40802975065ae480120dd10000140807ba100135880160800c9120111481340c41b4007621211800ea08048ef0059dc804a08020770009d0801003b19000080825e9b000440800c01bd880012083207b0000c480b2080236b001c208062080346903df948016078a50024c0803f8b006258801e0800469037a4c800c094e6c00321527a0004e0804c0d034dbc80a208000a7018100802a0803a15003694800608007eb025de080060800f4300118c804e649e380210084aa8007c40cb600026085e88300018480120809215000f5080820800e4b00fd5c80a8080286700c0cc80320800355011c48802e08035d500b4e48072121ed80014080762100029080240fe6f8009c5ad0700084082b4830001d88058,
  0x164988000c08000951d4b4080500800aabd370e08022080ca09001cbc80ba0819937000378800e085cd1d0000ac80360800161012fa080060707b400363db3e8001c0800a7f07c8308026080015d08111c804804feac005208000a31868d08092080300d099704805408002939ef8b4814a08031210065f0801e083ffc000a08012d112ac80805a05e44c00780b91240030080076d014ba48026080c3006540806bbf003a5880040ee380001208025d900ea24800e0dcc400094080017b080033d03ba49001208009430dfd04801e08004e1429708800eabcd9c001008005e7008f3480260802db5045e50801612bcf4004e0800223023628805010aea8007e08035bd07223c80060801e49001cc080040800b29019e4880060801d95000c6c806e23be50004608008dd016ddc8020069a34000a081db0000c08009eb00a7b88030925128004408005773506b0805208009230fa614802008004bd12b62c806a,
  0x8018d701eedc8050080cee7000cdc801c08004bd00d50c802c0800f1700154c804e2aecf801ce081632500174482b20801c1900609880540b0bc00060080003d047f8080100800049080006703e761000c088218006e66a0b40028080062b0486b4809e080191b010220808e081cde70000cc801a0800ae737f430802203720c00301633d4003620118000120805cd1000f6c801208030cb0054d880080284480022091fbc007a0808675002d1080585fdb4000148ef83800160806aa300af2c800e09755dd0000108034078618005a088220b00003c805a080f517001e00804e152064002a0800eed0040b0803c08010fd0ee9088018142218001408022db03794080361c5e8c005e086cb2d00004880780989e801b65fe43400080801625000afc802e028ad000560808c1d001b1c8202080017b2599e0839808052610023308042080550d0204f48078081a53d0002bc801cb530140036,
  0x5f86c00100800133187a34801a08078590008f0804c0801279006978801e01d31c0008080142f3816a4804608057af0046e0805415424800960407c4000208026c3002df8803a7a6454005a032a6000380852c4f0000d0804009b49000624f8bfc00a00800281175fd4805008004e10f42a480040801597000e34802408007db003ffc8012069fa800360726cc000211df68005a08005ab028fac8046080013701f4e8805a020994000e08000978495c8802409424530000108088080122b3efd008036080d2590020048006a64208004a080134f003f8c8196064b18013a7e3c8c00fa0281a0008635c47c00d60800ec3008aa8802008077ef014c18804608001193a464c814a0863e8002c08003050053f0803608007cd00ced480de02673800280800d8b0d1b0880868dfcdc01cc0805f4700f7ec800c24c0fc000c37a3f4005608008db0030588022,
  0x8b5ea400ea080066565f9c08042080044f006904800608285df000290806410edc8006e080a00d0039c4806a0439680090080d96d000e58844601d1c4001008007cd01a6ac806008002bd048fe4802a0203e8005a08bd1b1000084802608002a16b906880220813027000174805a072960015cad4e2800660dceb40062080135d001a988088080944f0058c880660800e8f0658ec80080800a63002bdc800c01deac00360802f4b000e0880420800d8b004ccc800c082793d000a24800a0800c912b0338806c080035b014be080120800a8b00285c805608077000e42ef558015005b2b800a202029c031e0809af300398881b093339800040800e9b007680804e365c6400060808db5003078800e03a8c4008a0803901001fb88004b30520001801d9d000900800a6700513080b602cdec00103e1e1c0036373d2800540801b41092910805a08021b501a8d4802c,
  0x8784ff00003480105e926c000e0801d9902fae0801608000530d80fc8018080595d0011c4805c0db86c005e19f1d002521ca90400a2080b567000528800850d7b8003408002d70800a21005191004e08030c701e8c48018080169301563c806e08001e70c6938801e0814bb700326c801c080021d0800599010eb500140da35400941ffa64001a08001a50d963080ee77de3401dc08025810219ec80540b3384002408001070b4824802a020a08009608001d3080080f00ce5500360800aed01b820807208538550000f485c20800083080059f0243190030087b93d0000788066081495d0035f4800c0804121028aac8036748b480048080000d207df880021335c40016092d8070000188012055ddc0026080854f00b338804608055f3000ce4806c912bdc002010000a71c9544803c05e2a4005e0801f4b004080803c0b24b8000ebbe26c000c355124004009506d70000248044080a0570001fc803a080031301cbd88062,
  0x291da8001608037f1018114803c514e9c00c802fc9c002255017000d8080007f36132080d20802d1f0005dc806646dfd0000808009a307922080de6e0aac00241c43bc00cc0801169057934802e08000c10149e880aa07db9400d803c1fc008a080c6a900269080960800347110e84801c080144d0d857c8050080003508001af069015004008009fd021a2c8032080a70f00078882560800a3d06419480a80800425020b5c8102125298004208027c101646482120800209060b00809c08090c5001a688004080671f000e40805a0ba0fc00360880993000060804808413d10000f0802c08028f7000a4880180800d2100a8c880ca08009710259a4808620b468004c0800e7107d730800e03de440040765414005c0800607006a04801608189a10001b0800820864000125f7ca4000408005db144d2c806c08016692079fc81520880fbd0000e8829486e0d00082622a04000608030670082208062,
  0xdcf1800280801a87018bb8800208002570068a48040080fb2f0046ec80686033d4004829452400100806641007224805065638c000464e1a4002408004c10049d4803081f624006008009771339bc804208003df02b7a081b666243c001a01ad4000362ed1a400ae0801d1b001b68815c083e61d00064082be1fcf9c002a01a5300022080a8d700ad7c800c30690c0012086d0fd0001508014080059500cf388042080a6bb00022c800406a67400e02c27e4007e080218500a88080ac082fe5500007880020abc140060d9a44c002208001e7029be080800800fa7015c20801e0800115123e1480120803c170022c080228b25ac008a226a2800540800d3f15ec4080540962880570277e78000c5bbf60001e080043f0cca2c800808a6f3900008c80228535f0002608006490693bc8016262128003009b6e80002081314d0000ec8036,
  0x80025f1272b4804423030c00220803f0d000ee8805a08002bd00ed848018080130d03b3348050080048100a274800c08214b50003d48022291d0800f806179800a801e3e80232d539cc00500c0d940066362318003a50efd4003208732410001c0808e0efae400420805047003660801209c603700000c801a080477d00f29880040800971004a4080480635100212495dcc00ee08016331d83b0815821a400002408048190307888082080026502c37c803e08009eb023078802a1b01c40088172c7400022f05d0007c4540380078080366b02a8e88012080050300bcdc806608006d301009880a4080146f03937080700801d0910ee10804a093085f00001c81a42adc6400e235ee9002a80822d110000a080160347640060080006707a6f4800c3001ec01340800ef90022e480541899ec00de080b10700043080aec3e804001608000ef08007270104290020,
  0x86748001417c390001e04583c00460800d4f006ee8801a01ceec00040804c6100eba4800e0a246c3000010800a408e940092080015b26a008800c03caa000940206b8012e7e0be4005208012df05c958833c73398002ba080028d034aa4800a080079f25f0988014080d537000110804208002f905fe34805e08015f7015ff0803c08002b33ba258800c080005302c100800807f970002a08021490009748028080571f00288c801e080612d014910803208001a508001c1127b050028073cbc000e08000e3080024b013b41001c08023291388b8810408035e700fd008076687f5400860800b6f005098800a07b6e4004a038c600004080159700f558803260103c00c61995880082081bdc01586cae0404784759bc0036080184d1bd878802a1587b4000e080d939005368803c08814e50000b080660803b2d00152c80280803ebf000474803e271d7800460800dd50493d4803c,
  0x1421bc00c6080002b08c230807205786c038a08002930a19c88054050930004008016d300b610803c080125306847880180849a5100031880e4080013d08005db011761010ec9b6ac002008002dd005cb4807008006fd2114f48006080243d0faed8806c08005519e79c080068655e4001a08002bd01bd00808203e724004a0801f91000fb880180800c4106249880ca1f3d9400261ee738007231ed0c00302e0e8c008208002c51212908044080f79d001418823247b1ac01f8080403f0006e4801824f21c001e0908ee100004880540802a25053ee0800208006490a664c802e08002410693c0807a02fd4c007e39cf5000d603c714002408006d90e2854811c080078d002fb480b202bd40001e08013812fafe4807a080059f0762b080060809da500218c8028033a8c001a08dbeff0000808022080245f00069c80240801ead04af6480323fbc3001180835a4f0000608036d278cc001e,
  0x41850005c08049ab00ab9880be16269c002608000f10472d0803028dcf000940801669011c28818608b921b000024815808029e30031dc8030d77364005408001b103985c8012024140004e080277301f0cc80040800e6b02aa2c801e08010a5171960801208283870001ec806c081f37b000a14804e080624b005658800e15e2b4028808428a500008c801c06549c002c028bec007801fde401660800d0304e1b08008084cadd000040804601ac94000c080036d09d40480bc383a44005206f90004460ac4fc0040081aa5b0012cc80cc08101ff00018c80b002333c002a8aafe8000408010f3146ca0809602df84005a01f740002c19b7d8002a040bdc001808005c900653c801c0803ff104ab4480c8080cee3000afc80286cc69c00242e3b840110080228500c0448028080251300837c8002165ef0008a5952a4005e080152502dfc08062,
  0x1c143c000e1bf5f000660549ec007e89d938010c09ce70006602b0d400664fa50800480805d95024a38802c0801fe700935080060723dc000a0801a7b000db0803c0845ac10000488012080013308001f304479d00660831a2f0001c880060800f250012fc8008080248500799c801008129c700011480121e9b88002a080640901a04c800e080db23005498800403c750008008085cd000cd08090080040703e450807c080150b0064088006080da7b00096c804221d4280044080065b006ce0806008049df012320801c080043f6cdb7880aa396794001e081b3530002788076080006108e404801208be18900004880720800d79089b1481d64e07d80238081e8a5001248803008001c9080024b0229090006d6d6dc0086497bf000d608000890236c481fa080064d0047b080220801d2114dfb4803801cedc003c03ed7c0042080078db96840800a08017b90031a4804e197f1000840c3378006c,
  0x80dff30070a8805e0803f6702f0c483205b5cf40010080562f00af8c80a8,
]

theorem S0 : RSFrame.seg 52999744000000 52999744999184 0x410400000110500114000115141000414451414450104554400001151044051044514410504004440014550010410405410110004111440011411510144440010500100055055510411004540410504550150451044015501440411410405440514510401010100044415001511540114451455115454445510454514451450551451554455145555451505551550555154554554115551455555455454515505514541554554454514555555515415515554555555555554555154555515555555554555544555451555155455555555515515545555555555555554515455555555555555555551555555555511555555455555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999743991808 0x0 D0 8678 = true := by decide +kernel

theorem F : RSFrame.finOK 52999744000000 52999745000000 52999744999184 0x410400000110500114000115141000414451414450104554400001151044051044514410504004440014550010410405410110004111440011411510144440010500100055055510411004540410504550150451044015501440411410405440514510401010100044415001511540114451455115454445510454514451450551451554455145555451505551550555154554554115551455555455454515505514541554554454514555555515415515554555555555554555154555515555555554555544555451555155455555555515515545555555555555554515455555555555555555551555555555511555555455555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999744 * 1000000 ≤ n → n < 52999745 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999744000000 52999743991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999744 <= b) (hhi : b < 52999745) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999744 52999745 RSData.cov b hb hlo hhi
