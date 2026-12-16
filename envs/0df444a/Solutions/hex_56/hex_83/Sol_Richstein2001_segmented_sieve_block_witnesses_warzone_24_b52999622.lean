-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999622
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:46.262824+00:00
-- url     : https://prove2.me/submissions/b6bab353-7aa7-4e45-8ff6-8849304a3fc7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999622. Every even n in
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
  0x9741af000020830a08152c90006e4803c080038f0118748062080008903d810800c08006f7003ba8800a080809500060c808008001eb0185ec8004080246b07d55c80720800fa1059e68803c0801c7300ab00805c834a28003608001cd0800409018245002804425c009c0800e59117b6480260811975001268800c080789500f550801c29e30800020805d5500a0b48084465af400280800337005afc8012080042526fc2880e4255ff0077a054354015c02b7dc00080804a8100e4a4802a4222a0001e08002d70161d4801208032a703d000801008004eb0c19e080440818d730025e88070080040730df98803228789c00600800565003c8c80300804d0f00304c803c1735640024bb4444005808007090aead48084081df890009fc801223b0f800204faa980042080281f001acc8052080a301000ab0800208033cb00293c801c0fa02c002008004690037c48040080e761000264803c52a46c005008306cd00004c95f2,
  0x2e052c004812b4a4001e080243d000d18803408000ef0544e0808a0805eb700ebec80563aee60002a0800d8b090c2c8052183a38005a23d7d4003208000b508001f30e395100660808c8f0004e48060ada0d4000c08014b700abd48046080026b04bf6080200228e0001008000597cec008030080112701b7e0805404c308001208000490833c4827e0b6dce1000008805a46903c006002e424005e3e9c58050a0811939002a848020971c740072280f90001e037acc004e08e4f800a6080022d8bf674800c09fccc005a0800d01061f808002de064c006a0800ab5002988802c0806139000850802a6ab05c0018052a9c002a0768b8002201d91c002404f704002a080050b0457c8800208ccfb300002c802e16636800980801583003758802a02ec04009a080033d3da58080d80801a171132b080060800599018f9c83ce081434700128881a4,
  0x8000653c5370804a080c9970045d4802808000430800287084ded0080083e7d900005c806a021ca8000208007450044d4803028893400dc021924001e08013f300b880802c080236b115fe8818408008150027608018d245300006035e4400da12b6b000664022d4008405470c01b60802ec1006e508076080083f0049a4843a08003a108005ad004b51010250e9dc001608013930014a080121cfadc000e08001f70186e08016486fb4007e01bbe800181e8f2800180847fed0000488056054cd4001e08006df04fed0807635a9cc01b8491624013c080146b04e09c801809e7840048bb92e400420800ffd09f588804a080224b0966bc801e296d58004c0800e751c827080980f2200001e0800a21c3b8ac801cb369c4001405990c003608077e10045e8801c080076d00cb4080ec09804801780805897016b78859a87fd44003208c9200066,
  0x800137011040802c0800f5300daf88012bec5bc005a7cd0300018852a600018040d900004d0330800b07bd7a80064083788f000600803805e57000120389e4002434dbfc000c080f637000154807c0802bbd0005ac800608bce33000078802a02004c024008000ef1cbbf481be019fb8001c755b80006207385c000c0800f07033eec808208005931b2b20804808032630033f0801a9b0564001e080bd590003208034bd32b800243af29005600802a0101fcd0800a0808da7001f44804a080006708000ef0e1bc90018083857300008880ac0801b23094500809c0f34f8003c04e750003608011e7003894800e09ec68001e07604c000c1857f400a8080a309002f3c80a201d1a000a008f160026008002e307e8e08004293e680002084834700022c805e08001153239b880020809257002044802a1181c001d80216f00240,
  0x42504000207fef800c40805a11003c3080025e7a2c003c0801f9d0017fc803c0800bc3008da4801203bea8004017bdb800020834b8300021480220fa77000740805e2b0026f8820e0806e15005eec806e2a17f001bc080275300120881500ac198008e0800f310017f480060801445001a10803814c5c00042175304014a399fb800c6083b5370002fc8022229a5800300801d3f001f68817a31535400ce08618800040833f29000120803207cbbc0010c9020400424420c80018143d48001e080068511b65c802c08003df08004490077bd00dc3fecf4019e0801c090052208044990458005e0800cf10190a4802c12136400b80826779000504824c08010510f468c811608f3f0000a080a2bb00066c800c080254b0123cc800208063ef0003e080480811d3b001730800608042890117ec8066c7479802080800623003eb882d61ec27c001e,
  0x88fc8900003480c00800287008354800c0818daf0015c4803a08015f7006ae0801e787e54000e0802965005728807608004c700435c800857d42400160be1a000060805029000e7c8018081cc810005948014021c4c00120800bcf00219880d608c4435000054805a45d15800e0081aba90006088432080159100b00c82d61330e8005e084e6a900018c812c29c2d4001a0800ec3018fe0800a084744005c080035b01f5f48028080003514b0a48090d3adfc00240aa1cc003008005ad013eb48066599bb000140800fa15f5208800a08002a500d674800e0802803000638810c0800527005940806208003fd080050b0061e5009a080008b09262880360800b8d036ef48032080f02f000f388016084f63d0001a4802c987214013c0800ad91d228480e008019930076f482080952f23000024818c080aabf001cd480021cedd000788389a001b408070870011b880c0091de801ec08001eb37d760800808051b9000550800a,
  0x123d3c000a0800eb1015588803612576c0006080006105b200808608232a50006dc8064213d5c00060810d27000660800e039e8c002806531c000c01f11c000e1000025641080803608008290d9acc82260807133002ad881ec08006230595b0803608001df1c1eec807e28c78800324fb2e4003a08b3d5f000030800208001fd18d45480900802a550c1784820e081e77900087083b024a3f00022308064000e08016e10040d0800631abcc004208020ff028520802e08026dd001dc4801e0801e2f0975188048080881f004008806002167800020804aed000794800a3bb6e000020800233029e6c804e01d380003057c3e0004008004690ceee0800607ef24002c7664ec00060800139082e708054c555c8008a0801609020d6480e407946c03ee080201b00add081403b3230007808030670044e0809a0800f590759fc82400b8f2c009211d028004e,
  0x8435d30001f8811c71698000420801acf001f9c801080a114000e08009253fca4081183bf7f0007a0836f7d0005b480280818e4b00047480321aa47800be5ae31c00b60801db301d20080e80800355011d308186d23c9c006262de2000d808016d3001cf080040801b59006af8803013cab8003c0808f450101d080e6080f2bd0021ac8096080296f0190288040080413f000d3880240c3a5000a401d25800040212400234080007f080095f01eb290008080033d011c38800408052c7003b408032086431900007c802e080004308000d35c7d8100c808004550c46d0802a16e1ac0006680d7000780802573000760802408975250000e8806a0801039082e9c82660811fe3000a18801c08222bf000180801408004490589188024691750009c0800b9b5580f8817a081884100010c8006ce40f8003c080089b0ec2a0802808019b1000e70817c0805b19000788830608006df03bbf4805801a16c0066080048103b4f08002,
  0x2ef15c001201a2c0010808018550ae070810e02afac03a0082ae2f0004d4807808706a3000024806e0800f0b06c6c8801c0800c2525f17080180806403000c608006100011902d5648014032a14000a080121f0047b880320fe54c00042879ac000e02123000cc08003470366b88028081de55000768806c08075070004b0810e080690d01ec6c800e08011c3046328822c06f180003c0805c0b02aeb882d83601580018080d811007978805a080150b001aec803c082d77300014c822e08004fd34d32080d008000890800209034e01014608001d303701c801e03d2c8003008020e7001aa8801666924c004e0809ba100ba30800c0800a7f006768806c27b3a00044024ec800280811b2100025880180801c4b054648801e08000498fd534806e0805cdd006d00802e0801b310035ac804e0800eb70118088164080064797a5c080362545c40010080302900cf3c8024080003d08001750b9d0d000e08021c7002650822608330610000548126,
  0x8001bb00c780803c0803b5f0232c88084080075105040080300a47600024b34b28009209280e1000044803c080028d05c0a4804208012bf01fa1880120808a6d001534802208002bd07d9d082760800f53002bbc8318068364004a080122321f9e08004080011905989880120808867001914802c32dcec00a0080071300324c8396336c9000205c261000220800eb909000c80560801669004f00808a2bb47c00120456c80030184358002a0250e4000c080e129000bbc803026c6a40012128a58001808063c5004898800c0801c730019d08004388a580024080025708003fd00bee10008040a50001c08001670988c88012081124f0008648020080006d1e053c803a08461a50000c0800e088492b000094802402b8dc0004080bf4d00063c8042080ce210001b0812c0800a7b0097c88306080a8fd00465c801a1b1208000c080060702bca0804008037a3016860802c35bb58000c080004f08002810412d10066,
  0x963700076080118d07d57485720800b29030800800a13302c000c03411c003c0800653002d6c805a9a82b802e229e47c001208a840005c0830929000058801608bed5d000084803608023c501adf080561c312400540801807012a9c8028080109d001a4c800e5ec870004274d034001630cf00008c08002a57f20888018275d88003c02f5c0008a081bd2b0010fc80d24f0598010c08015410c2d30808a080095942ed5480aa96b8a802d60b36a4007844e0340204c7e3f4005e081a23f000738801a05f83400523b3f10004208007c9027e9480c008703c00547ccee40038080119b007774800a17cbe0005406d2780012083a27f00015c80c6602c28001408011ab002260803a080004708001cd0e40cd0032106808005ebe34ac001a08e397b000038800a080004322b4d4800608211870002e8807408061ff00e33080e8,
  0x73f614000e08015b50018c88046baf954005608433bd00034080367fda1c00785f9b940010080483d04089c803c18daf4005a88b6a80018110ec8006e0c850c00282154b4001e08083dd00390080ae0f8ed402a82370ec0010080122b00a89c806004b06c013a178d0002a0100000d08000fb945d410228027ef000246268e8008208745e70000fc801e08058a90004f8801a080073700269c80280800e2708a2f4802408003ad5442b4800802347c009a01ff38008a08001a503b8bc80540807f6100123c800e080337f001a008006080017517584c80280801c5503bd84800e080229d0f9988800405ec80004e080007f080015b03609d0090080038b0f4ee4801a08002e3a22290801e08000bf019eec80340805e5700174c800c04a46c00140415fc000a0800ab5215fb880a81e2388000c08dc219000030807208070510008dc8006080529d002dc0801208000ef08002570399fd0026,
  0xaa6bc00061486f0002e0800503139044801a080dcdf000460806613ffe40060080043f01717c801008a340f00002480aec185880138080008b04a71880b6080d01f00040c808e87306000a4052c4800162719ec00620800d0f0039c8802e3b3a24003208f89e1000058809408006ad003d808020309ec00042094a44b000014803c6af25c00d00816c63000c24801ed94598001e080038f045f84809c0801af3050c6480b41f81bc00180802fc3013bfc801a94dcf800a808006830031e881a4038e9002a00805afb01a7d08030b819f000ca1c440c000808038470269ec801e5962100138427c6000720801d4b003e5480240f7aec000a08061c90004e0801e08008f9045e0480603b32ec00c0afe7bc00e4825c6c004a028fb800040821e8d00138080720800f4302430c801436fadc006008004b117f5cc80040800067080074f023ea5000c,
  0x8000fb072e988004049260001a08008dd001fcc801c0878e7500009c8018021834005a0802467041fd08006080025103dadc80c8080062f00ead480284f9d64008c066ba4016209165800fa08001af00ef34802058646c00960802203001ca881c00803c1703d278801218593400080806ff7004924800408556690000e480ce0805179007a908126080022301f8dc8240080085907ea64805e080015d09e238805a26df6c006604c5d80146545e0c00be080006b0800281047b810014b87a68000a0805399037d3480180800065042864805601f10801ae08002690ee9bc802c08ffe40220083e10100005480b60807a110077388036b838ec00040db14400180803413020cf4802a0805b4b00cbd080448fab0800826a4a6c005008100010019f4802e0801df903b83880060800aed0037bc80140800fd3001d44803a08000bf031b60800603bbec00c8080181300d7ec801602c9e804ee,
  0x801b410225e080401207e000360800a990031a48014406d7400100802d6500f7a480488e371c0026043190000645fd2400400800be90041ac800e5c33d8013c0801003000f90803e083c64900033480820800b230289b0801807aac0001e080092f02124c801e6804a8001e08000400384013fc00040c75fc073e0475c80036321834001e080654d006d50801a08004eb08005170045dd00480ca42c00780711c4005208009f70095e8803008024cb001608801403ecb0002a0803cd1042094802e08001a32402a080ce05092c00120800ef9002c20800c2fc698000a01d2440062080045d0184f080b208001f793ff6c80802f194c00d8080074f3e224481a4044d94001004007400f208a230001c153858009008004fd89ddc8813e0a275c005c0b10f40054259d8c0406085b5cb00021080ba08000b308001330ab4ed001a,
  0xa0d5c0012080020b080030100c9e9002a201c140012084899b0001d080180809929004d0080480800bb907de308040080963b0029d08032c3545c010605898001708a1d200222b10e3c009c072754010608499b5000048839e08cf90500002c80be080061f00c2a080020803bc30026d4800a0319980012d8611400d80814d790000cc8006029658000e0857f5f00025c804c08032630163148030083e1ef0001ec80a208024cd000ff080443332780024421dc0001c055608002037536800120da60c003a08002ab0e5650809606c9e4002008006d3008bcc8150080056541d4ac88580804a5d013bc4801e0243980046080000d8c8efc8012080e3e1004f08801212bd6c00cc080689f001494802c080146f02ded4803608024850059c8800a080047f004f14800638e1e800420809ac300bfc48018071a9c001e080009d02a888802091985800a20800655044564802a,
  0x63643400400801f3900255c80140f3514004608259c9000210802a100031301ca3480020806cfd000478801c080064d084a8080da041fcc00720800115015c5880e82de298017c080060d00706082d054fc80001c08cdab300001880420800b15336c0c80140812a8700013c8046cd3fb00098080240500082080a80bbcd004b0080069d014510800a08024a103228c80060800b9b44ad50802c08000ef080013301635900160803749066c9c8066080455500324080320a1a8c002a0821de700063880420c5cec004008035c30069548050084ff8100004c807608004550ed528800c2647200012cb9fc4002608001eb0273d08070d1f6d003c8080001d080003d22e981009a0811d830008c481b2583918000a08027c10038ac80242434bc008c083bd5f000224805e0820b4f0004c882b29b322c00060802ce3035f58800e080165505b99c809abca7f8000c2d08a0005008d8c0002803aef00092,
  0x80c289000a1482a60dbde0002401e76800140812e87000170801e0243640012414350001e0815f3d001e7480242ca274002e080c4610039f0807e080015b04688480020688f0002aa4456c0006080078b05e3d0801e0809ef900689c80180807877008374803a08000a70800223023f71000808001df08005cb00a821001e03005c003642621800900edb38000a10824c00560a9928010808014e70030b8807c30fab002c42530c800620800cb3029a94801808058c1016acc80ba08008e90177e0801e080156500a46c803c0809a61000b84802a0808bd9002288804804467800160649bc002408008290e3f1c806e026728000408011810ade50801802fc40000c0800c910180d880cc087751900003080260824e33000b4481d808290bf000b64811414706c01040800ab50f81c4800c05d93400300801169008bc4800c26551c002e0802cdb001038800e9fc524000c,
  0x8078350005c880a00800049080006518af3900080a3bd53000008800c0233c0004001f44000380858301000050801c021e8800240809401000990801e0801ddb0761ac8018136314007208001cf02c580803e08016af25acbc80be0800503bb3c388068080035f0159b8805e08033f1010a1c80261cb790009a0801bd905b1048024080cf0b00102c80300803c43048bc480200713cc012c080038b00aba4839a043bd8004403fe8000180800125080032b0835f1002e0861f5b00021c801e081a173000d988026021f7c000603f920023418a38800728888ec001e047998001c12eb200090082fbfd00048080060803ec3001a7c80485d0d44000c1a84f40086080264b06ae4082867233240222050910001808003d700f0c08054080d177000fa88002083c08b0000dc802a143540000a0518f40020080b131003794807c08090fd00375c80b4080c433008394815003a62c0060,
  0x80075709aa00807e081189d001a3c80e80801bef0bf004802c08024f505a8a4813245198803b40819ce50003b0821c0585c800720854c290001848016713c28008c08001df007ff080420df55c0016080042d012600806c0800d8d00cdc8806c0d9650000c08008db2957e8800c080033d6720608048080403f000630806003a110002a08027170086ac80667025d00032080010101c24c805408013933838fc80101124f4002402f1840032029428004608936400a808003a14483d480060cced0001808093c70075c0801404cb3800520800373115b0c801e080016f3aa868800c080098500a3e0803c088a10d0000a88006328c74002a08003fb00e1788030080006d056a4880e008672800646c10e0067482a4080210080030100b648806a090d4c10000248038023734002808059f50002dc801a08019970dccd080047d0178004e195aec001408000ad08005ab0299ed004e,
  0xafd28001a1b40cc001613b9480012080004f080006703672d00200800c410035bc807670d3e8007a5fecac004e1d03a800340842c8f000060806c02c448001406bda000de89b5f4038408038570046fc820a080011904ece8816e02eaa400ae08098b10003b080f408001eb03637880061e9ef40032020128001c850140002a08580c003008006ad00222c800208175db0004b880100758280044d84520002e822024003608001331e2cb8800e06696400a0080090500fa74809608002933d377080ec08012c100876883581159c80242083888b000374802408001fd01cccc805e08000bf11ac0080240802c9f010b4881920800709031efc806e18d3280118085ac190002588008080049308c4b88022080116900999c808a64fe60002c305438001e01c98400060801fbb002f808004080025f30f948805a0800b890a15bc80560464d8000c,
  0x1c6cd8004215ded4007801fff40190b8d184000c080035f004d4c805c0801db7002a6480240801ad50086ec801e2e0a9000e8080004313ef00832a080018500fbdc8020084b38500007480540807d03001c0480180821f7100025c801c080050b3b7c84802a085c59d00013880440be2800012082ed270001dc801008091f900027c801a080fb2d0001188084080006d08001753a3f01004e081701500071c80723d418000820340ec016208003df0a9a28833008001750301c8804408001a30097f0801c08001616367f8804a72f2bc001e080038b004ca8801e2547ec000a08001b700c948802c042320000cc27748000a080108741229c800e0802bbd001eb8803c0800a7b0086e0803608006a30a4e048018080559700773c801c08035ef005514801e087fa090000f0801e08003a19bda5c803c01c0d40096080092b325f5080ae1937940038037dd4002a01a650005a113a94003a254fb80090,
  0x818f350001088002c8540c0046d6bd38000808005e7a0074880ca0800fad13d4fc80a402116400404f101c0006087914b000090801e0816739000e948024080052900b9ac80741e4eac00be080041900b74881800f59e800cc095fb4b000030801e080ff7f00180c82a80801a0502ec4c8096c56eb8018a2b74b401f229ee60000e4a2e5c000608003f10a3c28801e0805215033d4c800a0800355054a388012353484003848ca040024504934009a08001010b2218801e520aac00600801efd058b24802c01ae4c00100ac38c000237b6e000060804aef02acdc80d80802089000bbc80a009d783500000c80920801c09000dc08072079aec02d411d68401940808cad0001b48016065ee0009008029d7005ac0813808000c503ec10803004797000de58ccbc006209814030000108052082740d0000b48002083df73000068801e08018b31d60ec802a,
  0x8000c71e61d480360351f000482608e0000edd47fc00a008006bb00501c8044080002b0e1f048078041df4003a14fe3800904aa528006202ba44002a1b57a00004080189b000f18800c080006d32fa00804828b6900002b934f4003a0657d800980c0e3801503a62b8001619586400020a90e8007c0801391054c0080d8082a42b0008108044440918003008a57330000c880044a712000260801fe70097fc81e60802a01059db8802e080be8d001a4c80680810aa5002ec480b808007b518ba8481a0080005344522cc15001e14c01e013dbdc0058739f5c008a16492800321fd2f4005808010390019ec805a01db80002a75ee14008a08000430845e8820c0ad00001d80e75d000065be99c003208573310000a08018080319f000dd0806008011150fefb0802808000111d3ee0802a0807a1100aa1c805a,
  0x5129800700800b15028698836c083f3850002a081800463e000143901a8003001bc88000c080102100e3c0803c0a5818002808006850800737003e290008330568015408003ad216240802601ea04001e21728800100800869003b58805035b5e8001e25cf94001087594c000e0485000036080cc910011d480460a1268014608018710c5b1c803005a55c001c4e422400d208136790003c0808401c51800e40800c1109dcb080a40801a03003008822608004c71d2e9c80ec08052bb005e4c80220800107071f408074080042d18738880ca2d4b84001406a6cc002e097d40001a2a889c001c0801dc5001404806c084c18700030c803e0fd400001008107cb002be0801407df98003c01bac000540847189000038801c0800377080045d00df21002608009ef0016648228066bd40508d0ba8c00fc080159b00416480120801d4b017148807e,
  0x6b165c002eb9c8c801d0080138b0048c8809c401aa005dc08048cd00d6888066365dd40046171930006ca287a8006c080032b0172e080480800c310654f08002082d6b500020c8042081eadb000bf880280802f4100451880500a05d3f0000088078080159b00e818800402e020001a08009492260cc8052066558000c0802051047bb0800208002330d327c800608068570068608016080124100f51c803c063aa4000608063c500057080140451d8002e0802e1f0177cc80e40ab3cc002a080a5dd000d5080a84e9180007841565000f6030aec015808021130422e4815a5c1240039006216002240802b97001b88803c080024b02e2e0805428a13800706f79c800123c5e5c00122cd210005c0800ab505f6f880060be31c004208005b30030588004c50640004230833400261b8630003c033c68002a08004c12471cc8006,
  0x8030bf01041481ba08003df2270d08206080078b007b3481b00dc3e400fc0802ed300121c80ee0ec6100078a51440001408003cb003d8880340805fb3003db0805a177fe40030080663101b7bc801208592c3000168803c0800025080033b2c8801003e15df84001017a984000e03fc08002808002f528c9088020080235100cce8827008006c500f518835e02e5cc000c080bae30079d480020800065031f008036082169100064c8004080b0b100096c802a0800cc700382880127651bc0078080032b70df7c803e179f18004c11ba7000aa082baa500035c8016080095901bed0807e0800e75009e048024d76a9c013e08026f5002d9082ba08111e5000c94803a089215b0000d8809c09f690004425c978000a0229a4003008001151dbdac805c416cbc002a0a6168003c66767000280263a0004a0800dc7004bc4800c02849c000a719ee0006809dbb0001e,
  0x8006b9a3797080cc080416b0017b880500a7c983000008804e030764001208001b165ac6880340800b7b02733080260800aa901c2a48090196d440034080092b1ef18c80420804453016e18801808001190156d8801a1eb054001208001f326d9b08034080014b0cf0a880e06a0e58000608064f7025cc4800a08002a50800527011e69003260c73c000c04ea7c00060db4a0003404f3f8005a08055f300f5dc809e080fa970004588426080006102b19c810884dcfc00d2359fc80046271464001212628802a80824791000db8804608005d50373448012080cb35001d88802a08093ef00135c80d40801f85004564803c0251b400762fcce800660c23dc002442ae3c0018080030504c7048006082853d000078808408019c701e8a0800808027550b47308030033250004c662658003c08000c51fc1a0805a1e07ec00260882a0008a0816741000a648018080bdeb00a634809c,
  0x80150b012f1480300801bef00796c806608077210003c880100801ec701aec88002130dcc00d2080364d00563080a66cad4c003c0cdd94000e08000ef080031303ca310070218730002c300b6800480802027000ed8802202cab40014080127d042bcc80282f03c4019e08000e9080021d05f5b102ea080007f08001bb05c9b5002e01af4001c2061a1c002a1ac658007e080730300e79c804a0229b8005a0806b9501a86c8078084c31300031c80a00803acd00351c8048035a9c005011d4540012132560002a067bac0024080091d03affc80b40802a6b034a6c801e0802a73007760808403ac5801cc0809c7f0002408062029464000a0b9898000810e6c80006085222300004c804007e6fc01861659c002d008014cb01602082b80440d0006008028f7000e10803208024dd00413c8036080747b0004a0801e0341b4002e080467f01f06880200800265063008804c,
  0x806887008998801eb196c4000c077efc00a006d254002a080051500c69080fc01ef48006e1dac4400b20802eeb05641882b40b191000060d744c00be0dafe800a808002f9012858807e080189b1a27f480500871fc00181f352c009005c93c001608005b32dedc080140800425005d38809c134de0002a08071fb016144801e08026ad000d10806a0800139023a9c803e2684000070080040f0706e0801408008f508a8a8803c100013d1b6b8082746510a800260809f73005404805e0c5070000c03331800541000025080007f211b310038090d95d000020805404775800246dbfb0013c089d999000078854e225fa4002e080159b0ae3008012085b08700024c801208127a90029b88026081f7330018d480ba090d7800280800529509ef880080cdb28000681b29c001eaf213000460800dd3008f7c809c0800617d14b648044a198dc00c0,
  0x7cab84002a1c7b60000a0834dbd00006c807808026290b2bcc80f002a8c4005a0800b23023a18803c1fb75001160800e7107a18c80340811c17001b0c80144e1b4c007831a8040072080029535e4c080601a0c800198098fb0013604c79400f802ef7c0076080262700625881940800c0b57b720808a73756c01da01e9b8004c771780009697424400145ccf24000a02bae8000c080006119020080201d4440001e0810d530001b480220800aab06d8c0807a081bbd700035c804008088ed00c92480ba0800b8d0d82e881fe08003f1019f8c81a603db1000462cd3540030be3f5c000809e2c4001e0b076800362d34b40186081278b0006a080648f7498000c08004c700948080323d1bc4001008003cb07fc74804a49be78005a0804e9b0041a480a60802149021d688192080013d01155c81384c7d84000e,
  0x1cc3c004e0842529000110802a0e2ff400be404e800104081714d000118832850e6f8000e217114003403554400783e378400360802a9d000588810a0cb7709000004824c0b8ffc01b0644e94001808010fd002e64800c08007eb42c19c8046080009708001fd01f7e900780801475021f4880540800f4d0126308030080a2d7003990804833be20000e904d9c003c186f1c0004091a04008c01a1ec000a081b2a7000cd88048080025f080040f01db6900720802d0701b0cc80420800e5d02dde0803c0801a6b002bf8802683287403ca0800829041aa880149a982000e80801c09000930803c08260d5000288801a080314b001c34803408006f705c76c80daa142f80028080103d398c58804e0205ec0024080518f00126c807834ae4400600227f4001208012bf044100801e0c528c008607ac4800840802be70553f080880562200080080a2890066e08036,
  0x80543500b52c801e0801391024018802c2593400042080152524f2d4803c0804601005ec480840cb68d7000004803a080e7df002418800255bb0c0010674b7400a4080526d034934823a081ad4900024881500816c7b00146880f60801b651a2ff4802891cd7c0140080026b07238c80040802c87001254802a08101f90002d0801e080f50300030c807808026ad000b7c8020050ef40028549e64007a0802485000980816214660c0060080244d07381c81620741c800b40d2d10000a32f664002a11a738000cbe8f300048368c40003808009e300479080944bb0e801da080156b002d24817c081fd6b0001b482c402eedc001c080109300285c80420f6bb8006208040f7000c2c80340800be901ed748044081289b0001c4803a0202b000840e8fc800320800e171f4fbc80160802345000738801e0800f530e80a4804e088b4350000608026080022308003ad02fd650046080091d020e68806e,
  0x4b7b2800220801bc508dcb4808008007c9036164805208005650486008062b41c34008a08001376152f8808e81ad9400c0080b1f500a044810e08083690012f0801a031ec4005e062b8000d408079af000688803003cc28002a02c26c004067db2c001e080657d0148c880182d9eb800f6080028d022374808616844005ce080006b08003a906fc9d00020810e1f0028a080120800c9512214c80420808321012cb8801008001eb08003ad014119002a080029507ba2c80422bb900006e0806661002cd4800c1e745400580801a2f0297cc800e5fb940000a0228b40024078f84006870c49c00061851b8009c080363101085080ea08054fd03183480e208004bd09f8e8801801f5d80084080004903a20080b6081cd6f0001b480300ea22c00ea0808c9f0125e08060080277f038fe081de9f455400183477fc035a0a9b000032080032b01723c801c100001323a0e48048,
  0x80157f02df8480d80801a0307593c80180801f9900eba4800e1267e800be08244f30000fc80120f84a8008001f408001806d6b800240800d8d08bc0080642d30a801b0080092f02fb98811a080042d04fdf481aa3dc9500180080a7570004508092086caaf0000bc801808042d301a854803c18692c002a0800b6f00a9908004080003d33fa38801a0802861000614801808088a500293c802a080189d003250801208bf39900002c8048221654009408085a500039c800603e3b800a408880fd000040807809230d90000108018078ee0006608085eb000d24800408000bf0252e48074048c3400065baba8005403857000060800f0b04937c805201b9000080080005308000613cdc01003608004a914b9e4802e080055d004f38813a0800b7b1830748012080258d00cbe08070080006b0bf4c0801a08044590100cc816c08a93570000248204075954002008016e100b8f4800c081512700014c80300802327002da48006,
  0x5a9e40096380ca00042080bd410003fc805a0803dc1001ba8811a03b82c0042085a4a9000270807208003fb032c6480024d5138004008023ef00670880380bfb18000a080062f01a6c480720a7520009c0800b150042488150080043f0109c8804a0d8bcc004607c1e8002c08089cf000f70800a2c601c000c08023bf00e40c8036080e3770033a88036083689500009c8156dddf60019475b428005a06703c001c0809557005a84801402354c005a0478700136081681d000b1c803e0801fbb006b98831608079cf019df4801808164ad00039c8006080082900396080960802a6b0189b48018040674001a2a9a30001e055c0400ba4c7020002a0806ac1000224801e080580f009bb0807e32d9f4000c0960057000014804078b37c00064146f0004e0805b4b024894803e048a58001e071d2c005209ab457000018830e0800419334b748004,
  0x942bfd00002c801e1c2880005e08009c701857c80380a19bc01360943b73000018800e08008511a88d4801c0585fc002c1199840072074378000c0801ab1001cc0801c08043eb001f38802408002f5058bc08012080040901856480606892bc0066080094302a0308338080122b0075e0826ac1ee6c014a186ae8003a080002fbfdeac806c0809caf0031d480200a346c002855071c0030057f9c005a08d7c090000188038177698000a17d2c400547b6564006808079f30003dc8012080049d6b2768805ea705ec0032042718005808048f702aca8803008012af00c378800802b498004008003a900eb6880ce49d17c02ca080c253000188833602cf6c004c0800d8d001194803c08002a119161c80260817e45000170804063b130003e0806ceb0050ec8042080d60f0009b0802818b0a0006c084d5790001388020021d18001c08112a50007b08042,
  0x288c54009e1b2d080004414720003c08016c301e378800e1335dc00060b5b4000603cc580002804f0b000e608001a55137cc818ac26fd001dc080363b00093882f232721c008c6ef8c4001c40c14c000602bc680086080199700520c80463138c000560800c07007c64810e0800d8b086648807e08035bf02783c803a08064270002e88008080079f067c288070080543700c0788032043d540012080025710b0d0800a0800463003cb480120800151042b88802c0c1b80000a099aec009c03bc9400480847f7d00003c812e0800c6d4396788058080010d0fd36880b672961c005208084050002b88018090f780036136d7c00786e15c4001427fd24010e08003c71355a8824408505f70000908330080823f0019b081886dde40006c15e3380004085491d000060802407aa780002080010d080017f23c2c5005a08275710000a08012,
  0x806e89004060805824b9700038025d80009001b320005408023830489088030080025111109880160227dc001e0230d00026c9d484005208203a1001500802070f240001c054d980002080ab7300491c801208003d1005ea08012a39a6c0090080185501bc9480540803c7104645480220800edb0d6e30806228c594001e7a46d00040080b11f0012f0809e03f77c000a55f26000ce08cadb30000348024030fbc007e080b07b00398080403036000080044900001c029ce8000e05c5ac00d2083cb8f000418805a01d3740540088d3b900007c83b25e0a700008321560000c038e8800101c432800540802e5b00f180804a0868ac0028080f115000e7c804808006f70a89e48002081ab13002228804c114e70003c08016b51e5f58800c0800bc345e16080140802f4d03f4a8802a7f14ac001217ffc0008e,
  0x800025080024b076561003cb6e218006608001370601bc802c034f7c005a40c6f0003a07620c007a080020b080035903abc900dc08014b700f3f08038082823d00014080280819ecd001ef080500809b630014508012052ba4024003aed404360801f910be5c081be08140f30005bc801005ec1401040b1a3c003c3570c4002e08006f105101880121f6d340018067bfc009c0804f850089dc800c08010a512ab2480c80816d29000244807262e6f0002808002a55aada0801e21675c001a0540b0000c825f08003422dd90005644deb4000402f82c00260e9990008223c6dc0024080503f005274800608009c702fc28801e091c7400620805cc90179788150217cd8019c08006d909c5408014080062b63530880760801271000e04804a08001a5040148801008028d5000e28861201eb1c000c080050903095480500801a89029d1c804c0800e2707a79c8032,
  0x804fd9002cd8802206f18c004e080020905e608806e08a001b000044800c0800f470014cc80101ba56c00024402c0003444980800126b4084001a0800f1701d800812478d0980072790b0c015c08011fb005fc4843a0800cf10013788046080316700aa4c8030049d4c00ce080f47f0006a081c8081e8bd000a308024264e680064080094db065808120100000d08000974281c100200800481005000801c30e7a8002a08007f7021ffc80500800eb962f2b4803c0805f65009ed480840800bdd049894800605a51800460af04400322a83a8002a08039e5005dac802a0806e3300629080125bcbc4005e083178300021080720809127000b1c80022ac7b800fa080052903d0a482960800955004318825603483c018008249fb0003b4817608021d7003170807c0800161041298801a08012370011ec802e08005db02b308804408077ef0007a08010080013908b200803e0f193c0082080a0750007808030,
  0xa72a34003c08163f100017480060801c8101753880560801915004574801805fe94007808211af00049480403c933c01260815bfb001410803208000951fa83482380800641226f14800e08000c103b80080300856a0018c0874e090000b880c40800b0300210080c808025f703505080420802e5b000b54814208039b3000af88062da9ddc001c0800cf11ebdcc80fe086536b0000b081540800b8d004de880aa0800517023a04800c08acb6d00004c800a0275e80012080095f0159fc804208271a9000420802c081b5f9001f4880121255fc0022080052928e2a0811466820800620809f89001ae48036085c651000158801e080e9a1000194803028a29400161029c0002a08004eb039b9480d8080250701889481c420248c039608007eb0755a880f00802bf9069758812a07cc44010a0800fd90097c080d2080834100140c8028081228f0000fc802608009ef0c1880801c080144d386418803c2000003831f308084080263504bdc88008,
  0x8000c507ada080400da5e0000e02260c0046080035b4dae5880140803c4305b550802a1aa55400180803cbf0005d480180398a4006a0800ddb0ae2e880740800e7d01f9a0800a0801e2f0025448156c90de0002a169e540012c317b8001a08178610001dc8096022a98007e91898c009ca30dcc003a08024410e2e60807e080069d014bbc81160808e79000bc8804e08008414408f48040030d4400560800c95005a50811a28b1fc049e527e000024074c48008e0a122e500000c80420805b0f0037f8801e0803c6b002bec8054080260f000684800c08006c52333ac8090081e8ff00096c801a139c48000a97f77c001202edd00026080300d0030ac800a070e900026086fc8f0000ac80340a37dc003608002ef039ff082d80237e001c20803335077b1c817a035ea8001c01b4b0007a457cfc000419c614003c02f8a40018,
  0x800b29018b4c80183d0ac4012808010bb009124802e082ef43000258803e0c43f4001c042e64001e08002932b85b8800803845800a001da4800920801391000cd4806008023f30006f4804008006d35d0eac800ed999b800060807d5300897481c002040c001a08019fd0206388036080d933000a54835a06cbd80384080257300d93080165dcc84000608012fd3a7238807e080d141004554806e0d02e000ee0814c45000ef4803006fd74009008007e100285c800e08017ff005828806408065710141608036096b640006373d58000e0800949081f5c80240802f0902e45c8010113f1c0072c68a000048c1bab00008080080f00826080060800bfb00f28c80421b8b90006c0a9b98d00000880220800ac149152c8024080492b00072c811a08001df0172c8800c2539200012080015101098c80da08008a505e508805e0803b53011124810a0833407000068877a47c2940012,
  0x803275000cac803a0bf17800740813157000980801808002bd010c30803007139000160804fcf00194480420825f6d000840806808008c313003081c0441ab0015e37b02c05da0800f3116bd8080f6080049d0033b4801208005fb08c5b0800c043f98004e080692f00321c801a080013908002b300ca190018ce4d78001c08008830320a0802a02730c00020800d6913d40880100801c0903b538801408031910197808016277764008c6e3b34001e032800002a1ac68c002850d5c40036115ef000f299eecc000c8af7cc003a08001253fa980800e080b3f90005848076861a380062865cf400d608d3a801d0084711f00006880ea02180c02440800ffd0422f483e036e144005e080448f0028b080140800277009e78801608005770470f4803c0835ecf00030c80140800125080016f02885d0016087030007a8f506c001008000e31ee04c804e082f5a50000c08006,
  0x585f54022208038ff0134b880a4459c8000a2240af4035221d8d800360d0e9c00060800cbb04db208062020cfc000608002690800329006731001202c144002a08030ef000e6880a808006fd019eb880fc6223f00108080321700d58080461fd5a4000e080040f022708806c080001f0800407303e01002208017d505febc80240a9344003e0800f6b000ef8800a081b2e9000204800c12ad4c006c1971cc01d608b587f00003880c408001c908003cb01d341005408006d30111a881862ab4fc000c0820d2b0003e48026b3ce4800a20a411c049008005d1002b448006059148000c11d5a000020801a23000e1480100800097047f64801408162ef002dec805a04e4a0001e08001c1ae2ec48036065948006a2ceeb4000608006231424e88030512a7800260804a4100094c80300d2e14004003d8b4001a080811d0023d8802a080031d08003b300cd65003010c9240024,
  0x84bb990000b48026084480d0000588006098fa4000493963c000c0800071ce0f0480540806c97009a8c805002c104001e0262580024024e500016196674007a7540f00076080118100603c801e023928000c0897f000380804091012200800c08004b10077a88064317b2000320429ec006c08002dd0da4bc80e40af06c01f0080cc89005d54809e08010930095008094412008013e080098f00203481ce08016550d41c081a40822e850004388200080b8cd003a88800a08023c901d784801a080166d0033708016d5ad7c0008080183527d444800411a9b4005608157c3000d40802a2501fc005ec4e57000120a922400440800cb902ab848072120fe00054080118d082d78800603cae400543244cc009c05077402ce0810be50001b0804e08000a7025b8480080895b4f000034805e5642e8001a080016f011c0c80225e5d500042,
  0xff10800240801f510007b0801408000efc4671880464dfc34001e03bd60006640a8bc00c80815c650002bc800a080083f013bf08012080010d0297248006050c400006080265903689480020880a3d000070804c08013eb002da8800e08020e700099480280804c0f01680c8014689654001e2a4fe800e208004cd0069fc83020800565008f8084200801d7d175640810008000670800089116ac1002032ce0000d201ed9c000c08024bb07755480040cc5dc0036080d7a70018f0802a0800529014fac804422c5ac00c41000047347cac803c0884467000024802a08063b3015ae08008240af0000408035d5009b88800c08b2abf000030804a080061f03dbd480041f61c4004208072710048f08018080ae8b0022e080bc080ed2f0015b880464bb34c005c080035b0081bc80a802f5940120080a27d00653c8004376d3400842366640074080142f0010cc800a074388042c03dad003ae,
  0xf984c004ab19fd000100800ae700b610813a49a60c001e04c2e0005208016970013ec8030080648500435c800e0f830000420800251320c14802a0817ba300129880047c386004fa086902900002c82802e985402a0100004952adb4803e080317f03a3d0800a08001eb080023b022195000c0805b3d000984806008007270044ac800c0a69be500000c800208269270003088006080033b038c8480162a95d000200813f870038f08036080151f0072bc801808900610000f4800a08000c701b9c08096080115f007a348002080059f06503080400800233017550804a080203306dbec8012080008304deb88030073af8017408000ef0778308070818bb0009808005cf13318080400a1d0000f208006551a48848760081331f00194480022d8f9800040800f6b0361b080421ee5ec000802255c000a0800e3b00121880182d75d80038050c68003408011830010e0802a19c77c002a09218230000188030,
  0x800301140104807008798af000024801e1adfc00038080195104eef080460329f4000e080245f002c0880340805a0d0078c08054080ea2f0040f88002c3c45400c02d4f34004808003a916229c801e080034708003df00fc69004ed22a34003c08000e3080010112a505008a08002f5023aa080580800b7b1033b0804a0874e5d0000bc800a5042e8007a02a5ec00240b1f1c00be080159b06e550807a08059b300106c84f2080275f00a238800a080082305090483f6080050b06b6888026086f9c001e294b9000400ce0d0001408f298f00006880040802a1d00060080360801c4f02c3ac8006bd90a8003204d9e40048080042d01246c80669d1cd8001659d21c002608000f1023cb0807008207ef000150803c1c85880024080019107bed0802c4a22f800060846c4f0000648034083c7f70001ec800c1e768c00060801693046140804411dc3800fc08001990139c080224af2ec003c,
  0x1abfd8001009ba9fd000018801e080251304146c802c03e30c00609d1ccc000a169c80005a021dec002605a88000ca0805e39014e14802cbcfa8c02ee2a2338010e08005290042ac80f4080094989f004822403a82c00ca08002b307e3a881e8080026b241eb8807870776800340804c99000c90800c537a980072080229f049d34800e08000ad0158788016080b49500098480180a113c00b60800c89029d108004080908b001c38801e064b24001e0800151023130800808062ad0004c0803008042d3000aa080460800751003c3c801408008ad02847480a20ad678001c069e10006c4a2758006008006b90a1c28801a0800e95322454805803947400540809a55000d7480380801ab90009bc80720645e8003a080015b3b2a7c8110083916d00007480be08000fb0169f881740800bb756d540853a0801b0500339c80a8080051102c22c803e08008e104be00800608023ef01286c800c,
  0x8002830484d4806008002ab01b4ec809c080aed100030c804e14ae4000840221280002080204d04d1dc805a080153d01f78082f40b31d11000008805a0c1e8e5000004802808029ab00fd148006080648d016de88024080050b00a8c0804860fd5000060800ae7545dcc803e0206480048061568005208619490001bc8012080016f21d7d080020801ee30a9dec809c084a26100035c80280800dcd00ad3481200800f4f058dac80d8429b64001201c7d00014081f093000218800c0f4df0001005811000b403b268005408287c50009c081f80800af3400950812e08000e923ce04825216c210022c131b68004408001910752f080725e099400420802aeb007bc8803c08087b3011470800494c098002608001850800295016d3d000a0d9c3800d208046090007bc802008028c1005b94811e7354f80024886d4000923d48fc003a0800257bc7828800e080586f021c34803a2f28a80008,
  0x1b01e0002a0654fc00ba080507703658880260804ea102d2b480341894bc0036afb8b800320999a400040806c590208ec80422e6728003626b1340038080727700563c80c429becc010401e244006c08024c50007fc804c4e684c004e080047f018db0811a08013eb26a4148270080247f0dec84819208004cf01e07880962614d40048189c24006e01eb80000cd0c9280012083f57b0000948042080187d0032c08048080033b01adb080de1502bc001e0809b95000b4880341341f000560801d35003b9c805e0225a8001803e5c8000e0c244c022808043bd01a86480d08ca36c00080e4f5c0034080002f145854803e08013af016bb880f6080155f001e14824c08b0deb00001c81ec09b41f5000014801c08017cb000b4c807e08006d305ce3880180800b2900931880063b115c00681f270400220804bbb001cf8803c08003712d67e08006,
  0x8065ad00825c801208006830cc4f8803e080078d018bcc802208000950800407059a79008c080d489000ec08010080e2000240801bc505449880662050ec0080d008f400820800a1f04f3088054545b20040e10586400062906e8002a0800ce30312cc80680cfadc00047c344c001408308030000a48042080300d00a360802e08008bf02e374828a158a10012a080544900a77c80020800301080036d026b8901d4041750003c58d34800220802c77005784807e09c438003808027b300ab2880dc038430004408000fb4bc4588070080013d00f7688012080056500615c8056087b533000068807008002e711d168800c08004a3012720802a0800ffb000f2480183bddbc003608061c7001050809e1b3ab4037208093950013708204026b4800fc0ed35000ea381a64004008006470025d4801a037bf8003a0801dd70a33148042081e5570001508006080058f4b687c800808469a5000284800a,
  0x2a38e800bc8e79b000d6082358b0000e4801214cb200014080028dc5690880483a0da8000a8ece3c002a08002bd0800a7b0051c10008080289f0118d080a04866f000629119b4001e080397900efb08066080026b181c04802e08174070001088084080109d01c5c08080056840002a2bec4c000a0802911005a78802c080b4c1002f00807c08007cf038ef880200904e800544576a0001c01da78009202677c00f61446b8015c104fe006060801ad7217fc4800698b318004e308b4c0034080095502358c802a080163d07fb3080240986439000018800e04fdcc0016080296f01a460801e0803f3b00e4b480e4182fdc002403336c0006087768001e0cb67c001205a2880030161e08000c08004e13071d0804205214c002c080049306a45c8010dd5a340014027044000c982984003a080024104eb408042,
  0x1da1c000608047ed00692880221095cc00180979d40002080003b08006110501410058200010003c08009d90024d8807e080040f0c84fc80141664cc002e0805ba3006a688078080013701e8e8800e0800641181ad4802804d52c001a0834ee30001b880ee7f69d4001e080042d080062b0083d1003e04126c0030042a34000408001670188c480020800815007fb8800a100008322bd74805608024d9080b88810c4f0b3001e0253a70016a08003f10ad0fc849e085972f000160803c0819f3f002338802e0a02b4000e08053f3027350801c080074b0025f8802c095237d000020807664326c000608c04f10000188036080819d003894801a0800e755e00e8802a080751f00e86c810c1bdc14003208018df0016b880489c7fe80030b10848004008646c9000048802408004b11a6dc0800c029298001e0255e4005c080147100d13c817a08012bf002bc080520c4d9400a80802849000ce48492,
  0x80025700cd3c800c833cfc001c08001cd00918c802a01fc6800260802ddf07ddd4800408d69c003241a610016e08849890001048022106e30006c080f607000498806c080022302efe080480804a570125d0811a0800335082a7c843820070c01b60cab00004e0806fe900675c800e0f1d080004080110b12bac0807a3858ec0054cf58ac0132225740000c08008db02ab6880060839ed7000434807008005e7005e748002080585b0225e8801c080065b06630080140801fd3017a98809605c314005a02546800160800ef9003c548092081f4630000b88078080008b257b588028319008005608020ab03ff0480b425e7e4004008a63c00de08000e904738885d260fbbc0016065268001e0459b40014090b54008808307ed0006e4801a06b7a0003c205048005e0800a1301c6a4806e02c9f000900801003080530805a08056830166b480fc,
  0x8007c30ed28880260748b4005a06f6b8002e0625bc003c080cca7001d7c803c080289f001a348074089695900008c803408000f102fb74810e08012df01e840807e080065b00381c857e08008c3002308801208012b91297f480660802e97009aa8803005a788002e0800bf5005d3c8024925d1c0018080e77f00078c80ba0216900080086665f00011081b60800d8d0e7a7c80300487cc00541d5da4000a08099cb0012d8802404d220006010db20002c16b2f800424210cc014e08001eb04d65880060fcffc0032548068004608028f700c3e4800e152fb000100806539009930803808013490041008016023a8400f009f891d00000c8048098f7c02060803275004a9882be08010791c5cd481980802335002ec4807608000df04c2c08012080202700140480b4083a86100017480ba0800af1058a40800e08142bb001d5c802808006d300f66c80e608818ab00012880d81ae6580006,
  0x3c2b78028008092410025c88054028890001a076a6c007c085d83500009c802409a98c000838ede4000602524000060c3d8db00000480040801d4b001b848090080124700cb9486240db234009c0371f4000c180001314865c803808e395d00002c80180246f4002408c134000454e454003e07aee800822b8384001a080244d007670804e01b16c003408024cb0006cc802c08023630077e4802202bbf0003e08000ef0328fc8016080c93d0076388008080c6b3002378806c080e8ed0023e080f408156f10002b880c008004a901f2a8802698fe4c00120803871023a28804002e18802360a2e1990000148514080004305c634800c082af910004a48012083c8d50001688116080062b02593c807e082cbcf0003108036081b9c50003c48016080044f0156a88050b0ee8800520d35fc0026074068004e08067c100a5d480422a24f8002808012bf3d83788060,
  0x80056504e810801a8b60c400160800fd300537080140825dbd0000c880303ae54800421d973400b80814d41002604800208004cd00a0f080480803d37002ec0803c047b48004205fc2c000a0814011001cb0800e029614000a080019162a000800c161568006ca397d0006e0865cff0000a4804e08017f304dbe88064080211302ffd0802c08065c5009ba881ae17f3dc004e08019a900a380803e080c3ad0011fc818c21427405163ed2c0006a088417900009c80200800067080042d029aa5002a080031d5d97e88028356f58003208007611add24800a08003fd0145b08032080343708a0048016080002f080007f08b801008a370584002430e43c00200805e8500350c800a08007511dac90806c3d435800bacb85840014096da7900002c803a0800bb94c9158805c03bad000400eb0b000601e21f0001e080712101a28c803007ef9c009c03ebbc007e08006857d30a08014,
  0x2178e8003040479800240830f0d0008f080402d1290000c080460102d0788008165cf8008e21924c00260481a00018080015b080025900c3710030508250010c210b2800c0080155f011f588002085a3ef00014c826a096be003fc080235100624880220809985000a5c80800800b9305485c802e08143fb000768800c0800a75074e50804808007cd002520804808654c100009080961225ec003c01cd3400180803e2f001c8c8048080036d13284c801835a3fc006808011c50012bc809621a580000c022498007c08029e300063080261cff6c000a10000137c3410801a0800425332c9c800a06d93802189fa318001c08023290007e0801251840c003e08044ab00a0c0804207b4b4007c03e604006e0803ff1000628808a0579a400822ee0f003ba20e59c02d6080041b008bb0800808009ef3451608064080071f00c438801a08054350005e4803a,
  0x6bf65400820554d0000808001610800239031ba1004808012230592f08060080577d00047081f0bdea9000c808034bb003fe0810c08018431e58f883c8bf655800c002efd800ac0808f99006d208024080079f0228a88012080069d02e0bc803208a050001e026924006427866400c208316790000e880289a6c38003c080062b187200801a085eeb500005c807208082810028e88084228aa000040800bfb001e48802a08006a3012534802a38427000aa0fe294011e085e03f000060801a0637b4001c11df540026031ad800280847903000168805006aa68000a08058550050dc80960dbdf8035a5fb97400ec08001cf0800277019aed01d492931401688a911c02460803e6500636880100800047048a08803c080012500d6b0805410fff8004e08002ab006654802008000a36b67ac800a0827b80038038608004006af98003047b8a80008,
  0x2fb2801a266624c006e021d880012191b94008e0f6348002a34446c0068c0a8bc01e40808af50005ac8228082586500006c81e60ffc3000320800dcd001324805e08020c50027f080240800aa900fbb88014357aa0003c080007f080031304d739002a0c2b1c005807038c00cc51ef34001a0804c2d00741880180800f53073d18805401b70000040e0e680032080ad530005bc805a0ac0a0001e08000e302d14c80820806dc1008d60801a0d6f8400661441a00048080520900647080820801993007d1c80f208005e70f95c880d6028dc401e20817b87002198802a02069c02fe0800209054cd8827205959400043162cc00663a395000140800da300110880180831d0f0002c8801c080018d05346080300378c000d2028884000865248c0016080032b1b1020800c030fd80080086c4a90000288016080033726a4a48014,
  0x80150b0222e0801e01cc64004606295800aa0803a270123f4800c08013ff002bf4800c06b894005403044c005a1753580018dc67d80046080015d10f7c4817c08d2240016dd6748008a8ba5d401340813b29000b2c80ca5b60c8024e02fd0401f608006ad0561008050167da0002408caadd000028801206590c007008003472a590480120904b0007a080a17500754480beca0f800018080107908ea7080c2bcd05c00480800191009cf4812403cbc4001203c2d0000808011390e57c080e201b624005a0800647003cd880ea09213c00a40805afd0003bc8156159380008808000ef080068301383100f2057c5c0318080f73100068c802e076200008c0802fcf00057880340800cf106dc80803e93010400580802fd1000f548008080295d0048bc804804d4c4006a2a10e0002a080156701db1480f010a70c004a,
  0xca254000202612800b2081f3cf000354803e0801c4f08ca38801c08006d9bb9200803843c7f0000618395c00040800e3b0537cc800208952b1000028804606c80400360801d09029580800601b15c00141ea30c0076040e60005032f9c002a4d14678027e08000df0f70f48094080665b0005dc80a40800a9f001f3482c40873c6300011c8034640d94007e9f6960005c323128004808035d503c33880040800acf003b708006080a86d0041c4804a0803383005450800c3ffd1800ac080725500024080240800fb50037f8802a080197915eab48012080a3db002700800c100003db2126880120ddb8c003208003ad3ad260801e0805e69000754802a0805aef00325080ac98d6d8002a027054005408260d700050481d604ded0023e4ab07400a238a75002344cfd5800202925e80082086a42f00003c802a080aa170014d080c60800c9d0219e48032,
  0x807d8d0111008018027f900084080020902f9b881520405a4013208132830002c082160814ce70032848294042bb4002406ac54000403497400240801fb500456c801e08014d50895c8809e61bc4400100d4fc4001a080ae590004b88024d9e2c0005a081a4b300035c802255d47800540380a0000e027724004c080403f039bc4801e1b8b50000664bbf4001208047bf00fc0080740373d800283e9148000c0582f0003c1512d800680800af1014c9880a00813435000a988018302598001e08096a7002cf480363710700048081aa2f00054081340877c17000038801064eaf8002a225f24009e0801105002848803c55e5f0001e0800c3102804c82e608000c1030a9882600809cd7000c688042d0acd40022940320003614e5cc015638c4780086080300d0013b48016028d70006808020fb073d8080b2,
  0x5f0244018e03cfe801e408015c5001ce08192364644003808004bd3a492c803408023a7003ccc801408008db0aa0d4801208051890033b880cc080654b002fc0804c08012df393d98803c080334700c5d0800e08015d70040cc80ae0800407ab6ef880060802b4b01117c800603a8e0001e3af3cc00280801813016d64805403729c004e081f25b0016b0806205120c002aa997d8027c0816bf1002240815a050ebc001208044bf001908804e080158f008cdc81160800059048460843062b74000262fb58c004008067ab0092ac800201f1f000040801b6b004a5880602a2c28001a0ab43c005e146f2800140987115000010804c280398004e08039cd0281ac80360800509bd0f3080420800dbd08847c801408002930070348042a87c40002e0800757533964805c1323a400ee64d610015809aa12d00002081140e17a8000a15a4dc003c0800089a5b34c8036,
  0x801b83063e20803408024bb0043c8808408062a5004350800e78fe8400105524bc002423f8d4006e080020b041230800c08031ff02487880100802eb70036a8802465c490004e405b7c004808004fd080051b005cad00260805d0500c688814a0801115001624805a08000830d8f10807e08cbda700002c863a0fde60006c11c538001275945c0038038534004608b74e100004880320918dc001c08010c932465480420801499002958801e08013c307d6ac816e080569b0243f080540a7448003602d204001a2cd7580010608148002c28873000a20800a9900233c80483fcc34008e089a2d90000c0803c08010a300547880140800ceb0036a0801e080549d0072f480220a5a20001ab9398c006008002dd076a0c802a080f4130007b8801e278e4c001004026c0042507b28040281c2ac00320832a89000230800409eed43000018802608004fd14d8bc801c,
  0x806fd3000be080b429c368005e7dfd540024080520900173480540800bf512d53c80420f29b8001e08127c000c4bda1c001408ce64002e0801f0f1887908002080208903703c800c8e14f4003c080004f080005908896d01189c47f400b40806ebf001d64807808627400124bbe5000140802ea500d59880c009be933000008804c081541f0021f080020803899008854809a05ddf803600804faf005a18820a084852d0003fc813e918b28001a080b38100220480280808b57000aec801202a180003c0800a8100b7a880140810df500076080480800a630098b0804232774c0030084da970001b480180800871009e3c801c09360c002008007c3232c3480668c873800d6080303701697481440804ed70003248152ac3fa002d0083b00300028083000800a8596908080a2c8828c004e082aea50002e080340815fcb0019c8801808046c70013c88008081f5e30000988028bff5980044,
  0x80b01500044080220e4a74009c02d57c009608001f7080062b00adb906860800683039b3c80060803c85000b00801c0800bcf04372880600625f800180d03c80020080365300041880280851ecf000108806e08006fb083aac806c082312300014c808e08044db02b008801e0800af1093ad48018118af400380802b99000a4c8024080864d01408c805a080094d123d60801608006d31a5524805a08075d100024080b0080163304da20804c08001332d11288026080410b048e6c80d00d050c032c04618401a40ad6d400be0a86c001d40800eb90045d88014627b9000940800c830808388018080422300f3788060023928005408021a1009930807e0b55fc009808f83a1000014803001b344002a080092500d930802a019e2c00520806c2900a6088006027f24009e080059525a3b0801601aacc0008080341b00ce24807c03abe4003e0d59e000f00804ffd0006808366aa822c038a,
  0xbfd6c001a0a62e80018080357700794880061264fc0078080089b020a1c805aaa47180082c6528c00140818bcb000104803a0800515b986c880de080045d003804815218acd800600c7af800541791800040a842000012080069d508854801e710520000c0af6f8003c1f00b0007e037254001408005db01300c802a14a758000408039a106cf9080d2080064701353c8068083628300029c800c0b541400d2022ba004f0080094902088081a0ad76400084c0bc18002e08543eb0002dc8002080544101ce588078032a28002847d3a800c20801ec7002dac802e08009a32d81d880a4080157d0acb50802e04c914003606e77800365fdf9c007e649a4000260319cc002a2f8a20006a08020c5000c6c8014314ad4003a080109d006a508014082fd8300072880a2080783d00bb94807c5708340086,
  0x27abe4003c04701c007491796c005e0817d730020408038110bd0005808002cf6a81e0802a70de5c00e005f14c02da080043f023628836c056880005604ccac0030238f3c0048080010d1043d4801208062db0002c0800408018f5006af8800c080161b052560803608006df00a8e4800e413288005808000b508c7a8802a031e540074104e54014e080f38f002c7080f00806d0f01d5508044080025107e518803c080e37700055080900802aeb003a90805401df6800101f249800320802d9d000664804e080359901c0a8802e0800a31005bec800208769550001b88066033994001208009a9057d78801e2d5f8c000a0808f23002508815c080051b04a7f08084080b1dd003318840e080056502b4dc8018080078b01f3bc80380810651001d6c807e0800a7b075c508030d3bb900030083b717000370808208010a3000d5c80c20801e0701710880b406a700005408942fb0000b8802e,
  0x800059028f74801a02de200090080202d002b008006455684001e21d1d8000408f8533000030806e082eb11000754814208000ad0a54b081f40802c590b024880e40800b99007d20827608016e5000c5c825c080a1ab00171c8032024a2800160801b6b0efd548006031920007235b13400140800d3d093e5c8022281df000180e65200008098b70005208001fd01a4cc800c0800445007824804212f930003c0800c4100214880b6043054002a0aa90d9000008806c08001070c938080160800841019e6c809e0aac7800420eb6fc00dc080032900c57c803e05b36002e80800a971a4e9084d80800ffb0035a0801a026c8c0048080013d027244801c080038b014ab480309ede94005a7f2870009608002dd08003df01d21500182e1484002a14e0e0005630d07c00160804459000c18804808000354724e88006023154000806a1d40048080103900fdfc8058,
  0x801343075f1c8046080143305ae88800c0825a750001b080260800de703beac805a08100010018b0806c0a79ae700000881b4080138700c81080aa08b3a6d0000ac8090678c64030609be3000640800493023418800808002a508005b300a4d9003c0807e7d000460802814db1000c8080033714690081bc080083300a0a880401b1068010a763024008a08044290036a0804e217fb400280801fa500191480122afab00006080800f005f34806e1406c8001c08293e90006f0800c1dccb80018081bfd1000198801406dcc0007008010af00ae60800c06fb880044080038b0071c080040800e8f02aa38807884fd3801b808052c70056c88118091f18300001881dab0d8dc021c27dadc005408156010000e480aa7444c0012a080d2c7004074803608005bf03a680802c08005cf01f4f8802808000f1080051703e629002c0845b7700008081202b8040000a081fbb30000b4800c080cce50009e48038083899300007c8028,
  0x3bc6800760897453000024800208028bb0105b8807c1bf6f0009608013910638f4808a34ce9000080802add0065e0803a04e8ac00060800185168360803602460c0048054dbc000801ca74004c082b8af0006fc800857aa140046c6ac200030080001f0ccd8080080862adf0000b080280801327002820800e08019450094b480420d3880000a4626540014060bb400d22340a00070080576d0012c0801e2590a4007816cac4003c4a5a4c00080806b89003424801608109c90001e0819e08137cf001f8c85d05589cc00480aef84005006aa2400182f14ac00425de92000d003f780003061512000669a72bc00380876a990000c48070080078d04f0ec801e0800d03401e38800ebca2a40064080014b3180b4800808081190004ac801e2e4128002a6c9f2c009c080214f044e948016080011b080015100f3610026,
  0x80011bdb1e50800a088cc2700002480080800d55001c0c8034080195117c52c800c0810e170000fc805a18a39800f6080010d080022d01d6dd00f8114e2c005a0800617057f688090074b48004e08ae68900008c801c28623c00180800251007bcc803c0805cc9000ad4809e080118317539080520c522c02c60810a00006092fd4000a1c71c0001a0800dd50024d480240801d230050b480520801369054ea08354104628003c080c221004500801a0f5ce40018b6747c005e080025f03d9208014088bbe3000088804203c7cc00100800a572d15cc803c080cca3003804801408001190600f4801808013df03bc3c802808003fb00f00c801a080013900ba4080b803fd50002c08284e10000b880a6080044fd56a8c801a0801afb026f48801e67208c0034080147500414c80300800e871fc67480c80803635069cbc800a160350004a0801f5102528c80ba0800223008f48823ac2117c04e00264f400de,
  0x8005d1009d0880787187e8001e20000053fc474804a08001f303cbd8809608000c70321c480283f4adc008c03c874024c0a077403cc08a4daf00004480100807a590015cc800e080069d00a568801008007b500d90880f20801c8d0c12c480c6052148001c08002090223b080140a9778005e03204c007e0806c190003f08006080166d002d0c8042054060000c2120b800060abf0c005a07e948001e72768c002a080016718571880143529100016a0ff7400061d8d88003c01e2a0008c0801ead00dbf8808e0801c3d0140dc80e60831e0b0000a080720bf24c00220801fd3055878810a080013d0c953c83f60800a7b007b088024082223d0012b08004080038fb5684880181173d800140fde70007612e79c003290d6c000f406016802d80870d8d000098801c081b4d90000f080660800d790014ac806008114a700471c8048dd70840002,
  0x260780058080003d080021d055b19001e08cbc5d00003c80e008648c00cc08082330003bc808208001df25f05080200804783029f9080c60805d4f00095c85fa08007510030d08028110280002a082abe700021c801408003a9005e248004085d6b3000054805408006fb16da24800208007cd1739f08052080010108003970113f500aa08172bb000248802e29a1ec0066080f94f0000f080a408037df00965880a6339d5c000c08006b90074c48062080010f0544c0800a0803e29003174805a1bbe08003608007791c317c8072080060703b118801808003b900da88804207458c0092082fd000240bd178003a07e06c000206437001380800e3b003ee08010080150b096d8080840826b63000078843a0800e6b319394817e6109f80038080d5370002a8804e08019a3006e24800a055e78002a08013f9003f8480141249040040080096b00cd2c80120801a2f002d488044080048b00adc0808e0800a7b038d3c8060080095f1da5ac8066,
  0x802077034ce48022a97ee00008075c100018969b60004e0823cb9000344807e080009706b1b8820208008831d541c84ec08001c1080029300b305000c080eab9002bec8006377f58005008beeaf0000288078065a6800840806ae70002f0802408003fd0059788018081143d0005d880100801d0900cee8801408116dd0002b0800a3580ec002c0806317000734802e08010fd002e3880b408018d7008d0081b008000475906a0808c0792e8004e8aeb6c0006080ffa70024a081cc085048f0000a880c208007c91e766480ac081f18300012c80aa033158000c080b66f0016008010043f20005008010b11604c0801808000354831f0801e034f4c00e408017cb067174837c0800751006f0c80b4080230b00420c8032085bb470000b88010343b78002a08b76cb00003c80c204fa30001c0572e8013e08001a5c47bec804a0800e2f0712e88064083361d000240801808af09f0000308050080077900c2908054130a980078,
  0x800ac106b0608010594840008a0382140050080042507af3c80160808995005fa0800208011470ce9bc801608140fb0001508036080aa6b00027c800e080de9d0001d880520805f7b000bdc804a05557000100800b8d0fae30802608006fb003134804e5fceb800280f1248000e0c4c98900000480180e3b64000408013ff0020048006080783d0133688066080009533f48c806c1f673400f610789800240800fa720b3e080086d6b70002208191110001148378083004035608021dd01e4d082441324980018023fb80014080b9030001f080480801f91019280806402c26800260b878c002486109400064db5980094c07ad0002008911e100005080120800239017044805a0a071a9000008800c0806f2f0053c0801602bb540084080150500c63c8054080629f01c34480ce080048b01be788004080cabb001ec08060080970d00318080ea1770e400ba0808e1500cb88804a,
  0x100010d0cb510807603bcf4003e08003cb0083388046082df0b00042c800608302fb00039080c809aca0001679872c005496b1fc0014080d84d003424868e0469c80200623a28009008000c5060988800c0800e9b0401f080b40807fed002af8805808000b30a86a8801e2fab7c0006080044f7c3230803008001f7118650804408096ef0021e8802a67e464003a0f0780006e1ce9f4000a039990002ad1cd54001401e914004808048970011b4800a08029f30a83f0801e080017b00c9b480120f6cf0005008001b70169108010080031d00e91080020801f9d0077248030ddc234000428fb3c00420980a0000608805c0006080005921e5f8802a08002dd0092c4807e08099530002b8805a04f8b4005c080d9510011e4805a08016f7003f98860408001c10c7290822e0c7e3c006801ecdc002eb567e8002a0803325001374801808003d19fa8848032,
  0x83260f00006880ca0b3484068411331c0006080015108001c107a401003808b9e3f000050801601ab8c00bc29aeb400340800a9721812480321d4da0001e2e3e1c0016080f50b0006a8807e084940b000294812008031a9003384804a08006ad018898804c08157000383c25a0007849673000060802e3300196480120800e9500134080100801a4d0696608032083b1350004fc80180bdc8c00ac08017e1000dd48012080038b0178b0800e1a1f14001e08039e50016e8801c080002f717000802c0805a4d005c78801c587bb000d496e4f801fe0822e7900019c837008001a304dc7c82ee0841b00014378de80010080015d0d9f0880483028f8000608470bf0002348066080465d0014a0802009052000460864e4005a08002c517b0e08098080045d56f8f0807e0801d41045ac4800c08052b1000634801201e9880030080597b000368801e03702400220806fd700b6288014,
  0x845ed5000398801e086efc006608006550074c08048025870009a0247ec00c201ae88014808011f5001e788140021f98021408007e1002f40815206ff7c002a5c64b80124080047f0ce10080360800f1704a454802a080018d00fb40800c08019790033a8805a0ad258100000c800c32c2bc00140d8604000a0800bc3024660804a024f3400060802ed3015580830a0803079000e9481d608008833f9140838a597bcc004608083350077a0801408001151a13088078080b9a100024880341c00200044187918000a0803bc300708c800e02e558002a08002dd007054806418f8c4001e4211d0001e0d13ac0030102a4400664942980036080033d00d98c80360800cbb00171080600801241077df0803e08001910db844801e08003059a3a08800a08009233d14cc80140801e8f00f06480a0139b9c002aaafa48002ad61fac00362774e80050,
  0x1468e80018cb7a48008e7fa5d4000e01bce000880808243000270800621000c027608000f102e7e88408080094901a4a880c608001070a6914806618f0f0002a022df40032502d18004208016af000e2480128da550000c307258008e081c04900024c80060d2750001a08010bb0046f480060805083002e9080a85eaf8000180777b000de01d654006c01f96c003c3b1ed4009408002d7015edc8030080296f00a05c803208003e5005218834eb14b1404600801a2f000fcc80180800337234b948050080fccd003454801608001df0b2200805a253cbc00202582cc001e22cb70002e0780fc000608004cd06fbe880f6083f5d100012c80fc04c5b4007e0f226800741854e000883abc90000e0801f670062b4807608613cf00004880ba08008710457448002080003b8748d081681372c0001c05e9f80020,
  0x833c4044c0461a4002ab3f450001c1e5d48000c03d1a00020080035b3ab320805e0bdd14000e08013ed001588804e08012b51b48748016081422500054080060c0b1c0032062770000c0800abd0031d88012080238f00176c8096038128001ea1d33400c03d3f9c001e08005150569f0801208029ab000734801e08334750003508052080014b0655a4805c080018d00e1d483825fea100012022f5c0032b567080040080006b08001fd065e69002a01df34021c0800dab00225c82ca080a039001908801e080025903075c800c03663c001e2e90c8001460c4d0000c0236f8006008008a501cda8801008215d10013f8803208825e500002c805414dd6c000608001370cf340801801c3f00084080606500d4f88028272ce8000e03efcc00303c406c0076041cd0007a08002f500bb648078080a3f1001204812402520c000e,
  0x80050b007528803608043cf00259c811e080032b08376080b40803d8503e0e8800608021b500069c800e083232300071080a2080006b0800463058035005a083835f0002a8804e110f740010080194900126c800e08000f108002e702b00100a20984e5b000014805e020a0000c2a76e2401300803ee100a9a48020055f9400a80b92ce300000480a801c354025808000ad05a2e482260837c0003e080082306685c80480801a2d00349c80d20609b00006080007f0249648028486da4000c08337150000e4804e0800257064c8080020ec6ec001c080059f077484806e100006727918880ca0542dc008a08000ef0819c080c208012cd00bbb4804001cf440126524b50006c080055d3e16d8804e0818bf30012cc802a080020900895880540805d4f027000802602da24005a08009a900d300806008004cf2752c0806402b3c8007e9eb47c02ac080071f0020ac803808033ad000d94803c0803703037bbc80ba08047050004d88136,
  0x80052f00a250809008005cf043c308048080013904c5e0800a080031d877224804864cd7c008001c28c0016058d7000060802239071e748006354d0800da4c7a7c004e2316f800340bac00003227861400104ece94002a08002950800443010429005a0800eb901d664804808003df0a0a3480300801bc5016bfc81f40800eb703a8a483221398a80038083e465000178817208080e70001ec8002c8b400000c0800a210048c88082080113900105c809e059df800fabb4a5400e00abc1400be080e875003168808608013bb003e548024080059300ec24806c08041f3000784800a0455e80032052d84004c0a289d300000c8042080048b00cd0880181c16e8000e195694008402c05c02047d75bc00520800a93001ae8827c08093110006c080f60d7ed40018958884002ca4e0e401360800e5d004c2080060812ed1002a0c80ae0655c80038,
  0x80715f0080448042056cf0009a6d251c009e1cdea000a2080002f08001150cb84d001e08026f50487a080104ec540000c080089b1d4408802a0801ad700ba3c80a24f61100008080242900ce80805a1b6e0c00841564b401b60800f5904fb588088080121d0031f88038080042d0053688040525e28002003a6d8006c08013693249408046040f4400860800da3393f9880700807577000738801e14781c01d6b0b72000cc3613d8035208000430800101072b350090092e9a500000c806e080266903be1880580331f80018923c580008080205f00de98802e055164002086090c00720802ce3001418806a2247b4000c449a2400aa085e2eb00003880100801ec7000ee880b40803feb013710815608000e908009250107ad00a237bd8000446c5188016227ee24014a0800bb727aea08042b35a2400280805e2b000fb4803e0236b0018c078d1802f4,
  0x6954ac000608025130047a8801023a2880036081d0bd0004bc806008119cb00018c800e084aa550003e080660800241006cd48004080ecbf00390c8030080157d2ba49c80121dd378002c1468d0069a0801237003c84801e08000670594008042080008347f52c8062081895b001898803469c030000e080035b1c48fc801c7bf57c002608045bb0030708094080024b2b5d38800e0fb044004e080425500037080162e7e2c000806ca340036080042509db2880180801bef01b4d8800c080143b000e6080120dd4f4002a08006a13cd1d8805e94eb1c005604c9000142080011b0a9ddc804208027950bf7d8800e0338a4001008003a104dfac8078381444006e027c50005a0814ec70001c4826e01b4e0012208010f301c26480ee14f1c003cc0800d132f8578805008068c5005438803606a67c00460802b310006f08006080024b0074f480800804d2f02dc2c800c082d07f0001cc800c,
  0x8001a56a656080080801b2f0f6290806a080b80700027c807421f09400880804ecd004efc802c07e1340004dc2bc40194080b11d0017cc80b20801cf303d06880444203d0000625bc44001208050a100d06080d81b2450006608008e110f57c814a054290019806332000100800de50d2a80803c080dbaf0026588104080003b08f600801030dc20003e13c6f4001208011810206c0814a7e546400fa0801f4b047b0880a418fcd0009401a4d8000601b0b400869160700016080045d0db0b480062fe518000c0a7a6000d808005f3005d90801e0a749c0212053470043808510b50001a08016082973700038480360800277c49d5880081e2848002408ed30000c0802eeb0006b8801608064c9001884800c080560f006a7480246fe76c00f01bfb3400200814dcd000be4804808010a500766c828608004eb026250801e080052904f0748020,
  0x80121f06cc54802c2c8fcc00064ab3d0000a080c73100246c807e0ceb8000d4080358d013d988070aa5278004e0818ce300171c802628235000a803c940002208009a305abdc800249a8e801720aff5c00680800f4d0c8c24800408ee84003c0376bc00121f31a00020080074b0146608006080793f00872c802e08179db00010880cc0904e0003e080218500274c839c02c50402e8080884300f73481625b3328001c0508200008080010fb3e210806a080091d0ecb5c80060816bfb0000f080080257e000220808759000fe480300803607078654804a0365080024080001f3035e0801c0801a030076c8801808000c5080032b037ae900300802ce104abc8801e0806b75001b6c80c002ec74000c0800065b25f3c801e1c17d80018080023b00655880a40804229000890802e03387c0066080634300034882b219e45c018004673400cc031f140006,
  0x2eff1400120802cb70276788014709180007210a6740018080094f007da4802a080020b0952b8801808013eb20a178800419656000b0080a85f00278080100800511003a20801210779c007801ca1c0032273b18007c080036d1b76b080f20245fc05940cdcf40076080186700115880786403980014080378d0029e0805a0800611163eec8004080427d0005ac80120801639081c0080662019fc005432b47c00c8098cee700001c801e0d5740000408048b9000c4880080ac9b8000a434acc0018a89cfc001aac6610003a0807255001434801a4de0280042038fa4000ab2c9b000501ca1b0003c0800e2f01cb38800a0809715001914805a0801915000ff081020d551c00020800c111dcd88805e0813ae30034a4808601b2c000100371a000680817d4700043080a20801d8709e9448502085d7f10001388206a51e140004,
  0x80187d00687480040a5c0c001808003470127a480420804de1000828807e030ffc000209d941100000880a00803f65024ee88096081b623000c248060123a74001a8c0d680012da2e34008208022f713ae80800818c1d0003c0800aab06ca488064081cd9b0004b081d44b3258014608688d900021484360804b0d005fd08014026c48000a080277f0760a4802a08030590471008026b19bd4000c11faac000a08003f522d628807861d9b800c60800c0b005a0c801a98b1180096050944000402b0bc0038067d8400b4080302900106c8048080082100bb9482ec08267670001bc800c080185501d7cc80141802a40018080052917fadc80be080010f0de97880621ba04c0076625db8000e03e57c00cc7447640060080108500331c811e083b3d70000788386080090500459480345a97ec00180801ec10057cc80323b8570000a0805afd0002ac8018,
  0x8133d90000fc801808106c90000e48018081538f0008c480420a47c00018080206305d4b0802a0809feb000dec803c08020b1028d648086080150b007a78809008013c3005f98802e080095500216c80547098e400b40480fc002a0801d5d0097c882ea08001b709e32c8190abb54400484135bc001e081b4fd0013c880300831ec1000078800e0832bd90000f480ae080017500ed40805e080009701ad0c801e020b0800120800509005ba4805a240270003c080006d3555488002080b5a3000ee480a6080120d023f8880148f320000286520b0003847aec0006c08005c9977378800a080077300c0fc8014401ac4002808000f104d0c4800c9865ec001e0800ce501c6c8804284383400e601d948008e097f7401d45620d40486080fe9b0025c8815e080254f07fdcc803c0804ed700b12c80240c8f21100000480305243cc003c02646400300280b4004e081e4e5000188802a,
  0x2b3cc0030044d5c005e7f6f50001a0460c400720803b9b000e7885143f91b0001a6c536c002804c0bc004208001b708004c1012f190042080a0db0095c4804e08fd0d300001880660800fef3a63bc800e046a80009c8b0b28000408021e90eebc080120807b550002048012075198000c0ed360002008002951366608018dca3300040084bca100009080084ce320001e2e398400be080001f08002e70d6f39005408004cd044b80805401e888019a0800c0700f20c8072186040033615a2440400034a4c0014092e645000034800a08006d90ac81880741cd2f0001809d40000a2080010d31c50480047ca3340006080267b092928800c080472f0084f0806c080005308d4c880020830745000124800a0554a0003c0800dab00127880380800ad90602d8802e0801e490e913c80922a62c8010208035bd003bcc80460800d3f1b247880060800b99027ad4803c,
  0x80014b33d08080f20d4a94005806e454040a0378b800a60800a810056ac807201c3380048094998009602f07c000ec3d810003c09fc88002a080008b4d254c8084080018d00cc5c8052080550d025b78804e01adcc00de080003b08000e50603010078081f6ff000270801a05fa8c003408000fb080028d038545003e41ea08004248817c00d20800607161b10800c02ca28002e50a1ec007e0800bcb03b220801a214f6c01380e8114006016f74402322351b801b808003296209a8804808017cb0088d880523593ac001e080024b080029303f0d9006002bbd800f201c63c020a080042701ac00805a01b3f400040800151080058f00e94d000608007f7a5a368801808266a5000228801e083339d000624803e080156b0151d0800a8b9e6c002a08003b900a1e8800644d8f4001e0214e00066080030100f74480360800f2900f138803c0564900182,
  0x80a1290089a8804e4e1f8400aecc61000364402a68002a02601c001208000bf1287c08020bba98000300803599006220808e08009070161948260080061f43a0448126040c5800f401b9f00066082feb700021c81380801da7000ef48032194f5000429e7b74002208081590028f880081c31a8001207330400340800cb900fb04816a5f3eb8007808053b9014648804e26cf1400a0080022d13c734804e0815c9500015080360eff1c0206080c55f000f2881da080060da3ff4c82bc08000d30800137241675005a1035a8000e0b0b7c000a08125f50001c8803607386c000608008f5002c70800208003cbdd98348072080090707c418800484df20002003e9e000fc080074f0034b8801e068e3c002e08011fb0ccc30801804bde0001208000c505ba04804e24d7a0009c0801e4f0539e8806eb52a9c00180800edb0013e4803c08045a3001c548172,
  0xac2028006a08000ad143c648030080045d225e7c80980f358400de087024d000188801c0800b2d001a4080360813e010000e4801e080024100ee3880120800acf50c55c8014129824016003afa400060800493b3d30080480801fe100a4d0803897a800027c08228bb000e98803ad4316c000c08016ed004e3c801e2000003a863c080389e88b0007c1cb828001e0800101034854803624bd3000d208640390001bc801e080d9a50003f0802c0800223031ca8806a0802c590726fc804a080017f0b8990800c3085a800400800bdd0771d880180800a570b5878800c33cc3000060805db9002ae480200803cf1000b5c801c500ab400c00800713065424800cb86f74014a080a6b50009008134032728024c080064d00500080b8051750005a080975d004794804e0800be92ff7c080960572f4003c0800d3f166014802a08130ff003bb8806eb4410c00300809247000434807601b8a00014,
  0xf162400040d338c001e08010211305a8800c4128f0000ccbd288003c112c80001a0e31a4031804856c0022046c68005a290814007205bec000c808005e702a190807c080823f0033d8806e0936c33000034801c080d7a70013ec8048080001708001eb16ac35001a0800ed501f7e0816008003d7014820801801f230003208045f5007a0c802408003f5108c04807c08010251ac40c8072b7f1c8005a0807c8100593481ec080496300e1b480660815b89000210800201acb400600802e7f0338748054080055dda312c800a08e2de3000030801a080007f08000bf05515500301b827c00a0080358f001494801e0800af1004c8081c80801cc9006f308290030bb00022080553d00f8dc806c095a3ff00000c80022fa9700076085ba5f0001bc804421aa0c002a0800fa301d638806c1065d0001c0800107012558801408006a100c5908024793dc8001e08300bf00004c845c080121d04822480ae,
  0x24630000c0f91f8007e0820a11000e04801a0418880040a7ca18003c0806ae1018db0802a03da0400440881d6d0000348040be1a9c010a087f8c7000100802a080b7cb00251c800a080040701ab08802c08001df026ec08024080266f058138806408001671cbc90800c0800d690a8cd88066082c6ed000b9481223de1480394080050b414f60813a033574021c0807b7700fb2480c63468880028080107b5899388042313af400480804c8d034ddc800255db40004e0809a7f00c4cc8052080006b08000b30cde01007a08409970000f48022048c78005a01dbd4003608d752b000018802a0800175080019917330500125a7a10003c04ace8006c020ee0005ca867e80006080124700100c800a17e4280054081f067000120800c01b858007e08001d300a5b482240271040072154720029409e24f700000880b4085b87d0000b081740800617bf0728800408067c1002e20801a,
  0x80bc77000df8806008004bd04063880240800071052f80805c08002d7063bd8806a067b84005a080357b00144082e4080080f06134881140800b1b03b4d083c60811ca70026fc80ca08008c3882210805c0838ad900069880420e9804000c0655b4004801dc9c000a0801e71000858800895df68008208005d1096204802a03357000060800277005b2c802a655b90002a0803e0900150c801e368ca0007e08014e300a6a4804e05db280056080034701b334801e0806157005720801c17f11800020800503007144801e648d48006c07e6100016080462700777c800e041b5800d870e098000a3fc60c007836228c021808001a500a42482ca0802875020cf080401a37f0006008f8c8f0000308072556b0c007a0801ab10e81488076689094008408008a50439a48030066e64002408068d700345c804e0800e9528680080120800a5770e234805477d03c0042,
  0x801acf008ba480506a91d4001e08083650019d0804c93d48801562f523c0074080049362aa948028099fe4004a0f272000100800407b148c080d208011d100a23c8006aebf10006e080587b000304800608049e7005b18807808003d7006ce8808e8684ac009e0802e7909a6a080403f5760006208bf0c000602b090035e0800167186474802a0800043080015b04b90100141a435800100d1028002409b4f0006e04ddc400300cda761000004803420e7dc01620a3668004a08007db003334838e080155f100e4880320803eef000bb4802a055b20000608057a900832c801c0801a93006a5c8164081900900089c801003537c004408094010006dc81380801ab9001234809a08013450edbb88080080481d029a98800a08002f901de1480e605f768008408a8c1f000020803a374ba40026348820002208000e505e22480260810bb3001ed0808e0841eeb0000548036,
  0x2d180004a0804ecd03a10c8018419aac001601b2d000061de7dc00480b7cfc002608000e5021ea880041ae020003808012d109cd10803608b0dc01a85b821c0018080079d01dd84803202a320002808005e70083d0801a08028d90773fc8132038038001c0801f990621c0803808004434cbd108004021858005a113a24001e07a748000604e564001e0af7100032080a5fb009c4c8186081af03000160811a0803a2b001784802208d9180006080e85100038480c602c8b000fe080172700211c815c080833300966481680809ab7000dfc800a3700c800300849477000108801e0804393020c04800c50e7f4002020e2c4000a080ef6b005250805c085df05000058802825f24800f608000efd57dac804402c35c02a40ec84400180e05bc003c01e2ac001801d70c000208088930001f0800601fb44007c,
  0x81544f00045c806608000a70260b8800e17917c0112cd50a8015214d41c00f46550bc008c0802ccb000a848004080002f08001191a351500320804c150188488004716b2000025c9674001008059ff0087b480a8080164f11184c80d2033588000e09b314012408008590044c4806008006472f261480204357b4015a0800a7f6bdb10809608021f10008f4800208042cb0145008064080019906169881520cd054037e08000c70f26a880a80249280228034d480028080262700109880300da2c8000e24fb84002201dc580002080004307e73480160a14a800d4065330004c08004ff0349688012080587300689480540800e5d037a7c80840800eb7006594800e374ea8007201e10c00a02afb4c020a0800da300ce1080500800c6103391080220800c770d215c8032080170909eb28804208747350001948040070a6402cc22483c04d42c27d40022,
  0x80046309dda0812008364e50007e081400d7060002a06a7d4009a080049d004668818608043e101eb6480680bbfc401080800e9b00430c803c03ed04002808009250581ac802608015c5081038803c08527990000a080180800191514c70801c080edc5000468804463e570002208098090010ec8018080c9370036848002080006508000a7040769001e0811b1500256c81ae08005170230a083ba0801aab00212480aa081a2810000f88054091317d000010807c0807721003a688026080c91f000154800437cf8c004a08057b5000c7080a0082206100033080200800d011c0070802a080603700036480760dcd70009660c624004e0802cb3002838814a0869fbb000084801401fbc4000a0800a97007548800e0800305ae43b4801c08260ad00012c80a401e43c003c080dd69002e6c80cc2a9c1403720800a570518d880221dd69c003c044b1400421835580032afb61c02340918e4900002c80280219fc00e4,
  0x800337010e6880ba080003504f27c801849f684007c43df34002a080080f5594e88066080789500069c8002080217300c7188024026d4000a0080048b140a008018023250001a08000e31a0c0c80fc0800e95001394803a08006790bb8f080b407f5a800c839c218006cbd69e0061c08dad2900004880140800b8d0487008010042ba0001a0ade34008a035d38002e080c9190036e4802435eca4006804bb6c008e08000ef1b8e388020080719500053881483fa278005c0809bb7000b80802a08009e304fae4800408000d308005110180e500600892da30000e4801e2da878003607e7bc001a05a2980022279294007a080e8db004d30805208000b302a0b48012850ea8004a72ae14007c0aac9cb00000c8042082bced00013880e40265b000123488ac000c080892d0002c4800808004ff00800c8082080002508000712837a100c2b6ec940076abe01000a8,
  0x20c518006c080c857000230814209960c030208024dd0063f8800c01e3d0001069a410002c4cb208003a9a5a5c0050048124007e0800251012478819c087a500378080010d16950080721ef5340038080915100055c802208005db003ac880120abb1c00080821b450008b480360806ebd000778804202135c002426390c002848ff240014080074b2abdbc80301d0a5c00a60800065080010f0a91b9000612201c00080827b9500032c80d808005a700412c80de0803ca7007b7081b0232e50022e081fa5f00008c8052054b100020022cd000900801343025f10800a08004c7130a64802027043400282b3fa40078080657d0034bc80c20803b11014dc8823e08002cf00b67c81bc08020690007ec808c20f21c001c3ba81c003002b344000c1194b4004e080084101dd6080c00c26a0001408928fd000028801225d5e40006,
  0x80013708005e70142e100b6041a8c005e08104e7000d6880e40804193001b9080200d333000882266e0004a08082d5001a148006080033d364c00807204c5bc0166dddf90010256007c009e080154903317083ca080093500536480f6080057708a630806e084058f0001fc800435718c00aa08418c70000888006080e1ad002fa4802417f4bc005a080050b0172f08046bdaac40026083074f0000e8802808029bf000c18800c08000ef022830817ca2aaa80186080008301c3f4801c081e9230002ac803c0800823004be4802095ea5c0064032a3c00c208031ed000c7080300821a3f001150816e25c5a4005208000a708001990748b10002080a0f300cf5c8016029640006e89425403a20929a250000208100080042d0131a0804e08000719c9d4480420803c4f0103808008308a100046159cfc005a080001d109290802608117ad000d0c801c0320c40042028cc800260813dbf001364805a,
  0x8000493b9e80c116080046968ab6c80fa08000c5080016701eae140420ea93c01280b221408200801bbf03177c80260800481917900800a0800ce3075c84800c080463d0006cc8014080259f0045ec80120c92f8003c231f500016082a4eb0005dc802c0e995c000a72c5880008069148000644fbf400460e3130001a48c2740006080230b000910801c08108ad00076880c00976f8006c775200002008000e900f64081840234a8002a02bee400540ffd440024090435100003c80685d8ad4008202dba0001808002e300dcb0805c1443f8005404da50008202affc00c608001f70f5e8080f268a44c03d008031db001eb4803c0801607038e14804408004eb0bba748048303e3c001c08008a5040104801a06c80000e408009a9028da8801c64aa00003e0804bdd025264803461afc4001250a0a800ce09097400be,
  0x800233021df8802c7593d0005e080044f03c504802604c1a8003a37bbf400aa08000b582fd808084080004f080009d580d690276080074b003d7c81420804253000a988050080092b60c6b8801c40e750004401e1e8001e0806265000f5c811808001f707c104800c08352f900083480360490f80074080ea710019f0803c08bb789000028803601b75400ae0847b2d0002f082d40800de504c9f8818801d28800223142a400240804a5700384c803ca3206c000608002b3047bf8800c08001a38f8cb0806609abe4016e080cb29001ab8838c0800c25002150805e094a9400120801a23082b90804e083e07700006c80024587b0002a08001eb027e6c803408000a7080010d02baf5001e0ae88800120806e3b00138c80320814aad0016908012080015b2103f48054091bc4001c08021a100d7948026080f97700032080540eef58004c080ba7f0005a080320805e69001c0c802a038df8005808020c50109c8803c,
  0x801c0904d3a0808c020288015418000077612e0802008053fb0005608034765528001e08008710854c4807213db08009808004ff00516882e6082c13500009c810e089fd250000c0803e04745c001e080121d00edc8801c08036f70011108050089330001203e9540030ae364c004241ced8001c0801aab0089108152083abdf0000648202080006b5047c8803c704eb000500801fbb160610801008000b308000df01f3b1002662996c006094cbbc0022073740002495b7e8004201c494003c151b8400022dca7800460801085012b1c865c0b8fc4004852b3340016080025f1d9d48801ecbf8d40072138f4801860876031000054802c01d2ac003c060afc000c373d44008808004631f584c80480829e270001148026048d7800220809e2d00050480261aee58008e184fbc00502feea4002208000d308003a1021ca90060,
  0x4efd44000e05f3f8001e08b86ab00002c80d8540c4c054008018eb01cf3c8016084cfb100003080683e82a0002e080098946553480a83a3134002a01abe00030084cce70000c080300801541019aa080782a8910002a0800ddb00141c801201c368003208000e903553480520804f090010b0808c6e2e880012080082100490c808a4449200078080092f32f6f08006080d01f00454480604752ac00be0800cb90e66b880206bdc280100080259f00d4b88042537d14009008039bf01c164801e08000fb012c18803c9c0150004a080e807001714802e0800f0d00132080f01003029000c00801a02e04c03c00b2114010c080051b00303c80124d6070003215c034002a081ec31000e0880060800bcb002b1c80a208002dd058e088064080155f104dc080de08031ed000b3481b608004d500ccd8810808a8de70000a8800e0824f290004b480600915b8f000034804e488cf00058,
  0x800dfd008d788008d58ba800400801231013098800826a358001608000e3014b44802401b2c4006889857c0060063bb400d0085aa330001bc803c14e014001808004cf080064100435d009c37db8c009c13df7c009043d93400aa08a8e810000b882280818efb0003988084080521b0006a084c608003df018624801a3aade0001607ad0c008a08002c500f1e080500800f430408808018081875d0013f0806a7a15ac0032087798d000028801c080039700b2e0805408000ad901b78801a13579c001e0468680048080006d08001eb1b66390034080207701c5908014405c98001008006df00c708802c6646100058080136908b3808002080b915000a8480d8cfdedc001008179bf001614804252f8780176072724002e080017b016da08020080db25000e20804e081adc7000a64800a0800409034cb0803e081368500023c81920809c97000530804603774c0062129400002e,
  0x3dfb0008403b2c8000608002ab01c23c800e0800755137c80802e04bfb4002c08030c70027bc801201ee08006009a7d80072081d773000cd4803008004095e829c81a80bdc6c02300800bb900fbd481180814033000a44801a080214f026b10802808afc000441140f800700805afd000bb88066083124700024c8014333244004608038e3004b48801a080230300af94806a08004a9507e708032080004f07f444805a118ad8001008012cd01e8e88044664eb000280800dab006b40817c080032b56d9c881e008a4e810000e8848008231af0000c881f80801127011fd8801c08003d714d9608042080102b004854800c080023b1348a48002080314b004cc0801608003fb0130a480123c1530000c8c58d8002408009ef010b30806caab9f8002c080058f0237a0802842c3f0004808000df016200801408001df08003e500c2f9001c080103f025b60801208001cf17e92c801e157d400036080018d080068500b42500c6,
  0x800d2b00a990802a08006f700f9c4801c425214001e08050e300a18880ec089428f0000b08028080013708001c1072541032602df14000a08001990b4960804a020944004626cac0002408003772141e8801e0800371046014808a09ec40d000018800e02869400782f3a4c002a164d6800580925080026080017508001eb0797fd001c01ca04004a0801d35001a808016d0f20c0012080061f003db0807a0800eb7002c8c831208006fb0110f8802207be4c01a024769c000a080033785f980800e1c4bb4001c2626740012080135700106880668ad7dc0014146a4c0016026bf80092082c0890000dc80300840f4b0000a4819001a55c0174049aac01ca08002778e8dd880ae870e8c000a0801021001e18806008ad41f0000a8801e080abfb00408c800e08066470011c0803a08001fd016314808002da940022083e3b3000048805c0800bcb00911080be080f9a900231c83d2,
  0x800fd10075cc8036044cb8000208000ad08002ab015b45000c08055b70011b480120809287000de8804e081450700022c80180c4574000c080065b0082cc8018080031d00fbe48022080006d606cc0808c080554f00698880820800d55085a7c8156a1698800fe762194009a080052704ca28845208269770004e48052605b80012e081f7f3000fac80060fe5a8007008012c10052f8801808017b9005298806808004c7049648801608ba42500003c806806f85c007608009250058b080b608006230075dc8012080628d000c4080480a1788b000010803c0802947000b3880580803d0d0008b88006258aec00180809a6100689480068139c0002a1fc85400a487bf9c00b22ce14002c6081a59700050c802412257c000c0801df910cad48064080088300dd7c806614cf4000845707c800ae08072d9003f9c80200806c3500024482e60800b7b013d1082366d94fc0006080084100a5f8802813d5c8002c,
  0x8027af000fe8809c08047510017508024081b14f00089880de08005a701d3d4803408d8d450000548054080052700303c801408a7f3b0000448070080055d136f8c803008285bf000b1c8090b97c6c001206f9f00008085d32b0000e0800c08061e1000398801c10c83003bc08b2e9b00008882160802da900272c8366039e2000040809e8f000678801e5d6e94000c08556af0002c4800e080285b0081988066041dd40036080078d00dc30802453b498000a081bdc0054081056700141c801203fa6800081000017080001f140cf9000401c5300038068ec000ae08087a10024c4801e08001390777f8804c081090d0000f0800e08331310000bc8022086b62d000090805008005fb00b3908052080031d01485c805a08001a303d6f885340801a8900225083e00801645063610800a0800abd031b6c807e080042701d10080980e4fb00034038f88001213f82400029d19c0003608031db0061848016080008b080035b03c5290072,
  0x8001c90092248064788bd4000c0845c0b0000b4802a0800a812ca1988074080215b084d3080104c63b00026430474001c0808d7101154480b4104ab4002c080152b01425480103996e40048080a6ab000a5c80800499940018039aac002e0800283029310805008028bd0bab308028080004719a28080f80801471007c3081741c121800fa5f1d7400f20800b8900e5f084362a2de4006e0800ed1049e08802a080351d005e84805a0a468000107669e0001a7016e40082080ef630001f8801208004e1a6e63c803022527c0054306d2c005408b08ed00006c802a0800175ac2600800812d9d0004608004810fc8c4802c19c9b4009602bba0004e08016a900409c803a0800337150330803e02227c01bc0800185019d8c81ae1c2480026a0812c710006fc826a08030b9002418801e0804e9b001284800e080002f08000590f1a81000408021a10040c88098080016f1938b88030,
  0x806917005db4801408ba47900004c80cc0221cc00121686400058698010003604440c001e559f0800420dee640002092ae0004e17d974018a08001f30dbf30808002c6f0008405a5f8026e0800035080011b04964501820807eb90002a8811808003f50053e8800c0800851271800801e914124001208001bb055aa082420800337188ad480ac74069400d404f7d4000a0aacb800500a38951000008802a080244d002f54801008783590001a4801201acd0003889d7600076084583b0001d4807a0c338000040803e330004c8803e059d4400540803e41001124807c08119e70016a482180800649008b1c80fa37a17804d40801db7029e5080202f44100034085ed8004a13ad2c002a0803c97039d0080a87935d000664abd84005203b340006e07963c00460c643800300305e800120738e40014,
  0xb7d4b0005e0813e7d0000fc81220a50bdd000010816208006850023fc819204d588025e0800a970303a48082080774b0039a8811a06ea6c0060080002b0625bc8038032c1400240c691c020a08034e101d408801c465ff0002a04d514004e0801df5176a60801e088ccbf0000b4801e0272b8000c080a7590008d08020080d8730006d0801208001f30608fcc07e08232e70000d0800c080024b0800905007cd900cab3b74c00a808005650800751002e2d001808005fb002d54806e08010a300111880100898b01000078802036bbd8010601a4e405ba0800cc70231b88012c3776c00160f64c80090037f08001408432670000d08058080069d002a0080560d3934001e196808001e59cbdc009a0805ddd0004f8803e08009891c67b4807c06e004002008025bd035f84801808006d300fdc4804c03591c005050ac9401ec04510400340820af500017480060806b39000b40804e,
  0x803c890038a88018813578001e083a7c50001b48066080118d001510805e0800949724d9480607f83b40068673ce4000c08005cb01a48c80182557cc001c2adcec0020149c5c001008218dd0009248018a405bc00ba4327e000a20800eef0052ec822401c0ac00645ed454002608066c5001a80802a08016e100d8a4807008066070003248048080497300e85c801a0801dc5002be880400901a9b000018801808001eb065598800ebecb44016e81ce2000a2080064106636482a664f8b00160080136d04bc30800e08386150002fc805ec734880048080009d080010105fb6900a22f53d4034a1d0e30000409069c10000488002080151100440c802a86f3f0002808047230082e0800c0800eb7014a18801408001c141c020805e08000c11b8c4c809c080030521b904801e7807b0001a38363c001c0876b67000144806e0801e49004198800a08012af002bec804808012b300120c804a,
  0xbc790000060358a4001408010c10191548012091408500003880640802359021ae0821e0804429000e9c808417eb64003a080064d076f9880261409fc00160800c9501ca70800208014e7024d7c8016c7c0800050081bff7000260806c080b07b002f1880f01a9588012408001913d452084340860b0b0000c880480800611a3c7d8800c080b03f00a6f0800a080052f002b14803603f7b000ce08028d900ddb4801001bef40012062fd00038082328d00020080467dcf4c0008093ec3500001c800c0805e0700dcac808a08611f30001e88012080052906278c801c1b852c008c080041b031a2c8034082f8fd000744803008051a3000324809c08040db0298bc806e73c07800a6081684d0001a480020aceffd000008800c080010f182f80825c35c3b8000e052cfc06fc07bb9c000c08082df012974802408004633ac3cc801e2af838001608011ef0c6d2c801e08001fd0159f0800c08008c30067088038,
  0x800ae700e7388030080269f001a1881d8080031d0800607007309029a0803995009ec480060802e93028e188026c6e5c4001208079f3001d388054084377700017080421bd67c000c01c09c006a08058bd00fa20800608080950030b4804a5590c000180800e95015550800608291c7000df480b40809cbb00032c802e1a9ac0006e08000d303053c821c0804d8300b86c802e598ad000720800239718fd4801e7195b000269b211400280800101080040901956d00140806409017f6c801c02c7cc00140843bb5000104806c08011a10017b48088080015d080032b069f250120080901700ad04805c1ac7ac00240801945003aac80d6111798013ecf9fe401500819f1500081c83660800eed004ad0802008022e100631080180800277011fe080820a57bed00000c80260809fc7000cb0803a0801c19009c54809e0801f99058d608016080300100155480140810729001b9480120800ceb006358801e0802cff006944802408002e708003b300e625013c0800fe910179c8036,
  0x8016c300df3880242fc9a0002a10001e700c15c80020800b7b1cda9880300803703030ae880340660c000d208013ed05f61c82820800305080051500a639001e01baa4001e0801feb01fce0801208527570001ec80140808bf70037fc80843edd9400220808fb70010f8801e080388f00591c802c0800a7514148480340e760c009219b7e8024c211d5002160801b6500250c807808e822300004c8028080dea100141c80241748f4003e1eece000cc0800eb10015f882520800829703a2c804205f2a000b2a15e840078111fb400244d18dc004808002f90800301006b95004e081add70000a8801e080316d00165c802a080024b08002e30061f900123bb83c00180800125028ddc800c0800e17005ed4802c036b74000c08009251018b4803619b44000a80fda30001c1dba2800141ad5b0001e0800eef027934812408001bb021ccc81d69d9ba001b405df780042082d6650005f4809e,
  0x8003ad007a94800859dfc4004c0800c9500225c80560800239037a008106086904004208982b1000030803608010af56cc34805615183800040800871004e9080081adec0000a08008e1002724809608006490d4d008072038b74012208004fd04eed8834c0800209b028c08002c32d1400040a1ae8900000c806c080152b000aa480320eb6a8008a09bdd40064080fe57004d1c80aa0801b3b0258c8800a080079f138fe480120f36f0006e0800883007e1c801831b364044808f5617000054804a870fe0002a052d0c007c0409bc000c08031270128f48054080a213004c7480068e5fa800140419600016080940100057c80120800a850078f0801891a520004edd1f2400440593440004082744900008480aa08001af080021d01682100a81ff7b00006080158f01694c82a0080cb17000e74819e0ad9d80046080326f04f7ac80620e8ef8000a1532dc001e,
  0x2dd4d8002e080030505fab48020dd848c00600800611002da48024095c5c00e402d3bc0046080006d2d9d50c038624ec0001008003970059a080b0754f400046a60d4c008c0804021000ab48004073cec001806d9a40032a09e80002a5560cc00160800013080002f1440010012d9bda400c83d0fcc00041ec024016e0800a9f005118830003ceb803d4047fc000060827653000394801c080341908d654807416f05400420801e0b0009508042080044308573c800408074e700711c804e0804d6b001368803008006fba3c2a880260836b8100013c8036a3b25000246537f8005408005cf05cf608048059c30005a080080f0145cc80fa062d4800120800f1700804c8132083019100066080020801fe101ce1c83a008e5c3f0000248042082a523000498806208000b508000d3055395001e030268015a2a855c01ee08266a70001e8800c080b91b0021b0802e,
  0x5af9800780a93d8003c0802d4d0023608018a6b6d0006a0800277009e94803809fb3c014802f51400ae08039e5000c0080440687b8001c0892e930000c0801a0800f0b012b5c800a08019150095b88080080010f0b66d8800604de6c00160abcc0003e3db4dc00a0080a1ad0044dc8102080001d080003bc53a0105e817c6d0007a080141b0013ac814e08060d900dc20808c08049730006e8800408000893b1a8080120804fa900099c806e1f478000820863ead00003c801408000f108ef6c80840791740042163588002e1603ec00442e13e400b441e504003a080222100e17880440e88800052083bbd300003c8008746464004208142db0017c880642b878000420803d19003ffc8050081595b00044c80821164a8002a0541a40020080260f0080b4804e0805ced0003f88046080155f004284816e08002f505844082b80c543001f40810dff001e9881e0,
  0x80c253003b008018088c80f00013080300800a1303e1708084062c3800b2b190cc000208025e10e2600801608003b3005a6c8072080aa95002070800e07d8b40070080118d026b14808a08000f108001610919e100da080011b77c8c4805236bda80096249b1c0002080097700749880721197440040080c72d00018c804816404c00124026c0001e0816381002f04806e08002a100fab8800c9595100018080179b03772080ca080078d09d47c800c080092b00bb5c808a08088ed01266080080800b9900133080540800f6703f0888052080380b05a33c815e08001a5009698804e08082bd00eb54803009054f3000014803427bed400200816c45000b248166080b32d0016c8845651b0f4000c0ee7c4004a0d2440001608092d50010a4802c0800335034f54803a0804429048a98802a0802a8903e58c801a0238c0000a01ebf4001409038a7000014805e27f16801acc94c9001a201a0f401b2,
  0xafe58800a28abc1c01f208001eb1b26a0806c350fb8003e058174006c0800b5d001f94802408001cdc4cef4804c08018770568ec80020800a1f003d10805a08354f500014c801e3c4ea00030080033b0125c0801c08031990006d8801a088b0ff00007481660e7d9800423ded74005a080156708e410806e07c01c004c0806c5500156c81400803cb500220480540800313008b04804606b2c80002080123100295481ec086171b00003480240804e4f007aec80280807e2b0003b4801808030b9021204802405b1dc001e08003290a6200800c08035e70072d88050885ab800580800c83482b6880481af928000836f878027cd4ff00042401d1a80012080092f001f7480780a14e400320800e6b17edc0812408004450f55f8802c07262000180800815007bd080460817a4f00098480d8b72454005408024c5001e0c803002268c0032a5aac8007c0804483003bd08068,
  0x80020901eb6881d803a06800f801d1c8001c0313500038085240003a0810efb0029dc80260cfd000018080913d004090803c5e05b8015408006b9007830800808032d100d960804808001853007108064080144503dcc880320807d45000784803c1aa59c004c08001251021ec8012646a1000060800053080015b3853d500429205e0008a11352c012e0803457000b9080c608093a70001b481e4843f9c0048080157d00423c855a5c0a38001808344110002788042110f5400060800b57004b28803036b998004c0800c6d014ca08026080ac930006448034061af400180219b4003230c148002a04f7cc001c080e42b0013bc800c080003b2afc9c802c0807a930002fc80461246b0000602d12c000c08107c3001a1c802608004a3034120800c0801d410015e8804808c21800d608ace4300002480c008005090ede7c80e6080011b08bd8081cc13003802d0,
  0x3291f80058080004f480be8806608fc09d000024824008033cb01a9ac819a20b108021c08021b5008f0082ca084a7c500005c804e6e1ef0007c159fa80092b7401c002808006230770c4800e08031b102f2e88046080076db9a5f480300800ab50117cc8060080038f015804801a0674c800040804847001020810e0800eb7001b9c801e080029501ec78800c080006d02b2f0800208206f300011c803c085fb400480839f9b00010c80883b847c002c03692c00dc08014992ff33480e43c458400b608005ab3e4350802e0822f25000ce4819e0808fc9002028806008018430012488020130c88002e080159709861c819254fa380078a41d98037a321fa4003008042050005fc80101a8314001e080edf70001f8808001bf38001e0800223010024803a080003508000a789b5490012081e5b3000144800208000178a2000800c02d0f80066421ccc00ae080134906a0c080ea1cbbec01f2,
  0x3fa878006ca522b0015208d7cfb00001c85e608d228d000060804a98b04c00107d07b4002a08000b3080014b10114900ae23466c00381e4dbc000a080229d02b9f8805001a5b8003c5d002000040599b800720813b790017dc801e1f41a800720ab87c0008036e840004081dcb1000f6c801a058048000408006f70a7a008038080102100523080489aa30000a0585b40002a08009055a47c48006032be0000e066dac00180801a23000b14805a088f627000020801e0804dfb0016cc80400803a6700e94c82a008016a90054fc83d20800b110b06408312d0b834000c3e4b9400802ddc34001008001df01d4b4801a0809ba7000230801208713a500002c805a0800be1001dc8802228895400500800ceb010c548016303a980026c7c594006c08006f7020d6480481fd87c0046cc8ad80038080036d02c648800608503cb00011c8012,
  0x7d9280006e234814001e1093a8000a0807c070009b4803c080585b00143480120800269036918803c83de400006080178d0026f4800c321c0c00c2195298000477e650001a08077c0030aa6e6c00460233d0000c0800dab0467e8802c08086b3013d008022099bc6d00000c800c1d274c000808006232ca404800a08009f701ed80807a01c76c019e080071f0b62708432080078d003c4480280820ed300006c800c0806fbb000abc8032045460011e08020ed1219d4800e14b8f80042080224b0cc704800a765cf0000c07b6a80026080b40b00826480340800ed5006e1c800c0805399028e3c80600800565097374804e080cb63001bf080d8222840005401fcc8001890d8a800240800ceb0094e08038080496d0011b0804e222524000a0c3600007808187750005108042080a30900024c80026b88e80058074ad8000c0803ad5016440800c,
  0x76d040036080040735a588804208000f111bee480300800d010078fc802a0915f0000e05a1fc00367ea3e8009c26f9b0001c080b6b100553880140803b1100043080480800985004280801008031190010e080fe2b7eac0498063a9c02a6080427302dff8811e080091d2aaa7c807205dc1800320805a9d00179c8022080004363eb20801e080074f05c49c800c080d9430081b48026ca9a8000480932bed000010801e02639c004002db940024dcc8e40078081c94f0015fc802608003a1262b708016214ac400ec086d4d700017c806601d020004e70cdbc000408008ef004f2c804208000a708001f71522c9000c0807c490109e0800c02fd4800060834bfd00012c800e0695e0001c01b3480042237aec00d809f1c4100000c810808044ad0214d484be08001990254d881b6027a9c013e0827f95000680801610f284008a0800a8100ffc0801e0352ec0042,
  0x807e2f0068ec81a8087bdc002604be50000a51e8bc000810f8ec0034080015b0eae64825a548b1000180801dc5001a008052042324002c080220308aff481e405d15c00aa08012bf00ff88817e0ba2340270202314001852feb400020803d0d009da880041d82f0003c080141b000fa8803208006833663c480300804a6b0076dc803c08007737cac3c80640801f010013a4801a020b6000780a3215f0000108084080002f08000710cf05900ee0807a59000f248090085f345000054808c08051a300032c80a6184c3801d0689498049c02a51000303af4d0002608e2140024080a543000674801e0836e650002c0801c080033700e868805c09c65000060bb9f40034089a3b5000024807e080001f08002570ca0210014b82328003408000131cd6d0802c0802c770007d880469fb97c001e0806ee9003210802669755c00ee054b28000c0803db500b7f0804e,
  0x800db7001770809e0698e4001e081a9ed00104880240846b0007244c554008e02fa30002c1ad5180006194aec00220800713003c18804a08013070035bc80460800e270024a88006080012506db6c80ae0b95e000021a9e4c001801be74001c08292b50000e4806e124f28006c0ab680003a03ccfc002001d2cc00666e54000076923b14004e32b6680020080c547000208802a0803ff105194c8034081041b00011481a008001670475f4809604673000d008000b5049a1082de0800eb700201485da104a000012080826100081c80380802113025d5c800608054f70006e08036080796900883c800a022c20000808a8fad000070800a103314009c08005d5005a6c802a081399f0000f0800899af60002408011a1004ef88018082782f0000f8802a084e2c00221715d0012801f7c0000a0800eef675da4802a0800083026ec8c026,
  0x8e0f0001c1231f8009e91b2bc002e0f53a001aa080074f62c334813808001cf4aa06c808c05cb040268080048b4d6334803c080e9d70001d4800c0fe8bc002012685400d803ae4c003c65d034001808009f78861748024080082712f86c805e080062f1840688002080076d00a96480648b4ab4004208008dd32a8e880fe186db4025606efd0005a05d27c007a182408004e06dd7401d8080050b08005270033b5003c01b1ec001e080094901ad48801e0339e40050050df40058b5335c0308a87f4c0004aa27ac000608535d30000488038a397680072124d6c000ad68c3000023f77bc003408018d1003ce4807e02cfb800020800c77005c6c800c0802d9d03069480a03e25b4000808000a7019064802802439c003e21fdd001a20800bb702f10c840808000e91413cc8084080065b0047648042,
  0x133ce4000a08025730063f08038080570701e04080420805d6500073c816202b888024a081d1c500039c80060800a810043f880082d2998001032f9280074080059505dd40805e0801ea1008fc4806008000d3196fa4800c085cb370002dc800208000950d6be880121c8f1400940801c450827948054035784000e0801c9900450880600805abb01e818866608207bb000ee4806c08001392e930c8028443784002a0801c09005790802a081f2c10001bc8030080046904f65c80a248709800069792e400540805189002fdc801e08005d156eba8801e088a50f000054800e0801b3b0012d080180715600064080065b002598802a180bc4018008111e900126c807a08008a5002990812c08117ef0017488102db596c00101647cc001808000952b8f6c802c0801cf903efb4805808002d73607a4802a32fb98000c080008908001151d9e51006808039bb000520804608d3e490000248126051648016a29681c0102,
  0x3b8dc0004186e64000e08000a772039880069482ec000a0228d800aa08001f700a9f4801608028bb004a888372080b64700014480b02f35ac014e0800be17c78f8800c080019908001e7085ce1002c080303b000cb8807e080040f00d1fc801e1464d0024c01c838005a08494c9000044811a0830b1d00007080580ceb2000a273b3cc00080c259400a2045d280004080000b08001191bd801008408002a16fc40880120805567006e94800669bc880038081e7510002a8805ab2f08400168f8f380044481070000a0802f5700747c800e22fac0001008070570010e08198080597501065083f608007f700504c8476080023b00f08880280800305005bc8801a08005570b0cfc80228418f000080800a570016c0802e0803e4100177c804208036bb04ba20801a080018d03244c80220803e63054eb8801408004a300c2c080884af790005c080013d020fd8801c080395b00b7c0803008017ff1072e0800e,
  0x2970d80014769ba000ba04ad04001e077f3001300804135017b50800c1c90c8000ea98f1400d24cd378007c0e19c003c80ffeb0012a0800eed021c0c800c08244d50001a4804a0804b0d0006d0806008cb95f00005081308594d000084f4e00004ed56614012a080a7fb0001b080b008017e1007e10804008007eb00b070806008b3f3b00003080685287a000a22658040072080767300099880540800833002390804013e330008a0806ddb0183e4800228b57801420800469003f54808a08016150281a081fa08a8e0900001c8004080198108b5fc8026da25c800340b3df000f0390f9001be0ba5ec02460802429067b88800a08317e90001a4801213adf00002080aa39000d0c8004080042500980480420812d910003c0820c189c8800400800b47013e78807e064b0c000829263c000a2912280062099e440054,
  0x1486b000b6539e64000cb2826c002408039950030348022072f00009c4848d8000e08099cd0003bc80061ba76000a20808c5d000b1480ba09ed8800040c91e0000c08045050007c8802651efd400121e55780034100000d08000ef88ab510030080035f6715b08008087680004215f49400183605e400cc0800b2d7b23bc80c013c2a401b6091902d0000388010026e98003c08000e308004d50123f100240800151031968801213be7c0044023294003c08047ed02f954802808008a503b7cc807a08011e711090082aa0801fb500072c800e080d50d0002b080400e02b000f008ff9070000308030053f700084080029503c1f882d0080b14d0004088048080636700d1b880240708f000081619c000f00801727006ca08028410130000e08044db000914804c080b893006c3c81880802f11000cbc802a587e7800a00d51c80008080023b0198988070,
  0x78978006c08178a30000f08078080794b001c208044052ef800480800277072da8805e080061f080dfc8012d4d0180042c2661c001808033f100219c80780364440044023a8c002203e53800240800b1103a4d080621ac054001602fd00003c0c82f800120454a400d27950c00038080025f08005570164b1022c0696180050175c7800b408003350823708174072b68000a0802b4b00ebec802a3b27a000726ffbdc00c0080c3b50092f4815e3b4e8000f408019b1059868800e0301cc01240810ca900102c80728c81700018056ca0003c062238002c080032915be308060a877f0007e0800ffb10ab2480945789dc029a0c12a8002495db1000060236f4004a080840500eb90801e17f27c001e054118001208533ad00005c80a854c20c0022080003b05d960815e10bcd4042a,
  0x80022d08002dd010b610104049d080114080b7cb00595084de08018b30017ac806808000e31c5c74803c02df5c006a46bd38017008004077295d880a604298400e40801e2f0407ac80960375a8000c08010870239a0804a0db89c001618e520000208099fb0081648012080013d08001e7036719008404f130006408172810000d8807808008f50069d8801463a130008ec9a83c00140803c430059a480240800305006f04800c080e5cf00014c80d01e18240048497dcc001e3b73c0001a080392501383482ca25dcc805d00e3dc8000408029690019b08014080068314f498800402c160001e08016eb001d94802c0a1cec007eb33b90002a0517ac000467040400540801b4100bd3c803c080006508004bd023a9d001e045408001e0dcd7c00240801337003edc800808bcb3100004c801608b3b9f0000a880140801d3500101080d808001df0800427008fc1004e08088d300194c805e,
  0x8002a100b1a0801008000f1080026b055141002601e2fc003c0887bc00480804973000c4480360802c69028480803a08084af00156c803208005b39301d880120931d8f000014801606cc480048b00b98000e0813b2500028c8054080134900113c803a12057000a407ad88001008003051958e880480645d80050799ad8002e08063c50015fc801a0899aa90000f8838e08002390800503007825009e3721f0017808001613af86083b6ab93f4002a08002930109a0802808001a300d110802a04eedc002a080065b003ac8802402382000a24adc3c000808016552e5f2c8066080030500f200804899b63000106d2090003e4a39bc0024027dfc0036080eb810002e08028190350009eb89e9400300448c4002e61ee88004208069a300576c805c080003b054f34801c080007f0cc90c800e08859800100800df300430880180800a99012708801e27f00c00ae,
  0x2e54c00180800283016e4c808208000e505797880020800a97001b9480a00b3b1400480800d0308769c801a8ae810000c045f88002a0a25a400240817bbd001e1c801801c7fc0042080121d083a28831008008710070c8800808005f3d68058805a08004cda5e524806c080068500296c80185690e4000c0803ae5016f9c80902fba540016028a2800360803ee7001bcc801e0d0f5000126300e40032080071300ef48819208056d50012a482f20806f9d002fa081140800935002e9880e6080e4190003ec80060800d81001d6080120815c190005bc8010080309100213c80960f3e1000120800f4700aa948014086d28300002c800608034d3001808800a080042725f1f4802c08004691ae34c80881d445c0020080ad53003dcc800a080279d02bf9880f2a660b400ac081c17b0001748312080075702a46884aa0801e1314cb4480c8080419301fcb4800425212c00865a6e300030080c6970012708018,
  0x422a4800c8080033d01f4c88070110808000c0802861040200801e0b5ddc00380c9eb401420f27f001dc08025e1007ac880960802ea5001eec80240800d0f036a1c8076c78e880044556c70004608008e1109104800e0804a0f000658800408007130865808018080009708002f5020bb10056080048101344480be08026c903538880663ba894000c08072d700b36481f2033720026c07be08013008004bd347a48801808000ad08004c701cb49001e2a159c00cc08051d301025480120800fad00870080081a5b10000611e85c001e08087cb0053d880301b201800660803cdd02681c823e329d00011008026b3049de080121447dc001008ed1c00601cda54003e0801bd7023da08024047be80078046828007008014990227b881ecb4e310035a78b0f40102080072706e0888018080cfd1005da880140800c773b716080060806c8300c37c80060806727000298801e,
  0xa4917b000008804218e30c0010107214002c055e7c0028ddf3dc0018720a44000c034a94008a08006655ab8808020c5a94001060805bf3015c3c802a0804b6500042080120bf5bc0042188c580048081061f00115880904495c800b04980680064cd7b200062080108502b1b4800407f794001a08001c10800377036be1008208001011f69ec806001ccbc00c208003730095688162080050b00b26c8184080051507d67c80b403ff840228029f3402a00ffda400680818e1d000304800609f89f1000008802808156bf002808800e247c4c000c080a379009a24802215339000aa0820cb7000cec802e0800035080042d07bc0100180800199240030809e0804d0f002884800a0a5480007e01adcc008c082042900014c802808026f500ce1c8032248ae8034e09bfec01c861cdbc0040081d50f0015248018bc6904000c080078b01fe3c801e,
  0x806fd3002dd4807208002ef01de2880460db6240024080006703d40480500800e8f00181c803608007610307588072080136700f0ec806a08003b30198308006080728f0009fc8182608ec000f008030a900082081e40983bc300001882f4060090005a0875dc01740800a67151c4481a008001e703383c80281cc314008c0800d812c8dfc8060660524001c20f13c00200804e3500473c80120800071092390800a1fb72c001a4515e80010080001f080010d10582900087d7128002a0800503311da481860803eb90010a8802e10af7c0012080bd190029e88020089288000a03a05c003260dd800034022f68002a9d9a64003c754b0c017008043e1000acc80f0080c8e300027481140b928400185450b403cc038aec027c503e1c004002ea94003008007bb0177fc8062056900000ac574d4003008002c50f6c24802c080038f0046fc8006,
  0x801763000db880de1b76c406d008005d536d3d480500824c590000c4800408000473fabfc800c01c68c005008004495d9e6c8004082af010007ec802408049d302aa8c8030080090501e42c806208003a10216388034066ae0000216a0d400720815a99002c0880180804a23010f8880300805f33004e98801629b2b4001e08003a9014040803008008710295e0801854f0f00024080035533ff18802c08615770001d080048ad218001e0bda8c002a09670800c20807eb90002fc8060080041bbb781c8028157aac000853c55400fa089186500012080020526fc000c08232010005fc801e0800071080014b0610d9005a295ba400760803d43020418814a02b9bc01fe0803f79001428837e023ea4008a080002b0c3468817c080883d0004908046465b640044869e6c006c1f66b4000ac8b1700042080f6dd00014480080b32ac0078171dac0076a8a7a0004a,
  0x8be5f700002c805803a0a4012e080097700a36083a6080341900573c82fa89fee000480800ed5105ed080140829503000058802a11bdfc0006082fd3500093880360806511001a0c803c1af5e4003c2adccc01c6080e1fd001020800e081258d002fd4802a6353900010157890003007d8b00024031458000e4cdc9c0036021820001c3d3c6800480801d99015078801a244e14001808c2e3700005c811808025d900cb64803c0809947005bd480320800191483c88820e2d9c84010e0801a1712beb083061249d4010424409400060800a8109fbb0800408b38f1000048807a08012c111c1a480060886a3b000028801e121bdc003425c1f4003e08042dd003a588112080cd31000324800642cdc80036080048101785c80c8082a8db00005c800a4f06380006bc7e940030025b3c006e03332001ba080b0cb00014480507e0b0c008a,
  0x800067080017539e89500a8028fb4001c080076101b414807a08045af0017488046097a04000e14ae80007e30677c002210bb4000447e99c8008e2c544c000e086138b000080800c080971500057880340806be1002100801e027e04003208ffabd000020802e01bbdc006608000111c08188044080330700cd10800c08006bb0276c880049ddfd0001a08069df01e9c480ee080008901c080801a465124003a0566e8007808015910193f880f208bbe5b00007480880ab1bc018608010c93a9f0886ae0804e400262e2ec00036088eaed0000c4800c24cd6c0004252ce40096627588005c0804a570003708012082d6d70005d4804204e988000621a034002a0801391038918802408001bb106e80800408c68c30000188032045b6c0016031bd80032087adf7000094805808060850075fc801202ffd000180800c11080280801e085c84500006c808c,
  0x1f23800ca0800db70a9ca480140bf66c0058188de40074080240b0cdd1480a608332870000788036080743f01bb4c802c862c1c00104596fc000803e74400105b5fb4009008003a104e24c808a08006ad008520800202863c001615b610000e0314e4004c08003731655f4801401f18401c20800515008d1084b608001af598ea48052829980008032ca8000120e420c001e79322000acbfcb380008080c8390003c880060a8d6c00760803161004bc08060080008b039c0080f00801e0719d3a0800c0811767000348807a080032b027904803a23e56000860206a40036a47968000a44da8c000c0f6dec00660813f27000750801208003f508a624801809c397900000c80900801b23000a74811c03f26c000a0800dff001c508104080094f00941881ae08000f108001852a2ebd00f6080d45f0082e0848802ce3000180806faf0011e0801e,
  0x8032b7009da8811250eb2401a4022a04012c03d47c00240801c8d0cfb34810e08001d301752081da0800e1d01842c801e080041b00c4b0801a01b4f40036031210002405b838000c89771000d808090df004900805e0858eef00009c8222080001308000432f8801007a080046919904c8052080025f33c2588020565708003612362c000c08154d50002bc808404318c003c080089f0c323c80240800c9500598c8042080019900c7b8823a149044009a0800233ac09b0803c082a2590000a8800e023b0c000a080004f3742088056086f067000044801e61dde000288dc8d00024284b3801340800d697f06a080240800c9d016d18800c2e6940002808010af329f108008080166d016fa0805a1aa974002e0a8bd000180c7320001e606d5c001408c7a3f000034809a08003f5465738805a035db4064a8f1bc000240306f8005a08057d10013dc801e,
  0x803469023c0480ce080037101c84080d22ebd6401200808d5b01307c80061435f0004608012470b256c80380919a4d000014803608e7bdd000038804c08001a5009330806e08002390b4ab48040080144500516c801e080139d0026b8801808018d1004e78803c080d8bf0009308084611598002a01bb1c005c08000493f04b48450020524025808789fd000044806a081d92300013880540850abf000030801e08005270036b48006079638003008012b9105948801ea815e4000c0802fd10008f4801808001d314ada4803e08032ed001b0880300800d79001268821602507c003008280f900006480340842ff700041480421fce90003c87d3c800240800443003d5080180800bb9001bc0801a04eb14000608079c9008200800a08017cb01e38480140800d4f0062d4801e297b38007c08002ef0079b08072035c04000c03b574000c08014590020348026080046300d1b0805208035bd0065c4800c080364d0007148056,
  0x8008ef4eda1c80361af958001e13a8ec005c08023d50f125c800a2b51b0003c080033502ccb880f8814628006acdd1cc002c0801183016a2c80060804de10002f080f008059b101c8108018db6ee00064080094f1c123880860807a69000344834808016d301243c82260801edd0229b080380811173000d00803c5c7988001608002e304257c808a0818c6b001098800c1dec5000960fa2e4003c02c5ec0018,
]

theorem S0 : RSFrame.seg 52999622000000 52999622997670 0x410400000110510514000514514004514514514410114514410515515515554515145504514554514554515545554514515514454514541554515554154504555514554554555515555455514515514515515555555555555555555555555555545555555555555555514555555155554555555555555555554555555555555555505155455555555555555555555555555555555555555555555555554555545555555555155555155555555555555555555555555555555555555555555555555554555555555555555515555515555155555555555555555155555555555555555545555555554555555515555555555555555555545555555155551555555555555555554515555545555555555555555555555555555555555555555555554555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999621991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52999622000000 52999623000000 52999622997670 0x410400000110510514000514514004514514514410114514410515515515554515145504514554514554515545554514515514454514541554515554154504555514554554555515555455514515514515515555555555555555555555555555545555555555555555514555555155554555555555555555554555555555555555505155455555555555555555555555555555555555555555555555554555545555555555155555155555555555555555555555555555555555555555555555555554555555555555555515555515555155555555555555555155555555555555555545555555554555555515555555555555555555545555555155551555555555555555554515555545555555555555555555555555555555555555555555554555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999622 * 1000000 ≤ n → n < 52999623 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999622000000 52999621991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999622 <= b) (hhi : b < 52999623) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999622 52999623 RSData.cov b hb hlo hhi
