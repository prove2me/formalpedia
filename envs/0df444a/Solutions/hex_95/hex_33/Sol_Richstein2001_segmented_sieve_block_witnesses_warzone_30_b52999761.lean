-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999761
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:50:56.72374+00:00
-- url     : https://prove2.me/submissions/b4e48d09-fd7a-4f85-a7d7-b3ba1fa303ad

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999761. Every even n in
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
  0x3fdc80030155a780008081635b00011880120899da500007c802a080312d001e50802a0869b1b00005c814814ac6c0062047ac8000608693e500003480124e6b180046080109308ef2c802a08079d5006a0880240800071a47f90803608af1d700006c801407f3340030044234003a080026900994880620b3974007c08021e90bbb6c804808001df0800265012c9d02a661a61000d811e1a0052e05928c00080d2fa400461218780014314300000c051a880010080f107000bb8805c09b11000060808483000ae480160800b6504c7e8802c34f8800012083917b0006dc803c269cd40048080f60b0002d4801e08023c503f5788012075974003a08000610800209036d81000c0e77f800ce08b637100001c80480918340016084217f0002708038080186700c1a0805ea587e40024080021d0840248002080d04f002a08801c080006b0290a080600310e01614,
  0xbe0dc00180a68bc0004084738900011480de2913f0000c080095901b228801206d95c004e0b3478005608016bd271e6480e4080675b0004ac80a808007130043948228082ad850000bc81320807ea70008e080340802cdb0041288078080012508005ad011d79003c0801a4d00d110802a794844004e08000670d6ce0801e08036d102af6c800c08015bb0033fc803c2e014c00ce0803a510016e8807c7364400188080007f02707081f8080065b0307c080a208005b33c34e4805e080b8cd002f4080380a36100054b46c68007608001cf016fa4801a080883700024880a699a4f4026a08006f701d2c8800608002f500fe7c801e0805cf9025fe0802408292550003d8802608001df496c64806008b5cfd00001c80360677e0001c08003772566388002080142f05b0fc8034b5a484006c085fd4700023481221173e0013c0801e1304a3b885420add74003c2f8ed4001808003c705741c80a608002a10637b0803c,
  0x800529049068803603cf6c007e080046900bc1080320d5bb4006a080243d06a398840a080026b0b37ac800a0814b85003450801408051e3018cf8803c84a09002f87a7ea00098080010d028910c0b408723d70001b880460fc33c00780800251013d94803e08e2a4b000010808a08089f50002bc80660808baf000c70806401d208004e084c8e30001a4802c080d2fb000584802808217ab0000fc8012081d27b0006c0800801f63000163b4dd40042080092503b280801e0802a4f00663c80560800b1500587880060800d03800444804808003a1008404805a175018037267eb6c015c0802d710727fc82a6080094f016ee0804608027d101809c801208002cf04eff0809c0578b800a80800f0d002cb8800c1d4a5000500ae530000408004ff1fce188036080018500fffc80240800871113304803c08003e501c95c8024288b34008c084456f0003f4801c08c21c7000024801a08013d50022708064547c680002,
  0x82140f000684801208010c1554cb88014083ddef00005080040801cc90037688056080010d01778c801608003a1086f708008080009d4ddc80c0b8c60b70004a08a87400468c58f00020b2183000465fbf2c003c08123eb00468c817033d0540034080052f02fae48224085247500014c815008080e70043fc801c0333e400122077e000440801aad00431880420801a7d1afc3c805e57aa2800245ca090009c0800287bc00e8805c15746004421185fc00b60800641d1e6f08028551be00012081363f0000fc80500325840012080028300d0e881082b64d801cc52cd7000060807b17009e3480440801c3300437c802808020650bd57c818c0804d8d015e4c80c84d4514000a080329f0358508012508eb400620c6b38003c08000c508000fb03f431000a080fac005007c8bc0016057bd0002008030a300173080180f0b00000a080042700f024805a,
  0x8012df001cac80040801b230f939c800e091d59f0000208028080d9f7003db0802a080064703bc7c802a0807a570001f8803808013f30267588022080c8110004a480600800281008ff48018080344500aee480924abde0007c0e70d80062a01b6c0028080112d046bcc80080800aa90048ec8018085dd0300005c80661ec60800240803d7902cec0803013492001180800b030077d0810e9560040194081e22900031482080801fb50367d482ea025e5800ae372fd4001608001b7009c00808a08000ef08005930178ed000819c42c003a08000f10ebb48800e0317bc00100840c750004448020174fbc001e02b9300022080116909c8f4805a08000530800083049a29000608003051a8f74800826e30c005408002a100c58c806a0800191c8f5e080540e5968017c080177b052e80804206473c0216376b70010008002b3061410826c080468b003158813c0803e0f000a80824e02754400642ba5140030,
  0x168bf4000835d994002e027690012608476dd00009c80cede2738004c2ce6b000202b9e10001c080e35f0019c8804a081d801000d9c8006080034705fca8800c027200001c5839c800120820d2b0002f4800e01be7800460c5f64001408004fd08dcec80760405d8025a0cadfc051a136b0000426ec76c001a612f38000a0802f27014154806208063670002f0805208000c7080010d481c8d00024fc6880030056ab8004008006fd4759f880240800329035520802a0800f5b00174c807a249f3800dc108ea0009e0800ae70192f480d80855e35000184802a0808b0d0003208004043b18003608000670b0124801a6d6408004616698c001e0800151088dd0802602f1ec079208001b150348080d0080b03f00bee0800c08096a7002b98802a02c304004e080170900c288801e08005bf41ba04801e841f20004808000c508000c7b903110026,
  0x801d0900b074800a08006ad0cd4408060080067f18c900801e0800859001d4c800e0800d0f0019e8805a0bd7e1b000004800a11322000260800445037234804808058b50007cc8012080139f378220801e08065c0046de0d9802540803e2f000830800c08634370000c8808e0840cd300015c801a0800dfd6d63a881300429d800240278a000200800209034120801c0800acf0e3d488038084ef9100005880360a44dc006617a5c000821c5e94002008008210025f4803008011f50a1374800c0801d7d11288c810c08001f3059b14808c0800b1b07d26c804608007090ad59880cc061b30009c080cce900160881a623e964001e04a270003408019510085688074080010108ab60841e0831d4500011481d6080010d054ae8802402e450001608013f90019bc802a8c8170006e0f99f400405917d400060804997002ec880149fbfe0004c142f080050089fd570000288004bef7a00042,
  0x80162515bc1081e00800101b1111080e00808a79000f70804e04db54005a08002ef012220803a0803aa9018bdc803201a608002808006f7040f38800202f69c004e0804c4b0347d8800c0819a4d002180801008171430029a0803e25da64001e16ded8001834eaa800e20801e0b00a3d48162091cacb000030801e08021850d0e5480540cd68c017c08732a900010c80ae080e1e50001a88172c8b23c01a0047014002a026d40000c0805ba300140880700800b29001578801261c02c00c80e7a0c0006031b08002e84fcb4000e0814fe70035f080d208003fd00de6480180998b40076080107303651080141a718800700983e0f000018806608000470fda9480b447387400540789e4017408003d1007fbc82d8bb937c006a21e100002608037d50012bc804843b7ac00301cc78400460805cc3011208805c026680004602af540410,
  0x54014003c0d1b9400100c7b0c000608001f70197d080180802c7702a7e0805608345eb000334807005fd6c004e0800f59183be880c6080247900075c801e0af4d0006008004551a7b708062082687500028c818c08013bb114a1c80ba25646003e8c4eab000062e494c000c5a215400800800035043f1c803a0818e210022f88092080c6dd00025c807c0298d400020802b1301529880b808022f7060c18803601bffc016402635c0072080026508002dd0114d10004041f8800080ae5d800220802f4b0005f48012143490008c081dd770005088012cfa454008e7207c8006008003c7011718802a9ee83c001e1d33280020080510d000c98801c01ea50002a043c5c002a080085f03b47883e62af4e401ae03b820006207e824002a08006bb0e043880061e98a4000403854400262167b80064083f68b0001e08078,
  0x8003df021e8081ce0800dfd0146b4813e0800d7900f4888034080080502cd00808a08000e90a7b5c800204e6c8004e08012c1033b6c8028080ebdf000654809001b69c0036080078d7dc4f0801a605f5c005a15a86800220320c400920801c33019ba084ae0800517019be4806c08000b3080011502ee3d006c16b984003209ccb67000010806a2c0604002c088239700002c807c0cdd04019215e3b8003c5bb390002c08053ef0030388034080002f06a590809e1d8754004c080025711d0e48006080f8a10000f080323445f400b4ac5cec0064080047f08005fb0043bd004e1db860002008838af0000a080a2081be8f00050c800a917448001a751c0c01620971f002100800d2d003a708258052e40024669d3ac0084052604001c0800eed013b0c8066113bf8001e0805855004ddc808a487cc80012080092521d11c80680848be1000044800a0800355004ef0800e,
  0x22204020220bc3800080241480034080556f002e5080320803b230178fc8006080017f153a608078088a67f000050800a1def5c00260817245000470808e1e9dbc00ae080164f081ca88270117f48005c3f41c0007c0802c4100997880320520cc041425937c000402eddc002450b44c002a08097c3000258802608001cd06e33c807008005651b3474800e9ca07000040800355a9b58880e00801f5116d878800c086b30003608c682300001c80180804aed0013348066049ec800060800517026264804eb8fa2000040800d0114fe68806c08002c583a90080180802f750013508012083ffdf00024c8006c934e000327ea03c006408000c136732c801802121c00206c6784005e08001eb009d6883120cf84c022e08005951ab06880021a88f4001e08199cf0019d88064080007f0f81c0806e0291d400a6080004950d6d8800267490c008a,
  0x461d90014a080276b00bfc4803e2a6be0025204428400780a0c24004003f54c005c0ef5fc002208020ed022ef08074031c88005a08279dd00040480ba0801a2300e240807808000c1017ed082ca161e3c010e0673600010080001f080009d2a7b010036040b5400503086b400282b7934007208001e71b75c0801a080630d015ecc80040830d5700014480541ce5ac002408144e9000114801e06cfd8002458b69000902032b0006608000a708001010735b5006c080049d008ba480064df4c00026021f64004601c3c8039e08009c70063dc80960800b472dbb0080482ef3100004174b28001e0803605001df4801a08104530005c8808e0317ac0030080055d003084819a083a21700011880de02459c00580801b91000d5c803c08014bd0013ec805404ae8c006c07ae5c004e08003470e75b88086080091d025c64806a15e208006e,
  0x800df3020fb880066f5f640048082d52900030c801801db7400060800061080043f04eb1140a8860040001a08000df08003a1065a45004202492800340800fb304f7a0807e0801afb17da8c802c0574240028080080f003bf4803e080130d1a9f80801c0803551025278806c080ffd90000f0803001b75000060800fa3003fe4800810814c001e080064d00257880700b07a800324779ac040c080004907047c85d0586a1c001a080031302e5288058cf6858000808002f5080035f009179000a16470c001208005cb0146d0802cbd0f0800600800641008a08802e0800b4754a44c8008080051b015b2c804608238c1000180804e0bd72c0050092d16f0000148018061604001c081babd0012cc80082f5f940036a402a0001808000df0116b080480802f4b007760800a08004eb1fb24c80029a4a280010c55bd800b60592040066c2def0000a08001f34bc7a48080081c040016,
  0x804193002a78802c0800ceb0020f0800c025dc8005e080b2a9001d04801e0800e27010bc0805a08036350603b48006080003d06e28080025d129400600739fc0160080013d58686c81b00b74ec0012ab9d9800960803f3d0304448030080429d018d74800208626050000c8804e08017cb0b869c815a08000e902a4f882ea0802821008944808408003ad018f2c8118081e4d90001748014080035501321c80847794d400181519b400540801b830f3f7c804c0800827151c14807e052b90001408002ab0618f88040053508005a01df04000e08038ff007bf8805a0baaeff000004801eaeaa68000c699910005a080745d00137c818a080048100b4a8803c03c1500066080a001000294807808000e33684cc8036080df13005838801e080051516d82c806e4ccc3004e6550dbc03180802333000a64800c2ae26c0012080038b0bc6d8801e08568af0000dc805e1d4e4000420807441002544802a,
  0x800abd00c0588022081649b0001d4804e4da97800062484b4001e0f4c50006602bd0400e6080708d00a438804e08006fd0f2aa4807e100006da569e081724741ec02184480f400d65e7520018e08003b943106c82926901e0002a4c646400240809cc10012548006094793d000018808c9c8e6000600800fef018e20802a15dfe4000c080854b00f6948010080051704fe0c8048080228712935480600800b9900ed3c801a048dd0001c08080cb000d38801403f530000c0800905001b6881660782f4001e08000ef08001f313a071002006ab70002e7263fc006664d11800e4080c64f002760824e08001f30156bc801c025a7c001a08040a9001a08801002e338000e0807f1300023c8082080034700826880260801297002efc8034080d60f00228c80920802acd0017c0800a037794048861d3fc01d40274f4009608001a5046508800650b31c000a,
  0x3fb60000c08014e30035a880248717000016466644012637fe7801280801e2b02f0a881c2083848b00010480d008306c10001d4821e0800aed3b69d880fa08001850aedbc82160816a9f00013880c603705c00500c07e570000048024a5295c0072080421f023ba0800abcf0f40032080c02f008938800601b34c001688ce3000481a3520007408006f1117ea880d60a8fe6d00000c8030080010d0203dc80020817087000188800a0a5f2400840808c270001ec809608041f300c6608032800e3c007808001df49e05c80e4603cdc00a008000d30800133021e7d05b208005ad1478a0800201b5d400300808b2100251c8034539d2400561bd4a80034080001308002590f12c100120a2e34005608044bd001d9080300855525000130801c0800101010c98802a0800a6f00ce34803c08039ef01884c80c60800d8707b480802608001bb045bbc806408005d50fbdcc800c6c609c005a08000530800065041be14014,
  0x8226df0008bc80be0800047042528824e170d640352080013300fd6880d2b7dbcc00560800a67003c98803408000d308001392529c1002a099d92300000c809e080187f18dfd080220804b1f0249e480140390740006080050916929880460d9cec000808063eb00808c80240809bf90003bc802e080021d08003ad008ef900540800cb30024f080562b84dc001e0800a81001b58800a08a3c8100003c80720800d01001530801408334d300005880060802b8d091564809a0805f7b0004f8800e08020c50466dc80f00476b40196080027701ec608030080364f001b00803235e8ac000c0d5a9400405a840c00320800a9972b7208024215c98004e09562c06e20800b1b8c81e8802408000ef010b30800c08006410031688006080164f01052480ba080035b013ba8803c084bb5f00006080180800dd504a910801e0801feb0165cc801a08002952bea00803601b55c001e0286d8000c080260b00ab40803a33729c003c5866a4007a,
  0x802c2f0aff4483a8b0c574006c0800bcf001f448314080089b004394804801c58c000c0a0a5c00360fdd500070080003b08002692dc211003e0811ccf00348481c829d29c0018bb8544002a730180001c6390d8005a0801e3d15b67c8038162a3c002806da7c002a0812599003480801e080139f01ae8c80c61473a8000e0800cb30028c4800635981000ac0800493665238816a967e8c0214a0be04001208001d3068688800208000b306f1fc80a6080116304558880fc1740f00116031a9c0096080064705efd880be08000ad03f9e4821209b8e8000a080303b000f3c8012080052f00312080420809f91000414800608000e5027510805a080312100a71c804e080138b0015c0805c1b780800040800d0f006300804460927800060801613002b1c802e0816999001410803208ad7310000bc801e11ce300030890ef000ee080f425000bf4818e0801aa7006c888072,
  0x938b98001a0b43a40028299b44002608153d1000728800a0802bfd07233c80ba0800d8d0094b08248080015d06fa008300080011b0800463010401009608013673076f4802a080aaab005080802e081742300033c800602a708003208060bb00028c801008018770031ec800e161158002212f1a40078080029508002cf00ed55000604fe18000608c24400080d8df40064080007f06260480604a7f0c001208066f50021f08042080b6ef00045c800c08001190466a481f80a3c2c017c08022e5000b8c81fe08000bf0800329046a31026822cc2000a22aecc4016e0800449022200800608006651981a4800e08018c706f578803489373000a405ce28001e27f5140054398ffc000a080013700fe708006a657ec004407d1ac00060800f6b1afb90803c1e4438002e048c84005608006494b05f080a80865abb000040800ac289bc00980800283005a6480400805db901d3ac8054,
  0x3046800c203afdc0060183344001208005e70069e080ac08069e30052c88120080015d00e8c8803c10be7000080898000012096bd40018081eea70010b4802e080001f0f6570801a0811953002804803c080d40500070480e208000591ef1e0818608000b502646c81ec02616c023a0800035080010d04aef900b401bea000840805777005e0880260805bf1027f14805a082245d00014880060800335c7dd5c802a063b78001e08023450915dc801c08010a515ba0c8002080003b05bcc0c0481553f000240800d3d00900880240800e17004ae080540848b710000b8805408031db089a5080a6080004708000ad84e035000e4f6298001603c00c00d808059f50009248206080025f00bf80820e08001cd1df46c80ba9721b0000208082fd0011a480e80508bc0032027d48000608023a702114c80162b4880008a0800d85339654806e08002e300e510811a81948402a60f7670007008000b33046b08024,
  0x8001855067488002c875b400522ba940000608001b751a02c801208017e900add0800608021f102c0dc80441dbc6400460803865001b90801a08073df000bbc800616d770001e6f648400940800db700786c805a5dc288023a0800209061aac827202b0400126080649300064481aa0802bf30c902080720dac2c013815100c01020b58e800100289f8001a195cec0054080877f00064c800a711b58003c0800059080015b0f5f4140780802d61061050804808012710380408014080008b08000c7b0a7e900540eac10000a0826a850000fc800608054eb0123908012080539f000ef48096080c499000180802a08005db0be104802608006a3007e2080e80800de561c47082dc086ee670000a8818608042d3048edc8012080075501060880360818c4006006093c001e08001af0120c0804a0801115003e1480243a4b0c0012d30ac000160834ac90003fc8096082f20700016880bc08003d104b67081b4,
  0x8030d70007a88076080047f03dd7c80ea0800e570235688066085253d0002c480140805b4b00034c803a0800d2b007f50807a08096fb0001fc802442bef4003a08d3c000a408023630113188010019f38085e040f740032080130d073f78803608083e9000f2c8054080045d82d10480341bd08c004408029e90017ec800a0800fb5002220801e1363ec00183d422c002a0602a00012b76e64002007b1ac002268a5b8006e022184001e089b60007809dc8df000010800c0811c0f00435880220cc21c001804da0c000e1f4d38006c080a4d5000190803c0800199447e388040080042586b3f88006080096b002a6c803c03d6440054092e7400060800e6b00ca8080183ea930001208002f900ccb481ce05c6d000b00365b00118080016f50be00812608020fb007aac83da08073f3017c0080720386cc00101be1e4011c93feb4002e,
  0x8009fdcf75f0806e064f0400a60800355018a38802a4d6cac00aa0801733009b2081b00815b77000680808803a890009e0841a0b0002d48016080052701c638804a0801297164174814ea30de800c20804937000f44802e080019100d2a88132300000363f8f4804a051800003c4a1b7800f608003b302665c81180848a6d00024c800e08382ab000070808808036e901074080080826b2b0000b0801e058f7c004c03a374004a46d2b800e263cbc4006e08001cf010988801604b384003c080f5f90001a4808a080906d00d23080727f95e400440224fc004e089c6b30000b882500800d69003a9882060b14ac0322080008b080017b1b56e9002a02799c003c1102140096080080f0cac80801a080a0e500022c800c08043b500f3d4801808005bf0b164c800a0801ec104f6b08036039c540056080033d010c88801e2b8224001e08738c7000160800408001a30a0f98800608052970045cc801a,
  0x8005cb56a278802408001d359a2c08052080003b75b28c802a1dfa4800da022984001e1c5688006613fb440048080044f006994802408004630a684c803a08001ebc5b740802c34a248001c08018f5003930801e024414005cbbb79c004615d6b0005a0803e57016ca4810224ae78014a08002570f7134824c12e34c00421a04480038080009708000a30bf109000408000d30283508008080006d031ac0802e0801625004bfc81ce410e3802a8053408009a08b7c0b000084803208003713f2da0800a08003c72cc27480a40804b310003948004080005320a26480140800ed102c9148024080021d01b484811a08000ad04b7a881860800ac10024a480300800a9f0111dc802409ac24004c08012d100d854821204d4b80022417d4400682b0ec400040805ca702dd7480420819ecd0001988072080009701f68c8078802fbc0002081533b0034f0801830cec000226348840066,
  0x80001114520080680805135039eb080240800abd00cde88006080b82b0001cc803408004a90800745004e55008408001bb147f3c804a0296680048bb46a8024c02281001c8080169f00116080580803afd00b2b0800c080b8550001f8804208001a37fe0548072053a30007e081a42b001e3c80203d981c03fc0801357017d6480fc08012231d5d74800a080729b0014d08006688fbc0054029ab4001802d5ac002a080027706aab880085abee8002a203d340034080010f0275f4803c02787c00060275b8002408016cf0034e08018310e300078080009503aa40802a0817a1f00012c80a80a28f400325442f800de080715d007904804008009eb002ab4807e080028100d9808054080aed100301880c60962431000024818e08008dd00613081cc08069bb00f438814008001a39399c883364d271400100801fe108f9f4802008b2fdb0000148066381c800012080463d04647480040803565001ddc8026,
  0x2334a8000208030550165ac8006080a0010091b88066080258d000f6480120807ef70002c880184aae08001c08002bd013dd0800c0800269018e5880260800da30091dc800a0d4b9800662af30c0006080730d019d408032080014b05994480400800a6701d004800640deb0002a0300fc00080814e2d0031b4806a0800c0b08adc880b4516c30014a0806f9b0125c4806e25324000101e79e0002a2208540014d670b400240801bd900efbc80604be80400f640f97000400808f530001b0868a1d484c002a0802653000d98808a09103db000024800608d87d5000018801a080564b0047a4800acc7c200008092f3730000108018080322900d820803008000a308004cd01e8c100160a121400120c2f1000442dea08001801b57800300801b41041de880180c37780088c244f8002c04a2c000280800821003270801243d4b40002432b080064,
  0x8012290073b0800c0800e59001d88803c08007e1003fc0801408019810113788054080042d003770803a087c37f00011481861ebbb003f00800295032190843a080221b02e7a48006080177b0eae30802a81c55400040801813044364801e153648003c080092300678080720803be1005184800e0d6480002a09082c000608006fd0b1ee0800408001010201d8802c0803cdf008e40802a180000bcf1fac808a080078b03fce8804601fc44006e0847f930002f0800608159070000ac80400800eb7008d8480a208033250014a0801808027b3003b70802c195fb80024080016f7d003080640800a21001c38806808cb24f00005880180801d9f0d424880fa0800925540ad4802629d4480112080bee7003864800e0800e956c3cf881bc0800e7100689086c08a6650001c01e9a8002408001616444908012076dac00068f8da0000208048f70018748046024450004a055f0c00040801499134e1480784b53940066,
  0x8004cf06df5080560800fb50049b4802e080108512b8388018080ae8b004758806601d4fc006e080030104cf90804608009f7173e8c80540801ee3001b3c80f00807f7900072c82b8080003d08001670e363501205f32440078080026b0853d4826405fba40020080134300613c80340802fdd0014f4805002aaf400a8681c5c0016beec30000608224a50002948012080042507aca080140b38575000008810609d0440002090f0a5000038804808076730024c88036080016f0325c4807ec70cf00042321eb40018081a251000ae480181c00e400160805aa1002ee080620800aab00188c822c2db5d401640806e77000424813803ffc40226b6b8c0001a01b34400843332cc000a11b2f00008082de000040801d99003a08804410f130004e08030230012dc802a080033b7fefe0801201d4040028081241b00015c8002080012506e6688076049bfc000e080005903de208088,
  0xa266d40006080047f19ee20801e0902cc00d208001cd3b920080122508d4004c08014b10076bc800e865058006003c478003a3aa13c009e02258805f2086bf5900006c803208010c90331f0802e30d92c001a4ce4a000d22a6f1c021a091e83100001880500a4a680010349f38002008982800160800425005844802006b554001c059694000c0328ec0060080010708001bb1865dd0014082136b00044c80121189c0007263f6a4002e080040f14d00080a2086fc550000b4803c0800ddb012f84828a17719001740c108800b20800371009e348176082752f0001e880e434feb0006a065b5c000c082e88f0000b480d4066bec000c080079d00412c809608001af06666880cc4b904000a20800e1d001784800408072ef001d7c8036080618b003df8800e08007f7018e2c8070083249d00090c800e093130002e01f1040012,
  0x80019900b85c80320800edb00c500809408001671c420880140249b00048080127d001f6085da080788500048c8020080268f036ea4802408002f5220c5480180aa00c007e0c6db80300080137b015a288082080038f01bdbc803c0759e4000c080078d01179c80180802ccb0a13648044301d74002409165e500002c803671d6e8004e41f794001608003b3055770801a08027b307265c800a080052f24fbb8802c0801345009fd080340811083003cd88006391fd4003e03aee0001c1059780110080022d080028d02133900b208000d307407c80623feba000247c7ff800dc0800455006960809e082135b0007b48148080766900b70c83f010fe0c01b008344750003fc80a2c44df0006c158538000c0ef220001a03491c0090040e4c0006226cc0000a09aadd900000c8036081f5010005408014080474d000358800c309c80007c08040f900e41880b009f428001e,
  0x8965c002a337ff0000a3757740038080078d0863cc80060800053054e80804c0802d890008e8800e0809b4001008006cd0ef04c802c08000b3080048b05a8a5000a0801b911e9cc080547de758000e0287a4007e339680000608005db00c53c804604bcd80072080148d0035dc807e0800757d680188008091f32f000038808808009c73c7728807a080585b00161c80120800a3d0a6b1080240801a030026f8822c080134904209080127361f4066808046c900d49c8040080a2470029ac803819bb8c00a6080009d0231008008116590003c0800bc32ef7c8806608007c90a3bdc8046084660001e080ad5300036c80240fb43c00140800095080023916358d00461f8fd80054081d6510000c0801a08b7cc0052856428002408045af0037e0803c080b1a90030d88056080269f0d732c80d8080028308004ff013575000c5d40c4000a0dafa000480801f0d004d70802602b594003427f6fc003c,
  0x8016a9000cd88012067adc001a08018f5000980801008086b70004e080320800469206d7480280800f4f11d54c800608016330010e0800822ebf00036193b34006c0d35f400a80dc454004c082a12100069c812001dfac01ac0357dc00d290ef48036008008ef002c18813c080005908001c103813100a8080018d0800283020e21000e1e8d74006c08001eb08001f703c76d001c094404003e0810873001e2880780800dd54537d88030080afd5001af8802e459a74005428ac34005a13bf90007842d2000068088850000c0b71b8001c0806b270002a0808008000a3307fa08036080107b02c0b48064083e2c700006c801e585450001a0800c070012ac80460548d0007a0482d40012bb5418008e0802a8908eadc806c2268840116676e58013608010e7179fac852e026b5002c008006534499b08042082c239000b74801806b85400040802f57000a748008,
  0x88aa9900009c801e274470015237c45c0318080827b014eac805821cef400060804fb701a3a0806008698470000608042080009d097a7c804408005e70133dc801607474800540800ae500ef4080540229f8000c080002b20580080480804fbb00051080080800029080006d9f39e100d0080092b07b9c082303daa200246c7766c00284e30cc003e080008b07c8b8801007b348000e13015c0012201f9800280800503021d6880300802e330014b880201f0fb8000405ba10003056a2100032080025f0a7e2480340801e0701899c803c037a34006801de7c00160368d0001808001a50962a08006080002f76724480782b1c04043208443e300018080080804e2b01de308366bff18c0010226a94005a08003b900c9f08074084d38d00003880042f20e000020b320400ae0802b3d000e8080d20800c11209bfc8046082529b0001b08032048bcc000a,
  0x801763006cf08002844874005e339330003276d63c001c02975400200828199000d64809a08135e50011a0800207727c00040801b590012cc8026523df800282be9d80032080917b00709c801c0835b2500047480c0080635f00246c800208001d3008168800a080a37900b79c803c08005e70425dc801a0802c9f001298807008085a9001ed8800c08005bf12ea60818ec83be4008a080007f03eb7080360827737000d04801e06fda8001c08045f50342f0804e080006d0506f4819a0215c00090080050903a1e083f0080038f05204080f6080c7bd00068c804017ace400600800cf1381f3c8018aa77a400600850c450001ec80020800529019fa0800a16047c0090105d2c00360800685006000809c479ef80054504720000c0245b800026d4c6c0042080121d128f808174080004f0800151086219007201c33c01da04ae00000c08013f9037208800c0276700052,
  0x80143b008d9880163c1fbc001e250e30004e08020ef00ea3c803008174190013ec80806815d4000ca6b97c00040800329058794804414aa24003408000bf08a744805601f018003c0800e09129580808e08058ab000534806c080c24d0004ec8014080364d01183c80be49a95800c80803f41003f9880160800859001d6480240800ab502b6d4805a03d2300078030540018ca15c68020c5ad810002801c8c000b408008ef1c50a8807e92befc00360800aa90230d080380814515001e80803c555428008a13cfc4000608034bb00e078809a080c0ef0029c480aa057d6000880800355134910801a0746fc00ae080016108001c90115c10154582a98007a080004f0e0fec807c08016d30596c480780800161015c3c802408026ad07038c805a04efc00032a0012c0030080121f45bedc807e069880001e6ba1dc007e08000652054688028080848b0025088684,
  0x80247f09a678800c01b500002408039fb00120880840800407009f1080547d6698000609201e5000014803a080249b0fdc08807808222e9000138801a446ce4001808003fd29db5c800c767e4c000c1b5d44004c0fcffc008c4cc7a40016080072700e17881f208078ad00444c80de02c53800080218a8007e080176302906c812c0800bf500208c82b607d1d800fc08075250003c08018080326b005310801a080028100ae4c801e183b20000c0ab303d0000088024080392f025cc080900802849001060809608154d300037481f20801f9700389080166b172c005a40971000620803c6b03a2dc8090138fec011e472e30000e238a9c00040803d3301e0848054040794000802236c001208000c508007eb013a5100e8346d40000c080024b82cae8808408004e125cc20803c8b270800247eafe000c20812fb300019482d0465124023a08086c5002e288198,
  0x848ce40252080125300216882740801ab90055e08012080011b07ce0c8012c119b8004a0f5bb4000a080048100bd308006080110b00645c807205f340004e080016f17055c804e0c5388007860d1e800420313ec016408000d311f51c8214080001d080028d143e8d001204dd0000bc080640900b48880100bd7380044083ba4f0003a0802808092b90023108014c5fc78009408000590d67408018871110000e08085cd0002d480240b0084005408001f30ce31480ea080c7cf0004308010080016100fb10803c080189b025998803c057ba0004a08016e5196d6c8048080980900dfc480043a7004001a5fd1c0003007202001cc81a27801d60804f07006c4485621d5998004e1fb924000c0800833d7c904804a81e0b0002808000494a16c080a818db3001200800cf70011d0800e08bffc005808038ff0004bc80080fbc5c001c85bf0c0002,
  0x8002690125ac802a08001cf9171008098081e143001750803001e3100094043b4800021d9504002e021c4800540800f0d215040805a40e294002408001c90800329011e5d010465de3c004c081d297000b4c8038080c6b30004c4801804249c0018078fbc003c0606f40004080015b19e6cc835c0d7a9403ac18c47400da0801931001130800405b6380074100008b12d9a0800408004a92456b8805a08020b900dddc801408149a700019c809a0801f67015708800c074e50003643500c0008614f0c001c029cac00120800905005658803e75434c00368856700054d8aa0800061fbfec0094026e7400480800b9b001c14805408139f10007d481400d458400fc0ab7ac00ea080079d002b90806a0819db30000b4801820433c005069527c01144422bc002808001330b8efc806c0dcb9c004a196588004e,
  0x803335027f408006080a351000d3480e421d364003601fd800102080156500233c8034080263b003ef48006081d3db00013880060800581056bd48036146b5000b603776c000c07a11c0046189180031e080228502360482d003942c000e0914c8000a1f86fc001208028df0078908026034e7c00f008024cd00f2e480300958c870000348018485bcc01ba0802fc300516081a424160800c608805c0038080167500221c8018080a1e3000e4480060800bf502bc60801805a6d0001208011ef064834805a0800281028d98802a6922f4001222c72000dc0800a39009fd881020236c400500b5ed4007e0d2178007210000298a439c800a08105cd000990800608000df08000e50bb345001231d9a000e4082b6e1000168809e5a875c00280801697000f9c8020080968f0029a48012100d98027035c1c8026a0800ab500364c80d008e43402a0,
  0x15b1a400305bcafc010208036e900575085400802e7f0006b080241e8ab8006608fee400ae1b06e000040482b8003e0a0c94001608065ff019dd080301cd130001e08000c5013c2c80b639bf680006108dac002208007790dad48802a05d45c00325650a0008841811000de086c7bb000024800608ac6f9000018800e19414c002e08004e10067b0800630660c000608005b32ccb0880e0ac5ad80090080c551002ae88154080766f00207085543fae280006081143d00079c801608001070be5f080201269d0000a080116f038ba4804e0808f1d0131a080960802e5701604480aa372b20005a6949840048082b93100007481cc080067f05636480080801e2500fbcc8048090874001601c9680014268a3000d006fab000ec5d1658020e080064d048714804e080da23000120804202fa3c003e04e0200090,
  0x12672800f608001e700968c81e40bd24c03200595ac00a875cb2c00d204e5b0018c0813865003998802e08004e104a004802461cf740002c1b2500060080011b00f71080220bae9400a20897c810000188024235c80002c080033b00dc48807e08000610c2a74800402552400b40800a570018848042080031d0b038880120800a39001c44800c03b934001208126f70004f880aa0d2d54017e08025e10027d88030083b315000048801a02eab400e20809e17000e10820603536c0124080227f11bee4800c083092f0000cc8044080229f00193c8048036f1400ee87eb5000720480b400aa50e47800be0801e95002034810208001190591d88114b65fb0000208003c70105f48034080b04b00186c800208014cb02d680801e080b58700426480041d6a8400500832b030007fc804603cc900138080002508000d31b846100300801b590018c08020080095f7c24008066,
  0x80926b00865c80120757100030081131d0037d0806aa5a92c001803b1e400862ec40000100328e00038080013d080042700e991019008062e900abf081be08026290b51bc81547940dc00020800dbd02f61880280800287080040f008f590074081d7000220861a890001148110080035f00f55c8040023bbc000631f200001808008330242d08014647f78001823adb800ba1cca0c01ba0800a136bffd081b8080063d6aa4a080e4064ad80034080098500d4d0802602a7cc008208e19530000608024080003b08fec882b2080230b000e7c813e0818eb70000a8806e08009fd03a9cc80120368a8000a080064102b14c804a0804b310085d080040e4dc8005a3053dc004a0807beb000f80804801d090004c08001eb108fd88018080bb430005b880362917d4005008007e1009194800408001d391716c80060f8cb8001408006552ad720802a0800445022de4809408000f11373648056,
  0x36a5c00240800a931120ec8008080017b0745c480f4080220305be6c80da374f6003061ed874002e080055d005f28805008000610c19a8801c080089b0287a080660801639053fac8020aef9ec00300800e21027ca481bc0398740102080023b022ca8801c8b7b80000c0801eef000b5880240213600122080431f006adc8022080ac7f0002b8805a1044840014278654000a086226d0000a8801e0e805c00382fabcc014497631c019208006c502839080a815620000a80800107049b108004080029503de18801808343f30000a880b4080164f034830802c086275900003880580801867003408849a080045d007eac8004226aac004e08001255b5450804e08d774000c04dbd4007a530c68002812ab480044080033b9542f08058036300001808004ff0045308048024fc0001a0e761c009601f360011803edf002ca080025f497afc8044,
  0x1e43cc004609d9f800120800239008bec80f802ae8c0018080037764983480ac080017f018c0c800e08005770093e080ca1a3574000c29a204008419a4fc005608000e50332c0800c08012b30257f882080807f4300526881461ab6f40016080141b025da0802a4d86ec006208038c90083688244021fc002e408018f50aecb8800a080022d09764480026b1560001008000bf06954080ea147edc00200800e570183f480460224a00074080264b01c6d8803608002952ddba4808845d8b40036146f700012024b04004208014b1005868805631d204007e080881900a780812608046b10006d4803627ace8001808003010235b8812a0c15840050080145900193c800408003d706c8dc80241a4c6c0002080040700601080344653a8003619e1d402b80a0083f00000c80aa03e3d800f0551f38000a08008c3008de4803c084388f000054803c,
  0x110854005a2ea5000088589c50018208014b101826c80060800209013e20801808001a30225508010531330004808000e509cc0080063c8694003e4496480142081680d0005c4804257c4b003d80800a8b06bac080380800949010490808e086170300003c808a071460000e0aee9c0016081c40f001b48826608025d9009694806a13bb88004e07686c00e409a34400020800f2900f2f0800c0a6358d00000880fa5e81a4001a08003c71aba3080be0340440032082ac25000230800c5ca8d8001e06bc1400120843a690000c8801e1b3f1400400813a8f0000fc80144c657c00406b82cc00de080001f08000250bc86900080801e01006218823e098232100000c805c08003f501150c81c20802c93000590841e0722dc002a08005031638c0800c08001b75561e8800c3e031000080800e87446480809c080029589c528801e5010c40028274ecc002c,
  0x8002a500753880040800f170030f08030020a30000808003a1007d6080060866c6700002c800a08228bb000240801e08001eb009fcc80ce080e3fb0003e880120242b4002e01a0e800c60a563c00c011dc3c004ea0f5c0011a08089f5008364813a08009c701a85880ae3be25c026a05cf08014e084d8a900009c812836f394003a08000df05f9b8801e081c4fb0000cc803c048144003883ab74004002ab7c0036290f5800201803c80054db5630007808007c33188e0800ad6d8ec007a080134900110880460b8f74004a080564b000ec880ee02d66c002a25aa78055809f9d8015e08032f300838c801eaaa22000300817c15001540803c09b1b800280801d410063d8803c08000a3028500804a080040f188eac806c08013070cc34c801e080346d0034e880760bc73c000801f2f4002808fed4001a080050902cf788012,
  0x4efcc00320808909005060801e08002d7538dd480220802fab00072080260226b4003c0f0ab400220809469004818801293c5dc02ba080152b042f4082620886f6900012c80364c89f00056082e3fd0002e4807c0800db703468c8036080024b0aef00806e7e9a1c000c0c493c0094b16984000e123a58005a05a044001e0800c830f614881b60802eeb00085c8048084997500007c8016080461300c8d080720801a51000a748048080016f080017504a2a5002c037c7c0046a1fb6800ae0816a1b000ffc8078080025934521c803c24351c00fea6ee7801a2080032902d12c842e6ec82800120817a37000e1480060800125837e488022080247d0b0b2c801a1806b000640801dc5009738804e080199900090c80a808004a302cde4803e1ac4a0010608005570145d480aa0801f0f0bbf40804209460e7000014807c0801feb000dec802413c2fc005012aa0c00d208004450098088030,
  0x3ed134000a03216000029cf374007608005d10094b08038080356f016700802e441894003c08000b51886ac806c080121f169efc81c808028df00206480ce08006d30021e881086dc58800220808bc00ea0800a490a020080e6080514700abbc803038325400ac0804ea10003e4824208003a112b2b8810239efd400042ddd940002049748000a0806d310012b4804a0800d550020c08040081732d002340800c747d080012370aac018c08048cd00036c809208012cd3fa268801880f7e800600800bcb001408804c02724000120801a3f00174c80360840c21000270801a080e3ff0004ac83f40800a9703fad4807a08013571d822080120800337011cec810667e570005001c0f00016191514008c080325d014e94802e0801cb5001590805428dad800860299cc01f60809a250004b081740800481112cc8803e0d231c005e1677f0001401d9f80082,
  0x81ec3100105080a20813bdf000264803c0802e9701bfb480f00800dbd00714c80081787cc00782fbe04002e029508032c08c320005e308dcc000e197a280006087efaf0000f4804e028ea00102773c74003a08023ef000738801e05379c00240800c3105046c8012080002b08000470a9f81002008003f508594081f23105dc010e08006c500824082082221b0000c2662f8001807318800320800a81010834804c077bd40006080038f653a60806c080654b007818800612cc24004208008bd0ca3c8808c0804e370384a080ea08080a50067f48312081aaf1000118805808000a70856088014229f30002203711c002408001b70f0864809005ae94008a08013f903327080082129c000240801a6913fbe880100801cf3150c48803c0808c27008520803233dc7c02285bb484018408002bd2b24ec8134082c28700016480d25114080046133434008c,
  0x82c6030007e0802a4a3ea4008c1098ac0064080051729564480c838336c028c2531dc034a996530023e080321d009234801a1cb9800054083f7ab000038801808008a5002668801c08174d30000f080029ad284002a0815f7f000b48802e286c5c0096081d9330002d0805c082a2d70001e8804c2508c000900cfd20001a2144b4002a0800971006a18807c08003cbb095e080ae0800c7359b68c802a0cdd7000ae080068503b25c805030cb4400066d10780048475c78002a081d41700040c8210080074b00614c81687ff3fc046008002770ee02c800cb3208c0008054404002809b662500000c80480803745035484807e0de990000e0810c810003ec802409086c003003b1a40004082ebd70001bc801a08000c50800167080fb100183ffee0001c0f016800120c1f14006603388800a40808c99000cb0834e07e02c0052,
  0x8004c100f150800608168fd001044804a0a4530010e098584034c020f04004e05a1e0002c0804897001bb8800608017950190b4801608003d13f0a5080240f21d801ce08000970f6cfc81100804e1700afe48106080002508000c7d1688101e6079284003208024c500efb08016080062b0080f48002083e0f50005e08036080031d018f8c8046080001d321e58802c0824b330003508088065ac0000c07915800080801381005ae88024103f70003a0804cf1001ddc8056962890006408000e3040b18801a058c54018c04723400540801069014c248436311a1800380e231801e0529ad8016e028d5400460800eb70110108014080107b02b34880240e60000016055284000c0803f37000c548006192b7000800816d750002f080720817e4300197c803008002f51026c480280800655040e0c80b608fd70000a0374f4002a6f9dc8001e0803c110081cc8036,
  0x8a87b70000308002080044f080074f0053fd002204282800060805a3b001c5c803c081fa030003848014a274fc000c080d3eb00041c8048a79e4c000438237400022c3f0801020f07040066082457b000118800c3a4020003008034e10175c0813608094e100047480c02c7864030c15d23c00022fb9d8000a080073705808c801e2fd1f8001a08003a115ebcc804e08297050001d8819c080014b0a46a0840808025810025b0800808016550e63c0801c08024790015a8804a080059501ff4c80060b69380006097ba400120803929017288801c0800175038b8080205c8cc00094080cbdd0035e8801408004d500e470803c09dfa8000494e9300032080d3a50016f4805408002bd7b6104802835402402000fcbd4003a080860f0008a080380801ac9003c7080781c2f40013231757c00483ebeec0052080283f003c188030080003b0b8428801a05e9e40082,
  0x4ea62400707c62b4000607c848000e08c9a4006608016e1026d808040331b00001a082f47f000074806a080091d0087788044080001d07b730804608022b700a86c802408021350011c480560800047038770801808fdff3000040802216a5140038080afbb002b4c80cc08000fb01e32c802408000a7017384814e080026b0eccd084f808005b3169c20802008474e50001a0801e080b0fb001a74800c5ecd3c008803393c00662d3090007e0816949000324800208007c37142b08036138f7400101d2cd400660801c2b051828807e080015100a9bc8066080004304cb308048110b800020080004f080014b725541002e08008db00297c80d2080059f01a7c080a2080048b086ab480020a236800420f15a4004ede2a680054033710001232134c003c0f73dc01f833e234050e081b15b000588806608001eb425cac8018080003558e78c802c931db4002208010f31c89308060,
  0xa1bacc006a08047290022688014035bc0000408002ef00a998801a60d3340054046904008e08002f900bf40820a3ed36c00f6082b0ab0000c0800e080158f14f00c800aca5db000020811c3f002dec80360802f09098a20800608068d1000224804002cf9400c0080025f080030502ac9d015e04a0d8019c080007f026be0800808004fd0b62108018c9e660016808e2500210080f01d000490810c0800281364188802a080123100251480bc0818d1f00026c8016027de000bc0751e8000c080b32d0088d08016080082101035c80060801e01003048801408e5d0001204f7b4002e0804b85000b10801e080259f00278480600800a3d1e4434809808000e503706c801008022ed0032f481820802f2706d660809c08088610007a8841e08013f3015b0480144d4a64001242782000100fad400024080babf00046880d20800209010e2480b0231bbc00a00800e5d02790c811a08008bf001c808116,
  0x7e2ea0000c0821109000148806a78675c0008095061d00002c802808024d7015c9c8032903c7000100802a9d002430800808003fd0349c08082080085300cd5c800808002cf02680480124acf080016080279d0ae27c804a080737f00042880460801cf3001e84800604a970004a3b77f40004080143b0520d4819a01d6e006220a1566b00000c803808003b9219b14808a08006070349a8800c0803e650016008012881aec001c08000a308001070a31c5003e0800c5f64839880160800fb50041048026083215f00013080be080013308004c101133501b80b90db500000480122603e0004e02626c000401b924002a0241c8004e029544001486579c00100800d13001f8c80140a207c002208009a31c9a88802a080413b01b3cc802c083829f00004c800a09fbb8004894b498008c0504b0007c168df801e00803109012c48803006331802f6080c437004aec8142080008b08000c7020da90056,
  0x80ecbf000448802e16aae400669264c0000808028510052d0801c3ace1800d8b49648001a2eef8c004e0800e750027c8801608000a703d194803e162e900012491ccc0034be1214003e16a6c8000a093420100002480440d09fc004803b2ac00a608024f7003570801808066eb003d20804408007f70437088010083ebc7000048804a0800bcb0094cc801612b7d8007e080147100722482000806ebf00e80c800c081646b00167c809008000f10c8a7c800459268c004208001b14cdef8869008018b308cf88802c080045d014380800c3b8e38001208021130050cc801e0b8c78000a0801b6b008604802a6de12000320805341006214800402b74c002a0ad160000e08016bd0024dc81480abfefb00000c801a08001750f790080180202f0003a0810b1300111c805c21448c001e08000e36ec158804808024b505c0d8803c080a69300056080a60c7bb4007a,
  0x282fec0006060d00000a01b4d4001a05a548001008000e5010c98801e20ccf4007208455d500028880320810cd50004b48022080b1f1003bd080186cac2000c608000670800191032d85002c45cfec006a080007f08000df3eb09900540800ab5c726c0817c0829fe10005d8818c019ff000540804f6d008b78804c14b590003c080005333d30880a4694cf0016e0801981000a6480ee08024c5082cc8839eb531cc00040800af108616c800608039e50007988068411a28000a1a2bfc002c0fb47c00287e80f4001a08058bd000e78802e02c9640024084859b0000b4801e0801efd0064c8800c4fc8300014025e8800520339e4001805190c005cd0163c014208691b5000138804e03f0840012080356f00db488020029e28003c0800e2f01f54080cc0b84c8002808011ef011f88808c0800d1f03e5c0822e5f218c064601e1f80038,
  0xc939c00443c002c000a0800905016b90801403a4480016080e0050001a4804a081314d002068803a080008312a8e4802608037030004d880340b9b2000f20801253011f9c81080801cf9006254818a080031d080051100a009003c05f76000da733afc00846ec00c015408856c02600d94a400dc08003f100c51c800e08009d9001e88802e141fcc000e080b1a90001f08042081077d0009c4802a0800935003d28807808004c70108f8812a081a7d1000d5c803c08069c50025bc800e0800bcf006740801c0856bf90000a8800c08001c16109508074327968001c0800dd3109830805609bac4001c12e9ac003808016e51ce7e480f60820e97000490803c3af028007c9877200090035100009208008bd04d87c8114164dbc00ea079a2004c0080222500a02081fa0821ad500026c800a081958300025880fe23a70400120ada59d000008801c080001f1fa400806e080004f050ce4800c,
  0x74ae0400725af1c8009608025f700d5b4802a0802af10afb18800e9729c4009a080139f02e5d880148a9830004888c66000d00801f0d000900800e79c0040012056a400036080be5d005d7c804c08005bf004b3c80c617fcd0000e0a8874003c08028f7000964806a1267c802e87209d8026008d388000c08314a1000160803a080022d00b07c806e08019db0104f08028d51380001e08002e320682c80123e8560000ca5fe88000c61389000320800a990072a480121f9a78002a0802c0f050234801008016f90dc734801a08016930055c08046080059508c6ac80b447bd0404ca0869de10002088004701eb0002c08004d501b988804c080179b001140802c08006850aec08805a0abd84011e083c2ed0000d882ca080008b08008dd01ee1d003e026db800c00814b790003f880841f5e200006080759d00ac1c800a08001250ac44080440801bd90d71088016,
  0x80079d2044fc802a0800ec3191db8809c08004190b0770802a2bb9a4008a2454280048080394d015598802a080078b9403848046aa35f8002408000efc18f908080db3cd0001e04d834000c080baa10091dc804804bb8c000647daa0005208014d503d644803e089fa91000040801208a60bb00008c803a08b3cd7000018802c080959b003130803a0a97040044080088304bbe4806a0802dc707158083f008001c90593a0803e01c0dc00220807b9b002d60800e0850d91000034801208005030c6ca0809a05000403f02646cc00800e441c003c12f494001c0fe01c00a2967d28000e080022d2470b4809a080070904213880140800151080037302d7610034080031303d428802c61a860000a085a1030000fc801a080141b3504f88048593bd8002e080e35f0063fc8006080040908004cf0052e100320fb1c4004202708801020db1fc037610ce180018b918e80006,
  0x802195001ec0800608a0cc001e08007f72a3918801408005270113b0803402aaf800128b20e4007a0800b110016d080a8080018500c28080ea4c3874003c08645bf00016480160800b510072a8803c08294670001508030080008b0460b0803208004690038fc801c08003c70800727005065000c51a74c00bc080064105cfbc8046080f4130027d8802a08006df22641c806c06a20c0030093bdc000c08014b71c166480320800b930028f08094080001f0f226880ce138f8c006408001015ae72480061bdfc80026c9a68400160800883c37da0803e06ad5c007608001cf01c368805a0819d21000384803640e1c8010839e17806008d181800f008005d505c1d8800e5ccb0400de26ce1000121d881c0004080b875001b0c803008000ad05a74480200801181001244801c08004bd20376c800208685690002188012c6ee540022080013303252080d808000470a8cf0800e10c7a4006c,
  0x1ab3c017408436a90000648004492c54006208032cb013208803a0800a810015cc802a080024b40e87080080800c777775e0806408014e3000ac8803c08004fda6da60802a02f34c0038080a41d00a034803408023b103fda4803e081ae990012c880280813ae3003df88062479c4400c00533740364089c7090000b480f008024cb022f74802608652af00017082804927500182080201d014a3480d208000a307f2988042080023928b82480040800029080010f099bf500600807dad0024cc802a093364f00001880205b0da8001c0825c43000ab0801208039af040bb4803208005bf007b9880280800f2569cdc8803e07987c0060089a4e900004c802ac6d0b800128d6ca400823a15e000540804c070095e8801e01cc74001e081ab9d000a80805a19725c0024080006702a39c803c120294001a31cca80330054bc80432374bac0046682c68004e082a4d30000e48008080187d03aebc808e,
  0x8165130003c0804a05917c001830e6a400100800101034d1c801a08020ef0c4388807808008e90160a880340b1c30000257c07c00c60801c330f184080100827265000060826409b2f800440800d816a68108006082e96d00023c80ae080275f0a8448800408016af0074a0810a0801849010d6c8108022b4c024c97fa540216296de80028cf74580026080091d00202c804c08058c7006c6c802408904730000248050080ef1b0005ec804c24596400805a531400220806ccb00c480803808349a3000170800408008410f93d8806208013ed0029a4802208000977005008056080294706ca3480ae09dbb1f000008801808132e900258881180800be9085fc880060800a9704791c8006080098900258080d40800b7b0014988016080074b067374801e080753b0053d0804e08030a900fc3c83f80416240118100002b23a804803e16c80801681b74980070080446f0062b8802008009e3001c28805e0dddcc0050,
  0x8001c9018e28827e08023270123a480120a1ae8004002db28003e170d1400461ba05000180807e43000300801e080001308005650da58d408c0804fb700a774812c080f1ed000484800606717800100802c800200800a39d4e61880846d4fe0016234ab6c0048241d14022e71ce70009a02ef140002028ce8001c08002e3006b408020080cfa900608080a6085944006c161fc4002c6c3ab40010086091700006c801830ce0400260802f83000938802208041ab000ffc800808006bb030164804c257f7c00180207fc001e184170003c766db8003e0813ec0022069138015004b55801ee0805ced008bf4812608001f301c01081fe882fec028c04422c0036b3d1b000a4080899b00f538800a06eea4005c0801cb50c25948076080abd3007fb0806608075f500aaf48018080199706af8c80060428e80024,
  0x2b96800ec05db3001ec01e208000c024920002e1a9f9402de09e635f00000880deac04d400e2926e6802601c71280024080071f01d7808022082b51700015c8018081497d000ad480120800971012b888176092b78500001c801208008f5d003888028080398b026568800c0800617a6e090801a0800e5d04b884802207315800385ce388002a05c64400466eeb18001e0800119013b248024080300d01b024818c0e4e4c01283f43dc01f6023df000a2084b70f000084800801c5a40052080074507f578807e94fd7c002a068f28002675b78c000c0800c410127cc8028080391d01688480200407bc00360801e8f0e5b5880720456ec00ca1d6fd003c608007eb00792c8014080771b004c54802a08091bb00701880f0141a880070ae62b8001e46f50c00a41d68dc003c0802fcf0004ac805e041a30012c,
  0x80183b2378a0803c725bc8003e084a3950003c4801e09a31000420867a47000034802e080b7910003f0802c0803c5b04f3b8800a080475d00edcc800e2f61280066186de4000a685188000608b851d00003c80540800097024bf48380080118d006d4c800c081c47d00028c804608c07f30000308056081f6ff0004cc801808006a3126c5c801e4a1448003a0801d9f0397ec8026080002b080015d0c0449002807f27800669e6394001808036f70019d48080080099b03529c8046080d7a70002a08030037140008608066b501103c81320802197005870842c038bb8023e08006830042848134082cdd1000974812434695c001e080008908000b560eb510002036e44004c08006f708b95c802a0802f0b000720804208008e16a8a44807a01e7a80028080109d070ff880260801e070f290c800a6c349800060800685209ab4800619a820000e7c0f6c000668e228009673e86c001808003550cdbec803a,
  0x80083f0028048046080025f01368080264cccf400420800071026b70804c08005150093188050037c48001e0858aa50000f4803c093e14008808000836a557c809009437dd000024800808077210070c48012080069d0026208064080006d022038807a080041903252480520800c9102a000809c023c5800020801253001e9480063cb8e80006080af4f000f04804e0801fb50019108012d0ecec001c89d63c00e609ff65b00000880a2080085f0a783c8084080a0790001ac8472080ca4b00043881bc08064f9009cc0803610b18c01b85e869400060971c80040d69578003c4582e0001403c0b80034080664d00d4d0806e05003c0072019ed000b217ad8c00f046d13c003e292b70000a0802f750021e4801a0800ddb282a58801e0805d4100080c803602a9a000721d1aac005450ccd40186080a6ab0002d88046080015b012b948272080107b006b18819c,
  0x80e9ef000708805a01bd14002c1ee4140036081608700260080660801979079e148022216b10007e08058f90011948480348edc00b608002cf151108801e3ecd4c001805f29c00520806ff1008c2880720803d1b0141e4800e0802a2f0068c880c00805585011ff882bc080087101c980801406a83800040801d690032d080088380c00034201dc80056078e7400280654b400e608389270005f080b40800679babeb880220be3bc00421f5720005c025898001608089cf0002348024828bc4005a6f090000020f5414002e08002510adfa08068431ab0001e0885e4100005c808e05551800120f761400c0080069d0030b4800e0b31980130082c41d0004c881f2301fec000e0a4522d00000880400243a805460804d9b00057c8018080082704113c80ec0800ae700c6dc80100832e4b00015c8050049ff400180800469017bfc8024,
  0x82bf8000c0804f2d0005f0802a1364fc0064039aec002a0dad60000624f6e4004410429c000a2088a80020080020900d40880280801d8705935882120801e49014d5c805808021a10151d4805c094522500001480540294c4004608ce4670000488014080bd95007cc0805e589d4c005c026bc4000a0911b800a232c61c0066080015d3fc828802608014711457fc8012248218004621e88c005a08005db812ce880960800463005ab48018080047f00351c8036040590007e080094f0617348032140c90019608017270014dc8044019fc4047e080024b04ad60801a01e02c006cadfb1c00285c3cc4001208053f301b1208030080041bd734c080900800f2907b120831219d7cc011c03e1ec004e065c48005418e3000006080babf00611c80040228b40068045fd400400820a250001448006080013300fe70800c,
  0x8058ff0006d8800801ddc8002a1ae754001c0270fc00320a08a3b0000088024aaf1a000247a76b800120c4005d000004806a9547e0007a60638c00720808e790022e880182faef8005a023c84001e23b7380042128d04004e18fec80084090d400036c57584007c099f2400f20801ddb082798824a0816c0f0001a480e00806e7500daa480043f2b8c00b602d190000a0db54c00bc08023a70070cc81303aaa3c0008080478300922c8082540e70003e080d70900020c8006080f93b002528800c0b9d7000340450a80026080127905599c80d2041ac800eecf453c01500806a37003aa480263aea1000a808019cf000be08046451bcc000208001fd12c4308048867100000a01c26c016e08008bd0020d082e408013bb001478809a080089bd402a4813a080101f000e2081ea5252040032,
  0x80139100f0c88450063c58002808044590113b8810a02777c005408038e3000554800a2482980030081dc51000198801e080004703b12480da080521500359880720800e950db7fc80b8a0b024003ecc7ce8001e0800fef02867c80222b4e380054038340001a0800161080085f00d43d00040bbbe4007a080103d04c81080163c3024003cb839140084080017b059ff480242d7b84002a54e118007a08356db0002b480760df5780032080042502ab6c813608ce3bd0000188038080177716241881ba0800ae71e9114844a12522000200800d21002da0800408d31a100004880260486bc002405aff400a00800e8701530c811a08002f501365081da0c01ec00380298c400460800c2f0032a080020c9666d000004808e0801b5500990080b008001e70185608018082c0d50008f0801ca7bff800d4abc1f0001e32a95c007265b93000c0acf0300004,
  0x8001bb0120dc807210000df018580804e2a0f1c014a039cb00046080127d001914811a3b3d90006c08018a70ad3b8807a414a34001e091657b000038801208f606700001480306142dc002e0802d430a80a880184f8e28002c080307100176080160800a8100383481320800c892c9bb080862d20ec003008000c50354ec805a8e849000d883c44000b4482d280054076f90001c0800199157ea880183c4b18001e0cfb6400d20774a8006008010390055c880cc0865629000210812608220ed00009c8386081c27f0004d8801c080b43d005880805c2d494800220808e750018cc809608004a3012648800e057f14000c244d5c01ae08007453968b88030048d98008408003fb005fa0808001eca0012614e53400460847af50000a8802001afd8008804fc68003e080c091001564800608efabb000010800608328bd00007c800a083327d0009308164,
  0xbc2008008c84a5a000cc08006df022eb881f008027ef03a128802c141730007008003d7097b30800c1b7b180222080064701260c825e06b9280044140570003008039bf000b90803008004fdaec5f0807c083e63f00049880420a38fc0032080188504da7080b86f7c800008164b300012419d5c001e0f8f90011885f32001080802ddf0016b0800808001250e5c408028295b30002c3ecbd8003c3f2260004613f824008c0b620401f2066728014a1236f400303e9b940058080690d000984816a96a0a0006608020890a7bdc803a080074f025620802ab22d74003254b4680100080b5e70002b8806e01cde40054296734002e02f298007208010f3008c94802608075f5000a78816026cfb80030085d4ed00007880860803db500bfec80dc022adc001e08000d306cd3881f80917e80212,
  0x46fd0008408056ad00cfc8801805d1780004080032956b5f0807a0803eff0020b480040803c8900840c814010000c504a65c80540e4efc0034459e7c01440800c0b0036cc8014080b573000644800a08006cd01f6e0800e2b2ebc001609159c300004880060800557007ecc80f80805eb7010264800c072e5c0016080602f001f38803e080074b01790c802e08005c957abc080c8032e1000c00823c510005b0803001d1500688027e40000204587400109b3e44000c58e5c4008a08000610d02f0802c18992800960800d21012d9c80040807ba900039c80360803d970003d8800c08001df02b0e0804a1a7694000c08000895a3afc801c09b765100000c801a0a98c3f000008802e03d6bc006807d18c00120222e8002a2b5644006c0862ee500004c810602e7400060080061f310380804a0801c55000854801e08001bb0395908042080b83900026c80540804bb30003a48046,
  0x89121100002c8006334118007201d41c00220800c41002730800608b1cef00009c80620668800010083df370001208020080413f003b60800a6b763c00020805c2900c898800a0801bef00f20480060804adb016e4880320e1a84001e08093430005688054080019901b5208024069cc8000c080002f0800071c1da410028080013317f43080c20653bc000a08003d776fb4880b035e23800e81f4b08017a0801511031614807247061000440a7faed00000882bc02c7f003204fc1b00076080015b080049d01acad00089d8e54004c1dec4400260717b000480800d87002020804608e764006c208ac4008008000e502056c803a76ab080086080028d080040900b5fd00de080010708006c501e401000408000fb08002c5076e79001a01bb6c0006080030508003cb0057f90054080010f00ec50800a084eb7d000054806e853960016208011f5153adc82fe100001d8536e082ca0812c770003b4800201eb18000c,
  0xd78988001608001b10159b480207c02140052080033b33b2988036080074b014ebc803223ea1800ac0801f850c99f0809008004d52b7b5086020806c2b018d9c82dc81c8b4002e08006a30e9ef8804ed4076c004a08706010000b8801c0298b0002c208ce800420803d850590ec8036123788001805a368000a048474005011ce9c0034082d00d0000b4802a08039dd033ee88014080033b007d60804c209d48003c838590002008007cd003d90801808009f521cce0801008001b703e94080080801df500c2508004037698006c6a1c100012122c7c005433aa6400560802f4500c688803408007ed01a310802a080078b04acc4803c080029324b16c8042128fa0000606a1f400a8077f64001e080018511a5e8801a08019cf040d5c8054082774b000344840608006fb00cba0801a08bdfc004c080575f000b34803c2d5754002408000110800815122b2d0608,
  0x133d0400260801bef006c7082c4084bee1000058847e0821997000eac80863533200016080065b19a8148044080e8eb0067048010080010d15564c8018105b04001e324960007808002690092108008080013301f720806408001c110d178809806dc5800580801f750d2d98800c08006bb0227a0801e0a15c3900000c80bc2d085c003c02a6ac00220814629000990805a081069f000144803c08014e300917480ce0804ded014ed8801610f26c005a08032ed089448801e080ea7d00098480380aaac4001e0318e00070145140017608008510225f485a6080092f20fc3880a803b1b8000c08001071b30a0801c08008ef0769388060642138004e272ab400ec08006bb00eabc80064eeb2800b808017b301f398800608044bf000dec80240804177000bf48002321020009c40f1d80064080ae670004e0800c08018491797d88012038b74000c2fb14c00360913e0002c,
  0x80155f00fab0803008004cd0c07b08014080064dbf79088046353b4400620583480024080038b08003d70182b1000a381f84003207f40800421000059051e8c80be0801c3d0109c8802c080080f12c8e0800a0800bb70019bc8014080069d008b64807221730000160802b3301505480c6096648000c080003d080028d23f7310002080bc77002dbc806408d9540062080007f08001c901e6e1001e0809c970001cc8016080049d00e508803e572a04007608003c76a5390806e10e52c0094080015b14bdc48050100000db3c41482fa077b18025e08005db00c7cc82646596cc004e08048f7011368802a043b5c008408011d700250c810012da34002408003e501155c802c08075a700b1ec801608000b5019d70806c08000a31178b8804208000a708001f30bb6a5001808002413b427c8066080051136d7888030081101d0001388036068ae40002080070901251880461a454c004a08002d7080030500d94900360383d40058be3e6c0048,
  0x805c87000848803c46e920000c2b5878000c080991f00457080789a00400022071364002a45dc380032071e1c00827461c0002a080124105d2ac80aa0806809017ed8834652e57c009610000298c1360803008000a308000c1327481047a081135100024c80e420799c001a08020ef000d308040dd5530001208000e97fcbb480200812503000584807e08365000480800851301f6080300560c0002408015c50ebf18800443de500032080bb97000a6c800601ba00002e0c45cc00261345280042080050b006e84808282d37000aa0802605000be480a808087bb00049480a207916801720e859c0014034514001023b46402fa080082307a0b8831e081b99b000ce4805c080730300a50480120803d75003a708004100788001a1895d4008e07edc800960a88ac008c4dc83c001e027bd8003a0800053d3b2c4802a,
  0x8003550149308010087ff1f000090845c0801d5d15b80882f62fa19400061772c00064080452b00e0b88074084ef00042082d32300076c801608046df000660803208006ad008b048028080e3d1007614813208001b1028308805408005cf0125a080380a386690000108070082e1c50000f0817c080e2790003e880a03fdab801200800035080003bcd2ca9002c08003975f0c00802e178974005008001e708341c800c080051b09435480280800b5100585c802609bd1000f43169080492269d9c000c082cc0b00026480260800745004de0800c03e6c8005a028bec005a01e2e0003a0803e29002d2481c208144ad000dc8815c08003fd256c50804a78877c00120b082db000008804e0926440046030cf0001408017950030e8801205f75c0042080013300f40080180802011000830802a080187103dacc800a089533b000078802c5e1930001203834400160818c650000c080560804d2f03e1ac801e,
  0x1c5f90003e446e6c0018080178d03199c803c265b6400be080103d054030801a1180e400240822145000104800408005d50cc3cc804a1f04f8005e08002e700ebec806e08011813a05808118080179b013770801475e938002a08ef54b000034804602df480008691d98001c16440000720801e890d39448018023c0400200801b590ef5c4800a080f04f00061880a4080340f001d30807e08139b50013c48256224a1802ea0cae55900000484ea080005308000ef03540100140dc298000a080051b00408c806208055a90271008012036ba400100d716c001e08000b385ff80802c78e378001815f44800240623300016082c0a70004ec80de08023830014b880301724880014355fc000540802c41008c488004cd59900014083a3210000e8818c08360310000d080720800dc9002e3c80160801139002940802a08145f300153c804ec9d290001e08001b10de3b48002,
  0x3a6c4c002e1bc708000e08058f90011ec8012080059501ac98800408040b701dbb0801208000c50800335019735005a080ca25000648805c020600004c082697700043880121f404c00aa09455000160804ccd018aec80620808d9100530080d8103b70034e16fb5c0028062124001e0aac58000c0802273003150804404eae800280800209034008802c08160550000e0800a0bd8c40008034964007008004d536198c819e08001610145e0843a0384dc004634bde000324b0ab4004847d73c002827609c002008013690193b480960800209085550807e18b47400820804a7d0447f0801807eb4000682392d000242f5ac8001c262dd00078080958901008080060817e3100009c809208023f9081110801c080098f18286881527c40d40076032508007408007611b8f2080540815bd10004288064080c4a5000990858e0815d9d0007bc80a2,
  0xa14318000c08092870002d0803c0801b5500dbd8803c08013d506e280806c08151a9000738803638ee0c001e124b000002616594000a0ac1b80024080019902a8a080980804d3301b3108294b30de80274080026b11562080500d5d4000580800b990061b0801e080305b01407c80781a2b54000208026d500226080040883bf70000d880260f87bc000a031878012e0823c0500089c80dc08068ef017784806e0bada8001202acac0046080008b03ae48806c754e00001208003730e796c801a08054df01dcc8801c0883bf1000030801206c8f4002a082f15b000318802a1470fc02060802033002a98804e64b0f4015c1337e4056e230298000e08001510800167114b8500d0081814f00155480023bff08000a6208ec000836851c004608003d7029748807a2fe12400161b7488006808024290080c8803408000efa71a2080360936b40080,
  0x808a790044c48122080188f02fc98827a16cadc0134080295d03c08c804621d2c0000c080a4f30001f8807e08006831ddf9c80380800d0f00112c801c2eadfc00065b2168000e01bc14009608007e102ac7080520844ce900005480449cf38c002a1aa4100010080006529dc908002330a9c00580801a6900272480c2032e48001e01e6440030021bd40064344544002a0800869089a60807e08008050aed44802a08092710003f08060080050b0072f080f2082b81f0007e4816c0800355004a1c80cca15ecc00f228000076d3be881da08111eb00031482ac03e9b402761a666000180803bb7001b1080160806251006804803005043c001a181450000c9dcdf800520802be7003234802a990f6000060b007c002a08374b3000480805008001b7b0b72080581f8c9000660805c050054848024022be4000e08001cd08001cf09580100ca080069d0296348072,
  0x18ed5400260800463ce4100809a08163f70002f4801ed2ac5000240816b17000228809608016db02d024800e080010d18860080940800191069348800e080cdf10001dc808208002c5027c788006080037103fffc804e381f90006808077d50005c0803008001b1047fe08054042a480028080025906b2c880e0080004908000712174490004022b600008080016123c3f08004081a4c5000cd88026076b2c006608000a7a204308004469fc8002a0802ba300056481108ac8b4056e08004cf01cf3880480284e80006080025700d8cc80180b4b94001408053f5000c6481720351c000ec0ce978000c0fe1b0000c03ddc800120801163001834803a080092b0a6fe081f40800fd91b05f88054080370301dff080580db120005008002950461c080460800611815424801e08186a3000108803c0800241080031303c90100321a1dc4007608469090002d080181ca880015e0cc92f5000004803c080187d13613c8130,
  0x8001c1085ce08048989910009e0808cb1001364801005522400d40814a6d001f7c80180807441000304800a080312d003dc880560800d21010a54809608032b3025c10801c06c4c8000e08003df6edacc8012088926700011880660858bc00161da00000241df538002a08054c50114e4803006cf840674080041b00e2348010081975f00039c801e080002506e1c08024039d08002601df44002a0803ed70596f8800a0947a6f0000248038050974000a08027950030c0806e0978291000014801ea0593800220d13f400081f310c005a080a0b70003a080880832501000150806622842c004428318c000c0815ec001813e68c00720519b0000c488ca8003a04e6cc0002100002f08000f10b3601003a0800dc7003d8c807a038f6800780803cc7000938801608001a501a454808a080665b0183a8803e08008ad00a724804210a18801b0080f88d000208865e,
  0x80004f1760ac802627d240003c080025105c4c8800c08415c10005908028080004903eca082fc102c580034080001708004cf20d001002084b540004221682400420802531065df88010080fe950046c8802003d5c800c60c711400280800abd02234480aa0800cf7007be880340805b6700444080ba08009efdc4eec81fe072630003e04a36c002a4cdc80002802ed70003e08005270bd79c804208044db008c5080b40807fcf001fb8803c082d9850000508034080001709ac0880200800dc75d0008804c2c565000842a4c68006c080007f182e5081c20d17cc027612264000300846fc9000060803256d8540042080161b058e28804e0808963001b2c8060081768100022c802a0800f310d7b18800c03e8900006043dbc001808e8f1300004c80240801d4b0a87ac805e0803ca70016b0838608065b9006e2c80ba08000e308002bd012a71007c08f1a80014085810001208108b3000b5c8046,
  0x5502c00140d12e400462052c000020800fb300af548006080002f05ba908094088f50d0000a8800e08018b9276e8c815008000fb081dcc82c20f6fd8000801e9c80088080055701fcc8804808005e728fed88054561810000608044fb015c0c80e00f9a54014a0804db3000e3080ae08003d1009b84803408274f90001a4803e0800c8903fd70819012df5001320337a4007808568490002c48092080c70d00536880360df77400461d4540003c14ecf8003e08001990239748012080183704682880400803e1d000c1880060b072400ce08009c713f0008180086bb1500010081cc080ded7000d088092487124000a0805b1f000390801e0439d4004a0800fad2f696080102823c00060080206500078080fc06dff80014080079d001e2080ca4bc0fc01f85060c40168213114010815411c0014080a4cb00091c8012040970000c883c580106,
  0x8000b50bfbf8802c080082100e1808054085b6a9000098801806a9a800580236b8022e080025708003010337ed021e0802dc7038fe0804602d21c00123a4f100018080109d017b8080240803b710125b880326abbcc00480c9f7c004608001390930a880140a7ad00022080020b03b51480ae0e883000cc08012fd020ad88020081a4970001e8801e31f2940076085e519000090830c09989c5000018801a0c4ec7f0000048060080672700095c804208616450000a0803038b900001008017b90a63e080c208013453926cc8018080121d470e0c801c0d668c00303c057c017414c54402e208007c30742f880420584dc004a05fed000844d8ac8003608012290a46248018052b0400480f6694000c081d5b700110c80120800fd10038e0802a080349d00aa848010b251a4005c052634001e08000e5094e5880a8080653900059883f40804729000b408036081f34b0000fc8030,
  0x861f9d00004c804608033ad002820803220a3ec01f03e27f4006e080094f016a808208145d70002a0390cc0012044d18007207431c00081e4c9400665cd2d8001005a8e800320638bc002a05d0a0000a1421c4002608007f7082f00804808000b507f7308034c29aa8001e081a0a10007ec80080801445000b3c80fc08005510c87f4801803544c00540ff7dc01f2080008b01c8b8809a082fb190007d4813e08010870029e880b4080004708000e906d5f10116a30cb4038e1fb0a801340823f77000440803c0685180006080035f6292f48010080052f005064801230ea48001804d2680020080f5030003f8807208006ad2bf9f4802401bc64002e080006b08001c1114181003214e39400220898af5000018801a08000e50bf6bc8052080009708002ab02ca01008c01eaa803a2080020b00fd4c8070112e5400780801afb0dca4c80420800b9b004290803c,
  0x80914f000e54803cc8715401da03a7b00108080025f4b0b80806c0800a9f00e308800a08053ff0016bc804e04de3800540801069001e3080425a91740066200000786a600802a0800cb5257ff480c88af25400b21e2238002a080266f04f04480420802a6b000720803e080e95f002fbc80400807f3d00c00c80300801d4b01db2c8042080a553000c0084a008070790014c0802a0800097c4876c802e22731000a80800287080037101e0c1002410e498001e0800955019c14800e0805a7f0004a0800c586ee8000c034150007e08058b501538c81ba30c7800152080035501208c8066080010f08004810140f100ea0810b5500064c80580800c2f524cc4800208008698ecb688028102258005408369370006f0800c0801607136b18800c08922000020801b230bea24803a081d64d0000d881dc082d3cb000130837c080244d0171d880301796580018080b105000dc8802a569e5c00064a08f800080f40780006,
  0x5474680070081be2d000438827e0e2244006a12d038003c14d420000ea95374005a08005f30107f0801608007e1017034800e080143b1081e88060080195b028e8880782855c8019011b278051c0802ab905a840802008001011e370080040807dbd0002b8801801a9e800023ad5f400480801df905f1c480a8171e84001608912b900010880660838afd00006c803808011a1001c0c806c4dcb840016cc2dd8001416b4d0003c0815bfb0000c880a2100006d90abc48084142844006c16417c001e261188006408011fb01233080c608065930022ec806c27b3040014b5cb4400420957f13000020800a15821400621504a800e801def800502b8aa8000a08045ef01461c804a0800bcf07fe70809c08380ff00008880422e115c000c1b3e8c000c08000c108d1f480be080918500370880501efba80114080058f1ba5808162,
  0x8000d308007130166ed003e080041900905881e4080912700138081c2690c0c02f03b96ec0220080109d00135c803808006f7005e9c800a1b7998006608176b90000fc801a05d7e800400802c2300be68803208002d7032be4802e08028db01b4f88024b9c79000540804bdf025758804a0805fbd00fcd48012c5b6100016031b0c001a13b170006001baf000180436a0004c05b8a8001a7f9a540034bc0f1c003c0817ae5000f84800248c59000124b56fc00e4022a74030012943c01140800ffb00104c8028050ea4004402e4e4003a08000c11bb9d0804e08d43fb000084812c080555100156c80d20810073000798804808000a7199218802a080050900e604806c08003470353f48210094e19500000c800c0800db7012444800c0818de700026480a281f558002c0847d0007008005d15903d0800e0803517005d6480a8578cb400122f0120006c,
  0x800137080076d015985007acd2850003408002812f6538811001f3e8019615ffcc052222a5980032a15664000a0801ac900930080380e1730003a1c95fc007a0801139251a98800c08028c1025d30808e0684e4001e0cb65800300801b4100f498812c03bd00001a080045d053f2c8046b40e40004a29da0c000a09a3f9b0000188012b4ae24001e081ca4700070880267da5d4002e07533000320801ad50008cc804c0800ddb014c1c808004460c0036033c580184080153d01f86081340810e47000778811a08a389700008c8424080142f00210c80bc01f594007c0809f7d00dc2c80620827f8009609d048300001480541e6254001cc08634002008018372911e480040a1cf400424ca49000420802ed3004fec802662ad600006080949f0011b4801c14d39c0024238eb4004a0d57400082054b7c003c,
  0x4d39e0001c080174117614881521000061c986b4803008032090079dc82bc08000c701ee64800c036024003e082197d0001e8808e087bbd50001148092029ba8003c866960003a08363f10002ac815824fc4c00dcd31064004e04ada801380804f3f03a96880f67a5644006808006d3139984801638cc7000140803e2f00797880608a441800366cbc44001e09be4000280800b1b236c1080720802975004ddc8024080bc6f0006fc80f86a4b9c0006154c48001008006830c8da88060080032b0559388012080193100635484a627588800660803121058354813e09d057b00001081180800c5b2730008036b6cf7c003e08809290000b880d80802011002b4881081fd108002e07605c000e8ad0600058080011b052950804806f4e0002408000830d441880c60800f67014814800226b948004e86a42400403a64dc000c0800d0f13c50c8018,
  0x179e80004208a5443000024803208003c70045c8804608001a506ceac8036080071f025020800c0806ffd015108804808a67d7000018801e02b7f4001a0801d6300fbf8806614f53c001626f4f00080080062f02ef9081720801181001a0481520803fdd000608816202332401d208000950ef0a0812808000e902015081c8b165c0005a244e4c004608000e3047b80800c161d78001a080892300b52480100551640030a09f8c0042c768f0000ebde57c000a127800007e62fb8c00c873627c0040080362305f69480061f8a9800546d5b4000120800ce5212514823c080be1500014c814a06895002040a95e801c608090b9001134804ec310e00026080959b00e8c480400236ac00140807d1b00198480160f3cc000d225b51c01224baad800061bc4ac0130081619f0000e480aa354e4800041da6900038,
  0x8169cf000150801a04f844002a841fd800460800b9b00267c80080d1f9c002820edc4004402101c0004b0c54400a222ffc800fe084b3950003ec83c40805077026694808c219b8c00100821109000e9480184b906c00060807bc7000510803e95b384000a080003d111de080a80800101080020b0e1b7102ca080123100c66c81380e7024000e0800e590780b080dc01b6d8000c0800fd90664e0802a08005ad0185348026080014b08001cd014c81003608003590044a48054080064906830c8010080016f08002090386ad001409845c00061fea7800480858c0300018880100389880072081d4cb0000cc8048080fe9f001cbc84dc0b227400180800edb02482c801e080035f11b8508088080061f2eb84080e00811fff00010080604792c0009c01d8180004080848b0009008050087a149000020807e080230b02943481c60800e6b00523880680e1a88006a08006c58a0b048002080136d00e8308058,
  0x8017ff21370c825c3d851c00b45a6a8c00724322e8003c0801a93002730807808003d10fed008014080696b00aa1881000802273028278800e17b9b4007e0820c000280800713722a3080b0080092f01699080660549ec00b208003fd1e5be0804e08006cd0b3184800e08010210622d880c6081aef30001cc82e28ebdd8003c09b38f500002080280c5730000c081e22f000ca880200807f79016018800c08001bb70d9e0804c034698006e0804c4b000794809403270c00d28495a00156bfd6b401100802b55049fcc806a0800f0b00234080ea080babf00078c8062080e2430001188004596d60000607eaa400145d7744005ea4fa3000e0aae4f0002e086d877000024808a051600001419c838001cd8fea0013e080015d0b711480020801d350158608048b6e1b0012c0b319ed000008827624d84c002e08027c100531080560800d693bfeb4800a,
  0x27630001a080033b012a0c8034120aa400c80800943003e3c804807f9c4001008006a3010e3c802a5aff60001a033d0c004608002591c956080245a3e88004a096568500001c80100806a6700f60c80240806947015144803e080014b016820801edcf28c000c080093500436480102090f40122080017f080022d0663290048089a59d0000f8842a03cbac015608017c9168258802608008bdb0a6ac82aa8acd98000e0800277024974801c902bec00d4080397d000d2480180802d1d024c8c80e20225a80018080fef30013c8801e024084003c06a074001801b024002601b9b80018080953900027880188cfd58001608000b308000ef2ebbad012208003b3008cc8805e08030a300a3a4817609543b500001080be0801ff30df3ec80c81bdacc01120b7cc00188024dd0001e06f31400060e39680094080014b02cdc0802408000b5603af8809e08001df00a6b480a8,
  0x4ee1c006808005ad00f494800408008ad39540c801808013f92820fc805008927c002814766c013e0801813002aa883aa0bc44c007008003b301f11c831a01f060001c0531a8002a8a88a400120802f7509fb7080500805bfd000c10800a01d34c00380805eaf009d3c803c080f5f9002a34806608015970688588048054238003c08194690002c080161274ac00ea08012c1008f40807e094543500000c8014dcfe040036086d3cf000070808416055800a2080033500c17c8028080281300390c805cafa95c0012045a28006a0476c4006e07f5c8006408009c704af40801e0800d8b001d7c80180800d2b00504c80321db5d00016080011b0174cc8054084af0900042c8036be82d000200801afb00f4d0804002721004ac0800e3b001868802e01a7fc01040800ac16c75148084ad85dc0046041160004ea1deac01bc0800089021b1c801e,
  0x56a7c00340800be186e3ec802a080157f00fde0804408007cd862918801e08518c00580812907000924802a07ce180020ad26d800643351f00096080002b08c70c803c280e0c0158c689bc06be08000352e398080140800c6180a8a8803008002a501e718804c0805345007e60801e91095c0006080011b080015d025b79003c03b5200056735a640064080154901037480a408005b30cf484801c0800b150594cc805c3dc1a40010025c7400300807633019074801475c25c001e07321000160800b0383816480980801459000af480100841aad0000848036080751f006948818202fd04006a30d350046a233bac007c0800e3b1264ec81fa5682d001300813f0000608002dd0201b480260800fa7004e88800a17c28c001e01bf4800bc41a5f0006c02d83800821f3d340002757010006c0c0d5800340806d3f00ab90805a,
  0x8384a10005408060080033505118080300803d9702ffa08068030af000300241d0001820834002680b775003329be2140202612c7801a0045a48002e08012fd0706748018080a4930004bc802a0800b7b189408801408005bf2f4a40802a080285b00d3ac8024087b155000034803408005ad01d22c805a08047dd0096788098080220f005ff8809c07dc20000c037c58003452fce0003c0805683004f98803c08010a5081870800c080024b841c08800605cea400180800815002eec80740d663c002a080e431000220801602652c003808007130052e480e40800139156f8c816203438800124fb794077a080bb2d000160803c080033b018568800408036ad00e460804808000e50149108012082c35900018c802405459400600d5d2c00d457c1840034082aed500018c8012080006b34ecf0801e0803a0305d99c80260596c800520800bcf01518c80f213fde00042,
  0xacc11c002c10e734001e3d1228002e8ec05c00440ffd6c002408006d9d3795480c4086d363000084814407e4440354086af7500021c82d00800049080008315d95d0252b7d7400012080224b000ad480600802659004b0c800208003f50095d8801208045a300056c801008032e900c89480060205f80014048ee00028080819b015450802c080458f00047880300b2f0a70000088006523c4c00be08005d100cb10800e0c1881f0000048048080079f01c384805401f19c0048184dcc000c0805aef002dec800c020d2c0072d827b800fa0d752c014a05ed70008c7780e8012c09567670000208046c7596c0090072744012208006d3003e5082fe08015650836dc807e3b845800322fc5fc001e3eb9d80072080bf5d000c8c80060816c390008c8802408001b700fbe080545ca688001c1fefc000480866e7d00003080500bb2500028,
  0x80022d0800373020dd90032dbbc7403d008012230023c480140801279000e14856e08006c50424e080240802e9700457880240800665008f70800e02695c0076080120d00247880620800a7f39e284804010b69c004401f63c00ee08000e3027f60800e050d4c00180243f4000a080033d59acc08036b4de0c003c53e3a4001e08006d90101a0803002b5c0000208000d3080015d190b7500060243500004cf049800560800f53293134807808039fb001f94805408009a33b27e482561418880224080184d25af908136080757700213c82844cd234002e080031d066a20805608010c90160c4807e0802d9d013ee880040805633004c50804208037d501e21c803602ad80001eacac340012080079f00ac20802009532dd0000208006253e74001e080011980ebe88004022230000623d354006208001cf05d2c08034040218006e0800fa34c4794802a01fef80006c52bd40010,
  0xd6784005e01dd48004802587800e4080df6700018080180800239080034702c8b100140804c7f000338800c03a490006c032768000610a4f4007e0800de70011b080780810e8f0001c080121a8174008899c8c4014601b28000a0080052f0276c0804a08052bb02228c800614b7e00006369b9c000c083d4570000448066031bd0003630cc5c002a01dfb0015608450df000074803a08024cb07f710800c01fb780062030ebc0028080a9df0013ec817c080090728ee5c80ae0f16100468080296f002380800a08651f700005480502127dc005a18dad8001028954800f008002598bbd0880060801835000aa480720888f9d0000a88060cf5538007204131c00020815aed000c80800407930800b4083aea9000570801a08092a10008d480d20801343002eb8804e0804e53000ed48010080392300f954802c080010f019a0c8022083de71000420803c,
  0x24ac8002c60c35000240716f8001009cb5800080800823036058800a080143300516c80e6071518001604509c000e9dd0900088080401b01d6a080c2714644009608019b10009d080100801a350031b083568f153c025e63eea8024c03e4700028081485b000a80801807a010004e1d1f3c000c08107530007d4803c31e6cc0078080044f010584809c0da60400360803e810009308042906b940002c2a5d8001c18f3900098741b20001e10000a702a2748036069f9800425a841c000c0872967000044800c082afc0046080245f004518801208081b3001704800808008e121f37c8090080109d006404800a04bb7000bc082d30b00030880425a19f4007e6051c8002401fbd001c604568403e408029ed000ce4810808005f30e28548062019fe8001201d3440016080051579f7b88002,
  0xf0038003c08006f7063be0804003cc60000604f2b4002a080007f50fdc0805a0804be30087b483920afd0801481a7af8030008000950762788014080c3b500041080180800907112300803a08041770319148050030ddc000608037df0006a0801e08003291cb194800a08002770677108054dbf82800b609ca5fd00001c804608000a3035e5080066507fc001208764410000c081140801e6d032358812208000e50d558c8028080f709000ad4804a0801475031eb08024081ed9700102880101c7e38007a47398c0076086dda700007880720800cbb004c4480ea0802851038070802008004bd014b90800aa8bf4c000e4c660003101e47a000d40728a8003c058840002a081561f00064c807002ad44028e61179000200801c2705a9b080460800737006cfc8026397228007e3b20c400821d2bd80162080052901608c808602796800461ff434002a,
  0x812a01001358801008003a1080049d010879001222398c00920800455004a00801608001075f724c805c0bb5327000004800c0666dc001c16e2c4007a235a6800b4080558502abf0800a08a391300005480e00681ac009a1f5948007a0801e01000a2480060828c610002f88004081614500012080380b58b0000a080477d00657c805008005d169bcfc802a11d3f80058080e75500052880540216f000081707800012080d5c7000604803c0800565016c9c804608006070b344881b80939b804da0b263c005a02048000240a2908006a08000970ad10c805a08064f70037b0801a1c26f4000a0801529003138800e465df400a80800853004ff4807e02d800008e0d78d4002a08000d3019a70801e080d375000264800608a21a50000188054300000379f760c03c0805ffb000888801a100002b2203c48244080ceb70062dc802a080038f0191b880500800d81004718800a1ea9740026,
  0x20b104004404133c003a08002cf0f8a48819405aad0000404f338000c08003d7049110803e080037703812c8028c2d4bc01c41d2c6c00121d75f8002409919db000010800680ef7c00ea08a3b070000b081d2080ab9d00042c8006272400000c0498a80084080028d2975a080420803d190030fc802608172f1000130806608000b301d1dc8246044c380376080774101785c8006080088316f740803c04e6480014080b7470001608028020910004a1862d4000a080909500049880ce096468d00002c801c02f5ec009e0800223080062b010bf9012609944c005a080e0f3004f18809411ce500030080026901ac7080b6047b7c004203662000e204eb7c001e08093110008a080060821d51000294802a024b400012083578b000384801e0a6c20002604938400040800a493a8264805c03a324012a0801ad708b980865a6316ec0032,
  0x824001000960802a02d6b4001a02bd0800f40ade50003c0800b8d47365880c00800c2f0c0f18802c1353e00054287858004c0cc660000608016d9240a148012080e90b000450805c0800679917e58802e08001393f1bb484e663cff0046878318000080800305037190802a167b34002e0801acf002dc0801408b9180006d572f4002e093990005c08018df030a1880a81b03c8003a080686900090c807275a9b00030034530000e0807a9b007e4480543a4bc4002e0810015001e3080ce0c0904000a08003c700f5a0800c08020e30f65288002314abc004e0302a8001c08000650800067c02f11008c08002770800295051f690012080031d00b1748060081c549000224801014c5bc005c0806887012cd4802a08000830800175058f790108080205100aef880706da538025a080373f0011848288a4b49c01c0080384702accc800e0303f80034b9ba10001e,
  0x80719500f7cc808e0b2bd8002a14b794006008009717a22fc80240281ac007208006fb10d058804a080ac9d00018485d40deb7c00c608001250b72d080440803335005398803c0800c891141d08016ba6174000208008cb01af0080940801e4f000b88805c029ba0022c0803383001ab88012c7eaa4006e998d680046049104005a23e4b800020940fc003008067790004cc802a08000e3080025f0257b1002a08029e300266c802e325fe0000c01add800fe0802cdb01c3c48012020258000a0801877002c7c8024839d3c00e616ccc00100d1694000ce08000f10f0a3c807c053a6c031410669c00c6080150b000f288054042850015a0803eb9003da48062106f88024675dec4000a08004bd020aa880260804f0700301c800405fafc000802ae54003a080014b0b712080180800fbb034230805a05cd24003e2508800010,
  0x3d6360002e04bdd403de08009ef014e388134080028d0151a0802e0801727001d94800e08000e3080016711fe7900dc0800f670c3570802c080397d063ed880344031100012080022d08003b30097ed00261af5400004371238002c042f2000160239c4005008678dd00024480fa080a4c5003de080b401c6380044074ad00018080137b000e808034024b8800260a56940034084159d00006c801a08059d10055f08030080144d001cf0814408017f30eae088660080229100087880f6174ae4001608002810edcf0803c0801b6501765880480800b5d01a8688012080032b008b148050082302900009480160800655002fe8802c50d2e0005e0807aa10198e4801240e0c0000c1f46e8000602382c005a27b088003c0803145000570801a080ad650018d4801c60fc3c002006651400100800a750641f4808615b4e8000a0811f510001bc80d80b08ec006e0581d80012,
  0x80e46d000d348018068ce40028036534001807b57c00903b6454004201b5a0001e02eee4005a0803c5b012a50800208c5a830000148004218c1c00d808005b301863c8266080025704bc8880b408001f70aa800c1b4c43f38000c056e8000240800665056d18806e0227e4001008267e500006c801a29d808000a0800dd301bfe4803e08037750649a8839a43229400e008002dd0bba5c80461f54f8000e3be76c002804f44c004476bcf4001c53cfc4006e093c8e5000010801e0806a3d003f8c80342304240012080013908002d703e629011008004fd003db8826e08004cf23ed7c805c3488e400d646ebe8011008001b1253438800a0809d3d00030c8014083f95900017c803411481c0038043c04002e08023c5001e18806e82586c00460801999000f308036804f9c00ae089fabb00001882006dbdd800181087e8009c,
  0x8047ed00567c831e085294b000030804a0733f400300808357000514803608018d7000d308022051d5c00200834dad00008c801208001d3db5468800c0800c9d0e62d08004314fb8006e08014e73222a480300802605004f04817e0800611049bf0800608002b314105480cc0247140006180000b6273c0803210d3bc00221f504800125aea84003e554ea8003608001df01ae9c80f4478e9c02640e5b6c022a31fb68014a401e940048080122900247c802a08095b9000e50800c035968007c08004451543808038080766f0001f0806405cef8001a04a18c00361889d8007c080058f154dd080b46053580042080042d379a7c80120810391000120800208002e35b1b6c806a0800dc92f9928804a0471a401aa08002dd05a0a0824617bbc4003408193310005c4801216b52800420869e270000848074a9c51c002231ab9800480807c07015e2880aa,
  0xbc09080048323fc801360800de5204774800c081a50f00105c80781a517c001809ba01300000c8014521cec000c08007510de044803c131654001e0805b67000370807c3802680038022cb800ee0808d2900039c802c02ee94001208122c9001310800c0849475000098803408004eb0074d0812808000e3328a2081f6080517101ee7c801a0f0080050252362c0084041ea400e6080f8d1000c88800c1dad10000a08027770044dc80060858a230002d080624777ac0034080002911699480020801ebb0029c0801c080860f001518800808012473c4108801808017770063b880461a801400e40800d850096b4800e0801e07146c188072338ce400220800e59001530808a0804d0f005514800869359c00840805029000bcc800c08004ff011074800a0800f4f0336188014d50d1000640811da7002e38803804e4b800602b43d800e40a05e6b0000108406a274dc006c,
  0x802d890015a8801ecc7b9c007e083b59d0004b080aa081708f0006f481a2098ad75000018804805c418007a0814a010024dc807e1b1708009a0800463184d948002573940000a66da0400cc080413b00113481649b07a4001e0feed001fc0ebff8008a08018350354e481bc7d4a5c0086526780003c3ecbe8001e080335b000634800c02b73c001208001a300e930805a01a674004208f7b800824f81bc0096cfd4e8004208efc0500003c810817741400d80813db3000a14823a0802911000870803e2a3de4004e040cb8003c08bc90f0000a08040269be0000e08171b90001e4802e0773b800181f32d800140800e4b015d30803c1331a8000c78050000360388fc01b40866bab00003c82d80805f65002984806010f0c4005e0803607037800802c08022db0008f8801e12ed440010080227500501c807a,
  0x8024c50932f48012080031305c6e8802c0800eb90050e0803c30b288002e08012bf35dd7480aa1c8dd80036052f7c01d416190c006c0801693000e74803a080de190041b8805c08001bb7c98e0800c0803b39009d18806c0d3e5003b40801e2502f548838a0be386d000004802ecf1ae80090081692d0020888018020fe8000c047c70000c04d688001e0c062400060800aed108bd0806e0359ec003408004434503e4801801bb940038c500e400040800223011a848018703194003e080337f0009888136b8bb7c0048080121d0c71948006300990000208057ef000a64800a023f28008008010af059ca880ae080299b001ed480160800a7b00213080e60830fd100077c804658be28001403839000a00b253000ec0803d33054d5881fc080008b08002ef08040100fe089367900007c80ee080045dd5397880c00804a7d000558817001a3d800301950680010,
  0x808131000838800a080365300042c805c0800233042464802801c50c00480417b400f00801c3304ca64821208001390108e8801e08008e1011fa4803c04b7ac003423730c004e03b130003c08001e78be19880f808002bd0177c8801c07b09000ea08001a30289bc8024086d223000054800c0800af302c40c803006dd4c00188a5cc400420803a310537d8801e12662400900ab33ff00000c805cdb5d74009a0858bc700012080480d3770006e0807a110006a480cc13f6e4000a08006bbcc3438809c082825f0000f0808c739948010608177df0009fc8038083054b0004dc802e0800397299220800808003a1062810808462ac08009608026dd01db94811e7d47e001204e5b20046e3626dc00783b850c00a20835cad00015080ae080afab0009fc800c0805761002094800c02103c003208001a385dce0800604475c001808016d905cad4800c0b48140058,
  0x2c0a24026409887eb00000c802a4cb88801280804a39001dd8801680ab3400020800c732ae578803a98958c001a080148d363b30801e2cc534002a056720004e25bdac0004026b2c0096088b2250000308174080fc370003a88038080013311613880360800eed0107a4816c08006fd01142482ee20b7e800200801c1305bf1880300702e800063d7914002e060f900008217540000a968964003808024d7005314806c0800d03032e34802a25c2d002746aee2802f6047fa4005e01b000001a0360ec0034081cb3b00032480500807e41001ad480166673680090123fd80002080125336ffec80660806b41000448800c2df13000281b48c0003808394750000508036080fef30007c480103d6cec001e5d04f800026a74d4000609fabe5000008816081229800967aea04008008077e100e354832a,
  0x800bfb1f3e68812408007550027c0804e520be400de01cd2800060802eeb065acc805c0801c8b0f052c804e884a2800c075c92800589073380068081437b000308812a08442850002f4800208aa1000040800a93029b3880ba082c7df00009c801e271ff8000e238f2400360806f79004c1080300831a1d0009b085b8081101d001460814a08060e9002d5c8006080151f0075808040b0940000304b1260007e080266900d5e480020800101a056e0800441ea58004a0842e5700010c80280812f350015b4804808032b7023b2c800c0801307009e4c80021f7dc800040ec10000d40806d39015bf8805408002091d2c308010080072706d830801208001fd58aa24802a08187f70008e8805008019db00192880b4081aa110003708126458eb4037e08201bf0003c8802e1e01bc001859100c002a0830811000168804e093835b00000c80020c9428000411b8c000f638c5d400f0,
  0x800bdd003f6c80300247a4000c0549b4003c08005bf04353c803608001c100844880742a6140009604696400ee100368015e080305901179480160834ca90006f080060eac5400480e72f4000c080603700810c802c0801d211075e482164181a800160a7c7c00084b0134003a0801c8d0007f8804a0802ea30027f480c40857d3300012c837a189f9800283946f8000202f264000a080029358677080960800b7b001d64803001f2fc0020b2742c00420296e000e808001e7011c10803008006b930c75080481186e0020608072c7000224807c08000fb08001750370d5009601b4b0001a276e2c002a2141480004c4e2a0003c0801afb0008b8800e08016db000fd480841ece2c004618382802de066afc01e4081173b0038dc804208005990029708030065b50001a081254b00059c800614ef30001c080435700076880c8,
  0x80057700364481c808026c31048fc8214080004f126564802a0800f6b24d098805608001fd08f6ec80e8080d37b00462c80bc080063d00588480d60811b67003dc88086d983c4022c40b00c0090127d1c000208ae881000050801c0800905008718800608540d1000234806802677c00ac08447830004ec807a080eab9001d30805a0d27dc00283bbe3c005608006d39d6d60801008000a30800265100b0100080835dc50006d0802408005c90029a8802e4100c40024899c3400f8080032900739c80ae07b878012c08058270042a0825e08004ff0096bc80b4080035500d484802e080ff8b002be0802667e0ac00280802ab906e9048006080003d0f92e88024087d3d10000308072080038f020cac803c08056ad0037ec801e08009ef02dd38805c080003b08001190a712101e00802069004ba080521ace8c009c0800b03010a3480480800eed001a04803008000a703ca5c809c08316e700005480124074d8009c037f80006e03f2ec0010,
  0x801f7b002640802c0f61e8005203e37c017c0315ac0204a603c4039025cf34008a0363d0001808057c50288a080360819a3f0016ac80a0102984000ea49578001c080004309f0608002085d8350002a4802e024600001804ca70006602bdc40042080002508001250aa2810012080102b02d804800c0804111000b7c8012080e7670004e08078171b1001884849a001c0080006d080037104c2610056081235b0002848010cfc09c001e080125f0fe088802a1a64b400300806fbf00990c801e0869ae5000168800c01ce90035c081c9af0001a8803ca6fa2000fc080049d12d02881500a2328008a300604005e02086800022706ec000a08002e7080051100bbe1002402d168000808005d52a3f3880d2080002f08491c802e080013d0a9a2880f64b50dc004a0b0fe41000008802e08008e9011f9480360a2fc00036080046900600c801e080201b0036a8801a,
  0x2c4300008080021da77b008046080059907cfec800c15da7c0002080110510da68809601c3fc00580801c3d00174c80600804025010ee4807808003a907d784811088e2bc00f008125090002bc80528a271802fa0800071080063d03e1b500e6080536300c068801c080031d0d82d0816408023e300261880ea08001910190f4800c08da3c001c310734007e8e8fd800200daae800463d66d40096080015b010590803070179000a27f7394001407bee4000c13fc3c0048021664003a18313805c60801cc9000eec802241e9c8001a72d3dc001c093771300000c805608008f902df80803027b56000be0803229011784800696b118003808006a30fd7a8801201d51c00c608a3b4d0000c88004080644f000b70803c8f07d8000e081ffcf0001648006154b50005817226000b62ee904022c092f0cb00003c804801eb940006,
  0x8294bc002a0809c9d0015b880300800097080030102a339000a0b09ac009808030290044fc808408177c70008e48046080095f008b50834443d7b802a40a00e001ee3cada400060802a9700131880062fe2d4003408001c978888c803e04e9e800362eb0dc0088079ac4009e08315670000d0808a14529400160800b2d0e60708008080702700028080a2154cfc004cbbcadc00240800e211a0c648056080114714e8d0800a01fc5c000e965f80000a0bbdac0006362220000c8bb4c8005c08042f1000470800a0801c8b02fed4806e0800347004ee08010109c80003c01beb800b4150ea0002ca574d802ca080074f016bc4827608009258a197880a0a020d8001e080108701056c80360d206000327208ec000a0803925043f68802a0802653009dd480140801625000c3480940800b9b02205c80060899de70001088006080049d01f014804e,
  0x212a00014080037710d6c880640820c530000f0806816d0e00006080aac00a8144e6c000a08058bd000930803e19a8ac000452ce3c0090ba5fac004808374cf0000b480801b4d4401420807a230036d8806e0805e0d0006f4859408531fd00002c81c20e8270002808003e503726080d4080033d0435088028029dd8000c059a9000260816e7300233c803a080032b080038f007831000208009fd0062fc801e03151000340967a110000188012364b24003c0801d21001c5c805c08002ab00bb2480100804717002c34801a08018f502b6c080580800137142b30805aae417c004ea6644002a82bf39000a0080c5d700087081bc083fbb30000a8801a0249140016080018d054558803e080c3d300094481201a9b8400a008008bf03c42c803c5f820c00d233594000a8191a90002c36f7d800400ad448001e026004001a0809275000d888036,
  0x18260800180803001000928804e08040870006ac816e080b23f0007a080603603a0001ebb13fc0028080912700318c801a03e8a0000c7708e800580801025008d188020080074b00338880dc080004f2e07a0805a1ae02c0042083452500004880240505e00012ce05d400aa080009545b55880f62615b4002a080016100b7e8800a03aee400540808003000edc803c08023e30593c4803c05130c003c5bcf74000808021950d499c808e0818c6b0001f880120800a61009264808408218b70000cc80ae08001fd04c2f0818c0800035080017f7e469905a0080fe9b000b88800805f588002407f1e000060ad8ac004c0800d870b1d8c803e026d80003c080052703ad48802e1125b400ae080164f0236708062039f1c00181f885c0030032cb4002a0800779020d0880280de618002c2a6800002408072cd0003288030080133741a4e8801608019c7025bcc8006,
  0x80654b0004c080160802113000a8c809889c80c00120803d91023b408022080011b0768fc8024080743901ad2480660800e21001128808c02dd10010e08018430074ec825e0ab5a80522086fb4b0000d4802e080024b008a18806608415c0002080052910c888805a0cea1c006435049c003002fc4c001e08000c102553080440d011801085c7ae800421f1074000a08004fd0123c0800e0897b2900004c800a3a41300008080006502c600801c08075a1010fc8802408004cd00b280807e36081c009008037010026dc80084bf6d400e2080004746539080360805f350045fc800808030b900aec4800c0808423007a74802808007eb0064d480a8086f62900003c8008404824004c48327c029a0b56800026080044f0233e480160830c7f000348806808046270069b880422cafec000a0800da3006ea080ae0994e4b00002481a0076fac037c804f84001444ce0c004e,
  0xb1a660002402caf800a60802abb003bc480f8c0e6ec02b208000df09fd28800605d6dc0076537a80001208446050000b4807808000970800355021535012608000c508005d5027de100fe088f34029a080787901aa10806a08004cd09bb2c800c098e69900000c801a080051b002c30802e08012cd0028d48018412a34000208054550134c08036080017b4af2ac802e080005908001cf02fd79005028935800220800851007254804411b39c000c08004e152c30c81140801b6b00251c807008013f3002934805a10b078005a080452b00114c804e1add08014c0e395001840d32480026169e2c0004080049302eac48030dd6f94000e0800d85089f98849605b71c007205cad8000c085a7a50001508030cc0810006608049b50072fc80620802cb7000d60801217500c001208065530013b8800c0488000028080370700b130800e7a8a2c002e0b7a98002a0244440092,
  0x80b3e300261480240800059080009d329d1d00120f75b0008408000610800067033b0900180800293112a68809a03174c007a0800be127a8d083a00dacd0000c802398000c070b0000500800b990354a0802448837800c0068d580310080049d0074e8805003c5f800220870ad100008480560833fad000868813208092ab001b1c80ee0801105001d288024bb74600024080413300b928800808add80004080d933000c0080240801613001788800c0801fbb0032a0803e03298c0016080009d02ed288062a17d0c009408f68b300003c8216b10420004a0d051400160801efd0cb16080541a4858000808045ef000388801c02eef0008a08002d7495eac802008009e311cd1c812a080059f0c8838822a059a340178081849f000204820c3aa954004e08001fd01a090801608021c7086304807e0800449028ae880500801aad1e1b38800408000e500fe40806c03e238002a1a6124001a,
  0x6a6a400140801fff00bb6480360812db5000170800c074608004e0800f95002cb4802e2935e0016208024cb0060e482a04f1604003003e25c00180805e8500291c8024080064d004884806e4abf48002e080001d30c7ec8026072440000c0484280004080048b9baf60801a022b04001208124cf00111880280800425011ec88044091cd000a0081948f0011d08050080006d1e90b080460812d550001a480a808033b9001e84801a70da800030042da000280800139080016f0412b100420800b9301260c800e02d650006408b00110000a880203b22c8006c08000e587ad90808810ca4003120401ac001a0b63c8004e80935c00060bdf4000580837a6b0001508038080074b00e620823e04425c002a0836ccd000150803008115270005708024080016100c588801a08357a100011c804601ada8004a0802065002efc81320800b8d02d950803a0800c11a013648020,
  0x346c680038032bb80058080312d00b5f8822a16895c009c1b571400520800c9131c8d8802c93a190003009460170000108178080008b2c97608092082d2e100012480720803661003338804250227c001008009eb2c45ac802a08000c50161a08012080095900cabc803c0f4ca400301e687c000c08015b5007134802608009f501f8808018303eb001b638a70c003a081f2d700009081fad8343c007e080002b08000b5446d810004080122b0012188018080556f017178802c080351d0230308034084549f000048801a08c37e700001480fc050aa400ee060180014407c84800081368b8013204d0ec01783ca3bc00ba08003970122a0804a074fe4001c08007510024fc801e0807577001578801e080006108002510261fd002a23cdd800f809f595b000008805a0dd974002408002f508007b5006fed002a080327b0004d880460818f6b00029482c00804be300086c825c0800ce300fbc48060,
  0x800115013e48801203d08c000e0257a8001e98fe24000a0800e75011e3880783f610800800800269029c98821a0807a5f00080484980885d7d0000cc81c8086fbef00003c800e626888004c08008a51d99d0802c0800d8143a3f8802e0802e1f0020948008080038f006e6c8054086c28300002c8094080006121a8cc801e28a820000c0802e93099198806e080151700121c801e039050006a6fb8bc005c087ba4003008014b1005c14804008006650800859002cf5003e08a22870000b88012025a0c003c6b3d7400123acc58000a14d8f400c00808717001cbc84040800ceb169784821408040b100203480080800a13313724800a080038b218d60803008004b1134940802c0807159001538802a02f3e400040376d4000e0c5510001e081642f0000bc802808019b107dd3c80b00803cdd006d5480100804453000ad483985fe3c4014807b4ec000208003d724b860804c0858fb70000788018,
  0x8003ad00f73880120800b4708382c801eda86380006080f8d1003594805408031c30033fc8006080fb4d000c1880420b26bc00cc080568f0071c480ba08008e11c7cb880e48ed3a0002a284c9400c808009f5af9ffc80280829e3300009c80240804645000564816808001b700f74483e01a77fc009c2d068c01aa17787800046d3740000e0f665c00e20f5a60000c181848002c2e7050005e01f50c00a403835400060590200052166fd40062084e08002235667c00c0080169702190c80320800251d1c2f0801c080023b2004a88062080228700ebdc81de1db068019a0800c5f4eae14825008046030003848134bb2e6c019208003b308006830071990004080152b02c850803001eb70002a0804f9100476480080800e2f002324807008004cd0202bc80c2080cdf1000688809c01ead000122e4bac008e08024f5031ef080800800df3023930801c,
  0xe5c800132080035919e2f4800c08057130022a4801e0b011800140800e9b0161608024073b98000addcdb400060800e59048d68800e080bd610077cc8040073e3c0012033a68000e0801d2100664c80240801a2f0610e480040800209037d4c800e613bd000240baa8800900f37b80054080146b0c2da08576080014b0a963c800c07483c013806542c001e0801aab002830824c8665580058082dbd50001688026d5fcac000402663400de0801b55007998804e0adc04003c0827f9d000edc800c79b08400540800773104a2480060804d0502374880128f16fc000808001370ccf4c80365b93b8001c0804dd7000c60801208118db000a8c80a89eda8c0042720f18006e057074001c019fbc000608000fb0f8da880200801d4b003fe8801e4b510400160802467005a60800c080f319003108805a098c6400140833b590002cc800a,
  0x299c80012080095554730480228c2d70004803c840000808000f108002230211f10010080a0b7005a908006d426bc00920824f530000a080ca2e8654002a080136d0112c880d208018a70065dc817c08009a3b5c3ac81860800d5525dc508006080440904432c801c08048b9001b0c804a0805e730030c8801203ebac000a08000b308001010189c1006c4dab88016208003c703e1e48164080486d00640c800a7cabf8031a3c7a14008e080098f0064688030035d4800140d9e100010080020b0fc150803c5e4808000e01f024000608222cd001070804202a5a4000a080064d579948808a08002335c229c80140806781013d9c8028052f8c001a56139800480800aab004a38807c080518f001410801e02121c00600801ec713e3cc8002052b50006a0801cb50957248054388194006603bf5800240648c000ae5354c40132765480011a0800595002ab48066,
  0x1580c0007e05dc4401c80804a390089ec801208029d5001f30800a080013303e67c800652ba50005c0800313157c788028034a5800360805f5700069c8018295014000c080038f080055700486d003003158400020b88d0003a08000b5018cb4800649acd000427ef48c006c082713100096c8086080a6df004d7880a608008590135fc80d408018711ac1c480be25e01800480800af100fa9880200805a95000ef882f20800cf70e2ddc8318c89664008a0800599058b00800e08024d700073c801cc3189c002c17fc4400101f656c004a2581a0004c08002510083b880620805df100d114800408703f30000fc8056080139f02fbd0801e08000ef470fec805404bf4c003a0315d8002011075801600d5828001a080147102a56c806c0dd26c00fa080007f4647d8800e030a3c014a0800e95012758827408001eb00ae6081d008018770cd90080060b9744001e,
  0x800d2b0a1a10808e080016f02699480d20801c55107d908002cdf69c001004d9dc003c1790dc00420f243000ea07248c008c1ffd0c013807e8ec01ea080201b019e608086080955d01185482a6080101f001ee88006024f74004601e27000ae080337900501c80020804eaf000e50800408041930006a881f4083bc7b00026080424c5094005808003971bc7d4807a08191710001588064ba5670007e080008904e264806808220af0003ec804e290df80010536a18006611b3a4005a0800bc300d18880361e55bc003c0f8d0c002c0800097b1431c80060540a0008a0800dff029a1483c60805ba302d4008022b193e4000811c0ec00340466bc0030085682100012c8054080c37f0048fc8030080017f00af2c803208031db03ddf8803a080067f006dec804808000fb01d0948002063cd000f408057c5019908804208107a10008048026080092f9d52a8803c,
  0x3f6a34004808002a50800511005d5d003aa1e6500048041dc00012028efc003c2e6a6400720814e7b001bc08060080001d08000290c43810006300744019a6c2d40053808001a30845d0802a08014d501425c80080fc8b4001e01ba30001e4cc62400e4081e71f000f5c81bc68e4fc008236a2f0002a0800233702e94801401fbf4002e035ef80012080004708000b50380ad005a074a000006390ce40044080d0a300021480760800fd348fa80803208012df00517c80220801f51041dd88068080d8290001788022080f689002c64807808006b91e7914800808029ed00f6f4811849203c003208004cd0601d0831e0800bc308203482e801c75c029a030530001e0a44ec00100d36a4001a08008bd5770608022a2aac4006c08064f901062c806c0722f4000e0803e11038e308018082f600004080074f002c2880120801ac91334f4803c2311440026,
  0x812be3001964812a080566b01c5f0801a2140540022082c4a1000a38801a63e47c006a2d87f0009e06a6240052b3b9b0000208073c900daec8042041998002808013c3058c08804841a0780062080134f4052e480ba65bc70011808002e3008580811c02dd8801ba081e5cf0008348044c93d4c019e0808eff00bf50812a08016f72536a4802a08c80bd00001881b604b294002c28546c004e14d8a800161bde3c002c9b0eac00463eb69800680802ff500c368802e0bc514002a0812ccb003228800205db8c004208004ff050b10802a69b1bc00b20943f8003c08037c9000fc080ea08017e90710dc82ea3d68080006050434000a08b4cc500001880620d7314035e08003a908008ad0047e900380804c93001748809408566290001208050b7be40018008001b1080026b03e2c1009404e22800202100680030080097118d2888012,
  0x3a60001000800017080023938b80100f22a3c7c00b40800199080035900f305001c080db430003fc803e0904000016be85c4001e080c3170001f8800e08110c9002204802208672dd000138800cc6eca00014080319101e69880dc0829a890000c080a8520b3000985e9e40000a10de74003c08016c300df448050555d3c00643c6fe4001204906800080953a8005a05a71c005e0a01e800aa080025f080026900d31d00720802813019c708034798df800980eee380076080710501a78480260800329005c208028080005308000710a98f100b608022b70031c480342cae940048bca11400063dcb6001b8080099b765d90800408001150111a8805008110c3000ad8806c0801e6d0757908046460254030e0811291000128810c08029c300ee5083a2348e7c0014080854b008c248024080285b00557c809008005cb0027048052080002f080010f0b18e90006105324000e12a1f00006,
  0x86c19d000024801e080184d1f5600805435f808015208004697f042c803a4bcb400018080116f08dd50804409518dd0000288022d613dc00360800dab007638802408004fd6c5b50804a06b69c005419a7340030071f84008a08002f518cda080ca08005a7078c6c80e0044cbc01c01126bc036e0802cef00659080f403ffd80008080089b0dbe788042cf4da4000a0cab6000540811cff002778801e0846c3d000444800c845664004a0802a8b007cf0800a31c1dc000c086d64300012c81ee08002c5029708813001edf8000e08533a700009480e2067de800a20803401001194800e080dd15001eb880045cf2e0002c16f348001c150f90002008397490000d0806c087563b000028801601fe0c0032025bf8001228846c0016026cb8047c3fd5e001ce0800409095c74801208008532c5e208004080163d01a5c88054603ed00038,
  0x800c0b0023c88040080545f000918802608240bf0006ac8030063074000a1e8598002c0b59d000060816a81000b2c80300801bf700505480160800ab582a2f8802a09b8440026059768001203e65402fe08005d5006498830c0b5b600008080004908000892d77910024081c50b000838800c080024bae23b08028080062b029d60800203b98c001e08009c7009820803a0800cf74620e483de65dab0006608002e7080044900b6050020080715100ed7c804c08cbc5100003c80320801d75009718803a18c8ac00200c897400360850c6b0000388004082146f000180801848ebb00080080c941000b90801e6631cc006c15c454000608632a70001f0804e08006790293a4803008003df0082dc802a01dd200102080438d0006a4824608045d900dc30818c05e9d801920caea4005208038cf000990808a080019100ae9c802641f750001697200c0030084487f0004bc8128098157900001c807c,
  0x80045513823c802a08377290000a0802208025cd0042b480360801343001110801802b2c000141ce1d800ee08023e30007448264080a6c900a55481340d3e8c0064064974004aa4b03002440801bbf0d9c98820c08078dd001330800a0518dc001e0270c0000e092b43b00001c802e08001b10c106880060800f253c501c800e0264a0002a080135d02cccc805821e00400f20801e950008488048080569b0184d8801204af24001601f96800240800295777c308072574f8c003e0801e010233b082920b8d040066080004908000b507e2410038080259d00e650801608003b909ec7c803004412400b6d952f8001609c62f700000c8054132a8c00020800161188080800a2277fc001211f4a8001a3255bc0060083da7d00026c801208005ab08007e1003231017e08002410b84ac824c09bf9401bc08119750003cc8030091163700003c802c48221c000a1ba3980038,
  0x8002a5005ec8803202520400040f72cc00560811aaf0045508004080085d33a5d8808408030fb0050a0801e080014b032eec805c026744001e0806b9f00bad08030080017f050ff0801804ae6000420821f190001f4801e08048cd01dce080340801ddb006588818c08000a3021f60829008002510221c084aa3da494004608002e7ad15a080020800c073c54ec80a8051f1c0042030cb8001c080040701c7708006080006b26e17c808c1a425c000a154548000e0877b2b00010c800a1fb318001a08003b9012b84808808011630177fc800819e19c00342f3fc400ce2e04f0000408020ab097bd8807808017b9024558802c08008cb02c5c081064d77a403d8883944012c215fc400c6039ea0021808000ef07b3108072080046901f6ac8012257f38000408001df009ae0803808014e304ac90801803b1400040080015d018cc08002080010f08001d30a661d002a7549e800ba,
  0x800f4f0b12508270080700f001ff08004549f180038050ab801aa08023dd002c3c80585caa7400060844cf9000108801a03f514001c0571a4001408094e100057480346eceec0024049b9c0036091362d000018805408001df00a4d08104080010f055918808808054c501a6b8832a16409400e0080136932a56c800408004d505a24c800802434c000cce7064003a08009fd0302a080b608038dd00a414846608000c7019608803608001df1197e480380d89a4002e08002870071d08008080539f00c6a0800a07c1040006080089f3723c080320802d6100a6fc808e081ef8b0012c080620835ac70005e4800c0222f4003c080393d002b348046021a200018122d90002c0cbbe8007e0801ba70009dc80900800cb90076c4819604bd500128ca6340002817601000200807c31002950813e0801cb70040c48034a2ca5c005c1e01fc000608b71270000288040,
  0x801733001cb0805c0801b2f012548801208020ab02d85480b8080085d00383480120802159002ee0804ed4a63c00061a3a48001804cb48002cd6b3b00052293f34004a02ba68002a0dcc6c000a08005d110ea508032080ba6500454c812608b8bc10000208180080083f001ca082f4082847b00033880a608028970a8e1c831408005db207f44802832c42400740508cc0060085d05b000064801c080018d016e248006489a3800720795e40006a0ec780030080b3c5005bf88030080025f050b68806e08001c10b782c80486fd2dc0012080008322c65880e811563800c608001b70bc55c80cc0904b850000248056080b1b900674880360808bd9006d8480e406d37c02f801b9e4002a080138b0066f0801a086611f0002448066080006d85d41080342aa9c8000e0ad7ec00a6080127d003720801208c01c700006c803e0872125000040804e34ad34001611f5980104,
  0xaa405d00000c801e080017f08004b102ba59003608012af00479480f20800cf10021e882083c64c802ca33477c004408010a51efaac800a0800b47005568802408013df002070803e080031311024c802a0726400010108de0007408039e5001aa8800a08001610a70dc80680830005000074824408004c7003504800208a927300002880280ed1980012080651101409480422a471001c2089e72900006c802c0fc55c000608013450089188004080147121726080020801bd7003fac8036083676f0003508010180000d693750800c0803c3500e0e8800608043ed04f3748020085017f0001cc80d20277b8001608005db016fd4803e3906a0004e085ef250000c4803008510050000dc803005290c02d0244e8c017208001191329c0808c023ee8004008042b5010f38829c077a1001449d03a800280c052800140a7750001c08024af000a9880240800409005010800202272c00d2081a357001888801c,
  0x8002f9019cbc8032d76bd0001c0800529003858803c080000d08001013ccba10002d304b40028080006108000e503672d0012080051b00b95880560801127013514803608024f7043790809a3ae18c0386053090001808003df0596208028513c3000020613b40030122c5c00702586cc000c0803f4103e43c803e0825f070000988058084f35700004880920801ff3016ed4820a43b610000408022bd0028f8810208025bd005724800807a8dc02a006dbd40016081008d0008888006100002908000c705dffd000c04af34000208000b304a1e080a608016bd051c84804808012c1000da4804e080832d00034880a401fa6000885ba310018e0805afb00658c827c0227fc013e8dc1c000de026dc40036c2ccc8000a0822da500006c80a208070cf00ec4080120580ec0042080083f003678804208021950016bc803e081183d00032880f6488c7400b80a66d9500000c800808011ab01151c8004,
  0x1da6c001a067ea000340f36d8000e080046300794c8064078f2400264c1ae8003a080007108003d702153500540876bbb0000fc8042b284c8004e1f4f34010a2c4d48016c080006b08001375d4aa1012e07f36400fa01eff0017a080e6cb000b4c80683c9c64002408001c908001eb015d6d014a0f9170008808002f96c9960803615edb400f2079810017e081c06f00018c804408012cd0020bc8034681d44002a08000f1b87670806213be8c0066dced0000a608007bb387264801214e7d0003801e4a000d808072e3000550802a080055dbbda3480ee080038f399cc082840802c93080ca8807e08047e1000d34810202b7a8000a08122b30036cc801808006a30090fc805c08049030005d4831608007090390f0801208043e100579c801e080af6d000270801e080bdbb0026dc80966b476801c40d9ac000428571a40004080060d01ab2c804e0228180012,
  0x8024cd0077908052080305b0008048012080036d104bc88030054858002608043330040f4807008010a3039594805c8282cc0136150e5802d00c8f5801be2912cc014e282f60006e0801dd7034f3c801c1b3a8c005c48467c004e438b18008a0800509080064d0053a50160080002b0c669c80c608034130012d8800e08034a501ca44801c059a9c0054593cf4007e080031d008ca0802c3b718800065b6ea400540804f6d00136c803a080635f0008a08008100002592f77080ae0272bc0010080032b572d6c806e10dc6800580946a8500001882ee0806bff00ab0c8014031fb40052033ae0000e080100304e20c80c60c3ea8004608009071439dc80240800eb1003564813806221400440903ab9000034801008008bf3da724803808002b300c8b480660730700192080139f000e8c818c063ca4005ab80ba00022042e1c00600c49140084,
  0x87fd6f00007880020c3c68500000480160801c4b079ae88012095763900000c80080a2f52b000014804e30c35800840816b830001908066660ebc002a821c30003c6377080028224268001a08001f3451564800a080025f02f3a080120800e1d007284829008000b508003470c6d9503e81142f4004208065390044e880200803b7b0137088178080677900ec2880b0080226300eac8804640b8f40018186ccc004a081a97500080880760844a400f208000e308004eb0349d900600542a8002a08017f300114480160bb6c8000c0809113000cc0802408e2525000078800e0c488c001ed1842000129fb3a4002a0801d63179e4880c60c160c0166080217301b3f081767ec644018c082bb07000794807c01d1cc010a036ec0001808003cb0098b080d809f2e00034080061f017508803c080027706fa8080d20a87bc009e08033d300c3a08022080023b016ac4801e0800c070cc1e08008,
  0x53074017e0801093065a18800eb176ac000a0800b1101eeb880142d9d9000be2e086c003c36c8f4000608036ad0031b0805c024088000a05f4840006023da800240801bc505be9080260813dc5003664801c18000050800065aec75d003c08cc47900003c803c0800ad900e13c81c216f00805d2334eec003608054f7000568801c022c50007808162230013808050340be000121215ec0012080501d01e728806408974bf00003080605a2d9000680801c8d00ed40811464ac48007e35569c00161aeef000121fe8ac00147c408400160803a870033d88006081de6d00018c800608003c71111e080122f1c0c002408000c105facc80021411d0001c080d01f0027a880140801d7d0046d0803427dff805ac080763d00513082dcc5f448000e082c3830000c4802e08000ad044ee0808c2ec678004013f72800c2cfac540076,
  0x81212500066080388405b0007c02dc48001408187570018d0803a0281f4000e0800e87177100803a090fde1000024803006023400140924d110000148052080082711dc60805070dec0000c080f8dd003fb880c60800257016f84801013fa7c00140f083c0006a5e9d8020402ddc004f037326000120473ac00063436b0002c080810d000b38801c081fcc10005a0801e4cbe7c002a080e7170003f08030080009d051450802a08000d30800107013585007a08003fb03c518813214fadc000c0803fd3001ed48024,
]

theorem S0 : RSFrame.seg 52999761000000 52999761997972 0x410400000110504114000115105001554411155410104554504144111545155015555105545515555555555545545455555554515554145555555545555554554515555555515155555115555555555555545555505155155555555555155555505515555555555555555555155555555555555555555555555555155555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555545555555545555555155555555555555555555555555555555554555555155555555555545555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555515555555555555555545555555555555555555555555555555155555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999760991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52999761000000 52999762000000 52999761997972 0x410400000110504114000115105001554411155410104554504144111545155015555105545515555555555545545455555554515554145555555545555554554515555555515155555115555555555555545555505155155555555555155555505515555555555555555555155555555555555555555555555555155555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555545555555545555555155555555555555555555555555555555554555555155555555555545555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555515555555555555555545555555555555555555555555555555155555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999761 * 1000000 ≤ n → n < 52999762 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999761000000 52999760991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999761 <= b) (hhi : b < 52999762) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999761 52999762 RSData.cov b hb hlo hhi
