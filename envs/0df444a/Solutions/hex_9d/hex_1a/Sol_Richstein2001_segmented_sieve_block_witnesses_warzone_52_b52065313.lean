-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065313
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:02.999387+00:00
-- url     : https://prove2.me/submissions/b4b2f9f4-9721-4297-9467-05c6bba64393

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065313. Every even n in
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
  0x38f4a400600911a0f00001480720803e6300105882ec088c71d000030802401ce78000e193b2c000608034130293008034da9aa8005a08016e501e6cc807208001eb02b5008062080015d01498c801c080004712a14c80622117c0000aa5b754002408047b100d62c805a080121f118ef0804e08030a90006fc807a9bb2e00006932a7400782ee58c00044e0984006e091340000a0fc53402120832fa70000b8811805a67806a810d568001430ece0002408001850249088006080a829005dd48012267e6800242f2b20002e06255c001492d254001c08002cf023274806e0622880028080317f03dde880f00295c8000c0812c6b0003c0802042ac00004208028df05023c80101c056c006815be1c0022575a480038083ca9d000238801e940fe4001008005ad00438c8008080a291000674805803f7141622,
  0x4c86c008056be5c010c1135140162d16f58024008004ff00c5588354080003b115500801a08030ef031a3c817804ff5c003c080009708000ad0bf88d003208003df017b008060080058f0062c0805808000490d87b0801a08001a30338e48006080074b006d10803006daf000241afff80006081f18300044c807008af9c0080082f15b0002e4808ec61860008a080010d04932c804e02a2d000920819f2100018480120354b802f80800c77037f3880da08003771d69ec81de08071ad017b0880c208000b308003970141ad004842e9a400a6190ed8000c0803661003bd0803e02bfe40006080274d00156880220802405016f748008080ea350001e4806c08029e30037b48192080679100cbf8800a08007cf00588c804e0800d0f00a93880ae044d24003008000e3029b8c8008033964009a08003050a21f8802c0801de10015708046084642700005480b4081004900152481fe08035d501fb0080fe0892d4f00005c800c,
  0x4766c015408055e7020c4c802c0801c3d0594bc801208003cb08004cf005e31028808009f57e69e0830c326c98001c167cd000960800dbd196584800608ca1fb000018804a080098f04765c803408001af054eac804a080017f08003b9041a59006a7606ec000299bd700046a0c4c4002a0803e81004a70804a08001eb08a3c480100903fc00500811c23004ab4805e08000430800283055bc100a2080014b113424800e080af7f000ca0801c08002b305f8f88038075368002208152a100054c808c2d770c031e0809287000320850a080286102312c80b84115dc000e5800002d408cac04ca11d680030036be8000c0e4690004208211c7000564803208013f90c3938800a6d0d94000804db3c000a080091d00a950800e0813a5700028480481df2c4000a08152d70006f080083f3b000028027f900008057260001e08000c731ef348054080179b00127c802e05a1e000800af160002e,
  0x4bd76404920d38d800140800047097d60800c080ab890049788010393be8012c0800e8f2ff070807402ff980010080035501ba08802c0fdc300018080c433000c4080181d23300010023c70003e080245f00a4ec803402148c00120800c11286f68800208889250000348034113b440008730e2c002a49b748001e0f8c84007208002dd07abb8804615eb44006008abb5f00002480560801aa7001180802a085342300028483040823c8300014480420ac26005e8bbc2f0000203f6ac002e080011502cf10807a081265300055c804808019930fc974801803856c000c7893940082321720001820799000080807f4b0002208024084dca500014880520800bcb59accc802014e5340088080090765646c800208000d30474a0802208038210109ec80aa080038b155bb880040361800048793470001e0800c950c4c5c8072080071371f55081be,
  0x803d3f004c4c80960f2a50003a0a878c008a970098002c0800e750010308028080006708000ef1e3421000205c89c0096080015b182990803c0800595002f78802842121800560802681028064808a0839e7b0002188090080156b036de880340f8ee0007e05634c011008053230173bc8034080100303e484803608014e3007b9080200f4e70005e087bd0d000114801408bad1b000034809a080d65d005d1883da33243401ae0221b8035c06afd0001008001190c201080180802d1f06048080060581c4004402ad04002a06678800820869be300003c8044b33ee40054d068c4001c080580f0222cc802c9bb30c003a08001153e5f208032080ac390004b480c470fb3c002a0809f2f002760800208427d50000bc80100800a7f997914801808001c101c86c800208000fb0251f88072bb48640034080098f03b934802c448c6c00dc08469670001ec825808141370008c481c8,
  0x2237000a0080160902b77080140ae59800727bf20c0058080dd0f00038481ca0802e85010640821405f02800121010dc002aa5456000720803307000714812810001bb014e2481080804eb302951c814a060778023e01a214001a05b358002276c98c00500800455005944805a080010d4bab8080284800003cb56508018483c00000c08038cf002688801a97a11c00180800e4b0a0b1c806a25edb000122288c400680b1c6400100802e9d01dab4807a0800c83082e88801e080327b0232948052080a039000888807407c660008808006413bc67080a808007372b5a80813e08009a300dfd4859411837400505ee3bc00d20801f0d00b30880040814b0f0001b080260823d0d0011bc80580801655009654800e0800511544b988010028308005617e99c003c092714012c08004a909779c80040806e7b00b574800ca00974000208039eb002258801e,
  0x8279ad0002ac82900803c3500048480820812565000930823c0ac23800664da9ac005208029a10ce058801a08ab9c001e0824be1000118800a080170f03c03c803c080085900954c83de0973b000900800fd1004d70804a0800ab501e9dc80181a32c4000c4495fc001c0aa994700000c8020070cac003a09b9b8000823d4a800400803b39009738801a080019908001f7020b3500961166d8001c0a2180006808001a305e190808815972000360c2f7c01ce04a8680288080091d01d2c8818e080224b00e3448012080d9570069388006084381300030480180802bf300629c80100804e0b0006fc805605f3c00016080069d15dadc8098082af13000a7c80be0800233184788800e01a74c002808429790002dc80d408005ad050b0480beb3b668020c24814000120802a25002234800a09635d10000188032080220f01b91c80460825f3d0001f8806208009491a615c801c0808d230002f480e6,
  0x180001159119c828c0804be300c6cc805608001d30294a0802807b1b0003008af53b0000908068306ee001b4083962b000048802a0479dc003043668c001417e25c00cc080d29d006434810224c5c0004e2b75e4003408016eb1fa07c80361b17100008022b40000c2bab18001e0808b0900d7bc80ee08000e9035790801208004ff030d2c80a8042b4c003c0f70ec00560801a030df2b8829401e8f0023e072e1c00482706b4002608ac38005409b5ccb00001080700801169171bd080b408184510005e880a402cb400016080bd5f000c6c8018080002b080005306c81d0006039be8002a08093d7003d14801a020cf0036a04d6f400aa842cf8001226abec003601a3c8001e7d92240004080aabf0002c48032a8c7f00022080043f00bcf4800c0800119380514806e0805d55008a88801c03dc800062461eb40034,
  0x80071f6ea660803c08018eb010c3880da10001510d91ec80062ee3b8005a0708bc0010080588d00f6b482e433a90401b40801ae30e0844801208038d70018c080b608012bf002314803c0801bd1000b2c80781119bc000c08fe9ad00002c801c08001df00ec048054080af27000414800808007e1006f94801c03456c0186082d65f000960801e08001070800209013ac500142d18ec001c026c4c00320801d39018820803c1fb7b80096348994026e081ba00002089371b0000c4800c0800dab03877c8004080562f000b1c805c069dfc009409fdec002c0ebf9c022e3f4198014e08009436a977c817c207d04006a14dc00003002f0a00002080047f16d1f480522ecd58001a06f26c010e148bf800dc704fd0004a02509c00600808fb300052c8006080452b0251f0801808378670001608004097de80030b626c800e40372900266,
  0x803d85009800801c08020ed0102a8806c2b2870001201ac4c000e0801fa50059f0806a0bc6340122081a34b0003b8855c371d60001803da100018080008b1b8880805a03a374001e94fe90000e08b28c003008003df02919480220335700062020fcc0058103344004a0803e6500047882f408000e5062f20814a7986140018452c9c002221e1d800180804e5f000a088014080033d132f808006272e9c0022c6a3b0004808000250ca020c1326b583c0036080026b03567080060801a6b007bfc8078615774008a78b1c001dc1d4b78002208004631f6fd480480800647058b9c80620210d00036822f04003a187950022a09a815100001c815a22f5d800020802cff002ec480760800095080009d048199000c02b080004483ae7800280800167080028d00f8e9000808cdb800a6080046975dbfc804e08296d10007508048,
  0x8029750114fc8036070428008067bcb8003a23e224043e080080f0855d880080801ce10039b8803408008e90b1b108146023654000a0806e9300519082ba08059ff0004b48028080006706948c800e080024102249080461d6bec000208001851a2be080183ad930004c02bde8000e0800337007c6480c40800eed0d4cac801a08000b508000c503f7010064081b97f000168805017e37800360800871ba7934821608699cb000100800c08009a9072bc88066047164007055bf3c003608000f1011bb080320b76bb30000048004080288100324c80781865f4005a7d664002b80b409002d202ecac005a0485f800540a31803000010802808003d1d63e00800e0844f27000074807c01c2e40020936b4400400a7484001a0a5ba8010008006cd0705a880fea7c13400cc033d0c00100800d214ae89c80368a5478005c086244f0000a0804e080273705d1cc8042,
  0x1237c8002c045aa0007c080018d01d0e8800c1bfcf0004208033fd003714800e578ad0001c0c796800380804859015a888064082c3590003008072080060d070914809c60cb3400240811d4003c072b34000608000351bb3b8805a080276d00ecf4802c081123f0004b4829208001cf02215880c80802875001e5882bc0611a0003e03c6340010080560b00111c8002080013d08001f7099741003408eb747000018801e08005cb36d2cc800608054df0011d08002082a2d70008e4802ad146c80036235484000c0802e7f0374248012069a30007008395d70000f0817008008270238d081062c32740282080386f013140801a080c9530033ec80400804d29037ee4805c7d9fe4019e0801ead0687c8803c0d88e0001808001a50133f0804c06775800b60801633004ccc808e080017505517080e41227a8001e0801ca3105e64800e04faf00004107a1800200805cd7000fc880b2,
  0x80044505b34880ea0800b7b00abbc802410000492b5194800608005570083508030029710002e08025010121d4809808031a9000f14802a46121000100807255000270803253cabc00604ae1cc001c082fa5b000504801a080083376ab0080540802e03001628801e081a25d00010c80840825ae3000404806a04524002c038f0c0001c081886b0024d8802a6a9e84003c08109f70003248024080079d0ad64c800e0800a611821b881cc08004e100dec0822e0979a401e60802beb00ce28800e3bf0e400280801a8700d8b4802a080e39f0003d8804208036d100189c800e19bc8800640800f4f1d2410800e0820d4700038c800a0800a63001bc0802c08117a9004ef8803008060e9002b48802a083b4b900025c80de4a208800100819ee5000528819a9095fc005a1b107000a21aa9a40016055b00001e0801c4b0358d4801414839c004e0800281057e00867e7effbc004208002330200808004,
  0x502680038186d880010029a7800780806db7002f888006080175d145bcc809e080006d0afd008126080f4df001f4c83a82b782403ba3850d000e208001510117b4803608043cf039cc0801a0801529005ca480e2382938002443f080006804fb70001c0800251006558800208526030002ec800a08003df08006f10046e100360801c2d000f9c80360804b0b002cb8801e08003d70106a4803208089cf0073d8801c0804717006db08044c06e38005e1185cc01020800aab22b528800c080013d07239080260802eb10033f480181b6fdc0064019ddc003cb6fafc002c080157f024f14805e0802f8109b88080620800fa754509c8072267fe80010043d28015c08145cf002400803608001cd00b22c81501cde5c0038506924004cbdde540558081fd69000f0c800c08001df08002e30411cd013412e2b4000c01c30400161270f8000c080048b004e6080262be46c007e,
  0x806b9300748c80b8b1854400980800a7b0b1c7480940801c73004af483ae01b7b00134b00c6801ec022c90023a2ee49c001e0819ad5002300802a0800e6b013924804c24edb4000e052298002a0c8fd4f000004800a8b2ab0000e08089b900040480365a7c18000c093c80700001080102517f0002a0800337b144ac8030080550d00cef4801837257c00a803fef4008a047fb8002a0802ee700063c803c080543b0010d4801e26fb800114080486d01b618802aa540ec008608006a3080071f003419003c032180053208001c901785c800608009ad00357081bcb008c8004a080110b0965fc800a038f70014008707e300007080360800557004054801c2fb14c003208c5e2b0000288018486bf8001c080061f043e00802609bd50700001480465e864800800adac80018080149f0416c8802e09a1340074080166d0019848042080d8f50029908034,
  0x554e400580802383000fb4800c02337c00020549d00022080189d0d977c800601caa00012080c803000abc80420846f390000d880209c0ba800be128a5400120802077024fa8803208003551304bc80541886cc004e0a3430000a080c595000dd4800cbb1424006c080011903de3c803c080074f0407f48050081799b00085c803408008e100801c801a08009c70030288028036c78003c0827adb000090802a01b594004a52f2980046085d9590001bc82240f65bc02468b9c18051c49f0100046081d8bd00036c8066080016102a138805408023f9077490800208001a314896c80b88de18400320808e69000ea880043c27f0003e08026ef00251c80043e2e54001801d88c00020800503011be880360805a3b00379c802e080002b080003da0ce91003c0d8888003e0803517005c74801c08033830022ec80140806a070006a4800408031b1001b9c80120839a1f000270803e,
  0x80571f018f70802e080152900a62c801e1e6e28003c01b4e00032053ad40036652a9000b808000e308001330550e1005a763f8c00020804c2d0296a88028b344f800260933c0300002c803c080468d005ad4800608000ef02336880780800f0b001a48801218ba4c010c0802f510017ac81706730c4015a019a58029055e178012a3aaa5400241852bc00620814ab30000e8805a0c610401660802ab9002d78818e08106d9000a3480180800e3b0fe584801cb9d5340050080aa4d0001cc8004080003d0725f480300809a61008cf480140800dd5037e2c8006074b4800162f8adc000c08076850002ac8042080019908008a500a7410074092b88004c08002b300e4c0802c08016070162588042080a03f002b34801c716e14003608000830800097c84fc100b603886400ee080085314fda880aa0c884c042008003590cde64838460008c00225fcec8004808578630002e88026,
  0x1d7c70002208006d903b4b48030d9e5dc005008013df132944804c089a2a10000e4800c081434700012c803e08005f30cff20801c10f608000c0803e05004ad0805008041f3017710802a0800bc3005edc8012080036d009db88012081def30001cc800c080c9b50001e480160805b3d0060f0808608047ed03bf4480346e607c002a08009772a50b880448a5fc00094201888003e082704300044c8016080016f333750806008017d5037ad080180806ffd000a8080300b982000903b910000260c967400ac0801e950011dc810e04bcc00300080022d40674086181dcfd000080a0f00000c1505f8001c91dd9000024c6ffc00245c1c1c000a054ff000383f7120001c62f8c800200249e80012080086907410480247688cc008e0800107080015b083d61000808000a738245080100806439004a70800e081479d0001c4809c0801cf3000c74800606b2100090,
  0x8020a104d53c807808108730002148028ba9e9400320871a0002a07fc9c005e104e500042da1e34005c08006d91e496c801608009c74928b880800caf480454045d80008c080310900309880160b52cc001a08004cf2b3768827c081b26b001df0811408000e305af2880463e0364000e0b68400022080079f13d6048006ba5670004a080015d080020b0a86ad00100803ab7001314802408015830024cc805c080280700101c806a0805fcf000a38803e080018d08001cf023f3d000a9669780072080048b00cd7480c60dfc98002a11bd1c00060801421089aa88020080713300272880fc087e30700007080d0254250007e12aa94008608030a3000dd88006055f1c00060809d5b0013f0801c0aa1d8002608001b709241480b80829a6b0002ac8036362fd0002c08000df01dd98802e0800f53015474805a08004c70c1f088854199a60011a08e92d3000044802a08359ed0002988024,
  0xd6d18800461d0ba4002adb2a180026021e54001008005d500fa4481e808007b50148c48328100644000808003cb003f1c80049532440006086996b000138808c0346f0009602e094002805133c002a08001190d110080c215d1cc028601d010003e080085300655c801eb6caf8001c054d80000e187a2400300bdc47d0000048010021bdc004208013930acfe0806e0aefac001211cf2000460834291000084808a0cabc0000e303074011808043f1000b9480385040ec00040801e8f00ab2480606c3f540084080803f00036c802008040df00365c80ba84c380024603facc010c08018b903f0fc80260807c1b00d5d08252080022324001c83a0080146f01f02c802a080e471001cf8802a0802abb0005ac80128ecc200030080016700f780801e080041900ed6c801427d42c003c06e294002a0890dab0000708006,
  0x82b8b9000c58800c080044904540080245f8dc800e20800b6f00359480060324d800b40801bf7073c80802c0800be100ed6881c60807d4d00c8f4800e082332d000080824408029d7007158841006d3480006087bec001008001cf013a04805a08000c70c5118801a064f64002208003ad005880810421fec800946bee90001466a838009c509b3000ae0438c4003a1b53a0000c107d780092085c67d0000f48016234768006e0804d81000dfc80040800a3900342c8038a2df6400120800bc328954080640800125014088800608014cb05f79c8036080004f08000c108040100f662ad4403d408000c532455c800608002570f38e0800a08002950446c4804a0b3eea30000088006030ee4015443c074000c0800a1300f5f4808008b788300001480160800043080028707674100480801db7000ed08132c15e94008c0800049850ad48180080283f00475c804cbb083c009803325400ba,
  0x8003a1048c30803c04a4180002084365100043c804e7437f8001208002f914c1ac807201af5000e450a068000a080a90700186c800c079df40042080065305449880b60aa7ec0102081794b0004d8857c08039bf02c3f0803c080010d05dc688010082d5db000258800c0804bb5000a8080420806d73010764802401d304006c08006bb674754806c0800a61001b6c802608007e102f5e8800c198160001c4d7168001a08016330ea71c80822b37d0006e081a33b000c4c80060800a75002788803c023230003a080f0790001d4800c60230400122663a001800868def00012080bc0c087801840800fd100396082cc086587500003880882bf278001e0801aff0009248156384ab000980800049080007f0566e1001e0b7d88d000004820829be3c009e080142f0059988012080098500350c800a2ca4200068026c90004032f1300020080001f080073709713100046355f80038,
  0x401e8002608bd440046080003d1c3fe080020804955006a848082065e0800620800cb5001234800a0800cf11a65808018080004f08000b3b74c5100b09fb7d0003409e12eb000018801e413ea400240821c3100027c803e0807de900147880be08001a5080020902709d030e1333300034080298f0104e882ee08026cb00063c8012080c0050010c8807817eb180002080179f00307480e2080a309003cf080ea080002b08000e508f16d02580800db74a71ec8008080222100115c802408008710c6d4c800c0803d0300e3e48016026f10001a18b86c00247b4cac0006d11ed80052b729640020080158f001ce48054081f5fd000d7c811a08000bf015c98809408000e5080011514db4102e4198e4800ba32758c005e09e1a3300001880c8b5580800ac0802a5500096080e00633a0003c080a5c5002f1880105f63880032100004f5ebfdc8052080b0bf00270080089bb450002262f5ec009c080bbc900198c80a2,
  0x800dfd040808807c6fc4e000600800095080026905b0e1011013acc0001608034d303b6948176080be79003dd88046185d240074080037700430c80366826e802da0803cbf0008dc80de0800f593cbb08800801d438001833ffc801745034100064b7f1c80126037aac000e0811d83000100802a080540d0024d4800408018fd03c684800ed8a8680052080058100318c800608089b300052880440277f00018081103b0000e0802a023d0400120803ba5011998801ec6098c005808030710410dc802c0801529002924805a02899000f408003050790c880721d132402423138a000c010e560003a08000a308001f7043fbd001e0800115080015b02931102c60800fd300107c8252080074f0763008144165c9800062dc8ec0004080af570011c480de0b0928001408002ab010b808046084b1af00021c803c0801223002bd4800e0803dc90042a080180800c0b7259b0800c08aa480070,
  0x20c50001005ac90002408026270c96a88234080224b0028e0800e0800a7b26b06480ca0528f0004e424ddc002c08026830054bc804c71f60402c6080999b0018b88060246958002806964800060803277001464805001cd2c0054166654001208020e30080f080240fa228000608ad9050000948012080d44b006ed88016080aefd000444809e56a91001d80a314001980b5f5000020800277137e9480b4081a32d0003bc8018301354001608003a90dcb1880440807b3b007cc080280800fd30026d08042021474002408057a90006cc8210081276d0002648108025cbc000c137c04001a4812c8002a0b0a4c004c1f626c037e0207c0000201c36c0024074dec0018a0909400060801229004498807208005bf0732a480820666f0002c08009550281d8800c08634ab0000a0808e09d66b700000c80bc082c5d500017c805a,
  0x31a180034073770005617bde4000c0802e570007048042b4a17800d60803bff03f66c800211649800720cba5c7000004802e10cf3800266c784c0060126a54001e080030509dab08006080011906e8c480100b3f4c003c0a896c001450eed401060803cd100982880440815ffb0031108130082f555000150809c0f1ba800440800761027050800a0bbf2c002a1c8108008404bc6000260225c401442d9b7400460808927000540810808001a501cb90811cb6a998006aba7b6c000208001af00bae080e808038d50013508368080204d000b80819e080336b00694c80be080015b126b88803e0811c9b000f14801e261830002828000030800049ab43c1000804ac3000520201fc003e091fe7b000010803408009e3003348805a16473c008041d16c030a080011b457860805a0802011008cdc803e080702700409080160803e63000624804a,
  0x81d3db000450816203747c01886d1d3400d6105990000e0800aed00ed04800605c038002e30ff8401e0081d72b0001a482e802549401081abefc0002120ef8000403dd40000eb6df5c000c088b3010000648046080f8810016808008352d30002acc2b1c003c053e1c0048088565700014c80760801145079158820a12495c025a08000ad03eba080180377f0003c08012df0200188018080028d00de388024080aeb900044080c408005990031c8802c0800cfb0baee080780241f00088080006b0533a080e6649f0c00603f9f9400847418bc003c08000e908003fb02f30d001014439c00060801b59001398800e026adc006408006530032c4808408024cd04a04c819e54f300003c080d103000a98801428c520001c3e5998036601b23400383b137403400816541000384800e0f09d0004c0802f450025f88020,
  0x8a0150004a080103905ccd4800a0f2448000e2aa2140046022500001a2228fc0006080031d0980c0809a080221b0042e480480d3914002a0802d710b46a880bc080017b01441082160806dcf000694807808003ad079a8c816e4978e8017442445002e00801ecb0045f080e008000a301b5b08010087330014608010f33a3ef48042bbfc60000a080042507928480120b8608000608196f300051c807420a5bc0004a48e9c00540800f172f34fc801808004a90113c48008080066500e6148064080e68d000384800c080492b00e37c801e08005b309a0c8804e080179500c9548054080add50009cc800e1343d80034041be0004a679f4c005a074a0800a608000ef052fbc804a0399280022080028100defc800c0824c5900021c80540823bc0018080014b838a7c80180800a75006354806c08008ef004efc800c080eac7000f54805601c0d80084080007f08000b599f2510040,
  0x4b17a401240800161040e0c808608002cf007ff084d408007e102af58803a08be6670000248068208e140078080105100bbf4800c084c7410000748040a2d3bc000615f870005a26681400380802eeb02632c801c080391d002fc4803c0800e9b00b58c8006080011902a510807808007c901b24080123e463c006208003974e3388810e097b9401440bffe4006008047e1000604825c26b0d400f60803d7500ab90827608016330023dc80f20eab8000468aa83c003c0809ca30001ec80480a0580100000c804e080002b08000a7053eb1003e080044302ea6c800a0800373043140801e080045503e0dc8032184ee0003c08000e3031fb8802408000670cca608054080947b001958804e17803c00460805903001230808008009591008b082a0036eb00114080dd390001a881900802773002ad8801408034d300566080ea2f339c0076080c94100186080fc080023900edd880960808f83008f64813808003d7080058f00ca15001e,
  0x80150b0169e0805422df28005672c52c01d418071c004c0479f4007408005a7036844803c049ebc013608000a308003010297c102300851a330000a0805208000e30a8d5c81a61ef290002408011050014c880541ef40000064bd3f40016080dca9000498800c0800fef048750800e080122b0014fc8028562c44002a08002dd144c90801e080085355cfbc805408083330154d480861cc900000401f6c8006c031ce00026080060d01105480720803bd100059080dc08005db01255882900806971003c5880e80886c4b000078804e2e8a8c0084428ed4016a08200f5000ef081ce080d2e30023e4817a0801ebb04f1c0815c0804b6d001dd8802a080097126cccc800a0813feb000120801e543a1400060800d0305b488800c0801ad500294080c00803d43000540800c080205113420880680800139049b6880520eaaec000c2f87dc000c08002e30511748032080049d0660a08042080010d2d3e6c815c,
  0x3e89400340818cdf0008c4800e029b600028505bf0002a086254900003c806c0543840126082cf110000d88026077b3c03ea0804a45002248802a081e9550001fc8004bd564c006608030c70321908048043380003294d944000a08002ab0058f880d41a41a001c8080396b0055f080a2083f1450000c4808e080078b9517b08036081165f00024c80200801ca5190eec808408010b10929a4802a0811e150011c880106648d8002a080433700153c80ba081267100018080de080e0030001a480025a47c00012216fc4035208001bb01669882ee0802f410094d4802020a22c000ccd3d140040080ab190001ec800e08003290abda8802e1dab04003c1671240006038fe800680800e0900239881720d2114014003825400102bc5e40032080a0390065b0802e08001515de88c805c0803611017a04802419956400420800bf514d3d080042316d80084,
  0xb39b10006c02eeb801000801d87009798807408033fd00d9d0808e36131400f8080013d04f3948070081f59b0001bc8038a51bd400a21246700070082dc8b0008d0808cd5cae800240e25b000d27f4bdc006008021e505282c82b20807ebb0006288100080058f0e1438809e0802051001b74800a5a6258006663feac001201c51800ae01b6cc002a98f748003c23754000180957f0000e0800c5f0602b4804c080152500f15c817674503000e208002bd08004eb0051b5001405b6240082080010d0bfe8081805cb380002a04d8bc001a0800427079568800c0c5660006a080828500096c805004d704001e08001e773c43080180800c416698008076374a9c017a511c2001880855a09000050803c080460100089880b208003a100b19c80c20803d7b01d05080e803c0600038d704b0002808006475e5f60800e08002410d117c8030,
  0x8008ddcd89b480b408001af010bcc801a080cf890001c0804c1a8ab8022a0800dcd001394815a7649a000f8080f4a9005210825e0800067080017f582275005a0ef3c0000aab5cf4000e08006ad008770801208009250092a4803a080481300b20880601d734800b0079fb80034080138707b81080060801f9d000edc80660220380018648ca800300800107019d28808002a4b800de9ead4c003a080008b080011b022d59000c0ad4c0000814465000820804a7d00594c804e0a9f50037a03b744011e080f58d000ba0836066a86000361d777400240802cdb01c98c8074080ca7f003634803609cd480042080341b000b3c801e026ff800580c58380012080035f00acbc80500800c0700553c800a08047710199b08098909b20001e03619c006408011c502730c802608000650a073080967500bc0046165828006821cfe8001c08038530494708080,
  0x80943f0036b48078080715f00059480065c88d80024080024b0189c0800c0801bf7015228804e440d540032080033703b678808408005ad005c208078080bdcd002450804cb08d28005a05844c002a080995300177080aa080002508002810606bd000a072d08003e0800dfd3e41c48052054348001a080025700df0c8048080012502bf6480a6080008b049518800210000473f20b4803a2406000018883110005608050fb0146ec801e26ea980178020da8041609e97af000014809a0ae8b80014080006d080044f0592f1004603a46400a402d6ac00b803108c001e080033701d4f08002080038f36913c803a0826aa300028881f413eeb0006c1f0d38002a07e67c002e08086cf000b5880860378940012371158001c083fe410002a080140800301122f488034086362b0000f0803208582df00026c80160800c070c4c80806008009eb0033c080420a3f58d00000c802c080107b001f9c8004,
  0x4330a0004e685b34000c3931cc0012080bc030009c880060800a672c3d5c80060716b0002a08002dd04af3c81480af6a4005008154ab000d8481f2029ee80234080137b000f20804c080033bce58a8802c0811b810004908010080050b1adc30826c0805b25011bd88294080ec5d000530806699ad54002a080aa8d00025080302e8a100004080134900f3a880082db2880046080064d0030e4800c0800c5b00903c807e08034190062e88012aedc5c007e3632b8001e6f618c0006080002f4ce2d080180b2b00005a08003fb11e2b48078084b17f00009c8006157c50000c2b9c68002408006d3004a70800e40a5540052080786d00a1108018080059302640080d2080a7e300156c806e037a80005e073914003e08000a308000ef1cf26900d0080012501d7a8807a9ac90c04d80883e070000548014c3c14c006c0805d6d0004648034082cd2300008480620267f8006a,
  0x6749e8000c5d120000a807c1700006080dde7000534805608674b9000088801808023f305e5288046080026905a41480182f039400420800eb70037f881460502b402b208021dd009d4880c408007c30206708018080005308001cd040fe1004e0800373007764801e1bdc98005a0803d1f000dbc805a08093b300ab60801a05132c000a8bd838007e08108eb003ef4800e4ed94000401fe9c000120800fd312393c8012080002f244a88801455ecb0002208008ef00a0bc80d4080047f00d0cc800608030b904139880e404889000185a26600034029418002c08058a9008d20808e3eaa4400c008235bd00089488660811b2d0027b8804612f86400421529b8000c7d91f000301ab11000060fa89c001808247ab00084c803208002871b8ef0800608007cf001f0c80a008004430488048024080010703332480023c12c8002808006790adb6880207c67480024,
  0x4aed4003208000e9080062f0138810058080052f00945080ba08009e31d5df480381ce5bc0016990540005c08013670028a880a008036af05e00880300837883000678806c38d51000664d37fc000808013570e1cbc80040320c4007814673c007e0800f954b7440803c0813f49000348804408003fb00c8c0801ed76dd400540804109000914800a082eccd0000d8809c08003e52c70308048168f0000505e89e0001e0800b9b0c1f348214082dbe10000cc81560dd490000808003c70aaa40803008872e70000a0800a01a25c008a080048b0082f8802c24bba0001c080004308001750599e90054080017f013080801a08006df00382c807604a5e001c80800065080033b0cd831028414dba8011e06b034008002b1e40006080096b607280804c08006a11c7388803803d1080018080028d08006ad009db9003054671800de0800167125aec8108082daa900005c819e40f220000a10b924005a,
  0x804dcf000ae480be6854a00006080114701c0ec80740c091b3000004804e3cf970008e080011908002ab00e70d00c21e2bf000e2080430f016f5c80320d55c80040080002b1b38b8800208000e50604dc800a5bc110000c08047a5011fb880260803cf101417c801c0800f6b07a2bc800e0f353800a808077050004d8809a0c42b400e0080909b0052fc8034080019905e614802a080005903c4f8830001fc98007a1daa34046888232c01420a5f900030080f6670000f0803008155e300147080240801c190178f8802c07a1b0002a0897cc90000dc801e080003b0d6600801c0a9068003c4306b0000e02d9f4011a0804681011500800413d0b800424ecfe4002435f7b4000eae977000b4080107b001718818601ce0400420800f4d009a8881fe01985c003c0c766403ae08054c5001aa88052093074d00000c80240800d1307c9d480120820825000978802a,
  0x80062b9fb364801e080038b091f20801e080285d0de834800608707800ae081546d00234c8096080fe750005d0800801eb00002ab355040054db206c017e2a5058001408005cf27c0e08072080374502115480b8080940100048c803608002bd4ba8608002080011907333c80040723b4003e08907e70000c880520801a7b0045e4801208000f109d530803008020b10009f08042080d3eb004584804e2bc770001407ae8800e42b9c6001180800167176f10823008000c1080036d07841103840800e6b00192880e4080065500bc00809a02d6fc000c1c25c4001808001bb080028d01b48d0054080a27d001fec80129779580036081171d0006e4805407032c00f20800a97d1fec08192037dec00d80802ea5007414800447a444000608053f3002dd8802408157a50026d08008378380003a084ff1300030c807a1182e800522908440092019c30005e22587c02900800acf04bd84800c,
  0x810efb0001c8801208774c1000084801e500538001407141000345674c8000808010e718e158803a08183110000b480440e008c00c00801cb700597483ea080069d0052d8802808098a70052c8823c03e74000040800251010f38800601dc64001e0da4f00068080010f0800161020ce10024084d2e5000058806a49e594001808028d9015b6481b23a9ab00036130234001c3d94c4005a080169701cbd8807808001f708c7a880c6081780d0006fc800294d01800160804ad500960c803203057800240801a93000c4080ae1cf454004c080185500f57c81ee03cc1001de0807b55000564800c08001cf080026503345d0002080a5530001a8809602b7bc004208000172854d8807217e05400640800c776a6b3c802608036bb001f7083ea06031c00d2080e2fd000298804054d6c80024080007f032670c0b0c5db900034080574d000288801e080159100bc1c80380240940010,
  0x539dc000082ad87000161816bc003802b7a4003c08077e900101c80820807993007818801e36ac7400b0029ce4016c03165c02de0b214800281d9088001a0800a6342092c80a60d1e38004e04191c004e0907e0002a0802303001fbc80982dd38401e401f56c02b839f81c00260801c4500e4f8800a09c1a4003033b1fc00021f0820003054790000540800c830014188058088ffc3000048801208021e9003624804a2096f000060800dfd03686c801e080055709b39880520e03ac00080803ebd0071d480720800097071170813c08001fd041d4883d8080051b71f7a8809603282c00c208e4257000058801e0ff88c005a0803bad01eec880220a58c4002008023ad04d17c80360801c8b0718488022d7d12c000811966c0054a9ea1c004208083330097b881bc08017e90012a082380385b0000c,
  0xc18f0002a118f5c00380806751024004805a0802e07003fe8804e04aa5c00fc084c04b00017c8064080871d00b1e484280808f99000314802e0802ac50091508026787da4002450e5ac00280800655015b34806e0848ccb000170800a080258d04f8b4801e080004f08000538a3ba1003c1933f8005a1a364c01c20801bbf01d5508242080358100443c8028b70744000c042a74003808001c10cb96c8078238444000a335130000c080024b147048800208070f900397c809a08027770bbd40801a0801c330445dc8036cf7c60008410bf0800b808016250013c883f85f9d08000a08b015b00003c8176135fe80006045d94001612df800014080092b00716880300804193000c58801c0800047032c40803809ca1000460800c6100531c80262045f8009c08032f30005c0807008005a704b960802604d45c00664b2c3802ac080050309f710804ccd4e98000c,
  0x277780082123954004a080f4ed000100804608009a972eacc80140802ccf0016cc803a01d5380018274ed80018c554e800b40803085021c30800e08000c50200b4804608000290bf4488092068234002e0802c69000b28802608006a152f44480420b5538021c01b4a000420a06fc0376080051bd3761080662d83c4003201d5c0020e3a29840146053cd80012457534001e951e9800640800c83014bb0808a080787900065480484008840006045b400032129f5c001808001c11f35f4804c20b164003208036d10012d0802a037f3c0052c97038008a08074b9000a8c807a06c910001608014bd28b984800e08003295284e880b8a0969801e80800493201728819c0811351000f30805008527ff0000d0800a1e9a5c001208004b100e80880720804b250044f4808608013bb0e4208802e03dadc0044415b34000a,
  0x80fad900624c80600800a8b005154804a081ead3000b60800a08037a900504c800e0803e1d0004f08088080010704ad608012621cb400840800b03011784801a3cbcc00472053fdc001e0800d0f02772080248e92a8006008006b91d440880140800fe9002f30810208392d100004c800608015b5094be0804008041bd001020803208129c017880c34c0300080088317e9d48012080139f047a18805c1a753000165dcad4001a06a090004e080021d0417dc8024053b94004c0803f3701692c8048078324001208007c9179b20802c08014213a63488060610b9800400800cbb005628804a0855c6f00005c800c080092b05c51c80300808509008b84802e08006fb0116a0800e0d6bd4006699d6a8000c080033b008f6080a619fdf4004a0800107980d4081fe085821100004c8024080071392b12480ca66d488003c0801105008f708356081eb5f000944814a0800c410024d080be08003e50084b4800e,
  0x4859c0012082279900027880103da9b80002080103d016cc480640800293279e1c800c2655e4006e01bfe8002e0825ac900006c80de0c2d3000fc0847a370000a885e80801ddb000f18803838fd88000a080045500b784802c083553300011c803c77b594001c0803f790026c48008080086959caa480840811a1d000494803a0801c8b0638d08140080566b030610803609bbe4004c3a299c006e6ca390001c72c5e8000c0801d2100f000803208000d30359e480181c81fc00580800a85033da4804208044a5000b588018080ac9d0079988002527044007e6681b8002a03485c00160800e4b001698800e080146f0290b482ca0658480156080114500322483e20801d4101054880b008104cb002618808a08002bd17cdec801c0801d63072d44801808099e50002c4804a08003fd02a928803408002f90e0f10801209c4ec005c08007cd6990c4801e08021490147588012035d140010,
  0x80a5430006c0807808004430664b0800608030a9096c24809206892000160800bcf00633c800c05d984000e06aac0002a1824dc004608007eb0a15e0811608001cd0800581017105002808348790000548240110dcc021608008bd0cd188842e080166d0032fc8006080266500c0b080365a5b9c0048164dc400040800eed237294803809c4245000014800a080015b00acf8801208003c7005cf48006080696500cf18806208007e17f1e8480583e646c004a0800acf0f83b080064be6b4003c08022f7050f14817e01c4700096046a7c006654d9080008080206306bdb88012734984005e08043cf002fe8809c17313005900a3910011e08000b508000d360156d009808ad91100002c802a01f3f00028080095f18cb40802c01ee1800180802f750119c8802808003a90046988050d6d67800a8080047f00a438800a081421f000c6c80080836f0d0007cc80e80824863000474802a2686500002,
  0x804f8500118c800a0d29a80014080008908001c10217910006080122b00140c80220802da10004e0805008535f3000040801e080392f0137d480d20805579010ca0803c200578004008001f72a86e8807e747fe4009008034f101ca9480245a1b24001e0800293092c88803c505110001a134b7c016208017cb009f688022069714018208680b100017081aa1138b403a20805fa1003d8881f25e32dc002e38fe68000208122d10009ec8004080698900249c8012080521900532880240804d8d002340800c7983a8000207c73c00161402c80056080028700724c808a06a408007c081710d0000c0802a0233c40030080d177000ef48042080006d076c98802008001d30160a8808e080023907287c80e63f3ee000ee080004f08002a114f155004808151e50025d4808008341870002bc80528da0b00056a6b3d40052080052786e98080bc095cc8002ac7c00400160888c790000488024,
  0x8974db0000d4801008d240f000054806c0f58bc003ece88a0006a0800e4b05e1dc802077dcd400a808007573cbe64802808005170800641002f1d000208032350048688070080b5ab00073881020825b8500075c802408002093a5e7c801410ff6c007008032cf02b76480c80820eb50004248144084395700034c804e08002cf0137c0801c01fe78003e2c641c008408085a300a9f480a80800aed12cff4806c080032913de7c807c020c64008008003130051ec80fa1d57100012080a9130026ac805404d664004a08014d5005e9080460808c9f00086480ce08005a70029788058080011b07cd28800c0788a000620749ec0244080ea4d000a5c83c68bdbf8000202da64000c571bd4004e08000b5068150800a09773401c20802f0b004038800c08039dd002ca0806e08020510f65e4800602efe8001ec7a3cc00f401d8a4000892d164003c080118d26bf24801e17ca500012,
  0x13d1dc000608006fb06f6e8802e0806857002184804808116e70002c4802608007d3b4a8208012c38eac000a06b95800020800b29006e8c80120800907a564c0809a081e9400060817d73000300802c7a7f58001e0800dd504325c803a01f6f800a45bf2d001540819b250009a8814408000c7012180805c0802ccb004088800a08006fda61a6c804a0812db70000e086400800b9b00732080080ef050002406cc38000408001370d7040803c3f7d58003c080122b002af0801e17ed0400660800595017148809e080139d0b0c5480060822a9300020080360df03c00340800dcd01a844802c62f44c00660a7b480052028b9c000c231954007408017e1000f14827a8a0f900042045e3400a2080157d00d3f8805a82e0fc00244e873c000e21565000a60ce8a4004808004e100434480ea0800071c7caa080320808851000b2483a6080008b923730806e,
  0x800419067d3880dc080048108007e1004e3100300814f81000570801a0d42cc0036080177b2a7d90801e8c6494001e0b90a801c00802bf90038b8816a0800e3b001f3c80d22a5e00024a0803ba702c9048068a2dc64000a746b3800020819f6d0006bc800a0800755005010804408059bd002168802408000c5015a60801639b5d4001204c230006e511d44002ac373a0002808055a9002df08026181ff4003c080b6e100055c80461a5f800354b4bb08002c080007108df80805e080017f022bcc802a08083350002d085dc0b1dc8000c080183b0331e0800808ed50000c391f18004205d13c000608002dd006458801e0800aa94964bc803008df66d000034804e21e990000c32bf2800c60800bcb00a1a4803622e9a0003008006850064c08016081265300117c805408152a500192c800227e7c800160809e8f00044481ec1536fc02b818000138499b48008,
  0x82793d000068804608283130005ac810801b1a4000208743ef00002880d60801e2500090c83aa0800509bff96883a008002cf1316b8805060e398000cb689d0002826c580006201b274001e08003c7014c808012b7656c00b886a8c4002408000491d74a480420433e0000e080042d3219048022080448f0273c080480827b3f000090806c08002f50105d8800606e8740084091ba1d00003c80080809c970002a4800a0c252000740803085004888803c08030fb00194087d440b09800f00800d1307830880100218e8001a6e5474004808010fd1f83c480166812e8001274f274004443e25c00040800c950386dc8074080eb090005b480588e66a4002408187490004148006284bc80090080375d000c788038231fb80070080137b0059e8800c08022310246008012169d94003c8bbcfc01320800fad00b10080180801c9900d0b0807e05bdac0056,
  0x8004c100744480109ba39c00180c900c0056080014b09a46080541f66d800100f4e180050b2af1800c408003b90e2f5080c208a899700002c809a0803aa5067938821851bc18009a842bec007a273860003c08227b90009688028080b7cb00037881b8083a8190000b8800662500c00e40800c41001a24810e09cd1800160800c9102c574802c0805c0b00d724803a0800251006b40808a080060d110094801e0804f190002d0804e0829467000114803c1c047c004208046e502aa6880180800fa3111bb88230082192f0001588196121a3400f808bbe110000448154080082935c79c816ad24af0000608000613869a480645da7dc004a0800fe909cb68800a080eb310007d4801e080625100ac9880a808a59b90000a8806208952f100008c808e3c8928006076cc98011c0c8f90000a1fdae40060087271900006c8002082de1100011880040801b31193dd080320843e8500018480d2,
  0x800923001eac83f60800b8d3242c080f601c2d4005a08005ab009d60804608e775100006c8020085957500017c805216dc7000126d96ec00180800a7bdac55c800601f1d0001808d5a0001e08004c1490404802408021fb11a2c480a8081e22f0010d4801e0800043080006b11d39100200801ad7000b9083520800a3101b60c808a08001a508e7e8801408000a301ea308048084e7330000a0804610da9c0026080009d080019905f319000c0805897000f50801c0800f590015a8802c42f0a0003c1aea18000c080a85f0079d08114085118100011881fc0803aeb0157b0807a25c89400040813a59000f5480a408c8ab300001c809c041024016c080e3c90030cc800c08016bd01d04c801e7f825800023de83c00062c01080018082d47b0000688030082218f00084880b8080049308f98880e608049df000b3c828e8bffd0004006ba90002a080917b0001d480ba080c96b000348806606890400428f8188000e,
  0x24a14004204b1b0005408373790000d8802c1a35d00006d3b7e400100800a8b03d23c8128080061f003ee480ac080011b08001750198550222080064d715e78800e10096c004808ea54100004c800669bea00028080051700339080080918800034080189b1315c8802c08004a30751408018bed9f00054080009d03a2b8803a06e0640018080bd67000aa4800808552b3000044807687d90800d40800e8f5108e081f20805197000d0c805e080ce2f00060080380261b004ea2c9724003890a6c4002208a708001a0c8c86f0000048024a6b83c001608005cf0029a080127f14e4000208128890000f8803a3a983c0054054f6c000608000893a8450804a08000e908003c701ffdd0072080786d014d5880040800cf71a05b08048080a5d300090081f404967800ba4ba0b400ea080383505ecd0802208001e7025fa4802a08315f7000078808608016cf00866c804208065570005c8813e,
  0x40840002e08001eb18123c800e0a96b80010278c28007e11250c001449c9940024080a5970072c480221530780062a2ca940066349378001233846400100818841001b2480140b03d4002e0883933000060801e080183b00a044803003c75c004e08423e5000078808608000a706cc9480f4dad174006009385fb00000c80380802e3707b5fc801c099b34005636bc20005404a4580028080040900b9e880c85fd6e80610080da77000258800c0800419021420801a097617f00001c800a08019a3003378804a080010d08001a304326500462961d800bc0801ead008d408118080010d07d5508014083d38007c09ef100050081133b0001d08046387a8c00a408210df000304c052174378002008001910105e88010080de77000d08801a12d064021008005ab002f5c8064ab68c40498081482b000174800c084042d0004ec802a08000b5019ec08006,
  0x8037450790d4801234a14800b4080002f080003b06cfc100f8080002508000fb1d30f1010002a4b0008c0656480024493090017a0803c970008ec80821f25b800020800f29002ecc80700800c2f65e7f4803208120b3000ef0801e083da4100013480ba0802a6b001580831803d130019811a22000340801163001608801856d5b8003203266c002e908f5800720408cc002431fe840102263f280090163a88007401d3b0002803a4400060080468d01008080900808fab0007e080fe4ca8e40058080033700632480540231fc0024080134300cd148014230f14002a8f8e08002e0a1c85900000c804a06ae68003050b978002208085a50001bc803609fa413000018801808001fd012f18820608010a301deac8040084798d0000fc8006b7318000300800397486f6080140802fa5000728805208079f3000294802a080097100360086b608003291810dc802a,
  0x800cfb00a6e88006080bf390007cc80242eb10c00040801fa500081c80060800abd019320808408014bd010668808c021380010c08006d30d270880c2b53e64004001fc1400686d0604006a045fc002780801085016210801208732c500005c8004086368900018c803c02c3ac0026081a4f10000a080160803517000984806638ab88000812be88004808030fd0018b8801c0800139011250823a0800acf03f9fc82d209a438000a0800a6f007c5c80180ea60c002008001250bcd7c800a0800061033360809e08003e5080082900465500420803c17003c2080780803dbb000b50800a08068b1000ccc809c08001390ed77480800814b5b0001c4803608001a308001af0099f900340800679066390806208000f11204b480be080891100057083363314340062cd4b60001e01b37c0052300000352b9c0801a2ad21c00300800abd003acc800608000df1aafa0802e08032c903b8bc80440804c7f003544802e03a320008a,
  0x2df8b800200e0d68002e081077d00099c80303115ec009c08092bf0017c481261a977800980815335000848807c0870061000150815208222c100057480640800c890030cc84ca080f30002808007790066c08006083c51d00036c80180b4f9c002c4f3ec400c6080134500b720800c177f680070c5a97801280802b6900476880040800fbb002c70800608004a30a986c80080801cf300729480703bd42c005c03493400760804f6d00393080141c298800d21179d401081290c400d6c628c8003601b654004803f8dc012c0803a5b000fcc802608008233d09d8806cb34a70019e08b85e500004c828e0800fef0069e8800a08004c709140480b40804799028464802a080036d004d58802008000c102063880961e197c006407b774004e04fb7800de080461300132c80260801697095fb080280804963027f6081fe08080bd001a04832c25c9cc0042,
  0xa540800440800a7fd405d080040800043040488808a0825c9100078c80260806c670075f880760b35a400660800a3d0a78508012378d8c002012cd0c00660805dc700db20800c080da0f000278803a0833a7f00008480504cfb14000a2291a0002a0800455003a4481622dee08029608062090007e48408d29a5402dc04b074001c7b30e4001e0413a0001a080131910d69c80060800869001de080040800fd100202880960800b1127d4ac802a08004c740ec7880140891643000050802a08000e9080025f0130e50016081210f000b1080300fb250002a066bdc001e0803d33006480807208002830415ec8014080260b00313480480b6594000a0438f000724304dc003c080155f229e9c8012045b7000120801849014c948080080bd5900046480460c9de0002a0802cff07bf0c802a4508b8002001a7380028083358001a08001fdbca6ec80ca46ff2000b4,
  0x802777000af880261b0274001649bb7000120594fc003c15192c00e64ed5b8001c08016d90038d08110080572301e55080de08029e303a744801c1403ac006c0800fa700c1a4803c028df400380802cad00158c8022257b980032080157d03d33c8022080048b0bde1083440805675010e88801015d0f8001e080015d0113c4804e08018b9001e3080440800edb026b88803c080175d0061d0808e080bbf7000324808a04a2e001220e96ec024c080025f007e3482c202be00002602833c0010080258d0126e4801808009a30c1974800608029c30310c8802a0d55ac00681d875c0022080194505cd30800e08379190000a480121ee51000340e101800560cac9fb000004830c29e87c01c206a7000138a6b49000be274df4000e4d2108002208002e35e3b3c80900800f4f001adc802408005f300806480062eac400026080568f019c5480be,
  0x8007db009528816833373800262c734c002a4bed28001c0808a0b0001e080020d62dc0006b7f67000880800047182880818e080a5c500031481864c316800c603d7fc0058082f5d300018c802ab57868002a094ba8f00000c80120800bc3015bd080b4080025f3d1aa8804a5d5b3c002408000df01507c835a15566801540803be3001bf0800c222978000e080092b0211fc805e3e4e4000d40783e80048080269f000698801008000e3010758802416ede0001e112ddc0054080094f004dc4806e1aba60002808004eb03e01081100800565092db0808e04c1dc001a08004d5560a20812427f3a80002080044312d204801601aef8000e0319e4000415d1ac00301992cc02d208007f7a4fe00812c1b701802d60804ecd01f2c4800c080058f06af7c800a0837e590000f08002842d74006408002f93fa974805608223d900014880b8,
  0x126180002608025cf09da5c80f00807be9006ee4800608078070022b8808408009890044c0801208010b1002c5c81740801b9d00166c80c00780ec001601a53800380800e27048b98807008062410005b8806e080188f0152e483960810585000190826403246800ca08008690038ac800801d194000c0800565016a3c801c0323dc0024da9de4008408049b500297c800e080b9d10044f8804c2503500032080160f0445fc800a1c71180048026418005c0800f43001070802e080015d080075500a26d009e8adc78000a0800acf06a2b48126123e88002002afe800c4082930f0000f08008080015d0108e0807808030c70028108130080207700d05081f2080211312e094823001a98c014808634c9000084817c6771bc001608016f9000bb88008080550d00897880185f2a18008a080072701ab1c8030084512500007480be2051580006080122b003b1c80140e4ed4003c037054003a,
  0x802287001350851e0803419046b4c813c575f0400a231d23800e0042d78000603929c000408001e7220f8c80180494f4000e080edf10023688042080037719135c806a39b0a0001e01d6f40032080f59500098080302675e0005862a9300044870b78002e051204000808006fd00272c802a0800833004688802e080dc99000384803208008836883788034080009d8e3800805c08003e5080061100677900e20803eef0229d481940800be10018d4824a08b0c7d00007883840198c0021643ea740042080789700069080800801c3d001ed080360807b350022ac800a0276300006496884002c8aa204000c0872b2900002c805e032ad8002c0800593008500800c080556f000a58801e0805b8700628c801c723834000608009e3058f388068c3abf8001208015410259f4803c02d2bc00300800e5d0faf34806608001eb0c0fd080b2081070f001f148038080048104007c80be,
  0xab7e14004c08001d305dffc804a081dc89000bb08028080a00001a2dc224014e080097100411081a4b9e5a8023001c018007202f3a4005a0822c2d0000b0801e02d4f4004003c06c0044082d84008408004a90cfc7c8048379d5c022e0909c8005a3e2144007e0c8e78005a1ba8f40048080154300a924800a080125f003b10801202dd1400a2080002b09af3880320800617006f7c8034080380b011bbc8048080b63900027c81581ea3240048081aaf70003d480b80800c5b0360b480ba3b5f38004e080092b100f148006831ea000240800239cd5f78806c080084129f100801e0802c59010614802008012790058348064c849fc005c080043f0a02a480281473840020081354d0001dc803c03293c001008072ef002a6c800e0800443054d408004080147500637880c008001191d45e880a408e5ad7000010806406e9b800440d31600208,
  0x1eb14c0006080013d02c620805e0814c9b0006e480144964ec000c05bd24008404df5c002e08000350800293063c01003808004a9008b908042080a6ab006b6c800aa148e8004a01a81c0166080233502d828803e0f7eac001eb318e000240800c31001f18801609657c00260ef060004653721c00c6099111900001880f002e398002008002e702e928802885c2a800500811e2b000208804608002a100783c815c0812157003144802008002bd046c94801e346a9800280800b1b007ff880bc08054df00035083880800d130fdce0801e0800c6100c0fc8002d6fb20001021fc000044042458005403041000d0c22d100026032134002a08a9c1b000050805a02b69c01920802ddf000ab8804c0800223187ce0828208000290db81c80022444a8003008217f90000c88040080a87d007a88804e080b6590023c480b4089fc3d00008480560800af3085e388006,
  0x8001fd18ab3c802620eeb00036088b6070000f480420a22e0001805ebd0003c06ab3800241eb8f0008210000110800089c9a9d500fc2934fc007a080005307c94086040802a2f01c578811616c93400a219a3c80082080006747343c801265aae0000208ce3a500002c8012026728002a358d14003c0787fc001208062db010bf8800408001fd60ff00800608000df13d01c80fe0e47a80054745af0002480af580006c5263c00460800c7711ba708078080003d08003f10502810012080082100570c800608d1291000030801a50599c0012d09d380010080c3c7001b7880e008886c70000b8800a02631c00720800fa10083a0801e0806265002004807e061458019208183a1001cd4822a0800805001c908286042cfc00680266140072080201d0d0c30807008011a506ddd08050081ca47000d70805e080089f02250c804e080004708003291309c901b008001014d57288086,
  0x8001a308001b70217d500020800a3d00e1c88028080cf07006c48801221ad4c001a0805cbd002470809a0ca2840050c100b400ac02a7ec026601a9080154541d10009c0800a8500dea8805a25740c0008080084103317c8028080f0cb0017948018080052717ab7c804213e2d0007a0801ee3057b848076028b30002008045f5002710808a080909d0009f480840800ad93a91d48034080ed55001674801216f008000e2d0cec003c0801e8900195480307f26040048232a7400dc41c70c01860800955106200868408003f503421881020357b400360d3968001823b398003c08091f100a86080060f156c003801aeb40030a81c94001e08008bf002d5880060804bf7006c4c8012080033b05ea6880421fee4400340800dd51f5414806e2d09b0002a087511900004c800c25a084001eb90648004208029ed0155cc805a08005cf00e0b0800a,
  0x199dac000e0bad4800d20335d4000c0bfcc4f000004800a085b0490000a88012080107913c254807a08407930004d080100800257080043f01a8b1005c02d9b8001208023090010f480181093040040091661d0000248036673218001a0805c4701d944803c0ddf6c001021e37c00920889a8b000028810e30a0340072538ac800221adf3c0038080065b2e3cdc806c0802ce905c7a4800a0864d800320811c3f00092c817a43b61000ae08116030001ac80be08df78009608022f7014274801208d58801700800d810167d88082786504013a0800e8f00239081d208001331b033c801e100008b034530804e395c7c001e0800b03003c48809c063180017008028670186e0801608007f7050214801408196490008cc803008011a7007cfc803c0800fd1000fa4804c7d5cd4007a08001a300b108800a080a4cb004614804e048e5800fc09024001100b9a2000e2,
  0x131b08006e080223101a1f4807634e090001808006f702514080d80215700086084fce10000c4802e084366f000078800c04fb300020511d900108080007f06ddc0801e0801feb00089c800408cae400c60ddc7000cc0800293023da88270081523b0000a8802008017f5179c38809a0800c77309cb4802608016330abb488030080563f007f58804e040a5c000c0805aa900b2fc8012080065308a680808e08000b5041fdc82520800d0f0015c08012080018d080035b01ad85008a080f635000708814a0222cc00c0080069d00f5f4802a08909d1000060803801b2b0007863c0400022077d24003208001e708005cb00b8b9006c0b2f400012080c9df002134802a08036d10083d88012082604500071c800c492b240010042774004a080183b00981880067b8a64001869b8540024057d24002a08004ff13010080180828b550000d08006044d2c00d23e4c20014e08003ad021b1c84c8,
  0x80326f004cd8871801e4c8007e675804004408004270e2b14802e0800649b88c18804202ced400320800c112e9000802a3c0e2c002408098bf0026b480280500f400c0ce1d8c002023680c003c08003cb177964803c0803d210008ec80060806ae7005bd8805403f7900100084b8e700015080b409202d5000018803601ef0c0066021b70005408003133a8ac8802003239800b20800c5b02b6a4807e1a8f68002608331f900010c801208054f7000c08808208009e32491a4801e06cd6800a42d82d000cc16e7580414080094900277081aa0800761b462a480ea8ef1c80030031ad80028060b5800300801fd3153a98807e08a26df0000248024c0c90c00960828acb000078801208005030733ec803e080016f00b608802812928800aa08001f3380464801608043c70269b88012080175d18a434801e080059f013218814a0803c6b0480e4802a08009ad85aa90803c,
  0x80d92500381c80480801d950addb4801a1d7f4000480810d11002ab08012238cdc005a2db7e8002a0f22e4003a05c490002005bb50000c081d50f0000f8801849f3d800366e4d6400166cdf5000140839d4f000068801001c098000e9ae89c010208d8180076080186701d48480485b27a4003036f27c005a139458000e080ff0d0002d48064d130dc001e514278004a0812dcd00018480cc0bbb94000c080376100178c8208080264b0fc0cc8506020ff8016c0ff2a00006080177b014a3c80020803c970369d0807808010fd00a520801008018d7001f808092080019108004a3011fd50040080047f0127a480200954bbb000014800a08004a900589880300800b930058c8800c0800107012ed0804e0953d7500000c8006109068002608000c5013fb480a00d869c01820804ce70006c88060b04f38001c30456000140b560630000088060,
  0x8000e5032b1480600644ac000e080124103aa18800602440c003a0cc5b8003e083036700005c80b408000c11942e4858208021fb064d908024080065324f478803408002f5006f608060082d0ef0002a0802a0556a4007206f408002c08013eb2b5b9081ec0f561800be08143950001a4800e57d160000608003fb00ca1c800a0800821002d0080180b45d00030083efc90001b0800c0945031000018809008003b90050e88066080266f00263480120800e570098e8800e080261503220c8046080139f006660800c02ba28000603aee4002a080349d0006d8802a0826add000114807208046270038d0805a080cf7d00060c80240818b57000dec8018a3e924001a08000b3080038f04ec71001008001c1027510802c027988001808025cf00137880045f1ba000080801aab011b7080280dea80017a29372400500801afb0e7d348052080032b0800577007699006c0800dcd0129f080f0681390014a02ab04057c,
  0x80380b019034800608150f10002f88012081d50d0001e48024da365c004e06d1c000160821cd300051c803608000c70800829013f09006e0bbec1b00000480360f46600124080125f009198800608015cd0519b4805a0802f51001ab8804a08009d9a890ec801e207f2800640816c000800800eb915f1c0802a040cdc000402f19c0020080032b08004a3011ced002a3341f001420e450402c009b824001002a174057201f6e8002808006070056888036080092f0b5e6c8056cc4f60004008011a1005220804209816c001a0800c410543b8800a13a2440072087d6e9000090805415dab80020080619300a648800a49e39c000608020ed0e3c88803ea5499c0006276b20001808020ab076d30801c08004190c3bb880140800337014f5080d208002ef0ef2f4800a080024b0237a8803608005a700d884803671370000480808821000c30801401fa180022084ec40018,
  0x801ea1000ac480b2021bd0007402412800ca0811eab00038480360800f1715d548803808005c9003368800408b1ff1000030809208006d9012bec801c0800ad9172e3c801810688400124ca2200018084f4bf000030800e03dd4400ae1a703800a208004090c99c4804e1491f800e4080123700b810802808014451b8a008054080232703820881ee080020902abcc82b8080296500056c816c08005f3002844801820b79400060800655055f98805a08049e7004a1c80ae120858005602d5e40006ac6030008208001c9080022d014bbd005ab1a9c80054082b6fd000270800cc82c38008c05d020005e08000650297cc8014301834005a08000c70800101018d19009007f088009666d18c002208000a70329e880f858cb6800820800fd3002bd4828e08004bdc4a6e8800608011a711790c802002c14400f008074a700385c80a00800935003bac833c0e6604013e08c538001a,
  0x4955001da070dbc00a00800e570fc75c81b6146130001207947c003808009eb00217480240afeec001c082fa590001ec80060801fff035790800888c04000a6718dac005c34077401480801a170885848144087c56700006c804808085c001a080013dba4fa0809008006b90289c0802e0805cd10050dc80ea09c8d0015e17cc0c00a60800083082398802c03563000dcc7eca801ac1b6260002408003d10213588046079434001408015110010ac803c08681e50000348004020f4c0038080f03500502c80460801d7100f76880e008006d3013dd8808827b508001808207550000d88008080016154f538801c08000ad055260800c11b638005a08018850e5d1c80aa080132d01bbc081084c84d0008a08ccec0028080016709b43c80060800e7d0df2c08344264728007208116510006dc807c22d5a40326081dc0b0005908016982a4c0068,
  0x1e9ec80042080103d3b401c80040801079006684804203e02800381ae20800300803f59002fc88078080406700182880960806c5b0157e480160800a7f006360803c200000508000494b8b0900448ada6000240802543000e98803c04e5600010aafdc00032081b6a1000104808a23657800221b6c54001407c214004e08009c7053fc08180037340002808023f3000e70805a27ee8c04020ebde800140f767000484a968000780801e490014b080100279f00014083abdf00005880280800b1b002478805a01ec3c00f6080050b014328818208002e708003fd014c6d008e080ca69000c7880500801f4b01d1f880e8082265d0006d8806004c068000808048470009f880d8342db8001c080009525e8d0809c0802f75001578803236578c0118046f44002c13e704000cd28d4c005a0841b0700026080360801655001bdc80ac0800233080032b01683d0098080187f16caa4816e,
  0x800925013ef0800608016972de454801a083b47d000050807008004a932fdf08062052f6c00b86d989c0140217994017a081164100068883e4080303706f32080160800cbb002274802a08081590002a080140804c7300dcd8805808000f105971880960816ba100099c80269ebcf0000a080035947001c805aa5934800069b868c004a0801777028b3880f0021b980064080107300eac081dc08301370008c880365811340034080017fac137c801e0323e8008a143cf4002408522e5000084802408001370387fc8012080010d0878d0805c0823053000c58804e7eb8cc00180816f1b00039480520800071346ba881707061f8020e0691d4039c0491ac010e09fbd15000018801e09fa4bb00000c8026357b90001808000d315c800804008022f706408080a404e6f8000608002b305b27c804c080154104181480060813369001e788152080a32b0032fc80240449cc0028080673700093c80c2,
  0x8002a107fa28838c028690007004f41000d484db8800400310f800364a6274003211a06800665efdec00d008055b7030c9c80ce399cb00034278c880036081bfd900009c803008003a101503c803e080812f00124080540805125015fc880280801e2f01a20880d208000890537cc80d8489ad4003c08001fd07bc8480b00801387023654805415a5ac00060804e91000b6881021750f40028082ff23000054802c136ef400886b18c40104081cd4d001a84843e080078d016688802e30c99c002a082e04b0001088014071f30000a08027b30510fc802607355000f020b930000a081699700189c80501f61d4001c08002f974e29c80202d5654000408005b30ba4d480ae0801c9904488081a608010c900ebdc80548a58e400ae52f870004c081b3e9000138807e08011692d9204802a08004eb024678813408000e50254e0802a08015f700dfb4802e,
  0x126d94001c039b1c012608e49c7000048809208001e7290b0c8006d93798006405295000360270cc0042081216d004860802641baec00642a263401a02aa694002e089117b000090802689b6f4005814229c007208002dd1fe33081ac08013d510de588294080009708000fb09aa9101fc08004930c2268800803069800182cfc08001208071d10110e480700803b2101635c805a083c967000360806602cd3c002408037490004748050080061703839c80040803c43000e64801a083457f000050805e0b81ac00380800871004d4480120b31e00004088668000c037b000042080004722c11c8036080239501995080ae084bb6f00009c80060616080026024bd4001c0800e3500344481220805df1011120806401b288001e2776bc000e0805a1f025240807c573fd8009c01bbd000421da45c003202e5b8013e03ff440022,
  0x4c2fc0062515740029808014e7007950829a0dc07400c2081afa7001058800c04a14000303eaf200028080045d635070800608a024000cd5ae6c000c0231b400661a5128007408000250800043a30ca10004080ea110039188038080016701ed4881020800e71018e14807e080ac270023d880301abd68004c080041b1e66f0800208046130095ec801c278cdc00500802683004c8480f6080109153927880e408044bd000ee0810c08627a300007880320800a6700ccc48004053d0c00ea080ba7d003df880380804b13014498833a080009d25a274805008009051a9f148102080c3b50034c080b80235b0003c0805117001a288062149d94002808095350006cc80aa08001c9047db080ee03a7ac005c16f60c017e080236300d0e0800c080092b010c68806c0e0190003808068bd0167008006080d169000e5c806008007ed0c54048004080009d0800277059d25400e57749000780809da90018a0802a,
  0x16b4f802ac08008e103162080540800265080033b00d699013276e4bc01d40fa83c002601a8600018080035f03c8f0804e7622d400240801d89001334801034e4bc003c088f1430000248044084ec0b000034802a022ec800101e3d6800140800089080013d056951001e08007eb0dd75c803c336814005e0f6c60002cb922980006080458f0004ac80120800d8105100880102e4838003c01f980055208021850facbc804a0a65709000008803c081ad49000cb0805ece2d64000e084c3a5000088800a086a055000024803c080011b0487a4800204782800060801223001b448048080430f0003a4801683efe0000e14c1c4007208001e763cbe0806c0993b800160800b2d0014c480a2080673f0094f88006080166f035fac81e005fa3c022a442f48000a08a91f9000054804a0254b0001e0800d0f00196c8096080060d0f21088028600bb8000c5472c0001e,
  0x8003e508005f3005d0d000c0805cdd007fd4801405905c0046080205f002ac0819a0cb1ac01ea0800d7915efb8809808012b300dca880720800d4f015bd480225011e00006a3f3ec003e3b7c98000a08039e50506048008b2a4dc000a100004f4600208042ccb0c4000608001a314aa50800201ec4c00460801e17019980807e9a422c000602e2780014bbc4b0001045303000e60801c270045ec80c02c5504002edbceb8003e2c7f04032e080003d0800257053eb100f83a27c00382080082118cfcc812e081bfb50005608016080074b0164ac8018080006b08002390a6d35003e08001c11b005880340626a0002a0803263002de480140802c2f005a7c804c1a6b5c001408007cd001cac80e808004fd01140c803208015830069108028083c5ef000360810a10a80c00180d846c0052080197900efb8804e08025bd02a09c8008131bf400360802e6f02b8a081000800c7300aaa08294,
  0x9eb54003407f6a4004208018e5022b008050080060d080064d003f2100460800c412686bc8012331d7000660801a2d00fe4c800208098e3009020840e0801f9907592c826a03451000407c9470033e0801273000c2c8030080c1cd004cf4801208266f90000708010080102b1163108042080195b00f744802a080bee7000558802416b2100024085d75d0001f8800608103ed002094804a089765500009880400801615101778802a0823809000f3c8014080037193121480160802e9d01a0a0801e087ffff0000cc803210000d3228c8080122b35f4005e08000ef1820a080682312f000f601b44c00600213f400528a0780006c0ba4c8000c0804bdf000390806c08003550d4aa8801e0800241010be4800c0800f0d01d8d480127a3dc0002c1d57d800425b25d4003a032610000608001b10fec64803c08022030f7cbc8030ccf33c00b0c91cac011e0fbd30001a023bcc04d8,
  0x8050930022e4801209724a5000028803493c0f0002a083a4230000fc80180801387000eac802c069e44002a10ee2000ae0802ff500367c805208027530398a080aa2800005d4d46c82320802bfd00094880b64a00b40042023168016824510800be0756fc000e09e711700001080543cc478000408001cd00a7a080300825bfb0003c0804a6d1ddc02620800049a83bb88050080050b004898807808014bd0085d880100800d130c1ae8802a01bec400426b60a0000c08029e3058cc880d49e27e0001e598e4c046c02387400361e0360005a0e63c4015603b4c000b6080096b03dd2c807e08017410022b8804c080fe7b0006c0800e0800c2f00179c809c0808aa30054f4802e656a3000180805e570094e08120080169f0012608038ae8270000a1d2efc001e4ddea0008c5aa498001608004e108006650044ad002601b0500046080094f03756c802c,
  0x801f850265b8800a0800277055164801408003fb11c294806a08007b50e57b88012080178d001adc812e18ba280040080b7d3001698803c0800f4f001380800604f95c00540868725000174804e08000df047f708080080023386317081180800095080049d0447010084037ea8027c2781000014205d08006008001a300a138800608004eb05c4f4802a040438006a0197dc039045d65c000803635c00182db17c0012943d60003008005db2d3d00800c7cc9280022080036d024d5c800e09dc95900000880242ea0c0000407c8180060080127d0019f8801a06160c011a080408701b7d081a208010a53b07cc80a4129fd4006a10002cf043170806e15a84c000c0896d5b00001c80a00803d910022d480080802c8101f694800c1d548c003048a094006c068e2400220800ef9450228806c0801e0b00e100808c08e057300002880dc02bc5003180800cfb0012008032,
  0x88698f00003482a0381d24004c080125f000fb48012080b9ef00033080240803d9d000498806c06b1900024123468000e0800d1f015b84803a4d08c80018052488043408000e56618408018098daed000010800a052524004208016c300c4688012080092b0324fc8086589448005a1bca34006a080a97f0024c080664abdac00860e5e88021a0969cf300000c802a1b0360001808005e73940b080140803b9f0082a8805408001858fc4a08016080047f004494805a01b18000ae080006d02e80c802a09d35000780805d790005a0804e0802d9d0123b4802008053ab006b44808e080095f0024d88074080071f01d20081ce3129dc02d00804b49011b84804e0813fff002a88800a8f463c001a100001330452080548abc48002222104c0002080402b036050804c0800acf02ee788002197344029a08024d908c7e0809a12fbdc00c60800d0310482080120826ca1000e7c801a,
  0x800bf5001d208004080f8270006d88018021948002408012cd0031208050080181d012dc081600800b9301ba80816a08bb0eb00004480465632200188080006102ab50810c02068802ba08005f3184e4480363893a8001028c0f800800bfea8001e01aa140004c46854009208116a500035080281fa4c00036b06de4000c08009f598d17480384c50a4000a08003e51fa1a880080821e2d000268803609173230000448060080156704cc24808808008ef03bd84808a02c838005004be48000c221ce000c4134e0800a24300d4025408072110030048046083be0000608006ad022be4806e01c17801e60800053080006d044df500dca24d4c02523c77d000fe080314b0032248006080098f00932880301317e8002a01fc5400109d1d5400ae08025cd003c1880ae058ac4002008008e920ecac805a08027b9009538803a01fcec00a4,
  0x28fbe80042bc0e34004073683c00140802a8301772c8006cbc1700034080001f1631b8808408016cf0343e080140b7e380030731798000c080102b01ff00801037a9a00002080096b004d4480360822b470011b0801e0800ad90cd2a48036b205c8002a08003f52c3f448018081048d0050e4801e9d0c4800ba080b3030005b4802a186c40004808090c10003d0802808018df02f46080bc1c3228002409a43b900002081082ba87000c0b3a070000416bd380048048a0800723e292c004a0800c6102110081501b88600244839b980018019ae8000208000fb188e54807610f848000c0801b91004ce0802c269d980088933ca8004a74d514002408200f900008c815c0802ba3001e74802a080035f00c8f0801e0286f400ac0800edb4d20d4802408070270107dc801e08026530040f8802a080019901881c801804e15c00aa,
  0x16e1f80030c31ae80024acfc800012080d397004044801e08008ef019b60800808004cd078af080941c9a88002408037c9001ce08060596fa000024f62dc001c080075704e3cc80aa08030a9034f30800c08006174cf8c881f605426403a2080013708a888809c08007f73abc908020084dcd70003b0800a165b04005c71b1740004460614000c01c854002003ef84008808005fb004d4c805015aae4002202031001dc12c05800a004cb180014287830000a0800713289824800c02358c005c187264003008044db001fcc8058080001f0da97c80fc02673c01702c375c000cc561ec003c080016f070274801201d750004c0800a9f00193880500d5e680036080025f0576ec80180f75dc0052ab904800180821ca700088883e4147ae0018608a441f000054809c0801a8702457c810e0800e71084300805c,
  0xf4f8c00b43d9b9c01dc080d2fd0025b4804608005cb0e8e00802a08005e701046480ea08046d5000f18801a081732d00035c801e0f94e80012080534b005fbc80100803a1f00054c805018746c007e080bfa10004d8804e8abffc009649654001560b561c00fa080f6dd005820800e080138101925c805e0802b4b005688804a083047f00094480d207ebf0011e080033d080043f00d8b501da0800727006120801408025e1005a88804c08ab5030000608084080143307609880320800aed00661c80e402765c0040025df4008057a634007c08000bf08000df01932d000e08012fd001438802e08002d70a3434805008107770010c48012022778008e43194c003208870f700005881020812deb00124c83a8131aec000408002cf6c1c44800c06906c002c2e451c0042b99c3800a001daa800ce08192bb00017c813e0846fcf0002b0813808008db0253a0809a08022e5009c6c8024087023500003c801e,
  0x84f8b500030080200f6bc000280800025062370800e0abadc00221571d0003876b3200022080739300e88c806e01f480006c080042702d1b88094080038f0be98080b0080028d0800425016fa102620801da514eb0c8044bed73400760ccfd8000e045424004e0302b000707cb6f000442f11e801840800f0b0012c081527afe1c002a0800dfd6e2eb8813626873400660802203001f508038080026508002f903f261000605ebbc005ada1160003008104e7002200800a0dac04000c080e93300144c805409d5cbb00000c812e0804d95029810821c0804c6703f458800408008dd01b4b0803c080869900718880b40800c8318e4f080746dcb08003a08001911ebae4806806a7ec02140d527c01f8080561502d7a4804808009d914b2fc80020b73e800dc08009eb47a060803008075250047408008080010d141790802405ce780078908c78006a02126400fc,
  0x129d6400285a79a4002c081740100010c801e0800277008df880189c05f800160800a7512cb04804e11ae70000c038928003c0e2680024e08024bb0d35f4837c9ef0f4005608022e507e1c0803c85a7b8008808003d10135188026d4f5fc00300840bf70000dc800429bcd4007e080a3b70039a880860802665008f2c8018b04814003c1b89fc001821f8e4001ca793c40048ce010c0012080096b010158808687a64c004e0801849000ad0808808040bd000a8080e0174a4000a60802c8100069c80b60812659000ed880be0800df300666c805c022bf40006080b0530001788006d966cc007208005110118a8800408000b508007d30207310050392f30011ed2eb2c018208337db0004d0804c041a7800361701cc008a18000171ee148834a0803e4100545c804e052858006a088893d0000cc802403c45c0030080033bbef6d48096,
  0x390b0c00460800335005028801208da017000024800e0800bc303d8f88034080a321003780801a79cc6403f00830db50009ac813808014cb06b38c81c008002a1023e8c801809bee9d00000c806c08002870472d4805c0df414009c01a9e4001008070a500d464807208000e3011880805a082cb0100051c8066329100002008003cb099dc080e808008ad8fdb708014080059f53bb68802e0822c5b000744804852629c001426d01c00960807b9b000ff880342a8220028a0802ce30467cc80a8abe2f40042080149f27b138801008000133a9fc880a408009fd0022d080340801d950133f8800e0800dcd0af6848054086929f0000ac8028080359b02106c80aa08000f171f900803403d9c8004e104b4402f0452234005a082989d0001b881420a0d4c000c30005401fe08004fd01f9b0800e0b4ee400184a165c001c0800259032424800e0800089080048b02a111007e0800a490069648148036564005c,
  0x80c97d00372882c80c2388003e0bbe7d100000480883fcb7c02881ddad4019e080898100cf0080c602619c00900d985400d2080062f013ad0808a0e1ef4002a080017b020088800e025bdc001e08005bfa235b080100800dc903e8b080180801393280020800e08000bf0a04bc800c0f218c00240800ac102c3e4800c4e1744002402fa340036080048132b408803008097d3009628813008a2ee10000d8800e082b0db0003dc8450034f7c010003522c02ea0800e6b0b7da8801e0802051016ad4802e0803263031bf0800e08065b90010e48010726b04012c0800be10071ac802a080045500ec288048694b18002408004450582f08020025630001008017e9000db0812e080014b080044902722d001e0800283005f788004088c515000090807e2af42c006c1b2304001a080043f0046a880900800f1700b13882e60801d41000c6c800e07f2a000be19b95400060c77b80032,
  0x8e639b00006c80627c11e00018080017500c7d0802404490800280adef800028f5cac0046100001f47d22880060800059080009d1a00dd00500806c7d0008b4805e3d4ca000b40803bf500109880020800f470a85a48024bfd614007c08018fd035fdc8050080963d0001dc804c080b98d001eb48012080240500790880682a470801a20807c07002904843208002a11f37a08306080004308000e90bb6bd004a08002d7271880800608016750a397c801e281c78001ead1cac000a0800aab0f6fa8807408002830085008054046dc800182a8e1800820802149005454800c0c7fa4001a0809a750001b8803cbfa9a000340801a9307af888030080e275001e788020074968002408004e100bc90801e01f0fc0010081378d002c64800e08026290009e8802210503c005c031d1400060800c3107a21080182b2e20005a58185400120a0ddfd00000880fa08000df080028d04a425006c080010f016a1c80aa,
  0x8029030016bc80200805afd0015ec807e080834d0014a880164766340054080044301eb3486c608080e7008658802c0bb7f001420821d8d000444800637f14000260803367054f6480420800293080050b00c43100280801837001e6080180801369007ef0805c080094d55acf88012080082900301480ca08005d113fb008008080042d144230801e08005cf3ec6fc804008ee553000054802602cee8001808015b50029d8800608061930021ac805a08594e50000c8806c082bff30000e080100b760000722d660c000e0802c17001100800a37e924002008008151992ec80180809151000e54802e598860001408c228000a0a2414004a080366b0006508144084cd450001488660b3ad8800ea0800dd508a394802e08000e908001a303dfc9005a080089b24384c802c51203c01006479dc0032080b0470001e880400c1e48005408005091704c0802a13df340024081f27700120c808438757c0006080082103f2d08036,
  0x3219a80048145a8803b40800b5d037b308188080199701e3e0801808017ff000f10802e08027370337ec813a08001b701f120805206a4dc005a0800f590239888020080010f09564880ac0806e9f005e5080380822d1b000140803009f820001e08067bd002414802433821c004208085ff000208815406fdb0003c316cf8004e080030159cab4800608001010bec5080260b31440078080319f026e3c801e0800557021e1880e401d51005444832b8010a8407b4000408009f501a6f48002129aa8000a0800371017994803208028ed001f90801c0800c83001ff8800e08021fb036784806a21370800060d368c002631ba10001008021350010b080060801051002a2480620800ef90dc540800aa63d64001418cebc002a06709000f404e8280098b4cb9800ac080a15300084080320b528c0042080634f017c08807002cad8002008005a7040e68803a,
  0x63bea401ce08ca00000e08481f9000254801c08002ab8d2784800817b204000c347684001058b60c00320804b31030500800c08037c900ce688030083faf9000068803c085232b000250800a01bce4000e0803d3300ffe080d208004c108b87c8010b2a8ec0048080986b000294805c1442e4002a080082901e68080580800035207db0809608002a501842c802a08001a51bd5908456c60a1400c2170420001008001bb467400803208012470ce38c801e08006d304e26080420bc354001205a8c8002e08047ed001ac480b0080184925009480ae272e600018080795d0097d0802a074504000a0a10b800020800c83020f0c8030080358d003ebc80300ea76c0048a42aa400e4057cf4009608a94bd0000408006112cdc0040144d8c0110082c4a100026c80de0a62b67000008800a0804d51004fd480240803f8b013d04802a080002f0800101c0988900540822f91000300806c,
  0x800de5004ac080040790f8005a08007611fdea4804a0800b89005c908184080cc59000258800c08004ff147090802a09358ab00000c803814869c001e08016a903f7f0803621d3ac009640839800281311a80006080317301073480ae080003d0800043137581004a101c1403ee080161b0030f08104080017503de5881260808db5000314802e080652101416080368853b4000c030084006e08001b100d70082160863eab00003480a0133cbc0018080040958502480480801319003d2c8020076e7400580800283047874805c2dac7c001608008cb7ce900803c0bc9b8001e0961bc00081c1ad40030080139f38417c803ad21ea8000c080a4d50002d08098080032901c8a0808a080fe5f001e1480f4019ee40222101b20008a01cd4c024608008e1b27640803208103390005b4802a14060801240834c00008a06970003007d7d000721a1c1401a8,
  0x800bcb00851c803c1934fc000c01b134001c2e4664007a0802359002fa8806608016db007ba4801610a0a000260800acf0080ec808a082bb2b000640807003fae0082808000ef039b70805a198264012608015171119f08044081227b002fd8802a08006110071ec800a03ebe00014082659900063880040800c0b029730805c5a13d8001e080018d00bd7480280e4ffc0008083aa170005ec809601e8b0003608004a317f21c8010896364001e1e3558001a0805dd7000d04805407c25c005e160e30000208007bb48cf8c80820643f80036080036d0631d480020864661000028802a08017b900160c801e0802a7300cd48804208026b300190c819208002ab077f6082162c37ac016c06333c00f20958a41000028805404cc90007809701e5000020801e08010fd0064fc81b43fc29400260826fe9000110802e08c5011000054801a2883e00058089115f0000308038,
  0x256a40044080011501e62c802208023a7012960809236c7ac021c080040903113c80de0a69a802560805f99001be482ac0a8e40300000c80c604a868002a080d01f004c748030370b3c001250136000021e617c00b40d08bc0012080035b4e96708022080c697000a5c802608167390020c080601787800070100000567d220801803f4b000720800b291e428480240f25ec00ba08001f700de3080080e9b4000240800f07001da880128448bc004209daf0001e0800833003c7c804809bbc8900001480164cf038003819c68802ee5e14bc02be05d2f001c014955001b0080001d0800397306e71012e0e161c00102787b4001e0800a21001878803808046390045f880104ec438001ec218ac00080800b8d0020ec80ae1a4940001c6639d8000c08011e701da30801e13ecfc00447ef374003a435fd80032,
  0x22f90002a08004cf018d94800cb3d9440010080001708000530d2055002aa699b0001e05ec2c007808005a702808c80200801615053b8480ac03abfc01f4099470700001c825c0800e9500132c828408237830005d48016113c28002408003010f00f080260c61cc00061de20800dc0850de900006080260808ef7003cc4805808002332d279c817408000a308001af1a3515003808035dd0037fc802a255788003007aa2800180804db30018c88064080002908000b5ce12a1007e085fad10000fc8060081b9110006fc800e0a46d99000008800648b114004008030b900b6648086058a5001a210ba440068080015d015a8482160800c8907c0d080ac080004f6fb5f880c803207801662596ec000c25470c00087487840028042e9400327b58a0004604380c002401fadc0054080076d1fa94c80320807087009140807e09ba75700001c80b203afe0001e1b3dec003c,
  0x7fee1000aa4e07c400240651bc000c3a60cc00f60fe170002a21198400461d1690004a5e1cb4009008002f50062bc80360a9ed00028080666102136080383fcdd000dc0800e5d0141788158082841d0000e8800c0812faf000130801808511bd000380802e0800a9905c964801408254290000bc801008014590169a481940546c4002e0d1628003c08006a197ad60800201b0d400ba3e20280010a95d980006045f24000e17eae0005e08027c1000a2c800202a3a0008223e0ec01400801b6b000c448190d8695402a20a5cc800582345e800020805aa100be0c807608021c1001f38803c291f60009e2a3d84015409a074017a080015d0616f880ce04eb5400400814c39001c8c8060082d11f00009c8014081227100089c800a9365100074789448002a08009ef74da84803408036af04f974800e,
  0x9e42c000a080065508d0d88006037ddc00141c1654001024444c0084056634000608041ab0009c0809808002ef0365b08078084c181000320808e2d4dac003c080023b02115c8030080043f383a24803608001616c8c408062080598900047c801c0804b3100ea9c8012081023b0025e0800c01c638000e03022c00180c35cc00720800e57003608801e08012cd00221c8012080b0e10085488142300aec020a080160703096083300800bb74e570080020802c5701ed1c8024082abdd00013c802e04ca8800260800b57009304801cba246c00200800d6900119c80280802fdb0005ac82e4420ac4002e04e960009c0800d0101e498802c080229f0420d080480401000012029ddc002a954a48001807632800300800e1d14a9c8801c02e2c002a650c48400b6940a98002208090b90111cc8062059800017e08016930330b481d41f65540066,
  0x23664006e401218000a3a80fc006608004bd096528801408005d194aed08090080771b0022308042082a4510001048036080a0db00074080600800dff006b80808a111de4011808014710086dc815e037580009c50d8780010080f70f0001688050080017f029c48800a08000e5020094801405c92c002a1d8d680010080299b01d1a8802a1f6ecc001808826c0194148f9c0448080a6ff000bc481ac0b4e840058080039718a0ec803017892c005c36cf2c00ac3e32140024080015b0190bc80020803161000c08805408abeb7000070802e080373f0130ec804e08009eb050628800c0203a0002ad5747c002608003295b5680800a08007bb005ba48008ba9f4c005e080442903e8e0805c08003f114b17880963f60ac000608005a70811f080be16461c000eaca1380010080004f0832988008080064d1107f88054050fc0031e08098c300051484a4,
  0x40c5a4003a49017000c0033db0001210000473df6148018080a40f00291c80260b4af0017e08066cd0073a4803c0807853008d9c803cb66454004208000ef080014b043a41005a089a6a3000024800c3071f40020064c4c005a0c6b0000060803daf015e2c806a3299a00030087303d0000c0808c041d380124083541f000060839e0800239007ae4800408046d3005904805001e5ec0004080003b047304815008003f500fbc4801e080013901cfc88008046e08003a0800e9b096a14800c08046a900633c80bc080cf9d008674807008007450b93648044080163d001cac80360800059080006526dfd1002e33057c006eb3b708000407b870001a081177f0004c4803608f38dd0000108072102dc400400803b230028a4805a080060d003be8800c9a38600018080013d0333908086080d12d001844810608015c12fa7c8811408028bd01a4f0837a0805c4b0009c4812002fca4003c02cb040028,
  0x63c84801ce0b9e0c03880809a75003c0c800c68f22c0068062ce4001c079ca4007a1542b8007e08006d981775c8004084206b000534803808003f51439e48046080036d098238800c0800d55089e8080a208009eb036e1c80560633d0017e5255ac01140801e8f00b0c48020034d1400541b91f4004608007cf09298880560c09f4002808041f3002bd4802a09e9880044081560003c08038e1007cd88016080010f080033b01d5d50006080055108006bb004c5100780801bc50364808038080157d0097f0801e08d404008227a53000c2080065512e5cc804004f3ec0042054e2800a4080139311ef0080120bcb2400ac08010bb0493748066080413f001c388014092d5bf000010819e080625101b05c80d881014c01320804255036ec083a2080f47500024481120ddb98000609b49c0014080056549f28c804008a9f550000848008505f2400480801ead0b40a48060,
  0x92f0b5000014800a846318001e08001330111fc80720804db10004f8801208002930211d48060086d0c0002103ab0006c079918003601c1a4002a9dc018001c6d6b60001a0804e53021cf480662711e0009a099727f00000c802c7a866400340866dc008c3a753c0064080064100b5a481f808186e500050481e8080528101348c833a0802f4d0127f881a44b8e50000608006a110835480380800dfd01255c8036080141b0121b8802488586000460802a89067d7c803c0800185080035b051325004a0800a7b0352a8806a08001676f8b14804408b62f90000ac80720c38c8005808261a70007f88048024588001a0a82d4000604e0080090080013300c358803c0800bb700797081f008061b5000750800802d88000708a67200006080011943470c8002080d67b000130804e0930ff90000148022089f9490000308012b0211c006208067ab004448803c08029d70034d080fc,
  0x8052bb0003248222080cf37001098801e080941300c4d482220800bdd05368880440bc96000724c0ef4002a03a928000601b8b40054118b64004e020038029e0829da300014480d808000e5080016f2aad4d00020800bb90247e880181119680010080546d0045d88002138e7400480818fdf0004fc80060801645002468808406f73000700808c0b000450804486a77800240800be9002f0080100ee260001a08000bf080022301a0cd001e0813d00048080035500e0e0803a0bb31400da02fc480066081dc4b00008c8046080001f6df92081080800139019650801a1a99ec008208000610902b88002dadcbc000c080013d00f78480460800305d4c37080fe1f102c003c84d6b40024b30f2c0288080374f000b8c810608005ab0083e883000697680002064e7c000608022bd054c68805408011ab23e4e0800420ae5800ea0800a3903842481320800059344160c16a,
  0x26e10006089b0d0004c0800049031128817c080078d0339a0808a78820404f001b30c0006c93c60001e080043f022ecc802c5750740114080443b00109c807c2177dc016e0800283010410800c168f7800da01987c000601c0780078081848d000308801c083abd70003308008773a800016080a98b00c8348020080be5b00110c800a080004f083d00802408025010016f8803e08062ff00061c804208031030021b881ba2f36f4024831a8cc010231b01002a00210b0001014bd10002a08fb8d50000548026083aadd000190803a714d74001e0b3d00003659d7d400080807859001bbc83a6080bf6b000828806e08008c3045a6c80420800859b308588034080112707ad90803208159ad00047c8052080006d04759880740800dab08e580800408018f50009188014501890004c080531500502880bc648f40000a18e42400a2050988013e,
  0xa9923100000c801a0806c670020508040566b500008080064701112080ea08003290c0c448082080025f0300d880e66a50140472080079f059c88802679052c001808adee100005c800a0321a8004a1fa90c00160801981003e58800208220910000bc800a08022b7000b708092084036100046c800c4f441c003c2fcb64002807f47c004808855650000e4803005e68c018e1b00a000be07ea44003e080062fd7e7188016094344005c4368bc0088080328d014ba483b4080268303c0e4820a080081507906880a8040188007407a600001c135978003c0802b4b06a9b08026080096b0044fc801675ead8002038d8d8001c08001b1049da0807a8473ac000608015bb001720802a0807685002a4c812008000b30206fc8070080041b3cac7480a8080006d06b274801208266f50002e8802c0ab760000c0801a2d003118804e087a1d300004c80120800f4d190e88806c,
  0x2a8a00000e97c33c007c0800053084534802408a18c001e080094f002d18808c088670011408075e50026988072080004f03574c80c60801fb5006e18801c08027ef002580806878a6d000540804771002ab8806a080092f3762248006110e68002ad7bc7400120812af9000a50822408004eb0a397881ce080033d027fc480220804efb00bfe8803c67c3b000500247f0002208eb16900002481440800469004d7c800208008ef016660806a080006709180c801871859c0072080016704b6a883e00801697004e9880480aaaf4b000008800c0804c610010f080c608013f302d674802404beb400060800b5d0032b0800408004491eefb8805608013d900146c800a080463300fb588038babeb8008a10000c501e634801601f158002008330850008c880580800095080014b0344b900360803701009da481c202ee1802d808017e10e55f8802e1f107c0006100200001e32e8fc002c08026c3018e748004,
  0xc8a0000081589f0003c080833f000aa880f6080260b006ae4819069d344004e0489f00198080529d00276080b61d8b2c00a8085f34000a0accb0000eb31f0400820806ac10052b0800e0800e8f001bac81ec371d4c00ac083f16700036c82420804b65000e6080400801ad70011a0802c080e0d50068988006782974002e08088430001e08018258c900012080034708004b10048fd002417d8ac0054081ef8b000e04805005bc3c00b2080006d0800223028de9004e4d885401680817ba3000edc807a3c4ee802e80805045004208813c01f1d000a22307cc001208037f7002328800208136db00011c800c43d6b40012086cfb3000038805a086b0f500007c800c08038ff001954800a08011d101a35880aa5bee6c004045402c007489410c0208d6767c0044097212100001c8058ad028c00de080833500022881ac08000df080037701171101eaa953e4001e,
  0x83a71b000048804406b99002e6cbe2840134113dd402c8019bfc023604e140000c0be6b8003a300984002c0800aab00419c802e08000fb80c700800e672214001208000896cdcc080a808865190000708010081219f0001b08008080009d4653408088080f107002eb08024080001d12b2088054097ec000060800ec300180c8024370b5400440806fcb007aa480ac080052700657c830e0804031002a708006080137b048adc80220818e71000c6080741df54802ee56c72c000a0949aaf000018800650c16c00060b469000cc0804bf1000d08814604f40c0028b8d1fc0050080009708000b30ac9cd0016030810011409d21800920829fe900063480040800355085f14802a0345a8002c080bc3b000ad0807e082f27b000064802a047020004c081544f0009a882ee01c59c005608000e91c5400803680c5c40024081a7010001b4800a094d71b000018809c,
  0x46688800360806ffd0043c480e20800841049188809e080403f001a9c801606e19000080543400084c101d800180fb0d8000608025d90010cc80280800da300b4b4800e12eef000e2080028d00936c805a0735780026080c8400047d2b9c00060ee8d8006604d9f400120807b370005b882ac080aee300bd3085dc080008b0d0c68800608004c702864480240cf0cc00360811617003f78808608016f90cdd6c80243c3134000c080008b04d9cc808a067208001e5ef8ac002e0800ae72f65e0803009b4000002041f24000408002e3006ad480020800e750095b08078145f0000c0085b9d300008080100815d31002160805408007b52afe88800221afe40018083111b0003dc8024083729d00070480220df8780050080a757006ae88006093368700003480120808f3f008a2880520813a2d0008dc8038080085f0078dc803c080211300d3f4802801eec4002a,
  0x80571300bbe0804e62d15c003866dd2c006a080009510d58080360800b57881e5c80320800b1133fbf0804c4da2580024080230304dc108014080491f007d788084080059346216081cc08000610849a8801408003b30044e080701dee000038084967b00005080ca08d8abb000024805a1249f800480802969003ac8801a096c4d50000148054080035b0f1b04806a121998009e0805beb00d394809a04273802be0800e3b3713ac8018080ff71004494808cc0ba4c005a261aa000ac08179ed0004388084080006708002e702a241002a0803daf003c6c801a0800139011fa88064077f1002ac08285bf00073881a008005db694ad8805808001510190f8800c0858cd30000f080202747900012059b3c000a08000b51aa6a880540800a1f001ad080780800a990ab0008008049f10011a080fde5002834804e0800083022660800c0a740800a8c2b1780058254bf800080801f85184eb8803408328a90004b08014,
  0x19cf9c022c08009e331716c82820800985360360803e1086c40118a0f224006c024da4002603ed5000120800f47039e848010080346300354c800e08001cf010750800408001911491d8802008004490112288058b313a8001a0800ed1001844804c08de94000805a69401f60800b150146708272091a8db000014801608003df799f20803808819ad000070801e081e58d001364802a08017410218e0800460edd800121a7ec400063f7338002002208800940801c130478808038080026b013fd0800625777c003c4f6f3c0022052fc800620800cc70585bc85447b51240012c6a6f8005c080011b08002dd05fd21001e03f0d400120ab9400042181fac006a243c1800120821f47000aec801e06acf8012205ec4c01929ec1e000cc08001af042938805e0d7b7400029be9e800b203075c001e04a0580024,
  0x4f3ad0003c0800047182fb880204ad488000c0800511004ca080181dbab0000c05fac8000a11d6cc001808005650030b48090086e9f30000e480360802e57009d98801a080352d032bc4805e0800a610569b881389b6c8800568891cc000a89b90800440891d35000020804808010c1050870812c02cf3800340231f00048256ec005ea0abc2c006a142c08001a8468a400220cb3a0005008014b1045200805e080034701527c802c0803cdd00230c800c0828cc300005c802e33001800200dd9d8012c080305906d46081681786900028080082701d040800206be940042080576d00395880b40828607000af08030aaf0300016100013796b694801815ee5c0012080281301bf90801e080cce90011dc801e080221b000c4880de2d0b1c001a0800011101eb8816008007bb21769880087dfc08000a08008cb004704804e0281280146,
  0x3acde0001e0fd0dc001c0408e4000c5bb39c00b4080010d0992c4803c080002b08005f30a1d0d003261ef1000c408010250da4188020080a3210011f8801c080041b00a290805408000e505500881fa08003cb00a2748078a62bd402f208024c510dd60839e1743c4002208090230062a080560800bf57636fc800c080421902b624804036198c0024085aac004401f744004808006f70064dc8040080010f01fee4806c08246dd0004a48012080040933fcc08014822f58009a08051cb00048c801a082373d0005f080540811d25000218808808002bd09eef8801e080152b001a04803608009eb020bb080360d18ec003c08083b9000f24803265a598002243a5d4001e0801c9903553880440800d7927e20080cc042bd8021cd4a910023887f84004d60c7b8c000c071134004e3c38e000180810601003cb0800408002e368fd48803c082a8e70003f080480800d8702b3e08078,
  0x80090700224c80220575100042080020b0231cc80980814b850001c4808808016e50092ac801a5835f8005808004d500baa8808008012bf0060b880280802659000ac88336080048b01f7c4809808008e1001d8c801e0800115018200803608041ef0022dc80ae0203d800580801a930028c8800e080033b004f6c807c2f6c7c00e0579bd400de2faf3800247265f000763e16fc027638b5d80002446b3c001c73f494000e08b7fb3000080806c080006b080035513c2990018080387d024d2880720807ef100115c801608017d505d2288014395e4000300801163100760802217ea6400966223b000200584f0004c08008bf004e48850408006bb007a70817a08290930000e4803808015f701285c807203b4b8000cc65cb0003c0800c890907d8806c080147500232080120800a13d4aa94806631d3b00024086cc8500003880c00835a730002a880040f2fa0006c1e21780014,
  0x8383b70003bc8078343a9c00240801ef702cd4c803a080052f080055d0061e100120800371060b9480540806f7d00b64c80320a7750002408016ed0382e8803a1459a4000c08094e70014dc80861439b000400802f11017370803801f1e0005e08005e7421b54802a08ee90001e08009eb01343480086a267c000675f908001c08001c9064b00801208005171a12c484fe080009d48546082c60502cc00520726f0001408002810b3ee88082042b1c00540a86cc0014209ce4001808227dd00028c80600800d550117f48004080e6bd0008dc800ea38be0003013aec0002a1c5bd400347f89fc00080800b99005d448042081967b000350800c0800089080037703e0f9000a6f2f3400980e56cc002e080055725a6b8806604a04c005a08000977e1d2880aa080492b00e52480a00800529014f64804a08003134a7dd081544c4418015c0800dc900db9080ec0800d8729c2b880a2,
  0x2c15801dabefc3c005e08001fd14140880124fb384003c64ee3400980832ae90005ec8052094a69b000018800808002b302b508800a18411c0044080136d0081c4804808005ad0270dc80520800f0d2f9a4880ae08401990000cc80ae080a10b0016208050dc1bc000121ace6c0082080089b0e1ca880660682ec0078049bcc002086d9640046d71330001e080510700108c8684d8de240060942b640014255d94002408d9e8900002c80b82a8cac003e08019b503c190805a08091db00035c800c76913c00ba0800ad901b95080283bb4a0000c08bf3800480803feb017088807a028e2c003c0824f9b0001b480d2080cfd1000808801c0800acf0060f0804208008cb0236ac801a0814c450000e8801004e8b8009e080048b0f426480161c0890002c0740f800100800665c40ba8800202ba9c03ac08021af0f6f0c82c6154e700222,
  0x8055d9029dd8808c6e5370002208001a500ac8c8050080137b000fec809c080d45f003a84801e0895387000028803a08012410079ec805408003e50219fc81640802a1d01f654801e080597b01166880100800101037008800e0800a8b135244800c08008bf001e648046080a0e5006018801e080b5670053ac800e1c33a0004607a0ac003c11e8840042080314303379880ae08002a124c7ec8096203a90003608004cd039b04874a08012fd008fd080325cccbc00360801e0b003dc08006021bcc000a0377a00012166644003c0801cf304a5bc80064e18d8000e0874fd500004c80300682cc001c0806f6101c554806801e3bc006c08075fb017f0c802208013f3002bc8801a08003a102b55c804e1409c80078133fb8004c080033708009f5004801004e08028c1032e4480f28c9180003608ab3190000c48004080794b000264802402bf4400e604b728007808014a11fae4880a2080dc7500044c83f6,
  0x800821003a14802a08000a7080013d2df6910026bfa074002a02f53000b249a5a40078080824500de2483bc080031300757c801002888400863ebf7800041f731000245b43b8002408004e1031ec080320802159002044802a080661d002e28804808022730008c8805802089800128e51d400200800283005bfc801c0800eb104d6ac805a0814cd1000528802610147402580803d79005ca482341802bc008a109280009a1befdc00d210e4c8005402cd0000360817843002124801a08024050045a0800c080754d011c3880480360e8000c08000c7014a20800408003b300f8b8800eaf801400b20801051001e78801264ae8c002a2e31a0002608000e91b72d480c009779d7000014802850dda4004e6634f8001a083a9c900061c8126051c88054a0800511067434801aaf6a20006a14877c001e11b4100026080e2ab00020c80ee,
  0x80d94f0004ec80de1417e0032008046c700142080c408011c301c03880ba080187d005a248186080018500be98836c069f00004a080e951002354801e54f7d000124957940012088d8390000288064080035f013ce08068080a5f7004030801e085a8950001648004080035900fc0c80320800b7b1109f8801e15de74000c08042dd0030d4805e080163d090a98806e1f375c000408006ad5539d4801e86f6580068080051b002c48802e08001b78dbb1480182b6eb400da0804faf0002f880d0080183503a2a8816a080002f08000834c825500ea0802da908e16080400809d2d00336080b008022bd004f4080243defc800a008011470091c8801208016932c531480f0080b8b700015c810aac0de003fc9a75d8001226765c003008191e100193c8004cf4044001e08003770052e0805a09bc88d00000c80240371f400260804bbf000508800a28410c00140cdd3c009a080a59d001368809c0800a2101df708096,
  0x81d7ad00013480b205bde80006080094d11082c8056051be00010364d40000818ef90008430cb1800120cdd540066028f2800b202b38c003c6206ac005002faa40066080001f0a1bd0805a1fb4cc00189bf95c0010080042d010f2c8050080016f05279c803c08004e10060f4803a373fe00042516cb400b008008c3264184860408001b7013c2c804a082e1db000b608030080025118478080a2081683d0007c4802e080006702e4a0809801c130007008000293b89b0801a0810f0d004e34803c888fc400340439d4003898bb7c0028081e3ef00009c800ca2455400120801127002f4080600801d9f01f200803c0802c93014598801202f70c004208004fd3aba20802a08000430dcb54802c3451c40046080028d779658808a0811c71000d44800808324df00010480220800d4f0018c0801a030d7c00c0042e540046080048b16c8008012,
  0x80044920b360806008071ad001d6080580807957006870801a42b434002215fa9800a208007cf006f548030156a740068080125f0b7eec800c1522040036059900001008246790002a080e0080013d0327a0801808033c10100f08016033864000608014590012488020068698000c0817a8b000b20801c080d06f000e58800655704c01920800c910651a8806610c65c008a08021730625988002080028d017a6481a2060f90006c08005d58929688234080b69b0008d0810a080011b03e78c80ba0806409000da8804c28b4500020141a30002e1a2e8400180c048c00ec080009706427480520809ef9003048809e0807fc90028fc80043f17ac002005cb2400040801163007a6480aa6df1a80024020000004217e9f400fa04c42802ee01eb7c02d801ce64013208034ff00ec38804608072a3002064806c18c5640012415d70004a,
  0x8001cf080078d00e039000a100001d42d074800e10c9e8001808005f301530880244c5e900018052ba0000606f23c005801e444001408015c500199c82b248185800ee0816b400660a5390004408000f101dfd8801e0800d8501f5f4802208008bf009708801a080048baa8ad480a80801d5300097c81120800b3f0411c082901224e00070080008908001c904ac4100b664efd4017a3214a00012080068304057c803403a8540018065f640036081177f0000d8800e0863140012080035f0221c8801c080370300054080380800851022c10811e08009258d6e7c80326f4370008e08004cd031e9c8042b84b50003c1949880054080033d019950804401e6b8009696d35400040800a1f02fcdc801a4800002c49348c084080089b002158805a0800287006574803001a3240550197db4008c080006d02b0ac801608006a39ac20080780ea450004e0f52bc004a,
  0x260ef8002a03ee140014081007900159480060678b000460813559000d14805c0801e13002d14803a2f7a08011c0801cb7008f608046080857b00960c80980502dc02940870e2900013c809008a22030000ac8022151cc8015208c1a40160080808f000354801e11a49800b0081be65001628805208023b1007044814406b994007405b48c00480cf514003a2c3580000e408adc0058080044315adac803e081091b003398801e30cbbc004e022520002e08000ad288054800c08092bf000b7c804a435758003074eb3800640811449000390800633f8f404580800be9159dfc808266d23000fc027018027601b21c00200a05a40010080100f2e78a480c0069e340050500b94000c5fb2a4001e0676b80078080b65f0013a8805e080271908d56480ba17f8c80054080035f21a470802a0bd7a40032,
  0xa2c800024080017b009c68801c080156b06a50080023f1754003c08006c500413c80280813b1100030c806e080010f062ae880340801c73021330800c0805123001578802c085c815000080802403aaf8004608010e7001b9c81084c878c04824429a800120802ff50090ec802a080006d080028d0cb0e100960a831c002e08000c108002f50880c9001a10f15c00280800b6f00489c80062fff5801440800e7d079f808120080673f00324080980813625000a90803a4ba9a4004e080003d1eff00804408aa1a1000058801808000f10256b8801c08008151dd030800e01fa84007e08175e500011880485b3e2800a808074ab006ce880d0080028708003df00da89007ebb3254009e080025f04d840821a080780700d494829c05fb9c0046080f9a3001188801408001a3080065300c021000403598800c008016c305ebd880f6080d6e1006edc826c08022f700562c800a08011ef013740806209c9a4000608037f100043080120800d8103b974803a,
  0x8009a32d3840803c01b19800b408006550050a080fe0800f6b001fdc807208406bd0005808006080095f3dd8dc803a080824f001500800c08012c1205f98802406702000cc025db8000619bf54003013965c002a0800a970018d880661551fc0024080025116c104813a0806b41005ec080581583d001b608006f7138b0480d814e6a40060080015102b944804408046430097ac806a027138001a10fff4000c0cffac00340211bc000808051d3037cc480460804783015af880380cad48000c0800623176b00801808000c1079ed0800406c0a8001408052ab01cb20802203144c006008016af003c0c864e0ca5000318584d900008ba88c0001208d86290000148004081356100063c802c5d6cd4001e080012539400080400fd68001460618d4005208004fd030cf0801e388c2c0002025070001c01dcb8000208005151d97f4802a,
  0x800ed1001338802c923660008a6922fc004c0800ffb03009c803608001cf00c58880380bdb9800060204c4004c080075512a674802c080157d015a648018086446b0000ec80ae0800641034430812a08020c3004524809e081c9ab000a40816005988002d2080308500d76c801607cc50002cb242a80072143644003a08000110800029459c01000808080a5004670802e42719400140809995004c64816c08047ed00087c80b008057ef004eec825c028cd400320800e71000f88801eaf6bac00d608008ef0390f0803832e940000474248800120801a2100b2d4800c08014bd02990480120816f610025f880c204fb34002294cc50022a249b5c026a026458006602c684000c080136d0011a480400801b7f033c5480865a0fb80046043ca4000808001cd05a9c4809a08001d33dab688026994d8400701125b4004a0800c890cbdc881da1c4564003a,
  0x8007270056bc801e0803c850427108028080001d0ea48080546af8a800b40801db7001470805a119e2c001a582088008e8fc514013a3d5ef8006c0800ed5033b2080060833dbb00061480460800d8b01b9788098630b7801ea0800199031d1c821601a0880090023e9801763d361c0240080567102afa4808408009f544cf3c8052080722f0119a0803e08042430160dc800a380430003033a9b00012040434002608002dd009a40802a0807967000c1c802809d74c006808003b305182c813016c6ec006e0807aa1002c908004080006b0800125165b29006e03dd3c001e080c1490004d0810208002770439048108039c7c0396080035f1bdc7080163892d4003208006fb0105a080041a2968002a0835b4b000564802a08aa581000030804e6f98ac005a082505b0005a08084020f8800c0080d5230013f881f852e408009601b7a4002c080040f00c4dc8076,
  0x80112d001118809a080037308005db00b15500300816a2d00047480306e5c5c00500805f0900025481ae08053f5000588800208020e7043454805e0800043044c8880e6080644900299c82ac148f64005a082413d0001d080ac080127111c0888084080833f001f5080322ba72c001e081ade3001670802e0808d7900588c801808008bf15ec7c80320800049036220814a0800be90150bc827c02d72400220806f0d002af080204c8a30000419150800840558c0000c320bf800840a63e000060219e4005a080042703fa208098063950000c080026900f688802e080121f0be5b48122080060701d76880963158bc001608000c101812080c00efb2001144cb82802dc080018d676bc0805608be5bb00005c80240801615038534805e01c830006e081e9c0334080017527806481884ef994008e0800e2101f560802615e30c00186ec30c004c3bae34003e08012af0018708042,
  0xd78dc006a24d470006e080067f00260c80400811c03001494802408000c114eac4802a1f68480078024408006608000b307aafc8152080c0bb0001d880660815db10004fc80600802659008da4810606e4c0003804193000460802a830025a4803208009070021a080280850daf000390802a080588d001c5c8002081ab8006408021970009f0808a0800611009e348002080c2530003c882c808370f70003d8824e0807ea7009a0c80c402a1d4035008004a30095bc800a506430005a085f44000208001b1190bb8800c08042850010608016216e94005a08000bf0177c0808683b2d4000a08000e9050a60804241b2cc004e26dd8000420802e850015248024cbdb4c00300d098c000808016eb00350c801208004810300a0807208048a100df4c817261d80802b2080349d012e7c8038175aa400180834b190002ec801e080069d022318803c099320001008001c93d96808014,
  0x4dc70000608077e900057c81740891fc00a4080021d0091c480044c4b8c001a0329f800600800fa30130888160038988003008007cf12d338856675fd4c0030080153700161c801c08071ad001fec80024d6cf00004080083f0057d8806221649c004208086a7000380801e08240e90001fc800c0261c4003403fc9c00925e78a000280de3900006081073f0016d480cc0bcbbc0018480dec003008005650d23fc804801d1fc001a06a2c80018136a0800d0080044901ace880c8080021d05dfe8807208048e50008cc80ba08001c1100720809a057aa4000e06db70004c08172d50003d880249a76d000540844f2d0003a88062089c6dd0000748042085486f0000808070081ab2d0001e0804e02085c024e0803e41010af8800c162dd0010e35a7dc00f00800eb1001ff4800c0805a5b00346480661bb7b0006a056f04020c,
  0x820d47000178800a51411c00200807f390063ac801c100033b0076bc808411004c00740801d89009c04801c08055fd013914802408005db75c324801808001a500984c800208039410006688082267834003208008ef0106d0801606fc6c004e0802add039af8805c0b659000a6081143d0009b4805c0823cb90001cc803c080a7b90010cc803c080415903faac8022082228300019880c808014d500b73881180311e802c0c395f8042444be300042088b70b0000248006080b6ed0003c0803608011050033248044080149f08c5948010a63bcc003c078024003e1633e80016813e1c005063b11c001208001cf016fa880ac08046c90039f0803c080003531f068808003f098000a103c2c00200806e810004cc800a0801459095310800c08007cd002dd88014447d1000780804f63000560805e59e20c0086080b5fd007ce880463788ac01522865b80012081e38f000194809a,
  0xcb54c800d87c620800b40e8990005205e8fc006e0804207002db0802a080014b0224cc80c408000590800377089365006208991fd0000d080fa164ebc00064ce270003c57f58800420816e0700021c802c08153fd001a3c805e10212001ce08004ff08005cf007e55013e2e513801e020be48027c10000d30501f0801a08002e7130bdc803413b594003810879c002208420730000c08032080071303e6b4810e082b60d0004c0806c080016f021278800a06e67c00180801d870090fc809e083a643000058802a086451300004c80040983ac001404dce400a20806bdb018e208012061e1c007008030a3000f3c8086089810004c35b8a80062080be75000394800c0801d6302c07480660800e87122810803008017232212d080ee0e4e4c02fc1403cc0292866988003e0896a9300004c806433ea0c001408009430ba7f4800c08024cd0ea43c820e080009d08004a90201490098,
  0x803ab700610c802a080074502bf4080240801d95010928801838360800280800a1f00ec5880060804ffd000924806c0802cdb0006e4800205267000280807673001a40802c0858dff0000b8804208007cf0419248154376a0400320812227000208802a080f209000cac81d81133dc01aa0800977167100819e1948a4001406bc2c00ba08a818001206353c00224164c000b6c915c4006a08024a101428080fc0800e2700637883a829b4e80002033c34002a080078d114e60806c5e36e8000c0801279000d908012103fc4002208004a30033a8800808023f3032c48804802ffc8002e08000df03ca8c800e3293b00004080041901dfb880a408031450006a081380a23b0003a0800d3d0016d48206080a70f00037083ae0800dcd0071e4801208017d50034d080040ad748001229337c000c0a1028d00000c801a0801a510121d8806608000e30163f4801c2f14440086,
  0x2c8a0001c080cef5008cb8807a08041ab0245bc80280280ec00080802345002014801009bb1d100000c8060080032b01abec800622fe48003c08007cd08008e10020d1001e08030fb0075e4804a08104b300022080060801b2f041b7c808a0800a210227c084de0808d370013a48008080358f000c048064080410900075c802a0801b3700a128800608003370279fc80b408000350bc55c80fc080068503603c83c00802417005f94801a2efc1800360810675000364801e0804dd7004cf0804e0837df500067c8018080eae50001fc805408002e3011204801808006c5012b8480340815ce5002484801a020cb0001e04d1d4003a08020c30031e08038288ad00022080023902d51c8068080238304e9148052080ddf5004e78803c2a2a00001808008a50070508006080029301f5e480b40801d7d0090b48062080263f005a5880ac019bc0001a02491400040803c5b039eac80260800c5b00299880960c4f3c003a080f485000348839c14be600026,
  0x8000672cc8108066a6c2ac002e01a6e8001e05c55c003c09a8e5b00000c800eb5ece80024080590300047080100c6810002c605ed8004608005d101896c824e0cb0900060125b30009c065338002828000058e6218819a08031b10009ec81200368a4031c0801bbf001f74801e080226701f98080560800517012034800a0a4c4000500805c050092e0802a289a6c007004847400060803f0b01572080440d73a800ea0edb9c00a601ca2800421fa7b400aa080037101c360800422a50800ea0947ac00fc08024d9001bcc813e0801105085e90806e08000fb0800101069be50082080161b1130d080b408043b500e688815204e82c00ca08002094a98b0806e0828740006080a91b0004e881380b8808007c7329c0005a0800241080033d00cd750092052b9800ea1dc954001c28b53400740816bcd0011b4818c2ca94c001e,
  0x800281009824802a080392f04b55080340803f8b00b268809c084acad000030826602a6bc003008014cb0e2b4480040800fa70126cc804e081596b000a80809e228a9400b408007f776bc2c80180fde74003c1eddd4002e08005030800611007e190050080046300e3a880fa02a24c00de3412080132388a0401fecf94f8000201f9640072080b93b005ec0807e08b49cb000014800c08004a921ce5c80100ac4a6d00000c800c31f1dc0086074f7801a2080f9e9000144803808046c7006ab4802a0a262000220802b31058a048044aa11b40006120ec80036080321700c794801c0803611002db4801e1969c80062080010f6331f482e60bbb48023a0807a4b003084833808004930246dc803a3042c0001e08003770da4cc800813def4002802a42c00e429c5440090080048b0ed354801e08029110343808026c16b8c00ac4337ac0014081eebd0001b48012,
  0x8037f70051d4802a3fb0a800423aab9c019e03b9180018113038014a558ae4004608001df1124b8870a3a5afc0018087a4c500019c80880b133c000e8534380046024ccc000e0802ce901ef70801608000e51bf9548018bfe11c002408005950b7f8480786bcb8c0002645958000a03936c0006033a98000c0800d8100d200800c120cd8001208017a501e21c80360800829065ad8803c08191dd000f60801a23242c00400ddae4000e0805507000e50800a504ef400066e7c900074c1bd58005e0800b5d352b3c803608000a304b7208048279570003208016bd1b1bec80de24065001ae10001610141e4806c080eacb005ab4807208010c926b72884741fb150006006f450000c399a98003804efb80022083267d00042c802608068e1002ff88012081de6d000d548024080065550a0ec800a080dbad0002b8804a,
  0x80001f08000251467850048080649300261c804e159f78011c021aa0001e2fb95400d2506440007608002a136c1a48002080093505f9f0804c08223ed000258801208013bb005bec802a317f40001408000c511091880160a6cec00383f4cb40016080017508001b100d6b10080080008908002e70a7f51000c08144910002a8808e100010d02418c80e4080073700b70c82fa053e20029a09adf4010e0801183095610800208008bf0d48dc800a0802a6b00c288802005c6c8002e08009f58bdb8c808c7904ec002459af0400368ecf7000607b31f00022080628300531c80b008617c00cc080238f0007ac80180800c6100e5cc802a08023e30c58108028080336b01c440800e08002ef01330c80166f5748000e0801849000c8c802e081085f003c00805c1b0ae800240802719006d00808e080010db3d8dc804a09f0a0f00001080940809a7500c858800c081832500231080180803fdd007e60800e202964003c,
  0x81b14b0000b480025be928000c2e1560005a05755c00220806251013c98802004cb58000408959f5000060804ab599f4002808003550044c4802a5eb43800200801f85001508802e080d8cd000714819401a1c402289991e40276080035500473880101cb498000c080144d1ecf9080c00801505023790803c080025f019b48801e08000e308001850294cd00060800013112fb0801808000ef16ae808042046c44006203a05801f0082089f0001c8814010dc9800120c1809f000004800a4c86600050080514900a400801608659590000cc801e080003d07bdf8800e1a0b840004080509f03093c802008003d10a629480a09309e4013a09f980004608d684000c0800679061044802a03ece800069fac14002c0e8ce4007e05f15803160809b6f002acc83bc0800773001e4c807208008295c8ae080240802027000c288018175c88004c08088030008108006,
  0x8005bf08e7f480060800e09268d2880240800a9303615082700802ba303bdf08018081b1b50005408074080006b080006d028a0905268ea24402060800a75053480803c988a7800040b670000140801e4f061688807606cf9c00740808d9b00241c800a0d9a70002c16c1f8001c080007108000a70389a1003c086856900007880260ae1e40090090ea8100004c80420815fa1000188804608031ff00ed3c80de041cd0003228a74400300800f43016064801e4165d0000604b34c0004b65a4c0018080059f002f048008080089b5ff2e4808e037bc0005c0cc6b80040038e08003854d8e8007c29e56001c40800d0f017cc886cc0803a13001b808018080159b004df0806a080028100cd14803c08003fd02b3a480361fe5580054089f0d9000030802c0814603000bc880100235f800380805047038a38800a080146f12c33c801208000b5038cd08020044bd0001c08016db003348804e,
  0x8010b136fb9480a80852840066239400002408559a500016880bc6da2c000180808d4100031081aa036d6402b6080229f000bd080de35ea04012065ca6c0006080a3f100721880c20791840076047478000e0807edf005c7480400863dd30000e4803c080b16500488480383be724001008031390078b4805001fd9c002a085de6f000040801202aa1c001e08000fb036ce0805e08700c00801c6d2402920ef100017043c220017408797ff000118807c0804ed70077408062a01ce4006a66aab80182080033702a2bc80d20800a670a9c0081960804ad5000ec4800c080398301626c80480808d91002eec801808008bf002ed4803e0800f29340a80802ad7476c003a0a3bd8016ab3339c004e08056e7000988805405aee00024085b1ef0000c8803408022a313ac10804408023f900174880160802d3b000c3c80320802fa50084c880fc0841dd30000e0805e,
  0x800925006a8881a20806cf5000fb482d008052bb00074480260800dcd6221788028306eb8002c080099b21b0008034085b37f000048804a425e6c00187e274c002e08003ad0121688048080014b01fba88066080043f005ebc8044086440500006481260e92d800ee099c0e700002480de0fa890006e080009731266480068a1ee80054080d159000520807e2ae5f40016500e08018e0800b23019a8c8090133fb400721c4c7801ea05318400020800017080011b7387010058080064100eeb08096080042502706c80360805b3d0012a882187411d8010001b2b800500800ae50015c8801c083370000807c06000460800337004ca480aa4522c000c60801085003d24804c09cd60900000c804a0a1c91100000880ea192764001c0800fef0071ac800c05a6e4000208071c9001a20805a0834f2d0000ac801e08006ad0060b0800402eb4800682dde9800e4080080f002990809a,
  0x1d5d8000d608023c90653f480185a41ac0074082132b00151c800a0c817800720803b53019a04801a08006df00d370801e08006c501a7bc800608003ad00f668801e08ddc2100001480040801af3002ab4803808078ad000244809a08009a3172ce0806204a03c00e83f8b8c0080023dbc009432e43400360b9bf801dc79fb8000b8080073700849083b60815f7f0002ec81d40800ab50044a480760802f8108ab10802619c64c000a080277f05f9d0801808473a7000480806008000df0800481010ec1007e34ef240006080035f08005d500b1a9004408016db046070800c0805789000de8801e08081590003d48058080253d0007ec801e08000d3080014b023011018c0800e8f0077e8801208024b50066b48020b53d0c008aad7ca0003a08056b10050dc800e08055c9000e30815c083d58019808007cf079658803a08001e700a4f48108081fd5f0001ec80aa2dc950001608ec140128078eec004e0817b910000988090,
  0x18c438004a080089f00a22c80f6044978009a0d36a400066b57580036132c9c003e9d30f0004801f7e000660815871000634805eaab728001a1ce394013c08000530f94d483024d0eb8000a9b922c004a5000002d3f28cc04608006ad05fb148042080011903c4b0808c20a9b8000a05274c00bc0801d1b000e44801608008c300b9a0807808011450031b0813e208a1c00144c953400180800b3f002b9c807019de2c0072080031d1cb348805008001c986048880460801e7105bd0480ea01efa8003e01d854004208003c700944880121063e400dc08005170148a480020197f800641de89000326fa2ac00c0080f24100210480889ea75c014442dee403fc08940cd0000e480b408029ab06e64c806c08007cd0112748008253034005a450548008408009fd0082f0803608004fd01feac803c77f1740006,
  0x80059f11a7288070080000d1f7e08801e080024b08002ef041c1d0002080023904c4f8801c0802b4b018060802c08005cb50de1880eab670bc001e0800281006cc881966c849c001808015830d4ba4801e08004cd020220825a08005a7003bec80340803d8500dac48150632f1c01be02b1f8004e63e9fc00940801a870008ac803c0a37dc003c080206314418c80fc94f0a400080ca60c0018088c039000044801e10001a30e9f0080040801ac901d2f8806e0823a59000e8c807260011802081407780366c0d89c001a8f7ad8001802453800760337d4004a14ba08004c080403f04f1a08026084a6ad0000a4807e08645bf0001e88054073bd0000ca6b8c8003c3cd2a0009a08a2457000054814421a0740182149aa0014802dab00020080124107177080404f1010006e0800d3f01ba9c800408064f100390c801a069428000608032b300ae5c800a,
  0x82064003a0804d83010aa0803c091fafb0000188018498eb8003008005dba18218803e084b95f0000ac80d25c30f8000a0801c990014f4804e080107b26ab88802a0800fa300492c80441ffbbc001e08000a340213080043325c80078038e68020c0800d3d8762e0817808019a90018308038080af5d0053c0801c0ae8e800020800503004d4480b805177400360805beb02b938807e0801d690039cc80a4976f340312bc684000ee44c61c00440800c89003dcc805a08013570bc18880280800f470a9e4880140307f00046623b4400bc0802027087e6c800a080014b1187e8802a06ba6c0012086c6d10000608074ad60780036591d3c001094c56c00060801bd1016da080140800e352ec4f880be080089f01719c835608002dd080035b02d85100240db62801a8081dabb0010f880c601c82400201db82c00f0296234002408038650114048028080b65900021c809e,
  0x80be2100026883e40807af9005d7080120800df30262248052373cc800320948117000014802808014a1000fb480620806f850026b0802208075d100033c8026033b80000c08027af0172a880c4cbfee00006080028307a8bc802caec40c009c0f68fc027c08116a5004bdc80c60800107080077901a241007008000bf08001df072061001208032a70016d4802a080c1810007088014080130d015040805e62fa9c0036080595d0003d8800c021c00000c080017b6092e8800c18ed30003002451000780f3180006e080050900419c816808194210022dc80063c41680004082df0b0000c0800c080013d013518801e080a28900a494806c01cd4c000c0800a7bba2c0481760cac9002443433c80020089dee90000c88028b4f1680054490b30002c0800eb7103898801801b6c800580800cbb003b88831411a1f002aa08008ad54f984806e944e40005401dca800060f61e4003c,
  0x800d3d0054a88080081609f0004d8817e080b201000234805a577a2802dc08004492a72608060080018d00906080500251c0020803129000120819aef0001bc80600800e9b003a148038082815700060480de0844537000260804e099d8c3000014800a2000005937890c0440844a9b000188802a73c4cc002a08000c506b1408048080013d1deaf0801008001a5080023900ed31000e080396b00322c803608034a5073b8880e20801a7d000d148092b1c1a001e408129e3002838806c080006708000a368580101500325e000fc0805617000348800208031ff00058480480801a17030ddc804227f290002a08059e301ea1c805a0800eed0014f880460806421014b44805008000c7012a64801608001a3076e90800e04017400b805499c01a6,
]

theorem S0 : RSFrame.seg 52065313000000 52065313997512 0x410400000110500114000114100000414514014411105105140001151004014144104144505045040004511100440504051150005140040010455500104404050511100055414114514105515454114511501514544155104500455414115455505514114150151004514404114154505455514114511400454554115111405544104155550504514504115110504115014115554104554554115551504510554154541504454514554540514514514155515515554554550555514114514114155515555554515555505554554154554515555544544515514555504555551515554554515555500544554555555515555554514514515515554514555515510554555544514555554105555515555514554555514115554554555515555554554515115555554555555515554154155555515555555555515555515554555555555555555555555515555555555155555555555555555555555515555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065312991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52065313000000 52065314000000 52065313997512 0x410400000110500114000114100000414514014411105105140001151004014144104144505045040004511100440504051150005140040010455500104404050511100055414114514105515454114511501514544155104500455414115455505514114150151004514404114154505455514114511400454554115111405544104155550504514504115110504115014115554104554554115551504510554154541504454514554540514514514155515515554554550555514114514114155515555554515555505554554154554515555544544515514555504555551515554554515555500544554555555515555554514514515515554514555515510554555544514555554105555515555514554555514115554554555515555554554515115555554555555515554154155555515555555555515555515554555555555555555555555515555555555155555555555555555555555515555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065313 * 1000000 ≤ n → n < 52065314 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065313000000 52065312991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065313 <= b) (hhi : b < 52065314) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065313 52065314 RSData.cov b hb hlo hhi
