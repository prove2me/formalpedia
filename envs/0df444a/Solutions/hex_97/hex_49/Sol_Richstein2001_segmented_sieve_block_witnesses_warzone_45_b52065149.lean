-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065149
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:45.475407+00:00
-- url     : https://prove2.me/submissions/e88b8ed2-b312-4eff-b78e-a1c08b876755

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065149. Every even n in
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
  0x80215900069c803608003c7081960801a08035e700221c8034080006da1a1bc8066080058127d66880660800295007d1c80360800c77013c808006081084300180c80241e24cc00303c531c00428a47e80008036dd8008aaf625c003a6791d00042ab90cc00181995cc00140c0aae900000480a60809da90049f8809c073b90017401ced80380033b680006080fe2f00077c803c46da7c0024b33ef400ee821640023a3646a4003e05bdb000301c1db00042080b80f000b4480d6441cc000240803b230322c8800e148d8c00063c8b70004628f3a400140800653031714800408000a3080015d034ee500360944bd1000018800818cce8008209054c00c004b6240006081b037001278801a080c7e1000844802e08017e902104880620203440060d07f24001c0823e0900008480080802b970627dc80ae0800aed00b0f095ec,
  0x8948f8005409a0c0003488d7d8006c04488000ec0b9fa802ca01dd34000c08037df004c0c801008000a7038b44806c0800223b2806c801e311ec8003c08055e70164708024081213f0005b880b008001cd35720880160801d69005b14808c0801c8d01656480660abd63900000880041b4dd000363d7094006008001b11fc10480201a255c0022d8ee2000140800257021d8880b80801529003ca8810e2e5bdc00f20802443001b588054080010708001b1047ce102da46eedc012804b60400300c098c00100bbbcc0090080c8f900336c802ca60e7c003401a4fc00185ea6f4002a0820a5b000078813e039d2c007e080033501fec0801a0800883048c7482821b30e800fc080011508001f70f2f51014a05cad4007208004cf0a58f8800c0802a6d0539808034094a581000018823007f0480172145b6c00120817aa3000e108008afeda0000a,
  0x19f3a8000a31d96400243d0adc000e107950001616fb840002080094d0ef180803001a360007008064030027c080a8169ef0006c08003b91c16b8803c2e5f6000360800e2700117c81f208001bb291f3080aa08053f300931c80d6080116323355080d2190674002604c82000d00801b250998408086031bac020e08001610479288018082649100013880081f0b3800421a2ae400540803e2900a5ec802e0800f5b119250806e10348c000a0d2ea00156080003b0447b480b60a85e8700000880100806ffd003078804202ed340056a9f9480030082694d000b3880be6f80ac0048080047f027ccc80a4235e04010e862078008808010254df6e8809e24d5ac0006080470f024fd0823808025cd000ae082300800a390c488080280362d000420dbdd400060e54a0001808002330800257009db1005c08000613c97b880820808eeb00e0c48026,
  0x1f85401100812dbb0000dc803410ee64000c080014b211884803c080006b080008303141d00a80862cd50000e48026825eb00012195164000c78661c00540d7a94008a78c188004c080336b0176a0800c08001a508005cb01411900260a736c010e076ee0001002658004160f17d40346019cc8000eade0ac000608001cf0277a08034080acf900214880800225e8009c08018fd18680080540895267000068800a080737f002f4c803608001a32b3128801a0800355009aac807e08086b7000368801c2309700006082076b00075c800208003d700d16080041000cc7003a3880320ba2b400400204b4002408008410024e4801406c344009c3410fc00280d7244057808ec48b00001481080806d7f0014a4810e08014b71acea080b4080184d007ac880280800101022ff8800e08053f501c67c809048b554003a081945700016880120801127132d5c813a117020009c,
  0x81315d001b3c80ae0814ced0001b0803c0801345002c5880320805d67000db4803479110c000c1195bc004808004cd0800709005cdd009208001914086208040042c600014044d38009608011d126d524808aaf83e8003419fe3000c803a4c000a80801625000a1080100802a55005790802a08000df027f248048080139d001a4c806c0800a8500189c8030054954006851a51c00640406a400aa080c7c1003298801c08004c129955082e2080008b5c64fc802a08049450045d882a624416401802903dc000808016f908b22c80520800f0b068058800208005cf21e014805a081876f001b408006080060704e23c8004081b6d300096c801a129aa800b408002411a2ed0803a0820d470000cc801a23a8f8000a080244300081c800808022e1006c44806c5356c400cc0800377080060d0052ad00540800b2d097f1c80b80267540056080187f07bad0808413c838033408000e50e4de08206080099b7eb8f48118,
  0x78ffc006603b310001867a0a0000e08000c10800191032c75007008019a902d4148072667a40003608010250378cc805a0810c33002820801e8ebd8c003208000c7248f00802a06b69c007e058750001e93bcb4000a0829f990001e0802001e62000480800c0b014a70824408002a503b7d880960800aa9002694811408001a508001fd092a5504f808000e508002650276550030080031d041064809808b1f13000034800c082fb8d0009a480582391fc001a080040f06c0b880540217300030080005308000e5054dd1401208374690001dc800621c10000240800527058ef880ea08003cb01260480120800df3005cc080420802027005d64802e0229e0004a08096cb00736c80460800f593237c080021441b4001c0806a8d00108c803c08110e100237c803e0800cc702b6108036080155f0735ec804208021af0e9a208054080009d02412880d83755c80106115b54005a0809e8027e472e9403a24f9868005e,
  0x4c5474003c08027b900e3ac80200800b4721b24c805408000e90276c48054019b94007e07d46800520d4cc40062080213500595080240801e8900b9a88130022a5800180803d2d01636881e208023ef00201483968313f800accb68b0015c06da28000608000c708002230168cd001a08922c70000e880420f413c01301b2dcc00ae080146b000d388020080048b07451880a008030370006188002080092f0481cc801e080195b14eb88803a08001cdb36424806c4667940006080296f001e608014080e761000998809408005a70095d0805c08003710ae4d88018080016f502c58805e06f81c0008036ca400f40800f4700548480504ac5ac00820800269023c70825e080676f001374827e08163d90007b88048080024b21f68883000bd33800d8080a309000328804608189050001748030062724001accf0c8009a08008e10051b480660803aa5004098803271e22c00120217d0000a,
  0x76091800420800d69013f1c8124170994005a08035ef07dd48802c082883b000b208022a46a9c0018d1e95c002a082f7cb0000a880380800c5f03f3b8800a0924e5300003c80080801e9500685c8024085ce0700020c804c08005a75d3cfc804e7ab3c800780800e8709cfd88018275d18006e080336b000914802e08232c700117080c008020c300e5b0802c080d4e7000bc880461c7994002c0a31a4002215d4d000f6080002911181c80501a8ea400ca08177b5000c30810408014211eb6f88274080317300c9608038082e4cb00043081de22ca4c001208029c3002670805008003ad014a50800c080029308003b900b82900f00dc448002e4c346400500804229001b048066a70d50001816df80005e054e7c00d80800e710051e4813494c84c012008002950309bc8058245c940018080611b01ecfc801e0800a8501ddf0804808022670bab4080ae08040310024fc803e0cd0780016,
  0x80dab30002f4805a08072ef01bb408078020910001a08093b300220c81e078ebc402a408ea1d300003c8050080079fdafc14804e0838a4300008880040664b0008408003a100547880ae1979ac00aa08124b1000188802a08000b56c55ac801e080245f049ef8801c0806553002f70807836ed60026403d6f800de08005d50116c48050080025706898c8012080026500e1c8807c10b0600038081d3690003708028778260007a17f6cc0406080202d0afda08014080044f040a68804e080099b007fe48018080977f002eb4801008cb57900003c800c0800b2900a9a4801e57d7e8000262eba4000608038ff021db8803a9478ec02546a51fc002208001bb9ddb98808408000110800359343501000255702400242d7874007c08003fb341cf48044047b1c009608078dd002be88004209a000078100002524df508054093f009000018803208038650163f4804c08057d1026cc480ecd3ccdc058e,
  0xae354018e081358006c08de51d000010810808e68b500004081c0725c40021682da3c001a080037706a7208030099f80001e080060d01d02c8046041e68006e07363c00100636e4000608000c502ad508062080909d0026748004080001d0f19a4806e0ab2a80084080025188ba00801e08012733bd434803c6e6d34001002bc14001208077ef00664882ca080010d4a580c80247e5754002c91a734002a080033b006080803032c96000a0c7f7a0003212c5bc0580080010f06fb1c80cc0800ad9005c0480d8080006560bbd4801e08017e1030318801408001c1169f908004101868002c09120e1000010801e0802c870070fc8042022030004c02a288000e080374f001ea480400899f0100002480560473f0001c0802141000cd881463e2fcc0078080015b01454c803408014e301d0c48086085bbeb0000388010771708004e08032f302a3cc803c,
  0x800305406bf0801408739430000588028218ef8001208004fd13e00c80542254ec004208008a5a48ff8804a0804a5d009b8480305cdf4c009c0800a214ea15c80a008000e5080018d02e855000e04a6c001c0080dcc70003c0808c083a9ab0002a8801808e6a13000038811e022e0c001801cfec006008000c1080036d021535003e25213001e002b6d001b603fd04010e6de0e80064080051b1d13c0804e067374001808008151bacd480f623b4b800b60cdec400340805a77009fcc801407f0c4000a0905fad000018800c030ba0001a02a5bc00281197fc002627e590003652b1e400c6080443b01830880d04e4ae8005a0804135006774802417b8fc006c08095090021cc823c033e9c00ee080019101daf0806608007c9029fc480080803dc90019cc801008003d1ac4bec80240800b93008dfc8006080029300bb8080200803e090005c0802e081023b00033c8090,
  0x8002f90b94c0807203c72c00020800b5110f3d88028080457f00886880480800e75235ae880303c64c80020069bc8000a0802b13060c24800c1fcdac00c8084a53100036480226e371800205eeea8009a0800abd46aafc819a0801d2300467080b40492680072080030101873c803668924802a0165208034e0599d4003406c42c00020800a39415570801c0dfb78006c08000430529e0804809acb000aaa276c400b208071e100052880080801c9903e4e88028c7a988000605e89c001208003ad0bd3488030036678000c06df500014223208002e08001a30b84dc80681db61c00161d22f000060f0e4c003e02718801720d37c400de0978a80044039ce0000a080432701eb1c80420803acd017ad8805c080010d02323081080803af300724082b2085c0e300004c807c07437c003e147d2800ac,
  0x8511db000044824431ee04001208011a7003ab0803c0811eed0004f8801a0bfb7c002a0888067000050801611dedc00aa08053830007708028b2716000120801c3300a17c8008080377f01a8cc804c080008b08002410a9c750044021e9c003408000590370d4800e08ee087000058801608000df0a9fec801e01f860005a478254023009fa66900001480c60800083042d4082a0080004f088b808450089fd93000020800408004bd003858805c16b160003410fdb800125fd96c00260808d79009e68801610e99c002c11c534005808df069000024804208011a5001bf080600800c77001b90801e082c3e30000cc80ba082e6ff0005a0800c65b578001a6c30bc002e0801aa700355880ce080017b00b5f4806c080156505612c8084080004f03ec748040080112d0b1eac801e08000df080015102d9c10030082c70d00006080de279a2c00a4081c883000e8c812c2a59fc0342430c00010c070a580054,
  0x804751027ce882a60fc2ec0246080377500097080ca10b69c00442d2714004222b1f0000a067a7c00200818e7d0001cc800a0800e170118c880120a137ab00000c805c5a323c00340824403000444804408022bd0046dc802802d3fc00300c6c54001a08274a50002d880220801f9d0046a480e0080e68100013c80a8080d0a300161c803008d13c0004154c8c00264ad8f0002208038330046d481c808009350040ec82be080022d7daea081161f794401c0081580f00084c818608054eb0003d880020804e950008d4800c08035410009ac80120819e1d000118803a080962f001e9c801e8c0da8000e087974100005c800a08026590a46e8800c1a391000140800ec310eb48800a04eb04001a28d5c0000408a508b000018809ea131740058084f6c700003c8018d041b400b401d91c017608019fd148ee8801008090af0001c880620800617019a848198045e84048c,
  0x31230001208000e3080067901278d002a080321d020f8881160801b830084448012050768002e08119e10012cc800610da6000020625f4004623ae7001028d1a94002c077d5c0010080008b08000f10ce9dd001e51b41800a208001f304ca9480120803059075b708072026cac026608001a50556c0809a080011508003b30148750056080038b011ae08370023700003c080159b091548800c387b1001587784c000060811eab00026c805404f4bc005e08003e50dbf30802c0800fd900383880c4072c30002c0cc388001c0f5fa00044080016100fae8800408027ef00c0908084080139f004698806891af18001e08002954d5084800623633000061387c4004e0805d41002498802e080089f0075248014237c640018110e84000c03d5a4003631a4d000100801543003b1080960800e09018114807237d46000e606876400ee37099801b8,
  0x80fb170002a4801e04ec38005408e5e85000070803a08001a3080026900bf05004808000ad0367ec8326081708d000520817808029f3028e30804208087f700a71c80141013b4003c0834b65000064800a08000d309b118803607f98c00500601dc00060800a3d0047e08016080085902bfa4806608003cb0733f8802c0804f2d001f708046080151f073044809208063c5001ee0800a161fc4004208007c902668880a85d3ee80092080132d0021ec807e080009d01a1f8800408001bb0109b08062ce9a7c01e60807079000740802448abf8001c080f865000cc0800206b3cc003003319c00b21d7108008c081113500046080ac0594180084080917b0079808018a3cb3000201c93f0000a2451e4008c0800c6d29e12c857c44386c01125d0ca8001812dd58002a08007db0023c4801208001f72e16a080300a3d40006208003a9d675b48042097b68008ac539fc000a,
  0x5488c800aa080420500215c8066058dc80060081b11f00008882582d555800e222b80400d20810127000120804208001bb0d68e4800e3afa00000608005173ab3bc803a080042508006d9006781000c35ca7800020803d9d00199c80340cb2a4003803e65c0058b0f424003e3430a0005808006bb0030f081220e288c0162042268022e0800107049624801cb5614c003808013af00edac805a0981bcb000010804e6405ac00280a9eb4009c080b4bf0023c48038082a83f0000c480ba08006530043a8835e080089b007254805c080473900048480240ca2c400220805ca700e2f8801402f84000100389a0000208001c109e074805808043f903f53480142a010c00480801faf01945c8058080179f01dc048018081a50f000444801e080016716e4688018066ca8001e0800aed036f0c80840804f67001a7c80660814f3b0000d881fe080280d01ac94832004fbf40024,
  0x8007f7218cb080540800bf51e5b78802a7c66cc003a080064d06dc80800208377b900071c801e3014c000360a0a6c00ea2dbb00003422daa8007acfab1c002e394578008c080226701d4b082ac02b208003a08002ab08a804815e082b4690000c8801208385cd00011c80040243cc00b44b0aa4002402ab4c0182082414300018883a008cb87b00004880248fc34000200800dab19c300800a08133910005648032036808007808001b700bf6880520873855000174800664045800605edad800420800e6b014244800810addc00421263b000360cb7c4022c08018401fa021778000c080ac1b0089c080060801b5902d7848028080022d080025107eccd00de14ff2800300292f8001e08078610140ac800c0805e07004d9480b40801c0900387c8050029e64004e08231a30001d0800a081d42b000234803c0800a9f81506480ae0396a800a8,
  0x801ab10022fc8346080017b19ce9080084c6d80000402ea5800741d8b50002e0802f290011ac807443f5bc002a1bb798000a394c74003e29e1a8002808013491e74e88030ccddb800320806c350006ac804651aa2801a408000e933b880822808003b900bd90800e19348400b438918c00101c3044002490162c001236f720004210515c002c0bac867000004802a080065b0095b0800c0685b80052452e5c00380820b5b000b2c80460803f59056ce8808a92b32c0020080749b00350c803608015d7002a2880780806d730047c8803608053630046e480600803d85011adc81ae20400000f00804c010007e0800e0822e7900016c805a065f5000ac0800065080008b077ad9005410000433a1c708056080349d0278e4801e08011832d7af880220805ffb0242c4803008000610398f48008080ac57000154802804a6dc00080209fc008448e39c00ae,
  0x29e78000c78fdd0015408098a7003948804e0802a4f00092481f80834f2d000144804e080094300696080c608001c99f2ff48122096d7000185509a000100747c0014008003b939724081f20800e4b354d1c828e05ee40005208000df34449c80060800eed002670800e59a16c004e08ff21d000038800c08031b1001fc0809a6fba8400369ab4e00002b1ac1c006005916400ca4d9f88013408011a1091960802802f2b0002659e24c00640804e85008274801e14db4000660800035055e24805408044a501d25c8060416b44001808244f7000a44804e080091d2e8fc08132080665b00401480a2082fe69000078815c08195130011a080140804771013a08802a080028d0425a480721c5c80001e01bc14008808012bf003444802c08001bb00d4d48028080014b01517480260805e2d001e40802a239404013608000bf8b69808062094a24007e2099c00252,
  0x800d1f001818800608006490ab68480540ce10c0050080b21500047c80300803bb900157c809a08005e7099870803208064010029e48010274944009603b6a0000208005f31ee92c8012077998001c0808477000840832c3440680018080145905be3880060800fb3007cc4800408001b101b81c80ea087e1a5000030800c022d5800020baa22700000480660801a8700608883940800d0f092f40812e0802ff5001564800a080150b008eb080240800529253d58802a1c2dd400020814dc70001f0801235609c00a00804045012174802001c39400c408251810000e4804208010390099008068080010f06a850801808000950ab80080460801b41026f1c8134343dd4023a08000e91bd07881480284e800ec08014b1002450801208083570018dc8088082ea0300024c800c100002908000530c06850012ab09c0004844fd90005c3c4598003010baa8002208024f500872480082e090400164a86f80128,
  0x80ad3f000dd8800608039cd000a7c803a30a4e8000208000290800713065ee50036080389900b7288070a9fe48002a02327400240955d4f00000c8092019b880166090a14002a080016f090438805058a5180090080006d023d3880820821523000b9485fa219e100036082a3470001748032080038b034400804c085570f0001c88038082d27d000058804609c785d00000c8062138b3800060805585001bf480521dc1a80002a235bc0070135c840008060124000c0465bc000608000950800283021f21001608006a304a27480246d1214000608ef88d00006080d20803ec302715c8032a00dc80006081192f00044c811209048ab00001881023ce5bc028a080247f002950806405326800620dd55400220807e350066c0801808001fd03f990803c14a88803020800653996acc822608003b309b7d88048080042d024f188012093ee8100000c803e082b1e10001b880300802a6d0288f88040,
  0x5679ac000a648180002c26dd1800240800fad0324e08010080035f1b954080800809f730007c080160801181004ca480028aedd000e80809e2d0006c080361e312c002c08006a12eab0480760800115bcc190815e922a0c0004080f58d00252c80780808c0b00129c803c084118900005480680459f400a01d1edc002003ed1400180800bb90026bc80eec879480102082d7e700021c81080a3eba700000c806208014b7002570804208002ab00f274802a0809eb30002a88016080642700384c80240779f400566fae9800120804c4b006934801c088ddb100003c80f8088ce2d00004c800c08002510061e4807c35f334002c08009d900c6bc82dc08015b500ce5483b8af11540026480ad0000a080e23d0006cc803206362800180b49e8004608053ab003b6480300800c5b1d7a7482ba0801df5002eb8801c1e8190000608097eb002c0480262fc27800160812173001d34804a,
  0x1b5a400163683a0001413d918004ebf384c002a02d118005806dba80020096cae1000028814e08000d308bee48080081bd9900022c802408016c300667c805a08012cd00ec80800408019ab0200e8803c0800115139b0080c6080183b00191481e805416c03ee08067030003d8804a079dfc009008003e503746c805a6a4da00006953e6c00247c51540076080074500486080080800cf703a07080045a1ed8000e06ae44003caba03c00160802669002418806c4c665000720414fc004808007eb06b7b4801e0831bfd0000c080b01ac02000dc080025101f6f8804eb6c064001edbfff00032080083f00ecbc80a00839ceb000234812e08002f5009d3082560821ed700015c809001e5ac043a0802abb06f0b08012d1804c000c10907c0018160ab4007008005ab8d2afc802c08711c10000c480d008293e90000cc805a080db55001a888002,
  0x80011903b304802c08152f3000e6c80160800e7d08646080060800287072f9c808a050d0000321246b40034080298f0312cc8018080177700a1ac806008004b100396c801870a85c00080ba2ca1000004803a05ac30001848a560002608001d303d8a48052080089f06b250805405aa38000251a93c0120056494028e037b38002a0800b230fb1ec81a20353d0002008037ab01021080460c1d3400180b7b0400200800283040dbc80a008017f30038f48026080f805001198800408008f53b910080660800cb95e323c802601a3680010080085d014568801e210d5c00180801df51810ec800602b290005003a2d0002e040134003c03c66c027608bb8f1000030829008000970257b0801808061910025a0810808006df3bd13081ba08017ff1deee48066080022d05e59080080800593005b408052080037336a044802a27e658006e0800445081e7480600b13640030,
  0x80009d042750801a0dd324022813783400a0080268f08006480120801b8300412881040800185170de08070080000b08000258dc001005008008bd013ca08184083267d000708804408004690be6d080240803bff000688806a04f86c004e195af8000224ab4400f0080220909e76480280800e21001284800e2de908001c0e163000322ebab400640801d87002f4c801a0801d09007330800408002b301f9f880500805c7d01073880640ffcc00204080229d09142880780c50b8047a0804ec1025dac80ec0800757d0d824801c08003f50988ec8204080077901e5c4801a7a14a80072081286b0001c4801008003fb00a26c800208001333d868080660b0d2c001c0818a4300249c800627fb10001e99761400201d3f6c003006718c00ac080038b1b3b04800e05b2a00090080007f047b0080600803635018f408268080074b00e1f082c00804307020150805a08002f917918c83481af4040004,
  0x85e8830001c084540800745004d58802a08034af011754807e0996f5d0000188018082fcb10002b8801408000df028450803008000a308000c504c31100ca01e63c004408000ad027f4c804808a213d000034802a0804159015c108004080106919daa8800c08000bf032eb0803008091c10007b08054080187d00094880240801bd700132080c00800493005be0802cb6f548001208002b30078ec806601b578006a0a413c00080206e4009c08143fb001ebc8060080568901b38c83d201f3e8029a080284904a56481c8627e74005402369c003a02cd48001e080062300e5448024080363103558c8048080a7bf00279c80089419bc006a2f550000361a7984001a08033d3006260807e08bcc59000064800a080b0bf0044708090b32fb0000608003ad00af148078080353b000474801208020630009308060080008364fd10800ec5dd7c0022840b10002406af08000211759c032e0806065000948803c,
  0x8182b100016c800a1398c000a208003550a87d4800608188ef0002d080681c3de00118080127120ac3081160800a8502d314800a0868fed0000308006189dec001e08001c108007cf00ca69009c080258d0cec108024080b107001d88806608021e501502481688c43b4008c048cbc0052407bb000080c0500002a08008710090bc804008d20dd00005480020800355007af881f2194504004201bc4000060cfd6404d81aa23400a803a2fc003e0801583000a7880360801da7002834804208002833f1178802a080b755000eb4800a0800cb91993e0805c631498001c2df030009c0801ee3001938801e024e4c001e08000ef33eac08050545ea0002237a5ec005c080a07500022480cc02c6bc000a1b4ae8002ab5962c0018082b2b300006c8056455218005e020b44001808063ef00348c80066b649000440cd08801061679f4027e,
  0x804e370121a08022080028300e30480320800241049678802a080450503b81c8028b4b43c003c0800a63001e3c80540815913002f3480740dac3c00760803f670065a080b008007b50028c0812c08000250ba4a88040098a52300001880f210ca8400c06900940088080025f00fb64802a08002cf0079e08008091790003408026dd036948803208005570030ac803008594bf0000ec807808001a502f87c807c08001a3009f54801a0793e8004c0456900060080001d0cb070817010f07002400822c5500025081260807f33015adc8174080004707315480460800c250519f08054081c8bb0001f88012179ebc001e0801381000df8800601fa6400545f010c00ba0801ebb0020a08078ba585000140d334800520887ac00140b7b24000a034d2800121000017beb774803c0800d87003a8c80140801b910fbddc804008012b9036da4803c080074f001fd4801e08755390001b08024080267b053328804a,
  0x8000b318438081b808090250009d08204081c04900057880282c9b380230949198003008008715aeb48804c08008db0091e0800886e3f0001608121d5002a3c8068081460300013c811814fbd400ce03ea88004c23a4b00026081189d000f5c80884b4f44009ebea54801005b792800180800eef015df88002037b8c00220ffae00002080062b00436c80fa080010103cd9880300810123000318803208154b500208c8082080eeab0007e08054082a33100073880500800139080015b045a49012a08005d10387fc81620800b470420c08042080160f00bff4811008036230048d4806605101000101ee5b000660581dc010a08000f1017f9080be080804b007a04841415cbac0014080085934b4ac8094080043f007c74800808018770057a480720fb9a8000a17c4cc0008aaad0c000c01bd4c000c8ecf940036155ed8000c04015001d80801faf000a208200,
  0x4673b4000a41b6f8009618f5c4001e100001111238080861660dc007811c53c0058081939700033c81160800f4d00be28803a0b475c0048080068300e6dc803c3c201c0048149bd40056082ed75000070800c0867b8005208002dd0b2ac48074083dbf100032c8208402eac012801ee14016c0213b4002408dd8c001e021e10001408003df08004c7003d5900240821451000460808e01b7a4008c34d82400d00800cc71052ac804809a22400c808001df06f7e4808a0c9fb80168080144500129881d8080080580d70880300800ae741719880c02745a8002408080ab0003308020088b2ad00005080d20210ac00dc045a740176080d24700014880780800c25006f8880100801d3f1172b880da080327707539480e8080159b03b2a4800c081444100177c80025d6c2800220800a610c33b4803c08874c30000cc802c50db3c0006293bd8004c,
  0x813405001864802a08003053d37b0802e07eedc00aa080008905f3c080280800a3da50c308026824d4c000c086c8470000dc802802835c008484108c004e07a8c8000820a4480174095560023430e8180120080cd9f00149880660803091000d3c80760800f4700174080660800a390d8da4813a01b50001c808008e91927d0806a0800251cf87e48048093544500000c800c2ff1b400c20246b000040803491010578800608016072917a4809c0800565299b44802cae251c0028080161500b22c801a080089f002578801e186aac0054080230903656c804613a8c800480810d800b448a62000f2079b7401f227a588003a080006b0580a480aa5ff2f000f60823bcd000c8c804c080c1db00722480120ad148005008003fb049c48800a080ea4d00015c808c25a90c0136050a3000380823917000e0080c408009850037c881a66d4e4c0198,
  0x81cbc7000374802e08aa23d00003080380806b0502134080660803d3700859c8010123c54002c05902c001208043a90102e8805e090f1b1000054803c020cf400301b380400123a30e00062080091d00e9bc8400080f80b00033c80240803e650003cc8002571390003a08059f30115ec801a7de0a8004e080443f00092c804c01f77c011c052c94000cca0c34002e080493700ac08813408002f901d9e08202096cb4018808005e7080063d003f1d000a0803f7903c0d8802c01e5e0002498db78005808096d300139880240713a00006080314b000f0c801808bb1b3000084803e05ab180004080025f1fc26080620803ae50023bc80fa080e963000b28839801ad98013c080006d1875c0801a19b634000a08000ad080010f2196a9004e038b1400420801fd30624788054c985500032538994018408003e5003bc4813e0800bcf001728806e22fb4c0010080652f001cec8044,
  0x2076a4000c495e24007801daac005868c91c014a34eff0038c88998800a803b318006008a9e8004c0801fe1050af08014bf42080028080103d0a8e588030080115f0dab08808c080004f29a200800a0825e53000234801e0803aa5042b10800e08bc640048cf3484003a02f5b000420503f400b6298ba0003008018ad0b0fc08024087f3c900003880126adfa4004857ea9401d4080543b000bbc800608e30b9000010804208000ad5ea58480640c807c00120d8a2000066fcf9c002c44d584002e80b320003e0800a570043e482be1b173804200802a830208b88040035118000c2395500024080076d46f57880b40d0f20002c080a4930008c8805e0803f0d0029ac800e065e9000100804d9b002d9080180323a0000c940a2800f008006f1039f78818030a9c8002c06f4900042,
  0x81008d00421c8046080046300a3f880200800ae5067ef880220808699000ffc80f608002c50362b8801410f9a000b83bf6700398139cc000880801f97001770801e049b2401a60801c2d005908801008018df241c08801e0800f43058524803808000e9080015101513d0144080f4750001ac804008f934021ea61bd800189b862800240da96000061d5a74000c0800aab008a2c808e08000e501dbe080085d3230000a71accc00660800aeda06d70802613f954009408414a70000b480a2080790100bb9882460806bbd00105c815c228fcc03000810655000fb4800208076f1000950803a08000296cc5648030080f35900150c800e080075130de80804e080556300058c801c50bfbc000e0576500016580164000e080005304dc088042080122b00bbdc8018a4b454000417289c0008300000540bab480180dd8f400060801d41000dc0802ac426ac006cd11c44000c,
  0x6f64dc004e0800b8d0284088082d65e9400144546fc00a6446250002438947800780811f8010a092fb170000148096080ecad0005c880040800481013f50857208034910041bc80d6080035f08003fd0063010008041a50009a0fd734000608087850011d0800e081643f0000a4807e082aa810001b880760fc7d4000e0801bd7012010801c57e568000e0809cf1003ecc801c08010910347dc80d8236304003c080a05b0088ec8068080448f00452c80e808014bd032b1480ea080004f08000e9056c2900540a4ac00038080067f417b508042085551f00002c80041bc2c4003801d78c001e2ba6980076034b2400f008008cb01788c83680803127036cbc803c0fa9e4000606a3d800de080145908d84481144f169c011854942c008409c414000c0801e1700398480260800b5700fa28806608225c001e08003f505f45080a0025f500008032e60004e,
  0x1c2780008080098f02d44880964c89dc00460f615000aa01c2ec010e080404300478080dc080141b030888802a08001a5067fd4801e81b2f8001228e684001a0800dc7065b60806c080485b0027f8801608092a10042e4804e02a540001a2b1674002e0801607007590812219e17c0108080a9eb00877c800408004cd006d44800c080f94f0010ec801e03c600001e071b4400264f6eb8000c1569a000045d13c800920800b29005e84802208002bd00ebb0841c08501a7000118838e137004003008c19c004a033538015001caa800180801dc50012c880a0391ff8001a0849ec700011c80720801b471dab8080121c40bc0016389fd000308b4250002a1490ac000c08cd0570000548036064038001a141754001e0801b23091658813c0800c830c189080620407ec000a0d8ca8005c0a078000ae,
  0x78be140032080008308000950fbe01003408003a97f33c880b4232b3000020802f5100182c805808100490008f481040b4b8401ec080023903f40c800a01cfc8001823d918007403b0300010080010d013fb08048080059953d0c080140804327015fc881fc5416e0014461aec8017c0816a5f0000e0803c05c938005ac771d4001c0872db500006c800827e624008e08003ad01dbb0806228e344007c0801c2b00809480607743cc000c08003d7625ca4808008504e30000dc8004080032b03501c81b6363948001208001bb038b44801e0801fb5030f4880500806901006ba8800c03659000300800fa7002d5080341770d8003c0800f17043650807808025730b2140824e0a0edc00b408023a702a4fc80ca08000490a7718805008005d10035f8804c08009d97d86b0802a21e8d4001e082dbe70008a08006085f59900008480560827c9d00050880582713f800266fe80c04ba,
  0x80036d00d09c8022061ed800500804d4100062881140378e00040066a20002008003c7074c20801c0806e9500073880b408273c7000180800228391c000c088f1a90000ac8012080034709fec080120800e09002dc4800c08000970517ac80be0805b87002f58809e08007db012de48034809c4c0044041cd402322116c801260800a63001ca4803c080308500180c80e4080319f0019d4803e0800095023570802e0805c7500576c808609dce5d00000880100711d8006205fa74000c03857c00180801d7b0020cc802208005ad0058c8c04a08ec15b00002c80120810cff000820800a0801069008d54846a0801039002ff881181dad08004412d9c000ae2584f4002401c8ac000a9bb098000e0803e870024648030080af33000c4480700802681048264802008075fb0038b481da0819b35001e68807008014d502c808801e08014b100119480660f65d000ce170a1c0078081397b00010c8070,
  0x4e51c00c805045c007821595c00164779000026080020908004090289dd00700cf2dc002c08000df0a8dfc8052192af80012080af4f00087c808c730e6404ce0821fa900020083c608de911000074800608f098001c37c5f0001e01d9f4003608031d5012f18804208004c100333c800608047050003d88006080015d08001cf0107ad001808000d3080017b012505001e0800095044580800e020d34006a0262b0002408001f308a7c8805a08009eb709d4c80020a19fc5000010803a0800779003ffc804814afcc006c602ebc006e080016712a4a8805a01b634001c080031d02e05c80660805383005820809002bb0000564243ac001e08002c5133af88244080050906ab308458080108500e5a0806008051230214a0801021d200009c0800101012a988018287478002408029a7000e1080480f4d40004e08038cf00083480aa0800a990032f0803a1d055c00145575cc0024,
  0x8005570049b08050083580700013080301016b00084020f4800d20800905034c3480060812db70003e8801c08c7c0001e04ca4c003208151190007a0805408228290010888078080009708002e7058d39002812b298000c08000c108002690c8d61004208094a50113dc800e1bfe0000540813dbf000148801608062a500ac44802c031144003c0baef95000004802e1e780000080df990001e080085301584480fc080c7670002e4803c0804efb0006a4800a08436db0000f081d6051964003408061550136748032080052f547b68801e0802fdb0025fc808214b9380002080394d01169c82da0915c00092540344000a08060bf005a788144476a00006204abac008a09021802b09a3f9800140d5da000349a099800300800a7b40e2b88056080067f00ced48010081b2db000384802a34be28000201f04c0028093ead500000c80ec080062f04789c803a168b880036,
  0x6916f800440800745037520815408d16fb000018810a39dc9c00f608061390012e8802a01bb2400944b201c003e0800f2903e000800a15e394003c080124111f964801e081978700010880800800251a3fd6880280800c733ed07880e408018e50b7d2080c20990b9d00001c826e0ad64001d608016250dc9dc80541318f4001e08028f70026908016023154002c6b5da40022054408003e06016c004008706c00ae0860e8f00003080c8bef480001e0270d400a226cf0000760a97ac01a608046f9001108806408009ef12a200804a1c4d7c001252e368001c0829f5d000690800208002870785d4801606f2a0006c080038b08006a10062b900061d4234002c0815da9002974810e08006110194a8813c080089f01857080480800059037c8081ce08003c70226448470081f6f90002ec8018083061d00039480300801357006374800c08004c7090a04800c0803be303fdac800a,
  0xab820005e0800dc90764ac801a080ecc90001308072082f4a700004c802e0800dfd004e9080080806bbd019ea0806a453744003e08007eb2d181081800804ccd002510803a08155dd0008c480140813267002cd48030080285b00d87c801c0800cb324fa74802a01aec800680800095049a08802403b8d0001e08154f10000dc803c3dc30401ae01a5e002d0080002b08001e70c918102a6082a6cd0003b4809061b0b4006c02e11c01fe080011b06b94080900f08a0003c08000a70991988014082c4a100068080180802345000fb080060b6434000608020ed0015b880228b5c84005022f1fc003010762c000c844db4000a080351d006ca8803c11d6f000440fa588003c0801159005a70802a0802b550234d480600881fd700010480480800683011dec812c0800b6f0026a4806c1cf53403000f382401b07af40400340807a69005a6c802a96fa20004e080016101599c804e,
  0x1ac13000568ded2c002e01e52800260802b6901b59c802a08003fd09d6e880d0824148000ea0c87c007831e314000a08008a5024048802a0800449004fd48080c403040030052ef40034579c24037a611938053408009d9033170801c0805a0100055880241be610002004b9b0001e088414001c06c2f4001e0831667000060809c848dd8000e0f0cc4005a080ac390009c880040801ca5001bf080440800ef90f11a8801e0802a8301defc800c79022c000a0800757053760806603374400062d74b8004e395a9c00600c462c00080e5034002e7a8f8000540a9968003e0f19c400048db9640018041f7c00425c2f20001e734d24002c08129c7003b5c81540803749041f1c8408080a97f00017480e4031b8400124ae368026a0b745c00020da5700018,
  0x800c5f0241b080f2ba089c0004095e18500000c8006080095f013998808601f5c4003664a860003c022a48002a08003cb8f4044807c7f4f1c001e2c72a000361529c400ccc7238402cc080266903f71c8180080a30900100c834683a978001806c6780014080dc310024208058080132d010d70806626385c0018025adc002059dd640066060f5800be086952700006c811608000f18b9e80803c0800137080013d00e499002a441034000c0805455002aec80100ff6cc00120802f0906a698811aae0204003210fcc00022080056509ad6480900802e37000534800208001eb08002f50354f9005408411b900013082d001a7d0012c0805b9700378882440800419031c50802401d628003e0220e40016080050900dbc0804e08adec002a03069000fe0801f0f0d44bc80341794540080292c1c0036080018d00ae80803c080275f005d58804c,
  0x8001f30960c080060521ac004e0810a7b0002e880a4094c7003c6087f5c0234080118d086744802877e4640078080e7c5001c1480121578180002022e14001c315f240012041da8005a23dccc0072080398b0088808060021e400036492144014a0800dc700174080aaa729c40052080016100f1f8802608005030044cc8042c933b800220802d3b0b541c807455b2b40004080692f0036548038061b1c0064689664006008046df0031bc80240800c61002cc48062080042d0059c082f40829137000958804008c4451000018800c080009d0209408018138f9000b4030ca8006c279db00080023d7001b6021b3c00c05b08c4001208009770046c08078afb050000c5fa1180028a606f801802f74f8003805eda8000a7b0804001e080a5610031388018080064d005cb8801e0dfd940036,
  0x8007bb50b320804211c634007e0400e000bc025ca800780a8fcff00000881960fa55400e6083786700020080fc080445104a8a880c6111a9c00281170e401380800071042d7480200809c2300028c807e080b68700058080ac0800f310026e880180481c8004e0801bd7034f8c80060371d000b60ab2d400160813c91000738806c08009350a28a08054029a78003c0800b230d8e4080740d0868017a367dd400061bf2f805501000025080002f08cf590008080179502c888800a0804c73006444803803707c000c080ece70033f480040769740042d8f90000480801aad00567080240800301144e8880660b69f4003ed8e060000c0844ec900005881b42756a0008a0968f4001a2d1438009008018d10013a8800a08002d7080035f02121d00780800ddb034a3480560803c0d0122a8812c0263f0001e08029bf00398c8042080002b080074f05203100a208002bd07642c8016,
  0x8010510b56d0800a34a9f4001e053ca0001e080013d444594802a080013908005c90163b1015c08004e101051882e808005cb00391880c20f7d5c000608001070241d8801e01c7ec0006484270001e0806a91004e348004996f3c000e0926131000010800c08005ab002b48803608007bb1571a4800a053448006c083cbf500036080500805da30037c0808e0800a7b005784804208035e7002760804a800af4003608dd5e70000208018130af0000624869c0064168f8400500805003003b5480540ccffed000004810e08053ff002b5881aa0bca619000004818a0f65700014080531d0229888034080f60d00534081f408000ad08000c1050b79001cd97be0002a08074b70004d48006cbc640006c08001df009b88802c080615b00aab0801208b89df0000648018080015100d84c8028cf11940072057948012814c128020e08031b1036b64800208004a3007a488010080052f8b46e880aa084ec1f0002cc8022,
  0x8003c7309e148018080033b008a9480346cd3d4000608001f3009c18800e019e44001e6172c0003a01dc34006c0809fb3000294802a3b7d200032023224001649a670007802df60004401ba780042082a28100038c8042081752b000110825e047b6c058e080386506a618803008b35800ac0809bf900228080126a2264008c0802bf9023dac801808006bb0beafc804e44ea98001c0800841002940801e2d10a4005a080116f024f908066080011503312c800c08043e7001fd48012051c7800840832e730006c08014080035b013fb8816e080078d5ba5cc802a998fd8000a080083f00e2bc800201f2b000780d312000100210c0003608078590035dc8012080f269000bd0805a080184300110482120be26800340800119db7ad082060800cf12ec6b4801c0b14a4001e08406bb0000f0800c080d53700217880844426500026d204e4008a,
  0x521da8000e72b90c0012051ba800180800a1f00c748806c04bce000c4062a78003e08021f1000f648264124e74034808009710059fc82940b36fc009c972b8c000a08005a7261c30800c080585b0284888018c529080038071278001c7ecc60003c14ffb800722b773c002008007090091c48010080107b0180248032080011b172000800c048548004608000ef9da7848020c6110c00040808b0700327c8092b93a50003c273478001c08000470381c08030080089f1807e0802a0802dc70041ac802a0800fbb0012a8801207497c006c080022303ff84800e08039bb000d60802e197e2c003c3046d400d235275800300800313141dc880ba0845b4d00009c819a08009fd35aa6084b40800089020ef8812608086a700318c8006080010f08002a10899a1006e080434f00155c801e080137b0299d8807008005d50039a8803002f6580014096873d00002080d2,
  0x800b650095ec808e080010d00fc00818e08011390172b483be892188002434d2e0001808000e9394ad0805608218890004cc804e083177d0002c8801e0804e4f00055c80640800ad9b9964c80e40808249002364806e08002a100640080ea0d6b940012173948004c041250001808017230009c080120326f4005a09dd280026d656f400ca08002590624a881e20c1484003c01b10400060807807016ac0800ac991bc00781f913401b8080473900092c8196080438d0004e08176308c14000c08fc301000014800a0803dab0164b88036b06c7c002c084ca89000034805e82e468002a080c6910011c480c60800bc308c86880c008065a1002568800e073bd4007e0806f000fa01bd2c00f008000830cd6d480600816eaf001824801e080001110eb4080143b8e68002208010a3030744809e06d5f8000c081480f00070080460cc66c0108425214001e,
  0x800cc706bd48803608001619a83848012080244d004128801e61ff4400a8567414000c080069d011ae480901bb79c005408046cf00197480060800ab5003b7080082e4380001608003f5020ab480120834ed300075080e608365f30000ac805a0837ddd000610802427b6c80034080026b4fdd00803c08000a30ec8388026023fe400b40800eb70d52ec80ca08004cd030fc0805c04d228019606c14401927b4a58003c08001cd779ac08036080a6d5000714822e1ce348025a0800cf70018d48054080b8930056bc800a09f0b6d000018802408199190015c0810a30166400960800f4713f60080121b88cc00400820cc500077480020801367051ef88022080025f08003a102220d003c0800b893a7754800608010f10060f080ce044b9c005401a6b4002e651d50006e080017b065c0c818438ecd400320b6f89b00000880881755d80050164b48003a080026500f00c805c1038d400d8,
  0x800049080028714c769004608017270ee8b4804e06b460004208005ab284364805402298c00020894500004563058004208158e100042c800e08037a9015bd8813c0800139080016f02fb51017a0800119040dac81a4172494004208000e559e8f0807a08001e701a98c805805016c002a08011f50012488032080026905305c803008222cd0006c4801608231cd00034880020801a5103e23c80c413b5f4001e080036d0114608002083041300017c803c08007eb005e24803008020fb02ab8c801e1783e80040094fadd0000188012035304000e042a8800d608013f3200154801a080cb53000fb8828e08116fb002f2483d86fc76c022808002c50800313013125005a0803b210187e88010dbaf3800542bc110002411dbb80068080009d0ed27880302714480010080ca6900382880480800d555caeb880020cdd6c000c0731fc0046041f400018080274d064650801808087710025e0800c08002770190088018,
  0x75674000c06e74c002816d22c007844013c003808003d70a7ef4801208039e5001a08803c3659300006286024002e6d378800483a05d8000c080001d25e600800e080864d00ab64807008000ef08001672d4705001e08009f75d89288008082308d00021880400eea2800629c8e84003a1cd100000c6fd8a8003008025130069188066080ba0d0032dc80d20800b3f00a75880200800eef3032d88028080207703e2c8800c08c310002c08129470011c8809024923800880827257000198802a7aaa4401d03e4034007e0828c8b00098883700800bdd006e2880f80d6aa802ca029984001e0710d8002e124cd4001e1000125057540803e9f8b84001208003ad032c20802e034014000608007c90381a88012080023b09cd8c801a0800773289a2080a00802f83000ba080b00800fad07c24080ea06217c001c18d2fc0006080030504423880b0,
  0x481584014a0c1d40024e15fe3c00160800d130017888032088cc2900001c8006080136d03de5880240800b2d00e8c08022234e4c0036475410000c0817371000a688012cbed7c000808014b11344448090080552b006d6c80cc0827131000074816e080009708ca10810c0800b8d1ff0c880569dfbdc00d87c7264009418000113f6cfc8042bc9af0013a0e6a7400060850f170000b0801e0800a8107874c804c2fcf1c0006bb17f00002080009508000c103124d03400800301056b8c8384d4a18c00423fd860002a0800c9100138c801a4c81d8005a08031ff00082c8006166aa800ba08032b301f96480a2037660000a081d491000aa480120800c770251e88014a35ac0002a847d3c0012080008308001391319390094b34c60006e0805a9d013ad4800a0a3dd0001442b038006408028c1010ec080a20800ffb01da2481940802b4f01a3a481a80800ce300252c8608,
  0x24d5000074080006d1b1a48800c2e2a0000c4080008b08000c10bff29004a56b52c00120800115080033d0157c1005407cb08000608008c3015194801206cff8009097a078006a08408fb0000e4803608031390004f8804403d40000360590840036080052f00503880180800985016d38800621a7e400060800cbb007de0804e1b98cc000c085489300005c80246ab65c001808ac6f30000c4800408017b900f8dc800c06165c0002046db000160ea834000e0800a390ffb38804c3800100038080003b085ac0800c039de8000c100006b07e4d0801008000bf08001fd041eb1026c0800b930013d881bc08c77d700002080be0804dcf00309c8006080667d0128b8806e0803517000c94808a991748014a10d884039407e60c002408927400661814e8001e0801c55014f948002080153700114880120801ca500d054804e240748001608005c9009d148024019a7c0048,
  0x800409003f0c805c30526c00060800b9b6fd0408018080238f0152b0804e01cc6401fc98b284007a0818a430009888118080f79f00160880c6b5d094003e10fc70003601bf8c004208457af0000a0804008000ad01b7e080083224b0000c6af55800284b8ec8002c09b13df00001080e8059c40002637c2f4007c080f37300039c806c080561700030c80cc62093401bc0a2b040432235530010408029bf0012388010080dd87000fa880384cbb680078081c6c7000188803a080187d009ef480560801237005368800c2bdbd000160fd0ec005c07217c00ae0ee4b000dc084fd8006808003370060f8801c03d950005c0818ccd0001e8800608ce5fd000034802e2612d000c60802c4100054c82c40802eeb0392c483a208083330018d88168080004f2621b88014088180000ab4155400080800fd1004b74801e2f6c200010,
  0x800dd50cf99c80120800455003ed0802a431b140042080002b080004f1959a9003e0e7be400281e66e4000c0806899006864800c080574700d2fc806e14068000be0804f8102eadc805a080032900489080060b48ac005a08727690000f0808608027b9000664801006381c010208000bf423660807ebd8064000e082b2250000e8817e08004cd5f643c84dc0800355004d548012c09eb00006a9a2fc001ecd4f6800a008381cd0002888054068f4001ce21303c001a019af00012710c5c000c0806fbf002ef480300803cf700477480103c8d840008ac53ac000608319e1000098806a7490940054080433900264c80200800133012e44800a080048b227928803208001e701e62c80521a7b400008080032b08003c7007d51008208002419b0b2c805006da740046039a80004e0802d71016e84832004e9c40204019814001217328800280c60180012,
  0x801e95036d5883343f9e40008a1e4bcc00020807f330124a88016025be400f60800565005010808c08068ed00026880040437d000240d5ac8002c0802b8d0137f08048052b40001e080a44d0005e480240800b89001e8c801c1a8104000c056ff400020800107080033503a5f900bec4e15c00248f610c045c080299b00a05c804a10f89800280803263000fd880564bef5400a61864b000320800a57004fc4819008006f70515048002080048100bc78800a0804d1b03144c8062081ec3b000190801e04441c008e05a588000220421400be3a6ed8000e03143c004c080157d007b5480360856f800540800463267030815e14ebf405ec08028f7000cb48074100b04008208002778ffaf0800653cab400440800883003a6480480801c33001a2c810e08009f5003bb0805a2e3f9c0054534344001e01dd6800185619e8009a,
  0x819cc3001dbc801664345800440bb4f0002408066f501340880460800a850076bc8006063330010408002f903d1f88070082a5db00013880320379040124083f167000174803801ac8400cc0809b2f00173c806a0800313008ac0800e080c433003d6c800a0b6c70003652662c00748425b4002208007270b473880020800125013664802a0800bc3003be080241754d800888a70380042080222b021e1c80a208000ef0a2d80804e080001fa57ddc87702edad4002e0800067ca4838802c0800c2507d5708012080091d19b5fc800608005d5003760805e0803659000e64807e080028d806c5880600800f173c3af8800871fa58001c08002d7012a20802a0e421c016e044c70004a08000d303c464802408022670024bc80067b50c8004608f4ffd00002480920db448013ed735c4006619c3f0000a67f1c400360805b00056029af4002803a94401d6,
  0x87d24300007480280800593010c44800c457d4c000c08005ab1a4a74803c05d9b4004e08001e726f8e0812008000b308001cf1aaa2100421e084c00a808002e3009b348074080c011005a1c80180800e3b4d197c80100da3c4001e0800301015fd8802a4b675c000e51927800720802f51001934804c0800fb3017604807208176a70001f8805623888c000408022030ce7248020080215f002684802a0800cf7311b0081380800397c770b080648e46b80074358d600034082c1c700040882ae47497c03f408000b30285b481da08000e501c680802401df88008008002e7622798800c081002d000fa0801c21c198000e0772340012080083327d058800c08008272e34b080306ca570003608001c90190f4809a080015d01e7b080960800c91052e9c80060800d690580688014085670003c080032908004cd0096e9004233f6440028080304002a0800a2100b1f08686039e840012080fadf000320804e,
  0x8e97c000a080014b00ceb8802a0800a930015fc802a230070008a45093c00321380380058080003dbc2b18806804ce88003a08140330002ac811608007eb013448800a121614001409c0a400960800065080008b7c3c1100d2081c7c029208010fd01d3e8867e0800257080065b005eed00081677bc001008018c1035c94801a08020e30fce188018080788b005828800408002e3006870800c0ca0f8003c0c44a0003c047b0800120fabfc00200247ac0036483368009c08002ab01fea0800c0f8b58002402dbc00004080ab5b002178802001c238009608004b10203448018080136910f24c800401e2ac009827056c00cc08026c3000d9c815608018b900ef60809008004eb01aa80800a40a0f4003c0801979017db4803c3846240032085a383000038807e0800251257d1c8064d9d2bc0086696e3800be080adf300aa94827e0804fdb000a70834e,
  0x80e56d000208815618e3ec018629588004240789180006d7d33c000c080049d009e34802a080312707f2c0800208000e5305434805a15c0c8001e08023f300077c803ab04ee8006c046c800032080022d19b7ac801608001e745b2b080981beec0001808012df245ed0801614cbd400a40801475000ac4800408003972ed364809608000df02ce0880540800e2f002040802a02898c00420800d010183a880a82568d8000e0800a6f035cbc802a0465f80018082916500051880527f380c002a080013d00b280803808009eb0042108138080f0470060e081a2080d1b10003cc82c666ead0031808061c9000e608040080001f08001610b2aa1006c080286700187880020815fd300091c801208036b9006ce0800c080006103b368807e0800c252f077480460800067080083f02aa81003c5d1d5800144b8020001208079f3000364808827bb14006c08204490003b48038068594000a071b500002,
  0x61dd00009202551c01b60c78100006080aa59008ac480a80804bdf00697c800a080018d021f00802a0926da900000c80540807439006c3c8048080c68500747c800e070f18005a36193c00b208002f50d4c4080c6080006bbc235c800e151c78003a08841c002a05bbf0006c080281306ea488096080017b01efe4806e036a70007e080d7cb001b4c801808005e70d70fc800a08000ad0800329026df1008008000b50265708048020a2001c8080025f01b6d0816c083032b00049880f80801da519e8a8803a4294a401c80a7189700000c810e08001252ccb3880cc080062f062c1080680805afd001240804e0800107048d3c801c080c457009c24801a08008a5cd328880d00851f250000a8806c12354000540800e870a447880da08048f7038b9c80100823f350004bc807e081d1c5000588801a08046cf04c0f4801e0ae268002a087844b00004c803008002ef1a0fcc8012cc640000de0edb84007ca229dc010a,
  0x65b29000a80a6fe001f20800565142a04803e020e4000e4081302b000f98803629a1f400460801f9703c900815601e1d40152082201b000110804c08054a9004a5880a2080011b2d06cc806208035e70052108078799420003c0804d05012a7880be099263b00000c82460807f610005a08014081f4ef0000c880344da870000298684c005e0802443006990802c08027af002f7880702a1308029c080122b0013a08046037c8c018e080955f0052a881da08003373de9a481180800053080017b052a05002c06d60c001e080521f006d4080100825ac900012080121e596400020805f11002b7880600800233019898802226586c00120995d0004408178250005c880be0800dd5003f0c808c10903c001c080a0d900462c801e0800047127a40810e599e7401f437bc14038e08004070046e0800c02b368005c08038530069d0806ac8c9c4001e0faa40000e080092500881c8052,
  0x80017500e8b4816c08da951000024809c1c854c00140b3714002408646c900010480040801b2f0114e4801a0800b51008228803028311800660806b9f004c7c801808458a70002b4802205c7180006080058f054684804245de18005408008ad06ae3080380800061080016f043d0100b80802add0d17f0807e08038470015cc816a97b5c00006080253d00112480420809e9500c79081780800e8f0189c08386078c5c000a021ba0001e0803a130008c48030080660700e5ec802c0801039057a04800616f760008a32492c003c08603a900003480223c93f0005c07967802f80800239007548806cc28110004208034d300051c800e0801ae300133080240800ed502cac8801e081acdd0000ac801008011f500207c801201b0480014092cfcb00004080420808341001dfc804208c57e900006880100803c0d013b78800808086b3002c088022099ce400440d0afc01080a3c84015402aa74008a,
  0x84454b0003bc8004115e6c00a80ac5e4004a50bcd8002803ea4800b0080017b06eed8816c08001cd00ff9080ba0808843002c4c80800c4058b000004802401b8a402e0080012508889c804e0ce80800320b8eb5b00000480060800cf7005b7880040800e35049860803c186be800200589580366080939500b2ac81b60803d03000c5080dec20eac002208002f506687080140827b950000e880ae080184d001abc801008076db00282c801488c70c004c955254003e080031d124610806a33510c001a78b5e80004081331f002340805c198728000a30bc7c00120802c4107ee70802a0800449a78104804808009f50e5a94803c2076cc030c0a73abd00000c80f00804e3500a47c8024080015b08001fd00c38501ee080ef6b0004a88028080013708002a5092b6901e085db380002053464004608015cd003ac880cc080003b080034712f5a1007e18f834000e54ae580018080c4b7005948802a,
  0x80038f09a7fc8004080d711000264807e08008690067c880540800b51251c7080a8080351d07d28080b60802fb300478c80160806f8500196880120803379004464804e086efb10000788026a8ebf4001619c350000c0805c5102d4f880300800295011c88802a0223ec00240804df90039b4809008016cf003894800c10bf9c009e0800aed004048807604025400180810601001fec8024080015b173e8c802a67d370003c0816fff0006d8806c0268e00066085cdd900009c806e07755800100800593024ac880780800449187cc8802a1d892c001e0d306800180362580078080013314308880729ff954006008010250a40f4805608005093861988202080109100138c804e0801b4f005e688012108a74000e080644f0005088004085915300018080180804c79024d508026080531d01183c8292080008b067e6080ba08000d3053484800e5fc510003c0985e80016071c64002a0800445005238801a,
  0x8002ab0800815007b1102a6262e7c00a2028ac000223d2aa400480409d4008008001e7833edc800601ea600010080009d1bfe4080482883f0005008009050bb570807008007f70a9d1080780b4840003c0800265b5e1f881a05f7c8800d618e0dc0150080088300d1c480800bdf94007c080629f00066c80140801639001a6c818604313001c0097590001e08003d13bc43c80da06772001ba0804e5301fb6c80620802db30028a8800c41a370001c080051708ee48800203415c009a0f13200050082aaa90001c0801009f4200020025a20000a0a1010300000c808c0c67d7f000004808e0800b65752a78806c0800f6b008dc080b4150258008003d97803780d986800600806c77003a5880880800061092a18806608b4b3900002480480801241202d6480384f7dec013e126c50029a82514c005a0812a010000f8802808093b30001f8800e,
  0x6a85d8008483cc90001e0806b270066f480240801a1700c5a48010080156b00195c80260800359057b60803a10bbac008a08074ab00c4f8823619d9ec007e08007e10113f082823a007c000c0809715003544800ace8c80002cd2b5a800f49b6c40001e0803e57000b9480849af764026c081b10100009481200800515004cfc80342d6564010a2217f80028080008355e2b88030080453100da5880b601b364003a08000610fe208801e062e8c00b608000170cc65080642e92a8000c18000070800025db4351002a08000b5017c4c800608018a7058a70803602091c0018083d8c50000fc807a10e0a0001cd3e0a800a208026690032648008080a41d00019c8004082d0fb00084c802a089a2bb000018801e0800c5b12d044802408017cb01728c8066059bf8015c08000fb06621081700806ca900079081a4c42ed800400800c910f1c38815e08233d5000b3c809c31d98c0042,
  0x80028dbdaab0826e080478701779c80020801675001c908010080042d003b1080120806fd7000da48042a611d8004a080d2590001fc801e036988003c0800c250019c0804008000e9080030106ce4100020804eaf0007b48022080044301f2d880060801c09005fac80f0080100f0249fc80ea080139f105ca8802408004b10a287080780820603000180801a08004c1055ab480360201a0000433ebf8002c13d38000fa06641400985630a4006c03e1dc035803ec6402d613d0e8001408005d52d0d00802208032770395dc808432eefc000e080052f03d8f881120800043051a5c80900cd38c002a421e00004a0842c7700014c800c080e25b00512c804e02e6e80072088d5cf0000748012c354b0003610001f3012c74800a08409ab000330801403030800460800373005ff480b015719c00466a7070003c0812641000348803e81db4400a61188f000560802ec10018a48006,
  0x24fa6c006a08037d5049c38819a08714a100004483f40b214c004e080022d00f4208060080035500c420804a83d16c003608009d93d01e081a21084d400fe08115010009a0801c031ab800200af523100000880300837045000068801c0808ba300609080200823ccf0000708064081f5550006d8801a05460400700804aef03c654806878d7e4002206a3e0001e080b0b1004f148038037094000608f1aad000028801608019810019ec80c602c97000320800dc970321c8046080030523e74080a40801b7f001b98804c080091d37c620822a08023a70187dc825808029a100078481028c23e8006402121001340800043b7149880ac05b5f0000c02812800260800c619a39e4800608ab91700002080281234b0000e1f966c0046cd4fb8002a08c5d7100005480060298380018090bf550000488012080e2bb00134480840b01540032080011b08001f70116f900bed772dc048e,
  0x80094302b8c080de2e467c0026cdd0d8000c080021d021ca080a8080810019208012d10024a4804801ea9401c24bebe8000c0f950000100311a0006208002870a1e0c8010024b640006b260b0003c08001bb2a6a98800c09ea6000120946ec005a080055d00412880180eba8800960a2e34008a080006b08000e5621a090012081d27b00012c807202a27000240803bd70093a880362785d400120802597052098804e080019907cbb4802c08025010012c480f0a1e754011e080747b004a88820a23ed4c01d608107e70056c8800604d7dc002e0800089091b00801a080090700286480520807885000558800202f8f4007650cce8001427dab0004e509b6400340800be9013a0480625771c801300d8918003c0800c611710f08042021ad4002c0880c5100002c802805c934000e0a4f26300000880b80c2d1800e6,
  0x39acc003a020a30000c080202900fa0880c608010a31511ac80120c694800329449fc006408009e3d44d44803601ba50002616e78400183eb3ac004610369800300803d7901369880746d5fa0002e080181d06f3fc818208000b504114080a8711cd0009a080091d16a8448312080d4c50006d8801a080144d00f20c801003960c003c08000ef02268c80321af8d800125d8f14002408815b70000bc80be0801c330531008158080017b0599b0818a07be04016e08019b5003360800c02cad8005c0489b00030080048111b9d080040b7c18012008051970022c8808c9a2df0001e0aa8b400a8c3e77c000a08008bd06a9508020080047f03997080660800fb3002e94806093fdb4000c08025270012f4801c08002e322563c80d4080127945fbcc80de080016108001fd02e87103a808001e708007ed00a1e10058bf0d30003201b21400041102d40042,
  0x8258770001548016086064d000030807808000970760e0804e063a7400e42f0eec002014986c000c08004cd01c49c8064080047f53c2a4809c0800e5701016480f07f3ecc005c0809c9d00049c80760804205001620805a0805e750061a4816e080063d025ef083500847900166080078b08b59c8252404880000e084ae01000044802208002ef0283e0801419ad6800240800133049850805a033a9c002208005b30031f8801e5c57dc0044080025708004fd01642d006408030bf00201c806e01e910001e10041400e40805a67003ca48016032be000120800517080080500357d00b6bab710007608068c501137c804a04ae3002c4177fc80354030be000a20802513001564804e08008f912bc0080fc39b51800965bd2c4000a2d7b78004a2cca1c007c0503c4004e08099e50088e0803c637068006c080ca070004508038080025700ff2080040db0a8004a,
  0x80247d00e0ec801c1ea20c003e55780000be0800ec32498ac8002045c80001003d7a0002a068ed4002608001bb08002870205c100160800fbb1c81bc803e0807e7900171880280800469046b4880420a10940018260d9c001e677928001e01bc3c003808011ef0022cc801608031f7055500801407d1b80040080006d02f9e8807e0810f370004ec80365017b0002c0d3148002e11e884001e03000000120800859087d44803008006d3002ea4800c0800bcb96c264805a2666d0003e0bb439100000480f008007e1001f648022080205104ef308042080048b9e5d4c80240804c67004e84806c0800bc312db9c80f6080524500dc8081b207d25404d4080028d23b97c80a60802975003c78806c0801511001dd0802408004d500eb6880140802b69020020800651da74003a0800c910395a0804201ce0c001a73b608000c080ca930084b080240800dd3070868803c08013eb0334d0802a,
  0xfffb8006a0800f2964131c80920855b2f000050801c080010f01a4d880500242a800040800a136d19d0800808015bb000c808022080744100042c80183e17ec006008008839384fc800e0bd2f00078100081502254080e8080058100429080d20801c7304520485ee01ecf0011a08011273346a4801408006a30247fc804e0357f80022070074001a587380002a08038ff0054ec803408001eb145464800208012fd019cc0802e081b8ed00111c802017aca40096ce5648000c703360001808027d10011f080d20e1cc4005a2c4518005a080360700088c801e084f267000038804608000c104d94c803c080650b00a824808c080928300868c8006142f40006c080351d0054688028080990d0021d88044db2630000a080607300254480300bed7c000e08000e5accf0080300800751004060808e08084e300053480480800d690212948080080890b00064c80f008491d7000164864801be2c0168,
  0x8012fd133c44801e20b0c8001abe5fac000a080179b003b70806e04777401d808000a7beb414808c01976c003a01e2e8004a0800eed0475b480a606ee0802463c2904022e0883cc300003080680820f2700008080247450a8000408001191eacb08062080011508003b90206fd0052080fdb7003858816e956fc40146080a9eb0004a0804208006bb022e5c8030d805fc006008061cd015d64800606cbb0009a5b823400720545b8002a08001df9dd49c8020068e3c002a02e010007e16d1a4005429a0640024118d5c0016083ad83000198802a0e325c004201f2c004460e78bc019064df94004e08016af0020888002084d1c00a00806bdb0006b4804a689ae0001008011d7077580806e080085900482c804201f360001e1f403c005852f23c00a2080001708000259aad314012126b04001e08008717282508014,
  0x800a93003b5c82860810ca3000138800c0837add0000f0801421e6980034309660000610191c000c04905c002c05b49c004608001f3042a08800e05686c00700251ac00aa0804997040e988118a79838030008003d1060d0880f606036c001a6fc4a8001208007b50037e48046080181300ff4880140800125188fe0806a080103f05a954801a221618001e9c3bb4002208f09e3000018804414a4d0004208311fb00013480c0059e3401de08317a50001b081380800d3f2356e0819e0babc400082468840030054614001c01ee0400024dd5c8000c080006d02a6a0803008000d3028000803a0800251080052f011b8d003892b60400240802f7500ae4c800c0805f0900025c801e67df80012a0805db90167c4804a07da580102c7d8cc0048080d76b00016c81c208001c1086a80810c33dab8000808ecec9000028800c081df450007408046,
  0x30def8000a17a60c001e08070510004f880140808d7900cc20808a08bf6e100005c80a6080004306fe40869e08001dfb1c1cc803407d3f4006c080263f0074ac800c98e044000608028d5020760800e0802519096134801047f5a40138080027701d60480420800b6fb0feb080b4089af39000018805608007cf284adc80240800e570d63948022081bc5500009080323e5b8c00180807c73003ea480a2080465d003ef8801216793c006608224ef000f28803408000e908001af09d561001408070270021688228080aa470061d8803a4daffc00bc3e45cc01ba080123700eb9880ec080112d07eb50800416b2e800120800425052d64802606e3380016087b19d00003c80aa0bb7d800e8aa42e804160ae24400460800773004b30800c0808995000348801408079cd00a37080280800e1d22e660801e03f9e400140c46940082081f421000078800e15bdf400f0084042100019480180fee7c01bc,
  0x81603d001fdc8012038fe0001c080015b03f198802a08000650d9ecc802a080096b8b9800802002ac40005808001e708001f704c411000867d90000ac080012500c5b8800c7169d000600800be900cd5081b00800137045ff080ce080977f00196c803408093f7006f548008080a65d0005d480820800ffb009798804202672400622b6090008e080356f00ba9c8102219b1000f8080006b08000f167e80100f008016d300712082f80801b4f00c990804a0bc2e4b0000048082107328000e080669500047c80183a1e3c003411343c0036080564d001b48801a02ef0c003c8e795400f608003e5007ee0822ed98af400d2080008908000c112ffa100361cdd94001008012b500126c800c08001a501fd4c803cd6d01c00260800565135aa88054791e30003a080030106b2ec810e0800071028140802a080035f0047ac802a0aea98001808046d5000948806008016c300178880120ada3c005608015cd1491b88060,
  0x80244303b988805a08002a507f644803208074a7002d8080583f255000aa080002f080008b3ef595015402277c002a42be800012080003b080065504b5dd002c1fd594010c0800b0396fd14803e080bcb9000290834e01d8e4008e085b0ed000198802a0552cc00260800d550038388082b263a4004403316c00c008153e3000f04802a163a98007e0800c5f4b691480820805b2b000528800e08001eb12040c80580800fad321ccc805a036d38002408029210007508038080121f001280803c08253490005a880540eebe0001008f94000d8020df001e20b7e4870000048010477b7c004a07dd5800480619e800fa03b25c001e08001df02f80880966b1d14022e9fe2b0006e08f16a500004c800609975800be081164100389480ea519b280062098329b00001480de0a3d980114080010f00f11080de0815a0f00224c80780801d6901b5e4804ea63e080252,
  0x28f90400040802c8100258c803c0806a7b0004bc80201ca944002208000c5610e78806e54fe1400120800f4f09f2f8806c08002b347a86083280878a1b000090814408014b10024d880080a63d800400a96f800360801297000d14803608065a50003608008080017f0fb45080160805f4701a63480a2080161307d8e08044183308002a0801f97033dfc802808178af000a44800e02c0c8000c080002508000951991010036080425b0028048004095dd6300000c805023776c0060344a94009001b3a4027c0802d1d001ccc820e5af078000269f01c015c3ff2b400e40644d401aa0935daf000020801024270000120803a6700770480021ae168007838fe2800160199440008080088300580c80480808ce3001c94803a034878001ec724140032080db800340800f43038fa080480ce3d000381c76e00022080130d00b82c807e080162515bee08264,
  0x4da68c0058080c7c100018c8024081ad77001224801818687c00c60800bc3023a78808c08007c9006a40807c02ee18006e01b85400100800061080019107047d00206199e40046080f3d10006008048080157d00471080920801565000b2c8012080184908ef1880460801feb02273480020808fd5008368809aaf167c00b4080083f126f54804217d5b800c608102f5003234800e080004908000c70c6b51011e0817f2100009c8068080707501022c804e398078046814e97801920800ab500c9a4801c0800097024b4c80500800119080016f0a325d004c01b53400060804357030228801e0a0cbc00080800101080025f022a6d007255026800580800347009d0880a29c416400440855f2b00017c801c023acc000217e670009608001df080049301d2f5004825458400ee08006f70057a880c604d60400b4080021d008f1c809c037c2c021208069df01f348801c0800af3003ab0806605ca9c004e080014b0364f881a6,
  0x32a900026ae002c001084f504000e0314c800645d6780001a39db8c0054563edc002808006a3006e94813e080026507ca88804a080385f02abec8022028200008c08001e708a1188084080493d02896080360806f4d000a54805a0803f37001840803c080073708822884ea080058f005acc8258080135d19584c80024664c000540801d63027388800c0800655009b00804e156e44001e08006c5096ff8800c298b5000042057e80042080634f00459c80020819e89000e80801628991400bc080020b6d6d9c801c08008bf20eb6c801408038cf00222480363281900028080023b017f408018080052f080085d003e7100200858e9b000230800a04cd4c002c0800cfb0016f4809c025c4c00a0044b740014080ed11000424805a07e590001cd05eb800ae12194400d203907800620800e95129e5481ec80296402c408042d3046b0480460800955160968800e,
  0x80009d080013d307209007608abbe7000024803c08007bb002b8c800e14ad28003001bc380012142f4c000c4110f400a2082e44d000688805808319a50005288044216bc000280810213001d7080140800685019508800a08163f70000fc8020080121f00f9c4807808237ef000064801c6b348400482cb35c017c081d1c00520802a7300a020805608000bf08000fb083aed003ca21db401308a1a3404b80800eef004f9c80ee084e113000090803208004930754fc800408034a5000fe480b00df6e400782160bc002a04844000040800463036288801801d118003c08001391854f080201e695000221962e400060430800020080052900c2c08058061ad0004a7a76a400ea1f9aa8005407ad80015408004e113c63881d625e844015a08001af08003ad008a79002c01f42000b296a53c02702a22d40036080141b025d7081440804bbb042df8800c,
  0x7216c03660806e3b000e488048062638000c080021d12803080fc0209c800403edaf80054080175d0017d0808a080006d08000ef12717d001e020940002c080110b011f38803a596544001e0202f800420800d8d646c4480d208021e908bb3080148cdce80082096317b00000c80f208570001d808402e30005708296031444013610fde8009605412c001201ee5800a208088f300bde4800808d2a40030143c3c001e0561f8001c0800049231840802a03995400800270a4006008007eb24ed8c80040801999015ce4811a080010f0800185185971003208004fd057a1c804804322c00600800e57611c84807808503410000ec80ca924078000808141b900047887c00898d8f0000188026080134517ef6c804089c1cc0024080011b11a15c800e08001b1080021d01edb900a009f168000802b538003c058a30000c996188005808022a30b59088008,
  0xce3e14007408000b5080015b4677ed00169f144000ba08005c9027a148032080628d0149c8802403ffa000882000005080009745dbf140502e1710001624fc24001a15d550000c117c680036080044005825e03c0050084afcb00036481aa30b0c8029a080259d000674801c080115f18cf8480140809c5f00019c80305b18b4001c08000e504f404800c084ef5500003c800e0804b0b000638807602541c01325247a8039808c1980010080419302dee88038d8ace800220b56a400301ce7bc001e77a828000c6fa80000c8080006d175450801e082e53d0003c480b217feb000bc080042d5205f8805e6d632c0252080160f00208881388ad068004a080187d067ae480228970900032080179b005614803684ee60004e4409bc0034081278b00162c801e080044f0178208014bc8738004e08001b108005db017a3500f0080039712c1f4806c,
  0x5a590001c06cb88004e0840de70000e48078080157d0030cc801e08003e5016b90802c0634180034080a11100867080cc17d438002a08005770bf43c80200801d89000e5c80126cd4000034177c78030802a12800dc9a7c10002a036e3400a2080025908003f5009829003008d23c100007880cc0801c3d0057c08036080018d33a95c802408025f9007eb4807401d45c001e080099b005fc880284d5b48003c0cbca00008080051736aa50802e18ae9c00500a124c02020801dc5010ad0804808000710bb800803c080472300f348803c08b83000120847bc700017480380aced4000608001990a0730801e080374f02c90c82b00770ac011c08000df08001c9060345008e028f80002c080065b2e1c68800c01c9d0000c08007550ab998800a06599400980829f71000d4c802808021af012984802408018df01c7dc8078a9464c022a2d15f8003a0816513002e448048,
  0x4e3c54000c0801885020ff48014080048b018f7c802e080011b1e6bd0836008000e339ef70807e0800d2b001a0480fc0816c99000144825e3826e00018031d10000c670d580014081b817000a70806a5aa17c0026080037300a25080224a15040006080024b36d5c0804804623000de0831d0f000084803e366778000606e884001c0b085c0092080043fafe11080400800cf70190b0807251a6d4001a1fcb280046080038b2422bc80560802dc707f640801e0806d0f00889c801e8c577800183b27c8003c097e200060295e200240083c20002a18f4f400100ffdec012e4e5890048c0800761007e38812c0817f0900022080583a6b900006080049303210c801e08037c90791b8806024ba480060080033d926328800e02569c000605c08000041af688004e080b24900633c80bc08020b10009c48022080003b0e47208008,
  0x4e5868000208083690001fc800608031b102d1e8801808002ab1035c8801c3bb320002a0800fb3052554801a0800f5905c40880a20800aab1f4d34801601e378005008000fb044248802a0390d4007e086c18000c0802149000ee0803c08000a72d0dd8800a11553c0056080bb2d000278800a0800c6d017ae4809005c7fc003c096a47f000024803c081345d00048c801408000d307ebcc807801dbcc0100080062b0620c4838a080909d000b5881280805dad00282882b20805f3b004eac8046080064724a338806e02eff4003c0883a65000154801808000d3163f7c805804f5b4006c08000bf08000e90835a5000c2efa4c003e08316e7000388804e08012530ef41c808408032ed002fec80220801f7b040b308038478b20001e0800b2901141c803a08003cb005fd0806c080116f0129a8802608304af000124802208089ef0001c8803e0803c4f005cd4804c081d44001808107f9001e54801a08ec1000480809b63004840800a,
  0x8008db01fa8080300800b6500ece0806608005e7003c44802a095300003c0803d850018e8801808020fb000818807c08004cf0115208060080685d003060804808000350537f0c0020802581027e6c80e23ac638001a08057c500970c8012082ccc90002b080c0103310001c08010870014588102095c7c05c608005db04bdd880060800f4704d804810843af2c008e040a100066177d1400f84a62e400040e1b9400320259a8000ac0f78c00540c10a40006080041b02a480800e081cec700007c802208026c903a560803e741b8c005e13d568000e62548c005808038e100765c8036027090000e19295c00c0080020b0125fc802a01f4c00118080616f0241b0804812b40002f408000490c442884c40802e190005f080b80806421001320800809f6dc9000010803008002d723e970805a08018b9000d0c804e34d06000be08007b507e3cc803e0429280028,
  0x6c1528000a080282101e7a4802a08005bf00c600802c06746800240800a7500b06080600808f2d0006e08012080433703009480fc085da6300008c8214088307b00005484d60800dbd0569f080d00806b57001c5081920af08c00120bad6800b403d3e0001a082527d0009f4801e057f50006a031164005a1000025239448806c0827f710001b0801a03d69c00060819d050007d0801808095890001a0801008000e3013b00802c1ff0d8002e0800c07029cac80200ff4b400ba18cb78002a4a8f940012709be000060801871031384801e9f63c8003c080055d033820800aac44cc003808963c70001048036080a3a50001d08018080167520aa408060020680011e67a0340102d437c001ce080022d08002a50107ad03b40801f67000f84803e0812f7100014080640801b410008e881b00800da300d6c8803e4b0b140006080014b080050b00e6510004080040f037968801a082e4590001cc802a,
  0x74b6c00120b73880036037edc007e080055707f0408052080032b0267b4800cc3c18c001408021af0050bc800a08004d504c48880260800fa700404c803c080986f0008d480040e5f5c0014676834001208002a500db50801608002f900cec48018307e3c007e085c51900004880302180e80024095cd1f0000308054444858000c26f010005aa876bc00420ff4380014100004904c450803a0339e40066080467f001d108180080051bacb510843e034fbc025807f8b4000208000111461e0804c08001af0fb7d8803c080050309d950801e080626500393c800e063e7800ba128efc00c001c82c00b436f68c0030804964007e08001eb03ef00808209f654000e0d0b20002208001d3016fa4805606e1b00006080034700974c8006080114501aa6880460259a4002608021dd000800803c7374e8005408d123d000020803c,
  0x100e3400060851107000140800c20f948003a08297a1000744807a0736c000123d214c001c082a5e30005c480e6083dae1000178801008029e3001ae8803c08019c706c000801e31d4e400380ed5440040080064735e89c8056082001d0000c8809608005e7d22f6c801e099ac0007c0829dfd0000d880140cece000300800dc9095b4080840863b8d00005880b408000c508002930193d102c208003010085d48554080aea70052c4801e1226080004136b60002402b0c8002c170440000a08004b10e8254805a5b28280002082f7df00024481660800593004b188036080262703a08c80380dbbbc006a0c61f8002608065ff003934803c08061090006dc800608007450117e8802a11254c00160203b8001e0800fd300153c803e0800d3d1b3250801c086f92900004880120801675110ae4802a0417c000440820a29000e38802a5dade400600399ac0060080095900bcb4890c,
  0x31ad4400487ad494007608001c1091c808198080008b0aa8b0804a0361cc000c086d5ef0000d4808208023090061e08006571d7c0014080e615000e9c801608227dd000840802408098dd003d38802008000b5080010f02be590082080098f078b04810e080ea7100601880a208748c70000e481bec35158021c480ce000e288faac001a080107b0061a880de0712040012097bf8001c08001e702f43080507448f000247125e800e408003470b75e080dc164a7801e60800821003ccc80200800049035a34804e080f9a9000680803608007c310663c8010a633d4002a0800083070da08032157ffc004e16e160005208008ef10c6ec802a0800281010398808408009e3027c6080e413ed0803b4080ee730004b080e0080039700c29080a00d29f00008090f9f9000020802e08002ef0b51048074138284000a080098501e6488074080013d0800329055fa10076080307100ef7c805026d91c0024,
  0x62b74005c281a44003a3f0750000e0800a39c7213481b420e824008a0f301800501801e800660f8c1401ce23ab50013c080007f08002572119c9001e04f65c002408026830425ac804a08013f900b7a0801608001b101eb7c806805cd1c00900800fd318bb64802e09aed80050080163d001378805408005bf823fa080fc0810f6900057881840801bd91d5e60833e0801357000fa4800608001850a5e68804c2ef2c0004808000a7080064d024ff100202377f000760809cc100219c800208002570800527017001002206360c000609672930000308062087422b00005c804c0dca1c000c0804ed702466c80200882c405503bb14c0024081352f0002f4800614ca7800382de9980004082123f0012f080a801adc0002008000c102450080100800c83047220812e08001c1336b7480160804e1d01b2e88068022258006606160c003c0ff3340106080011908001510ce599009e,
  0x2bc9802307fd54800160802e2d0050ac8042080011b00d458816a49dfb4028208e683300001080e4053428001008073e7019d8880180800be10939d880260804e5f000f64803a080138700e2f8802a08000e3277a7c800c0800f0d001224802608021e9003f2080465629bc000808008e901e31c80a09213cc0060030f9c005a080438b02d93080ae0806b9300159c802c080edf7000844800608015bb1af3f0802a088967d0000dc8096080052f005a5081901374f0006e080655301a7ac80364de648004e09a9cc00be16b69000d20802db5000864800c0818ca10000cc8072050c70002008eaedb000050827a08000f1080040904082502ba08004fd069e08800c12bf9000b8022140001408010f100c548802e0343bc0036087f3000840804d51001f6881c20801349039c24800e4675b8008207b3e4003808042f100139c80400808b0d00435c803206ddf00012949c1c0058,
  0x8000df0389ac802c08319c900043c802808676e10000e4802608012970017c080220802b3d000624803208056330027f880a60809947000c6c802c029f0c0004080a993000264803e39d4b0016604bb94002a08007bb0a16d08054080c6a10007c8815001993800bc08000710302b0818a7463ac008c08000e9156c9480341a24c4019a0801d87000778801008007cd02ccb88008433558005e08102df0001bc800208053870042f88064080001f17abd080440a130b9000008803a0804219010eb4829408002830ace5480aa0683a8003a09d818d00000c8212080064d072e008072080029504241c80a6080050b0284d0802cca7fa800300496d800700806dcf00157881560800a8b03c7d48030108ec400380265dc002e080348b0007e0805602ae2c013ea0ec3800ba04e1ac003a6f48f0004e06488400020800aa90211d080102aa1d0005c0800bf5017048806c61c70000f4,
  0x8004250150f080cc081f9e50000a8803c080136904d520800208c8ff300001480308a5abc02d04ccd14000c082fce9000a3c86302bc4d40010080ee21000924804a080059f055310806a139e6c000c08004bd01a6c4800808034f10252c4803a08004a90196808020083541f000640808e6bf0ac000808002954f487c800484584400080285ac003a0825e37000078800c236d300066080051b09507c80260800b93008ba8803c1cfea0001c0800269080050900a0c9000e426df400060821c0b0002808058784410002c6554f8001c1b6fc00002080835300d87480343aaea400080806d390011148048334c24004204b5f00046080144d000c6c8012080582d012f0080c2052dd400520806b8900220884aa081b97f000204835c080891b0081ac80546e3dc400520adb80007408002e7012638800a0eeb240050169054001208052c9004e408040080b14d0008408006,
  0x83fb77000044857a13dca0009e69cd0c00240cfadc001ea53a6000220806bbf0002ac8006b76b100054080051b01324880a20810585004d3480060802867089238800cc78780003e207184007c080f96d00063c80a404d89c00700835f9500035480380d217c00584aeddc015e08009f5006238801e08059b3023e94802a080017f05f758800a0b5374002c05c944000a08c3e53000018801207fb3c000c0813faf00213c804e080038b0082e08174080007f080033503e0e9033c082f3a10000c083d20443040020080210d004b34805a080d4a50005f8809c080100f00fef08006080472900eb34802208009fdb38aa0803c03b838000c01d3d0003207158400300303ac00480802a8b0540c48028080024100740480780804d810006cc800c080011504f4f4801a30ce30000c08007cf029e78809080286800300801343001088802451133000060309f4000a,
  0x13bc3c010e5a6b2800060767dc002c0821a2b00016c800408015491d3d0c805a0815c7d001e188002b492a4005a123950001808005a77974408018080017b65e6f080543d92380048d997c8007e2b06c4001e08005e71d1aa0800a080188506fb9480020836a5d000058806008018eb001b888112080220901d004801a080203301f3d0801e03455c000a0836a0000c080267b0045d8802a167acc01040802fa50363c48058c28d64019a080006b080007102fa5903220800251009e6481024cd10000265aff7c00223a8750009808070e5001ac0800408002dd00a218804a0c3d26300000480520801655004e0080746ab508005808021f1063138805c01d15000b208001bb01b564802a08002c505584880801a60d8001008002ef23a88880a80477a80056080448f002b0481060e5fb0000e39dc840042944e9000580c4080003808004a9004570813e,
  0x8001190fbacc805c080033b043c3c801010754400240800a8167a58c802c40b734002833a9d4000e36f878000a08a39c0014080496d00271c80160b1510005a0a514400121949b8006c08006f112a3e08066c8bb9c016a7bc040081a1a811c007e0807825000450801a08001cd080025708f2dd000c029354000c0ab95c000601fae0001609a3da700000c801202a3f00012bb5b7c002c08008db004c6c80340803eef0008948026a48de0001c0415c8000e064d8c00b82a449400aa08002652152d8801e2b0dfc0016080064d004920801e08348c70001a4803c080021d0090248078080ab5b00047480026adca8003c07fe800030080011b0aaaa080040800acf0a5fd880ae080166911069480f60800371007f5080440805ffb0099b880100800029080038b07de0900481d2c980078044e0802dc0813a57000e7084ec08000ef01cff8811a,
  0x80010d08008e9011199001c30a9b0000208112a500184c800a23c50802489205d802e803e7e8027aa5303c002a081b7af0000908018085fa250002a080c8cc4550000a08000fb29c5448020051b4400221d7e58001e0547ec001e08001df0800355007e01007408e3e57000028808408a310018421cac800180fcac8001a0803f0d0119a4801caad81c0006080590300c96080da0801c81003704800a01fa28002a08008591b32c48012080001d279720801a080a80b0016f4802a080a9070010b8803a4dd2c400060a5d680068081638b000788803c080092b28e9d0806a080033b8059d48012782b08011051728800040a6dd0004a0c8b2406060307d000728335f401c803e03c001c0899a670000e4801201af4000500800e35002da080480803c970004d0801252f86401da08002770097a8800a2b4ba400060ae0d8001e,
  0x98820000e08431ad00034c8024080050b00388c805427281c002a080bb9d0071c080a00806037005280803c029bf8036e085b61500019480060807603001a6080fa092cb69000024819e0800035080051707f831012e93fa6c016208003472deb1080c6080099b0138c4800a0800095120ab08060250ef000680803457009c20802412df78001006e9e80060171fd8001408002cf00d07080403a1490003c7b1a28000e345fec004008032a700375c805a0e1a380024049bc0008c09c90330000088114767f80027408030fb00ce5882cc0801d39027e0081ba08000a342c5ac80660801e4f026c4080aa0987dc00c40823ac500026480200a1c12d000014800a08688330000f0803c0cab48003c83d06000181d421000080800751167de0802a5004a4003a08002a500cb8880140801319014ef0808e02784c0044081239d0019548030d3ca5c007c0847cab0000848056,
  0x42840004a03f38c005a683b7800462664b4000805891c0054081098b0023a48042081b905001310806c08414af00038880180801c73103298806a08001b7999dec82d2080219506f6d081fed18f1c023433eddc004c08005b3024b1c8008026d4400248ee4e40010085776300003c80360800101027e108086080037100b86c800401f2cc003c0a37d8d00000c8042080e36300024080d2030c6c00500801f0d008a4c801e08000f10febc0812c74ef1800a60cd55400240374c4002c03b96c004c893c94000c0810e770024fc80600356f400a408001cf04cec4828c0355a401d431e8ac001208002dd02a120800808005dbb5e85080f008000c15d9d108304080014b0c5e68815c0b5e30003c080019131b768800208119ed0018c4801e08261110002f8800c548f20004808001b72a853080040f2838000e23dfdc00be1b97500048,
  0x24e34000e8905a0001608018e502538c8020708eb40010192e34005a0802b3300072080ba12bf1c0120032ea401fa0800089119e888006c087ac00a00800b8d00ed5480180b47ec002a4fe3180170691d7800041fb9c0003c35296800440884545000140800457e448005408145f30035108018080a45900402080f00802add00450080aa080019104bb3c81d2080260f00baa88056725174001009d65c000e08013ed005860801231346c006a04e73802002c0d5800ee0808fad0006b482ee080017b08001a50551110002064b7c00280803e6300120c807217b758000e0800e35004cc480420803c0100bf9880f00800c310256b8801c080092b3697808014081acfb0021b88058080037720d708812617808c004e08663b3000240801a08001390a4d148036080574700062080dc20728800a81cf72800080f1228002a0800c73003f5c803a,
  0x800a6f0017a0813822635000069b139c00621456a00048080178d0009b0801e080101f1942cc80663a943800340800089049fe0801a085b63d00017c80160447c000200880c3b0000808058080036d08ea708048080299b0009c08038b6ea900124081093d002178800608034f102f67c813a1501b80028039a380096080de19000a5c8038034e4c004c080018d1fb414806e049dd8007e147c740262080383305c9b88230080017f03cf2880226e32d4005a98e0b0002608746c5000044812c0804bf100e9b4812c93fadc00160800133031db880600800841071e08806e04027c000c080156b023e84803a05a3c0001209d084f00000c80720800d8b01ba6880c80809113000ba8804804707802940812143001d5081620d250c00287dd2f400200801fbb161ad4804608123d90000f080b4080bbf7001428806c0987f0006e30276400c408087b3002bec8078,
  0x6117440034080abf5000bf48086082d955000178820408001fd4178008094096ee8000c0800481007bc080320bc0d400345264dc00380800a93001b74807c032f4c0078080e9a1000aa48066080727f0065d0803204f3dc0024025db400221b1aa00060080277308976080d45da2f800b208000892bacdc81e20823b93000a90804e13b08c00ae67215800c4c5ba70004ebd82440194084b8410000448052080dd5300085880e4080df4b00126080ba08023dd001b0c80e63fc0e00072490f1c0046080017508005d101af110002080013902593c8022080295d019908801a048ebc001e07d0a800c406441000540800e75002388804e080409100059481fe5b07d0003e627d940006080c1db00426880b401bf80001808002a163a9d080be08013d51342a480688911f400600679fc0022080722f012300823c08fe5801fe049ebc0016,
  0x4c7f4000eaf4d68001608058ff02fbec80ec01e35c002a080763d012af0806008016330448d0811a08004fd00ca1c80e4087a24005403c43c005a435d48001005cfb8001808019b5000d6881100800bc3004c78827405cdc003980562d0002408016b50da708809605dac400105e2b3400180802849001e6c804808001a3025a1c803c0801dc50950c48078623a54001408d6847000014801c02433c0018080097100492c800608035dd0013988018080004908001b71595b900246d1040003809a164100001080100edd5000cc41d648014002e1480060b4af78003c37ae60004e0d6964014eac97b80104257660010222739c020a08016e5129f88824c1338500070080aac9000390803c020a78003c489c600006080dc2700036c801e45b5080014080071f0d5a9080160800287851934803010d2140014,
  0x8020ef00b3e88006080013306441c802c08000c58e2bbc803a08003e50a6590805008045050077b083720807e550055fc800c17b4440120a8550401ec080008b0bc46480280e0e440006081949f0001e0802a13539c00240599f4001a5102f0002808000256f70808030083aa87000060800c68c328004408002a100ba80808e0800e8f00674480443a8854001e08009ef0729e08010080db25000480806e08063170003dc804c0800a21402f248018080154300228c80066c89d0001a1739b4004608001f737965080320809cfd000a3c80361a13400178440f700102080f0ad00011483c633f3c0031a0250ac00100809f770025d480265ac8e0003c0807b35002a88802a5ec12c003a0800a81004b60816408067cd01ab78801e080042d023e1c800c0800a750056cc803a0802b990040508006236ed4000608002f50190c8800e162bfc002283ff28002c080010f0cf880802e,
  0x28584012208021c700242882f406ded0001608035e700b7fc80120801381014d60800c08004d559adf88008031f580042050f9c001c0801633001f14802008101a500377c8028085fcf5000144801808002f900ad94802a0800445297048801808004bd00cc78808c08d3b3100002080100800bc30012c0802a0804c67037f5c801a34de78005e74ccc4004222d80800185ae1a80032080eccf000124801c080007f080011506615d00bc0821f7100010c814e6f8058026a0d2a8c000e08004b127b13880403042a801bc08000970800115037bf100ba6e663401da3cd1280102080463303e36480a404fef400305b17340048063c1c001245ddd8004c0df050000e0895b3900002c8006080728f000c68803c08002810740f0800608025970b5a8480940800f591f9dc4810a73068800180811c3f0015f880280aafe8002008037f106fef8804008003f119fd88802008025930141b88250,
  0xa026df0000108190236190001e285174009c088681900003c80020853c9900006880881ec4980002bf0c0c008a0800509d7d710803c03db6800705298d80012994e6c00c808862d300001c80060800c8900cde8807c54bb2000860819585000194811e0811f750003788308089d5a7000058800a07b8340012081cb23000090802401b9d8003208018f50088b48046078c48003804f32803c60804fbb00175c8022082735b000588800e081cb9b0001e48010080030500a2fc80420800cb300b0b8800208255a10003bc8016080059500a518809c0220b000481174e0007a6ac7ec00c4394b6c003e56a2f8001058012800324c8a34002208011f5004e6080081551d0003c40ff88004008001250ac06880ba0800b8d05751c80960801ae300133880aa0803eef00422c841a080df1f00023080660800bb90168f480161a39b8001e2fb47c0030,
  0x807361002d7c81001d1f540006080ac570020b880421d3db4002c58ae7c0010081479d00012c8086080303b003410802e080051b00b70c805c0506bc006410000250c2e2c804466f74c00640800fef00f7bc810e08017e909ec28801e08003d15a774c8032d5405801bc3e9750024404a9580008080267b0060f88024080388f005210800a080031d8a3954801a03b6d800284087f80008080db3b005638800c08046cf003df080a62082e4009e1a8f78013008210b9000498806c080024b372d508156083cad90000e481b0047a24000e0803fcd000ce8801008004cd016ab88038027cb8008a08000f108003f500ef6d011a05b8b0004808022a305912080303d658000220809d6100b4548042080017500b838800808000610800851029769006a09267c008a1743c0009c0212e80140059ab801629b0254001c06b4cc004a085cb80058730278014c,
  0x80026954f43080100800b2d8f3f108068080016f02dac080102276a00048bc3130007203abcc009cc2220c01b00800b6f04533c84b20800ed1007130802401d858003c08000c70273d08028080003d1d4a20801208054eb02c8d4802045174400360b98f0000608009230026fc802a093550900001080a8991e2000120800a63204b8c8046080c739000150800c0801da700958880f208005c941be2c801208000bf02f5d080121d2d0c002e0804021011cd08044080259d002228807608001fd00b5a4805408021f5013f2c80300804d5900f1bc802a0c87000224080038b0066c8877204686c006608000ad0b47f8802c140dd000183ae880005e03455400121856a0000c080011500ee388006080078b06cc9c8014080d7ad00068c804008010bb0016ec80060728280024080011b08001fd011881000698cc7c004a06dae0001008000c10684c0800225fedc0028080043f01314c8014,
  0x182070004201eb7c0020b91a24005a0395c803c008000a3144278826406899000240801039163b6880167d285400260892100018080467f004dc0804c01cbd80012080003b080006525c89d002a08000710d5cf0804e083a387000594805408009ad00e60480b4aa14d4002a0801de10240f0800e0405040052080119b2da5f081ee08441df0000c480ea080f0d9004040800403eb680002080741500b4c4802e11a558003601b50400360800265107580806025c1400474064f3800680801d7d002998802a2ca0740036b29408002408005ab003700801e08001eb03bdbc805a06d5100028076d40002603fab4005239d4100008080046300934080642719c80060a224d8001208009eb346a9480322d2630005808001e7041a0081340803e81001538811808005fb149118800239cb8c00180fb714008a0801ef7003ee08078,
  0x1737fc001e6c94e0001e080153705cdb483380809dc300025c801c0838de9000174812208002a10f783881ea2e89cc0062080009704c9a0809008004930322c08130080050300402080aa03e6b400a60a0d40006e17d68c00100801c45003f0c803208214a90000a0800a675cb4004e08d3cf3000030800208013690907f48030080a69100bc8c80187559b40058b4963c008c020fe4008e080271700067880b4082ebf100009080240802d890143b88002087a63300008c80e4080a8c100829c81088350340304be541404160804b430284388022540e7c0006081b6a90007f88008510218003c0806b890002208004404238001a08009d9142f9c80241ab2a4004048d1c400c056886c000eb78a8000040810499000b28802a041eec00bc0be07c00360804e5f003ec0803a05858400c0123fb4034a055af8004e0206140016,
  0x810b8b0003e0808a4f86bc00a8a9f18c066a08169df0003d8803e0492ec001808001df009f64802a08021c1113cf8801c855150000c0314e8002a1f2294003008016c3000d5c802a08011e702859080086b47c0000a2fca24002a0808cdd006af8806615bd9c004203310800b67de4540034080010d049614804a08003d1c087e08130080037701c44080060802d4d01a244800e080382103bcf8802a01f664001e0821fa10004a880420564dc003a0803055087bd0814a0804faf01fefc843a080069d00336881d488fca0006039946000460800419009e4c8014080096b17d4f480460391e000126f6f840044080033501408c81080b9b34000608116ab0040d8805208008e9801e648014133a0c0052059b68000e21d814007009317bb00003c805a080085902f508804a1177240012144d40008edbc4ec00140819db300023c8010,
  0x8000fb0109f0801c0830d430009788006080263b00749480140800b89004e64802474118400641558ec000e0800a8b8f9ed88010089f0d9000078800e080446f00434c80283c3d8c002608006fb4a2d00801c16168800120202d401560800f0b27ee0880140802c23005a508052b9c43c00063524a000feba1a5c01020fb86000d22d22c40012080023300afa880600806cfd000328802201a97c002a07da00001e076aac00ea06729000784e5d0003140b228802aa080bedb008b44804e080020931c848803008008db0219a8800e08056f30008bc804c08015170012848018080150504362c803608008ef009ca8801e0802fcf0056948032080246b03e2e88022080146b000b3480600800815007f5c800208086c3008ed080460cc114002a03b73000e6080015b1f802c80480800c5b02938c818028221400360817321002938804c449c70002c080d16b0078e8800c,
  0x819f33000d20809808015170026b080060800b2390b824800c0801b91001a2c801c05f64c001a080074b00ac6080b25c795400f0028b8400440800511d3d68c80840819f210012dc806a080a699000798801408670e10000d08130080007f0500d082b202679c00421ecb28000208410d100008c80960800137014488805420fa500054607658002e097d1c0230100003d078ebc807c08006df1b1cbc802c08000b5080032b0345ed01b408013450de204800c0803103000834801e0800455004740801e0800c0b12896480622b99c0000c080179f006928801c11f6d0005cd7a20800781bd208005208000e30800265045cfd001e08056ff000fa8800210e364005445277400040800de70174fc800208058030101f080120ccdfad0000048064a031ac00bc20ff6c0252080a943000418807c0802987000930833008003fb023f7081c208c8bc0248082978300034480240800fa300160480120860ec50000708030,
  0x806b27001c3480181719140004080044544a39c800c0807fed000b7c802c07daac002404243c00b20800355004368802a0807c070012fc80540a1fc40008080013d12dccc802835f7e4001408756bf00002c8046b1c3d8002acc066c0050c7a354000a02313000320886e21000074804008009e309bc4c803808046d3001ffc804e082dc11000220806008021b500112080b80800199082d10806e069b2401180a8264900000c841c08063b30084f483841cb20c002e080079d3c26e8801808286d50000d8802c0801a11012040802208028970128348084031a04001e0800be9010698803808023e300cf0880520807dad0004a480120313800014d8d8580046083547300021c804a080970d0003388018083df9d0000988016080010f196284802a0800c1100ab48803c0802fa5025410804808015411bd0808086080011b08001cd0602250034080252700201c813a05096800280800d8b1ff188823a25064400ba,
  0x8021e50184d8800c0ee24000586a839000625d1aec001608016190017a080ba02a3e400b0127ccc0004048564017c4f178c000c08298d5000154800a0d1a600048100009d081090806608066e30085448024080356500047480085df8e400340801d99025ddc8050080052738e7bc801e08040bd000c088058203d180002117e8400041b8844008608010c10051a080f408000490ccfa882b40dd170022e20a8bc00e40381bc004808171410000ec800a0805567009fa88152080055d0c740c80182ad5d4000a2b0620007e04b3fc004a834770009601a704000ad3ff5000129323040042054018007e08065710075fc8108081837700095480141de6040006063008003623d13c00ca3df9c8003051df0800200803a6d04e638809a0812af900015c801a028be0083e08211b10003848014,
  0x801fd304b76881f8080a0990004c8800e7f06240076c62af00144074958001206d134005c06c8bc0018074f8c003607c99000f00800b5d0a03d080060c3d55700000480284e61bc0014061b2c007805753c002a08000f108005d50131c90070180001165ab288014080024b01402080100a6ec0004849881000c808749ed0000a082806352e003720804c93029274821eaddd0000d0085d2e90002a0800cadd2880030838c3800380ab4a6d000008807e0800151038e4c806c0bf38c00340802ec300294c801e6ab600001a0549ac004837736c006608052ab000610800a080365300bf64803808011830fb3ec803007b1dc0010080cf37000174800e1338b000ac08003f146ab68800e080284900092c800aa14dc80062080084100c604801c0d5804003208002ef091f28802a080138b09dcb487600801a7d125bec80085bbadc0036,
  0x800eb7279444804e52cf80000c08016b5007f088008081b623000838804202d7cc003c0ca76c0004080375d0005ac801446b8d4001e0808f6900a150800a5b1394006e0b5300000408003e596ee68817ac01944002c080325d00227c810237e6b800ba0efc8c018c0877f5d0000a4800a080283d072798801e029f94001e08000974ec750800608622c001e4729f8002c0800eed010c308090080007108002ef046a31029a5a707c015c080038f16a974809c08027d100a24c8024019e5c012a080a9fd001290803c080236b0020288030a3e378002a080076161800c8006127e180006190dc40006080a0df0003c08030080481d000360806002f6a000fe15bec4008e1fa1a8008008c7c800ac080144d010b3080120800925086ebc801808155b900015c8030b1284400121903c800a40804b0b0032b080423b389c001004410c02b2,
  0x80006d080022d15efd900b408151630000d081740978380096040c5401480808ce9002d84803e08032990091f08022378684001a0814b010000c8801c08023a7018d20801a091e640006080074503dae0801c0800373033678803c0800dc90045f0806602ea7c00d209894000e6080025f023974802208020e70195308014d64fa8005a08004bd62646480960800ffd0c665881cc23d3f0002c0f9d7803e208083b100e9c4803e0802419011408810204247c001c08025f9045c548036080e0950008d0801e0801df900143480600be62c009803013c01189645b401980801f1b001d4c800808037f10045948024029e6c001e080047f015a30803620e4d40180505ccc003401e3240026127430001c0800d01662358808c0b2fc00078027d3000823b775c00f84985840006488db000940806c55012e28836c0801b2f0857d080f602febc0024,
  0x800b0304a6d0807e0800119192c248036080481303c468809646b08400d20800035266b08801a03b95c023e0f83e801220804e2b0006748204ad67f4002a0419a8001689f76c00b00802cff01d7f4807c045bc40012151c2000020802be70058cc801c4607040008080162501c69c81fc080079d00395481040800aa9008dbc8034080037101ee4c803c0800bc300218483900800b3f2c9544800601ee58007e0e1b340062250b88001e080606500043480ee08007db0082508096067674004e01d2c8003e08021af00c364808e0806e33000b1080501fdc5000061372c400420811fff001ca080a608002512f2fec80620805093008d50800605c3d4001208063c1001c6080848abde8018691987c001e3fcc100060080009708001b101c071000c080d9a5000b48803c080050b009e8080108055600032080eb3100356c80060806cb3001210800a08054a9000f6c80c2,
  0x8001510240cc80f804061c00884160940668089396500005c806427732c002608001672205d0804e08003550090c4801808334b10000f480ae5fbf880016ceff04000c20bac4003e080041b0047d8801c08a348d0000308042cbc04c005a08005abc8f62880240a66b0006208001cf0722b4804e08008cb0138d080480800b930c69408052080440b00039c803608002659016b080841af748006c084cdcb0003f0802c06e698000a085f4400300258b4000808080e101297c80665d5ea800d008025e104e7688020080327b0023c8805a0a355c003002855c034208116e700193081de0f15cc011608000a70f54f8800a08005adac665c80b008002d74ad32c8198083817f0004dc804831e55400600805bb100312480282836ec003e0800af31ef6c8804e087810700008c800444c8440038080011502cd9480520801169026af08042080428503ea3c8032118178004c,
  0x8009a90183e48062080da77001f7080640800d55001a58801e08055c9021c6c8014081625500023c800408006a1002874801208004190c8c588048080892d00667880e40824ec90005a0805042680000d007b8a000060ff33c00120800b290021908056030604002408033c10004f4801c3b733c003895a56c00361a8e08000621fe84003c70e3d4003608048190465b8802ed7601c005606d6d007c2081753d001504819250a9e8001649f194000808000252c05ac801c30404400360801369062028806e07d774000a0e4af8000e025c1c000a26eba8005008003f5015e188028083d4800060877c83000084801275dea8002a083df6900006c8006251ef8003c0800c3100d6b0803c08001372cda08806c080025f02d6c0800e03c98c0082019f2001042e0538000cc1270000300800dfd051ce080100802800066,
  0x85bcbd000030804a080c65900019480240b8a7d5000004806c226db400287dfea4023c650f140028080032911867480260a2403b000008803c0ab8e0002a08064f1000364827c07c6dc008408013810ad3fc806a080d17d0004c8800c08006116563a080a80806cc70011708038080143b001e20827020be400100080b2ff0006c0802c080088300dca8800a054594001e0800ddb15cca8802c091a221000040803a339ec4003c0823773000294803e081e701000db8800a082966f00009c803e0803871028ce882a642b8e40034aa4b34004e080023308017880600812f350009a88002029aa4005208106390006308020060170000a019c8c0038b9281403ea08018b3009b08826438eed0003a0806bdb0004d4804e05e1a00008035230000a08070ab000714801e08034d3001140807808079b10093f0800c08003d7005988801211aa8c0060080032b0196448006080269f03f9a8805a,
  0x9ddf500066516d04001e080079d045f28802e12e22c00a40f40540094084a38900030c803226b858032e080686b0060fc8006079770001e08008210de33c80262604c8009c0800b993b2e10801231390c001c080e6e30068c480620979700070080021d0b8a108032020bfc00768d52e00072145764001a0801ef7001438817408004ff0141e082640bf618025e0801b25000b748004081b947000d74800610fff8002a0800cfb031434800c080eadf000234800c080473902e62c80325642e0003a0d689c0008444fbc001c04283400060801c990e2ae880860800a498a80bc805a222de800d639645c00ba08172d50001c8807808009f71d3748801a0801073072b74802808008272e545c802443bcb4004809b904002017ff2400820800b151ce1f88090087018009c0802bf308b3b0812027ef1000c6081021700495c80ea,
  0x8000890729cc8026508cf0003c091c1250000288016080033b080051b00bebd0024d85184002403a53c005406900c00fc08002690341348158094fc0500001c81d208012bf002e688002083067100012480062986880084383510004008007c90c2af08038b315000070080031d045ea0808019ece00048086a7d50000b080240471680064087b80f0001808188084dd61000370807c01a118002628489c00240800dc900d02480460804639002d48805a080312d00072c805a08276e3000090803608a3c9d00002485106acbe4002c0805d47000784800a0518b80026080075700c6d480a21630e8005808003b3038b08803c0800a8119f14080660800a7f01410c810a080018505eb20801608022390669cc804a08001b11b2320801008002870acf80803608015bb00bf1c8008bf5864001c08278590000b480320285c800641f0860003c16a9b8003e0818daf0002248012086aa03000028803c,
  0x164240002e074e8c005c080a8fd0003f48010082af95000b4c807208010f30bbe4880ce080276b034cdc8070080107300731483de08003f131ba50805a0801a5102b23c80f208000e3080067900f8a9002a10fabc001c080028310f7c4803834cfe40028080694300039c800e08017271201f080a0088b73f00009080320d105c002808004cf06a0ec801a869738000408038e1029ac08014a60c58002e16a82c002ccf206c000c0a7fd400ae1da31001b00800191009290826e02d7a4003c08003010800481009ad50020080008b0ddb24818608024dd004eb0814a02ca2c015a9638b8000c314670001a080035905911c81b012256400042873f400120801d87033690807ead5d94006808dfc400ba085a47f000070800a243d2c000602565000248e762800182bb528001a0800b5d004de48046081e9170017e8800e6dabe4004e080f72d0004008442,
  0x8027d100bab8849004ab3800067f593c003608000710706e0805008023c9002d40804c1e3eb800080802231037558801208002ef0143fc800a08002a5346b6080202f5a20001c08001df008e0880c608045110087fc800c080060d00263480180872af900006c8140647644000a08003292968808050613760018c0802267000938807604182c008c27a0b400040560640012719b98009620000057cf1c4805c04a054003a080094d02db40808664abdc00d60800265008cb881a6043abc0046048d5002000827feb0000d0813219d21c0010080059508df84800608000ef0100e0803c08006d300dae8800c0800335175fb0805614f0a400905cc3540028086b2cd00015c809c02bb0c01500801709025764801a07b278004e0abcdc005a080ec5d0000f8809608004d50081d4808e080064d17ee9081b2080179b0b440c801208004ff00e1b8804e080010f06c0ac8036,
  0x6b373c009c0d0ee400a80800d79008cf4802a0800335080055100a1b900300803029002268801e080293f008874800c08020ed15a28480320808c7b000370801c33f8580018086ab070000a880260802c6907abfc80120302a8000a0801c33000bc4804811001c003c50c9f40018082ee8500033c81280996ec000a032e3800123642840150080260f0126fc81fa0802921000eb083520800f67096dd480142934d4006c080163d097d54808808036bb00762c80141c16bc002e08002d78f0fe880300312a8000c0818827000780802008006d30119c0803c85e668001608000490f2c34801402cc74001c080383500662480623ec7680028080042509d1e8802a0800fd101479c810418ddfc000a036a98006e17c6bc02c2a387380020080115900c3c88046080531d000834801e100001d2728b0808c0800295085048804e0804751002edc804c0800dd30014c4808c084ffaf00013c80ba,
  0x2992800fc08878f50001208026080023b009ac4801c0800ef91aa80480c208490fd0000f8802e0801db717e824802003569c07d20803a130006788008af8458000adb8c4c008008028d500e00c8060080024100772c809a09774000140800a57352e98803408009430208508002089c3c00300aaec40028080a7b900021c802a27dfc800b00800cb9067d7880a20800d1f0041b4800a2b881000440844ae90002688006468a540012086148d0002488012080191500580c8058081b67d0004bc80186d2b64011a8f460001322692ec0036080042d0800757003b71003808001df187cc0801e030fac0012080ac4f0009208072070e7400600815adf00069481c2800c08046e202504004e080146f338240800437b0a8005008040a300fae880608e1188005808029a1006f48800e57a39400de03ef9000042b4928007208001610ab80480244cd0dc009c,
  0x80427d00525c80d808008c3804e94828a361798010c0800199199e90863c2da3380036081077d00090c80140a5a9400840801ae302e6cc801008040a903933c800820794c000a04e798001a080103d0016dc803004de2400162436d8001808203650001388020080cb090001188004080286100cb40800808005990335508024048c08003402c100006e08004ff6ef30c808208000c708002cf035161002a08001eb08003d10212f503d4c94234000616e6c800720800f6b021db4801208000670464b080040dcdb800680dc3b800f4370a10010a08002390fb29c844e9b8020002a02451c00020803eb9001fe8804650a5ac001a04841800346fc960002a080122b141c6c800808094a5006f5c80160801d7100a77080800212b000303011500054260df8002e08001df0170ac80260805e85016ca0802e08019fd01332c801e0801613000ee880140279a000c4,
  0x22a4c02c6080293f013da88148081fc330001988216080013704479c835a08006a30a9218802a0812d550001d4801405c764001e3bb94000127321ac004e080062b002c0080160bf96400540800eb11d2134800e080e18300385080100800e216fce70800608000b39aa6dc80360294a8006c21ebe0001408008830025b880302081680120080006b311a98804c08039cd012240808c0b507a300000882b0080374f00673880120804369012ad4803c4b1a7c000e080174100c1d080100805d79001ef080500800097121330828208065f300589482943eceb400e40800821ab8a74804001e78c00f60a7a3000b4973f38000e080832d0012f4802e9988b000320806a690002bc800406ca440038038edc000a080156b08412080440800241007168802a047194008a08003a1006b508004080010f0dc4b880140800ef9007900800a0801acf00a82480325249980010030ac8001e,
  0x1757840012061dc8003c0800eed04e8e080a20723d400300804d9b02b3048018080100302dff4800a08b7e4d00001880c6080045d023c4c801aa04d3800c002f3780030080325902912881bc25496002821c2a0c03d80806f4d0008148066b9ef600096084f9400b408073c10002bc803a0800c8303a51880d20525cc000e01e698003a080005311934c805a081598f0002d0801408003fb13d3c8807c0df350001808a5fd3000060801408005bf01b09880048af33000ba088d803000024802044654c001c30aa9400020800cf1023c80800a045bdc003c08004cd0c26dc805008002b34e5fd480a20802807004c108016080359903b9dc800e276968004c0816eaf000cf0804e08001e708004a301ee7d00600a1f98900000c800c273e04001218793800181c53d8002a08005ad4b513c803c080240b007dac8042081387d000438808408d99bb000030803c04a3880012,
  0x36eab8001c0800623009510804401dae800065aa0040042080006108001194456d900a8080b381008ff88082080478700066c803205bc40007e0aab6c00881546a4013e031cf8017408002ef088950800206dbbc00ac6e6a6c00741123e400220801da504b0a8802c4fe7d000340801051047928804a080101f50e654801e080085d049e2880120a968400460801a870b1b2880ba080849100900c805423ac0c00120800ef90052f880da24c98c00240325f403d03ddd6c002002c32c0528080564b013a0c80100801115000e94800e01be600076a72ac4003002520c002a0801aab02e2c080081ba7f0001008014a1003690803c551fe80030080031d025368800208009e304c69c800601b6e800040800e090a72e080960802c170020c480081f07e400100c6cfc004a0fe21000120805da9010c84801c51d284002c,
  0x80078d046ab0802a08009c70031e4801208003f10543c880100803701016818802a07d064003223f00000960ab1e4003607199800460a6ca4006c0800c61001344809e080136906dda8800c08616af000170804ca48ed800722b224c000c03699c0092081fdd50000c8805806df68005608001a306fc148130050364005c26d9dc000c8a1f6c02c40800d030044fc8172021c0001d00832600060080061f0091a0803a37f854001865eca4001a01a908008408006410fdac0815608054d1027c64805803636c00f208002b307fb80804c0801ad708b8d880240805179000ea080600816c030001e0802a0800de5009714808c0801b2f03f02c80289ee26c00422eeae00074ac3af800420807ba100026c800c0807a69000344804c081d8f90000e4803608000ad02c02880fc08001a504cf20801e080193300447c852e080029300d36880140357a0000c,
  0x800c910019f8800e1797d4003402943c000e086c5db0000b880760368ac001a080019900ebb8800a0804859002064803e08001e702c4e88022078a2c0038096e75d00001480f0082e895000064831ebc3be80078081c1750002d8802a0850fc00228ae7c000185d3510006e080316d000d3c807e08015f7004be8800a04440c00243ac10400800800d8d1745cc80240800eb900c5a4804c02eeb4003008020a10104c4801e08001e7028da0803818c83000180801c1901624080100804445000ba0801e08012790445a4803002a414001a08148d3000a7080365be854002a0800943685df0802e080017b2717948036025f380030029aa8013e0806989017fac861a0801169001228806c0687e0003a0809bcf008ff480fc080011520f2ec8162080040f00507080a4074dc80028080067900b77880380806401000958800408075e5001ce0803c078be8000c08036110017708020,
  0x80a05700057c80381dc09c00060800bcb002d38802e080325900675c8020080463d02728480c099b974000a08006bb0935b8800657fabc015c080003508003c70f9a450002088360003606e09c005408091130012ec830c8c647c03d801c2bc00d8081172f00416c809a0204600014022c28002e08001d301806c802c215c2c0052080089b00a920806008000ad08001b702ec21000c04cc680012080081500558c80440a431400480c8744001c575f640020085cda70001f4800484de3c00ba0878e8000c080014b0960c08084019f980096080028303b154801a0805e730219f8801c061fe0002a080036d00a10480140800aab0014b4803a2abb50007e08231c500048c83aa08034bb006a60853e080155f21786c80560fe0d8003408028030006f080ce082d56b0000ac805a080759100128080062d401c001e0805d6500f268801c0800647d2c600800608026ad0051fc8006,
  0x81116d0001dc80060a1cdb500001080a2bc3f2c00a80800c2530358c822208c6ca3000038801c02a2a00038230150003601c5f4004c12fd740098080183502498c81f20801237397d98820a0800ffb009cf481f6080dfb5000138801e0326dc000c1e552c0014080589700d01c80280800bc30121a4804a0803e8702a908803404155000180801acf0087608090046f80009008078dd0049e080440802ff9028bb880160579b4004805e1c4002608036e30015b080ba062b0c00a604d8b0000808000ef01de00800c0990f800ae36030400221acc880012081b0e30000b48098774b44000a080009d04a520806002d4e0004a080f2bd001664813e080a2bb00235084bc0836f25000178808825930800360b414400128e3668004e21eb8c001e080015b3dcce0809c0802f7500e95881e6080210d0006cc80360837141000270802c04ebf80022,
  0x83b93c004c3bd0cc009c08000e302259c800e46eff8005408034190026f0801e04ada4001001ec3c0018080060700617480980a68c400ee175668030e10951400540801d35007d6c81f208029ed008cb0801c02b81800180805e6901f8a8802c0800e71083ad0801808183b300020080305b5d60002a107fec02da080187d016428802605fd3400160800c83110be0806c42f4c800141401e0004008018ad087660803c08001bb244cc8801e61cd34005a080a7570007c8804403cc50002a08001cd028a848040080047f03b964809c0802c23012384818c080004344cdfcc30620d18000900815d5700012080144e368800c0995db80064080004939ce7080ae0800757043c1480060801565001608803202830c002204c920002c0807bfd0002688034080440b002b2080020803c4300057480480857e7100016c803614822000540807de9000aa8801e,
  0x800bfb0036cc80620442780004080029527da40805406568800320846ceb0000bc82688db0f4027e1de94803c60c25cc012c08219bb0012dc80280894a830000248002080433300073080821136f4001213d2f800960800cf1006864800c01b2c40014080065300fd0c8040080565f00e55c801a080079d003728803c0848c6d00005080160800e351bdb3c806208002cf01a68080780a59b000400810111003ff080120815e210001bc80020252f80022093edf700000c800608001d30a35188042080611300639c806668abb800263b1c1c006408000891221548090080890900096c802429b7c40080080154307a8c480c03343ac02322d5148018e1f1a1c003603f320000a2790b4002c08054f700311c80060828bcd000748801c5a4e3002f40800b7b0013f882280805f99000258802c0800abd03e66080127836340048d5e524000a08049450250c8804a,
  0x807e7900023481f2c9ae3000080800a970550a080640802a55009678802c01a3c000423d408c0022744108006e0804ea101801c804c22bd5c002c080020900a5c480060ddae0002833a3b000360800cb3032d6c8038085aeed0002bc8054080013d011a4c806c613d2c001e01f3e8003c31414000520853e4f00005480060abbd0000e0801e8f00667480300800fa700b3e48012165530000a080008b05be3c80fc034e6c003828fb4c004809de0400540490e40030080655301446485a008016d9018a3c81ec19334c01800801af306f29c8006081d945001708804c0801ec70dbf608012a648a400020800b2d003ae8800a08164c300012c802a0801cf31b0330803809576bb000020806a02751c00060802fab000b4080320801051046c1c802201cc38002438b170004e0800119080065500d1ad00069be6f800120807fcf001a348006083ecd70002288036,
  0x820b910006b0806a34d6f4005a08286b7000078802639104c002404ec44000a0798c0007e08021c705a744800c0819cc0024080026513ab5c80d40802d1d0031c4801802a1f40004080044302f99480062edb680030210798001a70ba2400180d8ac4000a080374505e620800c0804e7902a88880b434b060009c08000174a0538800e0802bf3000e54815015a6940048080094d0096a4867802d56c01f60800233018240802a073b24009c080d76b000174800c32e59c00023cb6c8002e080016708003a1016345001e0800ad902a90080060800bdd1f6104804e82a56800200800f250010e8802e05ce2c002a4d9ad800060803b5f02087480981b2eac000a1a326801040f2ad0000c0801e95018fe8800620c6fc000c03b89400725c1850004e08017f30395ec8178043cd4036608059bd006df881282dfd5800fa,
  0x4b0080070a8b2680054083008f00018080120800265016df48024080034703acbc800c0801181004164803e080015d0b908080c408005f30071b88036b89ac400440800b9b0189348022080a7ed000240806008000ad5dc00082480800d8105e4f0825c093ff0900001880de082a5bd0001a4800e0bbf6000600800e9b00f460801c080276b036f18800c12f930003e0712c4001c080006d080044f026e45043a0d386800460802a130005c48014060e540012088e415000050801216f12400360d7d400048959bd0004208016e501381c804008068ef00081c80120bfe98000c0800a850122d0806008000d3033090802a128a0c00a8082398f00038480da080135d0081e8800ac04854003e080534b003688801208027e300ae2c802e080b5af00073880a419090000160dd004017c08001eb0ad5848004032e44073e080017f06e7d880180821e2f0005888038081545d003398800c083d73b0000a08018,
  0x33230000412e1a8007808008590042488524080353b0011f0800603535400dc080041b00aadc8032081c91f000208801e0809df10012d48046080138b0d6b00802a0da9ac0006080047f01746080142212e8002a080096b01b134800a08031730386d08032080046900de94801801b5cc00e40800eed007fdc8058203fdc001408071870007e4805a08009ad00309880580c5e38008c0fa2e0007cce8398003e1a59e4005a08002e701d4f88328cffca8003c0800c415b935080082310e0005808010c107c9b080502842d000d230b2c4048a08002870fc8288020449ac800529a892400440a5d04002a0819d210004a88010082a18b0000788012079e24007e038418001e5c52b40042080014b08002770b23690014c0067000160800095035b5c803c08049e102fa24800c1e05940056080614b0072388216080bfe10056b4806c08018370026ec807e,
  0x3c32340038080187f0032748022082d7750000608024d5c1c8002a0695640096c8476800140805afd000550803c06c72800160819727000414809e080013308001510a3ed1005808001df045de08002080359b00058c802806f234000211cbb8009408003b902b7a080ae08022b703ac5c81aa06153000080808a4f00ade0805472a598009406897000c8080025700898082941f8218042405dcf0002621aa9c000408018ad0bf8a4803c080120d04c3d480202cf0bc00120869a510000e0801c0806db7001068802a08001996435cc800235641000a626f55c002a08001cd01d730801a080014b020cbc80240892dc0006080467f001a688040023088001408218a70000808072080854f001f9c8010bbd54400263df2b00226362b740128080062f01c54c800a373f80003e0812a5b0025948054a50094000a11182800420800ffd01d13c804a,
  0x8004bd044d6880480be198004808c180500005880060815767002fbc805402756c01000802a6500468c802008001df080046901c33500161c6e180074343730030c2d665805f40801f4b001b5080040ca2a8005002e6d8002e02148c001808001b1080045d00af2d00900832b6700059480060800977002730800e4c9dec002e08005b3773088800e0bf74c003a2feab800480800b57052cf8801a080127300a4cc801008cc54b00005480420806dcf0005a0801208016c300207c801e08035e7002340806e2c489c0022080094d147ea0803c080e2f3001488800608012290af65c804a06f2d800661dd574004013cb54003e097cc0000a4a9bec008a18cac8004808008510064c8805a5a7a94004e01a8c8003608060ad01274480320800e35002ba881720800515006684846a2d2b9000a0694350001408048f700a628805808003c700d2788012080947b0003248090,
  0x8246a70005e885460800cb3044364803c02033400b00824ec50000948096038188002a83359c00900804c99001e44801011484c004e08007450667f88048151698003c5304300008025ae0002a08035400462e248000140800fb305480880180801af30f42e880940811d3100060080800801b7301bd00803ca53d18004608005570050dc814442be14000812fb4400243a876c00420814d790004b882b0856818005008013df01a438804c139e00002a0804d5900a014803e06c4900024080074b00b458800cae2950008a0805bf100095c85865c9490001a0804fa90008a4805e0803c0d00c9c080484471b0001a0819061000c1c80180801c8d025874800a2d4518006008007370144d8803c08000530b0b80804866e010001a080037700434c801056979c004a11153800c40790800018080100f3fb49080200785f0003c,
  0x801ca5085d70801e1abc8c003231e950003c080c36500152880120802897045db48010080768b00fffc801e08000e9130968802a080366d01287c8062031760000c08355990001b880189b6e8800120806da500187c801c0800515007b8480b60b0f5000160805cd7001f148026080060d1994a880587ae338003c0803e87000690812205e8bc0018080233501daa48030a6c2ac001e08001f7110660801008002c500e7c0800e10000970af4848012080031d6de200803008012df1a336080400800293036ea0808a5d74c4029c080121d1db9fc81e621627800eac30b140024080538300556c80428b364800c64ab9dc001021cc540044080c37f002b1c808e08024f5002d4880120872e510001d4800cc403bc00320804b650005a8800a080809500165c80060803c4f0006188086b43554002ed8e370001e080606b000654808601aed8000a0812e77000f0c806008001c1080062b00f47501ce,
  0x8001991bc80080ac0654d80036070e0c003208131530004b8809a08008830931bc8348080007f208e6c826a080020b06f54080a217fde400082c21e40084327244003014e40c001608041f9001ea8801a0586dc002a08001150264d080220b5404001e0808a8500f750806208011e711de3c820e025830001808a75510000c0800208098a7000db4806c2bff1c0012235b40004e080035f00920c803c0a72b4002a0358b8002810fba80080082a48001008002e702392880325131cc00362b1618000a08055b701017c803e08000953a4828804e080042707d49480360e7200000c1e6a4800400816a770016388018080258d0013988164059b9000161f827c006e17720800460c79d40266080059f05545080103b41b0006e080095f27a9848052084a6ad0003f0869611e074006e1a7bf80010485088003c,
  0x802bcd01907883341e03c000629c9d24001008004270b694c808a082f08001e87252c00382def3c000408004eb005bd4802a0800c73009e40806204907c00101a6ff4005a0800269092e3880682c64e8006c0800a6f039f8082a0080478900754082d608007c3001fc48010034b9c004208007cd0979508068062360002e080022d00dee4806c210c24006e049cd00138030520000c5c1bc8002e43878c00a20800a3d0016f88054073d40000616cd1c00541f3b54000808337eb00032c803422620c000808159cb0001c48016080156700a4e880080810b2f002a28801608000c7442df481021321c800260208b4004e080194906721080160804eb500c86480300518ac00068e9c38000e03a1d40046081731b000ed080205a1450011208020770038c480f0330c24009045519c0036048a200050,
  0x81f3fd0001d4817608f29000a2a0684c006408006830052bc80321826800030329620002808000ad2240d08072080094f1b288c80960692400012080594d0006cc822e080134f01014080ce080491900a5f4801c01ed140014080a3e700e3ec80340bee54001a08012730d0408803a45e8d4002c080016100fb748142080763f00280880440a5d3000100a00b0001405b9b800ae11d72400d00801f51017b748032,
]

theorem S0 : RSFrame.seg 52065149000000 52065149998450 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400504110110044140045010455540104505114105104155055111515045541415145551504555115544115545154154145514555555455155555145554155545115554555455515545555115555105555555555115515515544554555555515555155155555515554555555555555454555515555555545555554515545555554555515555555515155554555554555555515115555555145545555555551515555555554555555545555555514555555555155555555515555555555555555515555555555555555555555155555555555555555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065148991808 0x0 D0 7620 = true := by decide +kernel

theorem F : RSFrame.finOK 52065149000000 52065150000000 52065149998450 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400504110110044140045010455540104505114105104155055111515045541415145551504555115544115545154154145514555555455155555145554155545115554555455515545555115555105555555555115515515544554555555515555155155555515554555555555555454555515555555545555554515545555554555515555555515155554555554555555515115555555145545555555551515555555554555555545555555514555555555155555555515555555555555555515555555555555555555555155555555555555555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065149 * 1000000 ≤ n → n < 52065150 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065149000000 52065148991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065149 <= b) (hhi : b < 52065150) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065149 52065150 RSData.cov b hb hlo hhi
