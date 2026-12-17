-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065409
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:20.730626+00:00
-- url     : https://prove2.me/submissions/c50b2bb0-4293-4764-92b2-e304ca156113

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065409. Every even n in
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
  0x98cf1c007a72dfb800460a8b36100000c809018bae400180285fc003208084a90002d8800c0593600004080be21006be8800c08023c90362408062080de3d0002148004080031d013eb4801e410358000807bef800220b24ac007808000490334a4805408005bf321b64806e20b6f0011e66f57c00bc08083650007b481a408037c90006dc8304026c3403920862a8000a0800a8101794c801e080115901b5b8801a0a771c0022080015b0220808032a64e6c001e01a4e000224ef1d400620800ac103ee1880043fa050000608011270048e4800e0804ea10007b8804e0805f9900211c800a01efd8004e080040908006fb00506500306fce64003e08356b9000280800ca5704800300c9a18003a0800209b961fc80321fff70000408075d1000e5880800800d13003bd8809408001d3026a0080540883f800080a0e8800760800c91001df495f2,
  0x93d2c01ee249bd8004c08006fb121260800208020fb0013c4807809b21c002208000673344b8801a08000f1047284807008009a308c004807a0807b1700256080e41fdc08002887277800440802fcf0017c080160586a4001a0d29e00084ad9ff8000a07263c00a208004c119f680807a08074e7004a2c80cc03aa3c02204380e400c064ded404e2080931900c1f0801212e674001601eae00018080071f01d2508056080116902677c801008002830800359017e45003c083db3b0000b4800e524bf000060754f400342e7bd400bc080110501e794801e164c480028080260f000e88803e07b004004c080052705b6148002080009505aa0080160800c0749959c8024125334000c0d14fc015808859c9000124809006b5dc01380802f750ab7ac804802fd44003a0800bdd08c550808c0800f1701c4f880460b1a4403201760ec0250,
  0x862a53000048806008005d10dcf68800e045eec029208025cf03e9b880140800565014aa0806408002cf080062300b1a90012080653900081c801e0800b1b0639d88032055e2c001e661e980276080017b0674fc8204080155f001dfc800408cf1c000208000958d2e58805e087c561000054800608002e30818d0805a08006f1034f44808c08001f7080059f01050500820d23c0003608077cf004dc48060088ff0b00003c803605215800720822081000e6480145fad6c000a19f9c8000c089a30003201f504008a0653c8004c96cd2000140800611b5f40881ea03d7f4000806b83400b2080044f06315080c20808eff0004e4807c080069d0355bc8192080eaeb0022b0809801b3e003f408000a708004c70377e90012092d6c006008014cb002a24800c08000bf08003550204cd009e100003b9a5d00800c277c480004080006b033960800808003770ba2f080100f1470002c0808423002ed8808a91ec2c0058,
  0x803367025fb080020800a636eadfc800a08216c100016880720800581002eec8072038190009809dc60001c080025f1de5d88066080003d08000ad1005cd01b80b5b4400840800b1b3812d4806608023b108f848800408054df000990802a1315140008024e7400a608003fd0058e0800e211bec00040800821106974800c0800abd8995d480300807b010029648030077d6c00a208001d3043b60802a0880ad10001748080314a4c006a211ba800b008000c7080033b04aa9900ee193d1c006c0802c81004074801208003012cc4c0816e0814c5f00032482480805cbd000d9480521c5cf0003c0800a57011d7880b61fadd4003a08017e905c238804e08022a3000684804a031a48008408d8e45000020800450be1800a40804bcb0003d0805202c49c00ec081452b0008d48234050bfc00781452dc013e304e8000161a70240044291064001c08007e100279c800c080545f0008dc805a,
  0x1f52400d20a416001a601ea9c00ea08094690002c0813008006d90055e080920803af301174481560809b9f000370800408044a50005e880120800133c0e1cc806e021c0802c402b480014408147070002c8802e0801da50007bc806c1e7e3c0060047f1c004a6679d0005e03a71c0006252dc800180800e3b000fa880e40801fff001950809619977c00e408902cf00006c800208001670c19a880401d269800320805abb01435480580801159003bac80c801ffc400580800e2f036eac80c60aa4a800320e0e1c00e211e29000320800455038d64801008001e700e13c8044080013d19a42c821c13ace400a001fe540020080033d00e984803c08032b70049348070080283107113c8026590218003408002811372e080e6081389500031c80be0806fd70041b881dc16fa2001440800dbd0488488198080fc41000c0880040800c4100396080060a0bcc0012,
  0x5cbc34009c2c3e64005a0819a4d0010c0801805fe90004c080384b044cb8804e0800647002ed480320d5608002a0800d4f07a96c8064024b7c02b235341800ae0801bbf0b01cc82c002b604000c08033cb00644c806c02dfac0012080006d03d9788022080027700a68c800808011271236c4802e08070c30174788068080eac500684880120e67940034080013d00e874805a08e0c8001a080c6dd00032c809a08051470046e080d20803ebf00116480924c4828021c081014b000ee0808e080454100099c802c080b0e10082fc80060434e0006608024d90dab3c820ab33b0000b808010fd00d9508042c8b29c009608cf40d000060800608042b5000c6c801e0803bb702a64880684818f8029e019c5c00c60804f2d00de0080b008002dd02546080aeb0ab2400120204e0000c080017503bde8803a0800d870021fc8018080014b02cacc801e02f3580006082968700021c800c,
  0x37105800181541580026ab42bc0058080010f010254802c0d47dc0256080099b2e7688820a04ff2c01aa082e9430000608078080002f080032b10d431004208378fd00005480060800011080003d28d8e1002008013eb0084e080660983e1100001c80460800b9b9558788108080006708000bf0427f9026c03d7e00028080015b980f70805608220af000b1480180846e2b000074800cc602b40090029f3c00420804cf10029688022072e1c006008012b521ebd480200800d8105d88c802a08110e10001a0826801c89000620808ed30002fc805e0c5c700012080159b002364808acf15a800980814f3900192880843a0960003408015670284b881202b8b8804e8080137b09e84880181761b80028080199323bcc8802a080050b067a048026092c08001608005bf06933c803002550c00200e2c4c00280800071080032b05735500329f2ff800d833cc28014e063b7c002c08004fd89ce64803c,
  0x1978a8003a080675b00732c844401b75c005a08001fd49b648804208002dd622dac802a080080f00621080a20a68d0900000c800e08036af0007f0802a04ab640016a709d0003e9b98ac006a08000d3050a0080500e8b200054080181d0023a88012cce7d4005a0552a000ba55126c00481103b40046034ad00054081bd0d00046880420800cb5010d4c8062091120017801b0f0000e08868d9000074803415606c0012080023b10570880384509b8015008021970011088324900850003a2c589c00420801dd701c0388068c49d1800e8081b9910001f880380800191b4935881c00401b8000c03bd300014080e639000488801c01fd7000b608027b90a805c80ca0800655112cb0809206af3c004206780801000801f490689e880268103f400ca08001b1080038b0336a900e0040e8800360801e7101243c80360800a1323ce10804c,
  0x8047c302724c80d80859d110001bc800c1909ec001e03bc40001e08003c70b4a14800801b574008e08004490ccdf8809e08009e300e9ec800a0800f59004398800c3b5650001408cfd970000288078080229107b18880660d1a7c002e082b81f000090800c0c28f8003001a418005408593c50000908066035cac001a0800293016670801c051a380036081e455000aa480260801ff3075ee08102080bcab0018048010080052700ba0c808a0805b8701d778805c0a2abb1000010802218d8cc0006bcbfe000300802e93014b80809e08000890800115026b9d000a080003b08004690d593100a2027c9c00ce0805387000cb080a008001af41b2f0803c090d2c90000188002033914004601bbe8000e642be400060800a9f0d41208076383e8c005c08007379c368c804e0a4de0000c080035b6cda18803a08002390b1dec803608155150033488030640fc800360806c91014a6c807408000df258f8c819e,
  0x8000710276908068022340014aa6941402e001a184001ad1111801560800eb1001094823208007db024d08803c0800fbb1a7f308008080010101576080b21205ac0030080060704ea74805608112610051d080060c614c000a08001cd00c03080260800fe900eaac807e0800d69013c78803c080079f034ab0803c03440800ba03cb2c00540802c090159ec80220800599002988804a5c42a4001c3c71ac004e0218d000360a33e6f00000c8012080009d273a80c00203647c002437f24c00060811ec9001528800ad1940c000e08001f30cb2d880481f4078003c080521b02d55080f401c128011c080002b10caf0807c5bdb680012071fac006809bfe4005422d98405a6498a100076026c94007e3dfcf8000c05cdf00054080184d00b02880320c7db47000004805808136330024fc803208029bf002ef0803a0800eef00486c800c,
  0x80002918d760803095be40012499aea800480803b890196f8806e08052430009ac8042047d9800600800d2d05c85880a6080006d03a14c802608002a10453b080646c7d28000211cd4400f00801b4100634c80340805aa300059480140848ce500025480661724780018117ae8018c09a199d00002081360800a210046a48074080041902059480665f8e40002808004bd01251080980801b2f000ac0814e0801dc5000ccc83da080144d003e5080180800cb30c70408052080694f001554800c08183cd00183c803e1b8228001808b77a9000038803408007d3503bb0802a96e1240066080002f0800035515971006c2be0d800b6088d36700002c80420814ad90016588046083b1ad00003c81200895daf000054803617631000060803daf0042848048080174102f814800802ff0c012608002930062a8805292b35c000e0800a57042c888016080018508005b300d85500320801ce10167d88036080085d029a74802e93d8c00018,
  0x800293054fc48004064d6400183f360c002c08913f3000034805a5c2ac0003a080108500254480663d38000012080ff9d0001a480300a7fdc007a0800c7305e35880fa08017230eab64826616f9780204c515c000ea8420840024080002f080015da12d2d01ce25f6d80084080021d04990080460d6854003836df1c004608011d102b368800804dab80052109b54002a7b8f10005a0805bf101e11481100805f3b016f7c8006026930001c08122d50020e8801808002ef173f5880244bebe0004208004554eb9f4802404860c0054080539501263c8038081177100161c8126088af0001c020118026a080050b0e192480aa08000970617b0800c091678004c080022d09afe0827c08023ad000b5881fe08045af03c4d48036080006b043ec0801a8dfefc00240802a8b000d84800c08d933900002c80340800b1b3869c4806208002330065808012080326b001ff4801e,
  0x80118d056e2c8152033a900174080035f1595688258bc6ff8001c080141b0012c0803609e687100000c8032080013900ea50806c0806ebf00096882ceac95540050080035b21a174813608457910002d080081b772000469181d4001e080d4ab003b58801e08035dd048dd48006082932100009080140800071095018801c0800aab005790800c080325d01d748805608000b50ca86480306c70f40048303e3c002808007eb0d4a6c80de04491000c8bfb82000760804135005244802cd363cc001008000e901aff4802a01b3d800740818ae1000100836a23befc00bc08012230021d480348f93940042055b48000e0669ac006a086b98003202396c00ac08086c5010c5c802008a65910000ac811467b554014e03dcf8002a08005ab42191480181b9894000608000f125c66880b066d20800b8083389900076880060800d8500f30c8008035e0c000c,
  0x499d00058080015d7cbe4080740801105001618804237a30c002a08004a90c4580801c08010fd4986a880905500980012625a7c00b60806409013b98804e0800b99004784800c0835c83000584802408000652bf21480480810777003554804608007ed01a280805c080008b08cf18801e02900c004008003772c508c80020e4458000408003a100db0080500800e4b416da08058046b3000b43079080050080063d035768800a08000531939148096b4ca98023008027c50007b8804804c228034e01d72c024c0800b3f00f574801608ce2210000788080310258000a08b4a5b000024802a080009702dc30802a08023ef02c16c80260800745d9dc308016080008b02931c80bc0800347008c3c803608000c7013000800408b008002a0800859007b0c805001f9b4003a080006b084630800208017e900350c800408032ad003d7480420800293a68600800c080244300af9880024e55cc000408005150e8ee48054,
  0x80151f0021fc808a0800c89159648804aa7230c00160801b3b0b82d88038080cd81000488800c080393d004400800608095bd00031c800487903c00242c913c006807807c003c2e5de4006c0829543000ba480d60802d4d0010c880060847f5f0000b4800e080055d004570803a0800f47604b6c800c06629402b803546c01880807a05013c84829e0809bcf00ca6880c008001af06c4c8812c99375000140fc538001c0d4790000c7a38c8000e8dd55c00dc0557dc003237cbe000280800df304ce30808c08000b3029eb880963aef14000cb4d19c000c0800d1f3705d4803c100002b177494800a0800c2f1d72d08026034bac008202bd40008613c5ac001819e244014e8800c801b0ce85180594088ac2f000060801e7687140020080701f000c7c80180ac8940046a66c08002a028974000c08010c93b5cec8026,
  0x1e3d8c000208012c11e7478802e25506c000e0801a9300a390805a08208400729e62e800a20ace7c005e28d5c80168084a0b7000288827c044430012c08000bf04f8a883180bb9380002080008b08000c135fdad00180c43cc0028be4094000208005170d1b00804835c0300060c7de30000a08075f5005f1c82a808107530001e480060802be705eac08012194d8c0024080087100c9348022080bed9001fb080c87cd600006aab8364003e0801a7b003a70801808012d1001780801039b160000e08054fd003c1c808808040a902745c804a14db20006008caa0004e1fe0f4002a08005d1017e308004080006b08002f505aaf900120802b3f052734802a0800371026730807e08017771066d481e8087954300011c86060801a23002eb8803a08019b500465c80360802b7b030bb880300800a850ba97880180839ea100022880240800a670c8fa080b652fb9400a808060e90002bc8064,
  0x1a25a000d608008c300525c81da08001fd0bfe80825e0801253007c4483060802a6d00eb088014080052704d090800c0809fc100d798803c08000d3028400804c0b50680008d3ded8000c08006a14220c08064076548003c0800043080023334da01000206091c006003ec5400062d1490000408005110a35d880680801223003d28807e03ee84005a141cf8007802876800225efbe4001a0803707003740803c080c0050080d880a608e969900002480f608001370bfe508026080253d04483c808e3c2f5802c40310200074092c78007e08002d702623c81b00496cc010208004e101af18801854fef8005e040a6400ec09acfc00102ad62c005c0800c0b15a754818410e4ec006e14dcc800041b20d0001801f5600006080ad530004a4801275d8900002029444001e634f90007c080394103d96880de323e440048,
  0x428d10004c08173e30001c88098080610f00af2880941af940014a1c18740474080534b00050483e4080c4a5000f5480140802d7100c10480300cc46400460800a8b01258880560800773031d1480040800ddb007cd4801e47ce98001a3466ac0006081205b0004a8801e08006f702a07c8006080a475001090804831c9600016080015d03ea9c803014bd94000808038e302a5e4802a094791100001080060226cc00368f6108002e082c740054146184001a08003fb00be40804812abb0000c0801de1190958801e02e6fc00066bb0f0000c086116900002880340805a9d001b9080a8d20000003e08000a301fdbc80420801ebb0d2d00802a0800de704b514801808161a10030dc803a0806b5700ece880380801b4f1f18888036080bedb004a5c801e080010d0449b0808e0806c97005004801a080030100b360803c0801f67004bc8800c936bf000c613e0d4005e01ecd801f4,
  0x574428029c7305d000d608019cf00117c822408043ed00251c80760e6670000e08000a708000bf019c3500340804a5d00138c80080803cdd006484801c952cd4003e0805341000838804c037fb0002047d0b0014e788154002c7df1dc00b4021a0401bc08021b50877348118080082708008bf00264d02a801aa14004601c9b000380800a990f5a20805a581b04000605fae0001c09f798003208004b100ecec80102bf92c000608117ef0002e88036082b6df000abc804808000ef015e64814001c37c02da0805cc3008ef8800c0803c5b001bf0805c08114bb001b8880300800ec30038088016080349100351c8006443b80000e0c493400cc02e6b400700800bf505ad5c8012036828001a27a324002402155c00040828e43000bc4802c09855400cc45b3a4000a08002d702c040802a03d35c003608007d301ae80801a4c658c004e,
  0x80371b00b2c08030080be930007a08040081b4f700066080380803a03002b30800c0a0898001808006a3004018803a04e54c002a0b1d20005041b9c0002208003ad016764800208000b301ba58801608015b5082e6c80f20725f800ea082b7ad000bec8268080191509ae5480680dadac00225f8b3000327a6914005221f6780044086ee990001a0807008058730200408044086848026a080501b00b2fc81f8080010108001a300dc25000a086f8210001208008081ed130001d080ee0802d9d0517d4803013e33c001e0854b3b0001f88036084eabd0001d4801401e404008e0800859001b48806008101810054d880aa256cdc0126a1207800be02d81c002c0802da901c114800a080570501ae208084080074523c14880320801c810012ac801e81d19800ca0ebd94004238c0a000380800a9f004430800a08009050242f48012080022304d1d880263e015c0078047e3c000a,
  0x801945001ab0808e0231cc0134028d8c0096080337301c760800c289768000408000710621c08026081b905000bd480a0089185b0000e48050080413f00154c85520800eb106d9d080e226dc8400a2080010f0278888006081271500054c801408029e30093ac800a24f8a000681a19d0006a08004cf4e231c800c08003d10085d4808a01b87000360803b8100381c805a358cb000502cbf9001ec080630d003208801808000bf81ad4880284dc118002a0802cb3000ce4802a080033d0066f080120512ac006e1751b0002a08000a78c0f6c800a0805761000828800808b403b000028805246f584004818d77c00b026b3e400fc448b2c01cc0971ac017c81bad400c6080115902c6f082da081f59d0012fc81082b2504001e0807b2b0070b08042080048b02862c8036080260f045780807408017f500d31880220800fd900384c8006080091d001e7880ae080175d21c4d48056,
  0x800b2d02dda4818c0276fc033e080129702024080240800b152370c880300800edb014648801c1ba620003e08004631a815c804e08e058018a0801d87004a1c8006080035f12d158804451dae0004630e52c0086b99d9800c60800e9555a8ac801602fd300098080392f0027a0804601c074004e0b341800ba08002331e4dc4819a080006102d170801843b920009696e9b400060801e130065f880161f5c0c00180800e27003f6c802403e88c0002080062f002fc0800c0bb88801b4080064103a5c08306082481b00006c82d6080f223000348806c03ecd0003e02d104009a17a780003c049b7800148fe6a00010080012509204080a801dc7000980821d9700014080540801421004b38803c1dcf200064080114702abb8803608ed94002c08003b901351c800a080184d125580801a0801a170008b4800c08009d90089bc8004080017502f844800e,
  0xbf47d400060801f39052b9080840856cbf0000788072092d6e100000c803014fd5400a8084f82300012c801e08178c30005288002080f8a100016c802a080008b08000bf060da1005eb71a640018080cb3b00149480380802911009c1c804604e3a800743c65f0005e14514c0050081539b002b3c80666952580316080130d00f294800e08265c70001a080360e1b8c063c0807eeb00d10c805808024d700545480060800de508a90080b0084800b0000e080040802e5b01408880720ff6b4000802768c0004080c2d500081c80246e6874001208818750000308002081de9f0001048064bea85c0008080025752206480340808c81003f0c804e08029ab0941d080780801ad5001020800e06c71c0066080388f016d0880180807e9d000ba8825c08000ef08003d7029191009e08001cd08009710085ad014e08fb249000018801a080a5c5007f6c8004080860900110480560801105003890800a080394d0003fc801e0800c7313f380802c097e98012a,
  0x80040f0047b8800e5a560c00600802149009344800c3a8f8c005208010930059408060080008303a200808a0a607400426e9418001a156c74001c1b80f400788d189c00380803f8b00064c80065a37f001720806ac900c3b4832408032cf00390c802c32356400063fb30000dc041268012008aa92d0000a8827c067d7000682b4cc0001e08012df13313c800a080577700cab0805008012b5006d7080300800557005870801c21a2d8000e73ffac0024b223c4003c0d290400040885b400c60800dd50083b880f0080094d002328800e0af81400409293040002080151f056108802a08009e30ef404806c080234500247c8126080059504d7d0847e0806109018b0480bc0c68229000004822e052a80002808010251c6dd08054027558006212250c001e0bf7c800280809a6100fb5880062f1d4400500b73ac00b8,
  0x800a8b07eedc805425a46c008a0ca2a800380805789000a4880040800527002c40802a0802c41005b7480f802dd9400580808c7b00db9c803e08e81007a4080b2c300143880a2081f9a900008c801c080dc39004dc4804804644c001e081e2090003c0801e02810400980798ac002a080775f0026008078080022d008d108010080009708000e909aa11000c0801f850751c8805a08012b9014c7c8024083a20d0002c4804a08030c70042c880280800167343f08806c0f97e0006c2aaba8003806a348007e08000fb019d5c8036081ba07000950801c08016b5020988802608003f10ce464806c0801b83000e84800a235e000006c5d2f40054144da400d8082bc0d0002ac84706cdcfc031e080132d007880802e2af5dc00140915bc002801d2ec00bc5fa83c0042025570002a0277f400040800dfd208be4801201c5f0003c08445370000a88002083dc330002a4802e,
  0x801fd300687081a60800d6910d7dc81803e9ca4002e08018b9193038803601c5cc002c0f02d40034080391d02258480d8082cfd700029480321827e8002a149af4000c080389901289c802208000c7d9ef48802c080128f0028c0802a6dbf940006043c60009608660eb00006480040583d4006c080230900306c800c080012503929480440ec1a4001008102bf005afc807eacbca800600800eb93e2b7881c4bbbdd0074e01be9400426ce4f00006085e7170000e48008539f8c002a1a44c0000a36e25c003208001150e56d8801c08003350965d0804401d1c8004696972c00c2031e880012028b1c004c1f4f04000e08029e9023ce0802804b810001408003d7044248803a08002654f653c8066368ec800200908480006080062b003cdc80520800a6f25abf880020cfb14003c08021f10027ac80787ed964004c,
  0x832827000090804a0852f7300004480e808212e700006c805017abbc023805106c001479db7c00520800cfb1fcfb0801a083d74009606b5d0002a0800c5f3d071480061695b000a2049174002a0812a87000218802a08018c70013848012800620006a0257f4002a29d1c8005a25937400a208001cf009900801e2bdfc4001e20eae802fa037494022208004ff38f130805c0805abb00114880b40804511002bf0801c05e5d8000c080035f9b9ee08024080285d00b7788098b4c1e8024608306b300046c804802ebac004029dad40020081317b000154814262c0e800302399e80018624b88007208001c1080032b034ee5001a09386000280800fa1002f10806208005ad64a11480d8080830b0002a4807c0800acf00660c8056085d4750000588226073eb40074080082102cee48012080032900e6208046034c4400c60801b4f001ba881ec,
  0x3b8d80024357f100052080630d0151bc8014080011901912c8018080006b2f0ee480180b3cbc0034080b3870042cc80080804d6b0009bc856e1de1d0000e36c1540046081bacf0001c8834e43562400022560e8008a2b1654009002117c001208028ed002cb0800a08390950001a4807a3b4788005808007790d64e88018080d65d000408807e08010e7092694800e080d62d0001d080040704280006080008308005cb01c105000808001e701c4ec80120806d39001388826e152ea400020800dff002ae8801e081297d0000c480f4040d04001ad4ee1000c47fd6b800843617a003cc457968001ac1ea94006c739f04006408007d304f44c803e078208007c080051b41868080240ce38800260810505000ea48070220d1c006202f7980028080259f013c9880b0037ec8013c01d6a0002625f43c01e6100148016c,
  0x514d00021c20435806420800265080059900e9fd002208000a7a84e00801a08002cfab011c8004080234502dabc803808000532c2f04801c08006a119a2d4806e284cc0000c18a8f800180802b55009b68802e0837777000474802a7649e8002401dd0000560800bdd0a261c806a08002d7316c8080661671fc0060085b877000204801a080007f080044f02fcc1007c08042f1007668800c08016d3019f5080503430f0003008065a1000ad0801008043f9027f30806008034f101f1d0800e1e43ac00f0080a69100c3ac8046080156b00ab48811408001070b856081e004272000d4080f67f000c28853208004e1003b94800817708c002aac4cb0001008002b33f7830810e0202bc00240800c9d09d644801208cb98000c0324f00012080060d029dcc8042b8ed98002c080026907e070801205738c000a080007f02c808806208002e7019814800a08038330025e0803e02db54002a5fb490003c,
  0x1fdc1800900801b65010bb88078082278f00077880540800a8100344080281ed35000064d8fec001208152030017408030ac6020001e08011a71ccb54803cc37fbc00260ae4a0001e08159cb0029b4801e88df68000a0e95bc005403fb7c006e0484700048080023b0182c080e208025cd0047f4800e09946c900002080244b615800a00352c8001e080326304923c8084074a84002a080012503bac0804204590c00b48e031401980800c0b15c45c803e08023c900caa8813608009ef0211ec834a0803f370014388028080008b0aa178806c0802da103b88080a20806be1000d2c807e08002e7028bc08018080083300501080500804969000610800a080025901b20480202ac6740022080059f09e11880c202ed8c01180801949000e1c8026cabb38000a030f840014087be830001048012080006d08d028800c08872000120808d5f0019f4800631ab700018,
  0x8a2934003e0804a890292e880222d8e2c01bc0c5fc400980800cf10088f4801e080006b075800801208019ab004eec80160800089724a70802cdc2cb80072080051110649c810608000ad0284888096100464037208034910010f8800608005170a2b1c803c02732400020cd2d00096080001f08004a3184cb5000c0813843002c6c800613e3800084052aa8007608217f90005ac80500716cc002234a9280032083c67d00013c804e0800223d0c7f880360f4784008a08970d3000068801e806a8c004801b7ac00060803dc902fad08028080004765f40080140800f6725947881260809d61000dc481c20801c0900c1a8800669f67c001208080ad0002d8801008005fb01b228800808005db03d918801c0717f000180802e9d00f0c0800603366c000805ba74003c081cc7900149c8046084d3a10003608072080d2e9001d0486d40803dcf02ad6480040800e5907794c806008052a500756c80aa,
  0xac458001e080033501a7b4801e0801f0f021f9080b00807c1900077080a808005d100d58080060802c4107929485ca52b16001025a0d6400101455e4000620a99000262edb7c00284edb9c001e080061f0248b8803c08010e7000f60800c147648004a0800805010294802e0815d13000e8880500804e9501e208805e062d84006e080121d005da081d256537400020800b93001f78801c11cc40006663e8d400663ed55800140293800012080017508033c803c08004eb005dbc8028080144d05543480240802dc700fcb481dc080180703f064802e08088ed00070881ec904aa001e27ceb6c000608005fb0119908018080db230001a080944d8ae8001208319d50000b4806202cff001da0927bc0304080169f29b7ac8006038dd8005088a15800220b1a14003845d7740036080160700171880125da834000a0804e2b0015f080f6,
  0x8006554ccce8803a08005f300558c80080800a7504652c802a08002772215008012084012100023c80fa08d618009605412c00e602069000b4019da800900808ca700024880105d9e2800860804d27002974808208b06e7000018801e30879c023608006df008450804cb4f3d800080c86d8001642837c003206131800760802fa505700c80060dc7a0001e6919ec0002d37a20000c080326f001ca88010080089f0085c881440800a210062a082d837e5b0021c08083650001b8808e10e45c0020754fb401bc0b55d40004080a3510064a4800803e06c0004022f140024080079f00b0f480620803e050280588018086437b000058806a08135fd0000fc8014061424000a6a8dc80054080085f319ad0801e0826ccf000bac8024080003b0aad54807e138270006208016bd00118c803a0800cb947d0d88072080170900110480360800aa90dfd2880f0,
  0x800a63002834807e3da1a000280412b0002408cc99b00001880500305c8001c0800337011130800c0802f27046098803008000c52f87b880020a9dd400040801da70078548036b2af40016a117184022002b31400b008003e50b059c801004f4ac007a284138001280587c00040802e570019a480140800dc700263c802818e52c008037957c001608718430000d880509dbd4802d008f068026a3b465c00e20819c390012308104087788d000128800408047bf025680802a1ed07400060800ed10100e080320837cf100008c801c08000c5080042702b7f501080249e4003e08016970576b8803a28e35400120349e000500607c00082080001dc72144803e0aa5c000fc4da8d800fa080019102933480720803e330241508002c3b554004e01bef0008208077c50015e481583d3ef4007608014a1004bf080de08002dd0800517007285024e,
  0x801aab00e4cc801803fc54003027d29c002608b6da3000070802203495c0032083fa8b00003880420801169001c6c800608026150bab48807808033ad0091b8800a047454000e82bf88006011c048008a3f290c01ae08006d300e5988044080028d05e24081980c013003584aece0002c384db800240aea40002201a40c018608003a90893d0801e08020c513b0cc800c94acdc004a0800371004d788054080289f011860802408119890008d8801e72998c009c0800089022f9c800401d7fc003c27b52c00060801ff302e7e8810e08002f500dee480140805afd000e7481ec080253d00c1b4800a0800df300109880e4080015b08004090196e1001e0857bb900003c80ea08074a7004ef080080848da900010080582986500002035fcc00786711a401c00c3b7c02f007d464000c08001e72b07ec802e080015d0291a880266a261c000c080529300152c8084,
  0x803a7900b184803809accc0070450684001408052c700a664800c06af84001c080137b1e7af480140805c4b00043c808e080b46b00532880601a85d8005008164fb002ff8803408001fd1926608078089d51f0000308042040d7c002aa8f31800140813cdf000370802a03e6a400e876a45403de080031315d590824808000d316478080827755e4007a08001cf0593f8800c15b510005a61a3bc002e0815f67000de08050080014b02cd408028080285b0929708002080010d1ae334800a02f8c8006e08042d301d024803c0801181000fdc803675a49800b80800d0100145880b40802d070075c08002080003509fca4808e080bef3006060806c263928001e080de6100468c80260801369000d4080480442f0007608017a500350481a40801d4115a014832c3e81540168080078d38269c80a00908c8900003c82760fd81800cc08001c10418b0801808000a33151e0802008097d30015e0803a,
  0x455a0008c080038b055cb8806408054a900150080620800f070e701c80100804faf025a4c800202ebf800460800d132406e48008212f5c0072050368003403003000a8080629f00036080080800a9300631080300d9db0022201c9cc02b216d06800060828bcd000794800415386400141ac4d4007c125d0c00aa080089b0038c080d208219f10000bc811a0817b9300075881bc08000ad08001cf14f27100e4baaf4800340800095019ec08030080028d013e60808a0800869448464800c08004070df82480480800fad001134800601de98005a5300ac004e4fc66800781a6ef8000c08224770003c0802a080064709a1c480422217d8005c0802a73059330805208108c7003114805c9d6334013202549000b20800065080009d0364a54074080052900511c80f608005570087288022080e39f004f2c8042080004f143bb080447bfc98005208005ad0042cc80fc080210d0f84cc800c,
  0x3a27000180338e000a0080008b08000c50cdfe10128040b7006c62baa2c008408111fb0003ac80720a9c55100000880280801087348408804e0c0d4400560804efb003b008024080150b261a48801c080153700f180800c022758001229b1f4003c1b9ce4003826f75c0046243bd000420800713058a4c804a08003370060c88028025668000c0800d2100375080320801740034089167900006c802a080040f6e27708038080608500f640805408039dd002e7880beb0789400360802d89003a5080244be92800180804511001878802c770e6000c675d1540112081b99b000150800601d4fc0008082f69500086c801e0808ad1000e7880520800a3d10e30c80300800a6726193c800c0830cfb00021c808a79a358002a14d0fc008041c44c0016052f08017c08001e73c3bb08148061320014a08021dd00b814820a01e5280032024cac009a,
  0x14964000140f519800ac9d31400020084400003a080044fd8543c800e115db00012309aac00160800dff175da080961ee4240012081410d0008108030020df000b60802d1d000ee4801008001cd08002f50193bd001408003c7024484800608018d90068f0806a1e8124002a0dd11800f808167ad0026488004080030504db50803201fdd40010041ba4008408002513ebefc8042080092b01a880801e301ee4005a8dbaf0060e081cd23001424802a0a9f60008282260c005a065ce80026bf5ea4004802ce0c010c080412100e33480a4062aa400706730d4006e0965fcd000010801ca2142800120e075400020815d730000d0801c0553980050022b28002a080024b63386c807e025b58002221b0ac0056b79f8800060c2a94004c834d5c00183b48c4001e080c905001a58808c,
  0x995ba400500802f0900496c8048a1c494000c073acc00ee081627d0005a080fe08447b30002a481bc0810181002894800408008e165bcbc801a486670005208025e100189c80c608032ed007500809c08059b1000d68801808000a3080055701ab39000e02554c001e080549100afc080280806e7b006cf08080bf2570000a08090c1001d4c800c080092f099ccc80240ffb34003217c31800b888483803cc080017f080018d00d9b102880800cfb005100800894df90001e05c4a4001807c4cc003c083b0c500018480d00804e19039c3c8002080189b00a648802e07425c00300db1bc001e08036590032d0805009449000041a39b800260821521000c9480300801163000ecc805a0b33180006082364d00103c805e08000c163d7a0802038b3a0001c3d5408003202a164006001a254003a144870017066ba7000122dc61405d63599600010,
  0x800067087654801e7cb708002002117800a8970dd800480310b80052214f8c008a0800359058d70803c08abe83000018800c08000250800097125a010024080089f08662880861d7154023e0b7a5001280800f31029060804c11a91800020800fa300bfbc819c02043c0272067688023821a57800c0080004729c68880780801da50065b880261522c400220800cbb148e1880080801a87000898803c09e2f00036556c6400460810a8300166880080803fd3001aa8808a088e8c10000dc803acfab600074083b1130001a8806a080253d03ee2c80b608001759b5088802803aa5800620bc8f40012080b467000f4080885f15d000a4bd072800b8027168016808007c3263538804e08004c72105ac803e469bb0000a1748f400240801e6d004dc4810a23ae2003780805989007cd080e8080007f01f020801a47d4340028080032b0800623006235006c,
  0xad370400ae0d4888010602ac540008080c3ef0015d480ee080051b00da70829c080174100185882b802c90800281b6b5800242922f0003604e2c400420803bad03f480800c5226a80002084a59d000034805a082285b0006b0804c0622c800080aacf7300000880dc080103d0028b0807a08c8e3700001480ee080052f17628080242cb278001a0800e1700c364804608028db002328803c080006b031b00801262582400060c7110001228a16c003e03ec3000be544314003c08000ef0160d4806c04038c00080801b6b002b34802a080177b26db0081d808017ff005610805408e953d000018801e84825c001e0800eef38c55083080800469d348a083c60448cc0076080bf330019f880720800581007c5c805047f45c003008020ab14242c800a080008308002ef0485d1000201cd7400420600f8005a080502900befc804608062dd00b05880785bc398002a,
  0x92cdf900001882a8080055d04f0a8802a0800065080010716583d002203630000380801871081fb0803c37a25800b40ad4d0030a088f73b00006c800c3aa64c000e083a8a70000f8801e16e844002e71d09000b4080a10b001068801e0820b6f00056480540817c63000b1c800e08201b3000548802e080013d08002f9051a1500a4131f6c006a080073702577080260452b40052080e22d004800805a02723400f608016d900672080440800e59004918801608005cf014ab481d0048e8c001c91403400620803745000cd08030684a300160080063d260f7083780ff600002a03339c003e1be4d00006080070914a2fc80c40cf2ac00a4080143b003fdc804055265400b60800829007118803618e77c005408015490312d48012080033710469080ee0800ae504d1548048080020bb35fec802a4bda10001a286ae400180801a3f044a2c8100087d23d00018c80b6d0cfa0004e,
  0x80282100eeb0801a080ed0700020c80404b330c00b408034a5028fd4802c086a0030002248006080175d005030803c08009a9003608801e0801181339b4480480877c530000dc803007daec005e0897541000090800608022310103d4818008191e10002348114028ca4000608002b30060f083f01aa1b001b603e97c00269732c8000c0801345027880802a73edf4000608195df001a60800a08000ad02c244801a0337780030080224b01269880301fc228004808051790098c8806c0800821490430828e080af8b00048480402482bc003e325f780096d466ec000a080177700304880120800c252baf4c802008001671aad9c803c080240b00238c801c1bcd5c00060804f2d012eb8804408095270002f080dc08530270000a8801a0bc54af000004809a086075500003081a410ee5801b8bf1ad8002408001190165b0808430d88800340800ce5013da0801402eb280052080bd170007a48036,
  0x80025902eee4800608c8200014082758700039880640800833b53a1080620806b9f00ac048004080003d0800595066f25003208019450db700806c08013bb05c5a880280801f01008e0880300803ae1001578800c7616a0007a1d6674004e04a6f0001608010bb0017f480261f1cd800760800043080011587ae0d058808005e704d6c482a203c388000619c6dc00941d9a2400500e657c003a280230003e0afabc003441c37c000815d67c003008464c30000dc8046080059902bc50801413ef98001cb17b900054080024b2428f8801a080228700383c80a207f5d0004009b2b00038080017b030e80809008003d15bbb608072081f44005e080087106f3c080d825893000180800d3f048d2081520815c3100175c84e6080017f2106508196080c0290010a480320839dc10000a08040080030136fde0801e08003a10295748026081aba900120880300f2eb8000c08003e5004ae08088,
  0x80003d1fe000808608010a300515c80243ca9c400ee080009708005930293d100a40b3663b000008800a0800683028fa48006080800b000318801a080025f74cfec801c3893f400240831fc002c0810a03000f1c806419e9b4008c0800bdd1518d4804206e73801c6080080500294c80a20c14b8000e070fc40006080156b003500801c08002e30a1ad880382f187803881ce7c801568487fc000802c3a4001e08006f10055d080120ec324000c0801d5d003b2c80286ef87400560800d85112ca8802a080258d091d8480180857caf0000d4800a5eed80004a07a2640042082f14f00005880ee05499c02ae080552b002890802e0c0b9400380802f5101714c80b808002417f7b7480080800233008b7c8076080042d87160880a8020658006608005c9004ac480267a94d0000408029f30195d88032080072703e9d4803c08012bf00f944820a1275b8004e0811fed00016480e8,
  0x801ce1006a98805a08019450ae93c80380800f590058ac80660805aa3008168800c058dc0003a0800115010e54803092ff7c006208008510086988060087b44500012880120858340064101334006e0df2e001240801d63002dd8857204b6c40154082487d000504819eb85870000814a280005a0800b6f2e64a4800c01a50c0042080017508002dd0287b1007208002f924ef24804608001a34b87c08030080031d01bc6080321d9b24000c08660a900010c802a08036b9013d90802208047230018fc80180800137151d3480740b5214009cc1463c0022080f2bd0004c8802c08001eb0800209012fa1003c080c51b000178807808000df02b5c8803008004070577d8806c08002a5135340800a39a71c003e01abd000340803835000c188048080006108001910c3469003808021f50746a8829e091eda500003c83b61ce760003008003f100e84080103010e000320810bb3000d7c80ae08003f501c82080360817a35000464803a,
  0x814e490001088002080028707c81c80c0080d7110007fc81ead8468002ba0874d6b00010480a008032cf003d2c832a08013ff216fd8807808005d10035e88032080064d0097f4800c1aaf4400660808eaf001fc08004054e280018066ca8002a0801aab02f67c80e6105d280054082328d000340800407f9f8008a09494400149f91c4000a08049e503c9d8802c08017e103b690801ec82354003c080034701ad4480221211b800b40800f4705661081140818e830003d880541c1ca0001e7d778c003e080ad8100b06880341284c001160800a81d9f60c80fc080098f598694802a080146f3015988022080014b24a4048060080508300536480b40801b3b01968c80c85129740204040984021c08002dd039a1c801c14c6c400420800463104e50806208000c7069a34800a0804e0b0004c880b6080086941a40480404d2c7401687b13140036417ed0004408019970117888040,
  0x3c55800c208063770104cc80640802527018774805008000890490cc801608025010008d0800e08003734ac96c80460835b270000d8800208002cf080059300544d000a0211b0002c9feff8009c08017ff0620c0819c0d1898029602282c00100801d711644b48018080135d063474806208020ab006d28801c0368d00084a38df800261a5fcc00120800d1f8c3d88808463c8b0017208000b5050ba4800802e5ec00fc080689f00193c814227e46001a6049694002208000673404708014080134f096ff881b40810da5001f8080c2080a86d0009d4800408001a314cf0480e40800e2746b39c800c080033b005f4c802aaf41c000cc0800aabc4c1588086080044f032f848066080341300161080780646600130586e0000ce4fa0a400762a5ad80024080085f0023d0801899bd0000144937f8002408000a319b8308036084958b00007c806408014212a1e3c80124863180030,
  0x823a8300047c8006638f3000ca020b44006e080335f00c560802e0e2c140002080058f10a6808016080040fb0fa6c8032080316d000f10815c0719a8002815ac98002a1f044c001e08004b101b888806c14028000300698a0008c0800175158c7880b408776c5000020800c48ef680142075fb40080092234003a0800dd30bcc70813acf5ce4011e03f12001620802e3f01e5c481be0257e0002209591d900000c80b6080006b4f069080540802b9900e228801010fe18001e227b8c00362ef980000c089663d000078803e0800425151aec80884ac46c0006208170001e6a67040008100d54001ca00b54008c3dc4e400ea0800f25007d608120080217d09a960819c0802881003768813a0819dff00014c805e08017e90084d8803808000c10a7368802e080766300402c80320804c1b00993880be080013305a86483ec08383ef0004b48046,
  0x53de4004e080010186b7588026080d73f0045dc8042080298f00240880460801a7b01b714800e08063f50091c0801e2d6ebc005e387498005aa8f1a4002a080011b3b72408008080006b032d5080ee3c9eac0138082eff10000848320080022d00eb1c82260800eb1002a188200da16b800fa0801b471636d480960b6a78002c0802e1f041ae08034080618701ba08800e080ec1b00193480060801faf0007d0803a0801aa7000d8c802a0f2238000c08a84ed00003080380800295028100807207fcb4000a0800dcd00a9f8802a080c9410002f4804a2343e0003477b39800b45408d000140801d95016fa880cc084130002e23274c006e08002dd02b228800405c7900024080020900e0888084080c5db000300808008159e3000a00810e08493510001cc800a5b0ef00126080c4f700422480180803cdf0024fc800c08007eb0060cc80bc1d6aac04a2175c8001e81a1910002a,
  0x9c3d9404f808444610000c48030082317f00035c83c47b56dc0072080edbb000b88806808005810057e88024080281b0009e0802e8f241c00120f4f200006023a0c001808010c1000dec80120803b2300b4008012080125f000c848032080538f00159880222337cc00500806caf002a7c80840addac000607cd8000360803a51002854802e0524b8003c080669b0003c08048080013d00d8f0804808225ad0002a08006a810ec006819d3ec0078b27aec000408400a90001148020080165500b1bc800a47b3c8002c0e6ae000040807c19001968802a0800511006cfc8066080a0ab00208880780801105004a2881020800241b3031c8336021f78055a31174c00120b2fc0001c083778000e0801f0d00367c806a079a5800200800c9d31f3a88058080ae4d00b028802a0800dbd0094d48026080a3fd001c188018095ae80012038f2c001e0800ad90024688052,
  0x79e79c000a040f0800c208073f3002204802a08033830121308012085228f0000ac806c080015b00b84c805208034af00597080f6080044fc067a4805c08001e7021aac800a7a4d3800080800359040e288024080001d3e3840c0120800f2500118c806c08000c1080019902074d004885ea64003401cd34004a0291c800460d407c002c0801de1000a848034081395d0002ac801a0800c6d001748809a0807807000264804a2674300010c878d000780356a00134080e287000b08814805881802d2080448f01622c82da322d1000f60800409006384813208908930000c080ec080959b004df880180a59c97000008802245753c002a08000b3030de08030081412b0000c080141cc5e80016575ae4001242bad8000e0800e5d0eef6c80066f1ca000062e89a400d6080013d125d78806007c90800622186fc002e080148d01f2d8800c08997c70000f080e008008595ef870807e,
  0x1f950002a02b9ec001208001c101b558803008009eb0600d8800655a22c0018098b03900000c809802993c001203d8280004cd9a40000604245c002a08003770857a0802a1b675c005608739cd000020800608000b5064d3c818408d1d40164081f12d0013f482266739f80002a43774003a080006d08000f11077c100660801633004b3c8294080556300056481d402c6f4006008007cf015c9c811c0801db30029e480068341a00006080fe030002e4802a0802221017740805208004075befcc804a84e048003c0a36b57000010801ec2bb94002208004fd003a50800858fe80000a080026513428c802a080032905257880268333e4000c0824cfb000824806a08012fd0226e0823c0800fa10c0968804008001330598c8812c080085d04f5f0826c080092f001858823e08007514670f48032229348000a34e654001e0805c330006d8801a3a2074004c02d1a40170,
  0x80118142f0fc8020080159b0fe444807e0800d1f00370080703b78a000563b2604004c0ba2dc002c2e047400280800be9004194808c0803b9b0043cc8004508554006c080004f0d16dc806eae84e000300806f8f004f008010293fa0000808489490000b080a29abddc001880bb4400100a8bdc003608005c9085e90806008004810370b0803c0802cad00da28804e05226c002a0821097000198801a3f98b4004814533c00304211fc003a0800bfb003630802403ff18005a080006b080030105406d007e086250300025880f808089b90001a886720801565002fcc8090141884005a0800cb900337080a80348a000220802597012564802418ccfc001212dcb0002a131dfc001e08010fd004560800220bd0c002808015c1093f84802608006490035c0809a084ade50003e480600801f0f025fbc802c024094002e082c97d000078800c8d768000a8,
  0xb87b4017ec32f58000c0b3e80004408016a900abb8806c08046430202a08016267c6c00080812f2b000a0c800c02dab4003a07369800b4080019101845081bc08003d11e58c8816409608cb00001080480800043080006d0d3ea10022080229112a5cc80320800aa9b5c6e8803c08033fd00970080060801183019f3c802209641e3000030808008051a3009eb0800a080015d00fcfc809e13ff60000a416004001208063ef0003d8803e2db7d402bc08b24d100003c8080086acf900009482a014981c00360351b800040853800072080398300561c80480b1ad4005607d32000040b284800184a884800368b03d4003808c4a1500003480840800f170011bc803a08192370005d08048080020900834080ae080521b00a7f480a8073df400de0800815087288806e080e17f00023c8036562eb00028080013900d2c08092080f805005b64823a08069650038a883f0080038f1d85288046,
  0x80015b080017b0b12f502543a5ed4002208000b30335108002080131900139c8172630c18002a0800d87001cbc80aa359480027402cf8800080801eef001498800c0800ed10cdff080300840def0002f0800408002dd080033700d3f90020080a00d0009b88042561224001c080445300078c803619eae0004808005a700db308012080179b1a9acc8030b2776c00307b3fe400562144800166024f2400da080018502710082620800653035a0c819a080060d006478801c08002571c0fb080506243d00018082758f000800804608005112447ac80c0080033d00a52480f63a68a8011c080135d00199081784203600008081d7710001d080060804efb01e02c806007c09c003401b324001208000610800161119fb900c0083012b0009a8802a670284000e5f2778004c080052f04bbd080260817d0d000a4c80280803d33000f0c80aa239f00005224e55c002408016e5000d5c80445d501403fc,
  0x1992003ea0816bfb00087c8026044b00002e08038a7000c3c8072194f40000c47e278001a1b699400120b24b00046093899100000c802a084594f0000f080e008032b3002db0803c0678580006080417700bc84804656c8e0004e40cc44004208092a1006a8080ec08124970006b880b4025e40005e08009e3152874804a0342d000100801a69001dd08276080071f2665d480e00868cab0000448406031fc80032080021d021e748022223ef000060788c400020800be111e360800c080119b4c0738807608005770187a4803c080023900fe4c801207fec000d23e4c240056084399300017080060c722c010c09006c00ec75746c0006112178001802d21800067871840004706194009208004556cbb00800a0a1694002a0268080002080069d00ba44801208001bb796e508010080158f023490806608003b302592c82c4,
  0xb55ea800a21123e40012080155f01cd208006098eb40024080158f0047a4802808378cd0005dc80aa05d958005e0a7004005615a180001e08054f700ad5c802808028810088a480200802a4f0d06fc800c3141f400180fb92c002a23b978001e026ad4000c0806521000acc810c080002f066b348282086b08100019882a80800f29002f4881f208125db00053c804e130b58000a09c30c0002522740005e0c3414002601b8480030080972b00269880e408010e7098d10802408033c1061778801c08007c3001e3080120800e2101773c8026080247d00e2a08048150d1000a8d4fa40000a08000a31bc32480367b98400092080024109c9ecc0700807d7700279c801e080169704560080020fe9ec003420c37c0060080159b0dd96480120801871073cb0803e0800f0705bb9480d6032148007202b7c400b689d2f8011a0bf29e90000048172,
  0x80023b072cac80beb16c480174721980001ab4b75c0072c2c43800360822a89000a4c80ca13ec780008058258002209df07100000c802008000ef1de15c8498082fc5d0003d4809a0dcbf00072b3891400360803b1101872080c0080210d00426080e60803e6500590c80e41e344c000c081bfc007c04161c0032086ac8002e03bf1c0056080025712bab080340802e33019c98808c080028708004cd00e4110078080f2230003e0802e185e8c000601acb8001e2b098c001808006f74e498c801e057810003c020a1800060a658a100000c801212bbf80020025948012a08072d90063fc81a40800af104e57c80060800445006d8084b0ca93e0009c080118d059b3880440800b930de520801c080881f0026e88036835c4400083e375c00420845cf10002d880100444d8001e080033b013464807e0800059080020b18dcb1001e14f6040026,
  0x8004e10c16ec805c0858e2f000044804e0212f0003a080595d00884480060800a7f00db90802c0acef8007e01e8cc003c29f41c00ae0802e930018e88006d87eac0024080124101741c80540804f87007acc8088080c577008dcc80b4050dfc000c080010700fbdc802a255978003608033a10004448072080058169c1c880082ddb8800541087c0004e09ae440034029e5c003c08001af0136748290080090506ad9c83f44023cc00080b5414003c0800779007ae4803a8e95c0000e0393bc004210e02000100800101080010f0f67810032030a9c01620800b7b659098807ed14f1c000468820c004a0805bd500a0408016080016706aee4802608001b70800377020fd9011405326000482b56b000481b7400001c0808baf0016f880020800355006994801604cff800303df1880024080e2c9000270803c080085103df9880365825040014,
  0x80405d0096588070081c5850001088012080d4e30001bc807408001016187b480423a5c080054caee200034081d39300043880362fdc8404ac08002ab0493cc805a08001010e6140801625d7b400263ce85800520a0cd4003e03a1c80012149eb4008e0804255000fa883d4080983b0019c0808208007c9d3fa1c801a07ece8001808009350066e88096080191b08d494802e02fa30001208001bb0182dc803c2eca1c00060811c5d003468800601bbac001e080109d17a660806e082be5f0001f4802808001190800233069835000c0805e2b00050480440c6c6400122e925000043836580008080ba530011f88064080031d00a41080d20b8ac4000c08193c003e07e4a800221b054c000e080a379001318804e3aeb0c001c08018c101257c81dc080602f00046485b0080456101aa54800c0811ccb0021e48050080048181623c80060a83c8003408070c7000d20801e,
  0x41b1400980802a1d00364c80720800eb90bcc988022270e7c0048763be40090080095500ba6c82240800fd100203c82aa08000950d13e880ba4cc23c00f2032e9003340800295d95c7880b00800419011e8880101ccba800360ccec4005c080143301f4b4802ad95d10001c0815bff0019c880a40803217000a9080546fc7180004080a44d003ea080083b9110003a0801d8901f32c800e0802e39006340802a8fe93c00120fd978000a3ed9e4016e2ce1b8005c0226a00084d4b64801560800a7b001fe4843c0810e2b00077480900804c0d01c2fc800c08371530000848014080026900ae4480040801ee300c7d480060800f4700468080860800665080085d002c15000c4737a400160800b7b099450805c080854f000ce8803a0801f8501392c80080800abd08b04c81540af3d4027608029ab0041a0800e0800b930024dc80640802e7f008664804e08002f502142080120802cdb0004ec8002,
  0x43532803f60a520c0432074e480034082ddf90000f0801e03f71400a82fcf1c005c2026b400480800fad1355fc801c3139a4000c080028d27ce1c805a08094b5001f388030080065b0208c88012080268f0238a4807420554c00060802069000be08064080545f01d1788062bb334c006408002b3440c7c802044b574001c18bdb4005a08062090016e080180801f0d02ae10807a0c1aad5000004809a08f70e1000048802a03960c004aac91200076080024b16412480c6100000b8101c880300e461800740d6d6003c625897401180800dab02a2c480b6081406f00012882e208008db00256c807601def8002c265c900012cced7c004e11e010006a3bdccc000808009d99152ec801c01d6dc0072080476f0119d0801214a2dc0014080650b00212c809c536ce40004095684d000024800802b30400280801ca300abcc806c,
  0x803d2101f0fc80460801b4f187bc080b408008f97fb2588038020b480036301804000408039a1005694800e315728002a12ea64000a080023300945080541000047d48a588068922e6800c00810a2d002bb88064080b92f000cf080609e9850006c080003b0955f880cc083703d00030080420a2054006e08177dd002920802a08001b1535dcc8084080862f004b448210081c59100024482643ba50c02e6336a50008a0800481013eb480080d9ae40036359c00001c01a3b80012023dfc006e080a05b00156880300808b0d001b288004081034f0002a0801208005d56703a4802c01c3dc00820806607001560817a0802239001adc801e08010f300819080e404fd580062080e90f0008bc80360800859003218801c08002770fca80804a08af65700003480060822e130000a080c008061390167e0800a0a380c005608018a701cd60804008ffa0000608043a9000b9480960df1580020,
  0x3d6c44001208002f508003ad01501900080807f630109d8800408199bb00015080661c725c0036080db230002e880781652b8016808095b9009e588032042b2c001e083c3b3000458800c08002651c2a008018405250004208001330861dc80a00802f5701d22c800c0296ac00569f6dd8000608001f301946c82623812e8005a080e33b00023483620800047080008905c30100c0097e80027408004a3005988801e081b70d0011948014080552b000424804e4bae28002a050564002a09c110004863b4a000100813d2f000b4080080809ab7000710800a080cff10010748084080059f01352480ae085082d000048803661eda4001e219510000629c6ac00060800e35010ab88032d65ac400120873f610000708010a974900150221af001040807f130004d88022080b5690073bc801a080ed001f6080102500497483ea08008c33120f081b219c8ec00060801843023200805a,
  0x1503e40024026934001a0283a800228f76fc009808030d10008fc8004027ffc00860800107080040f04dfc1000417ca48008409d0b0000808000b508001990161e100520801f0100084c805408000251e087c809804694c00700800a6706959481023663c0008c0800cf700110880b20800b030669fc8038034b4402ac0f5e1c01cc08000ef080010d3560f501582bc5c4012a08000e508004e1011b2101a603703400100800d03002664800615d908001205592c00080800b1501ddbc802802808c004417f374000603e870003c23c8e80022755064002a0765c000d28ec7040002113908000c95e100006008175270008c0805205712c003ed05560008808002dd0062708002200edc000a0802a130028f880060803217000f0c816e0217b0023653c29400a208079ab003be080d80caab0028604d7fc015c,
  0x8de9000a2036664001681c4e000380828cc90008f080063f5a2c00720800329c995c0800c0812b810001b8803c08058d500c530800c0801af30015388034081dfd1001410804a080052910768c80702f3d0c006c0bfb74001e08a815d000018808c08018c700ca7080904a705000e80800abd01a520808044972000520366540380086a0d500006481260425f0023801d040003008018370a6c20801440dfa800c001b6880166b6bfd40096080e1970003c0802c080bc99001208804c022470002008000c1114cd0806608c48c005e0809fc1007ab8800608001a5027a5c804408019ab0030bc803a080651100f780802a0802c8101248c807a0800fad001be8805408001cf00cdd080100803607001ad080306734d0004203425400420747a80096746ba4000e04f1c0054c9f3898001207f43c003a0807b710004b0800c0800653080074b003919005a,
  0x8008290e8570808e0833bd7000384804e08037f100a158802c080015d25564080160a89540090c914c4012c06b8a40024026454026c08316570001dc802e0805413007da08002070234001208005bf005488803408008ad1732b0803e0800043080010d262e5d0006dbdaf80028080092b03b1788050624ff8019808003d7157498858c0dba500024080ca9d000c78805008425ed0001588018062fd8000401f470000608008a501389c80020ed3a0002209460ed0000248090082166d0000fc800e659ce0000a09dfd400a240b378000e39fca4014e091abbd000030815e0805873013cc4802e08086ef0009a8801a036814000a082c7e3000150801412e1680114d291a004a80802e030010b0803814d22000e24a3de40042d212480090326718005a544f2c003208001eb101060804008001a31a0e208018085736d0002708012080023b012f84809e,
  0x4ab08c00a40805e73004d248054085aba10000bc805408168130002fc802a3361780028350148002c080034702e2a0805208005cf002904802008a6e4d00004c80486fb264003c0804c0700137c80180801459095774803c0cfe24002208008e907bf18809c08a7d5300003081d6080250700078480600ba15400c4023d0c01c420d21405b6082aa6f0009188008065e5800521d106c00309d161c001a080066529c9e080160804e37012174802c0213bc000616cf100016080ca5b000324801ebd7578001e04a73c001a24152800220800a992e4964804e0803c890203288012080011902c634800208016eb001630801208080d700109c800408000bf080010f028ca5000608014bd001788804a02cb8400ba08015170011f0801e080013d0179ec80240230a401c002535c00500800cb9007dcc838a293338006a03e7fc0012080004f08000b503e041001a04f954001e,
  0x6e0000016080139f0261fc802a08048f7000a8080121861740254af60dc01720800295064350822a7387f4040c082d32300042c800c080032900666c802008004e134a2ac8042095d880004080042501998080262a25c4009002d694000a3eb5000014198b98001e81b6bc00460800043417ab0801a07a51c000a08d5e4b0000788002ac57cc003a08107b70000f0800c08000d3095aa88056ab7ec4001608008a53a43a080b604175c002e0802635038b98807a05521c00040e7c24007e0803b7b042720817a08006cd03966c80aa01a45802080812a63000408852e21cda400141b275c00364062b800400f95e8005608e6f1d00001c800608010910021a0800408006852a3c188024080e5450006308024080006b1f29a8800204c21c002a0e3870004208b97130000148066300be0000c08809bd000128804008011471364e8802a,
  0x80d03d0005e4800a6eb3200026081857b001b14803a080026b11b020802c9bdec8001e08050350027ac80ae086718f0000b081e00a8a10048c01c078003408002c50097508006080049d01bc24801406886c005a08a31bd0000288078087a2f70000288120131c78009c08003c7113f20805801cbf000200c2c5000b81ad480005408dbc41000018803c08008f5a18fe0803208033ad0007fc801c080006b080018514ab05000cb58c0c00060804a5d00036080c0080056525e360802a0800295080067f00c3e5000c08328a500036c805408137f50000e480240805d3d005acc805408001b106b2a4802a08c5711000078823c0848899000170802806f00003f80807d09011c90800608d764002e04b6180068126158004008044bd001fc880cc08001af00a2c080bc080004308000610756e9001c4099b000060813c2100392480300804b4901047c80260800c737ae3888082083ed650005dc804e080292305f418805a0800bc30089648002,
  0x800f29012dd88034080008b08001eb1ec1210044080106907fee88072080943f00023c8078080ab010010c480960802ba50aaae8803a0800061080022d09f205006808006b9003284801e0800de5296f1880280803b390053b88018838d28008c83ec00001608a1ec00660998fad0000188026033eb4000a08010910add188002d627b4001c02c6dc0030032814005409e5bcf00000c8038047b9c0028080042701f1048138080006d10962c8054080463900f0fc80180802ec100467480323a71e800160800dd305de94835408005d53b6cc4852808043bd007974800608052c902a858801408076690029608006710b8400be0fb8f8001454aed0001808004bd00d940805a01df44002a082ef430001b8801c080bafd001380803805ef3000820807fcf0017dc804a08064c7001cd8800683a5fc0006080980900262080722be64400ba16767800048394000014384808001c0800c2f0083a080b6,
  0x5a665800362b58ec016608201970000908032086073d00004c805a08027b9005728800c3173e00040080e7e9000120803c08001eb0a31e880200801b6b0067488028080349d000bb8802045191801aa2308f403840810b9b0048ac81920df40800a0080080f045b28800c03ff00007e08018eb1328ac8072080064740602080260800b6f01becc8034063dec007e080008908002410a8a510078080010700fa80802a080dac3001fa48014080003b14fdac805e080357d001db880300800a750016c88006082ef030001bc809c46653c0012030a8000200c80c000040bb0c800247005f0003c09e3497000018808602381c008e0805ced0004b080127ff20c004a080689f000278802402b03000ae01a86c000a080959f0101a08024080051b0047288006080384b024594803c08002ab06bab48068085c0bd0000348004080377f00332486920856de3000148805e080cd090058ec801a29efd80090,
  0xabdc700016080e09f005b8c801408079cf017374806a15b9b8001808016e120ffb880b0029a68005a0ea254009a04ef3001a40800c250c1ba88074080007f08000e94167210028080009708001c10546f1005c0aeb34f00000880c071954802ee7586e4018001f114000424159c003204607000e43cdb88017203339c003c0800b930f17ac800c080e159003054800608000e500fc4880240818dcd00240080562064440066033e08036c080546b0042708022080156b175a64802a5b0848001e092c35f000024801a08014450018388036141404004608002e308004d500d7110146080045d2250c482440801147010f2c804808016690038c480029a6c18000a448ca4001e0800c951b62b8800e2ab30c003630a6d0006430dcc8000cc7959000c8080138b008540800408095bd00022880603213480078c3e6e800f60800853bdad1c827008024b5002124801a,
  0xb1bde4010a15093800761099a400021413e8001c08060d900c180802a0802c3900603c8006080624b004ce080de0800065080020903789d004e08000bf080023b01f4290108082229100031882121027cc00420690500018035f60001824d6900018d4d980004e2afe540388a26f9c00300800c5f003bac802667af98001608023dd03b4e4801208002ef4d3988800c0cb0400152080bc230002bc80f498d2640122106f10001c0806ca101258880240800b650043b08038080b5fd00020080902886e000108bbfc0007e0800883a1ca84800ed5e0d8006008191e1000578802a080013300b8f48030083621b0003ac8166344c2801ee2faf4c003ab03f880174080051781d9b080e40b4e88003208c916300006480660442b80124080493d001b9080ce2527540030080524b00183480180800c41004a84806a080078d6d9d1080de0800aa9279c3c8002,
  0x80030100c010804208074b90002448048133f3400e40e02cc00cc6660a4000a0809539001728823a0807a690029dc81260804043029328804891a7a800a408003a1a68590800a080341901374c80120807f19000498803028fed8004a4ecd7c006a08006d308006d9004651004e095e5c700000c8006080015107cfc88032081451b001d2c803c080ed3700061c804e58e470009c337978017e15f84c02840e7ae4004e0c8218002485175000180801a17036400800a080161b2540c4803207a848008a0806601000d3480660816cc10001d8823a080d715001334804209b1d6f0000108048080003b0a56e080ac0835a97000798801a60649c009a0800455194820809c0809bf90021a88024189c60003208544db00023c80940808f9f004e6c80b607e7a800280800071080028d04c57900b00801c450390088078080a27900abb882920800373242c04803e080cf89001d3880184bcf2800123d709c004c,
  0x8118a30005a0803204b01400580801ebb0012e480320802e85001238807008134ff0032288068022fa800c6a5ce84003a03c168007a0f7a3c002a082390000a08010af002f4c808c04445c01da08033f100071084f2644dd4002e08036af002df0801808013493f5760800608000df02e46480120801357018030802a080bedb000294801208010f1008268802c044720002e28365c00180800059080019905c64d006e01d278014202069401d0056b54002208044a1002af0802a080be1500093c8006080059302b6b08030080d23b007a708050080320900a0708016080010f08001610247d50054309c0c00600a3494008c0802c35061d3c80300801c8b0738dc8034076494007a7425c8003c1910f000160800c8901c3d4809c0800cb901eec480a26209b801d6080051702feac812c0800a8103ce0c81c8080010f04db9c801607ed38000c0c591000120463d4000e,
  0x8006a1002d548024080035b10fdc480120800751083490802a02100c0002187c28001c0203a0005c0800a39001b98804207a5ac00642194d401140802f8300c14480302a4c8c030e5229b80396136ebc0102086a7cb0000288022c290dc005a0898c7d00003080320802467001334800a080160f00f4f880180800101699888810eb6784c003caec114003802f0740006817bf8003a081cf5d00027c80021ade20008401f8680016080092f00a5cc801208018c1125ec8803808005e7016978804608002cf5bbb1c80542d7c8c001e081f0690001c8806ebd8ce4007e0803d6f002870823e03b85c003c0fba6c025e03ebe003420802225001a348066084cbe3000030806208066c5006f64804621d740003c0802eb1033b28801a424afc00180800e3b1b4f24801207634000282def10004a8e6c9c004e08008e11c0c4080d0,
  0x80041b0076d48020228514005203f37801fa04fb6404c65b21c800aa2d52dc012c08005510132ac80240800bb700b17480221c38f00042080004908004a9042ffd001e0907b0005055ccf00046142884001447ef040016273d50000808130af0001a08006025a2c00249b0654002254d668004e01c1f4000c4ba86c00e0086933b000034805204515000540db82800600802e0d00a75880142d92e0000436cf78000608008f9002e2c84aa080030103319880060800cbb0b1bac8008072364041a080077300ee18806a96be7400060802965000e88807a080d4c500014c80528a4f50001a0d8ff4000442ce4c004a080159112d6a080420806fa3004d7480f0213f8c0006032410001c080004708000610ab8e9000e0e870c0016091427d0000308008030da0006a2be29400b401beac0024,
  0x8007511f62248012126258003809c838f000008804e0817b67000a0c804608000a7080016f2b47c1007e0802983002004800e08012792b2308807e0b5e2c000608000ef080017b00f021002803eaf0001808001af080022302dde100a208000718fa714801214d3d800060848f05000114801a080e16d00011880040801bd1041f7080500802fab002290835205e0d4039608025f70a2d808050c80420001005d240005c0800b470f9448801608592af0002c480300809fdf00030c80c6080016100c270802c0802f7500e348801c0800449197b2080020426a400160801bd90149d080141a7fc8002408018f505f14080181411f0004e08153430002148066047b18007807bf2800280801a6b0a7bf8803008007610360a88012080008301d84480180294cc00320800f1711bff0805a0803991039c44804240cec8001ea6ee74004826e0ac001208004272d21e8803c08d06eb00005080b89c6840006e080321500ad54804c,
  0xb0724009808cab47000014800c081f9d3000d04800c02c4bc002e1abbc0005c08040a90264e8803a031e0c0012084366f000090800e99905c010c08002e30078b480aa080041b029c98805202060401560804ac501855880e601fe2c009a080206500a9988042085d3d70001bc80080424cc00060b5ff4b00000880de0800101080010f01659505260800233080076d00bb5100600244b000180805c0b004680801808012af003c3080aa05bd0c0024093794001036bf34004a081d827000100806404a4d800740800fa3006ad0800602c3bc0004080025f08004810062dd000608000c708001c901f3b1006e08038210027c4800a08000655b4640808c3da8d80030672d880004a3e240003211681c004e0a0dc0008e0cc78c00622004e00478091d06d000030803808000b3050780801c025ae800de02259c00d40a2a54011a1b5110008a080820900146c80d0,
  0x805ed90291c080e608036ad00d1bc801c081a6d7000d5c8090080023308002650108cd00301fa4cc004e08018df029d6080ea01a49c0068080420700cac4802a040ee8001e08006ad0074cc8016080ecc300024080802e5040000a0804b31039abc80c80802f0b025e7c800c080002b0857e480c408027c1003ccc8054194604033e08007ed00f35880a812c578000c0802e93022190807614409c0078081177d000834800e0800dbd0206a880dc02b8c0010a0866dd300006480c608055b100116080280800a8b02aab081a008045f7004a5080120f97ac027c06943c000c03e95400040805e270004bc804e08005e700526880120a314c004e080023b7256e8809c08523b700024080320753ec000608000a7080022d055eb1001e080032bbe31ec80ca08050c9003a80810208016c3001af480122ba178001e08c2bc1000024800e0807e9d000b008190081e671000a20816a08046c900184481c6080035900768081401975000082,
  0x133a10001a1a6044003a0a7ce80128080457d00bb88801008000950405d8802039c5f8004eb1301400365add30002e08000fb0e11a4802a0800ac14c1ca0805c083d003000188806c08001e700ea7080f6080079fa2334c80f0080025f011654807c080160f0020f4813e080118136a0b0800e080259700a0e484f008022b7016c44800c84d6a4004408002dd006db4801808000a708000ef084e450034081257d002c94800e08469f90002c0800a1bc53400b4087e49300005480d4080689900d0ac8058080150500138c802a80e4b800300803cf701c2488054081c98d000b70804e100002f0b3844c0b60aed180034065be000120800c2510c64480200800c07014e34805408004a9005204823a080b1a900076080184dd5b00034a319b80080080042d0b9fa8802e9a57440002080092b009998807008e0c7d00001880080800f950012988090026888020208001150b505c809c0801e6d015d2c83ec16b29c0022,
  0x804d330013bc807aaa203000160800f0b029334803c080875b001344803e081b761000ef080c648346400fc023b6c002802a504003c0800aa9018abc809cd7751c008a0bfaa80218080ee0f0004b8800603b6b4008e02a240000208003d102abec8010080043f0da55c801208045530286c88050135508005e90df2c0002080227f005d688004080ef6b002f70805008ac8a9000070800404519800a80823f59000bb881889c8b580070ceb54800a40802753001420810e0801da5020354822c864c9c0044080e243004c9480d2ad3240007e087447700004481600802e0700cd14803008018070f68f480180806983000ffc802613751800ae051c440046750240002c060328000a327a2c009008005ad061a7c805c080033b01a17c801e08002ef3e00c0804008c940004254b094003006f51c020a1a08080432d5756c00ba,
  0x25fd800460834d330000848354084b8150003cc822a474650009c0812323001f48825cba228000b675e5cc000c08009a303617c80460803749003db080260809f2300e09c801c080208900672c8014027e54003606c448001c0800713002760806637548c002644fcc8001c01a7f0001a080017b080027700a4cd00120504f800940eee300126080aa9500252c802c43037c002202a948024e291f340184080017b045bdc80de08003d70d4e98804206879c001e08152a50006a8805602e06c00a8089a2f100001c81240844d8500006c832008004090e83cc80ba0e9750002a26819c001c07470c006c08001cd080051501ad85001a44136800cc080476f006fa0800a0809e51008184800c1541f400120800fa101d670809808031c70029e0830008003b9ade8e080ac081bb69000618801e11853c004e0800f4311e8908018080c9e3003240803208017d5000ac4804c,
  0x6b6d0004a080a9c100272c80280890c4000e1254b0007606e8d40008036b240034080485b029bbc804a0394e8003a0800065031fbc8006024c7800540800a39018b70801a05246c002a0822ab7000b188022081d5670003e4803c0803d7b02028c83d42627d4004608006a1008f8883ec0803e7702528080180fd9f0007008005990aeed0800ec3377c001008014a1008a24803c080b8bd004a94805008039790043b480e2080137b0f9c1880440800209026bf0802a08016db27743c801c0a935c003604d868001e08000b508001851181dd00500801343000e6c802e7ba1a0006ed51ab4004c2c454c0054086e473000024800e0f3a88001c2f2bf000020807ed300ecd4802e0808495000cf08014080259f0cd5f88016080e1830005dc805a0b182800120d70c4004a16add0001c0c1458013a080206900095c802e08175e5000f7881020ea5dc0086,
  0xc69510008a03be8c006608d4533000030801e87996c0006c2fe9800180800167085c688074080078b002170802202ef5c0542080e1310002a880180b5af8001e228df40058085717b0001bc8024186144005639fea8020e08000b3062cdc8126084a32d0001b0804a0800761007984804c08023c500cc3c8006080022301cdb8808608c056300005c801c02f55c00140811083001f1c80122800005bf5ce880be080545501db14800e080017b07a3b0801208004cd004edc801e032770000c08000e508a518807c7dc400002a0318e400903d4784006e081b67100149080060acd1400180803c65000a84800a0801ec10083a0806e07124c012a08016cf0f0450830008007e1049890800e448534004622f638008c0836da500013080ba0806b4100aba482460da590015a0801bd100750c80b4080f4750002c48048081177f0003fc801408001af02fb84803605fcf000a0,
  0x802065020b5c813e08f4d8008c080102512d6c0827008047e10003e081de0816c7b000a1483248966f400541185fc003e0802cb703ecd88016080c491003d44801404b13c005208020e70033c0803208565d300002c8010926d3c000c306cfc00020d8e60003c0801a1700281880540801d9901b380803408006490a66f8800c080064d0585008048cc2af000120899853000024808001a2ac001e08189cb00041080540cafb800e408003d700dea0803c0ba088002e08000df084f8480d2d8ce880188019b6801b0080277300bb18801e01cdb4011401e27400060807af900108880760838140024c9530400ae0875e8002001ca08013e0c8764300000481d20806d2b008dd8801a080804b010bdc80760801dc501276880080803119002648800408081c700036080061119e4002c06e1c4008a034268004608028c1038a6c80126b10480054,
  0x8000651bbf4081340806cfd000268818cc13dc0014e0800cf106114c803c08a2ee30000248026066ee0000c0bce780048033c58000408000e9012e10807a019c94003608246cd000070800a09e9daf00000c80420803eff03d428800e0cbe43b000004800a0dac58003ca885b00018082b6000480800ce34d6bb0837808059570075608230080011908001a5096981000609b32c001e081a8f7000098805a42252400585806a40084124efc00ce0f84d00082607494008a080002f66b41880980ac738004e097724001608065930005a0800c58a7480002159e14006c08005b343c5d4816022ad540108089424009008022e10eb2b48008bc20b40054023c3c00e408573c7000224800a39bf88001408095b900a580801c030c78002c09f292900001080180800fd30079c080ea02d6bc000c080dd170035a4800a13464000f6,
  0x4a6268007e08014cb03315c84a405a42c000c080374f02acb4800eda0ba0003c1ab8f80018248a0800120800d870019b480280807e910003fc800e08068b10003f8800608c1e31000014807683f9d000480c9ea000800800aa9863f6080a00805d050004e0802a080093500dfd480300284f400380800737064dbc800409167400501808d4000c0666ac001808194210000d480a6080793f002940803e0800bb70f667480240812a0f00011c80cc0800b895070c4802a080c7d5000530840278f62c003ca8e92c00340945b40056abef8003c00804c67000800808408085a300bc48803408045d901ad30806c4adaf8001886ea28002606a7cc001014ac3c002a716718001e0800df30e3094801409604a700001480400800a810025d48014261e2c01004a28240020457124001c08000b50139d480e40c55d400d408001cd8b15b4818a,
  0x5b6c0005a08020b900881c802802d954005a587658006e05e2dc00220806ee3000eb88036080768500276c801a08002a18659a8805207812c008a4d2ad000065463e4009c046c440012274b1800180802f450005b88006dc2e940066080260f009ba0800208047830008bc80240804d8d002a7c8036021d7800be70aeec0230057c1c004c6a017c000602a6180054080023303fe4082aec6655401360553c8000808051b900cf38802403526000fc361e3800120801b25046964808208000491e6f0080ae08027af000aec800c01a574002408011e70026ac800e08119ad001ad88004081c50b0003608086080266900c3d48070080575f00351c8018080044994d0948014080151122fa84801e0815fa30000e080ac08001fd15484880ea080034708004d5009745037e361bd80014053150006016d7100060080007f0800277144b51000c0816c490005988010,
  0x74c90c00340800665333a7480c863e764000c0800fd3004f84801202558000720805a95014a7c80dc09fa2c0038080045507501c804e08141410000b8803c1a0c6000ba08002bd0800337018cc500100863c8f00021c80661f110000840800257080032b011359024cc628e0006201c5d4002a31acc8008a0802d4900071c819c08001f7085a7c80de081500b001bc08326086524b00006480fa16da000018086366d00003080365a6ec400020811545000aa0804e0283e4000a08000c5ac5090800e0800e5720857c802a162ac0003a7f0a04001abb9618003c08005e702ede080220800cc700306c8032096598004801c568001208522b3000124802a08002e30d5530803001d950001e03fd3c000c1b300400ee0800a8b0aeae0804e0809c2f00021c803208001cda02ee0822e0807fcf00059c80de0c3e3803f601a1d400040e3d0c00181a9ff400f2,
  0x8007bb046ab8801a8f139400701dd8f4004e0800295011e6881880800e95006e6880240800f595719a08004080a09d000e28805a02f04c0042279f60007eda346c001a080636d00b3b0800a05463c002010d6e4003008004fd171e8480840b75bc006a087ae9d00012080200498e000d20340e4009a08000e9097b78817c0841a7f00017081a2080b7c1001ddc81146eec14020012eb0c001e08551a70002a88082250404001408006bb25a044800c0809c4d002584801c08009230025bc806c3e202c003e0473d800dc0805d3d0005a08008536a700004a06ae800140802351020ce0800c3837580030031f28004601ce84008a0801d99000ac880de080351d05d9cc812e2cff5000cc0800bdd0020d881ea0800f17001134807808025e102a87c812e0800239080036d010b59012a0ad7fc01920f0000000c08015f7008bf880060801c2d00c9b48014,
  0x44b4c40068037a2c000451a5e4002608000670f737882da080048b005e74800816949c000c080059911257480a0945e94007a12ed3800580e1168006627f5f40066080040f04d0a0801a9813a40064080010124a284815c0807f310103d4801aae218800b40800d0100da9080722075fc009a0800617009798804808003550ba85880788bd958007208005f3004d7c803209cdd001180fcc0000b608019a306313c80220800d3d19a9d0801408017c9000fb880720800e1700316c80d258ebe0054c05d9b800240337c000220807633000a748006080042da090b0804801eba00002490c9c002e0800cbb006180802a0800a9900651c802a082e343000468805a080135d006a14800e0592a80004080032b2f1600806208021b301a14480225e2168010245546c006e08067e5007048810e51797c01c0080be7900362482ba08078a100fc288010,
  0x387744001434a32400343574a400500b681c007812833c0022080008908000c5184c21000e3f79fc0088081b39500009c802c08000830bfa1c80060802c930017b0804c08f973f00001880800c7ec800100947b87000018800c08000437d8200808008179830001008046b9c7cc00b408145130002f480140401ec0036080860900743881fe08132d90000bc8136c7afd0008a0326f400aa0800fa704b2a88052080025f1cdb8c802007decc00d6080195b001638802c3e93c00228053f30009c080e2c9000118805a0801db3031f24805e08af1ed0000488036195024009608027190261f0803c08000e503e4d8800c0807e710001e08036047e4400383bb564003c0a1284001ca7ffac0090030dd400d40806b39000dc48102081000f0002388102046c6c02e8080820700acac80c40801159403ecc800c080161900d0ec8048157fbc00ae080c46f0009188006,
  0x1fe80002a080065502a20c805a08001b780d148808a56902c001c25407c01020802db300076880740811fa50002c080240826a350001188004080048100369080088f056000061b4f340022080221b003bd0802008051a7000a10855008003f521f6908026080014b080017514ca750076080a2f700bce8801e080011501caac8078080060d059844805008008e1003b7480180800b2905366c806c758b9c02460804b430010e881e4080107b02fb508036080e8310001d4801a08001fd0227b0803443b8b8000803eb18000a28f9d40002855f20002846c7100012080013301bd748002b2cb680018080055713917880940800d69139bf0806c0d6c680018080a9eb0001988036b5725c00540c972c017c080056500f584808e080010d030ae082b86fbdf000f81640c001a8114b10006e080486d02f50c801001b174002008005d50c7c54805a03bd80001808063c50140308346,
  0x8003cb005944803a080035501180880080800259031a38805e181824001e0801db3011e50806e48188c000a0887793000060802c08109f7000a48804c083ff5300027080120800d550201548012080003b03dba8807208421c700015c802608000ef0800101166f8900100800d8d01cc08801e08001190206948140080277300716c80a60672900024080031d184548800e085738f0000bc80240801115302ec48022080147500156080900807bf10014408020080005908002dd0b018100280800a3d147d5080360edd2c021625b2b8001e080071301100480ec0805f0900382480120801d63011ce0802a0800f5900256480100bee240026652b2000720851e9f0001b4830a0308b800200800cc7016f48812408000d301d1608030080ce2f005c40807a8308fc0010102d2c000c1a03f400142c0d4c002a0827767000da880240800c61001c708054223fb8004249a1ec0090046f34001c09f7d40002134ca800e4,
  0x802e5b002b74806208002f900e4508084093838003c0803f8b0011f0804c08064f1000ac880126014340038570d54000608167b30001b8805408073e500bdd0802864fb00001e0804f850009cc8012080003508000670d45e1000c0846f75000048803851cb380028080828500ecb8822a0800b1b9e7584807e080065308006850048f9043c080005903f60080120805c51004194802408094b5002124807a285fa000546c335800400800aab9bdac8807e0a8bae100000c800e03ab2000180801f010253708058080094359268080480800fd9002f10807a0802135013e8c80400804f6d036e4c809026b11c002008122e70022fc80300800d2102e44480be1d70c0007a14fb4c009c0813b6b000794800a0801c4502ee00800208123bf001084802e020160002c405488000a03ac44003808acd5d00005c80c408001a504e98480ce0821a3f0000a0800c6022b800e404f4c005580802c57002b9082020c3bac0020,
  0x80051b65e064804e025b40000c01da38022e08bc26d00004c801e08001330117d0801010b9f001267cf19401b2080229d001c4081fe080024104c3cc831208021e90b4da08006103384000608125030003988058029118001808001f7068bf8800c06a830007430fe08001c1c3e900036081dd2300011480c6080d9ff000348800c080480b02712080300800f4345f600800e03bda4000a3129900030081ba4b000090814008005db0046308028081bf3d0019e0801ac73d9c004808011d7031a248064223c7400861f7d8800221d1bc40098080193300ed94839a08020630836a081400825d2f0001a08016025b24001407f5dc0006080155f002f80801c0d5078001408037df0005e08070070bc0002a08029050007a481fe0800287080036d013171009e080056501726480ac0a17c4500000c80323f00b8002a02ede400100800907d77684808608288c10003b88082,
  0x7b0b800024991048004008011a7167a188024194c10000e1177ac0028080136d00c234802a048f90001e26c84400300802cef04e6b4801a080010f1746e080ae08028bd000ebc801008005a7005f4c80485f1a2c000e08008e9128818808a080154104daa48042080007115fb2080040800b990e6d18806c080122b27aec080366bbdc40038081c003000104800c08050b7004c34810c0800fef0012848072081dd130003f0809e0803983004fdc80fa0866d45000060810408023f905850880ac083d693000540801289b164001418765400a008403a5000174825a08000a308006d301f78103c408014e701c968800c01ad60000c01b0d800384999e80010100000d6c3eb8800608001c964a6f480500804e5f029cd4801208009f500d6e8803608066970005fc80420e35b8002845e53800d401ce80001e08077d50006048046080014b01baf8803635adbc00121d44c8000c79df70001a,
  0x80079da52120801608128bf000414809e058868001808023c5004738802e080098902c66480020811dad0016e880660805c390010ac80b40ac9e400dc2b1a8400fe0800a1f02854083660803cc700089c82fa080228700410080044b35b8000602c13c001408f230b000014800404ffbc00327e23d80064087596100003080562a254c0036043c780010080001d73ad488012084c840068571d440070180000b4ef2ac80125f7960005017134000300807a57000be0801e082963b0000dc81f2679b4000520768cc001eaa0be0002a08008bf001b8480122b68a80072080057701869c806e0807e05003308805855e7f8001208030910014dc801e0816e2b001ba88008118f58006682828c00b808024af00e8ec8072080189b007818827c0814e13002430840a08003ad076e4c80220807415001788803e08f8023000044801c06d20c000208188090001608030,
  0x17d35c003a080378d04b37881e00802f41003d3883360462b4006201c0b8000c080074b0075208010080031301e000802a0800b7b0780fc801e5eb5d00074820eb800060803c1f032314804249f7c8009a0338ac00081cb73400a8080091d029414800408051350037bc80860800a61a7767080240a550d300000880a6091adc0068043c7c002e080001f0f8250806e0d9274005427ff8c007684996000b61265b4003008005f35b925c8012c2d0d00022360edc0014b2a36c007609e898003e083861d0001248012080063d0524a880120aa53c011206cc30029408095f9002bf8810e03f1bc0158112b1c00720800f43029bd880b20800fa712d464800e080015b04d5d8801e17cf54001e0804f6700c6a0802e1fdf4c00b472081c005008027b9002cec807008018f507c83c805ad32a38000c03ddd00038,
  0x27a4800040800a6767ee10804208018ad0024b4805a080d1410003188014087f7000480760c00022089ed4001eb6de40008c088d4850000388022042bdc0036082d79f0002288056082414005a080103f0590788040bbef4800120901bc900003c8018080868700624c8042080c1010003c081200801271020880801808001511b12908014080085902ff6880a81784c8004614d78c015808005fb01533482ac76c8f400280a841fb00000c823008018d90048d480f6610f1801980807b1d0145a8801c080637f0030c080020fb8e4002e08029e3015c60804234e60c001808012d100264c8066080033d0b89208026023d7c00060816cbb0006f8801c06501000a8061f80000e0313840060080001d08000ef12ea95002a25a230003408053450006a88030080d1950018a8806008009430094f8804a91b9ac009c83dd4c00ac58337401bc08026b300beec80c8,
  0x800b150c9e04805469080400740284fc009a07b360003c5bbc1800cc72e4f0000c0800ab5567b28802c08006a1003260801e08000ad01c9f48010080156b07703480180800e5913e90c80c209af90003c058718001e080007108002770eecf500520807e6b00cc1880600d7c5800e0025df807f6081c1ef0006fc800608035ef002400800e01de1c002a081f9f7001750803a08008c35024ac803808e12d100001c800a080be250051d8802a08ace2300003c80540a2e3400560800b650d47b080040804339005538800e01e61c008808001cd0090e4801a047f68006c03e95000240de7b800d2088ae150000c4800402eee4002a13b438001e1a2b24008cd9448c007cb9ad7400440554cc05a00a55e40070080f0430062c480120800161080018d036db10042080010d01635c80501fa8e4002e4cbc3000b41b24d8008c306d9000cc,
  0x996cc003e080009708002571829e1003667d54c000a025f20001808000611980f08092080dfc300012480fa0800d2102a10880e6080016fdb33ac80d61558e0006c5a75a8000e08007b50ba664800a082b4410000d88012569454002407ea4400567163c0002401bb4800dc3294c003c008000610800097175d410152080205f00c44c80c403c17400ec2b0174003c0801a8900c56c80522bad600078080082700e130805c080c3670077a88018164d6800226a758c0020bee694012c24024400224ea3f8000c0257100078080031d9425a0806c02f2680060080022d018a08802c0804973001910808801d76000388880100058080096b01cb0080200800335021ac0802214b08c002c0802e1f00082c8016033a68035c08001df2d2440833402a82800320874c4012008021730158a48006080238f0a79f8801808035a1001da8806a,
  0x7c25e8004209090c002a0800d3f00ff90801a080300d011f9c80100802807000774804a163c2800be0800c9500168c802405a7ec01c2080038b13f440800e83e694000c1799a4002808004eb0052bc80201a788c00ac080011506d9a480361ab548000c080003d1a81a0802c08009850019188040080010f02f02880ae080500300069c80e40809cbf0008ac81b80808e0100970482f8080941300344480326beea000400800443011be0807e0800335005154802646551800065f509c008a041188002a0292dc004208071db004a6082080816a150000f080b604f3dc000c080115901c01c805a080048b1e9098807808002812531f8800a7ba6140018064d1c0054518364000c08000a3082a34800e080045da99af880400802335013f088014080625f00026080780843f5b0001d0802e08004630ced5481a602b95803e2080429700930c80b4080009501d4cc80fe19e0200022,
  0x33475400104e015c010808847ff00015c80781c782c00ba1dff2800141021a000724311ac002208013ed018af8801e915fe4004808003b3a3a4b4806808002d7005e0c8006cf60d0012c08006a1004058815a080222b005a3c8134086416f000134841a081cf2b000f8880a60813fed0016148024081b9730012fc801808043b50006b4801a08024cb048df080520af404001404aabc00240800fb50468448024080026900c8cc806c080087100546480ba048a48001608000e9080013908f0ad002a75be380006082b37500015c805c08005510afb7c808e7e139800505b4828004c0801d530bc0108126080121d048b4c808c20b42400a8029a7c005a4e09f8001cbc3d9000ae080eab9001104801a080004f080042505b1c1007c109c98009c05e410003c2080f800d408008ad00587084080800623012620820a1ee39c002e08000130bf6d0802001ae100034,
  0x30d8d401300801c130793a481ee080055d0c3bc8801608018eb024e4c8018080061103738c800e080163d037130806608231710008a48064242a9c002c01d7d4000a08025b10dac70801e346254008c01afe4009008001e71661cc806032432c0168810ecc00c009538330000148064497244008c08177b50002e4803a080009769d3f8801408010c100d0f0808208010390073ec803e080187f000910809ab05d1c00800fef54007608064c90002d08078037140006808086b3004af08006084523900010480400812763000714807eaa5578001802fa1800240802419002df0810e080144d007cec806c0800119080015b15ee8d01a60804919029090824c083d313000548800463d1d00042081581d0005f4802a08000a308001750206e9006c0829773000360803c0843d2100019880660800095088b6c814a01c188007a0800eb90282ec80700800b7b42a7648014ac51cc0004d49f1c000e1ddcb80006,
  0x803e5705e524802cb6f584008805d5ac005408005cb006a74820401da2401522ba360003c167be8000a8d3174003c0b8f8c0006164610003c08bcdeb00001880560801f9706b56c81ba088aa99000138837a0b9086f000004820e0855c6d0000a8801a05da6c003c18e63c000a339d080006084ae8500021c800e145300001e02a43c00420800a810b4140801c05ce9800ba0514a400080800b1b00b99c80100803109000954802a2bad90000e9f8fcc000a08002f90058e080123231e4012e761de0015a49bccc000c0802a1d0008c480321aeb7000300d471000780e38a002140801541001578817c08018b327814080a00b5980000c0800089adecf880b408013f3387f00800e080a12f0002ec804046d2d400800804e53001a54804e661af8006a0800ef9003384814422701c002a0801e2b023f28804a,
  0x856b250002d8802a12a0340142080006b399600808a035f34000842f8b4000a061ba8002c08007730c1270804c08586cf00019880f203ad2c0046081ad07000348871408001392520c0800c080e7dd005fe8806e025d8400360483e0000a08007bb5f40b480060800b4700b640809e35bbbc0024080e1ad000134801002efd4004208011f50011588030080acbd000288803208336c7000124800601aee80030080108721141880783922d80046099eac004e9262b0002a019a340060080258d0010ec8042117168001a5e9534005a080020b03d6d0810208318a900016481d20207a8010a0802ce3001f04853a08050930198a0802e08046e50013bc806c1b9b7c001ac216e800240832d0b0000b0801c0802e5b0008588020c0ad180006081689d0013c48040081458b0020c480084d666c00467e819000c0842af000b408008690367088006,
  0x80035909bb08818245d30402940800301004a0c802e134b8000ea0800f674ed01480180800dd31382dc80ba08000ef01cd58803e0859f89000154804008011a5001164806e023170003a0870829000054803e0e38c0003608022090083ec800c66e57c001c080321500a3a4802c085f99b00004c80420801393000d58808e0803b03000a1480323607b800180824583000088801c08000ad11b14080b64d38b4004e0806db100042880480d5d8800041cb1e0001802cf70002a0c04ec003c08007c30179f4807e080080f08008cb001f69004e05126404160800139033be084aa081b0050007fc807c093f33100000c800c08039af000e34805a19177800aa20a23c00100807883015c84801408000c5043d1480044683fc0078080f4ed003b1c8018cc23ac000e04d66800580803fe9000d988014589c10001c6dcb4800360cdeb400a8080366b003cb48014080107b009344804e,
  0x800e270a81fc80a8080014b0e018c81c2073eb0004e0804c1500522480060800cb3003d5880040806c5f008100801e0849b53000234801a08001bb01e650802e080035902394c80aa01bb200004c4084800cc075cc0004207d4e40012028f9800305bdad8002a72bd9c00f6176988000c0800067080024b022921003208006f1002f44800488dfdc007e0803037004128803c4f9200022e081b991000084824640738800080840ec100003880a67cb354001408013af033c948022092b383000030801e0806b390008f481e00801475141d8c802c30ecb400240800d8b19462c800c08008232d2224801808400cf00037c80280803c8901a73c80da11f0d800f00817945002b8880c61255fc001808009e30b70948100b0232c00c65e974001560a1a540012080049d02fd308002080202d000a3c80124229d800043d524001200800e8721c000807a080c5a700502c8082,
  0x8039bf00cb44801c080033b02ba34803c0802f4100738c809608000ad0440e8c1803a4ec801b218f7b400902d2dac00460800d550016c880620800e59002e54800c5ea584002a08022b701a908803a0801ab1001f448056d68a28000c08016db0070d0800c10dde800dc350d0005881758f0005408007c3078c18803001f8d8001408021f10049c0800401f0c8000e0816ecd00013480343e0f1c004a0800d870c9be0801c080002f08000e50722590002082503300022c804e08017d50176a880060c536ef000004806a081263b0002b880060801567014244800e080052f00d1c0807c0852ec50000a8801a2f2d0c00062adbb8002208001f3072d8c8042a6a7c0002651848c00c45a7e3c009c848fdc005a05dc00001e01e5dc008008001fd015b0c83fc111ae401aa1cde48001008018b3007e18801415bb70001e0802b6902236c8048080088300641c80f0,
  0xa71a38000c08045490009608036205f8c004e08004eb65ffe880246524100018a918e00122025ad4006c0800c110018ec80e48cfc0c008208030e5007428807e07a7e4000e080026b00896080840800c0713b1b8814209705c004e0800a8514647880120818d7300050480720877d61000030800c082197d0002e880240800013111ed0803e761af4002a08002cf9d0d80811e0246e402d0080103d036ccc8048664524002a080159b020ac0804403825800e208115450049bc8212b17f900048035fc0002205358c0054027e6400205f37dc0012dc2f70001e096de4005208012df00c99080140800581056e788120020d8800f003f66800f4080047f15ae6080e42490780050645b68002a080360706cbe4800601a968001e298f84002e0800977bac60080a4080828100173880820b5f14021c4cd7e4002c,
  0x8949c0026a3c34801d8080ded7002fb8803008003a906cd68800809b9f8002e07bbf400e4020f34020a08021f501a0d0802c080049d048d58802a08001c936badc8012c0bd80007e080fcc500014c819002094c00c80d526c017808a5ab50000b481340804e9b00059c8004355a0400200804d51000ae4805a01a980001c1a1df800120800241080028103f00d00020801b37024e60802808006d302bfb0813408022bd008e5880fa0800eef4efffc8068379504013e0a3508000c08000c5018f7080580800277200ca080300810b5f000f00802006e24000de080244d0013ac80f00800f7f20d6ac801c05fd540060080062324bdfc80920805c05001498809c080112d033590800a0800e27019794800c08014d50829d4802a2151f0001e08006b9080079f00354d003608000893c11e883bc43f4300150080c8ef000910800c081397b0007e8801c08001fd00bf408050080146f0096a080581f1610003c,
  0x273c00002080c2b3000bec800a595578001816099800360800ad900ae84803008125f500012c8090438d2c002c0804d9500088c806408001918b361480600800265015fb4804e4dc85001700800061080030102cfb101f80800d4f001340826a0199b402324fa3e8006e08003770ad1648004080046900e6f4809608000df053b08803c080004708001b70373810054c52de8002408029ed08523080200800bc30f54b0819802c2a0000c08041bd00c4b8800a08006fb11c22c8096080048187ead880180802b6900475880065c8014003c074c34007a09abd33000020803a080355102dd5c802a08e728001e0b76fc00f60815091000450803876bd4001b408000b51d869880da26ff2c0046080016100c9a8800c080001d080010f09f6010014296eb8035a08004c702d9a48082080041b0134a0803e35947c00941c0adc000e08037750036a0800c01e63800280d2c78005a01991400a8,
  0x94a01f00003080544e631800080884fd7000028803a02cc340060160674004e1814e803ea080ee6700068480320809631001f1080100800d8709b37080a20787d4003001cd7c002a1b6c4800020803f6700be9c8060080b68700080c8034081fe130000cc805a08005c9116ec88030080010104693880aeb1ba54001a08016b50d87e880040e0ac00056082ea15000064805a08000c50b46e080220802ba5058f4480440846d230003dc80160803325001a28803208035a10005ec8024035ee4004e0800c6d2f10a085d60fb164016e891f5800fc044b6000227c78bc001e08382eb000120803629e9d40048081b2db0007bc800e0884a8001c0803b5f0045f080b0033470011e08009491d8d7c80381368ac0048080029305011c802a0800283039ce0800608138b30005b4800a080121f05d0c0800cca6b7800120800a495a9894803008166e1002244801e0666780054,
  0x92da4000c08010f1049fc4807e080016f12b58880ae08009eb76024c8252080042d0c7868806a080283101d7e48012080061103558080c608008db003444826a08002692488e08360080022d00daa0800803bab000400800abd06aa70808c0800a7f0b11d88004c4887000f60800e2104eec480147799cc000a08251210000d8804e0800161067104802608006c5435260808a9c8b54002e41a750001843ec00004261d1e4001eaa43c00008080004922d81080283e75a0008c0ce66800063f619400100801999026c4c801436c6ac00a0089e9a100006c810a0281e0040e08401a700014c80e80636b4009e080565d012bf880400d6b480110080c98f001408831208462cd0003348004081d00f0017648074082009f0003ac800c08003f502746480100800fad00597c801a0804577000f58804081ead80002080002b14e1b4800401b53400600800dc901fb6c80020801ead001f58804c,
  0x54f7400180801273003364801e080074b2fbd488150591b1800de17a7e403a8080098f3c8e0c8028081e44b00011480b602eae0001c0434580002080085100517c801e085ea2f0000288034452d0000300801d39067f20801836ab3000500800a9f43f550800a0801aad001d7c80f608040b7004830823aa71c3c001e08031db003660802c273b08000409ef40007264146c0012082c981000258804e0801b55087414801e0800dbd001920803205b4ec00060800a8101331080040807a7d0018788002039094003a01fe900096080de4f005b5c84aa0804f7b000bd08038106100000c7062280012402844006008001c908004e100b8f5007c601014003606a620013808002cf1f0350800e1000047573d64801001b654000839f7cc001208000b5c1a0c0807208035090132ec801c179ab400200801f4b00cc7c802e08001d31f09c8801e083bf0f00012c8020,
  0xab46e0002a0808d3700707480a236ad28001208022210756b4803e0a51e8000a0800a630016748018041cac00861036e800a25648a4005402cb0400340ffd5c009ea136f800349afce000aa080766f00042480340804159000fcc80380804e79018acc80cc02680c006c08001071bc8e480be080085d005c58809e1b4a8c00520d0638006802fb880196084b2a100003c85ac082c7730000fc800608002c5383dd8801808006ad0072a880600818b990005e8802008001bb068d5880300802f8301bda8804608040f7000eac8068088bc0100005c80e8080064d01ee04801e3f5a3000388b2d60001644f3ac002401df64005605dd00001208009c777d78480300925040022080621d0006a880360800257043bb480de04e57000bc080074501d64880fa08665d100002481be6d767800280800cf71ea18880560808cad000e2480040801f7b0b9b448038,
  0x4c9b84000808000fb0280b480220801b9d001d28801e2213dc001a0801ec7024ab88012b324e4005e024b88003c01a8e0052815d770002a0800e8f002fac801a06e9d8005a08002e7080030502a9a500460d1bc800020804eaf002adc800c080052905cbcc80300800371080074b005c2d00640a1fdc900000c81a0c2ed240006349208000a8f3424001808007b5003cfc8078099abc004a01fdf0007e0800445038474808208000170abb108138080000d239880c06e1bfa94002a08002573a301080583971a00086081e5b10000c480fa080023b0209a0804e080008b08000b30c7d65000803d25c0018057ca40040080074f06bcdc810407b5bc01f80800175c0a7e4804608021e90312c084d0069da000ba2ea374006606e0e0005202d504002c080044300e23480280e3a240038038434005e085578001408086d700694080660801e2b007904800a,
  0x804e8b02ff8880420c033c001e080085100bec88014dc2fd0005a08004c70131148046089e8fd0000f08140037eb000220213fc006eae3d10009401c2a8023ca3f490020e0872ad500003c8062080044f004c308024080405d000ec88030080b37d005ff88078080acaf0058d88012080020b020d64800c33da14011e080019108003e50287a100de02c40c003e080f2770008c880164e0e4c009c0800043080011b075c9d002091e71c00840804445016f0c800a2c28480036020afc001408018071514fc801e034da80010557d18004a08024a100737c802e6a7bf8013202ed4c030e080038f00dca880640802519028740801204de2c002023228c0024219304000a08000bf080011b1b7f8100e6080e0950008cc807871ca7400240800b6f007514818008006df0060ac80d606c5d0008c080c1c3006bd880880f6bb800200800251020788800c019db001ea,
  0xa385b900000c800e08d01000280a3bc000380801e6d0bc5f080640803afd0035b8837e03648c0038076564004c080059f38d654808610238800d89dee48004e080060d03101c804801baf4001c0805761023afc800c5fef2c000e0801b2518e7b08022d05fcc00b6aecb000022134eec00e608006fb003c1080425734dc00fa080137b2e1a18802c080008b4d5a2080728702fc001eab070001d808002f9167610801a0802b8d050ce4800c0800dab00903480160800e711620a880f6053a84002a062fb800240800a67029cd0801808000490800161246ba1005c080011b212368803008001eb080033b00816902508ae86801da86ea040504080024b02ce44808a08001a30f1ab8804e0805dfd02223c800c080006d098094808621ff580012086e70b00019c801e3773a8001e0801d71000e44803c08290c001c08001cd02cf4c804a0e78180054083bca1000070804c,
  0xbf954001e09d693b000008801e082d49300016c800c08276f700006481ec0800bc3029f74818608016070d93d0800604efec0052080001f34ad00800c080047f042528809c118ad0000208083b9000c44801608026350c4080807e0801e89018564818808088eb00bc8480de0a299db00000882c40800f47125b1081861b641c00340917f59000024802a0801c2700451880060800493790284803631e9900038080f8d70002808066763cdc0052080e42b0015f0800808010c1001600803c0817fa5000178801008012970018a88006097641d000024802408894f50000b48026080ebd500176880100805df10008b88012089a25f0000248084765c6c0092080f0a900048881bc0e0b600096080281f0070b481680800617012e74808a319c70001c08080ff0018d880260801697005d14802e080048b836130803008005e770cad0803c01b078006c1caac001e213228c00d07e767401440805d65001bcc8036033b88001e,
  0x1df1f000085800002d9fe10c03c0800125010808802a08c2c0500008c80ca08007cdd862a0817008145bd00154080400f72c00092316d84004e08006532994808028085e0930000308060080183500651080960f2f0400300c342c001e080892300037884a6080491900308c806005c5ac00b405726c002e080468d0030d8802c080071fa68e80802808002e700f39080020849a0b0000dc804608000ef0800455026521003608001cd03e3c4806e080014b08001c9016fe9002e08004fd04ce3c802006bd3401540932f4018e05949800d6080f8ab0026dc80240d670400080800d850116e4802402fec400300805b0100030481f00800ceb00fabc809208000f1019dd8801c08003370459f080080f19000028080070004a0802b6d09325c8060080606500bcfc801c08059750002dc8018080259f0a641c809c08009f730498c81e0a63674019e08000bf0ef340802044d580001008465310001e080960800409004b3c8008,
  0x801949063458808408033f1000500801220a94c008408101bd00010480660801c99003328800605dc2c00040800b1b0194ac8038082f3030002d4807e1f93b800ba17c10402566e36e803c20803599049354809a080007f0800443075b1100301dcf70019208e77c001a09de6800540993c9f000010802262eadc00140de34c000402be84001a0800d210030388010080004908000e305d649003027b688002a08082d500261c807406d40c004e06cd1000600800cb900161080d0268a10028a7f960c000a08006b915b9588032836dbc00104fadcc001a02be5000180800b8900b420802408002dd00654880421f615c003a94cce0006808b19cb0000b0803a090bf7f00003c81943b0b340438081dcad0003bc804e08009eb0c1088803a0bdeac0036085d5800061ed8cc004401a71400160800509006978800c0800469408f908030,
  0x2e2d44001a94b340003a08214c9000144801e2254b00024256758000c197670006608002570066cc809801c59400d801c87c03c0080955f00445c82d00800b6f3f210481740801d95001714801201e1b800340800f0d005fd0809c080055d09f8e8809c080e7cd0003008006097914001808052c700d07480301974fc004804c3a400140e0a7c002e6b4f90002a0800e7d001584806c0800137031b3c803e01bdb8009408001eb4d7d80800e0800653008914800451dcbc0072090ac690000488006080163303c93c8014080a7fb00050c8046080052f757848800ec72f7401fc08001cd09a524816a098c9000280d9980000608000e3057bdc807e080051103b5c8809c08004810074408030386a60002a164694003c04499400360276d8003c080340f00ff908012b1ce4c003008287930000b4808008001330b9b9c80ac08004ff01a9dc8026,
  0x80164f1cbea080360800a57024d1480246dd4240050080a6bb00090480400800ffb001a94807206af38004e0800c7700407480620805815001178800abf3514007a083a4ed000280800408000ef0117a8801212b7fc006c398fdc00f80c45640028b1339c0048062034000c02490c00d21194900006080183b01323c800e069e08000a080156533564c80ba080017f028ec0807e0937215000024801407f0dc014a1b88a802c40b4b00001c440c28005a08221e3000dd4808485467c001a08bddcd000058802e3de81c000608008bf03b970802003aa9000a002979000ec08000fb0168b883060801127005fbc807808019ab05b27c81fe080980500eea0800ab807dc003008003f50efcf480300803a6d000e94801e08001c108005570114f100027e0a7c000a08001b102aa08806e0807b3700148c800a08312eb0000788018268de8006c080316d0009008006,
  0x3b7c9c002008002dd01e98c80240807bb30122148048080072701e4dc8006080033da0598080160802e6f001be48014081d9cb00053c81ba022fc8029408004258e347081a408076b7002ad880080800a75013448806c1ddfa000a00800b65150120814a4c8c840020080f977005cbc804e1d653000160875d4300003c80aa02e13000460800e875d0f84806c038ebc003c08eac4003c0273cc000e0802f4500e0c0800c081d13b00030880360809e33000e8c804208083e700063880421bce5c001808455770000ec801c077f1c0146080011b06f8c0805a0c8b0690000048006080038b00c380804e02a19c006a080035b024ed0802a080080509ae848032d1cc9800de038bac0438c18f5c01aa081028f0032a8800c08002ef01054080400805a950096c0809c0800137080040700fca901860293c4000c052b24001e3593e8000604a9c4005a01b438001e2404bc0006,
  0x804339006c2c800608001f308002e3012c51004608000ad017cdc803208015bb0015e08144433b2801fc080fa001f40802b3300cc288064080068307749080023613e40004080009d05e224801408b997b000034802a080047f0096c8806c2ccd5000ba0f889c000a080059f1436588038080096bc7a4e880165c4d5c006c08000fb080044f02f81500084ad0f4002a19d5700012082bf81000b44804203f17800120801915000d3c801c028e9c044608001a5017ce080120800d0f4f1f9c80067e4250002803b520009c08006f71866488036080001f0afd7c849808012af234aa480122f863800301524a8004aadb0b4000a4c0020009e08cc229000044801e063f2800300801d7100458880340829c230002a0800608033a3001584801ac4012000180de9b0001e08014b1002fa480f611b3e8022608024dd049d9480b4080f931002b8c812c0800167015b4c80420801511037fc8802a,
  0x804ad50258208004073ab8001a08054b3010d3c80100805b2b00abb480540818a31000234804a246b18002e0f2ab4002008000830409ac800cc2ac4c00460804e190256f8804208000c702250c80140803b7b039ac4808408007eb024644802208066cd0008108032054f4400300a2ee4016e08000c508003ad04397100dc08001f70312d8804a08039fb003094808a0f18b0000a18d0bc002c0801c4b053e2480220d6320000c0809c5f000438802a080abb9005544808c2e470401ae725f40033e0800b470019348016080228501bb28802c4c8040007e1e4ebc004208001f714384080906459200010080000d080004f258001001808002e70070b0804e0803c11013a9481020312900008080098f1efb20806a02efbc001438275c000408060bb00060c8002027998001e0800755d7c8648090042aac015a080009502bae8825208013d500153c809e514a98001608032a70134f48050,
  0x80004f03d5f884a8332b38012606f5ac001808883c000208009fd335e28803c5cb070001c3cf3d8003e08156910005b4801e0800dd300802080300a8740009a08002ab008334806c2ee474006c08000610621cc802408001c10136a48008087121b00019c80ba11501000de88561c01bc06d30400640801b55000cfc803c08064c900591c8012080025f08003a1006a390020027208000601ef8c00b4019ab402200881121000144836208249fb000dc0804806df70002e2b5744001e080042d0800493003619001e080077900c8f4809610000a74a1630804811bf20000c08015c505ffe8801a08001eb009a5480041c3c14000209d35800421fde8400d0080004f08001758a9dbd005a4cda9000180849de70000c0813e2cdc24004a08001991597f080540aecf800244eb840004e6cf004002408006bb00727c80e85445fc06240bc8bc0092,
  0x8038b70007d0801c0809c010030a8813808454270003488296080092f059c2482e202f3c8001c0a9a400002080031d00d0848048084c54300013c808406e9540024080006108007130264bd00405dcbc4000808013910106548046085fecf000240800c080300d0026288024080094d47e320800c0804643019008803c09a77000bc080078d004b288030132788002402f6f0048407e1f8001e08001bb220ac480326483b800120802cb300430c8034080003b08004630486fd001208076630055f8800e1158f40028038eec00020ec438000408e55950000608092080048bc3fc5c8022d9c42800f236e2640142ac4eb000c8080052fb1bb008100c00900001e038ae4002c6f964c013c0800fbb12c594808c8661dc004c01f23c002608006fd0515c880580ba978002c08002f91514308006080faed000d84805808003ad0117cc802a305ca00036080018d00c7d4800e,
  0x801cb7008490804802d3c000960412bc0032080134500749080de080b6090017ec800a0817437002220807a056ad4000408000ad6d074c8002dbcd60002808008ada47f90811c0800ddb0051f881bc0801a6b198760840883eff000ae082e10900089c81a40802f81061cac8004036264003c08000e90800161010705004a080038b02c1e8802e0803b9f06a3bc800e080ac45009c208034081a497001458801215a8cc001403371c001c080006708001d30db36d00180225840024229d04001899362400742331c4006453190c007808001c906165c804a08006f10029c8803c01fba00112080015b1ae7c4802a0887733000078805404f8c00024615648012e0395fc002e01c140000613ddfc001401f31c002e080092b001b3080b608030a30032cc8024081836500262c805208163c900052880022ab1f40142083550013e08032b3067cec80380803d2d002084802a,
  0x395ae40246080029509502884700804609000ae880160c5bd40032437c18001e0801a4d0143fc8082080013d08c8988002080f373000a7c809408062a5000fb4803c08003fd023ab4800e0a86f8001e589b44001e08003f1845d4080420806113001c34800414e17c0030081f1f9000e948074082ef3300020c804608f53f900006080240258d8000810e74800a60827f7100015c802a08044a50062e880320812bd50003ac809a01a670001408011e72d080880ba79deac00b208152630010b080200804177000af08022080930100af5c80b00840ee50003d48048a254bc012a08002a11a5518808a0951c9f000024801a0800713002d4084000800ad9002c4083c2198124000c18f3c4001008008f903f0548036080112703bb08803008003f1012b88801408000a3023ff08012080026b3fdd44803404374c0008cbd3d4013c0800cb5009bf4814007d50400764536f000500466f00010,
  0x800101350e08802a08027e302dccc800c08008ad5b60ec801a645028001208020ed0280ac802a08004cd00f28080180800b29004210804608068e100098480ea0801763045bd0802a04aa9c001e3c9060002a080116934b68480380800e7d001534800611d2f00076087984d0000248096082e2f10001c88038081a5930002388036080050b006d84801c0809ac3000384800e3e589800241ef500002a08297a1000c74803c032e94010e0dca180774417e90001cac0f680072200dcc005c06457c002e202b000090441360002c566f1800040dc980003e08144e9000c2c801008016c3143ebc800c08017e101b234805a08005cb080074b002c59005a1b4d1c005c38cb64004e09d7e270000108030081f1bf00037080365750ec00420800c4106e3c0801c082b7cf000b88800c0b71b0003e0d7efc004695d5b8025a72c3f4009a7354800066,
  0x127b70005a081da9500018480360800269017f90803c0482c8000a083273b00057c800205b3600012c0463400cc080144000a6aeab003de557f04003c08044db002064823a08496bd000048826408000b508002230863a10006a4eee4003208006f10140f0801206a034001e1dd2300072080071fa752f4805a1337c800101a6e98000202f74c002a080089f009580800c0804e37032d88807222e15400ea081abe1000bb0811a0800d3f001634800acbcf58022a2d855400364d5b08000a0811bfd00014480a819350c0110080091d07864c80342859b4001e280f80009008017b3007f20805a02d45c001a0a9b2d700000880400800d793495788024080c9b5005df0808c0a37a8002841df78000611e6bc006cd2987c00141782f400841f601c00580882a3b00005486c80b3fbc00180800fa702b33c8016,
  0x8005110800737002e9d004c0800acf00d86c81e62669e801fe08e32bb00003c8036080030500cae080b0080006502e4008046080025f5e5a74801e08001fddc3098812c08012710014a082ba080886700022c808e080006b08004070456f1000e080151f00214c808208018eb0053d0803201abcc0018b3893c002a08001cf00cc8880828201f40026081a4c100176880180804c5700d0b8802e08002f90069fc8036080150517be00800811ff30005a0de31400900d634c002402920c0018080076dd50efc80d60801139029f8880a40802fcf007270808acff9f4003408000ef080013d0833ad02f40800d690014ac803c081684900168c814a3e61c000f0080009719dee080481a6670000ea33fe4001804170400360a84e4f00000880424b7b0400281e8db400420806193025140804a60028c0006080acbd0045a0804203b8e400185a553400586a45bc007a1ed088002408099fb001b808018,
  0x8005ad00b0d0808a478c4400121a1648002c08005b3003320805a0811a5f0018448060052a44008e080ab4d001bf0812811ee40000402c9b800020803b9b00064c80189d77ac000a08e22bf000030801a0801f0d13679c808208005db00c2e8801208378230001d4816408033f100070c8010080383500c2ac800e09afe510000108006019d6c003a080399101ef9081e208005a703775482f815734401beaba2200004084279f0000d8800e38b96c00460809cc1007dd0802a02efa400ae080804b000600801e14118c006803df94007201bef0002e04e63c002408db14f00002480d23438d8006008002390b68c8802a08002ab00c4d48080080ee4000a19afa0008408006c5a961588012080a39f0008ac80d49cca9c00061b5740000c1605f80004080024b173a6080080800989687fd0802a08003130142c480040805f650212ac80d208016070101108032,
  0x8000133e819080040231d800b40803ec302aea080ce03d4b4000c0acad400160805f9501b24080300226e0006208019db075ea4801208001d30284a8802a0571fc000a652c5000120858a8f0002f4801808005110b126482363e545002f4082941f00041880040800b2900cde08036ac0a7c002a080281f0011a080320802051016a9c804e080e761000220808474a5f800d60789e400ba08626770000d8803850f078000a85b6b40044069bb4002a0800c2542e708808a1d728c00060800e7d0036f881b44f65f0006608008830038dc80022fa340004008adc830000c0800c0800277509cb880144da58000340804633040098806209880ff00001480040995d3100000c86121499b8002c047c50001e05c5fc0006080351d002df8800c0838cd70000508096080152b003dcc805a0a1630005a08011390077ec801e23c4e0005a67b074005e,
  0x8008f50bb77c80566a6f10009a0803001098a3c801a22167800d2086c31700002c80100804d9501d39480d4083898100004480b202b188028201cb3c00d20334b000021f0304004c133c740036096808f000018801208037d5000ffc80060cc708003e080065b17c5b4806c038ec400425f50c000cc47f37800ae1bd69c00c60800ed501c0c080de08020ff0015ac80d80800107080085d01078d0226097b54900001880320800f1700349c803408013ed16326c80140947559000014800a08005e7020580808610a53c006a105ae0008a081473d001974800c0803b7b05418c80480a3d50b00000c80b008009ef1e1db482620e01c001a00810e1f001780801c0806139000318801e07896c008a082938003c08003550d54808002485a64007815e11c001e47b750002e080020b00a824800e08004810035f88184080021d041eb081b2024ca40100080079f04383c806e,
  0x808dd30115b481320c076000120803a15007c7c80280801de10027b48002080919d003bd88004080080588cfe080260bb18c00e408034550004c4c012107678007033fd3800660801af3000f6c802a094d8800a80800a7bd2145880a808013ff03e8c8801806535800560c047c00e408001b1080024b024c9500340800241475a7c805a04d9b8003026d7f800d808033a302e5d8810823c7480096022e54001e03dd40003201fec4001689d690003e086f8db000034806612b0c8021008040bd017788836408011c5185880800eb3f8ac0018085cdad00002c809a08001bb0800295035a010002075394011e293c40005c08004bd92814880600828f5b000238806008008ef0d51a8800a080037101152c800801f8ac003413c014002602d0d00064081544f0003a8824e2442c4002e0804b770006f080c008016bd003b10801e0233ac003c44b77c0030,
  0x8d9c99000018802a08005a703b28c80cc08006c55a7b6c80060802c35001740819e08035c300243c82760800a616743e88168528d3802d60809517000c3c80564dbbb00048080207d00ffe0800c08007790b8028801201fc6c000c080170f00790c8058080052f0052d4803e08062a5002aa0806a080157d0073148008b006d400040802c0f002934804e08012d10046c8800808005a71d52c8803c8894300048089bc0012a0a0a0d700000c84dc0842ee30002848010034bb400382f7dc400460c08b80018269808001a0334e40018080bf71000194805e0801d3f088008806242b56c0034130c5c005c0806bbf01b3ec8006080110500e0d8801608005cb00bc94815008054410078248132081f9bd0002e8810203a47c005005555c004e0800b89028ac8800a18011401f408002835fee5c8174080083301b9c4800c087e4b700010c803a0800ae506d788806e080446500a8748046081ee9500027081a6,
  0x655c04006408007c30033b4800208006410bd8a8809408001510e5c808164080ca0700521885742b8db000027485ac001028faf400180801b41006fe480ba94dda800540801615001020802a0802e03000da4810808006230040bc800c080012501881c808c082dfc001e0621100090508c300012080384b000484800608b46d300004080100800f530040208008080109327355080ee08018eb02d4748036080ecc9003708800805e0b80006080b1790019cc80843feb8400541faf4400100317f4000e080157f000bc0806c0d48e80010081c049000558817601bafc05a0080570700aad480d8028664004809b8f09000014800a080004308000651f0159005408002410e0ee0806215f82c002e08021c7002880800e0803c53001364803008010c90073dc8012080205f013a20808e08b329700003c801804829400ae08297b500091880c008001af0d6b78809e08048ef000724801e08003770655c08004,
  0x3b6bc0348be9364036c08041090003ac80040bad5c000e04370800040800d554421d0803808058ff002ae0802208018e501da84804e0468c0001202e1c4007e0820485000660804e0a55940030080156b00c24c801e0800a93003228800e080079f64882480463405c0000809c0d0003a080e9b90003fc802602e1b0000408049ab004458802a020d9c002c15802c002808011a500138c80200800133080025706593d00400802441000a2c80444aa28c001c0aa424004e0dcad00042080db85000cfc807208006bb4f1bf880ce02d2a4001cb71af400a89cc69c04380816f9d00030c81623e0eb0015e27d8ec0088080092b031e0c80124eaaa0006e0635e4005e080002b24e958803c080065b0530d0800208b7f370000a4800408060d9008694808c0800409d45d248018140bb4000a08002656951d8800208054d1024fc4800601fd380012,
  0x801709001050802008007f71ab630807e4c3a9c017e0e7a0801280e62e8001e080032929fe2480640f5c34007a0802d49000eb08004081159300343880120e75dc00620800a6709c9a0800a0802fed0021fc805c08001a307b7cc8016080368b0004c880620800455122f5c8156080164f0097e8805a02e064027a680bb00402a56a7400060800f31030840800c0801145028128805a08002590510e4826c16537c000632461000160819b25000e4c8008a21d0c000619e368004c0800883062bb08044dc3108001009f5b8004e081a7af000c0c8084080026b00b0c48074a2191c004008194e90000fc80500823c110001e4802e080002508006550c4e01001e08135310035ac802608001af00ddc8805aa08844001608211d500043880541bbf10001a08053ab00053c803c080002f050d5c800408001190d7274803808002410068ec80fa31a08801340800815006d30801808034f10343c081ce,
  0x53884000a0914769000030801a080183b021e9c803c38d85c005a07afb00084080118d001a6880460800eb9012354816a080074b38225880460806a3700ce648164796c6c00160802beb0010688084080a7ed00990080200808923006c408030852e20002a08003fd08004a90069950028380f340042023d48009008234c7000f188068094c8800fc0838aa7000050808208494c500003c805c08002ab1c96f4821a080120d167e2081d6d80af400540841b7900007c804608717b30001808054025ab8012601f29c0222080092b008cb880b688b79c0018080238f004b94802203f8280036080013d014ae4805a08193e10000d8805a09ad64005624c788000a08011a711d9cc80020800c5f0032f08070025a1000080816c87002c60800a92d90c005c1e2b4c0060192b24003c08000ef080015d02ebd500ba08002a10d94388096591fac004220f4680136080009708001a528826502be,
  0x8001b12e14a4808403448400fa028c3802d22a29b4000401f1dc003ccba474003808039b3000434800a08006c5092a00801a08031a9000a64803620aaa0003a80db6400020208b80004080d9eb0013e080184bb7f0009eb95ba4000a080033b01c7a08116bb777400c4061d7c00062fb02000140810e65000208804808024190365188258080083f06ae98820825c098006e0800f1701aecc80a2080060d03d3a880a008d90cd000048805a0800985004ee480a4080042700a88c804c09e2f2f00000c80060801b590129a8803c080004907a8508026081c0450000ec802e080115f0021a880380800d1f6cc488803c0cb3e000b40f5618029802cc58000608866ed00003c801e08007cf795540801e0800fbb0066e4800c080086997d1fc800805e40c00301b0434008e0531600030080440b00f300805c080374f01a60881540817a8b0010e0820a0800ac166066c8014,
  0x70bbbc00420800773005278807c08010f100e130805a0474cc00b403099c0032b62f3000b208006d91cf0d4803c08028490005dc802a080570b005e208206080728f000424816c0849e370001ec801e1f224001820401b400ee080438d009120801a074704001e080298f01d9f08078032c00001208074e10001e4800a8d36d800060845f1700009c80ae080052f0332a0801a8bcb74011e12399001580805e9f0022c0804c56ee7800185d2dd801d0376be8007630cfb4006808443210000bc805a110d68007e08000a308000e903e4050408082474b0001dc80640f687c0060695454000c080c71900099c800c06cd140020080ba550024dc801005229c00180800b2d007e6c80060800d81002c8881f405366000300801327003c408042080020900799480362cdcd00036083d06f00050c814208008ef00f12080bc08028d501a54882bc08000e903aef08026,
  0x8006cd0631ec800608057ef00097880fe42bfa400ca0801b41117948800e6edd8400d2080de29000cc8803a08012c1048dd4808c08011a51c58ec822c080013302f4e48228080052f098b5c800ec9f7d8005e0800a9f001f5c80b608006c5004ab08094149a18001a85c32400641658940036080ee4f0051c0800c08011ef00205880260802cef00538c81b43ed45c010a08000119c982080280352500008044a800006190ea4002404360c00340813d830005c4801a0313f000060c8c5230000048190044f7c015e3c68f8004c08005ad03fb1081e2081503d00185c804e08000a717e49082ee20afbc0070085e54001a080c029009d40801069e9a00012081140b00072c806e080cb090008e0803a0800a21014e74802a1195c8006008001f708006f7008aa90128081744f00024880640802a6b001b00818c08002f50c0eb880bc5d51d000600893b15000070801008002d708b2908002,
  0x80096b34596c801a0800c110e08a0806a08002a10099cc8036b6c0a0001e0ab8dc001a059410004c090d0800ea083ea4100008480300812be90001ec81825308a000a00801ead03e2208230120b00001e080428300082480040807b1d0006b4809e08003291f3d80811801ec300170080025108002d7047a71001e01bdac0270080118113be8c804c0837a0900006c80060259b00080104110000a654bac000608926fb0000308018080125301bae08006081191b00141c80b6035318007208493f700007c800a07203000c208004cd055da480067016e0005808380b9000630808c084ab8007e09fe240232080c487000708809008018e5003eb8810408059f5006670827601c1b4001829a0dc020e08130270005e8800e0c501400ac0806f850006cc804e08009710022f88002080008908001bb05a105000a142710001208003fb046284802c08e48a100002c801c08002dd8af1ec806c,
  0x80476f008cf080ca092ae400020800bf503cc288004080067f008b50809808001af3c3520803695e27c009c0800347020d8c80fa080266f0b2f988078081cec700070885e86bf2c800b470566000080800ffb55ded08078080b7470046a0806608b6ac002e7e670800481a58d8002a03e22c002a315c0000086b5250004c0808587000c488098080018d04bf288048158d68003c0800259007220805a0804a39001e94806a12cb88005ca3282000043b52780014095e90000674d1b4000c080dbcb00388c80062ca2800042080b14100034c80ea14ca380270080629b01d07880460977e1d00000c823c1c51ac003008051a30005d480d221074002d0098a55f00002080280f2910003c0bf0e800066699e400865ee94000700801c450461a080300836427000180804ec79b9c0008093381300002c801e08000a308000e3a347690022,
  0x8003c7049f70838209a26c006e08029ab002d10800c080cbe9004ad880ae08009490fb50c80240839a150000dc802808003b900ae248012080102b001500803ed29c2c00280800cf73d3e0c803e0804c2d000718803a2ace34003c080028700650480120421680018766098003c080616f003600801a0711f40010104ae4002408000fb1410cc80020802135002f6081140b7b4800900805b87019bf8836c0eb54004480314d001140812409000528803c0802653003b10800e103214000a080441702322080e0056320000408070cf00fa08800601e51c001a09e4f8b0000088028081ac8004a06c44c0040cedf0c000c03306c00140800c610019ac801c0525cc002a318c78000647c91c003008006bb03720c80500804897000ed4803c080128f227d1c802a097c70001808086cf011b60803a080023900db84805008044d7020174800608c9ab70000808048,
  0x7ac1480006081f24000e0829ca10002b08072205384000608002c5027320806c051cc8003408008530084608126034d1c01d6023798046c05e830002c080004f68dc988054080d0330017f0804c09db180006086d3a900003c802608001070127608024080074b007b088114054830001e080018d00d03480300c49fc005e246d3800149a0bb000780804e2b0017008052081bfa100009c809c08000e502583c8008080010100f19c804608001cf0800305035da900544e05a000c6080b91b007bfc800c033bdc001411bc04001c08717ad00003c80080800dfd002f5c801e476510004808000d308001e712a701012c02a6e8001802ade8002838adf80054080f107000180801e02dc54006802652400b40805aa3000a7c808808146650020f484140a18a40062,
]

theorem S0 : RSFrame.seg 52065409000000 52065409997440 0x410414104114515115501154505141414514554510545145145140155545114545144145555555541045555545515554115555545555451054411555145515155554145155555554555514555455544515145551405555155555515555514555555555545155545145555554155555145555555554545555415555544555555555155515555544554545555155555555545555545155111555155555555515515145555555555554555555555514555555555555555155555555145515554555155555555545145555555155555515555545555555155555505554555155555145555555555455545515555555555145555555555555544555555555555555555455514545145515555154555145545555505554555555555555555515155155555555555555555155155555555555554515555515555555555555515555555555555555554555555555555555544155555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065408991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52065409000000 52065410000000 52065409997440 0x410414104114515115501154505141414514554510545145145140155545114545144145555555541045555545515554115555545555451054411555145515155554145155555554555514555455544515145551405555155555515555514555555555545155545145555554155555145555555554545555415555544555555555155515555544554545555155555555545555545155111555155555555515515145555555555554555555555514555555555555555155555555145515554555155555555545145555555155555515555545555555155555505554555155555145555555555455545515555555555145555555555555544555555555555555555455514545145515555154555145545555505554555555555555555515155155555555555555555155155555555555554515555515555555555555515555555555555555554555555555555555544155555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065409 * 1000000 ≤ n → n < 52065410 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065409000000 52065408991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065409 <= b) (hhi : b < 52065410) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065409 52065410 RSData.cov b hb hlo hhi
