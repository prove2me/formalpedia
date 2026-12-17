-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065436
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:41.629173+00:00
-- url     : https://prove2.me/submissions/9f136225-086f-4da6-bc09-db23dad12fcd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065436. Every even n in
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
  0x8002ab03fb40802433b7d8004a032ffc00420800ffb1bf9e0805a08004190b7b9c80306493c40022642138003e022f0c000608002e3025d0080ac08436df0001388020a782e8003a0800a570049a480082de4d400580824fd30009fc802a0808f530001e0806c090142900001880540833dff000120800608021b5032844800e19f83800f0046f1800e20514ec007430004c0658080038f00d56c826c0ce3fc00880830ac001a3b6d20000c5d10e8001208013d50debd4800a0801381003750800e082b073000824801c01a034000c22aacc00422cd8a0002c24caa8001c08a15bb0000908012080041b00d0d480480834ff90005c4801e080015b061c2080120802ee701fb6c801e209f400002d86a0c001e0800167d60280807e7dd1e4000402e17c006e0801723028c60805a217f6c003c0800a3101111c801276dbd0162c,
  0x95d9cc000e08000ad057f50806c0804a03000a48801208003fd006c34801c08009077fc5b4809801a9b400480ba6555000004801608005950039f084020928ec01680fa5b403fe0806901001d20804ed297cc000c02c50c00100805ffb01251c804a080058fbddd48800a08004c703489c80123e36400080023a400028092850000213bd340054080ddfb002104801e0baef8001c080334106ea908020037b7000180800f590a51a0804c08000adaa66b8804a03452c0070080438d05175c80840c44c400620803b2d0177c880120804789018a1c802e01d6e800680819de10005a8808808001f700dba880242300a000c80802077000730802a62692c007608006830f1b308008047300002408000fb0132f880460800139089c64807208a468007830da28066808154d5000308807e0bdea4013062ad44003208009a3004ac8805208271c0072,
  0xe01e8016e080003b05ec7c8036080fe7b0004708738a79e6000de4f717c00100a52940020522c8c001c08001a512c74480020407780088036978001e06f0b4002c05435c003a08003ad3b18708036083c2e100006c8036080099b002b08803c0807255004aa08020082952b00082080480801e95001d30801609a50c00123a788000a8080d50b003750801e08026dd002a6c801202cfd0001e1cf70400680381f400109322bc000c0800bcb00ddf48008080a94300347c804637341000381e7e80001c044508008a760a34000e029438004624a62c044c080cd970004048244082351b00006c804448e6fc00100801f51034a04800e082e42700006880160fe28c000826a9c4003a080341b083a1880260800a6f0a3bd4803608000f104c3c080462c00dc00502a9ea4003a0803bff0010e0800c0800ce50028f8804e,
  0x18d134000e0837f8006a08001910a2bac802a080c7f90002a080120800623004fec80140815c310019dc804e04c9e80054080a3090002b0803408713cf0000a8803c04ebd0004208000c1062f348014bef924001608002a100b1d88014084571f00011080580800043080006b17cdc100260800aed033fd4802e080013700cd3880060800511a3a03480260801f670fac40802e080c3ad00075c80d20800fd9001440801e19adb40036082decb000138801ec6846c00fe080637d0012e083be54333c022e55f6c800ea513b1c01d4023c1c000208003e505ae08807e08008bf004964804608000a3063180801408ce780016080006b46eccc802a080043f0394c880480800199020cb8803c0845db1000210802620a02c000c0801b7f0018d48030080014b04571c8016080011b080017b0c6ae100929d6d2c00180f9f9400181fd85400466ed2d0001e0809dc3005e2c80981da0c400cc080326b0348a4805a,
  0x67944026a0800355017dc0821e0801b831375cc80fa080032923b590824e695834003607d3180046080188f0043ec806e278860001c080033700724880061779e400020801dc5019f288094494cd000aa0802a01007fc480165576700096ac298400140803ed705d4e4805a0803191005938801c080017b0147f080240937f8004a7016b40016080026904738880320234c4013e080269b0c147882800800eb9002ad8805415c420003806a7b0005a0801a870b1b2c8016080033d080045500ad71001e08bca4003e08000ad0199188064027d5000061c2c2400020801a3501b580801c08169570001f880020fcc740058080078b41af8480b608004c7040fd880580803ec502362880c00800b891abd288008cb00a8005a0801f1b000e2c80fc08166bd000d84803c18095c0520085661b000084836808066d100092c80100803f8b00111c800201a39000429aa66c0034,
  0x804fa50062708096080246b000f3c81343efdf400d608003f1073170801a3b07dc00ba080309103de88804e3980240046305a000002080364d0442fc80400813f61000264802a08000670d2168801808004070cdbd880183f46080014080dc750005e0803408075b501a7488044136090003604a9cc004208002590ade40800608000e502942c810c080f3d1001014803c061b9c00440805f6301311484ce080004308000bf05320103900800b5711b12080580ae150004484a8e80078065c38003c08093b5000440800a0800fef007c2c8032088590f000068804c1be7300024080138b0898c8800c05caf0002a080013705c73cc07817b4c40038386b0c002808000df015aa480480800eef19de2c801a08257bd0004e880a008008dd14a1c8801a080061fb9227c800a080010104a5808056080044901e58c80040a269bb00000c800ebe9430000a08056830046ec802a1dc74800360800e87024f0c8024,
  0x8001f700f6e0803a0812aff00014480a2080006d04012880506f78b800340801f1b00102080440802f4b02ac3880180803109000b48805e0809da500a0a480720510d8002606f1e4005208ab28001e0800b3f01620c809208001b139def881da52d55403c608005fb00611881aa080b3e10001c4809c08001c108004ff008ee5000c0c62635000004800a080937300240080a80800119990b10800c166938000809bac80028080009508002f5024f190002106264003a09894000624fedc4002845362400480801a5100b2d4803633f5d0001eb051dc004a02722000340800f0d0072d8805408037070403b0805408001c108005e700dd29003c082cef900009080a2083951d0000b4800c02db9400240803e0f00ad4c80140807b7100676c803c027c74002a080299b000e38800a08026350362f4841a08006c5041cd0806608000e503df44800c08020c3016b6c804e080337908c970800cb64078007e08000490659648096,
  0x1285ec004e15bc8802582c75b800de80c364032661600000101c72e0003c08003f1015438800e052ab4003608001510a16208010080060d0117c0801a080233304831c8186089f931000080816c1e2718012e1fe424000c6393c4000a08064270263a0804488b7d8008208102fd00012c8032080224f0023f080a02d6f900050b01cb000220800e7503009c80500802c8104384c80c40800eed035d548084082e3fd00020481ac0b3e34004608000b3317ce880180800e3b051c7880680a301f5000008810e06364c03c0027964004833cd0401420f8a780188081e84b000ef8804608004cf0398f4804288f248005a8bafc40026080247f002338800608003d1028b64802208021d70421c8805a07569c00240803ca70155dc800608027e3001d108078124260002a080017f0141848006080044f009180800208002e7005884808a08018fd0009288084,
  0x1d2d28028e03c354008a0806341000ca8800262075c00120800b518410c08040080025f192b40836c0801c2b046de88018023b9800a425ca5000100aef3000240801e3d0075a880082f18d80006082f87f00004c805a0a33d8f000008801207f0ac00100801247008bbc806e5738f800180803833001eb8804e0800a9f004e5c8030081384300214c80060800e2707b86080106a6440005c42d6d803ee08d3cf300002484580e6d3400c047348c000608004a301a0b080420d7e6c000a08017e9008e98804e27e4840038080510b001b2c80340866e0500012c803608001330800257054739004219e89400183c888c001a08000d3080045d014f5100180800ce301d7a08028672ab0000e08005f3722e7c804c080e61b000234805a693b5800420225240008085f7610000c4807c08000e308001eb19980d000808001bb763694806c08079cf000e14801e080b08d000ae880101001e80102,
  0x80da77002f8480240802c23006d0c807208000e301f7a8801c0800e9b0026708002086bad1000094806c03db1c0076080769f0003a8804a042cdc00060800dcd017b4880fc0230f0002a0800d03002dbc80d0080455300396c808005f98400040800acf004cbc80740818b1d000b9c806a080023b08004e100abd9004e035a9c001408021d7049dbc80421a67d0003c132a78005e080496901173c817002074c03a60804f870003f08014080c7e1006e98801c0a89f000de22b714002c08005ab03191c804208002651012a880648e8ab0002c1f56b800b4080ac930003508022081125d0009fc80f208089270024f880d20807bb300e5cc80060800c61009ad88012080ca93000784800402c51400bc080049d005b7c80b428eca40028081a99500012c80480bb7dc0006082e00004a08f954d00001c804c08002d72ed0348192080567100537080720800fe90013bc8030080338300ea3c809c0ff6fc010e,
  0xb731700034703fc80012080065b197fc4803e080063d00cd2880d20801fe700779c807868e4bc013e0b2519b0000088516cfa8dc000c08011ab00c17c802e71fbc800366f05ac002434347c00840801d6300407480120801d5d037c38806602574c001204fb18001a656a8c0006097fa8b000028803408145f3001f808042d5b6f400420800905009eb880140800ed50042b080068a9404009a0815d9d001d70803008001eb0123f080122ce494004a0806fd3000218805a0f466c010c080067918bc34808a069ac800264e7174000c05edbc004e08000c1366658855005c3e80018080074f25db3882880800a7b0b6508800e080491f003fc4801209fd081000008802808001d302a2e88020d289c8000608027530015a480360801db700187080040a67b8009808007cf4268c8800cbdece00016080195b0c4314801a01b1c0003a080d7a7004314802c,
  0x809faf00036c81b2d14c080198080006d5e4bd8801c1c0860008608011f5002c14803c10e16c006c08036ad0006048052080061f4dfe20802a080008b019b6c8006042180001e08c9a0100003c80a8080438b000d1480320800025565b50811a08005650445fc81f208012231ba88880160805c4d0016bc80480649a400b0c8215400100800a7f0038ac80600350340002087f30300008880a62393c4000602b1a000ae0801e890eb23c800208000b3038540800408003592fe12880500e8b58000a13820400248eb2dc002a08002b3106b1881b00806e890024a88266080dc5100016c80d20804ffd00096880600801b47078cb88012080493d003bfc803a08000a71386c08018080094924de30800e02d8540034080201d0017ac804a0801c33071ed8805801f038002619c3dc00ca081a219000318808c0806193002b108078613ea00076080733d00210c8036080017f0a0b7880060800b993edd5c8026,
  0x1785d80636080088301c70480060800f312772c080023423a400280801c09019efc801a260078007e53f8e4000408016330906248002057710005e080058101f4c4805008107a1000704801e08002c503f118800408089570021f0803e0800fd15ecf7c8058080107b002afc80027d9ce0001c0869e71000138807e08041590016748146085988d0000a080300800f4f3feb408054080b8cd00878880240816f0f000f108090081437b002ab0804c080047f4ba33880660800ae50206ac80960800dff0a91a0804e080065551645c80140eb6b4002a6da588000ca716d0007e0800d5500a81c80040db87c00840f3c84008627ce380072020b5402ce0800679121b7880800a766800f00f7108000608b02a300002c80820827c9d000198800603483c003c08000d301fcd48018080028d30c8f48018019b0c000e8f313800ca5b71b400262bd998001e08020890066f48010,
  0x8000e3027a208024d5b328006e03c76400c408006a1046bfc804408009770453dc80060596e001540808851001f088086081f2a10001648204080df85003a7c80ba5fe2b002b8080046300b5408034be89d8015201ab1c00300808fd500506c804608063c5003888800c081d3b90000f0801e06dca4001408065110235b4808208002090a1dd8802a0827f9d00018c80020998113000010808808006110c40e080180c10b000065920a400660800161010ae88014080138122a390801c080184d0026e8800c0800c91050b208008100002b75fdf0800a086a240030395334003c17b3ec0066080134f090948804a4f4ec40022080d2e900024080540803653000be880140baf5000b20309e4001e0800821101fd0805408152050005e8801208ace4002a08004cf0060f08024307ed800027ad2240282066ce0006a519654004e0800029080003508dd51006608075eb004e0c8036,
  0x801237005ff483060e446801d40800d1f0e10f0800208000df0ca87480cacbbf98004204e264000e0800e4b00ea28801e081281100023c8046080020b1c68f0801a08267670004c4801e086d85f0000a080360837c9d00011c801808001a51e8bf4801008000c70212948014045004000a01fed8007802527800c80806fa30081b880600940359000028803c033c700048087279d000020804e03f0ac00460d45f80066080df4b000a44809e0867d23000190802a0802cb3002e84804e0800097a7120080180801c990120d0800a09a8feb00000c808608000ad41545080280e56e00068081e5350000d080960846cff0000c4803009712ad0000148082080004f08000c105190105d60eac3c00a40c4caa1000004802e02d27000060800049054aec801202ef80005c080afd50002f88048080489b0003288006080015b266b7c80240813faf0003dc801e07590800300801b3b000c9880ca08002090080648068082db890006448022,
  0x82751d000078800c08036d1001a708014d49ea8001e0db2fc00280800425007c2c80242aed6c00f608bd70d000018801ebad47c0038035c3c00340802fc3058044802a01d7c0009e088fe1300001c800a3adbb00020080026501d8f0800a44c7fc0014081159d0001648004091fd400540a37f4000c2bd214002608001df0237e0804c0801a8702434882a83c06f801b01357b802440801c8d035250804e08007d30b2fbc803208000bf01ae70805204b744002a08011fb005c28800c082337d00048080ba925a7c026c08002f5102d54801209a690000613710400dc08000a71f9ee480128e5c48005a08002d7bfd5ac803e08003c70189b880a606345c000c08003710073d4801a0801159001c6080065ff02c002404e41c0012080125f0029d8805eb51c94001a0d20f800f4042930006608011c500540c80f869da240268,
  0x80061105deb4806608021e9009d30804608029d500bd9c8036027198002c0801093011ce0802a5d410c0096069460003002da40004008040bd000540807408017cb0009e88016080074ba5594c806e059fb000cc0e05a800ee072e64006c0802327015d74820608014a12090c882c8080004908000ad84db1900124e3abc005c03d414003a10573800200800301080078b005de9005e086eaf70000cc8030080acf100087c80d2080013912028880d83eae28000e15b564004e0810aa5002d50800a04608c0044080159b00d0c48048080010d0134fc805a26953001020bd80c0006084b5390000408010080003d2954a080a80800b8d003270802408013930020288038075a58000aa0305c00660d4958001a08494a100025481560800e751204a8837e4477cc021c6718cc0180736fdc0052241800003608014cb00282c806008018b3000bf4801e2a59b80078,
  0x57544001208163f100012880060801349108a7c80ae3e0000000c032ca8002a080017b080025703fa9d002e029ef800e697dfbc0046082db8d00006080900803a63000540801e67a274017c55fe8c024c08000bf4c5c3480be080019908001bb0542b9003cc39600017008009eb0484a080060801b2503fac4807622ba0801d60804fff0042148016080d30008604ac3c007e0802d0703e7e8809c080005908002332f1e310016022c5c0048031224001e04960800b4d39650001a080029558627c80340800d3d00456c8044b4260c019c0811381000b3483321b0cb000362ebe9c00302c183c006008942c10000bc804808fda6900001481c00806241000bdc80d80808eff0022a4800e082e44d0000b88010080060d02f358805408001af0207c0802a0802507003cb4800c0eada40074030ba400ea08007f705d0f8808202dcfc00560fe198005aa2c6c4003c,
  0x384e8004c08da42f000030800c0c6b8800a40803b11000e908010080005308000670a29910032080072700da5c8094083fe810000fc801803345c0042080269f00129081e012ced000b6080022d4b0c1c803a0800265006150802a0842b2900012c805c5918b40034141f0c03140801bbf0030a480280802a83001d94803e52b4d8001e04885400360801a210022a0811208000bf01ac64804e0803d2100492080080837df50001f080240800d21006a88804c0863a070000f08030081dd59001a10801a313ce400ae0ea7c00046080188500a3a4811408002c511b83c80320800ef90013b880123bd604000a080438d02f2508020080eeab005d1080a0080262700f8d0803808029ed04510080b823c97004c80800e5d001200807a08040f9002684807009db3c003c1102a401a0082be79000814807e1751a8000a06d41c004e01ab9800140802e33004ca080280610b000480801f0f10b240801a,
  0x801e0700a5b480c0cbc5ec000807466c00300804dc9002e8480dc046e3c000608001b1038010800e08001b701ca44804010c4ac00260800d8b01245880040800a81010b00804a10cf3c002a0800095021fe8812008008ddc0dbc880f0080d7cb0070b883b8041118003608001b700c45c801e08001250cb6a080080802429002a708012080664d00116c803a0803983001818804a08013df11e1d482e2cff3a000341510c8003c080016f061e0080da0800943027574807c080357700060c80080743bc004c080128f0095648072080008908004a90260590066b2a13c0006032190003e372f8c003a0800043080014b05640100da080137b0049dc8022080214101774880260803865005294812a3364c80056080228700169c832a409ac80300076888003a080025f08002e701f8250044ca2b54002424e83c004e08703f30000588046076c44000c959a240024080bae30035ac824e07c100000c,
  0x53d3400d0080006d092bbc802a08048f700328880121b7704001e080e135000168803e08047cb0014cc80060214f000de096d34001e11e748002a72b56c014a76a770011a0f023c04ea02b9c800080804e8501673880460710ac006810a7f400069b54b000ae47e40c0010080092b02dbf480200803a2700cc948052d38b100006080103f082e24802a70d8500026080040952f7ec801c01adb4000c08009237dd264805001ec94016608cdeb300001881aa080055d70ef9c801e0803d1f03ae788032081a8f9001b8c80120807019003c708076080346d0248c4807a08000b3bf1890806408000fb043b7880ba023c7c002c05e2bc002a75e738003c865db0057c2dc47800180812b3f000608800a084339d0005348044397484005e08010033d0410804292dbdc001e080bc33003cf0801408001990133a881cc08001b708ee908186,
  0x839c4100041c8006080298f0243b880104882f80008055b28002208388c003054d65c002a0b07f0001209773400020813d050001e8805808007db0c7a8881340801237093bf080ca137b4402ee3971a0013a0d63cc00f0080269f0d702c81da0804c4b01e6e880400800ac100613880326310e400302dfc44003408026dd019cec802408002f51d44d48096921df800364709c4005608017f5002420800c095858000a0204cc001408327e30001cc802832a03c00cc080148d028d9480120480c00080080229106c5c08186084cebb0000648120476bcc02fa0800a21be7a80812a080050907d97c80a20800f431a0ec8800c080bf4d00051080a2080058f108474806e0803df30132d0801008027950467d080544c1c5800060b546400080800d7936fe8c8106080005906b94080028c9af40016080e1590003908132080950900e6dc8102769b18000e,
  0x802e79001d808028080014b01a7f0800e0800aab03e05c80283418ec00080801079001964800a95196000b607beec000a08008150038a0804e0800f9525b1ec80da0800e75025450805a08001cf05e48c8426081e4a30001908108080e6110004c0802408000df01a06880120804d59005614803cc5e604002208001f738f2c88012080067f566544800c080548f01254c801e08002595f7420802ad64f7c00060201c0000c080e53700019880c0080010da98138802c029b10002a729ebc00820314e802a603144c00b4021dec0002080010d08001eb03fac1004e01a32c002408090af0004b4800a0800b9b00181880080ad4e8001c0800511007f8080cc309d98001e0800b99012b94841a022d2801b60800ddb0490a480381d6e54000a175f08003883a938001208007450332a48024082909300005c8016045d800062042794000c0806d930003348018080146f0231348018,
  0x80151f0224c4800c080095f00393c80242bb4d402d82abaf403f6029b88015601d1ec00240800443032dd4800a08020ff102fc0803c0800d872bb3a880120800f31002eec80068151a80078735a9800924320c400960818df70000c8801608016a900930c802454b8ec000e08007736a197881240851553000180800e31d76400100801d95000f0c80060805b1900f168808c0800d2d0334a0801608017f51fb4ec800809c459100001480162c9a78000808001a507073880340b33400024080312700a4588048915348006c080094f685cb0801a747acc00040802fab0174cc83720805aef000870808c08003fb006ec8809a0d419c02e2287e200042080036d0158f4803c080127d00ee8c8092c70dc0006c080051b01f0d8800c081fc0300007080900812c950012b080400800653050bb0811002509000220b33dc00660801655065b8080020cc1b7b0000048060080af5700104c801e,
  0x800185035cac800e030eb000d0065c7000800cfd7001b0221410012002153001aa08021e90692a480220800f4f0193f880cc08000170a2000808008000df080026b081101001c10b8b8000e03ed44000c080074b003c74803c0800cb50057ec803c90d5c400ee0803497001a28804208070cf00027c800c093c2400f00801c73010a0481526bfbd8000a080065305c394802a4e3cc000b470d988002a1b8634020008007790066f4803c02508400183d0024001608009ad38d5108020a5b570007808009fd002780820a0808af5000acc800435d1ec02c63e97f80040080e39f007458802008f99a9000038806c0f79c0006a064c5c001408029e3003a648042a5e0c00046080626500122480080808023000364803a080046901d970802a080006b02c604813208004eb01b318806808005090db3288084080062b00b7e08010189c000080080356f006d00805e,
  0x81a6d700081080fe03520c007e25da580004081f139000d50802008000e313a7b080420800e5d075fbc81fe7f3a50032e1caae4003037d88c004e08002ab06e118813e7d60dc010a080538101ffa8800a0809af7004eb4807e2076780008144c580006080090702d0ec804608003a90056d0811c4de7a800106216480018080357b012e2880200853f690000c88064080000b23730080140806c35001dd880a005dd68002605e6fc002a0867625000028801e085ee3100008c800c643904004608030d702b218803883325801f008000430800185048e5902d89733e8009407c830007211e44c00180556d4003e080067f02eae08046080c88100263480a206b010001e0625ec0014028544001c77abdc001402b6c40072092c78005a0800557033d6c80301000133060704801e525748002e080177b01092c8050080265900244c8208,
  0x1ae3440122133750000c0801c73001088800603db94000c0e4184006685eda8001008005c906d3f880440826c33000080802208001eb17d21c803208111ad00125880480806731001c18833408067810017a080bc20a6f800a2080048b021a3c809a0800a75029970805a080107300516c800608013070217b0806008008bd006630802a0800049080013704a2750020033f9400280801ba7013cd4807e08000170de5d0803c08014b70c8f288032083952f0000dc805a10e500009a1de70401200bf94c02a6080157d069b40809808006f700467080760dee7c00ea08003b9096e7080387a5120001208002bd0067c4802a080247d0121888036393874001e08019ed003f408042080c317000b2c80ac0804031004dac83184cf59c001408019ab0042c480180804f3f00097c801e08000f1080058f01d4a100060806065002ee4800408007c3ac0164800c0802f4b02f3dc80326d9cf0000c193e28002a26bff4009a,
  0x806b9f01e804813e27bcd001080444c00006086e5f30000b4804a9f27e000120473d4001e080004908000df87c041003c080085100626880780273c803f464a310016e11493c011a30222000243d285800386ce6a8006041fde8004e4ac23c00d2080040f0b0e488042bc9a2c01327b1240001c306d9800b60802e1f017f0c803c11e4b4000c044fec00a63d9ec0001a0802bf3000c7c802e08001850deb708048cb81a0000c03325800720801f4b00aa04807456fb8400d076af0400d4a5f724019008064c9008cc482c00802d65035a2c8112080051100765080d4059828001009391800e4086ecf50000608090080106903780080320819787001c04803008002514e62a4800a08ce63b000078803008002b308004a3007fc900840800b8d11c4c0805c706dd8001601ddfc00080496cc001e08085b700bdd0838e,
  0x800af30016808054080062b85a7488018085a580014336880007e08002230520cc800a2f70900074143f980036069afc003a0800061080018d1f3c090006081e757000084801808019b501478480240805b010055a480560803d1b0007b8807c026b800020080375d00104080222a9b7c004a5dde5801000838bbd000138808c08013af0040d08130b1f630004207320c007e0800cf700195080320804cfd0229348078080103900544c801c080047f0a0b0c800601b138002c0802afb009580811408ece8003ca16fe000ae080035b069d4c855c5287bc0036a06b60003833f3b0001e03d16c001e234da8001e244eec001c0a8564007803c9fc00380407240006b218a8003408007d300a7108032032a040028027e94009801abcc000402e56c007a53011000720801c81002f8c80c4385284000c,
  0xcb790012c081aac5001ff8801e080016113032c80860a40d7b000010802a1e0f8c0036082ce1500095080a80810efb0016a0803008ffc0005e08002a10636e482ea080048b0eb690801c0bcfb8001408005f32b0a90800a11af3c002007bb9c00902ab8b4002208000ad080017f05a6d902e8080064d00f4c882c65ec00c0088081f33f0000e4809248d7480012118f1c001c66303c000208302e3000158803a080d70b000fb4803c0800eb901da9c80960804fb70004b08014373a98003c01cbb0005808001a510e540802008009710e8d0081685d6dd0000a0803cf10112ec80483f3a5c001a8494b80004080336700297080500800133024370804621446403800532cc00e208005950b65e080060801993001af4800808001510de494801608002d7008fe8801e0800c8903672c802c08152210000ac803cbce8f4003c0800f251249e482340800da300334c83220dd92800b4,
  0xc98b0006408000b30e5e4880680322b800420a07d0f000014802a080045505e00087240814321000168801211370c001a1fd2600006080041900a1cc801e08ddd05000028800c0a43000006080224b00645480963e2b58000408000890690c08062cd4ac4005802316c00420826f87000c18800809e9c8000617327c00700805125003084802c69b77c001c08d74a900002480080805d1901d25480340c5e8c001a080164f17d170805a0801525187274802a100003d6ed3688030afd798005208021350014dc808c080b5bb00251c801e08b528f00005080be08a23fb00003c83ea61ea20040e80889c002a118a700008080016708003470240e1004608045ad00fb7c805c0805527003dac80240803119000fbc802405636c00046763ec004a13d6f0003408003136b0e088050020ab8002404f06000c008005990a3b208048080cef5000430801008000fb08001fd010d110090,
  0xa8fb4000208009ad3334e880f40804b25002550802cca218800060808c7b0070b4801210f49800c406cb40003e080006b0cec5c80960803eb90149d8806606ba4c01660803e1100078081f2080132d252c8480988c134c001c6b733c00d4044ffc006401db14000e0ac1dff000008802808021a1018c788014080042501fc10812c08005d500c93880180b2472500000880043d0620001e1167e4001e08000c702b15883d4084a3c3000080803008005819c6260804001dca00038154a50002808089270010e080d2066fe4004e071220003c033378008c5521d0002a0801a3f00341c81a2051e88007408637bb0000b0802408000ad048238807608007f70299ac8068080259f002fd4809423cb5c00f808027c103194c8018b84dc40016080015b02d3a8801a365d9400040a02cf100000c808ab54a180078044ec800e40960f00050,
  0x8007cf007c44809c080227500102c80d4080553d00835c842c0a48e4029ebcaed000d408017c9060fc880240f6d0000240801d53002818801c080069d12258080420800a3900707480180657b4001a0802f8101775880220800493d700c4804e081b5650008e8805a027bdc0002080b311001a0080240803761061c58800c1d326000047bbc88008a071484008a2f607000fccec4d8005008152ff0002388196140cc401ce0802fdb01a4f0808a01f4c400d828ce0c009c08001d308003d702385d0014080177b00f17c80fc2afadc01de081b9dd000bb88266085a9550000ec80060859bf30000a0801e08303dd00006480481c499c002e080107b009048800c0841cd70001e0800e019e5c00903ea9dc0022020ca00008088d80300005080844a5048001e08003a900514482da0800f072cb1e8807a045694002e068e98006e2f7fc40046080038b853fe08012,
  0xb761f500000480160800277023be0802008184150000e0803408009591b0b88811c080048b9dffc08298080a3db00ccf0808c081a99f0000f8803c084960d000200800a7a004c001208005bf6b0aa8803208017951f8254801613a4a80006080151f00213c80de05b3b001162f1a7c002e03e11800443712a00042a08064002a0824a3d0001b8801e08014bd0612c480f0080013700e36c81421dc32800ba08017e1019b9c814a08002a53a266080aa02e9f4024a1edb48001a137284001604fc0801d408005930791d080020800b514391fc801e47b8b0003a081a9d50006548026112030017e0800133080015b0f4435002a08b1f5f00006080260800fbb04ad1c8018d40464001c07f2cc0050089868f00002c801208208010003988034050940011601fb94004012114c01be08008ad00467880180809f61002f48800608004c712dc848016080094303b670804e0801b5907c95c8018,
  0x8000a3080011b01f441006243d5ac00be080d24700018080600800f4d62f6408126080035f008334805c1e2fcc00542b496c01ae025f6800b440b15003e00825caf000190802812264000660c66cc010a82d4e0000a08000a718fd74802a062a48003e07b5a4001208080ff000b18800a08087710005dc8044080125300137c80600800209028574c01ec9f940001c080ed3d004098804e052d64003e08010911e47b0803008a86a7000050801e0802e2d00a744802a0800059092a8080a008000b3080017b01584100fc0803023075d38800613653c00120801549004f688150040d88006808000b308003f502b6b9053201ce9c000e08041ef003e98801c149f10000805ec60001808035e705ac508070080050904c5308014044528031c08005db00483080660802a2f0041ac801a021d70000c02ca380018080fa5b000f5880060368e4001c080024b01c11c801808075b500a4948074,
  0x8464b100006085760800061041514806c08008e1066444813850dbc4006c19fd4c000208647000580807bfd00fba0804a080085f01c9348042081b7bd0002488010080051b0050e8800e041fec00420801cb518069880060844c2f0000dc8004080103f35c93480b00804db303910c803041d094001e08001df009518802209d734004e09c9780008057b0800360242e400483ad5c400225e9248004a0804a8101562c80c608003fd008908807c080008b080012507749103e60c2dcb5000004836c1a8ea40006074e40001c0801ef702902880780800c2f4b59288002080025704c7e4804e08387fb000368806a085b83700006c8158058f1c003007475c001e080013dacf6e880ca0aeb040006080102100b0e8802a0811471000f3c803e10f418003a0816dbd0000b4804e068aa80024080154300ddd0805a0802ccb00b0648008080165500c6f480a6080036d0163808002142d3c005e,
  0x57928002e259f74000e0822145000070804c08001df0487c8807e0800a1f08bac480bc0805a0100bbfc80be0816417000228808c0800d214b0d30803c0801fa512632880840801459002ad0801c08001e7014658800c160bc0000e0800a13012dc48004084416b00008480364302f0008c34f138007808010850013b88010080eaad000b58811a08021f10125ac80988eba5400060623f807680809f910002c8806a080018d08002dd00cbad00620800fa3026a50802208011fb0135e48012080010d6f23b88036080003d07af64801206364800240800e5901f2308014035de80028080157d0025688054080009d167df0801e0800eb901518c803204b6d000060801f9d0af354801008007610e2d34805608007c3006bf88018081b1f30000e880880871e810001688008ba0aa800340805563000960805002be80001e2d346c001e08004e1006ec8801606876c0012080023328bf18801e08059e3001464808c08056d50021348142,
  0x2c71c001003bc7c00149b0e240004080d891001f14805a39393001580804bad001460800422e1980006d038fc002a024d38001408002776a4c308048080011b00d040800a03288c009e08edf00108a82f6000d00800b51005f4080f80b5450032208071c900d8b4819a2d888801780802af1028638802a08018d10050dc801245ccf00038067000003608003b302d6948006080b3ed0015c8800a0230f4003617c178002a0e5fec00721ed05000080804025002a4080dc1dfc88001a082ad2b0000ac800a37d7c00054062118001e02e404000208059ff00c1b881b40f591000140801433000fc88072047bac00120801bd10022408034086d18003c02b0e000180811c230003f0803801c1c0001e0800a6f022bac81860800d1f5f3248838e080a82b002a54815208546010000e88166080028701e5648062,
  0x77a4d401da11b668000e08184f9000af480ba03a478001c1932c0002008003d13a85008004080003b33fa3880503b6338004250575400ee080c4f70043688050080036d1f1258800c671cc0002e080052f057abc80500800c8900a99c801e08014e30041c8801646038c0078080040903927c80620801aa70318f883ca4cc49402285190fc0020464e6c002e0800cfb047568800228f99400240da74c000c0802afb0290a4808a0807ed30024b0801867360000464d7174007e0a5c780258c0fa3800c0080070916e108801405b5e0001808029bf001df0801008002b308002c5023911003208043ed0028dc808a02a0c8002408002bda531d0800a02c12400ec0f92a4005208003df05ad80800805a91000760802a01000c3c81b208033c10007a080641d6aa800b03493b8016808024dd0007d8803c080312d00611081d80800815c2c4008176,
  0x81b1c90004cc809c84191c04e023c3840016080019906da88804a6b8684003008006170146fc806a08000650e0700802a08010af51c80480e6531a60004e0803fe9002f2480220800a3933b40080061400ac0072bc5e900038080020900ac608052080159b00eb14800801e2fc00180804799000d54802e2ae0a00006080406d0027e480300800c6100138c800c0fdb84000e0828c7f0009408046080a2c50003b480de0800aa901e8e8809e0800e7504b824805e0800977033d8080f219f3f4044a0803167017a8882a4093fc000980de850001e0800ae7034544803408005cf002694804e080299b093210800c0801ecb001b788078100002b080006140aa4900240802831009f00800e0806be1005e84801e0832a8001c0a92900008080179512f7608028052b90001a2028dc005408010730028c4802a08296330000a080ac080010f027408806c01ca70020008012df1064b0829a58aefc0160,
  0x3ffbc80048080b93b00b048806c0805d31003da08010da7d80003608001070391bc80020804dfb004bb0807c08001a3019128800608244d30003cc804208038570052088012842f1c002a5e62300068081c79f0009408046080044f00d92c800808b7f8b00004480b24ac040000e12b80c008808002cf080035902ed4d002069541c003408000b5038f1c81d608065b9000740801802e3d000460800e71005e2c80060800d4f4fdef880320800eed007d7481f003521400080810a03000efc856a080013d58757080720804555049b8c80400802159016254801208000670a4ad880146875e0008a40c0840010097770f00002480300ec3640024427cbc00200800a754de1e4803c061094005208271fd0002b8801a021cf4006a0801855038b2080180ddbb0001a0815e9f0010e4801008236f30001a4800208039dd000bd880160dd19c00686fbb4c01380800d1f54c1e480b229794800ce,
  0x8021d7021c1480282e7f34000e044e180018ca80e80052100b6c00140802593003c6480180803e1d00293c800a1c273800320e67d4004c4f3b84001208006830166f880200555c8005a04315c00160d0c3800300d3248003c080001d09bdc08048080277f013410804e14c7240030080020b02b92c8060081dc350002f48056080127d0038688118080018d094ea880205c450800120800d4f00ba048180c412dc05080ee7940002080c4730008e0807608105f100095480960806d7b001488800c080074f01e09080782c850000da6c38140006a499c00046080c3b5000b94803205855000d6b410ec0014bc3f44001611cf70002c080b93900b498804c080586f000de0804208003d7857c9482ba08010af000f58800603dafc00360806e810044f082761779bc02ca1d49b0003408393bf000378803c081fff70000908044,
  0x1a5170002c3bb59800d8c858680054080274d006020800a3b1e04002a080f077000e88802c08103cd001060801e29711c001208013d5009b80804e08001af00c364805a0800c0b038f9081e0065db0003a082683300006c82e4080007f036374804c51819c044a1a5218001408000a3271ba0801e2c1cd4009609d09d700000880280801acf054f1880922ed92c000408002e36b9dfc8026205df0000a0801ef700f21c80c0080042d3bd5ac80120969d8001222da24004a1691c0009408c40e1000078803241bd2400a8080096b04131480160800097022b788020ab61580076bcf82c008c080c22100017c81260801aab00713881fc02f9d00026185074001e2b5728007608cc64004a080310302094880101f4c8800a20800653a7385c841403363c01e8061dd4004e08039bb0005f0803c01d0d8000c0803d2d000860804e,
  0x8d9a4003408000c50170dc8012080013d080050b020ad900320806f2f0003a480fc08042e300089c8078080c3d300106485dc1b043c01b608065ad003ab8800a081152d0001bc803c0800101016e0c801208000a3a3ebe880300805579006c78805009bc68003408001992f058080300802c410043208006080151f000da48008296d9400a808004a902f60c80400803dcf0034ec80060800a6307a50880720800df300d5e4805409321cf00000c801408047dd00766c80060802e97016bf8800a0802fdb036e64808a0804bbf038340807e0802ce306d5b48002080008b05fb4080b403b30801720815f3d002db481560a2d3800661bd14c001e043d400128080b1d30064f0803008194210000b080242281b800224cd7fc002003c0dc0058080c29f00158483e408101ed0045cc8018080b6d70071f480a40bf8fc004801bfac007c080083300b2a4800208000f108001c902e6a9000a08010f100d41c802a08043af000720801e081948100015c802a,
  0x2713800ce1f0aa400b80212c401be080004f315b00801e080074b046a14809a0800115422b5080429b38a40012b31588010a081567f002ccc807868c9e4032e0800c0b006228809008025930189788032d6d614003a080052709add0827e0426ec00180801d89001834800a08010c901ffb0801e0800745059064803c080f359000114800c080046300f2dc801a0802e3f0824b0802a08a1b4001208000a301ffb8800c080cedd000ac08028048ed0013838be000050080760f00062080c40cd4880062a7836c003c083f28f0000a480de0800751006fe0805848c5d000ea1bd2fc045c03de0c00ec0802beb08b61c81487a7504003c080019106c60c801a0e195000a0173d3000065536a4002608002870b0578804e08005930056cc803006f22c002209ca4c5000018801e31fbfc00143bd3f401aa110600000a043494002c,
  0x8001fd0263f48036080e16d005e08801a0800e3509e8cc81a43db18403160800511affd70802a080610f00dbe480268bf5b00058084700b00006080320801079001ffc802e08033b9003c608006746e2c00d208118fd0004b080440804d29008d38800c461090006c70bb180066070a440004080326f0004a48092080b38700a3c08078026ed001c00801d9f00d950800c75cee8006203bd04002a357be0003607891c010831262c00640807a1100147c800e0485c0001606f99c0128094f3db00001481180803cc700650482fa43fc20009608000e90868d481e06c8154006c0800f7f1f7c6480540805c6f00b37c809e061ef800060801327017984805e33c330002a0800a6f023d548074080012508609c80b847f8bc000808396df000094805a0807f8d000440804808097330026f08006080cde50001f4808a1831f000700805171001770803e0cc5140016,
  0x26979800460800c9d0023ac8026024940002e0c924c006665dc1801ca08007db05222c8646084311700019880060800bb7004f7480120806a4b005268800201be54002a080036d381370803008011c501b170804e080009d14603c80100838d8f00062480087aa82400120b9960009a044d9c00061c2960001473e53800340800ac1a2fe108078174ae000da049dcc00120c4c28001ea0339c0016080001f08001b10ab7210036080011b08001330271d500380801c73000e9c802a0800eef0565108010084892900015082480803f7901c4c083ea521894001ca4b74c002408001eb08003970170650024534ce4001a105310003a047f94000c08000b50600cc80a808003df0040d4804208000c70e8e30809008045ad007a70800e02aa4c015a08002d70214e08050290c80005a0a19a4000a080254b000df8801e080033501b8ac8002023758004847da4800b2,
  0x80357d0026c882f201fc2c008408000e5216aec81220804f8100246881d808011a5000d0881fa03c8e40040062cc40030081830b001af480364c4238003c0c1a40001a080a6ab00643c802a4737f80052081a6a10020f4800830196c005a080014b01ba908034049b78009e0c01209000004801c080006d927624801e172de8003e852ed4003c2a2194007e08375ef0002d880640804627006c00807208017090ad04c80ce0ac28002320809d5b0092f480360800065461f1080d20ff96c00060a5f00004a089e44300003480dc08004fd18cf2481e81a82c4016808001332600cc81f001fe9c000e0801b0501b8a8813ea01e3c00043f5c04003208004074f2890802e083dbc5000384800202add0007e080032910006480540806427003574802e31f530007208104bd001d9480b03070c40088085404001a08001bb0170988004250d400014,
  0x829e9700005880e4080b3e1005870801c4cec480036074fdc00060802881001140800e0800ed5002c2c8048082e0ed00029c81720213f000aa04eb4400dc080e45500087c800e0807321004f1880480e79c8001c08006a3006b4080f0080bb9d003ba0810408000e9082ef8801e83de8c00720801ab1004b6880760ccbdc00486ea9e400aa0801c4b001e6880060810631001d8480c4056d54033805e5bc02e60435a800986882f8003c3f9d900034080006508000c5039f190158080008303f328800637305400400d6854004824fedc003001c8e4009608028070ad2b0804a0f208c000608042190410b0801802366000246d78b8004207328c001c080fd5500075c80420802597000d38807877c4a8001a0803c4305e8a4806a08000ef0772e0800e08010f1002c0c804e080026b006b68802e243bf4001a112f2800724cbb9c016e,
  0x48a57c00340801c81006b4c807e0804d65006c48801e08ac5f100003c800c0800a6f0030e480066c223800180b55a80098082591f000428804c94584002ee0802a5f01f7ac809e0802c9300267880060800e8f0188d4801c0800bdd0109a4804e3ff3180276cd277401580478f4011270846800420942fc006c080113921feac8020038fec0028a49f64001e0800455097ce0801a097964003608006790eb1c0807697e4a400c00804b8500039c801a0802543001360805a08002f510dc2c80a808050930105dc800c14de44001e085ab5d000028812cad2af002f808000174ef480823a045f9c003201f5b8005404af0000280800a39201870804a12010400041311e4007e092178700001881740800f4d32a2d08002c4c6cc01060803481074460804a258dc4002408001df015214801c4a409c003c170c4c003e0ee4d80030,
  0x80de6d000114802408011f50cbbec80182bd9ac013a083ddb9000560806a08061c9026ab480aa04719800220babac004801eb040018036e7c0062092cffd00001080780804e3501f780808808001c93123f0801a0800e870a02d4809608011390022908088080017b192300802a08030a9019ecc80f208000c1023188815a514bcc0144081cf4b00045c8086090f800262a52c7c02640800acf2f6214804808009779afd648020080030102359c8018080050b0ab97c812c07a75c002a07244800b208bcab5000054806008000f1021f54800608010b10be488800e05849c0006291a30001e40cb1c00400800e3507860c808c03a3e4003c01e41c0012055180002e080926b000c8481643e6bac021a05d168004408002956130a080de0bdd0c012038901400ca080102503d8f08044080b9930002a8813e01b43400780db38c0066080020b1a5bd0802a,
  0x807169008fc080a0080bd19000f0080360803979053094801429434c000a0803a27001878802608006b905ab44801c0800a6700aa64800e080069d03b4388270cb511800dc080052f0c942081f4080d06f0001a8813201f3640040a0c104018008033f101076480926cbd70001007df700018081f9bd0002a080ec026cd80040080022302a6a880240cbc40006008001cd08001e7011581002c026de800ee0b6e8c001225cf38000c060cf000320eed1400120246f8001203ba2c00280800e090010ec801a08002f588ed608054080ab890005088072a6008401b673610800120800b29003904864205a6400036c43c0c00882db784005a08232630002d08036034d940006080003b08006cd0459490008041798002a080016700f8d480040800337053964801e080a88f0005108068081068d0002208010080448f001500801808059ff000ab0802a080011b0610448018,
  0x334b180020080079d2182588106080aa6b002d6c81be334c30005e089b67b00002480183e9eec003839e56c00580800de703617480c8091c040174080566b0279a482f40964c4012c0441c40004889fd400060215e8000804ff7800041b3cc0004e080046300990c800e0804a5d0117b8802208009e32b263c800e029728000a080011b9b2734801208010932d069081d60801c2700d55c800c0807577014c5c80160800c95820e0080ea080001d080069d1226950014024d64001608000a704a088800c0801a870036c08078b5cb9000b00802fe700475082020a960e700000c80e4080031d03dd4c802a05787004e201ad44001632a7e0002c08037c9012da880460809739009b348050080266f00159480185a7bbc0034086a5b900002480260e4a58004c08011c5011fa0805001a5c0000a10800c000e08010f101a410801001d130001a08110bd000a84807e,
  0x8004a301e74880041c5f9000720dbef4005c707554004e02724800580800af30026e8841408005d500aec080f0080059f00a560805608002dd2bc244801208019a3003eb0823e0800cb900adc4802004078c01ea080c6850006008014c43ac80072080eccf002a7c80464dd6d8013208001150314c480080c8054002a08117ef0006a080300800be90029c080120815c8f0008fc80540229f400060255f8001e08373c100071c801c08003d70069fc802c1bfeb4000a01c4e8008a08010690ea90c81ce41ce0801920804ce700129c8012080441704ebd0803208bf06b00002c81c84c588402c2081f1450001388122080bbcf00556c80ee080085d11674880020809a2500538c8046080017f00a2d880080802b27001d48803c3a37e0001295ff74003a0800a1f24de78804a0800509044c2c807e080006b03d318801608000a30c5d3c8122080076d57e158801293c5cc000a129090000c,
  0x69d84002801e744003e05e0d0006c08011270011f8800408818ab000030803c08000c7050088802c047a2000a60800e95002bec8122080589700589081e0cdf310016c8cdfa8059c517540004c0a5348003c0800c410013b0806608000bf07b3e48048080377500785480062a39d8003208002570724fc800a080105100159080086a8440001e082dc4700037c804808008dd15c994802a080463d007d20802a61be0c001c0800b6f003abc802a03c0c0003801aef001260800061080006d55ba35010c0d0a6400b608039cd00bd8081080813d9b000770830608064f90021ec81140833c9b000754801009d5fc00780880ba9000024806808ff4401da0426e8000a2972f4003c0830af90000fc80a80f8a84002a04435800200815e990000b880360a9dd4002a9fdd78002802f5f8001e080033d005d0c801e08390250000f0801e080001d08000e50edf6d000e,
  0x8bf70100001480360724f000220666b40002747f9800400d6f98004408005d18b250082641a03a801a80801933111768809002caa80006087ecb90000e4804a0807f5b0165c88006080eb01003b54804222ab8800060800115080016106e4ed000c96f9640082374070005c0834ed30008188022697c2c004201ebd00038080c8e70002808034781008000208003df08003f100e4ed003c080496900190480180805243003e74802a4e55e8001c08007b50046e08014080059500bed88040080191506598881221438dc00be3660d8037805548800f808002690800373029c69046c21624000084bbe1000040800ef900175880326e581c0034d650e4004408004e10050fc80160315a80012d56f54004208011f5002e8080020801b250bcd7c802a504058003c080065b006b5080060800aa9033dac802a08108cd000190802a08004a30059e48012080008924e258801e,
  0x30724001e65a9b0007808017e906ad8080ba083264d00047c804c118af40006626bc8038c02311000101fca1000380809a9d00d340804e6ed44c000608024fb06b818804c08000ef097680c002080062b06e18c80340a8ec8500000c8032080071f0104b0802e08008bd2d4a4c801e0808509002148802c888bc00126745c0400883effac00380379c4001802c26c009a080302305a8d0807e066d5c003c08019a90f4adc815e0800a7f008ea08100080359b00a6e080c03184200050080a43b000740802e039da403660812afd0016688140423db8002a080001708002f50d1c2d000a01ea50002008000d3080013d1004b1001216489c001c08008e107ec6c80060800095080030109955900244c554000020801c090033d48076080029301c2f080ae080125f0172bc80b04e0674002a08004c7041740802e173ed4001e080178d009ac8843208ed18d0000548030923de40014,
  0x2123bc0016080011b7450088018080a69900085880480803143047bf8817a05f9f4007280139000440800fa30a43a8800c08077f30010f0801608009f5002dcc80a408000650c1ff4808404e9bc001c334c1400200800a393b22d4804608003e53f86d0803c08003df17e7888102080083f16668c804a0800c1100f1a0837c100308008c08150730018d0807817ea6000465f9e7400126d97d0003e089021500002c80c6080389900e758805a087f9b100013c8048ab60ac02c2100001d2c33a08054080184303ffa8803004ec48001408001bb03e4d0803c02c8e8002e083afc100006c80141bed5c0046080008b080024103481900720805f47020b74801e0a63c8003808024d90073b8809c080a3e1001e20805e0800829120ccc80360801b6b030ac8801401a0b0004645da4c024003f1d40078cc0b1c002a94ee40000e0804e5f00144480940800abd011d0c8260452cfc0048,
  0x8013af00300080240234d8005438ac300024089d501000078801e08020a1018d4480304af4540006080146b02946080420800b110060cc800201efb80012462364001c04e2340018080373f00593480080801db70009c480f00800dfd6b5b5c80520456a80012080033b01bfe480f20806f9b00b570801c02bdb801580802e570085d8804629c0c4024008002690298748324080bd5f0065dc804e4cd5c80012080127103c6cc80321464500036bbddec004c100003d03f69c820a0389e800ce8b48c400360237700030080d76b00217080120801e2b0696dc802208003c71343288002080286704ffe4800a0801613101d3080960806e3301d274800e01d7e8001e0bab94f00000480660808f8d0058c08130080092f0130e08024080e143002058802008033470006988024080bc1d000e50800608049e700374c803c023d040030080f95f0001e480c064d72c016e036fb002be,
  0xd7cc20002808070390028b08012080254f00305480920229b800f42d072005b208006a32c829c80542c618400620800ddb001430802a0cdc240006176470007208004a303e7648010080015d00e40c809610e3c000660830f130004448002080788b00991080d6080349d000f24802401e4a4000e080042dadfc20801808030a301f9308006080035b00d90c807e02e178001e073e4400189b4b84000a0800757063018805001d69800188727c8001e0c0424001e01b52000240b0a0800fc08006235d30e080360820bc100137c80060800e6b009cb8802206b87400180800209080038f013e3d00140b7e815000004807e080e9b9004d9082580450e0027cacb778019820e9d8016801fbb80010080636d001cc88038081d4790003e880340801433002f10800647550c004208006bb058c2080140803c850004e88058080c3d3000138802a0a0060900000c805a,
  0x800acf003d748032080075703db20800608021730019f480163a7898005a1278fc0026087728000c02c8d000eeb83cd40002080c137000af080660d45dc008420f2b4017a08055a900167880303f65d800c00801ebb010e88812c083ee7900017084da0baf14002808018df010d7c801208004d5718f988020bb8308006c08004b10039b0801ccf6228001e0fd0d4001e0272400018080187f021d5080720800b296f078c80066e10600026021acc001c0512ac003c6c0bc40018080e6e300015c805002ed0c003c07c7bc002e0800b9b063d80803008a966300006080b602b9e40052b98f500014020b88006a03ce34001a08006ad1e2b608006091e74000a0805a9d00b7c0804808016151f9b30802008009050863508046080ccd100252c80065df4f80048080da0b000888801208020ef001c5c808448ffcc003e,
  0x80179b011008802a08116a5000e0c811425e85c00100801c551a26bc80a80ecb8c00c80800fa300176c8238db897c038c083d3750000bc81aa07c2d001080b5e40000c0801609259f18803c0800a990039d0803404a238000c08075b5002f70806812f260001808b070001608011fb003a2c806008150e300021c80840800a93007e84802408099470093b4802404b69c003c01e9b40056080062b06a2e880a201b754000c31078400107facc4000c40c8b400420800283080029300c271000c08052c702df7880300801f0f001de880060d7bec00b406addc01400fdf4c0028a699bc03f0d1391c01ca0804031000640800a0801bd10c40a4801838b674009e41c9c000700802f09010320814a0800a7f0022d480900811f87000444803e08007610a82f0808a103e7c0018080010d08007cd013c6d003008c81cb000064806c0800581638a3480160809737004a8880a2,
  0x8000e302966880106124c800862303b400a608003d122cec080061f1b5c001e062ef8005408008830207308104051c88000608021850007e4800a08182ed001068800e08007370057d480284d7c840158080e5210002b480160196e00026080abd7000bbc802e080094f043b78808ca6ee20001008001b1a488008012080169715ff0c80363e2530000801cca0002a080026b080028101da65022208024c50054688112080402501c0a48560080eab3000ebc804c08037a900555c803646a8e0000608007cd08008ad00243d003c080aa4d000204801808005171f1d6c801a2c4c58000ad1e6140018080026b0b05448056083792d0004b880240800d03332fc08054112838000408000890a5e70801e08040bd00048c8014090134006a08027190ba648807e0800ce307310480e00662b40024080076d005cbc801c08027c101685480060a2e100006080033d6bc7cc800c0803d1b03356480562242c0000c,
  0x82ef07000188800a081f00d000c9c809c0dd36400561142c003fc52352804180b3688004a080131903f5cc80060801aa7058eb8800c5a7b20001c0800083080044909712900240801949000ae0809e080396b0012bc801e0b6de8000608006f70c779c8016080061f416e50800c0d3f9800020954f4000a0800191080030101e301002c08016eb0bab3880163083c4009001a6f4001208029e90022f880a80800649a646b880a807c398002c08009ad014d4082d6086a23700005c81ae040c3801ee0f9d3401ce0833b0b00034080dc114fa8001208b014d0000248002080bd59002de0804c0800139039468802008053630151d88094031560003c081826f00034880c210e694001e080008b22bc6880468a2f7c001a080254f000fc88012125d4c00460815b410005b8801808006f10025c8801208055f3000564814a2800003a46af0802a06420c00264b5f50041a08003a908005d500501502e2,
  0xb4e380052080030502bbfc801e08000d321fca880b6081a62f000854806c03b594002e080013d0d2d08805c080b03f0059b080ac08111350030d884c41acbf000161ad15c00300239dc00320800a63b2bfe0808e08c10cd00006c801a126a10009a12f204001e08259df00006080fe96c644013609cf480084085e1470000f080f008011c3013470801435bfd8000c080101f00ae50802a080035b3fee64804642f390003601ac4c003604eb58003c08003b900c7208056080673700a0cc800c05a26c000a01f6080044d1368000f4019d880110716318007e0800bb934754c8106080020b0160b082d2080a4ef003c4480900800f955031a4801e90b210000408059f5001b488012080099b3cbc3480020800d8b003040801266547c001c1e9bac005a8f079000860b08cc00940801b7f07d9c4802a614958001e09aa06100000c801a,
  0x42d538002203513c002408007cd0050dc8020080015d3b4d9480460804b0b000540809e8a2e4c009a08037f1000cf080060437c40020080170911cce4803c5c7cc400281408a4003c080ebed00014480f60800d8508b158802008022bd08d838809a0800b6f33c38480180800751001fd4802008000834a8684800a080058102832080c60f85bc002a0800095080023904d581002008006a3a02a4080b40801a2d0335f8801c08013f30104a0803008024f50006c083c60bc4cc01ee081876f000ea88006019f1c006c080043f65ba8c8016084d983000378801208005276d7b7481160805bb10202888076080025108008cb00759d018208000c106f3988028080010702b3388042080100f04fd94807a93e740006c08000e901f388802808032b7011508801208021fb000ccc802a4c8ba000360bc6f4001e3bf658004a0800dd559552c80540ba7053000004801cb0c124006e2543d8000c08018d900103080ac08058bd001b788128,
  0xbfe75c005a37d968017462c300019001f26001520806b1100084480160814545000bd080128ff964007837a7cc00800804511003dcc813e1011800066080012507f51c815419062c0248080015102864c808208167ef0012788008c15f68000611663c00280801a4d01374c807806222c003c086da9500005480aea27bd8005c080392500ff108082080144500147c818608002cf20e08080800801e2f000880802808cb7950000308008045560005a08001fd02004480e4cac59400042865b4006c080036d08005e700945d020c0800373065d8c805808012792398a4804208002d722db688074080041b171a70802808038d500054080740a7828003a08002c58df4bc8014080811d00a7d4805a0801ec1020d988618080f8e70002c8800608001f7038e4c800a080c6a10006a88044067a30003c08000c1998318803a0805a7701ee4c814a08002090800347007ad1002a39921c0002c769580060,
  0x33255c0048175e8400020800779351530804209548cb0000148022080033584a39880502b7f18007803ac4800060f710c035a17460800468d735c005668f80000763e9e7401e0ac9d9402a65d4968004a4d7a7c005e08000e508001610118f9007a08318b300097480b809036c9000024800e06e738004c630a2000320811c710003c4805eae9a80003e0817a0b0004c48028640c4400180864e400380800097075f44803070cbec0088080015b080b44826a1e1cb0003208042dd02f9ec806608885c50000208090161780000c08008f54f8788805a800b9c00180c832c002208001f3028a40805c08001f7066418839608090e9000de480de08161fb0028a080721543b4003a18ef88003c19c1d000121a47bc001e01fd1000120363cc00c0080370304068c80720800a850d34588006080fff10014dc8020,
  0x319bc0020082984900007c801e083d6e5000058801808000e50392f880d6080bc830036b4818893fc5c002808001c1066084805605b450003637b26c014e084d2930001088072080049d0a8b3480920804c33000b8081540809949003fa8819a0819f510009d4803677126801780800b23012fd880c208039a100068c8012080024104fe20802a080033d080d4c802e458bb0000e858724002a080082701958080a617fbec000c05d9cc000802038c001e062110003c0800607a83ba88016c0de0c00f80806191006af4809a09e538013208004cf02ad8c814a1a301002e8081509b00054081e6122064001e081e77f000078800e2807ec0010080080500a26c80806bdb3c0018081199b000944801c427b240002327b500034082784d000558800808018ad016948801c04ae200026246fd400541a6c8400e4030b24002a267c700076,
  0x800c891e8844803c08002c50185ac805a3cda28000608698bd00003c802c55f46c006c713764019cb6b98c012208001b1080035f04aae105940abf621000008800a08105d9004f8c8012080015b00ac80803608001df007fa4813e09bcaf900001880b008001011251b880340800823003b10802008008ad003ef080783b1ca0000c1416380010080b6db000708805a0802ecd047964800c07fbcc001a38e8f8000c0800065080018d0992f1401c0bfc8800200803ec300db8880580805bf3020d1880200800eb90025a880900801ec7036f98818a0804f67002fc4804208004a9038790881c85a3b8001e05382c000e7c3220001c0273480030080006108000e34e8569004e030b1c002c081bcb3000a7c806c080856f0014b4800ca98b9c002804f44c00200800955778e8c801e080097100f428804633f5c400083e94ac001e080011901a78080060800935001bc4800a0eb4a000020565cc0034,
  0x800e2706df80830804c030038a944cec005208006a3027b588030080152903a2788018043d58001408003130d22008012080035b006044802acaba1800540806da5001520801e08003c700756480de1b3c08001220500400180d4d04001604ed38010216cbcc0038080188f1d273c802a08013df006c208028b8b2d0003e2a75f4002a080d37b0012808022029a3c00360892497000030803207ed540060024854005eb92a10001e08000c70df1ac80300804bcb005244803608005ab010308814a08236e100066c84101790d403660800329087368806427c8a0000608010b100317480801ce16c00100842efb00051c8062080170f002590806c0800a39001e28800c1ec340003a149574005a080089b005118800c0800233080026503ee810032074ddc000a080108700d87880080800fb3004718800c061520002e08005bfd19dfc8032074f60002e,
  0x28d3800a294f15c023e164448003201db24007e02df6800120b0efc003cb6442400a816f54405160809bb700cc5080100803599009390800c08201670009d8802c2b9040001208124bd00088c8096081f500048086f17900002080108172c0002a080201d0a78bc805a0802e7f00622880600800c610f01f88048a7cbc800bc084acad0001f080220d4acc0048433764001a38cf480066d856cc0010080031d0bb734808608005fb033f70804808008f5055ae081900ed0c0027c0801a2111cf88803083857801080801ead02c868831408f3b3500005080040c3978000e08000b31aead48006080040f02308080281cd1900060080481d042810803c036948002c08023dd0047608030080062300d4c0801008001d308002b302c1610024222078007488c57000940800ce31d4f18800e29c144011a28ed88004e22622c002e,
  0x8435a90001c08064080102502dee8850608005f3079d9c8004092bd7900000c806c0800c5b01491c80021b062800640309c0000635091c0030080f30b0007d4805603bdb8000a080052f0062c4801808320ad00006c80480801d7d0a4c04800c21db3c01c808087f70015848048833ed400360800dd56084f08008080d6d900016080120825f3d00010480be08000a70c0a80803e0bf16250000048012697b2000121ff96c013608000c70663908200080fc29002350813006cbd003f0080a9070014d0802014fcb0002e191acc00080c2fbc0042080082901d26080460804a4100858c801e08008c337e7f880bab503ec00141368ac003a08001f7035da880ce0803c65052dfc800410a8a4002c08024430043c4801c08048f702072480a408000c70130ac80100801a3f000b7c8036080373f00e40080060800b2d00c8dc802a0800f6b04b060804208018b9004494800e5b3f00000c0429380030,
  0x80023900c9c483f403357c01040d7e9c000a58c6e00072080073735be3c802c021b8c0096080bbb100155880d60832e07000054800c07d0ac0032080a42100a6f0802208005a70aaf7c801a0800269460aa880880804e3701e078805404482000600810d230001e0800c0e23c800084f2298003c0813a2d0023008144ab9418005805371801e80304580516047dac0132077b1800460b6afc0018071ae4002a0b75b8008c08006a103f04080a08e2000006c080154100145880380801d7b0ccc388018621338005810000e31d56c880120805f3b012ccc800c08004fd03a32c8026080fd51000590805407e958008e09b2ec0060080013908001af09ad95001e08005ad11d0f080440824a2d000098802208003fb005e5c807e0553c8001e08011c505b1f4802a08002dd02b81880120b0754007208001f7011a9080a27f916400423cbfb80194,
  0x25649c0006080305b0032c88016021c6c007e08044a1005a9080900800f4f0dc530800c01a328007208077ad00041481760801147223768808a08047b103d6e4803a08880000542d865800060310bc00860804be900134081e008542e1000080840e708c440186080094d003ef8801604b96c001e08033d3003330805a4de8fc002486cf3400140800b8903845c80600874e5100005c809a08004c1062e988006d53e1c000e0832c890008f08004081ae030000a8800c4d3010000802ca800210080017b0cd1e0802803ec100030beaf10000c08000df080015d1058890044080c0470083f08036385684001c9cd074002a0800713952fc8801e9d1964000c0802359005ae480180805003003ec48014116b7c005208000a704ef488054080010d08007eb0152a1000607ec0c0066082d5dd0004c880263d965400040a31ac0006080044f148278804e01ec9c0014,
  0x782ae0000a089d0e50000548026095240002a02f174005a027668000a081e287000504804e2e7a48014007aeb80534080206900106080340800b8d010cc88036c33ef40066080258100078080180803d21004590806e08001df01ae6c804e041c980052073fec000e0a0b8eb000008801e08092d50009a4800c08003b347d59c80164dde280006080280300726c801408013d502fefc802a0800a8100163080160a67dc0132080894d000d8080329fd784000a0803199002bc8803215e86c001e22a938005208003730077c481520807fcd0099a080c4080024b0e07d8838c08337550003808010dc27e0001837b93001e80800115253be0835ab72c74007008006d3006aa48018080035b11a27c800e0801fff00128080184fcf30001c03a818000e5e0ea4002408041cb000fdc801811008c00181d15fc002e0801b2f0be338801e08064ab000864817c,
  0x20ed4004803a3bc00360800f3100d8a8802c03ed400076080065b30843c802c0b11cc0196083636b00069082c0068870002274f0c400cc02ab94005a08001bb00c3c08012080002b080006786b795006e080169f00e9c080480800c7300b050801008057d100129080c80a7f000060080037726404080cc4e9ec801aa05491c00f6082008d0000c88078114b08001c080386505c4c080200800577024e008022080266f001104801208020510751f8800c08017f3012180801e0801af300a0a48042d92240001e20f97c00960800a973e54b88504080044f061ef080e40801387097398808c0816e430004d0806607bfa4005402851c00220808e1f00661880020dbf1c000408009e3045e7c8024083416f0000e4802601eb080034080464500c810822a080037303a4fc80045404ec005a08024290008a080620800b1509aa748054359b6c006c080545302cd5c800c1879540012,
  0x97e3ab0000248030080062f0118748066080017f0977a080c86f21d000060807243004de48028080092f7a47d4806c1e251406c2100002b1f7a8882d408d86a10000308048597060000e08206470000d4802e080235300cca8806c0800259080031303f03100120800b93002ea4801e027510000206862c0016080103d0429c08012081755d0000cc802608037490285508012050e84000c08006ad10b88c80664cbf380006085cc4002a081548d000b1880b42d028000041b5ad80056080340f0127b480340801db30046d480060ad4480050208108006005a068007e080bd9b005834803a04de3803ae029784014a46f93803060801e25002964803208402dd0001788096145f7c001808002c5c28da4801e080059f009af080480d840000120d39f4002eabd0800074039d78003008041f301d048807299cd3c00100589d4001a0810f750001008076,
  0x8002a1907f4080dc0f994800a40234400006080103d00148c80720457f0003a08013911f9aac806618fd50001e0804f8500351c806e0834ecd000688814818b5080038082a8b3000698802854b868000c080ca010002d08020353b90001207a51c015c08658bb00007c800a080049d031620803808006c501beb0802e080285d0a33a4800e0b21f8004202f684005ed7b3c8001208006b900303c807e268d58000657612c005a2d55f8002408251a1000c308014050c08002a080445101324481fe0800a57095c7883700803cf705bc6880480800209039138811408001670a0c80811608023c900199481f8163114006408141a300024c80260899d01000050803c0800bb940fd08802204b2640006080018d228378800c42d3b0001406e6f8002408002f908004c10056010006080388f000b8480460295c8001808024790006d880ae080153d001c4480260485300022,
  0x4ee6ec001e0e1a3001680801aab035b4080e4086483d000028805208018710c666c804e0800427006978804e1f4e4400981ca32c005e080058f0414908038080009d0f6040807017e0e000300800059080064d036d810036080038f026d6c8054019e84002a53d798001e08000830c9c84806873723c001808012fd00c94c803405580c0048019ca4001e0800b1b00c1f8818c0803e0f029d90842e064bbc000c052ae4006408071330007bc8012059310001a68b72c006c02dbd4004c08006230037bc800e08004d5af3690801614343c005a080127d032b5080240800b99005208801e08000fb08001d306cd2d017008015670273d4800c08014a10ad35480a80801021151dfc817408009e3039d6480643fbc0400840d6104002a047b98003824b1e80028039be8002c080044905332080e410c718056e08364c003c08001a3ac64dc805c08016b5012ca48006,
  0x2bdc0800460803b2d000aec8074617ca4005a472ca00078185c90003608020ef002ee480640800617035f4c80140804a45001eac80040800b5d0386dc808410e8ac030008000f115e4b482ac1c0d1c00440806fbb000f8c803c0800a211c3004800c0806421016f0480060805f33001b68804208c5b8d00001c81f0062fac027e58c9a8005a019f24000a080158f02ffa080200809631000320805a09c43c00162544c000260808e7300044c8004080665b00311480180802b3101c7f4800c198d2c0002080019108001d30186e10010322b0000b02e7860010e080083300fa4c80280833aed0000fc80360800d55004068805608008e1092b84809c082aee30001048052080004f4281c0801218e19c00141fef1400120800e7105bd9080100800ec30135f0801a082bd2900008c803c1258cc01061000007080011bd3cc09009e0803ae500206c81d4289eec01f822ba6c00580800821008ebc80d4,
  0x800301012e5880121bb97c012e3f3838019202e24404ec15eee401fe080128f0056c0811a080d5c70006948046080015108001a31584010018080003d0b3130801a3ce9a40012080bb4b000f68800c0b9c600018255050001608011c5034404800c0805293003cfc80242dd71c0018080085f005ea480422b50f000180829e3f000240803008016d30fb9a080180800eed0385b0809603141c002624ec18000a0800dff01d46c80c00664ec0012080096b0b1600805c08009f7004828803a065c0400b00816465000cec80240803b7b0007fc80540890cf70000c483a80804897002e6c85466ffe38001c19c230004e3eca9c001408f3b5d000014801c080cfc5000f0c800e2c8e2800d80801ead04d90880040805c390046e080120814243002db4801e08065c500294080087ec1d0006408017771efa08801808009eb0204a8804808001a51b17e880180804bd90006488006a1ad140032,
  0x100002f6c603080440800293b66c78804608142750003fc80140a657c001e0802e33000758802208008db006894801a18da80001c0434280038080d873000158805e02652c000e04a3000066b56394009637e6f8018a08389f3000054810a49b02000c46ca098000e01bcd4001e082d98b000200803a0800f17217df4801a0803c1f001918803608011a50645bc810c0800a61074acc802008001d34536ec824a37260001b20685ac01f202bb38000428d67000960828ad500087c803211d220001c2e2f78000c2eb9f000380801e6d00d16080180801d630662f0801c1d9c58007a0801d3f000a4c802e080008b08001c9036c19006816bb18010e0803db5000f5c8004081f04b0000fc802a080017584a260800c06ffd8008c91f99000a608017f307acac80020815b29002c60807c0800a6f2b5948803208001c901613c8010080030506651c804ad299d0004c,
  0xda016c002008018f500a6cc800a0800c410a0de88020076ee8002e0800b8d0e193c801a0a2644b000008807c78fc6000060239040032039e3000220cb04c000c0801fa5004efc800c080032b0422f480560806493000ef080540800f6701043880600800b7b0111b8801808000c708001fd01fa9900780812175000148803c080368f001af08070044a30000e052e94043208011390e9d50806a0802d49077c94800e0818e8f00038080700800053080055106cc6100360800b89b12ba4805c03f73c008208000a70a183881f208003d100749481400800dc900e954803604b358008e8dd5e4008a020c58001a08011d1011104804c080006d08000ef2c6c35005008023f30018648060099f340022089f82d000018800646b5f4002c0815db700019c8010081faab0001a4807262fbe0018c0804c010061f880e4080f4db000e40805651637c00780efe540030080063d0049b480c608171df00057881300c469803b4,
  0x8021350019688050080fd19002518808208006b90bf6dc8018032ed4008c088fb6100011c804660099000129709140068080387d006f5c80361492300060080115f00fbf080220adacc00b6080001313b6e08028080009504e1b0843808096c10014a0817402545800f2080663b000fac8018084708f0001e48016080061101786880b682aa7400880818467000f9c80b002765c01aa02dc08001608035990006fc80122d3b8800500801d7d001e28800462ef5000380271a000040810933003f788006081209b000bf4804831022400200209ec002e0f2b20007854d3500020080014b08001a5016311006478199800080c06e80084d66cf0014a080119b0d8c6480ee080025901482081ec08010c900abd881ca01fe8c0400080004708000a709507d005a0800a93001ec0803808003ad04169080040809665003c48802608006b90480d480420816c03001d7880540800481007430806a,
  0x5b2d80054118a10005008010f300425080041648c8006001cc9800860c5beb100000481060800449136350801a01f234000a080028d3c04388018842a18001a092284005e0800083031ff880f80804193003ed880d8ccba0800165fc01c00bc085026300002c819e081526300069880780801efd0b6678800a0845dd3000054801e8743c800020819501001a6c805e0800cbb4c36f8803e39326c01c6786480003008041770013e082c4080474d0004388002030f7400480802e030004f481a204f14000f808394d9000050800a498b1c000e030620001c534678005c08005db3a3e70801c0800067519d088006081f7b70004a480745a1d6c00241ccf6400cc74540c03000e8ad40010080240b01dba481a608013d91fa108826a0803bad04cfb480045629a40026080554f000370802808000a708000c1025bc1001e080ab5b0008ac8036d6c0080018,
  0x4a0eec001e047328001a43796c001c0800c8300240c80ec02d65c026408033cb001a2c803a08010f146bd6880360845a61000144807808007b50368c4805608078250022f080cc278b18002ebdd7ac046e08002e3160aa0824008021af001920801a083bb40010074bbc002a0940f800087f80c800180804e190079888010080a939007b4880080800d3f0015588006180000d15817cc0820800859003468800807628800b20585fc002012c3ec001012ab54001a7671b000040800f0b09ccd880d4080149f0cd64080360833773000524801c1d957400200368a4002808003591bb36480f808000e376660c80300807e0500706c802a2e70f8000c061450007203b414002a0827af90001b8800a0800bcb080afc809e1e6f28013002d67801ca0a4e84014408023f901342c81f202de480046d9c14c008c41659c0016,
  0x17c1d0007608004bd008f3482e20312c0000c08097390082c8801430250000160a867d500000c802013f6fc00580803a6d00114c806275d96001260800ceb134734820e080264b002e68802a2b8ef4003e0a3bc69000008807e081633300033481840800dfd002514800208003c700afa0800c080033d0da1b8800a9831840006086dd290000d8805001d9a80010243978001a6fd98400d61795c8001801ed0800ae5b6e6c02240802755076714804e632168000c080016f01ec8080221161cc0036080085f00f6f0800c080219713c6f880e00802ab90006c8806c0e3ce0004c08000ef03835882c00439d800ee0803d19002724816a08000c107031881f00814b870002e880aa0b4e5c0010081702d000a2c80ae32a3d80006081a1d10001ec807e0801a350014a08014da09f80054080472900047080641022b800b008168d1000118802a49a0ec0010,
  0x6f088000614727400182a532400300c27ac002408008ef001c9c804c06987c0092089d2800f0171f8800462cda44012608032b7079d40807e0800a570139d4813408132cb0008cc805e080007f545ca0802008000c502c4e0804c08013070360d8803e0800a9f29f29c821a702df801880553b8002a01c544001838fc2c002208013690750c080f212561400e20804819018498804438c2d00168081023d0009408010019c2000540b0538005a081544f0011dc80680803991004ebc82d603b84800400477a800060800b93009f0c803c071784002c0803fcd003364805808005cf177474809842d43c00c00bfcbc026a3913480010080028d0db9a880c0083748002a080017f675324801a0702d001800809c49001990808e1ea614000603c078006620328c006008004a96147b480aa80ad7800cc,
  0x3f70c019c0cc9fc022408034130004ac80340800c5f4ee5bc8044026e0c00fc04469c001608004a300c930823008009c7006170819238542c0010056e14005a080041900c378800e2acd0c004c91cbfc006c08060e9000a44805a57367800249c0d50003808011ab492be0801e08001fd02b19c80ca1415d0001a080079f080094d00239d000a05da3800ba0804963007bcc8026448fd800a808001070c3fc8805446ae90006024fb300036105d7c016c080021d06cec48020100002b348fdc83d608004ff0533a0806e0414a4008e08008690056288012080118d0dca7c808a08038b70316508030080986f00ff90805c0801bd903cc08804e25d61400480852c7b00008c80340800a8500eab4801408051b90040e4801e039ca00016082d0a900072c804a188960019e08018e5054644817208005293bdfc08042081a82b0001ec802403f3e400381f061c0036,
  0x17e2b800844764b0004c080067f1e2e68817a0801a690011f480380800c0b040034801008319f10001a48018060e1c0012434e80003c0801d410103f8801e080061f2870f4800608001a5049bc0802a083aa8700012c8012124998011c080582d0008b0829a3e97c4000a0808ce900b5f8806608017d507af1c8048081609f000c0c801e0800b51186510801a0803aa902656480724941f8014a08000470648ec804c08673c005406204c000833e9ec000408001f302d45c801e125550005408008836c86e880142433a001d20801231006024823608042cb02f3f080be0809a7500468c808c08016d90041148090080685d00031c84540800f6b0037ec802a06c7e000180801aff1d33d0802a08001b705b64480500800be96c97248012080a993002cf8802808001f300b5c8801a0d0a6c00220800151975ff080060800581059cc4802c079a74005401f114002e0ace48002cae6d100006,
  0x800ab506ef4c801a080033d00caf08064080429d010218816a0803c350009ec808408041f9001b4c804894577c01c62b3dd0000e086096b00011c800a8b9e000066080669b0005048024ab0c0c00140228bc00180806c7d005b1c80887a7114007a086740f00013080060933e650000348040c7800c013e1d5a8804640818ba700074080b208080e1005e5c81347d008c0052080049302943080060804f81003c548032af62e000280803e4100e190802a0807edf004074800e0807267001de0801226dc7c00162db61000aa0802d3b0018bc80a0080143b040fbc800888a764001c0801c4f002364805c080bde300a2ac806a1ab6c800b42b0500000203b4d4003c08003051151d4801803c37c007c09b571d00000c801e0532e001b2019b5c021a128fb800a40808f53012c40804208006410054ec810809769c00ea080846100d798809608001af00bdac81da,
  0x801d8905016880340a6230001e1458540056055858003c3a07300016203ab400e4080024b080059500caa50018080291100063c8084080134900bfdc83840cb72400680966ac00705c925c004406a82c003c08003d703b24c80cc554b0c001215c070007c080033796b988804208001fd021264803c26163c02342a6dd402120802197006710802e085632d00003c80080801549003e74800c57ab5c00847ed774001c09a704005a080003d096258802001a278000602d644003c08007c311c674804238771000040f38880032080245f000f94800608008f50c7a9880b80800a390117488240080006b0baa98c1020803c85030774817a081378d0000f0830207880c000c01c45400240daf54003608008710056808078080025900887080422c90cc00420388b8001c1b22b000246800280060051d680012,
  0x21c840012082d11f000588803808032ad0632d88036be1b64000a081b4e70011288002a4e9640012082120006008003ad09e1a08028397ad0003608023bf00087c82100801b7303159c8032080157f25f4e080f40857619000138806e08030a300056c8028080122942c41482e423197c013e0800b992a0298800a0802d4300126c800c038ea400622bfd3800b4080e143002150811a01abac005e0801421000fc08162080230901c434801e01f4400062036e84002215382800082adfb8002a4f7c240060082162f0000dc80280214440032041960001209063a300001c809a080115903085881860cb43c048857b4140012080f2770007a88012080068505aa1c800a0985500006193c5c00060a2be800140800c4100e330800c080061f206cf8806637381402e2081df450005f8803a08005ad54b2bc80440800665099af4800c08000650334dc801e,
  0x5f15800840801ca500271080900800dfd05191080300229f00024080064700b7f8802208004ff03c18c807e08043cf03fd9880ea08001a5080082100c57d001a5136e000040800623080063d0041b9006c080015b08001fd060cc10050080be5d001360801226389404aa0800469061f28805232955c0024093ef4002a090c0c300004880e404f920001e083a4f50002948012080154301a640818c033828007408016b500dac0801208038e10071e4805a0800283006f088046110de40020080587b009e0c8018133154000608000e38e17a0805808000d308001f3054b110014085f1cb0001e881da08003d700d6e4804604ca58003008000df080016704f03900de1a6e44014005426c001e0f6e30001c080009d08000f1072a39001811d3a8003c080013d08002690242d1001408d3f800960802b6f018adc80280811bf10036cc80122fe0f8007a149674027c18c2fc01620800577007898804c080217d000780801e039e7c0414,
  0x4a194002a0b6c600090289900000608002b35090ec808408020ef00c8bc804e08001af02b7f0810c082ce490001f880660824fb500029480480246840164cc65e40186605c68024609a890d000014800c0a75dc0010080156718bf0480980802b6d0036ec80162c45280002080889100685c803014266c0016099598f000018800608001a5011b5c80c6080073701224080540821a790003d880b008008db03ce18822c08006d302e020800602aa44001e080a1b7002d78800e0e00d40076080c3490004508014080260b07d0f8801c080002b08006ad069c3101a408002691bc3a880c6092454000606c63000620a339c00060800d8d017e00802a080057739b534806611fae002e6080033b00bc9480929b7850003608013ed267d248162080004308003290b7dc1002808002cf04ac7080d4085d137000118801226ef9c00600801a4d0017a4805805d03c0156080013913f9f8803c08edd0002c,
  0x256f00004a1dd680014080493d03b5008652083f8ad0000b480f008001610764948018031404001a1fe4d8001c3487e0002c14f0380078485318002406f530001e08113e300034c802260de90000208004c1006adc801808036d1009634800a08001071f9db8810a2b6e1c0060023564006408008bf01020c808c292124005a08169d30029e08148080062f0106b080060800eef008d2481f8080202901355480d80800d690b0fac803824787c00368afe180006322fe4007808001150e5ed48160080585b000b6480c809963402aa0800b93108b588176126dcc001ecd2740001e08ea52300004c802a080122b0bba30801e08001f30207ec8030080abc100642480164fa538000c0452100048080263b000840800650fe74004a08015cd1fbe20807699ff240006044e3800aa7a17fc002a080033707ee00c00a0801a7d0fc95480bc,
  0x6fd0c001208006790323c081ea0800823aed56c82820800943013f08806008009ef5637a880b6082c56300008c801808018a70061cc80040800337019fbc8036080062b020d4880020814a1d00124480220800d81717570804a079ec4001e022b800016081d77100008480687f297c00f007985c01180800e3b007dac82dc080029542ff5480180800ceb00318c8044152b3c00240809343001de480a0045e1c003208010e7007958800a0494c400900800c6102559c80b008020b9000d3c804208000670800133032e01001e0c118c003c05d76c002803e91c00d80a574400f8080049306abec81a80802275009d7481460801835001e80803c080083300210880360802add001f3480662cfad000644b1b1800240c8640001e086a24002a040b900062085119700008c80b85724cc00ea080616f01e97880de080033501d22c800208005cb0060988048b8ac08004c080079d0ca4408008,
  0x2b034000300291e0048c044008002430d780004608008dd8dab3c806608362830007088050099368004604905c001e08001331b60c0802a0808df5001fd4800602f22000b602103400fa01b30000da0804a8f0005fc81128b21c80042080038b016a4c801a08479890000708018133340008404dfa800900800277012bc8805e18681c004a0c644801060800eed020a54803c247374002435a8f400deb922c0047cb3a308001617867400087eba44001e080015d01c39080ac08058ff0251b88014684470005850cb2000da033bec0042054cc8001c076d1000244abba8009c08005774699b0802c08013df007c18804608a31ed00009c80e62fa400002408003a102eb9880640800949001c50804208026f5000c6c81da01b1c800f008002e725a2c8814608bfb0f00001480cc02073400a8,
  0x1a1c8039a080089b021c3c813e082db8005c04ff60000a08001f7733fd48026080007f05c200804c08020b9000a9880060845ebd00003c807a0861fe50001d8801608009d91f5aec803805aadc00120387c8005e08003970fcad4803e150f10007e0b4884004e22b17800040802fa501c290816e0361a400ce4471e80042080118102c704804e0370b800c0971738014a080107900835480cc0cbb57b0000048252034178021603f8fc001c0800edb033c0c800c02f07c00124ea2780002222224001e0adad71000008802408054130232408024a71e48005e080cdc1001f148018514644004808009c7a1d0cc808a08000257bd75880240800841009a2082302dc34001d80800c1105253081940800a9719afd8800408002d7099c608002067624001c080353b000e64801a080236300af90801c12a5d80006019be4002a080043f080055d006b59008c,
  0x8080210030c0802c08000bf40a4388306411d1c01da08046c700186884800800e8f4113e8800a08013f900cce4808a080017510f08080061135ec00320801517006890800c64e26800520317dc005a0807183000c6080620802c09011e548046081d08f0000f0803c0800f250180d8800c08b04670000c0800608041ef00042c80180563ac000c05f784000608035bd02922080020daa4400a03000003547ba4803802c134041267cb18004a08424670000c4804608042cb004cc8800608012790021fc801404748c001e16d618002208057af003f6c8018396f24002a0800059029e50812213d83c0112080050b231d088248080009d044c38802a0810d890002e48004b66ed40030080020900ca8c803e069800004013ae800038080007108004810231d100040ffe2800360fd89c0026449d5000660228740034080064700a2cc80323d01c8006a080629f001dc4818e,
  0x3dd2000069f70f400ca080611300c54080300802acd0014a08026082a4030003bc800408002595a9b04800c028bfc001e0ef6e8000808072a3001dc8804e048b0c004ec02410006408032cb006ee88018174d98000208497e300023c801c08000bf0800161013b8500380856071000124801610b8a0005408000650a03c8802408002d70b1990800208e4b400d0080002f09b8d4809e080028d2a95b080d83d60a0038e0806a87000624844c080762d00493c8030227cec000a080c775001f3880500a62517000008800c08000f105f0c0800a080146f0e082c8006080b6630010e080020800c77002bb4801ed5fbe000d8036df00016080006d0cc7a480361074d8006008001eb03f9a8800c08000d30969c08048080cd810027f0801e138d2c0018080345500fef4800c01ef3c0020695c5c00527184b800140800eb1039820804c0e90e8003c10000670649b0812e085518f0001b4803a,
  0x7c6cf4000a08017c900d920808c025888003c081f8490000708004080010d066df8801401f760006a3def6c000c7bde3c003c08406c003607e8d00036868d04000e0804c8d0004a8801208113810006f4807603d8780006080310901f164806816480c00060802ce3002ef080120817c1700068c801c8e8d5c002a080219702802081ac2767a8041808006830a4298801a1c58fc000a3e70900008080010f24b200800a08003e5009d5c805c0800c73002d7c800639f0f801a408000471b0b20801c677f880014084c7f50000808010136860005a080244100228c80140800cf1230a5c8004230b8c002a08003970163c8805abcc24400de080a8050001c8807a3ec494004622a658003c04d4c000080802605019bd082f4072f28007002c62805dc08011c50253508008082a0a70009a08018080019108002c500c8b10016086e45500015c8032,
  0x804be90030cc803208068e1009490800c080cee300033880040806c29001e30805a0812707000abc800c081a73700012c80367cb64800381844a8005408a6ea100002080280800b030d77f0809e0812725000184808803ee5c001e0800fa10153a8800c0800083b67e70802c07a518007849af3800a008009a30aeeb88032933d3c001e080008919d9388022080166f0024e485be02896802360a057c004e0469c0003a06bcc4003c08336c7000474803207a3f0004608003c7036ccc803208000ef05f780801e080008906bb34802a0807591002290803a132c84002a02ea58003c080004703a230814658c4540016081f4ef0001688014080c34f000550805808005e7322c20800eaa0d8c001e0547e800fa080009702b35c801a0800a63002860809008884750000808576080069d10507c82bc100000d56d18c801208005cf1465388048055fc80066020cf400620800bc30013888012,
  0x8006d3033dc8805008119e7001d08803c080263f00092080c4167748003e080020b00d8a480f41b972c00ce08000610dd0188066080048b91b2e48034080026b01ed2c80422ffb2000688fc81000ee399abc00a8080085100297c8008080010f02fa14800408005bf00bf4c80500d28b400120c4658005e097fa3100000c81220800c0b0a841882580807f3d000538816608001e703c2c4803804654400462b79d001625004cc02d208072430002c88004763ce00002080ca93000154800a0801da706c228801e0801b3702187c80260803c9700c500801608002b300873c8002080035f3991f080460800727161d3c80a808131a10003fc803208000b51144f0801810000a30f8ba0800a0b27940026080109d082400801c01993802ba16f38402fe68b0f800140562d000be032dcc007208007cf003630802a0803e110005dc8014061c4c0036110488001878ede80022,
  0x8013ed006bd0807808001c128c08080020801145427834800601d1b000e223465400361ac4c000321fd0b4004c0f258c001e080011919c158801e081267f000d44800e080352d011ab0800a01d4240366080862f003870802a5adb24002c080151700b614804eab339800060800151db4e748036388570004883c080000a08019ab00ba84827e03aaf001d87719c00104180d48006a043a94002a08003fb19e450802608018d900a154801e0800dc9011378801608388930003b480300800f07001af4804a08001a37e7a08804608000f1758634806208017cb069d18802a9eec84000605de0800a2080089b00ae1c80ba08036cd000980806a09cea6900000c80081cf5dc010c080470f0084e480363cbbc8008c082e20500010080544604f8013c76e060010a06f07c025608003f5135720814608011e7357e8c80880803c4f000a14801208004cd8821e08054,
  0xde52000340804609000af8800608003b300bb44802c0816739000efc800608098dd000a78800408000df6a14008024d270f801220801b41013844824401980c002601b6a0002e08001af02891480541b0804007a0800eed010ec88048080a15300059881508428e8034008012df048be8803208052a500049c803a080009d029520800608021c112600c800808004c7019544802e08042c5020268802a0808f65007a948014080004f0f4754811a0abba13000008800c359360005e1217340054081b2c500009c802401ccbc0032080136d01f5d08010080035f0a48508026699e3c006a08001cf1b48308006078cb4009c11072400500800b6f72b1a4823808083ed001ee4810a08033470006f880a6080277f00b43c806608000bf016d1080500801777012650800a90a41c007e080146f1e8e20812c080f13d00013881a60807735000e74812c0d91d400a2081714f0001a0800a7a2b9c001a0800139080030106b7290034,
  0xa78e6000020a00ac00d2080fb7d0010a8831813f8c8021a081231f00126c80321b775000161315bc00080800f0702753c801c080004908000e9112b3d00800806511001384802e08002e3099420806208469db00005c819008004430b2a4c80a8080072700506480f03e30dc00a4732524000408004270059348042080004908001250ac48900440808b0900fd308030231950001e3840640034080183b123aec8056080847700bc00804601db44029608007db00246880040802291001ec080860805dd30004e480103a590c00260b4a563000008809408008230d0b60815204832c004c8aef340014035434009c03dd74016c01e53400f00c096c0036080121f3d42e080200818d1f0000a080a208ed7401d2080177b22e2e8805408044bd0052b0800c080043f026da8800e0805e210067dc802a03d29800fa083cc1d00003c81920800e216851d080080814477000460802a1b44a40096,
  0xad83800300e94a8003e01d1a40016088612b00003080147d41d8004c01c2f0008c090a4d1000028816208000d307759482f402ad3c00549319b400e2080874700f3c080cc1951980332080031d02aacc80100801145392a6c800608005930ce778804208017b9000bf4806204bbb0000609ae6400a801dc4400100802ba500285c80200807d45000d348022054b70001408000b503fb78807274a2cc000a302d9000aa08060bf000d94802806da7c004808018430236f48002084f2df000088800a080006d9230f480840b9c3400120f3648006c5371e0022808004c7003450827e32a9ec004e08000e90800119010649001e0824de50002a4808e081152d0009608194058078029e01c1dc002608003fd04edf08006168e8c00040802527013884800808032b300143c807c30e2a40060080076d023f6480120801c5509315080140ee8580034,
  0x819f97000094814a08001eb0288b0808208053ff03639c8012c2de58006e0e546c015c08007ed002b8482f2080076d025fb080ae3589a4013a075f200016905c1c0012080001d7ebd90801408016f90017c8800c085237500031080040806179004188802a05a744001e0805c8900043880180802921000eb880181d3028001408e3e79000010800603652c0010d4c0c401163e1788003c23842000d608a12c02d6776c2800c20801bef0081d480103a935c00ba0441900014080565f001208805a0528bc00c408006c501782c82ca0b8638015c029c4000fc1a8878001e0cb544002c08039af003c748006080602300159880060803e770009c48028080b215004164802c0277c400360800f7f002d58800c08038dd000af0801c0801e71016ae8807e0804bb3000d74802621425000307fe130004e0800f6b1dd2548048080059308f7148016,
  0x8ed9c4024e01ba30002208012df00159c803809027ab000014805e083528500054081321a6a6c013a0298b8000a080d5b50011648044081202b00029c804c055fa4003e4b4d0800b809e0580014094fe9d000020808a21377c001e08008590117d0814208001af00f02480f6080051700c120806201f78c003c08000171a3d64801008cc18500002480561be1580004082600f0001b080ae0802197002964802a048c60003608029d700d7948176a7844800ac0800287015bd0802c084d8330000b881ea12354c038007bfd400166e0bf800086427d8004073d118005a0800be90039cc8030109e840048063564005608eaa8000c08033b9008e60800c370e580088063b28005a41922c0032080189d21412080180800d2101bb50801c08002ab0aaa18807e081108700033c80420322c800860804bd9003ea481080c8b9c00fc,
  0x90592f000054804a0801a6b1fe1e8807608002bd046e9c802609cc8001e40800905503178826013896800ae01da7c018c0804417006d9c804e080675b01dd98804c080032900fb108024085e5f500007880020806fb500020c801e08a63b10000388046080b4bf004bcc806626cfd000e0406e7000d80804ac30043008004080010d08001851740d9000c08009ef006ae0805a0514140050080786d00736480ac0f5fac001e0802b99000cd88012080037710abbc80d4080047f91b9d4801c2c61cc01d6799e8802ee2503b4000a0800065080009d717ac9002a080860900c7bc804875d254000808000b53bbde48052082dafd0000c080620800d8b0e569c803a0304f8003c08000d3086b50802a08001850091d4810e08007cf00e46080c8302b30006a081658900192c801a05e4d80010080001d10f068800e35372c02b6080038b007920806801d1d00012080356f000f8c8082085cc800a855b4080066,
  0x800e5925a064801a01fbd0002a08566f500013c80460804627006ab082f410a3580002080195b11a9a4806c19e2d401e40803ed700716484101bbc8400600800101080016701159d00222e33e0000c01fe18002c0804d5900dff0804c08003356fea188008d970480070045d3800420801feb000834802c033dcc00600e086c012608009491111c080280d2f3000060803607001cd4801413c16c0012080119b000ce88006130a44002411db54001c01d19c000e071ab000e20963e4003c08019b50805a480b60802e25001c48801c08bea59000030819e58632c01ca2678c0047ea75ecc00309b2df4001a084a10000a0810a8f00090c8006080026900eb5080f80809f7d003aa0802a080008908000f1217155002206c7f8001408038ff0036e08012080068305fe8480529365b80018080003507f158802028afc8001e06c94400d0,
  0x8004a97fb520802209048c00600800d55027e348116db917002a008127f700343080ae0b8bc40168b7c86c002249cd4003020805dfd01798c80c00fa654001602fcd000204d7d90000a0461c40042295ab8000c18cba000840800371080083f004429006c2633400008506ef00018cae2000114665ff80022b0da2c001e08b95df0000a880720804c990005f48146080340f0086a8804008000e3086a78801408005ad00f4c083520801b3b00867c8032068e5800880800f4d00622881a410a820007e08000fb08004190289ed00620801acf00fd6080220805fa100216c8098c71464001242b138000a0809815000aec80841f500c001a080012501010880540807a65011090808208000b529bd4c80a401cc2400d2084f20003c01c8e8000a08127a3002e44801a0f5660001c08000830894d88008314278006c081e287000ec0802e,
  0x813f030001348132080016708001df01a27101f808076b501a8c081d401abb8003a080017bce0b4480082144b40034aa364c002008006b984ab74803c04a03c00d008038c902c934803c059a9c0030081122100417c800e15c3a0000c08016390a77988030167578002e4cc5e40078132bc4005a034a8800962af03c001e080118112f60080180800c9d20c6d0803c0813b1f001de8801a080b98300941c809a08003b30120f0802a0b95d40018a11edc00248fcb8c00901dc5bc00ba1aba1003f2080d4a500029c8072d3134800f408001f3421ce0812c1f882800080804ad5000898801208026590015c4800cb7f034008208001bb080059f0092b9002a0a9397700000c809c08008f9d6c1dc805408ee64500002481fa08000b34a0d7080240802be70032f8803605aae4000c1df6b40004080005908000f102a63d40067d8110002606c4fc00520803d9700ec408050,
  0x117fd8002008088fd000638802e365124014a04579803e408feb0006e08026c9005c2c800608007130020a8805e0802f7500d464806c1cdab4002a0a644000380801a7b19eb5080162d59940008375514001e0800d2b005a28805270b05400021580f000300198b00006080363b00156482c2029340016408002832bee68812601d06c007204f6a800360327ec002e034980000e8ada6c000c0805b1900031c80220800407018d3880320803e4100d2348036080d4f900029880520800a8b01b6b4801a280000576fde080940ae1f8005c0800065080064704da81003c20dd4800b2080013704e7bc801808009eb002f648012080015d0289b080203ca0700076d8c69c001e08020c506c8b8802a0800955032964806e080095938ab18804203feec00160800529009a388018080ea4d0003d8802655fe9400c026017c009a2d11b80362,
  0x81d9e10011b4805abfa520001641343c005a065e8000ea08584ab00024c80145b2ab4004c1ea25400d208021e90006d88030080f281001908829005d98801c20817a130001b4819e08054190009f881a4025cc000162629a4002409045c00180800971c2e5cc803808004cdbae8ac802240e558001880b578002008004c7089f0880121eda4400420827e9b000350800a1ec9fc001e0800dc7009300801808002bd0936f080785ae760003608002e3006354800c166ddc0018a418f40042080036d018a98800e08003010e51a4801608000e3080029301626101b80801db300aa50819c080157d0a0128809209b44403a801b4c400280802a4f000594802c0807063007f7c802e080664701efc0805a081cb230000e4819e0b859000de08001e7012ad48026080098900344880101973b8000808051df0107a880c608074dd00dcdc80520464b800260b291c000a,
  0x8006110067688048054948003631e93c004e066240019801f3b000680801a11003740840008000430617408018080025f0b56b0801e0801d690008048006098d561000018802c08031c7003fb0800a0840cd3000174807e0802b6f0940e08002080b50d0032b48072236138002408003ad00c2b0802a080079f002fcc80b208042d300232881a45783700062080429d002d4482b80800ceb011ccc800608019450258508066324d3c00a208009ad00ce60800a080002f080009d18843d005ac6ea4800f60801c090088a4806cb29a3400480800617012e1c80300285840002080044f00da20811a080035500a93480ee19b630002c12bdc800b408011ef07d890807e45400c00ca08009a31aa600802408035c30005e8801a080146f015cbc80e2080010772204084a60800161049624800a217e6000022a017c004801ca9c00060413c0000c080b27b000ec880c4080fe75001b60803612a8240050,
  0x5161000400e6610007e0817c5d0016ec8012037cb00020046850000604ccac003608005b300c1588006080016f00d30480d2080062b0c6f9881bc02e19000066d28ec007c1d646c008601b02004ec0807e29005f088010085506d00013880c81c3358001c051120004e67beac00187d15640060080d8a10015cc80020811083002a708058080003b18b820801e08002bd03215480360802597017718806c08004fd66c120800206a8340028076ecc0018080032901455c802a2469180018040638003008007cd008ad880628bd83c01f605a048009e080352d00b0a4801c080059f07f9ec8006027f1800140803feb0014e0802e4a919c00021364000042159a5400280805d47002004802c1516dc001e0800935494848804608079ff000234806e4f013000d808536e100008080ea080213500971c802808147a10005948042,
  0x8015f700274c8144080263500191c82d6080a8e500073080125d52040070080180704c98c800e080003d1de8b080060d28fc002808003f100cc24807a469760000a084429300011480421166e80042100009508355c808a08002410267908020080100307249080060802fc3001b1c80047c12d400560802ec1058cf08070080016107a73080ba2f1c0c00cc08013f9024c54818c08002ef29352c81888d0e8c000a0802c59001d88800223239c007e0803ffd00687880160802d3b0097a4801e08000a308001c90178e1000808003f1be06708022056de40008080c24b00017c80821ab0f800540c993001f208155f50031d482c408066e3000a14812c08029470044ac80081e731c007209c6b8000a0800fad149ba4806202ad0000129460f40036080076d066a108024080262700083881120801c33048bdc806c089bd4009608001cd01fe0080080800e2f07c7f0804c0802029044f88800e26a1b40006,
  0x8667a900010082b60800a61017fdc84743e9904002435070c004a0800a9916c93080360828f6100025c8060080153d04be54802205c9a000021cd3bc001e080259302d8608040054d2000020807dfb0009ec8028542d9c00144dbf340046080473900d368800e080008901b614800a6a9338006e08001f300b6fc80820d01e80008082b06d000b08800602746400e8080e3fb00038480ae0c9b40018e603cdc01480808d8500038481e8080038f017c8481cc11874c00320762580222227974005a02be500010080191b0020d08110080819b0014b0804e0809c2f001e14800408b5b4003636a980001e02d894001a037db00054080006703b0488034080015b054600802a081caf900048c80b42e050c003208004457668e08006087db400e201c0500068080015d08003df02024103c608038b700578c800a0b7960003c0800949629b388092,
  0x18d084003a045fd8000c080475d0012908012023a3c00a808026c9000c54801a0808fab008f0882040418c0002a01b5140052277ae8003024fb28000c080546b0009f0806008004ff80fd90801253a29400060804be900d860800802c4b0000c0800277174598802203decc00021f26b000a20f2b1c00d25af5a8007808003a9048db8803435a81004fa0c442c00820801ec5010b1883980800cc7001b8880160847e3d0000b4800e0d97c000220800a214b6fb480240800e5700d0bc801a0844d0100028080180893b0001019677000020a23bc000c033974002e08006f116b7c8806c0800bf582d9a0809608b3d7f000024803816774c000435d5940072084dcd500010880b48168d0001a349124002208008c31cea3880320800b3f01a4ac81180815043001794802a080038b018570804a081f9b50000bc801608003a9088ef08068,
  0x6e59d0001e08002cf033b84806a215760001801acd000060807a650001ec800208037ab000460800408292330006788006d94f7c003c080050b004d1c805a5a50a0007843cdd001981ac7c003ba082add5000804815608010f30af0208026b029fc004e052c88008e0800b9b0d30ec800808001990ac7748078020864001e0800d21001220813e356a94000c080006b0341fc8028080010f018f24818e252be000365b9d54000c24c16c00060320f00034629fb8001e08006836e4e648048080012503f42c801208a4683000018806c04f56000781239f0003e08000b3080016101cabd00f6100006124f9f886542cc96000240843195000068803a48f8ac002a08001eb07e330800608005ab0ab6e4803ec779f8006408007731407c0803202d50c001c78f03c001801aa9c001e06a9680030080fcc50035b8804e0800bdd0032648020,
  0x80057703fe4080960804adb00a1ac85c4082337700029480541ba4dc001208002c5265740802008000fb080041b01e08100280828313000c90801a0800fd1005a8c8004080a0db005a24801a08009238e06c080280800e4b0017708002044a4400060841c47000520800a0800a63048cfc80b40802ce10a764c802c130eec00300800d87002ddc802a333008000c0801591002d408076080492b0084b4806208078dd0046f0806610d144002a0a883000be0cae2400c20807f39003a9080ae07c27405c4ac2a54013825d26c00300805cc3002f1480a6080015d215130808a03c0cc003c080015b08005930151150006592788000668eecc00541f2d5c00320554c0000c0803dc1009e4880580276a8003e117e0c001c080a4930001bc807a0803c5b0005f080340872b80024151320000c080006740d5f8801812f3a800380800115059e48808e030054000c22263c0062,
  0x522a00130d17840002a09a6f6f00000c801208adc8001a50347c001e22ec68001608001df1b13a48036080036d017dc080380509b0005226ba04003208008bf03caa8815c10001cf0535708036080348b000efc811e083683b0007f88090144b580056080635f02301480580809cd900057c803c080c0ef001ee4804a0801c8b0020e0802e0a901400183e7d2c0084080491f00c2ac803872dd3c014e0805f470005408150080045d02ec2080e608010210015a4823e18a638006c083d00006e080035f07cbc480760800935002c8880500801a2f002dc8800c1cb280000c081c5d1000ec8804608003350070a4800e08024dd00b24080221330ec0006080010d08001751c6e3101fa0b62540030600b54001e048a60000a080ecc3000144807a08009eb2af8d8805808018b9021ca8801a0804a030066ec800ccaa1ac001e366e60005a14b5a4008a0812aff000218804c,
  0x8001fd0413748048080016f13478c804608001a30a7c10802c08acc31000098800406cc9000180c1bc0006c0800a9703400882280801b2f023cb881b02c26c8030008094b5009b8880300817a3b0002588008025a38004608004bd127be4803e09f740000a080019113a6dc803c08004e1062c6480682a93ac001094ca6400981e4e64011e08001a580458880920806d4f0003448018029074000c0807af500a60480b4a886e4000a9091b0003e09e48c004e1f4f78007208020a100bb248006084bb470000c880282271a8009608002d70a044c802c080188500dec480183e0bdc004c080013762a2c4801e0bdb7000ba080011508001fd02d0b5001e478920020c290408000a021d14001418d93c001803cecc005e08001bb0796e080d40800e17002a3880585c1dc80044083b0d5000140806c08000ef01b06881f64471a40090080035506ab3c82de,
  0x80ae9d00436080287e7d10004a08020ef0057c480520b0928006c01f14000840857a5b000078803608061ff00fa5c801a08007b50059d8812a4180a40192080b64700096080a212a74c007a03d8580096145fe4009a080010d174168802a080c4d3000744806208018d7091df081960804111002f7c813a02c59000700805243001d10826a08037a30071648018205c5c0050075824001e08009710027d0800a2a96fc0008036e5c001c08009350020dc802426df8400086af5ac000c01b40c00ea08020fb004210822663c5c401860803b8100271880ea080401b0004a48020080040907e074803c0328cc002808009430025a4817c08b99c00a80820cc500073480f608001b720edf8816c0329d000480808861002a6080267c497400660a4e2e100000880a6080067901af7c801208da2f100001880020801faf03ec74800409114c00c808015b500254c8108,
  0x80015b0800167055b61001208000c1498a2c818007323c007e08017ff04bb40803295d1fc00180d4a4c004c616fd400080f6b54000a0908329000030800e2ad69c008a08010fd0805c08016019fec03e013285c00e203bf1001ac01c058005e08005b37a0c7c80664b7e3000320809f89001c1c8058ba270c00380446e4019208008dd004fd88124129b4000484f02f000140ae1dd90000088006080760f009164803a08012530943088002080680900193c802808011ef000ec4802a0263a00084060708001a0802fab004a74803a3e79f0007808003e50381c0805408165ef001848805608007550026ec827008b7bf300002c8192082153f0001e8807616a9c4009e081428100014082e8080092b41cc50800a02f5a40014cf4c4c000a3cb0a0003810001f700cad0801c03db78002a08069890006cc800c2012ac004208054f70015d88074,
  0x23ceb0004408011d1207848801cb88b70000e288184004208009070019f08018080014b00df00802406e6680028080007f0305e880300800d8502fce8800e0802b990b9a7c802408005e70bfce4800c08e108f00006480a2084c63700036881ba097866300000c8392bde5f0016c05e008012808060bb00158880ca54f894001e0803fd300c558805a0800b23004e84809802d30400240809949002a7c80221034b800420800c31009714810a08146a100029080062ba3cc0034080018d42a8cc801e0c1b0000080808c8100f550803cb9ecb80048166dc800102f7ac800060807d45000324804acb2b88002202ae940014080d6430001b4801e082b6b100038081243d0ff80144479e5000d82f4c0003a8080214100ed30803008016c302fd908032080056523b78c8006080103d0587e0803c080130d23ac28803619b5b4000c1eaa8c00300803a5b05ffcc8112,
  0x2e98f0005c08c8e1300009880280942b55000018801808002ef0518e8805c08001eb012980803c080214f03b3f8800c080116912e4b080481c34e000360805c7700278c8028080002508002693aa2bd012811732c004008018b90016ec82642aa83c02b41d5bd4001e0587180070089e2670000a880382d0938002a67e2a40066629d8800d008010af00a7e8805008007c93c43d8809c080013d080037100ea8100c008000a708000b3197801001e0485e4001c042f24002009b13df000014805e082154b00009080ba0802cef00e394800e08000e317f90080824475c400960d0b30001808010790316e08068080e80f000110804e46661c001608014b1000cd8805a395e440186080993100055880da08008150387d4830a080203301038080d8080077300ec708056080037300bf54806c08001850cb60c80460800acf020c4080780801145003c908248080018d232cc080c00801efd0d49c08046093abfd00000c80124829d000c0,
  0x486e58002608000fb0204d480045a702c001208006cda6923080260801a6b1039f480060805cd70005d880d008013f317ee4880080a0d4800580801a2d00abd882ae080795d0007648094096519700000c80420805f99006ff0800e0800269033634803c08006f100405480060811c1d0009d0807008027a7000c30802a080136700f68480e401fa040036080e3c9001938801a0800d8b008354801608005a70139f880aa341f24001008001cd0d99148018082425f000c84802608008a505efd880be080023902a8dc800e08016af0390a08006080689900e90c8018a0df44003642d2e800b84443a8012e2c9ca401c008151a9002a9c837a080c277002f38800615a474001608001af1863c0800c3c9f7802b27fba44001a0800223080029500701100c40a0068014401d5800006032bec00085b90f4002a8b7dd0005e0925aa100000c802c06977c00300816f9300017c800a0800d55009d08800c,
  0x801337000d1c80340800dcd74c8a480960801085311eb0806e080035b459bec80ca2df9000006080276d00603c802a08005036923a0800eb04f440090366bec00ba26d3500258080021d0d454080300800115021d6080e408014330abc988198085ad1f00005881422ee38400020853bfd000220801c5828e8001e0800b4739284480368a46800006495624002a08008bf0035a0805603277c000c0802ff500067c800a080092f0c244880080802e7900176880100800cf705ff888072809cf40114033e7c0180cf915c011c082fcc003a01cf20000201cfdc0006135df000667506d40046080022d1b307880e4080050b2de6d081b208031430063dc804610000137ca040801a080033500972480d214dd58009a100004397b7a480322a7810000a0cc93c009c080664d01125c81a60803605019d4883ca7e2d540032081ba2500014080360802eb700910480a6,
  0xe1e280008080442901da08803a3f7014000808120790001e4800a0f0b7000fc0801ee301cbd880bc080052f1cbe008010080014b0460e08050081171d0022c080041a7a68000e0823939000d04800c73e20c0004d0467c00ea0800935183f1880480be45800720802cb301659c816e095058004e080377500048c80bc082d47b000064810802e90c055e1adfc80018080058f0cf4e8800a080050b042c548026663938001608003473b6ae4801206871800de082d9550006848008080008908004c10288ad000a0800815bc8c98803e12a9c400a606add00020100003d4d3410802208028d9001d64803c0800c6100480c809c1827fc001e341700017c12702800d002812800ec1afed000c6093851100001c826a1ae690003a0825c7b0009fc805008001a30098cc8070021bc400e0471d2400281384bc001e0803ad500c0f081681a0be0000e,
  0x8029830016f880ae0800b1b0121a4801809396af00000c804a03e5180028464748000c0800d4f02a2d0802c08106390012f880060813895002e84805e081643f0002108132080032b05c70c8062163fd8004e027cf40016080019148d200812e08006c503808c82ac08059ed00410c8082239388000e0fadb4001015888c00960802ccf0725a08020083d4bf0000a08052b270c400de080ea5f000540837808046a90062d080ec18f51800ca3ef184002c3d3e8c0028c974040014080364d0749cc8004080032900609c8024231c54001a081aba9001270800cadc4080076080e657000294804408003f100691c802804a514003e08397b100066884260a0abc00280803991000c2480120e6a78000ec79b1c006003d75c022e1a8b400046370bfc002a080bf33000d20801e0801dc500ddf4805402124c01280800b2d00206c8120081b9370002fc806a,
  0x80038b009778801c0800175250290c03e1f81cc00240801f970605548034126ec400260802dc7014c0880166ebb540044079c34016608f369b000018804a080065508ba6c800a08c49000b0080007f1b9df080420275e40058111cfc003e08057e500aac0801c133188005c080b4b50014b080d0088a2590000308498081069300018080fe0fbb7c00846be55c004c08011a50cdf1480801431f400460e64480038a0f3280018065758000608032590582f4804c100001f3edfb480d2082b4e70002d08012500b7400181f3b0c000c0800377074e74801208335410007e08014077a28000c080368f003be08078082d4af0001f0804c02050800080800cb5026c4880ba08101f500082480d20800d2b092ed081b6a928a40334080155f0012b4817c0801eef08b83480e40800755d8aaa481920f47f8004611d9e4005608163db0002008016080147500297c801e,
  0x29c0c0000a080037702583c80123b4f780050080227f0014a88018b6dab80066080089f00412480400800c1121f45c800608047b1002e20808608baccb00001c80b408018130012c4850a08005ab08007130052790354025c1000540294f8003a082ca6700024c8030080023901f554802a08001c10151e0803e08004a30140448010109e240020361a6c001c08005570651e48050080113900bdc480700802fb301de1480560da4a0002803e19000540801a9305df788020041048001c0256500006080025100857480060803707004ae8806e08052bb0070fc80120684380028879378002a08205c30009fc805650e588003a35b284015608005990cc8588014999f80000a080058f34eaa480aa0806d270004d8804826aa88056208007cf004bb481f2080060700432080981422100058cdbf00006608133cd000ce4802c04f12c001e551020003608007610070dc8006,
  0x2a70804b0080011bb3bd588020184df800060801e07001694801c08003df22088480140804db100113c8006080127d270cb0806a080082100459c80a83f5ff4000c01ba44006e080050b004fd8801257ecec004808c60bf000014802829861400680557ec00540801bd703c8a4802403611c002408026ef01ea6480301c876c00720db478007808005c9042b48801c0805bb101b120803608002690505bc80140800a850017a4804e080032bae4270801055737000420801b4f15cb04800e0801ad500f5308018080060d002e00836c08002a108004e1006cb9000a53826c00200804c550196548028080080f0241bc8044022e14001014b134000e0887ff10000408028049050000208ee2c0550080022307254c80180945853000024809608000c10800305066391006ec0dd54001cb870640044035534001c080042d01f44c807808838f7000024802a08001b7030a98804a0800fbb158bac8042,
  0x26b808003a09a420b00000c81dc080e66f0003dc80300800b1506b644804876a47400ea080275f0244e882520802635000f44820e08072770024d8805008007c33dbc28800a01f23c000c08002690800293017e45006e084261900005080900817807001190801001f3b00036080047f11e47c8096083a4410000d8804e080b6090009cc802408046df00584480fc08008bf09c2ac8048080a76f0002048044220a74000c0803e81004b74807608002e70100e0800208372950001fc807802291c008eba309000c208010c901325c8042335ea8002e0c042c015c0a87d6100000c823604acf8020e02009400a20800fd10442f880980b17b8007c080015d4d1540801a0800a93017744800608013ed03638080580814aad001a70803eae72d400120803899002c90805a2000d400220801f9d0a34b8800808009f702fd28805a462c74001e0c3028000c03d06000460800061080013703471d006c0806a7501188c82fa,
  0x8001e74d35b0802a08fc4ab00003c805a0840543000078806e0802afb00cf94806636cee000820913ec007e08afdf5000060803c08004cd1175b880c236769c015c08001330af56480ac088cc2700005480060800985002ad8800627d254006208006f100b488801608014e70beac4801808001f7046ac4803c0800bdd06564c806008004090296ac806e58a9d800c641d01c002a080046392b9e8800a8356a400a808000652bea8c806c0800067080014b04fc2d009676818000da2da354020208000df0800175086b39003805e2080046a5e1cc003e0800097074f908424993c48001208001370622d480380904e400040804d510007d4804208004ff3175f88044080033730bae080420803b5f00901480660e5d30002242b58c003680952000061da69c00320813af5000170800a5b851c00120eb7e8004408064f700113080b2024954011a080085fcfa0f8806e081f1f9000d34805a,
  0x80031d00a3d4800c0343d4000808036ad034d8c801c0a8dec007e08004bd05cce88036080045501958480c88d2734015441102402a009342c010808053f30071648056080959b00719880340815c790002a0805016984000ac08001cf080044500a9f900380e2e28003c08217f9000c80807008000c5080013d028fe100266deb74003c22f2a4004e080025f1946c0807008014d50367e0800808001c10236f080040801181009b58807e0d545c000208001990db998802a0803c11000f2c803c080165505b3fc80dc082c6c500015c801a080085f023b70814a0802c6900928c8010031b9c007408d827b000064807813a18c000a080015b014eb0815e08004eb005e9c81089d78dc012c0804f090069d48022081fadd0002b8805c37fc30000a20000074c566c801208001b103ac088002530e1c000c22a7340064c26544000808000a342ee24841e4b92880026080467900032c808208366c70000488024,
  0x800049341484803608099e5001e6080240d4da8008a05b9d400200801069007604804608000b50153488006080096b00201c805c0801b9d01e5bc80d00803437001a7c808a080006d0426008020406dc0000409ee3800560817b7f000cbc8018080a4e10002fc801c9ddfac002603bee8001e08005812579d480040807ce5016f5c801e080428300b98880cc0800fa10039c08048080032b00cf30815c08001fd028f98808c0800a7504b6a0816c10d59801461d09bc03240803b230052f481564d96d800421a872c00280801253002454803208004550f3d9080161239e4006208001bb09be60801c0800e9b084ca88006080029308004a9005b4500601fb7ec008c8e303c00dc080019112a8cc800208006f721cae8801e08015bb00253c805808008416c366c8014081c5df0006a480b8080016720120480c20803d75000f80801609dd6401ee082ae0f000148805e08008511a63348060058e0c00540806d6100366c8048,
  0x80010f04df64803c080070900b22c803e0817d47000a60800412f4c80042080050b0721a4806001e654001e046de800cc0811eff0024c0807e3a42ec00120800af10145e080062b33bc00260802e9d00fbf880ba01f9ac0006080594b00b918823a08073c901270c812008001b70947cc833410e06c0012086b267000168800c0c561000120ef2a4003e080875b005f9080161f37ac0008297b5402e651c5b801e608007db5f8d048050ad4db4000421162c0006829998001e08001010800773010af50008039704001e4dbb40000a1a4bac007815d0a400aa0801e3d002998801608006c506d68c808c088330300008c803cc5605c006c044f4400069cbea80012080063d34708480c6093148001c08003d14276e0803c0848d3f000048800eb7274c00f6080143305ba2083ba025d4403ae02f2d0007e01a8c40004,
  0x80be9300437c81b41b1704009023adec0006d58358000e267e2c00369e6aa0007e13bdc4004208000a7029d2080240803d1b000578804864242800a803f638000a080065509a77c800c1be814002408001fd403ee48236080033709d1c8810c0800593041ac0842c08004e1008ef881e8080114500ad788052024c84004e1ab90800361bdddc001e0800f433fef10800c3383e8001e08005a70dbdec800806415c005808007bb0194c480080800e590022548006080194900998080183986b0009a69ef34004442b47c004829a634008a080ff8f0027b080d2080268f013754800c0c30d4001e0801d530028d880f608fe9c02826dc47804500800d3d003238815c08905a70000708006080538f000d64806a080038f09acb0803c080014b1e18788014883d500022080b93b00ad4c800c080047f02538c801e623a180026080064d015d54807c,
  0x80013d110dfc8182080125f003b80802208009050042248008081e18500008c80228daf08003c08001cf0b2b308026080132700268c80420802a890b09e0806008fc60004601b024009208018d100aeb0801c081352f003588804208010bb00309c802c86d5140244a4295c00f602ab8800080802867000aa880160787ec0078080009d14fbbc801a08240cd000488805a080101f0572ec80400803bb9001adc801e0804ce700073880420f4704002c08003590044ec801c08003ad7238ac80da01dc9001860a2cec00f4081c1710006b4833e080f8cb0035608030038ec0001c081003f000438807892ab580048026e3800120804d1b00927c801808008ad00504c800808003a908007c3003f05006a0839dd30002108228080003d0d5c0080c657dcd4000e0843fa5000328804609a3fa700000c80081d450c004608003a100ef10800e2ad2ec000655395800360802e5b00f9d4806a080011b018b288026,
  0x80011b017694804408018c1055ffc8042d72e9800104c4fe800720801931006aec80a2080107904173080260a11ec000a08042f1001dd0803c08005ad0078d88068080e695003cf881ba20814c01d41054d4000608001751a7d8080180848f19000150807a04a02c00063397d0001c02f7a800020807d1d0015a4807233281000cc033c680042085a6df0000bc80405b4a9c037408030fb009e148046100001308000b5685da10042080006b08000f11a57dd400208007db3725f880180800d4f4f9238800aa4424c004e08422b30000d8807a0801b25009eec8042080475d00064080160a4a6c00bc08001a300e07480be089b200332080396b00216480a0083c24d0003cc803268db38001e0df04c0006080023b00d6308010080189b000a50805c08028bb000ea881ae080fd990001bc803004f9d400200660ec001208003710266d8805a0802bcd001e64800408001df015024801208004a31a6ad8823a,
  0x80c179000138804a08000fb020dc4801c3e81040072080555b0010c88450bde508000c083c39b0000f08012080032b05e32c800e4c7d70000a0809e470004d480143b1aac00160801cb7001bd8802c663590001808002f500d24080120802a2f0355ac8036601bd0007808026dd073cc080420b0c84001e08052ff01dd8080963786ec00520c61500002100001f33029c806c09786402ce08002b377e18880262f68e4016c08783af00002481fa0948ac9000020810e02101c00180803469000764801608008cb0093788030080068300841880660800d8b0e01cc808a07f3080030a99098000e0803103027c348012080008b08000c7120059031802db78001c0476a0008a0d5da4000c080027706809480ba51b040000c053ef8004401e220004c08002692341988104186e80005a08003a101198c8096027d6004502b4900001808073f3002e308016,
  0x83563900009c80380e144c001805d6f40022027fa8001a08008f9343de4802463964c00360810e1d0009d0802ebeb39c003629dfa8000e08181a900234480067e6e00000608a22ff000064801e01c9580054794590000608021af000dfc803c2287240028082341d00128480ae0801a17001320800e0800b8d00136c811202fe2000f20b80cc0010374a240036963a50003c1440a800360800d1f0018b480c289171801fc02e1d000140800d8b0041c8805201e75c007430e3e4009c1ec964007208000e52f4800808402537800182dc2a8014a65d41c000a080006d029760809e067f7c00585ce89c00300f342c046e08038990010f8802408022e10567f080060c37a4000e050db8004201ab8400060807b3b0032c8801c08008f9002040803c383028003c08370df000090803c,
  0x80009d01c630819608009430ae5dc821208352f9000680800608009d91f1864801c7147a4009c0803d1b03066c801e08017b9013578801a17e3dc000c06aa3c046008001df00ef7c82960b2c100022080738100162c8002080083f079568801c082f417000930800c854508002c080142f0025a080281f68900072120bac00202e8b8c0034082650d00101480428bbfc0008608001f30800455007745000c41462c006408009f7028a1c8026020cc801423e84f400303a75d40032080012508003f50197c100101a33a00056080109d0c7534802408001371b4b948028080031d02d12c8014076ffc00401c674c004e080099b0034c8802603a7b40012090988002442e06000c4080017f4c6f088044480b5000be0801ad500320480543a317c007a3de6e8003c1756400054926c080568080003b08007db056a490240080061105356880020930440004,
  0x72428000901bfaa0002e4e40d40026d2cfb80006020d44000c219364000a02328004645e1098012c080093510e9e080a81a9a10005808005992248e081d608000c10458e4810c2205fc000e0800305044a8080586056d000de080060d009a5c8032481ff000a6080eeab000114802a08002a100753080080323000010080c1490020a0803609ba0c000208a1ff30000508036080a1110008bc80942021ac0074084e5ef0000bc801605ed580048080009701b43880aa01f1fc03a8028d9c004c05955c0134080067f01545482820802597000c108004080b6830095288038254c78003c049460000a120d44006008005bf00821480180800cbb0e190c80420322f800180802fcf044448804208001af08001f301296d000e027cf8002e080042d0f5c1c808c0800eef2a448c805202b830000608374e30002ac801e08018c700b988808c,
  0x8016e5000afc800c0819db300008c800c292f4c00fa08001df071400829a0b48c400d812fe4c00240b72dc00540843a3b0004bc805602918000160efacc00021bc73000600800097080051b02c291003c08008ef00539880485fa3c800300804ecd00255880220804d83002c7c8060080038f0123cc803208e9400012080213502ffb4805a43439800400814ca7000c7880200836f7d0001e8807e080160700880480be2d00f001f808005bf7d43c0848c06f858005408001af06660080500c6ce000420804e8500469c803c080118101a584815a08143fb0021f08078d7304000680802a8b00adf080160800067071ebc80129fc1e00002b05f5400280545c40002080ba250001e8801206890c0030692dbc0004080011929d92480a8080008301d4fc8026080150b001d20800c054268001c08000c108000c502b3b1006801ac00006a01fee40038025bdc001e,
  0x99175500001480902a55b40004080215f005e2c801a8ccde00028180b70025403de28001808000a306dc58801205130400dea88b880018082e139000158802a080065301c8048012057190009a08004e102318480440e644c001c0800337062a9c809008010a50018cc80f008028ed0022a4800608000ef188730807e177e1c005a0bc94000f8082982500007081f63d86cc010a080041908004c7007671019808000a7026fe080480801b59000cd080b20801c1906d584827608004cd0069c0800e086262f000044802aa9331000220a964400560802f270042a0808a0800373031714806408001c197b3fc802a021450004e0800ffb002ba48012291210007231aa0c0014097c24001e081113500398880040499e0001e0804679038184821802e1fc005a08006f7049300803a0800a21225f848008080119b013024800c080263f001f6c8256082a3bb000708818e01a38c003c,
  0x8020e3001428801808007450ec5f8805a1f134c00f80514ac010e0802755000e1882500807669000fa8804e738e4c0026080a001000af08028123540005c02e3b8035a11c63c00660800eef01446880420aab840016518f8800300800f6b0583c88006084c7ff0000cc80245f91b400180b105400420800097230190800e033ecc001801be7400520803701007800802a77de1c0128025ccc028c085fcf500003c815c08007519d4d0c801a080440901d828805408235130003b080426235640094080011b08001af02cb2d00260ef2b80016080392500057c80560800841029a2080460829cc300009c80380b3fcc001c08033a1000504800208003cb08003df01080900365570840010080100320c67c80567c8490005808003710a41c080540802287039438801a08211f700124c8034080293f0049d4830c0800e950147e481ac26dc1400060803b7b000400801c08004d500c4988026,
  0x8003053a33a8800a60da6400540801edd00dddc800c08000e97ef32481a6080464502a60880b40800bc371c0e081240801c2d0045a881800800241015378801e0801cb709b5ec827209bae71000008801c2fc940000c156c48003602b53c01385b4f640032cb7cf8004e08009d9948b24802208fbc80024080002b08001a50984c1000e08006a10a7194804802cce400180801cf9159364807c080f1e70006e480203d975400280844e0f00018c800e08b52b50000408160080cfef000f008050080080fbe1fe081020840ab90004fc804008009712ca05481aa08f8aaf00001880fc08012fd1fc4d080da08176810001dc83400800d2b0a36748036162ed000422ef4dc0002100002b080003b0fd949003408005090d3b00801e080085f24f0e4801a0800779005d708030125810001808000350800295348e010042080856300be1c80ac08044c902e3ec8036ac2e88006808000d308001f704815900060b0884001e0805c8701d6e080400c1fe0000c,
  0x80860900a13c8024081231f0012bc801e08094010008508054452ea80054080009708001070b344100100f28e00060d55a60005a08006a10028448014182aec001008001c100b2d480020801f0f0034a0802e080275f00417c8006305b98001e080019127b10c8126080010145fcf080060dca1c006c08cbdc500002480502f7be4017808069e3000b4c816408020b1000df4801208f6181000010807005f0100060081dc350000f080a20805d4f00036c80140801c73002c6c809c080b07b003cf48004080df850047c48012080210d076f2080360800f0b075a5c8012080006d0f86708012080074b012e1c80780800d6912e97c803047792400d8081f29b0009b480920800599007eb8819c0800ad9146fd08170028550003a0803d3701dbec806008000490800107103b0d00420800c9501f518802608051890048c48022080090701519880a8019c080008080370700f0b8803608bbc4000c034b1c00a608004eb3062b880265847340042,
  0x80157d002a7080f408000f109dd58801a,
]

theorem S0 : RSFrame.seg 52065436000000 52065436998236 0x410400000110500114000114100000414410014410104104000000110004051044114411554015414015514414545555515555414514514514515514515510514545554514515154551514555551555555555455555515555555514555455515555555555555555555554551555555555555555555555555555555555555555555555555515555555455555555555555555555555555555555555555455555555555555555555455555555555555555555515555555551555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065435991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52065436000000 52065437000000 52065436998236 0x410400000110500114000114100000414410014410104104000000110004051044114411554015414015514414545555515555414514514514515514515510514545554514515154551514555551555555555455555515555555514555455515555555555555555555554551555555555555555555555555555555555555555555555555515555555455555555555555555555555555555555555555455555555555555555555455555555555555555555515555555551555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065436 * 1000000 ≤ n → n < 52065437 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065436000000 52065435991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065436 <= b) (hhi : b < 52065437) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065436 52065437 RSData.cov b hb hlo hhi
