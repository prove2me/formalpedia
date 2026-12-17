-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065404
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:52.066752+00:00
-- url     : https://prove2.me/submissions/8143f97d-d3fe-4bb4-b8c7-e37acad09a88

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065404. Every even n in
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
  0x16bdc80116080e61b000bec801e08004d50096e081ae083771100009c80800f02e400225ebe40009008001e700ace080540800a7f3a9998800208444b300013c800608002a1005a288064122be00030054b40002a32c97c00444e8f6c01e60800be12f3f08851c08016ed0014e08066086ca9f00011c81129ab030001808003a100d44080120804ded00bb44802601981000820800dc90021e4800206ebb8004e1a6f0c00220832119000468800c042210006c0808b0d00187880a2315684001a100000d080009556158100580d5d50000e439864006a814860002a0800bc3030444801e0d5390001202b374003c08006fdb48e5c801808079c901053c80b408002cf1cead480500802a6d001d8c8024396cec0010082861500018c80240800071193494800e8ffbd00010721f500020081f9e5000490805803ba600014080178d0013888094279ff015ac,
  0x9bafa000481c85b0005a08015b5006584800c07f7b400a6036c1800e0031c7800061c58a40004089638300006c8074080a3490003d4801e04268002800800185149880803e0956a0700002c806a162f90003805174000120804e050032ec804e0819b2f000500801c08001f3100f98c01e098ea7d00000c8006080085f1c758080860800a7f00833c80364201480010080035b080043f007b1900481a3628016201e624006807d4940408094bd77000014802a08101270002e08028080007f05e050806008097430006308054357738007a08e604002e0f9588004e4b5d24002430d8fc00e008138230000bc800c087d927000154832a027b78000c0801ce10063d080e82224200026021a24000a022800000805a7d0009004f2d000400800125016c5080180800cb90991208042056b74002408069970005ac80c605f95800c0,
  0x80017b080025f05e5ed00120800aa92ac53082043f3788020408000c113cea0800a08003290fc774803c082c5d5000b7c80180802c2f005c4c80060800fd305fe3880120802bcd0074dc8060080503f01212c83b00cec2402760816bd30007e88048312158001e087a14900008c800408371a10000cc804e0801fff038328804e080bc830008ac80180800d2103cf0c801a0801e8f029e78800408014d50046b080360805f7b0086f4822a034e500030804a30000a080377f003c3c8078080038f01c2b480860800683072f40803c0805b2b0049d881de080a90700444c81820803b2d03b52880700801a3f0093a88018226698001e0800ae500f95480740800125080013d01f5050034036ffc000c080009d47e13480b00863b6b000104804613ce7800322a4f04004801d51c000c027a6c0010080016700e754804844bbfc047a0aa95800506553a80064028a70000e0f5c8400760800191034ff8800e0397fc0006,
  0x800257042ffc801aa563f8002e03c294009e191500000c0800527032cf8804608006075a25bc80b62d0bf00034080017b1261f88398081d107000bc8801202a28400122ccf9000b408006f1245ba880040f6d2001460804efb000514827a0800b6f7fffe080f00cdd40000e0800be100482c80660800a3d002558802a48f1940076080130d094638801e0542f40044d91a740054090833100002c803a08004550ccdf8806e0584e40076080006dc5b7d0805c0a34a8001c080033700fa808048083a889000690804a04c12c00100a3d7c0032080033b0047188066080a4b90001ac801c0801da51381d483fe0a4f81b000008804201adf4000408007610ba2048006080cd49007a4080026d8364002894a91c0014080016108001d301b47d007808050710015f480720800ce5909730800603217c001c03516c0002080048b0f1978805a15b4a400de229f280012,
  0x8002f507fc0080220b90c4000c08001372254bc80061123f8005c0804c5700ffe0801008004bd003240801a082b5190005fc809c7097d4029809b736300000c81322e4dc002520295bc00ba0a1478000e08bd96700007c803608002ef34222080180b5cf0003c1d9668000c08006f707a0e0806c0818b3f000178801c100003b26e8f080020803a5b009274813806c06400367e5530007089a990000c080204d0e011880a80ac78800020801a3f0acebc80664080280012720544007e0c20a8000408001af28b9308020081df5f0003b0801e08025130020cc80300c368c00280801b8316d3c48020080b3110009f48018045f1c00700800a752ee30c80200800aab00553480340801eef0046d48008cd1b8401a208004ff080076d00511902420802a55025064804c08017950324fc804e0800c615c520081d40a363800440802653000890800408015d7087b8880567b73540028,
  0x80afb70003d8803808205b5000218800c0801c55028f00805836e4f000964d11bc0006080321d003078801e84c9cc000e0622400016084d249000294803e7239e801609c0a08015c080024b00846081980800fbb0011d08026080011b03aa6c81600800b9b02754c807a17f71000ca0630b4006e086da3b0001008112080005908000a3048b4d015e083ba8500016080f608c9269000044804008085c005401b36c0012080109d005988800e42be3400060b91400004080077900b71880120823c6f000b1c801a08012410947e080240804b850095a88252083190900072485340801a2f119b6c801608048b900042080140832c89000068800a146f4c002609048e700002880340815001001e908006097b14500000c802a08203630002d080802fb690007c1b12d801020804e9b023ab480181f64c400260804f070068a8808e056bec009c084931f0001a480502d68740004080e81b000ad4800e,
  0x80dc9f001e888082b86e3c00201b7d2c00720820aa90000d08034d3d448000808118a30036b8803c043360001e08227e30002d4800c0808717006644804608004190800469006901002008007bb0af0c0809408002e70800305014c59008032fb48004208006bb0182848012080002b0a8230802a08038e301d554800608000fb01c3908040087ed00018019ce0000608000c10137ac8062080015d06a790801236507400181816dc00240801f7503703c801e0811ca70000c880126dcabc00b44be03c003404581c0102080118d048fc081a65cd6f401240804511000354806e08153350007708006080061700394c801808070e50012a4807034f8840080087790f0000348240a36eec01920801763013b5081da080871d0063348088080006108002a10562d500180800ffb1c14cc8012358f98006c080017baea1a0805a086754001e08003c743e81080f28a4294017408454b7000344804c080597501217480a2,
  0x80156b01a98880240804945029bb080ea0c6e7c001203f8b8003e145864001c080786d00f99c801805637c0092080428901775080400800067350130808c0268d8013c7fc38003c2d28d64001608001f700f270801e0f5a84003208004c7d5edd081481df46001e84963d0003001e010001608038cf001284803234c420001cc42e880132080088300543c807208013f9011460801408001a5222d2880180800ffb00d6288046080113919fa1c80b4182cdc00023aa15000a80800313005cc08048080004308001070c2ad100240c9a1800043e8f20000e0800a9f8e9094801e08038dd000cc8803cdb61d000ac1ba4b800a408055b7002770801c08022f7000cd88038080006d080007f0234c900960c87e2b00000480dc080044f01ade483ba08136e50003f082fa1546140014b473c4000607d25800280805777012b8880960529a400fc08056d5002064806e,
  0x8002ef13a31c8212082cd0014208028db0083ac8276080031d0307808242806d940084081110b0009ac803408660ef00002480080df04c006c083cd40096080bf87000398803405bc5000080803215003200804e18c0dc0028080277f001b0c803208003a108a3d0803c08019b11a07b8808208006d302f3048048080a5df0007bc8008080023b00a91c801608022bd007878801862b0f8001a081a5930003ac803a8102700038149d20000a3d9ddc00308b31f4000c11c03400f8081f1410000ac8070080068503144c8086081ce7300021881746206b004f8093aeeb000020801203a46c0004080095f005fac808a0807967000de080421063440036082ab2d0000908030029c7000a82bbc000212089d88900001c809c50ca2c0010080177700756c80020801709020680800a08086d700cbdc80560801843002a40805e082bd3f000054801e083e7b3000588801e0816abf000804805a,
  0x2d5994015c0a190402b41a3c6c00102efa7c002c0802e9d013fb4804608002ef08003fd00742900423e6fac005a098df0005408023350195a8803c0bd7b000620802fc3001ad48030080070900887c801c0800e2f24f654800e01b908002a08008410031f4801010000c70f111c801e080017b06f2e8801e0e27ac01ca08030c70024f882aa080026b00b78480300cc9cc006049c344001e08011630179e880380800a81003908803c0806241001220801208026dd0d84fc8054080356f00223480ca0800a93001b00843408001eb08002b3028439000c0800071839380804e101e5400300810b7d000254809a08005657135b080f2042a34002e0805deb0002d0800c0801229001de880260807781015fa4803412d40400020801ecb0523c0801c237d980014080141b00c6e0800c08236410000f8801004b25800320804207003584800c01f064000a16e1980030080024b032f28804e0546240084,
  0xf31a4007a08128cf001a188028061698006239976c004c08368510005f480ae0800095191100800c08001b71beb08809e0800e09005f0c801803d36c00e20917497000018800e0e1724003ca8935c00821b1fe00008c1e8f00018081456f0018e0805808025d90028b08050242a500084082f6650005f88220815b08058460c5c00016080157f000bac8012080021d528ff080622a122c003408002510800305007fbd00264146b800cc080083300dd20800a0d1634003008006ad49ad54804e080061139dbf0800608000c108001330343450024080074b012bc4802007ef4c0016032a3000060800bb903c564805c082105900077c811a0367d8008a0801181009f3480480c5f6df00000480cc0368ec002e08001b1017b80806208482a70000a48034063b04004201c11000300800f310012908048080004f0800097067b6100ea2b413c01460801f1b0d5980816008089db0015c0802a,
  0x8000e308000e9378771002808001fd00abc0804208007cd035d54801e14028000320800dcd00bf54802201bc7800720803e1101398c80b60800959001ec880ca0bf30400320a6b3ff000010801c0801df915f3d880300802b97002c28802a5f30ac004e081c5910010f8800c080004f0800119046b91001834c5c0005408000c1305928803806c088001c328470005608006fd013c6c800a3b39d0001e0800ec30197ac801e0803095023f88800e080602f029564801c9a851c00c0308064009c080115912819c80200203140034080013d017b44807e0f03d8000e08011e700325480c45dc0cc00660801cc90192a8810808085fd009f7880ea08435730002ac804a087af9b0000e080c608045410045ec82740800017160b6c82f07d4b1400dc080033d031704806608030fd0501d880500807d0300150880609c9ea800160801e13000ce4802c080962f000d3c809c3a15240028080003b0800185376dc5002608019db0962b0800a,
  0x80048b0ca020802408026c3000ca8801418bb9000300814aef0000d080480a334000166c04a400600801ae3007adc80324eadf0000c08021f50227688012080079d002f8c80220240f000060800133029f348068080ad5d0034048006258188003408019b50010e0801201fca4001e196740003e080e3c90020e4802a082818f0000d080120800f7f0c261480540e0b7c007c0800821008334803c080009704ac34805609e19800c605410c00d208006df00242880c008007ed0157b8809c08034a5007120838208003f100d4c480d807f8e40024080119b022ac4804a080118d24353080f07ed8b000d824b08001ec1effb8001603c1bc003618c9900036081673f00096c801208057c5009d80802a0832359000054801ad59488001608032990026ac801801ab2c001eacffe000600e06a000cc0807d8f005568828408002e712eb00803c0804121000ce8827c,
  0x80016107cec080e00800e21009200801201dcec002a080059f01a678801e0805ca700082c80240800095080024b03bac5001208034f1054ca0802a0802287134e6c80640804025000d5c800c2f4204002a04e2b8003c956e2000721fcefc007408113bd00061480f4029cc4000e068570001e058ce4003c08097430026b4849208042dd00314881021a60bc00220802755001470801408005db5c0528801e08002a50efee480a6080250100ce4080860800db74c5ab480060800665008098805404e38000b24fb174004e08001990800443008e81002a22f0d400140f1cc40030080cef50020bc80e808002391e1a9480f0048f24000208002b3009bb080400803c29005c70802a0809509000c6c803c0800c611003ec80c8157e94000a080004f268e008014080aae900ae88800a3703d4001e0800d552901a8804e02a8f400e60800a31004ea0810608013c30032dc8504080055100450c822a80be58004c,
  0x81ce9d0001f88060080193103ca6881029a2e04005c25bb6c003c0842d3f00012480121d9470000a64a9dc00380809809000c0480040d65b400a8308b4400f20808baf001390827602116c008209f780007a0804859011fd4821a08034c9036888806008001073a882880360800d0f00180c800c0800779009a5c811c0801b7f0ca52c80c40a6b540036080bd6b000858805c4be6f0000a360f9c005008005ab002abc800c90a63400340e768400300800ad9004224808a024888004a08011590b85bc802808004431db5e480680800287040c94800a08009f51b4140806801f750001c0800f250026e880681b44d8004e0eec7c007602e0e0003208004fd005b7c800a023a78000e33b1a4006a08028810039a8822a061fdc02ec082296d0001bc81280803a2b003a6480b44911f4005e0593e8006e0d32bc00fa0801ec508650880e4,
  0x80203301b2b8822246b5f400261256c800422700a4007c7cf494009223e52804b00801a4d026d28802e080183b011724804a065a58002202f784002cb266cc000a080280d014cb880140802c69007db0804c083b365000198800c0801949008160804e081c00100081c8060080cee70033b4800e080112d1defb88034080008b0800359050a0100bc080006d07a338802453f440001c03916800604e62880002d2e164000408038c5007a7c8026644ef0002a35f88400cc0802d6500079c81680801af3004d748232080486d00bc7080c608172450001d480860d7c1801ce027dfc01f8080008908000df01c98501327ed9d80004080004308003550716410002080681700959c8034a0d0dc001e13cfc80060706fc8000608005fb01e5c4802408001d385ffd4800c0c22bc002005d53c00289258fc015e0800b1b09f320808a08002dd186ebc80a23558e80040,
  0x1d31c002608135af00375880840809b17000370815c0801933000db886180ad0c8002e06b70c000615d1a0006608003370334ec802a0f6f0000d2080a1870076bc8026080919d002110802e0800d1f008274803e05c738003a0800e570aa2ec80323518600036080266f07dbdc800a0d0fe000bc7f974800040800059044220812831a6f0000ac664d40014080019108f4448052038610000c08076db000918804e0800cb900228c80120216d80014019c30000a15cffc00da085d84100027880165f0d84012c3b739c045608001f7cfd57882d808002a101e728806408000a75f364080504325e000d808e2579000010806a28341c0014a0d05c0034071d6c001e0807b9b00105080743231b8002a03d52c001602701800026aaf74003c03fadc00060460a000040801faf02c2388038080d5c10002088040,
  0x652d4017a2e44f0001408009c70026c88018080262902cc08804608002690ea1ec8044349dec0022080091d00a3e0809e7d239c00761d19d8019408000b30330b084840804613002f58802c0808eb10005b08072086a5bf000124803c1a792c000608148f30001a8804e0800989001c048016027b4000060800035497e7480200f05ec000a080015d4f242080c008001bb080022301f621001a08026810031c48106061b60023008089cf0013c080460807ba9000edc803c08000530bcf0480aa04ca480028080007108000c103f349006008fcb7b000048804a08001c908002770097fd00601bf7cc0088064b24041008019db008cfc82042339bc002ab46718000c08006797052e0800a080361100222c804e080048b14aab080060276cc003808019ed01e91c80040800a93001f1480240803ebd04da24801408064a3000bd4803c04ca6c00184f09cc000a08001a3012180800c0c38e8001e083ce4d00003c80b4,
  0x4faec00360802665004dc0800a3956c4000e08008830f4fd0802805bec000420801c450016ec806c0816a3300141c843a04f63001d47db238007608008bf011ea480080800a7b43c0548028099c0c0006080085300e8b0809008002c5016ef080320802d1d000bb4802208004ff0e0c88807a08003370e671480360815c1f001228801e0812e69001f1c80de0838105000230805808018710019e0800c081723d000d98804808011e7013ed8803008007e100ab1880aa0363bc009a03975000240f2148004e080006107346480200800bdd0280dc808e089beff000030815007695000900801f7b0e271080e6025b44000a08124b10045f0801a08d73ff00004c8084064924002a1ef5e0010e123f6403b208034370056a0805008149ef000800808408f09801080c680800b20800e7510b9fc80300800ae51700ac806e0804a0f00408880280801b4112f5e8803c0688800008a986100016,
  0x8000a70800175015721005a080042d1e4524802c29653c00062bd4280058970c68002a01a964001808004fd002f7c8042080254f0fbe508002080bd59001a0c800601a9c0004008085d3000240831211c73c02b808019cf1a6b2c801803ae8403f608012b9055ad0803e04e874001e01d7e80012080a2bb0001c4800a08000250772208008080747b004ab08004080055d004ab880140807bd300b62080608490e000121dd9bc005408021b3001c64808a080119b0341c0804870ddb0001e053114000a080067f00732080440800e750067e88012082830f0002748010080118d41a5ac80920800c25042c70803a08005cb006e94806e0804ec1000860800c08004b1003b3880160970d6b00000c80b4080a6cf0001bc805008000bf0c58ac800608008e900797880223eace40030080022d3ad52c806e1d10c8002a0397f400067be498007eb6c5cc002e080074b013290801408000c53cff28801e,
  0x80017b0800191010aa9004c08005cb02490080120309cc007408053410014e4804602b06800360383ac000e080013900f8e0801608009d900320480302ce5b4005a080005913ba20806e0f74d4000c08010bb0185b4801e08008292854d08040080015b05c3708032080568d00029c802428bc2c000601f47800183a89e8005408085b70006208072093cb4d000034801e0743c0002a1aa40c00460703e000c66fa1c40030080050900b1e4802c070b7c016203998801ba03fd2c0014080032b5c939c807204137800780202b800a8080cfb30001888034080163301bab0801e13b00c0008084904f00029c8046033738003c0800209007e608006022a94000e4c79d8035e0981e400680804be30003bc80c467671c0054080148d0392f481ee080269b00fc20804e080a4f30048bc808e0535c800560230cc004201b158004c,
  0x8007bb0687e0805e0c1d94009063a74c018c06aadc00080802419088c7c801008017e90c23c4801e299e80000e0360bc000c07f8c4000a0810b83003828800e08159950002a4805a0fae6803120b12fc008208004a3025d40820c0d8c58032a2218e4000a6393c000a408008a5039188800a08352b50002dc801a08000ef076270800a0801bef02679c80060a4df000360806ff5005844802c080013751902c800a02d3780014b08a5000340801d5d0f8d788056059b3c00281b7ca400440811cdb000c8c80360800de7002138804c08023290013e0802c4c1c080088080121f00c4388060240558000e034f340016267c30004a038794001c080052702cfac8006080341902b1e8802a027d44004e0800251029bc8832c08050ef001270802202c28c00540a1f6400480802e6f05634c8048080018d4e8ae4800c080357d000c3c846a,
  0x803e87000d5480300800ddb0a7af4800a08025b1000ab08006031a34007808ba17f0000248006096a3800240800373009600801808003b9bc1db0802c08009070ba188811404693000640812715002ef88080080fd67000b3883e4271cc0036c048bf80162101f5c00280826347000c3c800c94f854000e0800d13003560809082ec800040080062b0dfe0080480299700018080142f01b0c0807a3313dc000a080010f0ee098804e0802e7900057c80200801efd009cf480365670b0002e0eeb9c00661000035080004f1752a900300800773006a68802a52e594001401fa9c007e01ca3000340ecdd8001e1d10b401b236890804c00808fad000348815652a51400da08008cb0669b88028b8d328000e47e2f40028080004303957c800e0801eef000d3080240b5689700000880b898f898003208001c1293b0480700803daf03b2a4804408136850002fc8066,
  0x800c2f063b10801e08000e90800191010c75000e276478004c092d00002408412f7000558802663154c00660b1560003630cf94006a0808843010260801e12066c00aa0800257007630801c0804f490029888134246fd0005e081fb7d00087c801e08089ff004a2880740800b470460f0808e7e22a4001a294b00006008000bf09bcc0801207df2c000aa12068003210f8a40030677794008208001b708001c1030fc10020217c0000f008043690340a080a00283e000f8436d90066c080359b000878802408007511ecdf0802a18227c001008001f34127ac8078066e1c000e5b15f0000a030c54001402c38400060803aeb01c44880340801709009060801808043ed00f7b08012157a64002602e90000340800c77006a388042080098f016344802c085617900002c801c6bb05c0002506f80006a08007f70030e4803e0800463d0a7508036,
  0x80107b00d530803c042b88000608157450021b4800608005f3002520808c0800e57015c2880d21429c401c235d1a0008a081f76900013c80a25c5a18002e0800ae70300fc801808002830542c4802c0800c9d00628c802ec403c8002408024190021c0810808005a70364b0801e06f87c0012080307100c750806008000d35a8190802a08013df0ab57c805008000a3080013316504502286bbf1c01cc080230300530481220801fbb01df50801608008e905af5480b445642c01260800fa73b6c708066080f01d004164800e0800239034b38800605017c00d6ab4ad0006e08016db001474817808016bd0031ec801e220128002008009a300f0e8809608042890355e4800a08a10800020840ac3000164802e14a348002a0f8c3400440800bb7002044805e055dd0003808007ed0dd680807008051b900d0e080e40237a802429742b401f608008f500e088802014729800660f1b8c02b6,
  0xb3ab28005408000c1027e4080623d378c001c8605ec008c03ce74018a624bb801500e58a80086b99cbc056a080ba0d003f9880280a6248002a08068ff000f2480840802351000c84802612eae00024080f17500125880180c5f1800280807735000738802a05e50c001406bd94000a080279d03e3b880180806745000288807e03e7b400440800425047abc805a356f20007e080013705450c807c075dbc002617246002aa082df1d0001bc8060080033d19a31c8078057024000e080198107360080160800c6100a8b4804e080106926dc18805016b26804020307940234340e7400be026df0000606297c0006082d9f50000d8800e08086b700154480100cbcc4001407d5cc0010080007134ca4c800c055d1c008a0800bcf011aa88086083f3a700010c8012080081500ad78802a1cc30400280802c3505a0fc8012,
  0x813c69001b20827c080232900071884020804325027e84801608b278002a100033b00a734806004770c00181744ec00440801ad7000bbc8006d38da000100801c990c38408030080012508001a30baba100066755dc000c02a59400b408005d11929cc80120804bbf000db0804808040df01a22080c601d01c0086080294700582880463129e400140bff9c500000480760800761004f38803c100006b2b8bd080984f70c0001208001b10a69b4801e561b20001c080006108001af1bcd69002a0d0c1400f20800277080048100ead101180809b63000840806c080312d001ba88032a8262c005408000b506d8f480b808281890000e483c261a9180156080755f006c0480480305a4004c0651e4004e103f98000604272c008608063d90013a081320a83c40046080006508003d103f99100920800b89103b1480c0c89bcc001c043d64001208021b5022a708002080a98b00017c80700804db300cfcc8012,
  0x61d000040080235902808080ae4034dc0024bd36cc0038080120d00166c8052080009d096a08801205319c000808043a5000cec800412402c0026081c01900014080820800043dae38c808a0cd3f800f20801b9d008d2c80460c5508004e0803707063ffc82f4080595d0036548026080007f0a45b8800c084d59100017080600853f0500037080121d3ec400880801b4f0d3a1c84a40803cf1008cc4802a0800ae7015fc0803c3b3b38000602c40c003c087172f0001a4800e038578001e93cbbc001205b028003c08272e10003b0804608b4d5500006c80024cf640001e080058f0f6ebc802e65ad3800260800c61001d6c80481ec92c001c0802e0700516c8002ab581000287f47c0002c08352930007d88072080122b00342480660489b8005a04a2cc030609fae8004e5b7054001c082121100120c803c0801867008a848018080aae900b4cc800e,
  0x8130d900014c827421e724006849093c004008005a743088480560813e37000100800408e6ac100001880020801807019b7c80228bcb90003608087170005048036082c00f000b28800c02b8c0001a0810e1d0035848012080cb530002d88006092b2400061bdeb00090308e70002e0802051008bec803e0b1a480010080112706d0f8800c080042703eee080c20804c0d01bb24802e08004cd36dbc0859407360800fe0805cbd00156480ee0804423000b40802c0215680006117934002a082b9a9000098807008001f3237078805a080cbc3000bdc801204f3b0000c8b2f48002616379c000604d960019e080023b01a29480dc27b61c00261d14600046aae6140014080010707222c8016080040f38c04080260806571000244804e08022e5005b28816203d64c037201e0d0001c0800251010728802a08005172dab6c80420800265c84ba08008080154304ab908048,
  0xcdf8c006c08003df0089ac802a08000efbf5fe0804a08adeed00005c817a1dfa2802e0081b0050001c8811a0832d5900092480a418a1fc00180800eb101ed9480240a231c009404b6840044080286100251c832e08012cd00535880600800c2f03f318806603510c00200aa4ac003619eaa00016083787d00030c8020080395b00bc2c803408067df005db4802c12baac00340440ac00120800ec3006af8812608003051867d484802c14bc008608020ff109250808e02ccf4002a08000fb019c208044086a2970000c8801c080120d055b60805c045da8001c47ac90000e941b0400245da2f4009608afd330000208078099b607000010800a08002b32b4b14806608006fd031dd0802caeeab8007808012d1000f888004080521b001b00802a01ad24003e030ef000340861e850001088014b57ae00090080011901988080a205cb84014a080517100e8a88462,
  0x8002d700f1b88018052e98003c080667300149080040827e80098478718002808001eb0144d8841c01c19002640a234ad0000088024180001f4ec82080040800ddb00289880960801f49014e448086080040f146de080100800ceb005700802405fa7800141e94700034072ca80012080539500182480500589e40004191a6c00500800a6157a564805a0802a5f00f44880760979ec001e3db720006e589844000630a0280034080006b08001cd400a11026c0808c0b00093884000c6858022408002ef036950802e102504003c09507c00020800dd50109788018557de80082080548f016d0480c60803d3300c8e8801a0288c4000a080090705d630806e16432c001808000bf0bc99c801c08a7d7900003c802a23ce9800140eb070007008031ed000510800e999614000607d3d800100341e8005005f758004035edb8007e,
  0x80c691000560800c6b56a8001c08546830000908020065ab002ac081270700069880be080010f08001152231dd001e080001708000ef0d4a01007e080161505945480064f6c080062299c3c0016080020b08007c300a759001e7859c4001e0800e27013bf08030082d87100009080c808069e3000620816c040458008c149770003a05e254008c080124700418c803602517800180821a3100008880180816f39000f58803403819000e4ce8c98003208001d3012c74801cd7f42400140196f4000a03039000540800b8d01e1c885880800d2100133880680880b4500005880580257280026080bac10006a480b2358188001411ad40001e08ab09d00001c800c080401b00062c80a802a04c0040618054001208002ab118b18801e080ba61000564804e08005c901bae0822244a654001a2992a8000c080c02f000890802ad64c54004e11c720007e39133c0066,
  0x151c9c0018082373700122c80040800557003dbc8066480e40011c0e1a18001c080151100aa70802a05046c00140809cd900e96c80420800c95044a7080300801edd0e1e90801e0809bb100028c80520801bd70ae33080440d745800ea0910fab000044817808022b704f0d4821808002a501089480580800d8b004eb48008081012300026c81f26a41d00052081c2a30003848018081a7710019ec80806be4d401b008265270007548028c4266c004e56055000260800be901ed3480480d1ad4002808000b523eee4810a0281300004b9af4800120b1d14001828ba740062080062b2c55d0800c0802405007958806c0807d8f017680801c081716d000348807a081aa8f0001c4837208011c50038f0811e080ff650042cc800c08085cd0029ac80740802dc5000a84804cb0bd0400860806c5b00c5b0804c0800eed0accf88086436324007c0e6de4006008038350038c480360800943138d988014,
  0x1bb04000c0800e7d03b31c800e0802e85000f70800408235cf0001f8800c08002ef0599708002080095f061f3c8034cf540c009008009ad249d8c808402916c004408018370009d48006b637b8006c025910002a08001df00c60482ac168d54001021a26c00781ec3fc000608001a3019578802a08015250011c4800c080139f0907ec85ea5fd9e800be09b784001a08084800120b213c003c360674001c0800595002cc480325e18c000180801ec1002890802e0804393043fbc80261cb5a80088078fa800261db42c003445cd44001212a38000326bdc6400302007ec0064080bea90074f4802a06f960001e0bc97c00240981b40084d224cc0090027aa404560d03c8034408000b508000ef25d3c1004e08021dd000e3c807c044acc00ba0807079006c78806001c3f8001429dc500006,
  0xd48890005c08005ab018218804608000290c5634803c19968c002608006476b9fc8801e383b6c002a082e93100020880661b592400280e861400260808e7f000af080121aab7400220800e3b024d988138117af8001a0246bc0426375c6801fc0800049080007f117ba100c640d574000208000f108002330140f1000c08012b90f2848802e0800acf105024800e236b00000a080097109e25c80120f7788003208bd44001808432310003f4800408070c0038080010f01348c803608095b700c730800605abe4004e5eb248001008698c30000a8804208d882300002480261ac158002408042c5001570807c060228003208040250136948148542f7c00e00811b0d000cdc88320810429000a20803804eef000460801e71002d6c800208773cf0000a0802a07d1bc0028080089b96cb4c8008080075500602c8048021514001208e12ef000028803408b82050000908006,
  0x81d4cb001450846e08025bd0938748010085f5b500012c83f0086c98b00009c802c24929c00060e0990008248d73400026eeee80016040df4001a078f08001808971b10000388058083ebd5000258800c080038b2031f08002083b71f0000ac80460816c2d0001808006080127d0ff92480500800a61079dec808408c4e8f00002c8006760dc0001808024af007d90804c0964fe7000018809626895c0002080059f0ed9b8803442fd2000260871c39000064806c4fe754001608006a3197490801e5a8e440008080a5cb0021bc802237e180004804005000264bc5fc000608a5c80066080b5d5000334810c04e4d400024a80d009646c0e28001e02a9b4001a080018d080020b0a70a900480207b800242f00600006080acaf008a2c8012884890006004c7b00036bee34c0016080160925abf88024080148d015bd0802a15d83c0006,
  0x80258d001008803808081b300099880c4080003b08dae080b4080da8d001d88801202151c0038085d03700007480109e3784001417d89c00483d669c0046095a00003c0800c91008f588164035540008e083d4bf00021c815608bff41000048803208031db001e9480640800377230214803e080402b001cf0805408164a10030688168085730b00005884d408002dd01ac30800602946400400809b8d00d8b48024080163300362480140369ac0028080e35f003f84803608001070122e8804408069d30069708010080add500a710801a03c3ec0010352b54008608000a3080014b1af1b10384080038b04c85880a6047d9c00120800f0d0123a88018080169f06ee98800609b535900000c803601b69000500800c89008450805258d994001e5df33000120804fb7004584800808000671b06d4808219921800f21ba204001e0800e2f01f768800a080025f075fcc801a08050450075b08048963f200078,
  0x391494003c082e2370008ac8002080074b0020b0803c0800c5b1f61f8803408005b305a750801a08108d9000154804008138a7002934803602073000861f164400820800529081480826ad578fc0020082398f0005bc806ab4481800ec7d614000221478c4003e080a24d00820080b8050f100080080240b006c10822208003e51596d482a40df4c400140800ae50445f480640840d4700006c801a053de0001c082ee1d0000d8801808002e30f1a288012080085100e844800e1f679800100810f070039a8800c080007f10b00080320654f40088661a1c0056617120002e153114000c080028d045ef4802a6f3af8006007b6d800202adc780192132b74006002ff4401fe081da801f2081ef8900112c827a080026b00e5e0812e021cc4006a080007f0fb8b0801208020c307680c800605b8000012080142f0017048032080014b1185088010,
  0xa3dd8c023a080085d11f398801c0800b15309660801a14320c00640a2c6c002a08089c300843080180803925005ee081460804d2f00053c8028024324000c3f3bdc008a042888011002b62802da5b668c0042080020b613a40812c0472c8005a1bb4b40002080017f5e6e1080124e114400100800a21018714806c0c684c007a08047c300c0e0801208439d900020c80120815b0b0011a8805207b21c005a0800aedb23f80802608020ab02e07c801208036ad051fd080406ea6f0003208581f300023c82c402c07402e20809a750004a0809c0801bd90856a8815c082a7030000d08138a08b800004080097709b23880060813607001adc8008a9889c010207cd0800163ec3ac00480800713007ac4800608039910011d080ae0800b5100d4c48018035274005415572400260a2ad000340827a570000d880060823207000a5c80060c42f00042,
  0x7bc2ec004813315c003a2ef5d80020080478900386880f00882e8000c2f528000f6b6b48403f60388e801ce2e127c002408038ff00472c8004081c5bf0000e48072444e88004202427c0056057c38008e1fe684004e080036d046410803cbc1b28006247db0c0136163818001e431a9c001a08008410749a8800a039c54005a0664500114080069d002d788032083635b0002e48082080041b037c808026cb9114004c0e8974006e080076108d3408076061c8c020a080416b0054c081f8103d1000d402d48800640800fa7005be080b6051d1c002a0800755234520801008013ed290b80800c080035f00ff4880200806a93000458801c033c9000ce0804de103bee4809a08028c10056a080f2080022307a36c811e080003b080008930fc01005c413e1800b40386e000de08012b92a238c80300346dc00fc,
  0x1d1b4001e0800c072f8c80800850197000c408025b10036a8802c4fb9d0002e08038b700c3fc80180805507015444800208004c118dd00803407c45800c80808329002c0880420802335064edc85fa0800a672536f0800c08001d3019e8880180b16f0d000008801211babc003a08007d3177690803638927400a820f70c000609931e300001880360803a4b000f248038081439500031c80160807c670001e0802c066cc800220802485003c9c800c10caac008a080187f038ad8809c220fe001c2080005909a22480064fa0100068080263f05b78080a82ed210006a079f44002c1ad1cc00a0080792500156c829a0800823071c708248080018d235c00801c080359b005118806ca2fe1000240803b9b0007388012080e4f50032948008019f3c001208008ad1ad8f080240805713002438802e0800455972624801416de9c000c8a4ed4004e11b070004603df2c0044,
  0x27a2000b603a21400160819fbb0002e880081f5c98003c08086090093808036086cc430001dc80280806e3b0057848006080b4650039a88008081ded30015f8800c1b4db0003c0804a410174f880302ed0c800060800e5700650c807e080071324d5b0805803e40000b608b6640370100004f06813c80262cf6080084087320009a05223c015c0804f8500039c809e084370500039881c643d6dc000e8402f0006a080065b0027fc801408033cb0004e48004027264000e08001bbbec07080305e64b0001202e6ac00825a4098001a01b73c00ae0800a4909c208805208647870000b48062080006b0800269047531004008f3100014086f1800660803cf7000e0c806a14c05801ecc0b3d0026c0800d13200c488034080ef1b000330805008027c1006250805a14086c001e08018a700290080d603d6a4010a08024bb00fac08024080913d001748829e,
  0x290cb400fc0801ae30017b48042081b6a30002f882ee0800607008fd4800a083074f0008e880540859b2500012080422ead240030234d74003e01f9000054106088000a0801597011c7c80181a622c004208037f30044108012185b2c00060805107014b20802443a2c8002c080a3870019c0805208003f141e86c8048237324002a0452e8003008055670006488062a6afa4000a080001f080016f65b801000c0e9748001250dcb4008cc39394001216d048000a080006b06b34cc0de0800083025f08808a080ad05000174803e080015b6a0d38805209f4b0700000c803208069b50007a0803090a9c0016c0800313005418807e0801c13000bf481ec092693b00000c813e547ab8000c08001a300df808014080b4670057e8800c0d2bc000540801c2b00102880340802063000870804808000e30800347026e21003c080096b0e7ca884a4084456f0001e080f2060fac00240800061027c74800a,
  0x29129000e40805f7700174880120801445013ab48126b02b28012017d83800280801ecb048378800e03a01c00761b2820002401d1a8000c08104090003c0803035eaa00018022410003005fcd0011aa2decc00380d987405b674acc000200802a7300bf008010080032b1c9560800201ee24003c039db400d6080763f009f788036080114700516c80724accb8007e0898bc008c0809cf1003f8c80fc02b19c000a082be43000078804e08000e9080022d06249d000e1db130004c01f0f8000e080631d000434800a08045ef00d518801a5833640018080230b0059cc800c080042500ac8480040801c8100600c800c54c7d40002a33438000c080024100e230800a0803599014a0c800e024a6000840293380066081416700209c806c080032b010004800a0801ec1005820804a0308d4015ca64c5c01c2080249b0cef3082ee,
  0x800115080020902a6ad001e0801697012020802804ffb0003622998c000608558ad000078800c0801e2f13950080600801025005940806e08010a330750480040820e550011f4804808006d30b2fec802608000d319da80808879119000d412d56800040800a8b004d408194080385302e7188156080011b0800419047c85017e0801cf30041d081380800b2906ee808014a41f38000408002e71ca0108020022510000c08008590e0728808e0d9dac0012080004f080024b041719001e048a2c003e080773501640080cc1448d8005e0406bc00120b9c5800180801dd7028a8880080801021001898804219e73c006a08000a306039081dc06e66802340800fa70094d080780412a003241009cc10001d88228080038f008cc8801c1a6190000608262390008c4803c080042d003f2480180796a4001a080f445000268800608974c007008030850062f4803c09db9c300000c804209c9c0000c08005abc82788805c,
  0x802b3d00cb4880220c3da4004a79ffd00004203238002a0800137a21fec807808601310000cc803c080384104c8b4802c075e3c00060823e550000e8802208000e301209c8248080121f0376dc81606e2a0400260801855009ea883b80bbc6800180803749001ea8801a0800b7b01e1c4801c08000c108000df10758d0002081503d0019a8806008003053847a8816608002774ecbc4803e13bb900030221bf0009a080076d6f1a648008c0acc4004001cf14000808002e3d36f54802408004fd11a3c480b80825939000504801e031908000608001cf011b8c804a2e85680028088c7c7000048807e087ef070000248326081abe5000110808a12662c00343f01a4045c375a8c004e0671a0001408d4a800181cf268004c1d4150002008514570000508046168bf4003204f8800040b415000030080006d0310208164971068009001f228004e,
  0x8001c9b64a6080367f04e402a0080d37b00015481c208001191035b0810e139c3c00540818bd50000ac80460804c33002e20807e54a16400aa0ac990000a08005950a9d94801e14fdc0002a053f1c00420800f31006ee8805408083e70063c0803ecac1cc0036080050b0672b880a00a27c8006840f8b8007005d168004e0800de500884480c81b4514001002cbec00540bd234023c09c7b4024a028de800c8080078d0376b8808a86eeec032208000c706cc008062b05d84001e08000f15bc300804601a664003c035bd40006654f300042780bf4001e022dd0001e08007270106448018080119b077184800808003d792e784801201a2700004080035900fa0880c808a00800360800815002da480400800fa10335dc818808068d7005d7c80d808c9cb500001480640b994c00f0066c24000e9de1b80060,
  0x76cf740242770d50010209739cf0000148162075308003042b84801c80222c80016d071540044084640300007c804048d43400300800c111f0c5c80c80800d79005ec48040080052fc99c8480ae080d6c700067880427892ac007e0200580020045928002e08013af06a32c801808014d500c84c806c0804a0f000b0483cc060ec4000c6f399c004435eb740012080a91b0084f8803a080467b00069c8032080025903cec080ae080540d0007ac8166a1830804620802fdd00090c803209cae0f0000108016026f04004208022ed001a408012024834000e0800611005c00803021e8a000185d5f90001802b24000b4080005904dab880100806a4b002088804e0803ebd0007a4827208008cb0039b8804008000a7080015d029b6900380800edb081b48804c08042550162908042080017b08387480b608003a10d1bc0801e997fcc004e082880d0001b8801c08006f7022e308128,
  0xd0430000a08000970be5b48012080061f00733880562b18240024080030540d83c803a0801c1300261080ae08008ad33faec800c08002e302594480240801f9d009aec805409564c00320804a230133888030080332500fda880ac080636d01197080240ef9e8005c08053fb004bd081b023d790007809af0003be080015d3696b4800c08054fd02e14c801a01dee800220800d0300147c80240804d270003fc808a14c868003c0801c8b0ad6a08110cffd0000c003848000160a355400080800fb3017c5480fa0e1450003c0800779003fd88084064770018c08069e300c738806e172334003a4b86e800200800529003db8806c080085923d670809c06d9d8022c18000113e7240806c252a68003c02289000f0068310011c691e98003c0800c41093020800604c9cc00040228b4000641fc4000240802543015d6880089162c800ca,
  0x808891001d2c802a08097cd007148800408000f1c5a3308018175aa0004808007450020d080660e7294006008000fb080073700ed55008c080df3d000f44800a08002f5388428802a2cefd4000c0a557c007e0c2d90002008005db143e3080a80800bdd32f0208096080038f00e74c801003e8d4013408002cf01da8c80a2083e42b000538802e080009d08003770547a5001e0813c930000f0802a10428c002aa1e1e80024072f60001202f73c007208007130285d88164421910011206e69400b60801ca319df808012b4f07c009476d9dc0008080015d01633480100941ac003608020470c96488036080150b01e594803c08265fd000f24807e08086c500f5b8802a6f203400660800a6126c388825a13383401d208035e7008340820605c4740070080006d0d320c80440861b4f00002c800604c9c000422f77040096080138b0106d0805e17fcf4002602b9e8024c,
  0x10b410001653b26c000802104400485525ec00280a48e4900000c801e07705800240800083445e3080140808803000a2880300be28800f60800fa10011fc801805d34c00460aad6000a422d6180030080eec10003e8801e0826d11000884801c04aeec005c041744000a316cf8009008165890000a8810a080041b5f012c800a0802ab902af30804801e8a0001e0884c1900005480d80800b9913317c81eea2962802500800abd1b7ba8807e664a0402240802e6f03c9f480400309b4003276b4d0002a0800aab0084dc803608338ff0001d08090080c037000bb0808a0802f810025e4807c08002510d2f5480fe08079cd00c48880520800455005ab48036d1a6180062080e2ab000284805815bae4000e08043b5005728800a080c293000d74803805eb6400c0080039702babc800a08009ef299e50815e08094970002cc81b6080a8970057f882520800d0100d40c81bc,
  0x58b1980074023320007003654004a60c98b8700000482c2080059900b49080aa0802135011b048016080102b009330801826424000c608471910001d480140212540006ab5c8000400801fe70009008012084577b0004ec802a094998000213b124007e0806187001e2880460800d8b013b3c801821a074009e0801b31000970801008001c108001fd0b9b510006080c6850004bc800e080247d01d4888084080007f080010f1ba941001e080012500f2bc844e5d12780014080006d0800071022641006a43d2140050053c4400ac0804813013ca4810e0807cf700ccd88002080069d00908c804208b0e8d0000b0800409e2f4d000018805021384801e00803cf1000638807608071ad00029480e0d86194003a0804c79001998804808000650800067069859008a24f03c00020800869238fa0800408002e70e086880840801c551a31f080300bce50003205fc2400481b94b405f850037c000c08031c7001be48002,
  0x19f000016246d44008c081dda100073c80e208008db0cd458848e0a9d1401c008003770364a48116080061101117080040802881001728801a07ee3c003a080015b00d08080a208068090159b4807801ded4003c080bec00963b9ef8000c0800e1709279080260800ae505aadc80121ad320000c08001cf1d0768802a0802c35021fbc801e0bf788002accc85c000608a4de300002880a00bbc3800620810567001654807096dd7c000212da30005a0801b250038bc800a07033801860800e750f710486566cf59000be08009eb021f548026086fab70000e8802a1ad4c400240816f7f0003d480040e481c005a08010a53595b0801e08020c3082a34800808067cd00022c80e41489e4003a2dbcb8002c08002c504d690801c0800017080003d267d990002039b5400c6080317f006dd8804608039250068c4805011fe54000c109394007e0800727d7eb888010,
  0x8010b11275e081d20c138c000c0454d40008089f3b900003480340803b9b008f3480260800125077da081d8080455504f0b082ba0812e0500176c802e08340c90007e0801a180a4c002808002bd06d524800e0800517004a80802401fbf8001e081a7d7000794804e03a060003601b1640028120834000611a40800c81f2d580070080280d051f1880120800f0d0433d480f208003a101b9e0801809ea30f000010805808001912f304080ec08000e3059ff8802808017f30486d8803e3e5684007c080042d41a78c803c0800bb7008fdc82de04aa700216080274d0018f4822e06c63800ca08072cd00a20c8044080122330e8b4800a08000b30a5d98807a080f00100320c803c08618fd00002c8016102960007e03a9bc005a08009230239108012080416504bf0c8002025738001808014b1000f58802e9971f400020a0a3800942b539000080801a8908d9808060304dc00060,
  0x800869124b08822610ee34002c8bbee401007dcff40006080006d08001cf0e2cf900140801993002c20802815cbd0009c081a165000ca8800c08017b309e4008008080363b006130800a080193303d5cc80bc05380c00de08002f961abe880cc08001e768bc9080300800d3d048bb0801208001cf662b64812a080158327e9888038081603d001288800a03b73c002c210eec001008001994cfd9480a80802b6901e63c80d8080037308388c80ce038c60001c04bb88010e080c18b000c9c809c025fa4011a04f920029c0800fa1042c0880880800971002fb881a4845af00044066a78001e08009250a7f2c8046080080f052200806c080007f031218804a080ff8f0007b4801808079b1003c5c80b80802443000d2c800818d9f4003008006c508b6848054bfeafc001603b6d0001a2f989c0066080055d0e81f0808278fdec001a08001510630c881680806f2f00063880be131f040086,
  0x51f2dc017c080043f017bcc80360800e27697fe8807e3b571400f0080022d00799480c62781b0002a1f78ac001c22779c002a08001012f859080063188dc0104080161501a6bc802a44dfe8032a0836d630007848048081189d002824801c080060700a704809c08936f500002480366632b800c0085f6ed000108801e1ba0ec002436647400e615b2d80054053c90002471ddd800340217e0002a04934400ba01ebb800780458580014d76180000a21daf4000c01e00c001a4e0260000c0365d801d84f6548014c0446c001e608000c7080023b10fd9d001c432ec400660800c9d04c59080440802ea3006938800c845cb00108750140000a0800c2f04d5a4805a08e278001e0800df314b23c80060e6730004a080219700130480f60802eeb007030805204125c007e080015d04dd30844c,
  0x379870000433b26800b60801073026e9481c00809953000174803608000f100eaf0802a0811333000984803606b190001a0800c073254d4802e080008b22dd00801e0e77d4003c01f2fc0012525f78002408653d500006080440800b8d007538803a57a74c000e05b718001088a92800620800329005d7c81241a331c000e08002e399428080400657000024080031302dfd88006024234011ab9a108006c042360005408044510121f8810a08d0cc90000648054a9e784005e01a58000ba08024cb04bf6c807808ccdc00e008001cf5fc2b483ba08012730d515880600855105000068800a0800b3f05bbb4800212935000340800133467ef88006037aac00848c79cc00020802b990b809080100801a7d0bbef080061d7e4c0044c25c94006a0808ecf002fb8800c085890004e08095f900bd3c809608078070001f880d202deac0114,
  0x80257303fa78802a07126400640802a0101b6848030080181d01d3ac802a085e979000078803001bdf8002a4efc3c002acdb8a000026764ec006008003a15ce34c8028080064700c0e480180804ea1000414805408001cf032f94801e081e8b3000498803e7ae70c00520830f0d00010880aa033a24002a0804603023270802e03762c001e082f0f5000078802a0804bf100a16480140804b6d0005bc83e80802e5b01d64c83c806f16c01ba0805437000378804e080002f09f09c804402843c00160b65f8000e0808dc500386c80766baed0001408005c905873880760800f43016e54808608fc38b000010800a08294a90002f48014b36d1c002408029e30808cc802808025010029f4803c080103902d474800808008290473bc800a080fdb7001920804a13303c00f0080094300507480460328e0001205562c006ec2e8e002a606b50c04260800071080009d0932390048067d080084,
  0x80283d0954fc80720814f570001f8805601c4e400d60800b570033f081f808001ebce8da080660801feb00ffb480081fa72c000c080067f006a04802a0800dd3001b388048032108004e49a6bc00c4080040900f7a484c8040fa400260800c6d40fad8800c610eb00016368334006801ac54002204a610008a9f513c007a0800d81003568807808039b30004b8801217870c0004080122b059e2c805008007db006c448004082ed75000054800e599cf8003c8fe790000c0800ef904d1b880100800833023d48806e080064908e684807c044a3c02ba0800199020bd080d80ebae0000a0806b2301d634800c08037490003fc8032080121f0ad6b0800a501414002c1b55ac0072050b00007892e630000a0257dc000e0855ddb0001a08064089ca0d000048839e0806023001bac806008352510006dc81da08032a7009938802208004bd01353c804e08025cf00bec88008,
  0x29d5400018080174101c5908006080963d007d4c80b00847dc100044c800408088a5000c84801a2746d8003608006471f2b84837608030ef03c8708048080068544d7808026035b2400662bf378001625ffa4005608018130043d08090279c1000a60800e21002454801801de44001e080177b0013088038081bb830007a8802a08003a1034b2c804608085a30005e88044080022d0613a080400a3da00024082616b000348803601d9940030084986100014481160806b57000aa081a80752d0023413aef8000e8b579c001e063df0000c1329b8004c08023f9063f6080080802e9300c97080e2080e01d000624809008011ef001c74846a0801aff0021688004080197902ec508020083830002e02646c002c0420ec001ebab860001e05197c009c0801e0b0b9cbc800a0801d6900313880180d069800080840e4f0000f8800c0f74800136081831f0007ec8024,
  0x29ee3800ca08267e300086480264bbd38003608215f50000bc806c080244d00664c80dc0800d4f002fac8020085ab4002e080033516797080840d3278000c08005cf192870801a0815d490006a48310125454047c08046090173bc812c0203a4004e045790001c08007090053b8805a08000ad085734801a0800f7f01dbd0802408009a30addb88034080221b000900802a8539740008053cd4001c08000df080022d021bc5001e0805b2b00070880260801ecb00915480040806f4d000ffc801e08000351094e880440881683000050801208006652b8b1480164185c0005408008150069a8809e01a3cc01363855300182081251d00326c80fc0808e750068748034058914005a08026f50065888008086bfab00002880040e2bc0007e2261f4000c0800d2b0074c4800c19e21c0092086bf0001c08003d1106db880980801b7f17bbc881800800905002d9883a0080152b0581e8805011d6380034,
  0x80177701a410805e720e04005a11b500000208021a10b7b9c80a808068ef00164c814a0879003000038801001c48805f602b624002a080040720801880600805b3d000428802808016bd0215b8802a085370b0000b48032083afe700041080540807b3b00032880120b5b5c003a023eb0000c0274c80020080033d00f998804c080e3290012c080a808009f5a208d0804a3a819c002a080219500a56880dc0814c590013508060189750003e55622c002e88eee8005a080bdeb00015c802a0cf9900018080002b10000470e0401004e0800b99045f6c801e080a0ab0002b8804e03f5ac0012af6cc8000e02552c00760800841005460858403483800c40ad2b001be0dbddc001c089fa3700009c80480297cc0060080009d080013704aed5001288cd880042229a4c0062086e527000020801eb090a4002e0866e8000208013913b47dc80ea098f2f50000108024,
  0x8005a7018628801e0800871138f44800a019c0800a4080319f000d00806427b358009c249f00000c319878002612cb5400160927e95000030806ccdf66800300860ab70000488024080011b016650802c340838002a0809bdd00170c8046081df800482d3c180002080e15900019c8018080364f0071b480047d62bc00320d0ac80084080006d02a68080062aafe4009a080024b0171c0808033cf40054608072cb0179548102152c500028045420005c080085d003f288064082ae3900006080420802bf3000cfc800208000c1050398801c08028d5033d20800e0803cb506280c804e04e958007c0830e0900009080d207dcac006c0801f0d0149ac806e080867d00fef880342351d00006a0e02400322a134000fc0806aa3005978802e080632f0016d4800c07155c0012080025f852390802a04e264005412705c001408c288100005c810e,
  0x4ea394006002a55c002e133a58000c080152900156080200ac1e0005e080835d0002648020080f1fd00139c80220801f8505f5e08006045bdc00c60802e97001758803c080018d00fcf080560f550c0072080214f004b40827a0803edb0048cc84040808d5f001054821a06a83000200800d7901d510800411c748004202e284003208b2e000360804165008b548082080a079000390800e13028c008e080107300fe88802c0aa4e000220803541023fac8006bb4910004255a064004801f71c005c0803b9b0007b4802e0800751005898800e08306b30007c480362397a0002e240e4c01523054a0004608131c50031a4800c0800f95002a248026c4d090008e08417af0000548096104aa800781c8d08006264162c039405180400180802e93032c4c848e0857d330000808040080035f326700801e0804f630008f48078080030101b21c809e,
  0x23d6a0000601adec001220abf0001821d9c00066080683900103480be0955b3900001880f608029e904e5ac801e0825dcf0004b0803008073e5000570804a08058b50002cc800a0804c4b034ed8806e080de5b00020c80780800bcf4521ac80460801a1701623081743e182801a40801e4f06ad40801a0f763400220803857003ac8824008012c11fbbe880d4024da000600801003002ce0801808006a34cfa508042080107936e6b480240dea0c00100800c8901836c80f20800a81039220819c080fe5f0009a881a00366c800360386fc003a0203b8000208000df0148e4803c154724001c42bebc001e3d0998002044246800040800083764610800e0811e2b0005cc80a638dbe8005c080690b00055081540710e8027e08068bd00a994802401c4fc006447ac6c011c0869a130000a4806a08038a703675080c6029e5c0056d17b78006008000bf029fc88072,
  0x31e6c000e08004b101b100801808001910992b0804e0800af31c9c4c807007572c0186035c8800b088a9f803c065cbe8002a04b17c00180813b8b0007cc80120800fd1039dc08118080176300b910805640709c000c035f840084084aa610000f480160800d790183d880904458d80042087ea55000054804429396c001c1e371400b4413ebc002608002a526ba80803406b50800c2080034701253c80ba08001cf0096a0802a09ed940052cea91800380807f6100138880ac465060002aac4034002408007e12cb35c800230a4c000166dee7c0026ae6c9800427005ac000c080032b015914802a0800c0700137880760a54ec010801c4dc01084b521401a041663c004c07d58c00500814b850002bc84540801ec504a0f480a25fad9800143b2040004e0c8d1d5000004801608009d982f398802c,
  0xcfc74009a0801625034f388132260d54018e2c306801f008003b9013d2880d80fd548002c8a67a0009c0cf1e801741a56c0002a0803ebd000674801ecf9110016e0d5994003a0805921005a608074081458010203cb1400462a52c8001e310224001402366c0082132780004285dba400420f91f800300803707008ad880a8080131902ee7880080bcb7802685032980014060340021c09c718007c08ab427000030801eb85834007a080085d040ba0803a377ab4000c0800599030264808c080075116358c800c87ccf400580800581011cc4804e08008830360a8821c3796e0000c080038f0163c880c01848a8004408002ef00b900800408000b5084b58802c01bc200036490fb400280901c6b00005480d2080025165b2c08110611da000120bef6c003ca2d9b40034,
  0x143a3c02240803b5f00103c80460804bdf019800803808213fd00035080ac0816cbb000ca88020248ca800a01f83d8006e02923c00c00802173000dc4802e0803fad010e00801808009f70cdbf08006080036d06299480120f5d60003603e5d4002ab927a0003808034970043d0805201a7e4003e2b459000c4080044504dc8880f80800977085f8880d20803631000b44818004df5c007e0803383011a28800408001c976689080240803e3305ab8880182715d800480a1538002c08001af0768d080160804c010007bc803005f0ac007e0801f49001e4880080808acb00120880d008058d500133880260846a750002b482d621bda0015a180000708000b371028d00540574d4013e5f7438003c100001f0cdfb080260800f5328774c80180801ee30df72c813008002f511fb2c816203771000300211b0000208004b110546c803c083dccd00061c800c08266a70004548012063ff8004e,
  0x81e0b30006c0808cbb1b18002209bbd40002080038f00ffa080ca080002f7d6c7c80063d3d400096080f1070004d48018538c1400420a5ae0009c6d73e80096201c0c013407e6ec005808196f30001a4800c0840d930000e4801a7b08380004080007108000e5023311004808011c30b4480804208002a1029ff480e408050c9012e4c80860202a806404ca1480074083d1390005c08006236f0c0082084663900015080180800ae703498080204d7c4000280803161000e1080800800445005470802a13c324000a064758002008134ff0001888046082171b000444807a080621701b5388022080065b06078c8074048c94007808b3bb500001c80040a9b6a900000c800e08048ef0093b8803a0801021357fb480265bcf780004080014b20a24080140801fd302a33880160d9494003202bfb800ea080468b034144816208007c906fc1083e40a4be8001601e2940054,
  0x8005bf01c224806e3b2420006c083c7370000f8802e59af3c001a2fe2b80022042bc4000c067d0400500816cc10001f4800476208403fc3b346c0042a35a98007a7480f4000608d72800360805bd50007b480066c66400082080015d03141c803208012b9388fb881420c8dfc005434530c0198081df1d0001bc803808002094de27c800c222e8c002a08060bb003fe08070499a40006e08003cb00c26c803c08000e5080013702155500dc0305f4002408004fd00df5c810804f88400320800a81003658803c097a8002e0080003b3ba2408066049f8c015e080406102c1e8804c08007cd68ece0801427c2180036080229f0269cc806c0800e59015d4c810e331af803600f8108005e1b03fc00320c849800960446a400460801127002280800c100001f080006723c0590008425288001608009433a041c802603b9600010,
  0x8006650ac1f08006900ed4003a0457b000980803853068ce080f0080015103598082b2080003b08000fb0541b501d803db54003002a774007a06d9a8008e38dbc400d208194f50000d8813e8e2c9c001208018b90070f88008158548001e79dcec00600c211c00460a1ca0005a32ee9c00240825ca30000b480200800d2b79933c8048c1d27c008a080e3fb000bc0801e0817a53000d94801c02eaf40062041a08003408007bb0475e0805a0800d6902b49480bc05bafc01541cef54031808075250041dc80120800241013668801a0ea53c003c08001f331fe8c8036080456102a9a082aa082ad670000b480124630c80014080d7fb000ac0800c0801e2b018cb880280800bdd016698802c08284b7000400808abc1814009c14f87c005ec467e8000617f07c00360805b01003780803e080044f01d834807808075e50003bc80a60802acd08a8b88126,
  0x80ab4d00b278803a0801db70228fc8032080b82b00016080480803c6502ef30800a27ebbc000e600760004008009a9002e2080087e61700072080494500595c80c40801fa5021534800208001f708006a1008e6101a2108dbc02660f1cf0001cc3fd68001408007cd022d50800a059d84001e080289709d920800c080009d07a59880689581780052088a4a90000b4807a3b09e00012081b15b00148c808a0800709017d0881a80808777002a78806609515cd00000c83ec17ebc4002a08a56bb0000a0802204b954000e38dbc0000608009c71af86c801e0800805001f28802e080006708001af046f8d0008080e323006ac4840808007cf03c884801c081666900044480180805e070108b4804208b224f00003080200aefb00046080016f08005f3011e2d0020080059f075064801031cd94001a0800251080043f00715101360996d5d00000c80900801085007614801801b66c001a0476c0008e08016e103b31c800e045878003c,
  0x82cfd100042080de5ccc7c008408020e70011f4801239f918002a08008f9002ba480422230e000c84bc110001e0437fc00520800581638a3081ce0802cb700858c815c080020b40caf480f20290f8002e0ac4b1b00000c80b00c0af400040636fc0048051d7400200800dd50924748096080d44b0003688016080476f01302c80ea0800089023bc8801808040210007c88012c7a394000e084b6790004188006080b48b000adc80d2085ceaf000028810c08003fd033c00827008008690184e0804e08016250015cc800e08005e7025598803c9f0430002e08103e1000b7c8014080017501bb5c801c1f4c3400b04612b4001208002571f82f080a808f66001840405a8015e1083ac01f008e1e0900006c8030b79414000811e2ac000c2cff3c00060442d80034080009d080015d057e41002021b980002408038b70004188006080047f049094805808009d91bf5648002,
  0x826a130005a0804e08032770014c480145672bc0168080b53f009a94802a08000530800305053e5902e6080300d004d7c83009f83dc0054080048100d17c8012050e20000201dc14003606d910002a78ef2400728cc75800040800c73001c5080140801471031598804c0801a110009f0800e0801bc5002bb480066165f8000a04622400085a8ecc004208108a70004a080040804133027558822e080619100765c821c0582b4004a0803a6d0017b080240809cbf0003e88096081068d00238c8478080055705e914803808028bb0c155c801212053800063ca324005e087390001e08bd743000024801e01c69800204df19800ee4eb3040032131b28011438929000540800133011608801e151eac0052021048002a0800c83007d048062080090505a190800408143800b4080524b01d280800e080a5c1003e8480184f11c4002a080299b07a9608040,
  0x802add019e188188080269b000f88804256b06c005a04bc80004006f30000d808019a9026070801808b2c09000060817a09d924300000c80b0084088b00005c801608000bf08000e5040ce100ae1977b40050a769fc000408000ef083c6480682e0034001c08003b30088a48072080026900945080362a003c00064582f800140849b4d000430801ccfb6280024080169301605080aa02c5e4028e08004eb0071608204b70b18000639d1ec0036080686b0002e083f60806703003d1c813c4cc6d4000c0c8154003c08001a3014c1c805008189dd00049c8094080025901dfac805408075d1004d6480240820e79000204807861794c0024080c4bb002acc801a080066503cde8800a387ad400500825543000064801604c0f8002408001618f5ce0801e030dec00200a26c1b000014803008843fd0000ec804608008330c952880b008077b9001c7880dc080155f0dc020819a07ffb400a6,
  0x8018a711e148806604b5b4019e080c07d000a10800639254c00b2080694700228080980801bf712ceb0827a70f8cc000807a5fc008299af6800120832b7f0002948012080833300030080421a70cc0006c9bfd000c2cfe594001208043a5021358801c080025f7233f0802637a70400460805449001368802a080008308000bf02385d002008014b70039a4802808008efa70c94808a5f67c0054e0800b6f001ffc809608a01e9000068808240e42c002a0802b27002b20801414de08003a171f3c00020800c9d00aa0080280953d00014219e68002207c88400240833409000384800e112c60000647ec94009a0808d7900d320802c0801ead00b0988006080f7cf001b64805e087a26d0001808018d46850000815f2c000ac08003f5047bc8807408002d701e8008052080004942417c80a22e0a5800625fc044028808084af0040dc807e131be801c0,
  0x25f3a000520800fbb001d648002c8b3a800720805e5700b98480160800119641dd880bc08008710041b080160232bc00b4544854001209c3ea3000018801a4badec00300803f410221d4800608007cf58ae7880520824d0700099c804e2545c80032084ce9d00034480060f0ff800c601f534008208088fd0008b8805c0800119080028101ef2100d808032cf001e50804008007b500f9f08006082815f0000b48018080243d00405c80a85926d402e20612600624080357101ec7880140801079001c30807ecdd1440048080002598272c801c08003371b497480185e4ab4003272d8b80030080006b0b5b08804005bf38001a0805d0501610c80040800ad90308348014080016f05716480784a1dc4003c080017f0f257c801203acd8005202694c001e2fe7580006080a7fb000c6c801808048470050c48062033578001608002e301248c8030b7fec401701140a402e2,
  0x2b34c0001c0811e5d000198802a055a7c005a0803635006f0080420800053051504803001983c0042044328001883b1b8005c0800d810be0f08016025cbc001208001b143b660800c091afaf000048801e080006b080019102df8500a25f60e800121c1bd401dc01d29c0036165380024c51a4780028080560f00f8e88072083038300098480742c02f400b4080e6e90007e4802808001e7009894800c03fce40012080187d0acc38801208001fd19ad6c802a08000970dc6e0807808001152780d0804a03509c00ea0874aa100003880ead1cbc401200800f4f018f4c819824f83c0040023214001a3cd27000b80dbae000300e22c0000808005773f58d0802e08026c300066c80720800e59017550802a0800b6f00d50c800c080ec510006fc804808036e3000504807804b68400060803e87006798806c23d720047a0801f0d038de481220803a1f0069f88024,
  0x800b9300e1b8803c080033b033920802808001e7080023b023c1100080800bcf0e60808088097350000e08024d9000b9c8024080300103740c804c080051b0904ec80443d853c008a33ddf800040800ae700657080c60c64d400f0086724003e40c6280060080033594dc48809a02b2cc05280a86e4005404ab5c003608001072b59f0800208004430432d4800608000e9098f8080041399c800aa087acc00d2027c8000044f6e7800b608004490d35f4801c08027770110f480f20800419101e90800c08003012bb1e8800a08000490810e480801475e4000a0800463af90b0802a027da4001418df54006aa5d4a0002c0ef1b800769df74c019a08065ff0231b880e4081b7af000b6080b406851802343e8a9000282f6a0000440809a130002a88040084512500004880063ab2f400c6475b6000141572580246080080f0103c48036,
  0x8017230daf48802a229e8c00520800455004c5080062ec9bc00180800139064c14802c06aa0c001608000e90800283017071001808013d5000f6080080805471000cb0802e0830bf500071480720ab570007e0871c9f0000e480ce080102b21e2a880400801021006dc881dc08006fd005c0081fc080019106616880667b5c9401521471a800340800427008a90801a08003c70055dc800c0804d9500e17480fc0bf6ffd000004820e080c7c10002d0809808020b10013a0800c0800c2f0044f880600a55c8001c08001b100e070805a0f017400740b80d2b000004801c0801d8701bf0c80c0b431bc00360800c9d00123080140803be1000418802208007d30d770c805002f78c004c0800283031224821c021a1403fe0871180004080049d080050b0044d100ba435e7c000e0816fa9000f20824408c3a6300001880080805b25004108800608009778de8b48024212bdc0042080efc5004b50804602100c005c08e36bd00002c802a,
  0x14e1000090081c6db0000e0805a08054350137ec802eb1bbb0068604ba3c00760742c8002a080824f013434800c5adcec008056569400280800e5973053c800c0a07ac004208252e500018080024a3fbc002808004e102754c802a0800e2f05f8c8801202dce400261ab20800280a5738000608072cb002a9c801a0808041017728800c0bbdc000120820dbf000514804e0a760000a20800b891555f482ec116724006894b23c00880d2cfc000c06d4ac0014080022308002c5016f1d000402eddc00444fafbc011e0801e8f0007988066bd900c00c8076d540070080fbe900126c80620805855002918809a1a0b7400e0080166f0145cc80de0805897003ef8806c080021d0434308078301280002808000f10800167233fd100ce0800abd00163481022a91f0001c0800b1b04d9b8802021e578007004441801fa05d14c001e,
  0xc0243c0026aa91a0002a186464004208084650005d88006080685d00082c8040080160f299acc80140800e5d00121c8024080553d006aac809a08022910021d8800c0805c3302b5c0806c08001eb3f2808800c08024af004bf08020d1fd70003abfd72c00540800d7900108c824e1ed2b8016c42738000660807027012d2c803caafd8400140b424400fc080064d0259fc81d898193c018c080006d08000891b114d0018d6884c001a2d54b0002a0803821005d4c801008002810d304481262053b0001a093dfdd00001c8066914bf00028171060009608005ad1a5644800808025f7010d148028725d0c0002080097700d070809008084a9000290800608000b30c9784804608175e100016881340808af100bff081380800a570049c08028081e29f0004b0803e08e825500002c80761152d8000c4a70300044080099b17d74880540805f09002cc0803608577870000348010160764001a,
  0x802a890c16a080520818ad9001d1c80082a1f24006604c9600096080047f237c14809a080033d006780801a0bb8a1d00000480cc0807f63000b248016080d2350055c8800832dba800420808357000fac801e084ebd70000e880f0084739f000058821a59c0dc00f008036e9000f6c846208014e302fa0080ea0817489001b54801a0800d69001e38803c07b280002e0805b0f0007bc800802a2a4004008005b3003aa4801a0814cff002fe0803430973800620963de700001c80283a1ff4006e080036d01c0d880ae24ceb4003c080123101c09480660800b9b7f4df88006d5558400b82b4a54004408010c103a6948012080006708000ad229341008208002233b2644813a08019b1000a588010082b5ef000bb8801408000d308003b301e2810018080582b000a7080060805da900125c801208079570063208016072aec0048ccdb9c001208112eb00294080500e312000300807bc70077c080540804c61002b2881e608f692b00001c8310,
  0x8000b308961c839052ee640032080152b0016d0803c75f32800541292500042082315f00058c801e08009a30169908004080317f002c28803806ede8001809b338001c08000471a09108002115edc000a036378004e082fb4f000534800c08380ff0000cc80ec2a41bc00ac43de4400e610f138000a08025bd000cb4806608054130006a881040805e130059c080240800b2303edc880c6080118d00190c81680803d3300c5748090022564008808005e700627c80200ee0fc000a6fc318005c577220003408007c3753318806c08004a3003f60800223f284001c080084100402c806008003fbaf569c81e0080011b025eb48144580914007e08006490037e0803609291c006e079618002e081aa4d0002ac807808088cf0011f48068082f76d00010c801c080f7810012fc8036080a7930005e8801e0800b65133c148026080c9eb000710802808010bb139e0080380561700018,
  0x8585af00002c80cc880e4400b20e7180015808005930087708042080263b00097482aa0807d7500850882423ff37c000c08065b9001ba48042bab43800540a9c70000604bdc4000c080b3e1000ba4800c0800e09050b4c800a7de0200066758de4001208003a9031ad0808404edc80008af0c28007022fb480062028ff4001c080025908002f90107ad005a11abe80030080ba0d00298880361bd8cc03aa0801f1b044728801608b74150000248084ca983c019401d1d400848602f4001c0fcbc40014a0948c00d821efcc001e4997f8026808258950007f8806204a50c007008017cb0017ac805a08008ad4b78f08036022f5c001208167110005408002081a4f10009d48114082b7c003602bb680010080040f57f46880e4080008b09c6c0804208022670007748014082071d00014c80c439f60c0068080015d03976c8004,
  0x5f4cc002c0828cf700097c80340806b5f003174803006117c00fe18b4f804c049891800140c7f30004808001910c1ac0802a01b0dc007009d690900000c802c08008bd51b534801e3ec7f800880800ec3025ea880120800a8100498c803c06f684005a044ce800140800095026a10803a1258a4003c0800fd92c595c804a0800ddb0060b0806405e7e800a49bb8e000f692aae40126022d6800046df6e000120801b6502a24c8026c2819000780ef0c0020402345802102e15180016304884004e2aabf000840802ea3007a888096021954006208015cd002708803a08004a907ba5c81c2050be000bc10d6680010073c980014080033d144ee08004080be8b000408800e122ca4004608030550050708078080565d006a808030144f6000ea0539dc002608000ad01c30080346b6d48000e,
  0x8004450cd298800a1e9fe400e071e85c00064e6de801540808e150119a080720802089000ef4801a0800551243de8804002a40800140800aed0a2820801608023ef0007bc802608004fd0036e8803603b8cc006603b4d000f60806d3100157c814201a34002189336b00124a20eb801c408000c70130c0800a08000a308001330170dd005608001b708002ab012d0100540801d5d06c21880100801669000e2881220ee97c004c080022302af24801857c06c000e0804e9b0034108082080051b5ee8c4802608117310008c080f40800b8d00907880ba0810f79000384804e08007e10cb238805c030c50002aa8a9f4003cd24ec400c006eecc003c06496c029a0803085001f18803408211af000090811615b51c0084693a9400061dfed00052080068300641480180801d41093ffc809e17ede001ae0803d030032f4802a1171b00072080416b0028448056080003d05f1a08046,
  0x80ec29000d0c810c080101f006ce4800e0800059a81fc0825e08d628300002c81bc080590300074c802a0800e7d04ce88806003d838003a07728c0066d43a78006c08018d1000ea080843efe68000e08003373ab47c802808000c11de374804a848e780022087e32f0000848062080366b0039d08034080051501f8188012080a6d500056480320800035080007104e7a103a0080091d038be08060068ca000600802e0d000d20800208005030a5634802808467890000fc808a910a28001e0c876c002a08002b308f44880a80800ce507582880020800b2d23abe4806c60d6b40030080540d0004ac81500800419af88ec806a13f8a800120802275016fa480f608dff85000048804e31c0bc0114223b3c007a08068ef010360800a087e85f0000b48062ccd07800880801237007ae8804a0c0de401e4289224003c7d42340044080159701f70c8052080059f60ddb880fc080189d001500826009a0c0000c,
  0x800b15005754803207edf0001c02a1680060081d7410003d8803e123d9c003a028bd8001a05a5fc001e0804a0f010528806008005ab4a0128800a0800ac1002454803005b80c0002080002b080004f09d3a10004020a18000e28e634004029b1c4002a0803c3501456880740bfe00000c8f8c7801180802b55001848856c08032f907c420803a08000b508000c51ef7750024080132d0133d480060802d9d029b088030080162500619880e608079b700174480fa276738013844e0f8000e04d2340006080038b115c60800a029784000c080f0e3000324801e0800ae5173cb880e605ddc4000c080b1f1000b24800a492900001486eec8005a0e53cc00a88394ac01780802e01001cec80de080661d00241880020801d351a470c802a0a92b0002e080015b6c8a54805c08062fb007c94807e10008590086c080285f715000020805273000a648018d093340024,
  0x80103d0dd340801208001f32afffc802408007b503174c808c08004070050fc81ba08005cb00a2a881ac08037f10375b0802e02db9400b008008530d04e4801e083043300066880040800e3519317080a80e5f2000a2b3319c005a08911800901f4d780048080de9d0018d8802c08870dd0000208006192ddc008e0d3a2800020819a6f00055c8022073ef00038a4a7c0004602769c003c08193b500015c80080342640046155ee0006242809c00940d20e4000c08055b1002bd480c866388400120812e2700041880a067c1280056080222102143c807c080062fd1add4804201a88000260eb2c4002a32a52000e20800cb306cbc4802608002c504ceb0877208002cfc2afcc803292a9f80046080025f01c6d4804e4a442000963b18dc00808eee8c001e08002a101529880a82b977800064dfbf4001c08002ab8cd4748048,
  0x11299401eab5bfd800f2ab11d400ea086aa0005e08001f703bea4805c081f5010006f48004080035b00a3bc80367224a800066409bc000e080188f147fb08052080946700e5ec800e0806ee900ea50802e0802831001af48026080c28f002e4881361161e40036082dac100033081e808099490008c080843776080168080061103fcb8808e081cb490002648206080546100ea40802a1d1e6c006a080102b06394880660cb52c000c0800283028374801208013bb1da3f080780800f4311dae08024080017b4806788014080024119c75080280802383001da080380801ad509c9b080d6b60de403ec268e7c001c060d740062070d3000a00801471004f5081401d38d0009c0802c77011b188028b15028000602e194001404040c00120800e7108b8b08024021a78001e08017bf00227c831e080013301dad0803c65f4380070099b857000018801a08026c301df9c8022,
  0xbfe4b800180802f81001f38805c085df0500019080120800b8925451c800a081a8a5000be8801e08024cb00087c80660800edb03d590804a252e6c00249c4e4c0198022b34010873a77c000a08591350001208030080062335afc080180800c896722108068080011909e14080a606f354004e08091670001c8801e3bd8ac00061b22b000240de708002408022bd037500802a08002a108003a100c9fd003e0400f000280800265080032b0064e1009c080184904b7f8855e08081c700044480600802a650045248014020684006c080041919d594805408001330b425c80840bea5cf0000048024080019114986c8072080172302057080104047f000a8036660015042114000440b012800d208054370027d4801c0806371001a0480323e6d68003402f73000320801253001a5c801e0824c53000970808a1fc8f400220806b2d007ba8800808013192d968880a676c05c0204080003d04ebdcc0a4,
  0x80142f003050804e3c4b8c006c52d614006608001f702d410800cab3148000c08150430012a080220b3f340072080e6830023b8809c0803ed7000cc0800e027bec0016782478006261fdec002e08002654a1918802c082cee7000100802808006fb00255080069ea954003e02cc180058a1ee48000c0805a1100942080f001ab800288085ac0700009081220e9684002a1fef28000408005cb0ac9b0801e08006bb028fa4808008003c700d484813e08020770009888058080004908004450677b900540800d0f1a3040823c05c5d8007215d4140004258b4c008a085cdad000078808c080a55b002e90803a30369c000208008ef00327880160ad6f4004204a1180024087831f0000c0809c0800e870043f88026081a8570000a48066080050b009f1080a80802f7d009c2080d20a43a4014a021a5803a8096cc800d81abaf800960305d40022,
  0x4cfce401b60805a7f001900801c4b4b18004801cdb8000c643aa0000601a244001e082d54d0006d8802408003fb00b2b0808602faa40016080170f0009d880180813c99000198801e080788b00126c801e0800d8b086730804a100001daad6d48034061ecc00ae080015101e048807e66c114000e080026b2a76c0810217b53401d40800827dbd954822e0800eef05c6d880960b8f0400ac08005b3004ac4802c2f1c4c003a08002330271388026087003700017c80a2032248012c0803d6f00ef00820e0d2e94001809b001d00000c80200a37cc0058080c4c005a4a72100008080599900f500803c0801afb02da788028065dd8001e4968e4002a31bf4800304f792800540804f070244e0801223e9bc0026027290052801dce000dc8f6088003c08004c72a2b50806e0f2d64004e08006d3006b3880160802e0703c99c803e,
  0x80281b0030d88090080010f031818801e080810d007704801e03474000240805df1000b88801a08213f10000bc800a0800287092b5080740800d8d001e288016047c04001a258e7800960804a4100a1b4801608043e101ea50806613a85c006c08001b704cbe48030299cc400ba0836e650001388032080babf000aac801808b212d0000448082080a53b000600808408000ad08001cd10de9901c44e9010031e08001bb01050482f80802e1903eae480260800a6308604880040800b51015c30802a080009508003470236c500e60804ec10005308024029e28002203eba400086dcce40046080163300ae48803279d17c000a0803565000930805ac88be400b408260c900008480b40432e400120b9f28005a081721b00012c800c03f93c00028c5a0800246d6190007c08023f300ac38807e080008307092c80d2021a980026032e8401b0085ae2d0002e4803c080307d00ac6c855e01b06800c6,
  0x8004cd4728248006081fe49000078804e0800fb300255c803247bf88002a68a754003c080024b06ad24801201df48002811fa78002a02574c002c0803cc705749c8076cd6c5000782fffa0006c08331db0000788002885854007808053f5009284801208001010a6810805a0800b034aaa24804608064c7000870804408007ed007e38811a019e4c02209b7a8c01b60803fe9023bc880da1355ec00e40889761000034802a08021b500eee8800a23dc3c0068080556f000784805403da0c0016080386f00ce40806205593400280418a4000e14b490006c023398030008205390003388022aa9d3c003004914c000c081e81700039c8030080443b02ed4c807808001cf0104dc8062080348b007268844411d32000340801ab100109880060801e2f005964800c0800017240c848098088302d00003480125c53000034080468d0121c8805a033c540006,
  0x1c1ac009041f4540062a274c0001208071ef0002ec8052080083f19bb5880325c2bdc00ae0808f4b000908806008006d92d5398801e245f2c003a609f180050a327e8006008018b30701c88040020748000c080045506f450804e0810a6f0002c48060145b0c001807974c01a40df2cc03b61944b0005a082db5700014c801601c2f00002082642300029c800a08b692300004880440801c73011e90800a0801b8301a70c8032080045d01a1f881800216c800a0080015d017f2880c8083d69300006880a608000650266c4805a03cca800180743580026080385701b55c801e2e7bd0002a08000d3080079d014ced003009296c0010ae447c002c080015d01a5dc80060654680036035bdc000c08116b3001ad4807c0800607171144824e0800095106b4083341196b802a00a2fa8002001cf88001e0801db70016fc800c08005fb0146ec8028,
  0x9d168001808295ff00005880060814cd1001d14800405699400240803f91002a9c802692c450001c08040a9000618801208253c7000324800208002936e0a508028080085f0fc6c0802c02ca9800f608613070000dc80b204708804520800a3901df8c810e031aa8006a051edc0084447264000815bfbc00220800e75007158806c0800125043bf0801208041b704860c804410e70c0028441ad400480520bc00ae080fd9f00040880260800773005f74800c0805b9700043c80c4088656100003c801422d2c400ca2f76c0004e080020b0d625480144f9994000c0817c75000c5c80100801f9101059c80186594cc00440800665002b0c802a0e6cc8001217a55c008a047b00042a080ebc10000fc827608000436c7740803c08178ed000138801401dc6000040a39c8002c02b940001e0c725c00100a640400d2081d55d0000c0810e,
  0xf6888000e3964c40012556118007e0800f0b0019e48132bda5980054080485b004130801008000a7026df0801823382000b008003356e14c08102355f2403ac08000bf08001a3023bed00120801091007bc080020800f5b00154c807012606c006c285b1c004e08716b100007881800801efd00a24883d80803fad000768800e08adc4d00005c802408024850d9984801008430c001a08000290800097d95081001842cfb00054083df37000098806a7bd8b4001808000a3069a2c803e08413fb000208800a08000c547a504800298569000480ac480007808001df0384d080102375d000260c7404300000480160803a13000ca8804ea94db4006e027680006a080020baf65e481e8080042d007cfc8256080006b080017b0582f101520801639014404801e081abe10000d084f2083ac250000ac8024028564000a02d8700012022404001a0801e2507cca8800408107a1000b70805a8ccafc001a,
  0x813b8f0005c482ac02148c00d8255ffc0008192a84009c0801feb0036a480660811ea30002f8800466c54000240800eb93e1408806e06ef3c003ac317b8003608a673500009c80740969c2d00002c80063972f800222d2e8c0018080150b008c1c8030082a65b0000b4806e080021d09e4f8805a0801d71010414819248d940000c083c62b00005880540800623007280806493e178003208006f7051fbc82520adb3004f8080052f00e140807e3aac14003a02907000180801597011520804808028df004350800e8d0dac0016241a58004e870a2c0018080022d05e8b480420805e9f007848800c0f8ca0001e08509230000b480323a64c00070054720000c0804f4901d1a8801806e5f800141b2db0000ac6e694001e080152505c6a080420800d55011c7c80147061a400a00802b550093cc801268ef50001e080139f016e24804e,
  0x2466f800caa60ca40006080003b420e2880440803c5305a5e080be0800e75027fe4810a0474d0004e03301c000caefa640012080009508780880820d8c240002080004f08001f303e9b102380fef40010a02cf5c03ba01e8d800d0066558011003a508002a0d20ac001c04710c000c080051700705c800608003d100bce88014080017b0800209029ae100046013f8000608009d97292dc803c080296905cb5c800e2ab978006c0ae3e000a008000b3017fa0800807a8f0007008000df0282908098084340016e0a7f4403a2080078d00bfe080ea02a21400a6080006b0800089067981000c080103921517880920800edb003a7c80241146ac005a0800c0701595880123555a4002e2d0a08001808d0a9b0000488024080024b080037702e051010a0800fa70a5b5c806c080028d00b23c807022449c019e0800821780888801e080032b035f6480906dc2e40084,
  0x814999000108807e0a175f700000c802c024d640060083f74004e02bb0801de080010d013fec82960b4110026e04bc24007e19ad4800200ab8a8009c0800a130880a080048850a80074080178d006fb0805e0c2184001a08008bf001d80800a08030bf02e884807a058e58003c080230b073f0080303c0a60000a0802f05031dc4802a081f11d0007f880320260d400729595d0019e1c66f4002a5f5960003620176c000a08001a300ba608038129a30001c0800bf50421388054471090001e0199440078080179b00543c805a08003fb17ebf0801e08000ad03141c803808017f312ce3c80520538e0024208019a30027ac8192757fd801e408028f708f37080ba69e0c40090080008308000e3052465001a08061c70008488046080474b03ed3c807804d904001217d918005a8025fc0042080dc85000810801a080038b0b44c4802a,
  0x8001a3ab262480660828fb7000470803453e218009e08490a30000bc800a0559f804f40da4d0007c0875953000108807e0800e7d0039e48030080157f005bd4803208000c1024908806a9f19bc003608000b5016db8800e0bdcac00480340dc01182865b40152070268001c097c200048080020b006d5080745d5518002208009050027e480060851e800028f8edc005a08007d3027ce08118080018d05091080f20223c400e291e16801940807eeb002c20849c0548b8000808003733b0ee88034082051f000630802608003011f444c803c0801163006964801e080003b6e8ed08022065a0c0026232060003a02556c005006d664000c08034f10007b480100801cf90899dc801e03214800602010a8008a0801ff30158ac809e39f4b80108080326b0045b8806a0806997006d74800e026a280042080006707293480c69892580118,
  0x8008293d7924801285f930007836e20000ae278aac0040080718700a584803e0801cf30915c8804e0801f9d01c52c82800802209004a348450081012700027c801a08030fb01fe88814e08004c104ebac80120802c39006e28802a022b9c00a208586001502b41c0000c073ba80002953e9c00122f2a0000486873d00018080751f001dc0804c8dc438000e7eb29400360792e0008a0800329080075500853500044c413c00b0080064902d26c80120800fef003c80810606534c04d654ca2801906b98c8000e0808f69006b14802a080163919a638805a0802b4b00c104800a0818d09000390800e176b6c00180802abb0046f480ee0d7988003c081e7010000f080f80806c9101b3e0802a027c2c01180802c17040a4c80840802f8100d974800690e23800060d097400120800065c1bbe8805002f8e8008a0801acf032d3480a0080051100972c8014,
  0x805beb00b50c8004082d6f100009c807808009d9d91c1c8140080c401001fdc82da08004554983f080181a3e800014585b48000c22334000040801147003b58811001a018005e086fac0030080134f05b41c8062080012508002570587c900040800f43001e90809e05b00c0024096c80100001c802a08001bb13c92880040800be18e40d0802676c624002e051eb8002c08a8ecf0000b0806008080c9001e1080a00936661000030801e081929b0004a4803e04422800183d53e802c2080109d38c4e4866c0809f0500b01c802c08004a90050d4800a201ba0003208003d1038bc4800a0823d3d0000a8804808001390de378806c08d2400002082661b0003d4802808000ef01a96480621f1cf80006080033d0049b48024087b7b5000154801c08041bd00ce1c803e051fe00034bcadf8006c08187610001e0800207919c002a0800e9b35be88804608a88dd00002480561a3dd0003a16c55400a4,
  0x105eec0022a21128005c08096fb001ea0801c30d0f8000c1dd7b000780800161020b20804a02dd4c000408005bf8394fc802a08008c30a2030802c0499e8007803bb8800a8081170500369880460a8294004e46221000446140f800a20c533c00580800029080022344b7c50036044148000c080d7bd000810842c08001252652488062080222100094c84320805b3d0237b0803c0804e6701ded8801008062d7004e4880080800e3502fa8880964ec65c0004cf3d14005a7aa2a0001a205f3c000a0800cf700fdc8809c08162a3000120801a0804f490008fc803a0800ab50e3388801e63348c00960800eef6380708018080016f0245a080080800295023230803c08016f90bc408801eab21ec002a08004bd010078802a08087b30001c4802440b44c000c1e011c000c031e04002e0800061024ea080120801fe101407c800c0b5a7c023a057990004a,
  0x80062b00388c80700801e0b009bdc80260801777087bf0803408056150207d8801801e2b80078080bdeb000198802c0943f0004601c6d4002c081cba70006748012080b7050004d880be12762c004401c0cc009a08003fd092fd0803e0805d3d00253c82fe33f018006e02437401a812c024002c8f1a0c002a0800c6100fbe080120800b4705686c805a080474b00cad8803c299cf002f208010af0709bc804808001a508006b9009a5d004a080295d02fc48803608016090a6484804c0800eed16c824802c1074ac005208220690006788038080ab73000898812608004eb003d84803a034248005a08008bf3d36bc80066f7d8800320800665007d0c804628c7e800960ce88c000e0805cd1000ee081980dd770014a1dae5c000a080018d07b048803008004a9033bb880662af7ec004e0800a7f005580802408001f7011c58801e08096ef000d2c81e804fabc0198080298709752c8270,
  0x8003350f2e10814208003fb74ea04800e05ec100024db61e8002401fea000340800133028f98800208051c1003c04802e10f8d80026080034701cf6480780896b750000ac80067b58100078078f20009c08016450d08b88004085927b0000608122b595ec004c0802273008034804e073e48047408004e100b940800c02d438000e08014cb05c68c8072128ff8003408001cd084e408048080a651005df0800245466c000662c5a000541a1448002e0800161080083300a5b500c65797500018080010f075ea0800825db9000360867d7500005c805a0897d00042080134501b63480dc08016970248c48134080dd35000cf48150145d8c0024080015106fe8c84721ca640001e0800779c4de2c8090080006d080038b055675004209942000020804f25022c04803019817c00ba08020e7008308801c0800269009c30804808002390144c080240800185037ed880900815a210000a8800e,
  0x80510d006428803ada919c00380eb75c00a008037f300a74c815808011450183ac80f004eb3c029e0809bf9002a78800608001cf06e3c48054080914f00dca480560801d7508ecb8801808002590062c8807239587c00160803edb00e0e88008031d38002aaa276c009a252480007a08007f700d0fc832e9467d0003808009e3008d408022022f8c004e0803e7700162080060801475002a2480380803eb9002734801c53e05c001e08901001040815b57000448801c080040705055081b23dd8fc02a40804a57004c2c8080797be40046cdcba8002001a248001808071f500b198823813cf980384158610001e082417300018c80201b0bb400040800fd93344f4800e0a4404f000010800c0802dc5004b688028c63fa8001a31d4f400040800199030c2480081842bc004c0822645000414805489da740096080753b0003f0823a0944b1d00000c80e6,
  0x7c728c00080e558c000a0801da7055b3080a840902000300802a8908058080065c799c020c0802cff0027dc802a08020fb004cb880160803761006a5c800808037f700076c8046080753d0003c0803e080035f7c4aec8016068b98000808653bd00024880600814dcb0008c8815a28899c0006374da8003c0801fa5002fd0800225ef1c001e03d390001e0d62bc0034080059f501f848008039124011e0800265037620813a080112d0024148486366e6000a00804a39001fe0800e03943400760807d45001578801e08000b35dffb480120805ca700304880720800c3150ab4c8014080605f00505c8054085093f0000ec802a083a4230001908052110c34004e0801f9902643080540b26c800f00801549000f4881460800c412640bc81720801b6b00949880b4080048107b750804809de0000261bc95c004808019971b7f0c8010bc628c00480804423000fb4806c01be94007a,
  0x801d4b018f188030020508000e0802b8d00ae4480581161b400500a9e2c000a0806e95001938803c08004c7008010807e09425f100000c805a0800709002040800c0800ef90b2368801e080003d40c02c800e45a910005425bab8001e080134f07ce7480240842b4001c081d059000cfc801e6a3710001e02ae64004e080e5250007f88068040b3802100825a4500029881b0b895c805b204864400480800de7003c44807c0802173046b848020622f64000a080222b0011588012080083f004854800e1bd68800100800655004518802c0802273002890800a04a43c00b40801337015ad480060801459002118805c551db0001e027ac4001208008f504ddd0802e090c853000024803c08fbbe100005480120729d800bc0800257080037300b9010046080074f493a7c808c69187400dc0800a130104648062080bcab0001a0818c591bd803be084415f0000848080080096b567994807c,
  0x3803c40054080305b0070148006049db80014065cc00016661b0c0012042db0001e0802bbd00128480360803661005358807e022f7400680801867033fd481feadc480022e02071c00460800061080015d2413990006037e0c0002097732b000028801821c53801fe08010af0c84d484600800e5d574794800e08062fb00b780800a080103900450c800e080024b08003f100d4b10058049f2000260800be9001bf4800408029d70703a4800c33f3cc001830d494002c0802983007b8c8012080155f008e58802221da34000681f588005a08003a9009d4480140801f390348dc804608024670022b0803c0804b49007d288260080ab89006038804008dd8d9000018804e0800b9904464c800c08008332013b4802a04b6f0001e06033c003805e4d40226036948017656f95c0046080028344d5a083800800623154fa0805a08924c00120800af102b658802a0800511002d8c8016,
  0x297d680068080064d0029d880360802ba904453c80420818b270003b880823164ac00620802ff904931080848b1a98038208000b508001f3033265028a11acd0001c0823afd000708802a0800a9332370c80140c301c0006080b5670002b0800a0b13840084a4bdac00360308e8015c0800a3d017df0832c086103d0000388004140130001a6a80dc000a0803841026268802408000c701f0e08026275a1c003608093b5000ff8801e0801d53015e9c802a08008e90aef98801e1defc4023e08001370517e0800c08132eb0007f8800c080010f3c0ab08012d8ec94001e0800c9501a31080684a47400054026e88003c080008308000fb7881a100c00bd6a004f80800737002590800a08081bb0003b4803013cd4c00540803e33002fac801a080004f0adf2080e8080067f0102f0800c0800233023628803208da20100005c804213c1300018080296502a7a08060080146f019fa0802a08003a965f6748058,
  0xc1672002880802db5005870800a0e9ebc004e02a7e0000212b204000ad3c728002c13e410005a0803dc90139dc805a06030800e208003b93c326480a4080a05b0001b4807808000c10534a480180800e870074ec80a00801ab1021fcc814601aa1002020801d4100144c81f402725c00280804e5300488480920852f970001708028052e600060080428900672080180805fe3003630801e0807d9f00bea4800e04e1b800066f910c002e0800d2b0e3490803008821710000308018080079d0149a0804409d64801b6082557f000b0c80520803eb9001428819a0801159001a5480fa0c5b20003008004810261c0800e27781400162b1ec8008006edc80034080201103fe10801a07e2d400a2084a1710000588052094c3cf00002482060809b9f000808806a08ddbc02be080184d06bf58800208dcc4002e046e18004205574c0038084021900008c8046,
  0x34cac010606e5680272080090700382c80160803e23002c28801a080035b1181ec8010084bf9d0000848036080446f002d1880a20801b9d001a7c807808007ed334974806e08065c50197a884140436d0026a080006d0375d4800a0802291012438800808016f70247e88018080654b0004288010029b08005c243cb000100802bf30006f08032038ecc00180e5c4c00660a3a03100001080228bfe54002c321934001c5805fc0096029e500008023ae0001008001b708002ef05754100240822f910009d8804a080f4a3003eb480c668f048014a080148d0070c4805a080004908005510abd91001608008cb002ba480300a96d5300000c800c1478f4015c084396700042c85dc072aa4001e05f4c0002608001370bccb4802a08156a7002de0804808002e701f1908018080376105e3a0800aa7973c002c062734000608003df004eb8800a0800a31051264804a08008adb9f6c08070080025f008be08080,
  0x8018df00a58081e002eac0000a080096b01335c801203517800440800b15173e00801e0804f750291bc800a10fd1000327307e4000a0802add0064c880480801af3002a188024080077943cc20801e080f563000594803c2f2e54008c05813c00401f2d74004e11c448002608061930020848048419eac001c080078b001df480c008009a90c3bf480260805cc3003cb8804c0802e2500ea0083ec0809d2d0001e880460801b3700b724801a0e6cd8001c08014b101d610815e080015d00fa6c8436080015b080017f124f0900144753600012080e9e7001c948024d69b64004c0820bc10004748030080e1c100018c800208026ad050de8801c08001d30804c080063ae29400242800003bedc8c8014023a14003c072ed40072080cfa9002e58801007c7b80036080006d03f4d4803801d434008a03201800240800989004b108024a387e8001e080a40f0026d4801e062a700066,
  0x80fa07000c58801c080004308000890b3b2100500808ff90020c085700800335005d2080e8cab81000980800425003ee0802808008ad01cef08024706ae8000e14a28c00760501c00002609cc4000a0800d010035288042081a3cb0003fc805a080368b0004b0806e08002a108f1c4804608000e92a1458800e083af0d0004b48054021a3c0004084722700009c802408265810000cc800c080371b0012fc80900c23ac0380080035b1bcfc48066084ef0021a080230900344481b80800cf7033af4804899b0e400069bb7f0001835ca8000420b3be4001002eecc00427223880018084510900004880241f716000c08cb6e00044080092b00ba688040080018d080065500b3b9012608042cb00fe3480ae138ff000060800815309d4480360e0e68004e08e794700003c809ec668e000d8044b3000060807f8d000ab480ca299d30001e0800e87005d54821816fcf40312,
  0x8005171ef90080bc190858022c080017508002a101887101b8177bc000b407a8d8000615997c038a08025cf0cb4f8801c33a500000c0801d350b3cb8800e080215f022dfc80ee08082f10020708060080179b00dd10803808008cb21604080600803dab00230080f0500aa0000a08c59bf00003c804e08053ab005d9080140d07d8000439dbc0000c063a080042080badd00369c80b607dc78008e080016108002ab0114fd0396c4eed00012080165500e22c8032b952f8001c08023510021f0802c080122b0752c88016048354001456479c009a18ec700248086a2eb00004080f00804963002420810c0800a3d03ec88818008009052ce428801452e2e00010b5248000509afba0003a62badc0002080204d0372f88094080010d0695408048080016f022a108050080028d00efb080b82c9820004a0826ccf00011c80880804e2b00098480aa08018ad01ffd8818607b61c0042,
  0x80658d01920c803008000fb178c5c800252c7d801360d84ec004e061da0000e0234bc00900800ef900db14802e08005ab5c8ea8804402d08000dc08004930c8a4880320c853110000048052080025135d9c080148afbc800ba8d019405ca08019b11156d0801008002935c61f08216080f67f0007148024080276d00360c80020b196800ae159704002208010690445c8803c0800dc70c1c208018294b7000740802a4f002db880180801afb000bf88006168644005203adb8000c08002f5010110806008128390002108066044994000e853d7800420d258c000a0804307000870802a082738b00015c808c2b5b2c00163a91580068052f18002e03b274005608002f900c2608036b8bac4001c02445c0078083057d0007ec8038086c62300019c806408008690db1bc8032080038b1201f080b4080277f004228807c087128d00009080080800bfb002a808040,
  0x6a358001e0bbeec02c4080456102c09c801c0806c97013824802a080050b11c53880140800b6500d250808a0843440004080044930bafc802a0804135055ce0804208126590044348122c70718000a0321540018080cd15004f2c80244bf7bc00c0080ae2300054c802442e6c400380fd24c004c3f1bb4001e0802ce3000780806208507a700010c805208043ed003a98801e080f8b7004d94801811886c00182e73ac001831a28c002a0801fbb0b9f8880740800095327170804e08004bd13551481b008825c0418081751300039c8054080085f022b84801401c8bc001608073f301c4288038080021d1c1768801217a04c002408040b700449c80600801297034b5c83523423a8006c0800d8b002070801a0800eb901eafc80040800097158db4804206b610001e4f245c0044080037300dbbc80102f496c00241443cc001e0d2af800320801c8d028c54801c,
  0x5818400180fd15400aca78e24000e089aaff0000e08136063f54011c47083c049c4da09c00203d0c0c000408032290006b48080080121d000fd480120815907000398801e048c74003a0800517aa8668801808a18a90000188008085db0f00002880ae08004b10101fc80040801afb07886480200800e87005b0480180800c6d055acc80060801115055d48800a13c734006608080210144788024920be000d415b64800820d2bf400da05d680011e064be400c24c214000400828c790002408110081cf8d0008e08204088a18013603be5c0050084db6f00008c800c080307105c0cc80660c63f8005e08006490039cc803c080b4b500015c802c06e9bc003a269418003608013d904134c803205fab800465d84e400440835c8d0005ec800a634f50000c02b0f8001a080067907abfc80ee9d07b8004205976c045e,
  0x8001b1052698800ca4dff0008cd19ed800a010005950027a8817a0800a9f03305480ae0801d63007488801e0a4eb2100000c830c0803e8700063c807208003b9007590807422e218020e0801ea1000834806808000bf0227b4801c5258f400320800511039ce0801e0beb565000004800a0801807006ed080140262e8011a4e4504000a0857f1f0000608158048f5000720803d1900f9ac804c0801d87000804801a0835b2500008080780803aa9002b10805808003ad0b0b20810a0800ceb0024dc83d6080008308001194219e10008763af0000a5d996c0020140f8c00222697780008146ff8002e0800209035574800603270000c816d95000305f6390000c0800af10018b8806c080044501276080100800aed0018008048080014b05415081680800fb5008520804a30f1ac005e08013c30a4c70806610fd4c000235c480005879e0f0004e080025725c974801e044838001a,
  0x80013300d9b080e40801475002bc8815c08082810002d081c201bd140504afce6c00320801a3512b0e0803024fec0001e080c941002fa480c6097a27b000028800a080009521ad04803208002e321bb00801808078a1000ad0804e080289f002824800a16b720001e08012c100b364800808000f102b96c8018d92af4003c076cf4004203dec8001802cf48007208002332c6234801ed41a1800280287b800180801cf9000a3880203eb808005a0a7cfc008208029050127208128d30bd0000c08017c901dba8801008001fd297b58804a73ef2c000c08424f30000c48202050bf80254080016f08450081d40806a37001238811e08000bf080033707a6dd001a23cac8002831c308001a0800d4f70ad1480040808ec700303c800e08002835700408046049314000e0801ad705235880840838ab500025080245b9d48001c08007bb011cd0800c2fb5480044029b700034,
  0x5b02c000c0800eb9008e5c80241b3e64001a024ad000060572ec003a0d305000b40812cd9001b78819e5de0c4005008008dd00f2cc800c0805c050101ec80100804f9102a6fc800c51af8c004e0800049080020b46e601011684520400043e8f74009e0853f090003708040080878f004b308032080bcd100013c804e01a710000a050094003e08016af00688080fa042b640080081cd93000e6c804608014bd1e150081040a7073d00000882da92b3a4002a06fe70001405f37800ae048a8400a208062ff00660881f8556708005a08025190030dc804e0800049080006d29a989001608009ef2087dc800608000e9c75510803e2c3fb400ca0800bb7001b6080560469c4000c0803307003efc804208001cf0138e8804608190cf00159c801e22f5f0000c080259d002148801e134f34000208011fb019df880e408055b100ded0803408182b700031880de080042daafb8c801e,
  0x80eb850001d48050082ebdd000134800673be480028179868001408007d326f9b0806c0b37cfd0000088060081672f0003888034050cd00062bc0144004608000a308000e3015fc100d20803c5300510c8002265a4800d67eee4400a8080ad05000b34800c1bb694001808411350000548002019ff0002a031064010e288ee001f2569adc005422cfc400580800be100168c82000806571000a84800608227990005c883c00801b3b00188880821354d4004e0800da3001758801e08029c30007ec80660800e8f002c1080020805c1d000c64800a0808c5d0005e8806201f2340064080e8a900092480120800ce5111d9880540800161021d808030080033b0104a0800808010c90029f080162f95a400309f1f74002408006fb015ad4803672bdf0002c080007f027868804608002510762fc80600803a31002d54805a080269b0090188054080c42d005f10806c08000612442a880202ed648003a,
  0x4e844400060802c5907b2a8802e07d7840026557ce0001c081be17000ca880140830b3f000500800c080380b004208808a08238c100008c805869f8dc005c0807b7700c3dc80a8080ed95004d14803c0802987004f5480187105c4012c08372d100005c800a030858000608011050018e4800608034af0072f0800608021590b4b0480d208012470d584080360315b4016e0800551017ef8805a0800305056bbc836871723c000adbde60001e0809c67000f848080080031302a6ac81c61dc68800860800761c8392c816820fbcc007e080138112e84080060bdfec00580822f3700036c80141521f4000408001510907ec802a08004c1032e80804a112cdc002e0801e4d11feb08068080095f3ab8c080420ccafc004e08003a90112a0800a419ab400ec040a5c0064084cc910000e480324ae0a8012c3efa1000040800167011208804e08010f3001be4815613512002d6,
  0x6c26800660800905003fd4803c41ca1c0390c321c4002e080393d018b88802408291130009308006306c54004408023ef0123c48024080349d000a6c802e080025f08008c3006109000c0801367009840803c0814b5b0003a880240800b51505080808408050c90081d8804808049970004688218232298027c3748c0005e0801ad50a7a0c8054a3f974001e5a68a0006c0800059a4a2b88018019ba80018038808001e32cf4c000e081888d0000d0801e0843903000254806004bd64000a0800d3d014580800e22684c002a08003a13b14d081840b7e880008080018505a7a8802808cb6800360800e1d25887c818608f002b00003080860829fe10000f4800a0804e19009ff0802a0801615030354800c01fc44052a2c0090023e0236dc002008001eb08005bf013bdd001208059db003170800c01e7a8000c08004cd00e140802aa81e440010039abc0032a49548002a,
  0x5abaa800420802b3305f55c82160583c800ec241970002231d8a4001a0891680036594734000c112e7c00a0080f1b700027c80ea080881900030080026d1cbc00225fa4f8000e026e4c000c08007ed0188e4808408002e3648d0c80ac0802ce1008cc48500022ae4002e2c64d800080bd878000c08016db0492a0805408017cb04974880400865cf90000d880060822a1d000cfc808008039b3000d94803a80284800a40801241195a9080ee01ad0c024608173b1002b3880540353a0000edb5bc4001e0801f4b003c38803a0487ec00200805cf9001534806002a9ec000a5585400002080016700a7e4800c0803f37021a5480520800abd78d800803c6ce778006e09af3c047a080099b12842880900807b350002d8800436b250001808000b3162360807a08069e5003c748010021714000e01bcd000362a679c0096,
  0x8008f901f194803c080817f000a14802608007d30027588010886908005408000351b2070800209038610000148052080d9810039188006042d14005a08002b300f0a880241760a0003808016d9021110804e08317ab0001dc801008185270003b480080800e1d014df480164020780072080e34d003c84803c08009d90031a4801ed0d3a0003c080949f00472880540800fa7000e40806211092c007c069c24007e9276d8017c4d0d5001e01d4c50002254ec040024b2acdc0068084a2ff0001648004054f540018080358d0477b4803c08004272bcca480120800f4d2fb7a082e208027370005ac82e80801b7f000aec801e0800277016b3080061a862c0006080142f001758806008006171b9c488026080c6b9000824801e6862f0001083619000428a258c0002080024b0774288006080029500f77c805a08011f505e748804008e2a8002008037ab0149f880180383180040,
  0x66cb28000808130af0023688048080039700fa788018cebb28000a0803e290133a4800e080260b007c58800c1cfd9000ea0bed6c004602db10001208019ab0e324480320803c5300e5a880600a4f4c700000880ac38a09001b80805d6700d8e080220802d8900087c80687009ac01ba0800e570025f881164d65c4013008002091a397c801a080202d0044a880d801b8a8007e0800b15025d8c80b810000499ed9cc80b00801a350037dc801608033ad02e05080440800511324038800c36a5d00024084ad1f000368800a08000590302c4800608006073f7f9880123037440096080166903e5c8800608f96400062a1c8000b45dbce8005608125650006a4802238000037cfb98c014111500006c08001d308003df0140a907fe6f668c016e08001cd08003a900e411004208030d700788c807c08041b701572c8006085734f000168802c874cd000103b529000300800869009870800208059ed009ac48028,
  0x80164f00149c8010b4042c0042080010f080f70801444879806cc067b100012080927500d42c806a289098003876ae580034080d8e9003f0080bc54e278000a15363c002043fb4c002e0452e8001415c29000405e005000066ed75c003c3b86ec0032185a9800100804483007638801a0800b57015c5c8030081cbcd00016481f80ee5bc0060084a11d0000bc809608030b9003448807208154f10005d4800a080b5bb002640800608010790080c480ae50d618001208006550049d4800208013df001010801c08000830a8f48801808003130067c880121d8824005621921800100821e750008588026082c0390001848094082be070000b484a0080017f0a867c8028031ee40036080035b07b6a8807e7f302c003c022ee4005a08017e9005f40802408048e50048a880a2080486b02bcd480121484d000fe0801639000f0480460430980150,
  0x824b1b0008d082180807703008b60800c12aca800060800ad91d986c802408025f903dc7c803a08004bd8e95008026080751f00a42480ee0800f470a4d18800e0817693001fb480a60800d692a3db08020c3fcd0000a0802e6f0004ec80c008009e348cd8c801e08044fb000420815015a5c00108250e30033e0801df518871c805a0801db7059180800c080085302acc880280810e07000648804a080035b07ae6480660f494800580800a7f148fc8807401e16000a00712e0003c15a9f80038080221b02feb8809050e79801200e253801362a897c000213a48800880807beb002b98803608005f3003504807208003cb08004690059590002080008b080009d5274d5005208018eb148da080780803ab70005d0800c0edc1800f801aeb8003a054e3400e4080aabf001d648032080619d003d7880ae08099cb0002b4802e0605d000aa08035ef0024448016080010105c2b080780596a001105dbb400006,
  0x816f9300012c803608051cb00e7a88050080016f0cc2a8800a09a3d5f00000c81320493e000620837f070001b4801e222da0004208035bf02985482f808034ff00075c81f809e6ec900000c8084304a94000c0d040400560a52900006133084001807174c005e0804e53001638805608004c18d09ec802208017d501c7b880920c25cfb000004804c39d254008012ef5400060800b3f003bc080540348b8003c06d8a000960801ae3015e44802a0802bfd029960810008002c508003c700df21001414e53800820827fe3000474805053409401b6082869700024881c60f8f940152081843f000c58801c08000c105da808054505968008c0884c43000040809414e8a8002a2a090c005608005cb016fb8801009649801d0035d88033a080cb65004cd4801a0801a511bdff0800c02318800520800cc700f8c4804e080726701b01881aa01b9b4005608088430008188064,
  0x686f64049e080010d55ecc0807802b3500042080bc5d006bf4800608011d10114c0806c08003f1014b988056151ccc0022b40a380050038558000a2b2ffc00620803401039580807208001f702b6e4802401b2ec0070080110b0098c481400800d1f005584800a0804c9900dfe0801454d08800c642f16c000c192dac003a4b3660005a05d62400080800fd902398480660800a750041f0800c08051170242d88012080378d00053c80360823603000328804008c3e23000018803c03f0f002dc0c83e8038c05dce0000a19ccd400d4076a5c00180823789000e2c80220800377162810801e090ec4001a080032900fe0080360caa35b0000048066199858000c0c4430001c029dd800c6087b7a300011480b008001c100d67c80460800463cdfb00801e02d5940080031acc002408849b90000448004080c6eb0002ac807a0ff380002e,
  0x328bc8002808001cf1548d88002239f14001c08003d702085c8026081032b001360801208220310014848088080146b03a98c80320b0ee800060800959010c0c8036250e7000428fd16c00041b4ca40086076358000a088360f0000fc80600424a4000e02e2880022080152533e394800208146f50019408022a0131c005408006fb0d4fac804404f2f40016080094f19fce08002081544f00013c8024080051b008944805211b3b00080080353300a870805ec1d064028a0807e9d0005208078366d30007e080024b0256fc803c085a62900008c801e08009710049c0807208001c919bab4810c02c3ac00060804159002688801408f3b170000108048161200001808004e1014950802808011631c0380802c048cb8002a2889bc00041a9f3400b4c09564000e5e9a1800180aef5800302e2bd800b40801d1b0007d080ee08006fd21be4480fc,
  0x1830cc00f20801d9f007a30800c080079f01f53883ea08062fb0021dc836410844400140800f590201a480280816e4000264f900002408009253782c8802a087418900007480ee132108004439b000002208938bd00006c809c08079cf000cb4802a0800ae50068108014080cbb9008b88800413860000689b4710003408004cf003f48807808174eb001ba880a4cc63d000601940b0000ac9cda40014415d5c001207bbf0000a0e7c540018119184001e12807004f808013571e3300825e083f0b900030c8062080276d02ea8080600800f7f20b040803a34f68c0066083d633000180809203361c003627dbd000ba08007e101000480180803feb01af4480125ef8e8000608024df010934801611715000500803a670029908034080124700349880840800b47161fa08026080035bb840e480824b72f0000c03d7b80044080067928fb10803c,
  0x8021350f0c3c806008019450d668c803605e770000e2740dc006a080040f0072008012a3a66400485f8af4000e08007eb0042b0806690194c004e62af680082080065309edfc804a30cc500084954ad80012080044f005f44803a7d9f100044097be8004808020c5000ed8801201ad1c0016080026500c19880306437e8003c080b70500021080680f808000420aff9c000c0801da700715c803012818c00040800cb577ec2c835cb0ddac02146fcb7c0366030f90002c08001e701a13880240803307008e708012082efaf000284808808010a5000fe480140804b6500065c8054746654006c08008bd0c664c803008ccfbb000044805a08005bf09be408046080493d027d5c801808007eb016ac4803c09fcfc00060801c99017d00805008001b7023720801e080036d008864802208004e10182a080440d32e8009a08016d3000e04804e080044900abd880ba,
  0x7c5e3800100802fab004ea8800e60c53c0016080006706c2a080540800e21006fd8804a08019b50036448024c274c4006cad84bc00a614a828004808007130057a880e00834f55000448801c082ebe30006f080321dc7c400466bcf40008008004191b7c40840008666910000c083ec0808dcb0013e88022080016708001bb01c19500120800b5d02490080260800c838f002c805e120498000203011c001c04980c0050080763d000d048010080064102748c807e0800089097800804e08003f5032b5c8008080188525d4ec801808018f501a09c802e0806d3f0117d880b40800239022ce0801e084c1bf00003c8086086539300006880120800d0101e9d4802a5e96a00010043f8002780800443003dd0800646d684000408019ed002d6c800808085db002c24808408000bf08001c9018e550012089e400036b5e68c00360800d1f31061887a228a9f4003c08001f30667a48002100006729ccd8802e2d3cb40018,
  0x800ddb003df08160958b90010e080048102724c80a4599dd4002813676402520823f93000138801a0317fc001e079058004608141a300144c80320a1f349000008800608005271a621c802e080029500c990806e105554004e08048ef028da8801e02afdc003c08023ad01208c8054045e2c00520810bbb000948811c080531d000c20800c08000c10b8cb8800a6bc31c004803defc00741c600c013208008c302a4488024080048145ffb080300800427040cf0801691b5f4002a08117910005d0802a08001a51ee214801a081c26500048880185f1848006a0803109027e34802c08012370b572c812a1f0c3801d608058a901f0e4844a06b78800122d7924000a080014b0978c08014080040900666880041abc50000c0b2f3800368b16dc00c8083391d0000ec80780267f402220810dff002bb880d608ce8c001e1742a0004a08001a56116bc8042,
  0x800061080006b03c6450006080762d0055588028081e38b001a88806e0807c73002c14821abed1a80060041ce80006080077900e3f480269b6a5000300b59f0003c0800853176998800a147c24001208008050048c080660fc3b4000e08050a100107880b40802d9d02c9b080d008016e5000c90806e08127b70000c4801c08046df001554801408039230041b4802841d87c06fe0803f3b00ba6880540803a2b0044e080120692b400665f85d000300811cc50006d0810608004fd003894801e0900180012080316d05697c802a080460103aef0800808003b3569480804e30c58c00d20800ce5067ac080120804fdb00034c800608037a30054d080422f998c00820294780020080b215001558807005a2e80018086208000e0d50dc004687cbd00038080bcd5001660802a08080150009ec80ee03609001820e3c14025c0802fdd012924800c8a8d9c009608000b308002e708c7310020,
  0x7ed0240030248b5400040808ad1009d14805008390d9000664800601ce2800220a7b2c001aa73600004208004550040b480c6087fe9700007080e412590800c60808b9100cfd4819e08058f101d7a084d4034388000a3be44c002c0fb9840016080727700d0e08018080083f00b610801404c8f8009a019e54000c08008a506fb7c809c0960b4001e90d2d800369a6fa400742357bc006404284c00360801e07004f8080180806c31000450810857e4c0003801f7f0001e04d27c01da080217300562080460a356eb00000c8012033450005408016092e6188801408001190793a08022080100f02a90c80540800049051c248020080075100bddc802813a28c00720800c9d03d50080600808e7500d74080d808009891b1110808a080079f9cb514835cc1ee9c03bacbbf90001008007730549308002107854005e080024b842670800e,
  0x80360507d6cc8220080009d1f85f4801e0803659003180820c2ac6380022b3ba1c006262296000280800047085890800c180000762002881a00820a950003388144035810013c05ba28003809c9c5d00000880dc1f52d0001a044bc40046026f70004808001af00eac0804402e6a800289c5b080020b006d8000c080008908003b90845f10012172cb4002a0801ec50024c8805e0878077000054805a080bfdd0004f8804a61040c020a046a8000100aafa00036080195b001404800e2d0e7800180ff9e80034101040021c0831e170000a881fa0d91fc01ba080011508002870201610096317cf40114080009705b4ac8132a06a28003883de9800300808233004f48804267df740028da6cc400261c00d800120800f5356ac5c805a2469e000280804bdf042450800c08011ab003168804e961a7c007802c04c0050,
  0x282c300014080115902e508802408006cd006a0084142ac7280028041f5800742e7f60001224121c00161becd000f0080006722449080624016740058080004f642b348096080001f09c9f081d629048c00660801367001028813e080d46900094c80520805957022a588044080457f00b950801825ec80001c0832def000228803c0800943001dd0809c0d549800242e6830001208013ff009564803c080276b0237fc806e0ad24f100000881aa598394022208009d900cac080f60886b490000dc800437812c003c0802e9700255c80120803a1f000d50807e082a8d10002dc800e0800089177538821c0800773025460809cb6e5880084112a60001c200778005408008dd002c40808a080067f01296c801847b41c002405ea4c000c098574004e0801c73000f0080184977f0003c0806253000b888050a6c748006008003010e0498813605fc1c00c8,
  0x8011c502c7b480024391c800240801e1707db9080340801d69002dd88066212dcc00bc0805ed9001d0c800a69855000080802c41017980801803c890001c07b198002608c78b900001480de10a5d000f008004e1080061f0081d10082080050300408c80027592a8005a01b67400100809efb00021c803608b608007408008e13aed008036042f94010c0a1d3c00f20802dd30004e8801e08012310034b4804608073e7000c90808608054fd00d48480e208000d308000fb01ad0104b83b2150001608044bd0023c480380210d4000a08000b51591e08030319f8000500833e0001e08007457833ac8046368088004208047a50004d480d80802d9d017a0c81da01a550008008043370005908060082fa370000708046031dac001a034c30003a03a04400143d784c00840772240010080031300a8fc80200c81a090000048060469cc40034080dcc008a,
  0x8d3b10005408b338020a08001070558fc80121bb370007a112b8c00180c1694006a080001d08000b534f2d902b414ab500102080b82d004c548040080195100d2248078558384004408001d358060c801011e104009608003a100e898806608014e71886ac800240ca38000c080046900ae2080060800b47012bec80a28925d001c008391bd000690803608003df11daec802c0a7b4c000a02f5c8008c080139f011f6081300800fef03c900807a0ef5b401de08009f705f250802a08473e90004a4800e08002410189a080725e716400d008220c1000e4c803001b1bc003e0800e27022880815470672800200809bb100021880ee08000290800119090dbd02882224ec006e083eeab0004f0800408a498001a0800a7b034fc4805408000ad3f282480060801b410241a0800c4a2018002807e3d800440800f470540708028024f6001c29e429402780e1c9402c8,
  0x2976dc0048087f28900002c801c0853ff50001ec802406d08c005a080110b016b0080e008001eb232fc081f20803865000d0c82b209078a5000028819202c834017e57b898013201fe3c000c0803dbb00a56c80020807fb5004328809c1581a00004080a1750009788062105a24002e0800599002ad88048084c295000258800c08008e900cc308056042584000608005d1409928802808021b3006a38805408011a701dbe0801a0802a65000d3c82d024d2140004053d3c0054307524002a080467f00085880060802ba50165e4803c3cb2d400449961e4004608004ff0030f082e808330250000608008080068575cf1080760d890c001408063d9000ecc801e080279d00850080180802eeb01c490802e0800f5902cf94806e14658800100801a7d07c278807401fe5002a60800c9d01a884807e0a9478000408000bf080033d017f41000c08018e50241f8805a080059f07d06480440801b5900af84802e,
  0x41b18001c08000fb01b3c0801808041110087908042080022d00aca480066c7080003c0800d850097f8813408002cf2531608498085df00130670d10000808000f105500080160320f4000c03ccfc00b07ff9f4009604e890026a0802803001ce4807e0806ae100052080780801e6d12ebf08010080000d0800595114db1001208004bd00f174800608024670062a08012080031d048d2c800608003d7030150800608002ef769d4c8092080085d72b8c0801e0801d210117ec803c11bf8400a008003e500cf6c800c0879925000054800608515e30003a880a2679bfc006802caf402760823a830000e882ca3647cc002e3752e8010e0803db50116948216081ccc7000b1080fc08000d308001070176890032080176305981c800a0800251737d00803e08048f700370c801c08043a501566c80bc08001b70800443008b35004208005fb01b190804c080092bd1a9488018080067901747880120a56f2b00000c80080803a03003a848028da54940020,
  0x80009508001370640f1000a15bb5c002c0801459112f94803a8cd69000024990c400040dfd34003c080003512cb4c805a08011c5000f4880060548ac000608015bb20db40808c03fb38005e08870400ec0b24440138b37de4010c10c674002c0802ff90113fc80280800277180f5480060807f43011f58803c080017b0e4de0808008021c1132e2080700812bed00078080080803ae5014f30809004313000e212a404009808005118f779483d81124b400ae228d100016acbd2c003008010f100da1c80480801337000bf480363609d8003808779e7000028800433bf10003602760c0140c80d2c02a008017f30f90ec80be08001f308003550282a9007a081320500040c802e437838000c080002b0800185201fc1000203a4b4001c0930e4000219ed00003c08066f50006888048080c12b000f0881da0800eef0039d4801602cf880030080014b01d1188020,
  0x5d181400342c8fd400500800e1d01060480180ff52c00220815be1000138800801d0380040548fe8003608002a508427c803604d6d000080802b3d0119e080a008316990001e080260812e3900055480280a2ad4005008012b308660c8042080008903bd2080400801319142c2080aa29eb4c00f006113c019608000e30de78080a408011390031b880e8080b1e5000168806e0800fd900b7ac80b40800905006bbc8066677cd800308b6f280016050e4400240802f8101c9ec80a20800b7b00564081f8095e5210000308252081c43b00170480680a511c004608056890010b080240801e1700289880380a9762300000880060800b032b078c80309fb94400400808ec008a08011151d0f88802c0803b9f004cc08096080c0290001dc80e2084f8890002d0827812e2a00016a116cc0014b3afa400cc10654c0054080071304444c804c0800fef000fcc846a024ce00138,
  0x8002d7005468800c0ba680008a08085fd003adc80ac0fa08c001808002abce961c804a5128d0000c4ab5c800a20538dc00663feee8002e080158f00e04c8020089319900004480100b664c00ecb06654005808008c308157c806208001610d0a2080ae0cde8c01c6081853b0000d8828a388c9c01b0080d159003df4803a02c7f0004808005f3239c40805008003df00b8608118061710009808000ad07214080c055b640000408049ab0004988048080624b009858802a080e0270004148060027654000cbf573400a2388b1801d6080033b00509c80880ddde4000e6305e0005808037f300069080300a9c500066083bccf00030c8008081b433000764800a2fcb2000140807a5f000ef8804208000a3080023b046edd003a0800b1b4d4fc080240c112800cc08005ab0040208098276a3000c40808f99003b88851208003a905f494800a086b383000090800e,
  0x80316100fe9480d201fb60000e1530940060080163903474480ea080032b0fc7d08190287250001aab3fa4002a4726d80012067cc4001008023dd04323c801ad416b000c60247c4003424de84006637fd10047008000bf0800115021b91000a083f36700027c80566d5ef0000a08004fd2324348012081480f0004c88212019e640016080002f2d14b8804a09c731500001c8006049e9800584076e80104080265300065080d20802ec108fb84809424be2c015808021f5000f7c805805aabc003c43da9c00020801af300c80880040803a030013208014a22288002408012b900a57080ae0c7bb8f00000480be1d2f0800780728e800900801fbb065958857e1aedec0084083c8470005b480400a12ec00120800d21003720800c031db8004e0fbba4003c08067c1008ae4802608335ab0003e88016080017b08003e5013765008408043f1002bbc800e,
  0x804625019f008072080e76b000a94800608233ff00019080480805afb00e18080c42464f8000c7234e0004e0b2c2c02e8080023b0513b480620801997008e30800c083507700062880122ae6bc00640800107022d94800c0802a650051e4806210bcb000dc080045d00a938834808000e9080046301123902060841ccf00005c80220806ff7000918805c0db980002808ac231000090800e0c88cc006a08005950035408062790634003a0800191040218806e3f639400480284cc004e08005cf10450080844b32f801e608005510800557004e6500dc01e0fc00f60c4788001a0800679030ebc800c0800977d7130480241a5e2c002208229cd00063082c4a0fc0800f238878401561011b8005a0862a0d00007c804c0800a5700b4b4800c7bb6c400660812ed70002b88012092c72500000c803e05c9f80096080554f00e744805802fd24001a0825367000428809a13b0fc0060,
  0x15e874011a0800d8131bf78813e23b08c0078b14e2400500802be7003164807802dfc4002a08008a5203a2880660801ca5024974806a0800d55022908803e07a83c00840efe7c026a0848bb700028082e6632f1c00440196cc006c08005cb08005f3003525000a087ee0b0000c0800e08260f30005fc803c0caa0c00520801a3f01d8388024026ac0000ebb77c400040802dc700a734800c080c30100468c80660ecbc8001a0c5501b000004812408001cd79386c813401c604019608007eb00f4c880180807e4300031880c001d08801e20c08d403d6080004708005f30340c9003c94023000140801e7100ada8804208001df029194803408001611e9ffc805608006d99bb610800608201c000408001670848ac801a4a6828003605324c004022494c000c0801159224e74803634fab800e009255c100003880280800841003dc88002936e24000a100c500038,
  0x803ab704f1cc826a080006b139fe88676296ebc005a3f5ce8001408123cb0003a08018080ab4d0001708022da709c004e08003370370508036081756d0001d480747416d400ee0f1560001e037b0c000e05d238001c0800cf1022830801208004b1003414802004c43c0012604c78004c1f25d000060803c65018a7480080804d9500edf480a008146a5003144805c0800f07044fd4800c5096d4000a08005a7917f70830e085c6c05380b537400c00800137153cb4804408025e100f53c802802090400082f431400c0080037101d7f4808a19d2e80016155694000e080738d0003e0804e15794c000a7c2cf0007eda5be4000e082648002e0800301213bf4801809e10c004282d028002408001512205c0801a0801a0314fce4801678e5200008065db0000cd72b880078554438000c08009c72da570809a,
  0x49ba140236082ce490008208340081a4a70004e0801e0802965061e248044080a0f10001f4801e080021d018560809008396e9000080805e0646d400380804d51000de4800a084ee1d0000c08054074598001408000e503587080100801c4b00beb08024082238b000f78802c080040900cef080360800c0b15750480f615a328000412591000028ab4d400820800bc3187ab8800e059c9c001e080217d006fb080220844c8900006c809008024fb0006e4802608253f7000140801898e490031c236bf80110084896500035881d2080723b0004448282081cbfd0000f0800e453afc001e0d98f8000a0813edd0001bc80181fdf04003c0e3b7400542f23ec002009251fd00001c80065932d8006608033eb0004dc800608004a90120b0800a0801f9d030eac800c08038d7004b3c80080a402c004608008dd0072a8800c08008bf004bf08054080127d00397880904a1828007a92d04c000c,
  0x14af8803408c818800aa0800269047af4804659215800aec3b19c00060801d89043cb0800208f744000608090170002608010107f40001220b5cc005608045050161b080040805245000a6880420b1bc4002417916c00bc01b5fc001e0828af30009688006025fdc0028083f61300015c80062fec800006078ce400540805c2f0079d480960827ac3000360804e210894004202a780004a05d2540034080fd9900057c8038080055d0d52b48018080bcab0045f4801c08022ed017f7c81562c3a00023a,
]

theorem S0 : RSFrame.seg 52065404000000 52065404997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100045454000111150115410415514000441451411541010410500004515414545054514515150511414515455104145451405455111451554545555555555554555514551451555455555555555555451555515555455555555455554555455555555455555555555511555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065403991808 0x0 D0 7626 = true := by decide +kernel

theorem F : RSFrame.finOK 52065404000000 52065405000000 52065404997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100045454000111150115410415514000441451411541010410500004515414545054514515150511414515455104145451405455111451554545555555555554555514551451555455555555555555451555515555455555555455554555455555555455555555555511555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065404 * 1000000 ≤ n → n < 52065405 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065404000000 52065403991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065404 <= b) (hhi : b < 52065405) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065404 52065405 RSData.cov b hb hlo hhi
