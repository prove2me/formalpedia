-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065348
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:07.491853+00:00
-- url     : https://prove2.me/submissions/f9e14c65-87e5-42df-9b2f-b3b817dd1431

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065348. Every even n in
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
  0x80015101599080c60842b8100032480020801ab1021a40802e080007108000973cd2b5003c022f7400720801cf90019688024080033700474080026c90dc000c08077ad000dcc803c08036590038fc801002afe4000804bf4c00100800af12b830c80060557d0003056f970003c125cb8007e0b265c000626f6100054081f25f0017b88120bbcc3804349b2d200190050400020c08f34bb00005880100820c630000a880a41b3980003a084bfa300003c801208ef59900001880320801c2d193384801009a1c40032a90900005808000b35de43080320881fdf00011c803a08010931070e880120a0d94003c1ac2ec00200805e490007e4800a0b722800500802b33002ff8801e62da5400362ba6c0001e039d4c0028080150506a0d480262ee4b80084081d0110003a0800408034af0022688024c43530003208010c9009094804c08037a9001644960e,
  0x80654d018b00801c0802077004848800e0800cb50129dc800603c220003451b328000e0800eef01591c802208000890b7af8802c036080001c556d8800aa0a27e430000148028021bc401a61c24b804cc1f5540003cb48c280050080085f9a0cb8802a01f9cc006405b134001e01bc90018831d8c000d0083b6a70002a0809c08021e90469f88002053f0c000a061350002a090c2cb000054801231021800480800977088b18801a08000c705fbdc801e08082df011668800a03b244002c35756c002a0801a2f00699880180801af30013e880362fc84c001608026cb037ad0800e01ba7c004608000b3032778805461020000da08004c7009e0c81989a335403120cd1c8024012cf2801d4080296500313080040800ae50025c880080802ce30b7cc8802a081cf3d0007048070088b2b9000084800602839800201356e80034,
  0x7d79000060874bc000c0803b5f00173480180800dc920cf3480062b04d0000c08044db000cd8803206e704001608ae4fd000018810a6e443402620805e69009ab08110442210001e080253d00096480760807c9300061880480f5658030e251be400d6080164f004950800e0800649058e4c802a080136d0011c0807c080a7d700088880183b263800140803f37000ad0808208113590002dc800611ad20003608002a101425c815208001a50096508012026bac004808180af0004c4806c080792b01405c8004d04c6400d808027ef0118bc803e08f737500005080120874fc0016080018d01554080140800ceb0c410880160c8b5c009c080771b00036c860e9e7838001608043af00c24c804a04bbf8003a080877100033c801e0800581004a2880d25cb4f4001432f7c400b408044bf00a724803409fd14001e08022db0018308108080020b0900c080060818eb7000414801a,
  0x8018b900279081340abb68000c085b6bd000070803c080062f003968803a34a9640074080425500073c801604b2d000800800257878990800c037438000a083b3cf0001a4803038f9f400b008006f7184c0c80645fe3d4000e82f60000400806fbb00318082f0087a28b00002080dc080099bb2a538832a080438d00b81482160620b800c008008c300ddb88002080050900f19c80600574fc001608011ab003f488078080004305791880120866673000204805008016191d04dc800c0803b1100049c800c080010108002e3084a9d00481067bc000608001e700cff8800a08000ad35361c801e080051b86a498802002b5c8005a0802ff5000cc481020800b112b83b080940800acf287298823c0804ed70014f0803008030d105c41080f60b7923d000004819e1158e8011a08004ffc2eebc80a20810ba90011f080460800871003c0c804808061ff000b6481b22653f0004808006b901018080460801025010a7c800cc548dc0096,
  0x8061f100089c806453dc24000c08010a30026ac806e08002570ca468803a0800b5d044e8c82e40801433029c2c851408002c500b214804a08004cf26000080882c469000021664e400460800151023460804408244800244248b0008a0805f0901d0a48052080303b0028f88036080051b0ab6cc8014a4e72c003608009a908d038801094a8f800382af17800049c3b400084080202d086088803c03ad40003c080092503ee688096083cdf10000b48014062f5c001206a1b000280892800068ada5b000a808024f7060d608040080169701a160803ca7fc28010a09a943500001480340801105011694800c1654bc003c2967e4004211f8c801d619b2fc017e08443b7000090803c066a98004286910c00240800fd900a2b480f00c477c00440cc1fc001c080018d00d1c4802c09b854002401dc5401c2080637f001568816c,
  0x3bf460006e415e1c022e105a7800a208024cb05ca8c803a725850007e0f5f7c002a08003770bf5e0809808058ab00575080840800047354b18805e0802fcf01d7e4809008520e70001ec8066080428304788080360801d750011c4801403df24007c09a3ec002a08057a10025e0800e080008b0224cc808e069708003665358c008a0801e131a66b8800c0e0730000e080575f0023e4815610a338002208019990e217c803008003df01b144804e08023590205f8803c08010e7042db081f8060a20017c4fb698004608ba69d00009c80080800cf70013f4804e08000df080047f022ab1010808008cb1751e080ee96f174007e08003050d49e881940800655033e60802a0de0d4002e08003fd00f0f0808002941000a00802bf30785d081dc0800fef0f3d48804e08008ad01abf48012080085d0023c880040804bdf0274b080446178b80016080023903092480123dae98005629e444003c,
  0x2eeb4001e26ad68000c08002d702628080023da65c0088080a4c3001f2c801e5716b0044c080002b2a10e88118080010f0b7d68800252909400d81bce14004c0805c0f01de8c805008083ff004abc804004feb4004a080913d00bb88800a081c4b3000444801e08012790015d8801208cd09700003c808494260c001208015370062e880c00833407000138830208013f30ffa94801e0802ce10173a8803008004fd72d0a88036869ccc001e09e000005a1097fc00460800c410caec08062082eee900030480e208000953bea8880c00415c8019208004bda62aec815c080103f004ac480440806da5016c648040080ec6f00606c800216cbb0001c081605b0005888002080038b04a8f4809608045ad002d38808203f6e40092080b7d10001408030080afd50027e080ca56df2400f00800ad9016c74805c0808aa300021482d60c8588008402d500006c08005e7008998804608000ef1f49dc807e,
  0xc9abc001a080094d09727080cc130318000408016750909f0801e3c8e14007a0a6b8000fa0800269006c84804a8a9208001e08091f300c37c807e0be3c000d00800115080017503a92100200800ac10037a0804e47047401d294e66001f40802363002ae8807c087d30b0000c0800608001f708cc64800827641c0012188a8000580803173059bb08038082c0a70002e0803a08a27870000e4803208001eb0befb880348380e000aa064634007c1619ac00b608078d9000a7880be3148a4001e08007c300a050805008006f1ad0cf0800c0a0628003076df18009a2694b4014004959401960800fa10731b8800808018851082d8820a08000e9080010f07f4a502be08001c1080038b00e379000c904600001c1a5638002a5aed54004e09abd80032081cbc00461684f800060698c40002b3b6180054080042704da50801c0804b850162488012,
  0x812a2d001cb4801608000291d5380808c32c2d800580800d2d0086e880840800397003ed080864bf7cc022e863678012a050c1c0014020c9c00467f6d400078080006b08000c7192f3100080802969007c4080040823603000a688098080221b059a688154080089f0ad2208266144b54012408089b300407480480861b6d00009c806c0865f710001a4803c5eb30c0014080297500e2cc808e085b10f000288802a0804577000354801a08291550000a0804e03512c0046080026909fbb8802a17db9400620800cf727f520800c08001af0087c881e008009491e903881540805d0b0010e080627d1c14002e3cf840001e089eec0042412800000e080d46300142c801c0940dfd00000c808c08005ad0eeab4808e0804ecd001848803c08009f5c51300804218a77c004a0801dc50f7c7880180b6ea80412080009d080032901692d007808008bd01d04c80020f50200010080003d03e88080781bbfd00006,
  0x48d19c010608002f907af10820c03f8c80046080022302aa74806e11327001060a3a340122080dac900014080dc080017508419883020803a5100364c80120845e000100801795012cc08050080351d0276e0805e08002e3016cd48042080b4e3007aa080ae081e3d700159c801ec7afe80018082309f0003d880388d4b980018080e7c5000128801208001610800337063c7d0030191c2400104eb7e400aa0800313086a80804004050003b60801f0118524c80280223d4004a9652f000340800101014e988024080003b13ec0080fe0800af113f25c84d80801c2d0ac1f4801e093b0590000188038081b551001a68800a080be8b006a2c802008011c5075f34809c1a09e400220947880014080026508003ad027f51000c080060d3fbf68801c0800c950118e0807e04a18400aa08028db051650800c755378002a025a540066080429d0010888118a9225800080bde7800be080006d0a8aec8038,
  0x80975b0024288066082914d00044c803c080091d0411a48120080044900430c809ca8ed34000a0ad7d8008c080023b0ffe80807c0d0158003c232fb00074731318001c080ed55000330800c9cf6480018080481d0042d88014021280006a37bffc0006080062f3ac6e0800c64b8e800383659c80034066b7000e610000592df9ec819c05a5ac003c08003ad00c72c800c080ba7900147c805a08011c5009b588038039058006408457070002d080fc0800e7d0059288222080841100176482d2080013d0243b0800c0807d9f0009f8805a0812ed700133c8076046fc8007a080121f002f9c802a0b82d0004212be0c004e080232f000650802a0817fb300062c800a081248b000ac8800c0801e0b01821080560800bcb7b930480960833151000068806408016e5003e70801a08003b30049b48064134d2400060807ed30018d8805a08008cb00d8cc80082a12f40022080021d0138008032,
  0xa125fc021e2652b0011a01c2f400b8167f34001e0800f07001050800e0800b6f01b7ac801c0c8d84000e2061e0005e044ed4003c0800125080066501fdf500061462e0003008024b506d2c0806605ff94002694f018012a080094d0e2fa4815808001cf0a775c808a0800c07340150805a0735f400520757680032180001733127c800609ef9800340809ca30004208030564f00022a05110c0006080026500cee080840801c73001c18802e06438c017c221e84005e080119b005b088110583b88003608000e308002331337450004082d6b50000e48024027b9400baa29708007e08000c50e1a8c802c082e8410004f48060020c24001608000f101efd880a20f9cb4005a0800167034500803c02932800f608002a12f4b1c8090056afc004208001af080028307e2e900d40bb370007008cc175000030801e08002230087848074b06a1c01f2,
  0x825fc9000988803a080026b026b2c808c0622f4005e1430d000780491a000a287f45c00120810007000138801e081afdd00027c802a08ef4d3000018808a3c621c00424801b0008c08002a500b73880ae080478300ab9480960843c2d000070803a081d449001a04801208004491b4de880180200e8000808077e900d4a8801c080050900cd20801e0b271c005a066330004203f24c0054080060d002d9c81dc1b00640054080092504ddac83b808006230025bc804808000e30800125012c6d002004f87c0006096f5b300002880407e1fc8001a0800053080010f560aa5000a08018d90b757081100800c5f3f7fd0802808004cd00e820801e0800035080011b0996e5003c0806fb50026048006080004f080024b03fae100182474700368095053500002080100800029390e40802c1134b8004208019450012d481120801a0309a5c0801402849800b20864c630000cc803c08011ef000d1480260fac30001e08001fd061fe48064,
  0x800e750022b0800e0e4134001c0807e41001044802608251e7000550801c080465d001c0880d40a8070000408009d9243ca8801808000ef0ba558806008009070eaca8804a08066310011ec802a080011b1e5d7080580801a0500192080321d8b6400181c17c400840d7c74010caa9e2c0498085fd19000144807208026dd003df8826c16bdc0001608113810004a480a84e570c004211a84000020222a4000a1690680032d555fc0046080183b000ac8800c080355103ada0800648adc4006608000b308001c1017fe9008408002331d5a40801a04b274009604ade0000608001df22309c801808033c1009a94803408000c1080017f31a48500206c173c0066121630000608189a10002e4801c0c047400680859a2300005c80302b053400b2068b9800922173dc0010080177b0143348050080050b004664814a077ce003ea08005811b101c817420927c0006,
  0x3d9c44006c08199f90000e4809605efc8001a58f904003c080bcb9001ce4801e8eba3000424998dc00a8d30dbc00100c7dac0092080a4270004d8805808005111482a880ce08006070431ec8484080259f005ba480cc080042d075e34808002eaec00060801ec10757a080240800fbb003f388018a251c80018479e48001c07f08000080802a5f041990804c0800cbb0e50c880263bc89400106914c4003e79cf70003c08078a101542881060a375e300000c83364bbd0000540800209080024100b059000e339ebc000c08018ad0032bc803608463800287fb85800562984a400242b825c001c1fb8ac00f20805c0f01cc7881b001f82802d608005290071bc800408000830286bc8014cdb1dc0082080030501e2b8800632ce5c001808002c503fa4480d4080112d26f3d48010cd6eb4003c06291c00543bab7c0042,
  0x802f05001f38816418e5c001de049cec003611fb080564080004f04dbb0804208b979d000084807402509c000408001bb235d7c802495fbbc00062d052800200805107000428801c081bce30013b0800203047c002a20baf8001e5b1e1c006a08074fb000708801e12942c0026082174500086080fc08002f90e45488048518ab8004e080004927ba64808a0a793d90000088048103df80082080038f31aa9c81440803afd0119ac8014080ab9d0060ec806004d51c001201b4c0003696133c0024081342d000554806606284000b490a71800ded8a09c00060e0210000c080006d08000a703fbd9002a0806f9b00244c80280806a3d0090b4806c3b991c0068083905500019c815c0800c9101dfd481ea10e8a000f00800d5505d2408026037064003a08011f502d480801401b278002e08033f10011c4800608057d3008f70800e6621ac013c,
  0x80b9e700499c804208062e900028080f4125ec8001232c034001208004bd5a68108020082ff93000310800a080ace10088bc8014105934000a08451c7000240801e137c7c00140aa1c4001c341a0c00de40a9580092877c640034083cc2300003c809e084892f0001a080341b4158000c080083f1b64208042079d64009c6aa22c001808bed2700008481320800a9703d2f0801e024e04020469fce4047c0800617023cd481561f9e88005408007eb00d6c0801808028f7002230802e0803d9d005bec801e0801d21047c5880320808c47002e1c8012029870006a0802e190046448006080ecc9005070806008011fb00cb708044484738007e084cb79000044807c0800bb9010e6c80860801ca314c948802a0583fc005a0b3fc0001e0858f910001948022080008908000970b0641001a0801087036004800a080211304342880300801085045e8880080800761002af8801608009c700c264802a,
  0x8168c5001158800212694c000a08002cf03de60801e0811fab002a9c80301a7d2c002c0805a290084c480180cda0bb0000048024080144500b9cc803c02500c00180801e8f0013e48018048b8c001c61a094003220a4400054049058007c080033b3b8fe081822f3a4401800825ca30002b4853e080b1190001e080269a0ba400347b8f04006e08000b301c9308036089bd3700005c801e0805d79000d58804608045bb02b164800608d9f00036080decd0018b480d20800061080051103a7410018080549d00b67080c2254204001c01a52c002037c024000c0800859042cec800456082c000e080b91b0009c8805a0d5b5c002a080019922d81080240801fe7000b68810ca4da5004280801bbf1d85e082dc0800b5d00314880ae084c5cb00004480660ddcc000160804553002a54805a0377a0006c64255800360812fcd0002f4804a817f7800402089680002,
  0x5a0f403be080187f269238802a1720bc0006080b1e50002b8801a1874bc002e0803ebd05d8b880a80806e800b4a22460002c0244e800521bac2c00320f08000018040670004c0800b57073b78800e08169ff0000ac8046095fd0003608037a30013a480020545e000362c916400ba080cb990001c080a6080098f60e67c80f2080017f0e5f3080342c0898008a33906c00381180ac01000800269167904811c297dfc03180a139bb00001480760818a7b000090807a1b4a540018087f8c7000034803c08578ed000214801008002e315c69c806e115558001c0800b030b9100802a080008b08004930428c5003008036ad002ed4803808017b9002d7c803c0f189400880801813000bf48030080566b0023ac84d00802f0b08587c80160b8ed8006cd7b3b0002a080169f00bafc801a9e21a8013008000df0975d880c043c398006c509850006c,
  0x81568b0002788010086688000c725970005a08002cf0903e4804e0803b4502e260802c0ae00800100f7f980002043c9c001c8cc52c007a164e78005a0801d3f01e44c802208000ef014100810252e69c006e080d531001a208288061850028e0aac54046e7630a80048080050b016738802a5e3054000a080e5370007e0803e01cd0c002808005570a707c800e0800d0f125788800a0801139029e5c80020804b85002620803c39ed38004608302f90003fc800c60a1c40030081cc030005dc806c6c17dc005c0800059cc5ccc80040800301004f2c8024080058189e02c804e65c028000c08005f300de3080360800cb301365c8018080074b072414805488fcec00060800a67055d40801e0811ecd00339c800e0800f4d0462c8800c0800edb68bd308072052664000cae077c00d05d91a4009c0809ded0033fc8042029a1801524c50d402e8,
  0x22f0400180805d5b0259dc80100847c450001bc803e08073c1000410805e201a8c008a080080519cec08008080026b550cd0823e080023b034254818002e05c0500082d2c3000124806a01bde0007408250db000488800c30c3a000601320200010080002b1cd580803815bad00054080b9830013e88004a04d60005c08020ff000de88028083d3d5000168805a0ec784001e080118d042f18808c01b67000283ed000002a080010f6f3b4c8026084ee1d0000a08016083dfc00ce03f4780010080017b015fa88030080006b096b58803e18e65400be030c6000c80713b0068e0578f4002408014bd0015e480180806a2b0040448038080043f00a0548018106a8c0076080041b01a8b081020802635006dbc805408cc6f700002481023cbf40000804fd50002a69de44005a080737f0002a88018081212100099880722adc64001e14bc880018,
  0x80c51b0094c080a808003b300d190846e0800bcb009974805a0800e1d4b512080340800611013e7880120800e270188dc805a080232f0914a0815c2b153800320802f81000bcc80960c8398001c08015d7020a60802a65124c000208042b500069880520a6bfc0018080019108002870767c500ba080042500930080121dbaf4004e0bc340003c080076d01dcb8800c0800ddb030a50805610f12c000a08001fd18b670807e2c142c000e080a11b00ed88803c1075a0001e08001d300fa7c80b81f725c00380cb88403e206be800042081205b000c84800209668d70000288052080327b00627c814a0809841004a40809ece075c02280809ac70001b4806609dc18000408001b12d0ba0807208172030002c480d2084df770002b8804822bc18005608000d327d7ec800a0801d95000bb8806601a31c0014ab6574004c080009708001a301b27d001a08041b70211588004086519d0000c08006252444002c,
  0x25179400068fd4480018b8ab18002a01f21c00242c5664017a08029ed0006c880520801b7f001b6c8066080026520b6f880b40808fc9000540801e0a074c00260800cbb249f28809408004ff037bf080c208c824001eabe59000a080c3100104080063d047668815008a879900005881740802eeb00118082801b6480001808184a9000db080240800a3d08db588048082a985000108801e0803b11000b94800c08028d5000e34801804638c001a2c5640005a0204dc00780804e9102c0bc802e08000b5949440806e081281500026c806408001bb9e91fc806c13baec014467194c00e408d93c000808104cb000d9c8024080042700617c80f0080e93b000394802e08650530001e0802a0667d4001403e6bc00becc6a68007a0815a690010fc80cc0e1acc000c27301c003a7050f0001a080ded10042dc801008021af103524811008005d1819cbc804e,
  0x6dbb28001e088f857000024801a0801d63004568800a04ed8c0014c9e9140066080067f0b509080160800b8d002d248062080023b028820854a0ab94e700000c81d608124070000e0807205ea54006a08001c1009af8802401f4a000debace4c002a1c4610004408004ff7af6c880600825ec50000e880040e1fc0006c080047f019ed8806e0804031000d84808e0443d0001a080011902f204801656cf700032652c64001e0800c770f37f0801201a2b40006045bc0000408074e1004248804a14759c00f6068ea800ca69648c0002080179b01016080160cb36400608a366c000c08a744007eac7fa0030830a3d004d254b13c0006036ea00026b4fecc0052d641300006080009512599480621119e0009a082de6b00060c805610040eb000ac0802e319404002408006f702bdf4801e42bb20003e,
  0x8008290041648012080103d1ce498802a080033b005a3c803029ba4c004208052c700b460803264e51400640806695004ee480ae0800287080039700a54900420800151012edc801811fafc003e080151f003818807c08004a3022350809e0803b4500284c80303cc65c00642c9a0c001e08008c30854d0801e08009fd00d32c80321cac50001208036af01150c80b4022d5c00280802c2301626c803219f850001608005cf02d83480120802267000ae0800c0800af101a748803603c63c0024080bc77002814812236be10003c89a69801da10fa84031008020b101c64480a20821e2f0007808080daa0800004080016708001b700de190024080321d002730801a080184d09f0dc80ea30e4580022080036d077cdc808a0800fe9037d708008080003b0800061058dc1003428075802067ee86c00225358d8003e1041740046c8c700001208021130c39e48116081ec9b000230800a08013eb013344802a,
  0x8036cd035bd4801a05f5100046022a7c003272d2800036080be21006404813c0fce6400c608000e5080011546f591015c0806901000528802a08009231ab1f4801a412250003c880b28006009f1a800ea41753c01ae0802b4b07fbd88066080592100120c80500543bc000a08cf28009e021e1400340b7b4c00320803ec5001ea08034ca3ba800020800fe9002c3c816c0800e0969defc806008001d301641c805603ead002160800f0700182c806c080801d00316c8042080d2590074f8817408008f9586c408102080025108004070061cd0042080096b11dc38801008012b9059cb880480271f80030080022d00d188800c4655700002019e1c001c0801d7b0f4c14803c204834001216d6b8000c03db60008008002a13026e08052080020b08003b900afed003076fd04006c0bbc1400660802a73001338801204b48c003e0805a5b0003e884320a4504013c,
  0x2b50c00098082666b000610804c0806c5b015d088048025b48000826c6f800180893bb90000b8806639080c0006108fb0002a8095040082045648007a08004c700c68c800408a26910000cc8018a1e04400060800d851473c0806e1bc04400640611dc005cc82bac00400a338e100000c814a085f9c3000150838a52515c003e08231530003408010081503d0008a080500841197000380800c0800dbd003d188022252b7c000808008a503806c807e032cd800100801cf302c56880f00805f770008b88018080a511001db8801a77be94004e2525c8049008005db2053c8800e3c92ec00040825921000ccc801a08001fd85fe208012034ebc00420a577800160800d8b02e11c80080801efd000e8c805e08003555d3c00806c92740800c84d12c8000408002cf0210f0804a0820f6900091c801ed6aa4000a20e900c00b2066768023a,
  0x810f3f001b54806601cf98003059743800320800841058364811e080d0850009a8808c0953589000010806c08009e3478258802e0803a270046bc8066203730000801b2e000040383e8000608005d5003b1c8078144f6c003807dffc005e080d6550028b080500800c61002a10816c03bb9801b80801e95026af880c6397d6c00b8080a10b00069c8150b7f17401380808c390001d480c8080023954a34c800a09d624f00001880500800d69037a38802e08002ab0056dc807a0800059080014b057c39005205dfb400440b2b74000c080f2f900200c802e298a5800500803f3b021358801e02977c0142038dd8018604016400bc1366e4002e71bc98004a373394007c022e5400240802ba9011afc80543c49ec0026054740000c0804b77006008800694f76c00040ad43c00929564700024070d98010e24379c0466,
  0x80556300b318801e0806f9d00037c806401a84400aa0252a0004209253a5000034812401f5cc0200081e94d0011a480420800191008ff0800ccb5138000403c510003c185d18004a08004b1006a64801e2e532800820390fc000208010c903b9208048027550004c2f5098001e08001252d036c82c60800a49012490804804006000400817689001aa0802667661c004641b18800080eb11800400806a670022f880ae13d13c0092080474b00dac88004080357100699080601e08d0007e03170400320802543012d90802208007ed0028d4806e0800c5b0350f0824003c7d00048080649300baa080ca5fbf14005408080bd000abc80740be496b000004802443a15c00220867553000090805008033cb001370827c080023300d1d8812c085fadf000140812c080020b3e09188034080006508004eb04fe0100243b34d80038080860f0014488058049ab80042,
  0x80152b0037cc813e036a600186080016f01de84814420c4c4004e2dd970000a0801b250018fc80120801c550d0cc88054080521b02595080180800aab20d8a0815e60c044002e08003e512361880060a0d34001e025080001e46cb0c0014238444003a0803afd008e688056080b735000254803a93c5b8001a0800517a37bc480340809cf1001af4833c080023b04fb6c80c875672402bc080035f007c44810a1d039800243425b000a00804cf3000a50819e523ca40062080a7570008b08012080083319c33c805e080094f2d6930803c041388001a264544003a15a2f0004a10e2fc002a080aac5001358802408034bb001ea0801e08035410233fc80460282a80020347788011e4ec324000608005bf1999b0801a0f0d34023e080118d02376080500cfa0001de08000c518caec803cbe9a9400260fa780013003d9e00134,
  0x801f4b01e82080300802629000680801018000170ad6a080140e7a2800360800dcd003bcc82ee0ddb90001008006fd08e29080060800599006c0c81040800eef06278c8022100007f1a2338800826b05802f4298580003608276010004e48030080070901787c80464a72e8001e1f2cb4007a080cd3f00045880820803ec501fbfc807a443300000a080116f005bd48056080202d08a5c080043291a800260c217c005208094b501021880ba24570c02820800649021e10806608024df00113481322ec0200008d6c790005e080f86f002fac802602db18007008001d33b34a8802608006d9b019f48418080016106c66c802008002b3005e9c80481fb244002408017e9000f4c801608002812174888026080006d15a0e480041682f400081cda04001e1f6c88000414f4c00072080187d052254802404a6c4004402389c000c400bc4000a309ae00062,
  0x86f56f00008880060adc8c003a081ed3f0001f880ec0813f55000160807608543bb00009c80440805b79000d0c801608310670000c0803208acd750000a480060802e0700701080780291a0008408004691979188094080065506c510800c080021d00caf8802008024cd0c503880c00800e5d0a9b688010047a180084084981700003081520801a7d0013c4824c0bf0bc009c054b44030c0804f7b00458c800a0c237000420a5fb400180269ac00da080c82900092881f008991c3000048800228fab4005206dda0008c06122800240800097631840801805f810002808000bf08001c104bcc10030093c60001808006a39de4b0801e030324001a6d09c0026403bcf800100dd9b8009008015f70191e8804e0eec8c00a808009771cc86c801e01e6f0000608053db012c24804e08005b300352880c0095fb802763bc09400241663a4005a08000651024808050,
  0x97e038008e08002230111fc801e080a3090010e0806e1a4a64002201b240000613d454005a08001d372e7008018080013d00ddd0801a0796e4001208002dd024a58802a0800c1100d084806ccc3e44001e0809f3b009a7080640800943007128800c08000c50296d0804828d3a0004e081fa870004748026080111505d7a881b00801ddb00f208808a0f30c4039008008150045c480222542e00030080958f0001808012097c5c001203ca38002a08002835c7dbc805c08058f10031dc801c94fb24004e2cf478003e08064c101318c80d26daf3800cc08067bd00022080600da3e001260812e77000d94813608ae88003008000d309f468805a081090300080480420806f7d000270805011c950000a08003b900f4148048080034702ccf4817a08beea30000a88056b4500c01da1c9028034c328920006ca1dee8000c3430b000560675dc0006,
  0x8004eb0115ec802012b94400460fd6680078083a71b00004881b8080e893002ae881f202b774001008001511aba64803c08001fd02c55c8050100001357d1b4804c0b8dc4003608012b5002cb88024080203300c180802408000950390a880a8080022d08003cb00bfe9007a0800e71003b74807803e56c0030b1800c002e0801837006a08807489b5200216080132d0016f481da08000890fd5808040347400000608130690000e48048080003b080005967bbdd0036082518001208009250e3dcc806c0e2a7c004a080098f00afa8800a0b78ac00722ed2b000360803d750014c480120804bad035520804808010a3001d70800c0800a85815c5880142698d00054881368001649005c0054080154300e9f481e00802419005214829008029ed006cac805809e6edb00000c801808165b90029c4801a080038f026720802a08082df00977c802808006df0c123c800c0bbd3400060b60e8000e0801c4f0107548042,
  0x254740282c478d00078085977d000080807208731050000448004080109101bb1c804408007b5005294800a14b248001208112e500024c80d808001df1a9cf480740803c5301fff4801e080017f0800463016d01007c080022300cdf88054081cabd000120801e0838de9000234801a994930000a080af7500015c8006080137b022470800c0806efb0006d8800810d998003408029e9000fc0801e0d8eac011608016f9217bb88052036c9c0410080002b08001af10946d02b2085511b0000b080300804789001f908036020b6c000a081bbd7000090803025e39000140802a9d0d214880100800b8903dc3880060801f0d0356948030080139306873c802478eea400681452f4001608010730033a8804e133d1c00c80cd1415000004807805cfb4003a0800f5304e7c880120800059080020b04737d003e09fcb80034084469f00006081280f8950002a08009a30019b4801c7d38d4019290ff600014080368f06a5688052,
  0x80d0ab004298804e08007e101a48c801e08005c90e6aa0800a08007c300d23c83a4041ad4008a72bc300078080146f02968080280825e43000a50802a080ceed0017dc807e0804de1000ae0801889aa50002408002cf08005a7008bc9002a0803143003cb4806c1723ec028e080775d0004e0803c398688002601d1140054080017b0533e4804c080139d22fe84800208011f519ea78802a3d76cc003c08d331300004c801c01df94003e083f71b0000b88024440e30007208199030002b48126080092b7359e0807008000c73762c0805a080089b14fd84800208d6f67000038823a08001df02ae6c80480e54a400040b076c00ea0800a7f0020b88002499a24004209db20008e030bac001e2de77800125ef95c005008014d5003a8480220a644003566e3b64017e08024a10d5a9880c608166c100018c801e080006b02d5d0801e0807dad00bfc4807a08355210000a080a80800cb950ea9080ae,
  0x81514f001f88811e0d90a4000c77cf7c004841529c003c08983b100009c80382e872400220801475002478800c02f43000144f1af80210080876b0029d882ce08001151c571480080825ef10000f480040802c090ab03c80620864b41000230803008000ad08000d30498510006080238f003904806a4a385001e80ada8000788a10f000240800509201b4881da084f83b00003480220801da70cedf0806608df9c0006080470500ac08800808012b3018ec88052080b45b0008ac800c080a5fb0028bc805a0800d0f00cbb880d2198504000c08002b301f0748080080c23f0004fc80b4080079d21b78c8028071cac003c23b9bc013208003d104c0088038747e68002e0800a130fd41c808608033f10004708414080ef630012f880227c26b4003208017e900e500802e0829dfd0000e4803c897a5c00541d1f540092080064d004ea0800408015050874c88014086c2b30000b0803a08006d3101b5c8002,
  0x800bb900205080163d9434008604f01800a001b8e8005415e79000320801ad5023a7c800a080010103aab8820408032ed003330807e0800eb104bdbc857806fecc002ea33068005c0800fbb006250801e081b4150001dc80641e94a400c608004eb037aa0801e20bd040012083f1750000c0802c080615701c7d8800c0a5d665000010804205404c00120240280010669648000e08001f30d2e848006080006d03b5a08024085b88005aa0ec7c001e09f628008208007db00632481e03eea0400140800c5b292a5c805408003b300bbb4802801ddcc00500801253019ff48018080ea43000124809a080e92d00024081820802da10026cc81ce080181d01ca2083040910ca50000488062717064000c08021e900584c800608114d300223080905650d00076101a6c003e080ee4f005098800c0822159000170800a5ce08c005a1292e8005a08072b301455c818e,
  0x81c3df000aec800c2d6d5c0012460818021e08003ad015c74813e0275f0006c08005150409e880be51ad4c00180801aa70026f480543e697c005c0803ba501237c81ec11158c00120805d1701dbf08070095778d00003081380902a000180790b00006b26af4002c21b47c00280882e7f000024802a080035fc591a8800e29c77c007c0de99c00660809a4f005f288012080f595004b9c8014080276d0051d4808e08220850001e080cc080009d05c4d882e2080035500435c8282348540002608021dd00d2d4804208000a3023650800a02502c000c0802acd083c34804a04a1d0000a0800a9f006c9c804a0803437000ec880481384b80078104ca800520715bc0032022a0000060a42c40024080484701be44804c16e48c004a50b580001e08241390000d4801e18c878004208005db005bcc802a0817eaf00185080a808039910158608048,
  0xd73f8000c080189d22cbd080c604aee4005a080004f0a1b1080400801e01063f908098080110b0185808292080030102f43c8272795f08000a082585900033c80325840000010367b60004e2ad6ec003e081b90d0003c8801c08000ad1a84d080240af1880020080f480184180000b08000177ee701004a0800f29008dbc80420800a1f00209880060c739c00221192f800ded1fcf4002c1ade54001008000c5032c1c8134289294002e7a7ea000c6080738d001ca480080803a31001784802a08047c303e890803a080023b1c974c81a6105490049e08028510008b4807608001af043db8800c08000e914a810804a35fa44001019b3fc0042917328002a0802275088a948074064d4400240802ac501333c8042416770009008bfe1b00007080640b2a280072080094d0385d4802c037ef40190099c9c003e49139000600800ce50cf1708016,
  0x800335159a1480308cbfd4000e1099c0000c0800cb90c58d881140801f5100fa008028080062f2084108020080030113891081840839b59000168807856d2b8000e0802f0b00331c802802bf140072080538100187880ec88db90006a1a115c00da129e980220474eb8009c359b500084080103d09814881d01789a8016c08022e505b0b08024080033d96e1d88008083aed3000188801e2971e400422935180010022548006008c2857000078800205ab1400060800e172f7bd880060bd41c00d80db754007c081048d00060c8008a7356c01180beb240014080080f11ef6c806a2ba5c803600810b830000d880c02e7cb8009c08000a7080035b0587a1000e0800683b04814804c0801cb70440348294020bd4002c080904100182c81b64b3f40002412ea88000c18e7a0001c0c214800061c911c001e3ecfa0002c,
  0x8011a712d2d8805688a29400580358ec002a08006a1072d988018155bc80048080177b02b818806c080082300c8d0801831ffe00020080014b00c320800608b37550000148016080035b14a0d8809c0800257057e70802a0869b0b00003c804eced540001414114800404d1bb80066080007102efbc8006021840005010000350cd1e0801808125470000d08006080113921f9bc803a080004703e310807a081afc50017d4802a08007f70174688088531e2800660801ca304d724808a0ed9a800740e3570019608442a300021c8044452bc4007c278afc00842ada0400061a3b500044082cfa70003c8807e3c7f540292080268100724882f60a517c0016080159700ce708006081c37300009c80680801efd05636c803a0806415003c0080e6a4ebec00120805c0b000fd080160804eb5002bd4802c01cdd400ae042ad001440811ef3000158802403e4a00052,
  0x80460900a17080300801e3d005910800c79e4c8000caacfa0000e080d40500050c80460800373004d2880b404fa7002528f5fec06360a5600000228c3e4002e080006502dd20800c08004073b90b8801a08054c500077c80ea0810ec10008808016080008308004e104baed00140800427010c64804008081190003e48050080401b0006c4801e09f285700001080240800a9fa1bdd8801c08005f3271950808012287000188cada000102d7800005c08008e10019d8802e08002e7034974802003a00c003a08007611f2cd8801a029d44000408018ad0e24f4806e0b8be00124080006708002332abef900120809efb0015e4807a08000a70800115519641003c080013923d4a88198080028302df08844808001678bc848802c0a67b0001e0800aa91bed14813208006d9aaba50801c620c580020080028d05ba7880606077c8003a08005d5a8e664807e08010c10198a88018080364d0582a8800208002e7127244805a0802f450005008094,
  0x806c830095c4800808001750e4274802e191268008a08318eb00005480660800a632f28d8801e4693a400442551e40010080bae30069248042080cd8100027080a446ac3800223a8eac02120800f25034ea0800c0800755015118802e053e44004e0801021002190801a1845dc00420800fd300cd7880a0081e2f500007880f2081d5d50002548238025cec028a02e4f0011a8032cc008808005099acca4802a026c28006608024f7016cbc805a090416700001880560c244cf000004800c08016a91372fc800a039300004e01cfa400380800b230ba53c8018020584000a103110007a08002b32500e48136080c0650002d081d611fabc019e1d5258009608043e1046bdc81200803749006074809491a0dc00149233440004080006702d57c800e115da80060080384100a4a88010080092f1dcce8800c0801cf9074a30800c0806e750002b880540801b7f0032108090,
  0x23f14008e089793100004880600807d7700118880740800fe9006dd08064096bbb1000018809e080263502eeec8058082e7950007bc8078080463d01908c80360837000038080072718ddf0803408006df2079188012080095501638c8032083dce70000a08070063840000608030a90009fc820a080006d080009d022ce101ac0800949006d2880880be728009608002a10120cc8038080a90700044c802a7998880078580bc8000a79f9d4001e0801ebb05a048803e08003fb5bcaec801808000bf08b8ac825e080094f478ca0829a08001a5034c4c80220801c8b0007c88014096400001c08002e3010ae880020f90bc00d60a67280024dc2450000808002651876c0803a0209f4000c03342c0038080046300da9c84380802add00c07c802a080025faca80080c0089072b0000808034080062f6ffc7880620802f0900414480161c9b780018019f08000e0f434c00880800c259aea74800e080729b0018d08076,
  0x800a490f05e48084908e1c002e08020b900fb40800c08044230004c8806c0800761006270812608ba34004a08000c50592f080060800565002d7c80101157c400a8080025108002cf023185005ab83ec00006080ce2100015c8024a2885c002c94004c00240803d0d012d5481fe02bed0058e08108950018d48028080173301788c802408016f71e44c480420800455aa2de88012081680d00219c805a080169f036fc080306d2ae000320802ba300076c800408007c9003ef4807208031b1009f308048080002b080003b06ae0100082ebd3000460845d01000054802a05aa50008c3ab99800d016ee88006e080087100991c803c23a11c00040314f4000208018e520fba8803603f77c000a0800905819df88138080743f0011588044091b80001608008db005334801208003710e66d0801a08014d52db06c808202a4c803e60802acd00199480062df76001e0037de0024008005991800208006,
  0xe4d6c01242b8abc00a808000ad08fc7c80503c001c0850085b22b00003c802608050710127108024082063b0001888004080013717d4e0801a92062c0042ccd3280016080124700390c800c080038f080070900462d003808d2d33000014801808004fd213094801205d860000a286cbc000c0802ce109336c801208053b9001ad0802609171f10000148022119700001808001331a70908060068c70008a08001a305844c80b00ee03c005a0308980034c89880003c080026b0f27d880140800f5314c9e08198080013917837081b00801ce1040d3085b80e9c6000040800b1b4fd4488006080943f0011ac80081111dc000a0842abb0003788012080007f080015d5d995500540816e5b00024c800608015052b101080200822577000590805804f920006603c68400b407ed5c000810001754610548064080017b026034802a89b680001206147c000c08001e70a7874803e0809841003a788012,
  0x39ef7c003e0800cb5005ed0800a08008c31f63ec80740800cb30084dc82140222cc02c608000e345cf40816c40dc2800121acd3c001a0bd310006601acfc00a24000002c32f3ec060c9f1c000160800f4d00ce7c80260803173083f9880180802a5501a168804c080002967500081620800a8b05d42c800c080040f004c8c804e08013910035b88044053c000030027aa00160afc260002a08024cb0034148098023b940088080434f051c0c811a0800d5500af388512246f44004608004b1032e38801826488800144eb950004e080121d1e3f04803c0800f070561f4802a08026f5013c78801e796e8c00220800b99177468800e08008ad004f04801e0808ba9000f10808a38179c0052080044301e82880440250d000b87682a0001e01f29c003008004492849dc804e080065b0c1818801802f898009608004cf00aa04800803dabc006ac09948004a,
  0x8036ad0224488334080006708000b3583591002a0800bfb00e21480560806cfd00f790813008027e3000750827c68e00800a4086b2310000708034080078b001e48800608016330e0e5c8012976ae800320802975005ca4805a0802851076a808006080259d004cc4805a092ad8f0000408042080033700f35c80c01221ec002e08001070e9220804a0801a4d00f1b480960801feb05702080ca081546f00011481140d9fbc0072a68000005608003cb017e9481fc0824629000a44802ad6f218003e08055f3005554802a080057703a0788060059c180022080018d0ee38c801427a994001c15e0f400d410c744005a0863b1b0000b880ba16248401bc080009708000fb097b8d022e220c10005a09c05c004208159b3001f58800a74637c001808066eb002574803c0815dff0011f480320cf5d80034173df000ea3b3b1401dc3e15e400be08008e100d42880240800cc70079e08054081424b0032588006,
  0x8049e100d89c800608002950179708024080041b018858803e080060775cea4809408055970029f48036080d7db000228802c084bd3f00020080040be4e8011008018c112b018816e0801e9500b324819003b754000e080285b04c0c0802e8719140048db53f400a808006df00201c805008184f300094c807c0800fad00528c803c07809c00360800455114d08803e01adc400161494600114257a1800140a5770002408126a7001e98801e2d738400540800191102eec808415082400de080004908000530c1821012a080189b09b85c81b80805c4700ef74804e4bfc4000060807b0100028c801eb84b58001e419194002e0808d5f0010e0806808e7c0d000010800408492df000288800c08001510368d0802c080ed55001088801e080083f2695cc803a081adeb000ee8806c03921000120803637006c6c80860c2da000520801f97001074802406dfec004e0ddef8009008c088d0000188080,
  0x8051250002d0800c43fba8001a08016e11f8c5c8006d932c80094036b70006c08007c9362fb88032080077985995481ba0812c1f004020801204239c0086080095f0400d080f408047c30004c8803c080beb700039080c808010fd0091c080160817fa5000ce4802c080092b90dfb4808817370c00e00cdcdc01f208db7fd00005880100443e800c8080cc190055a88088080033b00682881620800dd501b96c802a08007f7003390801e08026810fb0f4801808014451ae0748056080019908c39880284ac38800020800407036d6480a208012c1002f0080a80800abd0036d0813c0972eb3000018815603e6ac005a080163905cc88800208005e7055724803a0800a7f0187e080c2044104001e0801069007ea081120cc86401c41fdf9c0048224e8400f6073d7801a408a6195000070801e08008cb011a7c8052080dcb500069080540800ec30022c880300801807010398803e1ea84c010201ba280286,
  0x806e1500b0b880200900717000038800a0246fc00120c33c0008cadfcc8000c022d90001610d61c004a6b55b0000a0800c0b004e548264080b5a3004b3c824603a008004208d1195000024800e01cf78002a139d5c005406256c000610c7c00004080dbc70021188038487738003671b8ac000c1a90b4002215d98000f008004c700e16081f47bf718009c08cc80006c0e54a800421e3f14005408004090322cc801013e54c002c081708f00289480102c241c008a0801279013710819a0818c8900029c81202c888c006408032f9073c44800e080807700ccf8801c0d2fc00080080011b08001510c3dc1000408019a306e83880324380ec00d00632c40212091f993000010801608022b700c6248036080044500a518801a4dc1ec01c63cd7b8012e345fbc010808000b5080012537615d00f60805a4d0012208028,
  0x8059bd0218908148080142f002d60806e8e6f1c004201d0c0005e0804a0f01e36c800c20000058b281c80082345440054080059f0059e4803a080002f0fe4c0800e23f90c00760905ebd0000188020082eebf0000e880960814d0b0001ac808a08088030003288120a5f2f8010206226c02163f87b80238080055d02e248803c080023b00cc60804e08009eb26a924807e0802e9d012d98803c08181670001b0813e080392500224480fc0218dc01640c4e64002877192400260802141013738802408059ed00f5b0803c091a98000a2e98b4007e08002d70057a8802a080a6f100041480260803e65004858800408002b3021f0080f84bbc50004808220db00008081c60825b5b000084803e2bbe4800d0081da7d00088880ec08000c70197008036156f2c005e08000d3080020b01120900b6254c2c0012b022f8000a1fcbe4000c0800047080010d60666d001a08012bf0f5ac88166080077900d6a48372,
  0x82842f00087480160f4d5800360804bb300f2c480781194fc0078082c0bd00009c804e08002690274e0801256f00403145bd5e400f60be29802520aaabc006006d10c009603b608005e081358900015c805a0801319376008800c70aa30004808000350800425059b81000208010af0021bc8010080019900cc9c805c2b0dd40010022b9c0032134c600072144bfc0028b1fd4400240807a23000aa480021000287022e20800c085a00d0000b880280805527009528800c5e2960005a0cb24400ce7edc90000402a1c8001808002951922b88066080011b08003d101854d000e05a850005e31dacc00720801ee301395085c4080011b02347880f6557484004245d788000217f84c000a05b20000200956c0007e08037c900067c80040800c3103003c80085cbb14001c080158f00189c802009ad54007608018e5000bb8808c,
  0x3cebb80022081f7b700084c802a0800d0f009db0804a027a94038a0800727020c4881c218cc0400600495d4007608bae801100804d51000c58800a0802db30167c4806e0222b80016083127900054c800c04ac64006208006a3018bc0804e08026c9038e3c8076cb191800140801e8f00aa9080824e88bc0018401b8c004853162400540800ed534f6a480141feebc002e0800029080002b05676100a8083f2090003f080f03ace900294080032b1bd068821e549a54005a08001a307f88880281a6688004208085a300d3a480bc0697dc007c14430c001a081a6050005e0802e0819c2500081c80060800e9b02ccb8800e082d07f00050c8006080019901789080484a7c4000244e34a800f01ff91803180807f3d013fd8801657ee74000c0812adb0019bc807e7d61a800980802e07001768800a08005ad005dcc80080810ad7000104802a08032ed01af808006,
  0x531fc001a2db038004c02d0600018081505f00351080980800107080025707d0010070082790b000f6080620a87640046022290003c07a6e800261914d4008e0800955301650803008009f7001fb0800c08001c1020d7880a83ce65801f40800a3100a7c0808208918b30000e4818608001cf1b2310803c080d397000be8802408029a7032670848c01bc4800d80800167026238809e25247c004823831c0024080018d07bfd48030081928900023c800408068630149348026080067f3d3e2080360806a9100025c802e0800e3b12856880143533b0005230e154001a0a5f18d00000880362ccbdc003009295ab000014815c2f1d3c0010d68d4400120801ead0029708002079c3c004c08038dd000924800c0c2d9c000c08000bf08001f70127a5001a080315d000730806623023c01427812000032081d6e7000194809c080071f83ae14803a08000e50ccff080020800359a158c48012,
  0x805cf90015b480140802d3b04bd7c804693d5a8003c0801391019560801208000650800269061aad0014080067f00be2480700802b4b00234c80421f1c10003208005a7005d5c8034324abc0012969d80008a73f4f400240a6ee40036c84b8800aa218c6c016e08005b3341d5881c0080001d080004f614fe9000608166af000a44805a5f8308007808069e3002ce88096080070918c96c838032ffa40010086199100003c804e03021000020800b9b00215c805a0805e2100110880780800e5904a2b8800c882fb0001c0800dcd0071e8804a08006ad03a4fc801008016f700443480720d72200042080009721762c803c9f6bf400080803841012c748060224f3c00300801537000a7c80dc08006fb818e8c801a2deae8000c726b90004608007cd001fa480720800b512e3bc082600800f4d003f8081b01a9060025801a4700030082f303000610806008000bf019010802408013f9021e6880ee,
  0x8002f5011714805e1ffbc0007408024410040e8802e080004f0eee9c807e080018503840080204ec4c0001012ee2000480800ef9010d1080620828da100032c806408000b3080025902a57d002008028610006a48478080281b000c3c80ec021304018608007c3003d90803028333000180213200028082b87d000090803c08002c5034068803c080236b0065a0800c080090701ec18800803a1a800580804e050084a880c608012231167e4809629b290001402d7b800045464e0003208067bd0048c4801c080812f000fb4801808000c10a863c8042803a9000b608002cf05095c802e08000610308588054080004308000e914a4210002080041b01361c842c08001cf008c7483ae2090d8005e08008cb038cdc80140803a15006fec800c08000a75ea7a480d608050030005408042080b7550093e480800800eed0011cc8016063c900026497054009008004cf0369a48006385c58007c04f86000120800d790bc91c8018,
  0x19a388002a08013d90145ec8032083f6002d008006df090d40811e04f68c016a3c077000e4249c580028080091d611d18804e162f0c014c080025701a98c811a1fba7001360813b2900093c807e129858002a08001b71b38ac8014a41f640004029f94003c0800071080023b1bc33d005a080690b000fa8802c08028d5007540800c01a60800300a6778004c0800827002af080320800e7d001c7c80ae0ffbb00016080041905517c8050080003b0452548018080332f0005548040080a0990002dc806062d9e4013e0618d800bc0800b4702b84081020315140154080092f00dcd4830e1dc33801a2028b3c0024080368b0544bc80300800aabbc58e4807a0800c5b001cd880180f77c80040189888003208001e70194b480160813ceb0018a880060805aa301c1c48044080051b080052f006015001669c378011c0805f3b000620804c08002a501a568800e08015111471c48018,
  0x808d41003480807208080cb00a02c8024080049d02727c8008080157d07f004803441dffc00200c60140028080015b27507c8050724fdc008e29b7d000140807a650004788004080022d0068a080ae0801a111bf1a482960a21a8008a080028d00708480420763c000222c787c00124ef5e8007808000c708000f1124b4900440800c770017e0800c0803d1f021908801e0800985026c8c813003bd0c02660802b9909ac60811e0800eed0091ec821603e3580024020070008008000df080015b064df1008a0e65dc000408042b5010b54801a0800209013f6080280d395000840806997000e58800c149430002c0800bdd0061b880160800c07002364801409c3740072080b1650004a080062dfcbc00be1e39a80050431638007cc395400006081495300030c803608001e701f1e88014080083f12f820800408005cb00c438802a0800167454f5c809e030178005239d53c0066,
  0x8003cb10c56080020800c2f409fac8370bd908400442925940022080003d390330805003f2b0003c0806ac1001588803c022c6000580575d0002a082b11d00078c804808020890014c48008080e095000be4800602beb0007c0dae68008c085d7db0000e0807e2aed0401bc19cc3c019003222c01ca05b1f800a0af0fc8002015aa4800100382c80060c1ee88008c7bd24001480800a7f62c4f08206080044f02d244801e0800337007e68800c080425b03e930803a0880b1900012c80363a50f0007e6242c40002930370001e10cc1c000a081e817000ba080a208024790b324480422595180026080c491000d948016034da000b608079cd000704817e384d38001a088a54000c080017f01a3d4802e0800f29002610802c0801e49001a9880160801f3900087c8320080bd4100211c821a17de88000862c7080064,
  0x119d78033e179674007c08006f102841c80501783540042301bd0007c079a2800087e3d5800ac0533d0001e2134ec004e0826cbd000078800801d708000c0800923c07e70803a5b26b4003e080669b0037a0805245e9f4003e51f4400196647cc4004459fd8c01d8092916f00003c81709b98f4005208590800bc08029e90063e080a008001910733e08278b9299000160806c7d00a7dc801a0242500010089e6b7000030805ab569bc008a080023300ae48803e5f06fc0064080ca0700027c804402a23c002a02ef48000a01c974003808007bb0b804c8052081e3130011a0802608947c0034080048b045da480442de9fc00ee0800137080037703922900ea0826e75000624805a57900000626947cc003c0801e2f00097480181f11740054090cc4003c080191b00ceec80060816b490001588004,
  0x1e51400763e78a000ce0f16c404140caa3c0154080e40b0038c4800e08001991c2e98800a0801421000bac80120800097d106a08054ba22f8004a0bc27bb00000480cc08008cb1df974815408029f30589ec818208001b704ad2080480827dff000190801c0800e2f0e7a9880244297b0001a080353b039a1c809a2f6298000608059f501449c801e080e58b0005a0804a0289dc009c5bcafc001e0802359000de8800408001af0413d08024071e08019e080083f0088ec831e1fa01002244b449800360cb9601000004800608003cb00df7080340800c5f01a208808c080210d09fef0806601cfc40028195234003c35fed400084362bc0042082ae0f00006880880eb4580248028a080018859c78001208029e3005e4c80280803659050b2c805a0800b1b00d6b08036053f94008008465d10000bc807e080ce9900240880286c562800601822380018,
  0x80099b00e01080080814f570002c08016080147100120c814c0801087001a9c820e75522000360803bb7004c5c808a08016e10320a0806c2585e80042022c4400500800e090143e4801208025bd0386c080580839ab10000f080a8080102b2ddec08020080046916b200800408096e500445881a0080100f4179b8810608000c101b714807a7a6698003002d638000c0801d7d0007c0804008001eb3945c082120c8095500000480e208048e5002b6880320c946c002e082be050000788012655cec007418fff400880aa0dc010e08041f900096080d2080052700a01480142595f4012a0800be1052d40808c1ca48800ac47865002160801537001bfc800e080540d0025b880040bd90000268fbde4005a080107304d80080180802e3309cfb08018028d600042084471f0000f4806c0acb7c001208009d92bfde0801208053e90009948034280bcc004a0801669008300803a0811b31001aac8080,
  0x2d9c0001a08019cf000a4c807c588384003c08010b10300cc801a08010a509876880c408338770004e081e8080019100b5f081c803f400024605a35c003a080092b018f00804208058f9000f9c80c60801d99037a70801e08017ff03a4dc80260800ceb0480f8805808004e1004a28805608066eb011da48010080010100de6c8050080018501214c800408002ab0063fc808c0801f0f001cb4801008091f900df5c80da08062e9000658800a08000c5445b6c8056080006b08000893528b900720800823004f8480a62767c8002c72c530002a16cde4005e08006fd002700801204c2540020081f22900079c806c0355e4001c08146290004ec8012080038fa8caf88036082c0a700006c810e08001010176a0804e080111518c504804a02917000e204bce400840617dc012011c4fc00bca3663403580818b15000d748168342f5401040804633019bbc80300ae08c00160cf9a800140802be70b13b08010,
  0x8070cf000640804008013f30087c0810e08000ef01ca6482660800abd003b08807007cb780048080fc29000dc88014080085101124080660808f1d0003c4800a080095f001aa08008cf6af000100800a8100189081287fda2000220805f09007be4800e080015b014f808042080d74d0001e480ba080d8f500303880ba08069df0205e480348b1b7400b00802e3f0010b48028080883d004d7c800208028d9001a18806407503000780800089077c40800cb104f8000602118c000208754490000288016020dfc0050a60204001e0806367000e308214080088300427881262d291c01c20800a7f00757881500804c790166f8836e5876240046085f3dd0001b08008d5a700000a08181c000e0439f0005808029c30008a08002080076d004f3c80186687740016080025902ea40804e515274001a06c6d000ba080c8e70054ec80b208005bf08aa0881b20802a01001f6c80ee1b8208000c,
  0x1a51b400c6207bf8004c042750006608004eb579324800e08000b30729c8800adb2934018c0803857021bc48002080074f00e758800a078234000808008cb003d7c803008001c11c436c802e13144800389eeaa8000c0d77100046080178d0a03a48320089abcb00004c8016b83cc8001e093a8f700000c800e0800949cfc98080cc81cb3800b23448ec023a080277f000a50803c936d6802f60807d5900145c800c086f745000154803a08368bf00006080501e8780002e084478300017480146545cc005a0806b5f000728804202e144003c080159b01668480b408004d500de9480460803199004b78800e0811a91000c5c8004589adc0042be39b0001a08339c002a0800d8b049a38802808001eb08003df016519008008016af036308803c08166990000a08090082c75f0002c080b20b0c4c020a131688008c0801a89001250822608000e5080024b00f63d0018208464007a,
  0x1bf0c00140807525011c5c804e080016101cc2880960801bf700620c80223075d8002c080035b0c994080a008000e5080039707740100060807bfd0004d4804e035ad8016a2ae54c01cc1e45e4001805406c000c0801085004bb480260c6928001676bf2400023859b8002e0883ebd00009c80b01a97d40054971194000a13f5f000feb1ca7c00e408092ab002d8c83fc578a640022080359b0010b0802614b33c000c08af7d100001c80226c8148004208b2393000024806c447ef4000ca3d1b40006080dbcb0039a8800e080100f09746c804e080d4f9002390802e4bc5c4002a95f6a00020344ba00010081fac50000c081380800cb91fc890802604c22c018619ff1800222689740006081bdf7001128800203799c003442a04400740206e4004601a8c8003694232404ca080033b17ee2881aa,
  0x8004b100a5ec80a8080290500060480acd3f1f405fca0f7d400a8080174100429480306e24cc00ee0806485004f088002098774004808005170b16448030d56e0c007c0829633000114804a29a5a800040801471116ee08024080368f019d288084beacd00014317c48000a080028310fe3c805a0801b4103c1e080b6180a0c004608000c5080059f015d09004e089ca2b00003c81fe08006ad0a3c508480ba07b0008a0807f8700468c800e0805e49009220803c16d1e8004ec1153c00d80811e6f00442c804208018490125c8803c4284a0002228200c00060801499272df08018080026b080052f0062a100140dc73800420657040010782634002008004cd048bcc804c8201dc00020806dcf00b018805e056a8400560b1670005a49d7ac000a08066f5002aa881160801c2d11bc1c810e0813a99000b80841e34674c0008028d84001c09618c0018,
  0xb42a0009c0800c73332bc8801ac430cc000611cd5800640808249002b208050601d00000c8620d8001c0807a93002a30803e08a25750000d4802a080016701eda0806a06705c013808000e529de4c80c6080001f08000c51941f100441b1e980034080da0f0001e080720800b51197d6c83080804f7b004d6c80545df69400061671c800040585f0001a080020b080033d03212d005408001852cedfc80b40803a03000ddc8036341440004c087408001a080023b012034803008024d70065b48022080146b03b4908012a5fa1405780803e7701ec4480180800d3f001ae48058080009d04d49c806008017d5002e448018080cee3000a74803e08042e3036b308042080015b04444480285a83f40012559cc800720807c730007748002080a22300175080061d315c00180809c0100775c8024080007108002f901f8c5000a0801ce100b3888066080006b08000f132a145004808040b700504c801208001c1080031d050749000802e6a8002a,
  0x8023290023ac81140800a6334f134807208013bb004fe081f8080ebab0001b0837408028ed0017788010080e95f0003188020080010d080067f01e89900480864baf0001e880ba082421d00025480660ebf780016085609b0000fc80120ec5680044160640000c3cbba8000a080815300729c800e1991f800120e1fd4000c3b0ddc004608b9ed9000030806808006ad00a9a0800609953c001880939c00b40812efb000b748010a49b2c01460801a03030110803c0869afd000118803c08001c90303e0800c0439580024086979f00004080e80831b95000870819208009a901062c80fc080044301c13483fc080ae9b000dec800e081227b0043c0801e08010254d16dc80180804e850009a4803a03b6a0002c080263f0f9b08805e1238dc000e0e04b0011e04844400420800209756ff0804e080041952bcfc801a0c716000360827343000724801e0807d530077788006100006138e0cc83f4080005908000890949450192,
  0xead680210080605300214880320803eff023b04801208736f10000708096199cdc00e22c304001d0080017f299b608064080e7dd0047588042233bbc0218080107b5902f480640818ba10003fc80800805d5500148480242142bc0012345d300046081dcb1001a1c812860bca40040d2db8400060834c1b000048805c8727b0003001e950004206c59c0064080044963447c8038080202700184c8406080022302e9c8805aabdefc002605db1800d81cbfb80012081205f0002548010080652f00399c804808011a7031efc802608047bf00ccb88010164088004ec5d60c0074081593b0002b4806a08006fb14ca6080560738ac002208000c503ff9080b40807f6d000be8804e09f12c004808028510028a4804e0800fa300c24080de08007cd1d463c8008083f5c002a091c237000020807e08001cd3167bc801608007c303d7b88038217ec800180838480016,
  0x8bd35f000030803803160000780803481003f70805a08000c50139ac859e2b6e60009c026fb80024080f277001fe0803ec9086c0006080254b00239880408d84a8006e4cb30400e408016e101f1448040d3e2ac020402da8c000c681324001408014e71e66ec800a241848010a0950a4002208001bb0114c08060113400004a8624e400660802a73028ea0803a62e8e400080802ff5000a3c800c080079d0281248052080210d01e2a080500800a670061c083c00801f39003dc08040047340003c20c0280068b8f958007020c59801524fb7dc001008000f19b7bdc80020bc390001e08035b70016e4826a8585c0003402050800320800f0d131744822808003fd0042ac802802c1cc00420805500018080016108005b300eb2100202381e0001008044f904a4c08084082dac1000798802408011c30172b080480803fdd033ae08084,
  0x80d159000948807e1935b40006023d6000c602451c004808568f70000cc80c6057048014c66c82005265f6c1c0026080022d1d2bf8801c0800f5900bd30809202b30c0006080142103d36080700801d4b09c9c08012080060d0056f4801408000adc59cd4800402d7d40072080fd0f0003a880148df9e00010080011b4740c08008869210002867afa00044081b5f900138880ca0841501000114813808005512b2444808c08018ad05dfbc800a2c7768002614fa7c00822a4818019a0e4d3404ba080042502313080f00805a770003f0804408010e7036b78803025a0d80042b201e400280b991c000e01dcd800d80824ab100009880220432cc000208001f302a08080a00811ccf000b40802663cfdc007005777400480800d1300af7480de08002cf08007c90061c900300220f800320804d5101b3348042023d80002a5cc704005e,
  0x84d18300004082e673371c0332042df002fa085e4d700002c801ca93344001208004092af6c0808a050f4c0020081f733000b548082080159b2cb2a8800c08036590035108008080a6ff00064080045b6c98002c0800595006260801e0810f690031cc8070192a440018034914009c080011905148c800c080184d006ccc801a22747000068f6c240082080103901c800800e9c5f3c006a303ed00182089431b0000648064188364005a4a9070003c083b0800080813a810002c8805e080025702205c8020080420500b95c800a893328001208041110030b4806e080460101fe98838a210f7c01f61306c800aa0801a050009c480120803bb90044808048022b50011817bec000020f45dc0024084edc10000c4808e0800ae50027d8800e080092f002014801e0800097035300800a08150f700024c8038054de400120808b9300053880880218280030,
  0x801d3f026fb48010081478300021c800e0805215001598804e5dbb8400520800e2f0173588018080004905e60880200863517000028800a080002f080009d10f375001e08008416927d880502d15b8005205b8540074080169f00235480060800119203c50801c1fc1b80008080041b003c2880180801f4b044d588024080a475005a50803018acd00034080017b191748805005732800280c235800145665300084254b2800ac0800c734a0c10811602125c015c081167d001874869c039934004808009a31a59848012093e47500002080580803cd1014370804e0801e0b07d3dc8074080585500082c80180803c890198bc800a1ddfd8007e08028030009cc800e1b48d0000408020110b6658803808007e1003f38801e082a13f0003ec802e080177b260a00807808019970467708012080059f02535c801e0851b1b0000308012080038f844d4c809608001f7038220803c0800a7f0c712880120800d85006b4c80aa08002871b12d08018,
  0x85b97b00027c801a086a20004003672000020568b4004e0ed74000a0080006108003470792010006080038f0041ac806007ea74000e0abee6b000008801e078d5400040802c390031a4800c190a94006005b73400120800b6f06cd38801a098b69300001c800401d0940068080211314fd1480164ccc20003001cec0001e0800bcf00c1a480d40808861000214802e080029569b400808ac063840060080076d211b2484320803f79000af882ae87b1ec009a1f4478004a928d0c001c5ed454000208016cf185c08803408006f110b600803c0826f8f0004688024100003547cac08008080036d34e250807e0837b6700005c805451e83c008e0801d71004dd0800808000e3065560809c15c15800187fd3f8001e224044006409ee4c700000c803c0a1a2b500000c8036040350021e08113e300032c815a0801c270f4560813804eab00168080079f01566083fe,
  0x946d40398080136707a4c4800a0874e0006008397190002a0808c079e98002801a028001e0219cc00365104b0001e082d4b70000fc80c2059db0003a40635c015608001c94170f08020c6ffb0001e081123900079c803608025ab0088d88010080092f303e5880620803bff00172c80662637380036080b31d002204800c0987427000014805a0800d81009e20801e636d0c009a761250008c921ba80004087fd93000030837a080094906ebb480a00802197001ac480240812a630000cc8014080098501d60c810c191cdc017c0800aa9001d6c809c08000430c23fc805e080015b08001c10961c9000608008a50126e48054129324000208140830000d080240ff9880012031c6c001008012bf001e5480540802b4b006c3c804208033f1000828807e080009d08001fd0deef500360800ed10f16b0802c0803dab00d34880100a234801d60837ca90000bc85a60805c0900ffa080c6080164500b35c8040,
  0xacff402e80801f0f002d04827613421801382e2178001c27450001be08002f5056f3c802208061870008408012080033b004d1c8018080d65500053480308035ec0026080026b16c240800403e11800560802ff900b374801e08f0d6d0000508058080e97b0059a0805a0836c35000324800206c188001e0b471c004608000b3871c20805442cd98002408002336f897080263268dc017469e5c402020800355a2c88882f620a8cc008a085abd5000118802210146c0038080013906613481f23d1de001a408083b900026880280860c0d000048801a03a4140004192234004208007c30028f88030140da8002a263bd40036080c1ff001458800c080440b00ab90800e0808ca700029c802e0815b57000528802c0800089a79f008042080014b586ccc80460800e2100e5b08084080074f68fc588170024f68001c0814545000f90803c080138b00ea48807408043ed0161b081c6,
  0xfdcc80018080481d003ac880360973bc000e1aa8f0003a0800e9548600c8084080dc49001c14803c03203400aa0b68e801a4025f00009c0800aa9041a58802e0803ba700243c805613e5c0001c6a9608007401f420003c01bda80088020e6800180808e6300a45885ea08004fd3fe71c80066e89d80060080f455000c58800a26c76c001208309c50009908092080cd3f0004ac802e08001cf02f2b0800e1f1b7c00360803cc700771880061221bc00420581d8001c080003504bcc0800602cdcc01680814ddd000204801808015b500108c801e02f35800681b9e68004c020b50008c549d28005405e390001c08008a519f848803c0801979003a20801208000b50e772c80ec080004330496c8076a81ea8003e080028701bf148088080161517c0dc8012226158003204114c0022057660014a0626340074,
  0xb867340026924308000608002a101a354801030c0fc00142e4a94002402c95c0036080c905007450804c075558003202fecc009a032520002c0809d610011c8802a0d78fc006c084580900007c80243a3b0402b608040210009a8823617f26c00301a52f4024606c29000d88e86e0004606f7d4006e08000fb21108880820802a8b00a9ec8078155d9c0080089d58b0000c4802a0801a3f003f70803408018f5066e58802a0803b7b0003b4802408c091900003c80302947740042080007f04c578803602739c0032143968004c0823d370003608092c7cc34003443d63404b00801a93013914801a408640000a023e44001e080175d0a9ef0805a08000ad01ef9c80c2bab1b8007e084f27f0000bc800a05af48001e080081500231c80201591f400a20808215000718802ac8c0ec004c029784005a,
  0x5290000280805a170047108002080163d08c384810c0bbe9c03085060bc038e0c80b800ce08000fb0339dc801806b8ac001202a278001c0800607047f4080127577c400142cf1a40004080017b08002cf024925004e080074f6719708048299f4000080803109007030803c08015c10103888082080142111b854809003f81c0078db9f2400680801df50021bc8028080af4f0075b4804a0236f000b4046e0800304b3d18003c048530000a64c83c004a95e018002e05e68c01da18b148037e080002f05ae9481a40813e3100116480024c92d00012080348b02134481720944b800140808f650004008018bee7d000580802dc7004560800e075a7c0022080943f008c40807e08005fb002d0c8030080af8b000f9c8038853fb40004081c94f0004bc81160256c0000c362de8000c080704f00085080d8364de0005e,
  0x7efb4000e080036d04bc1080ac0802e0100244880140800b23001df0810c080025737b16880b602f90c00180806c1900613c803620e990005808003a108003f5012841006206e2c40046135630000c0523c8001808938800261eeef4001caab0a400a208006a10604e0801208006fb200ae4804e08021e9003360800277db8400220805dad00235880240800419004830802a02730c010a028748002e2687f400860e99c001360c2d8405ba08003b9d7c5a0813e08019a9000a848012080b4c70053c080f0c23da0000c08017c9002d38800a081790f00075c8026080038f027ad880704126f8000201c06c0024080024104f72c8070044d2400249fb97c003e0801475001838801c05a420002a08045f70075e4800c0c82a400b00801c810f656c802208000830800679031d1100300f13b0001e0800dd3596b2c80321f1990005a080062b32ed6c804e,
  0x80db25000a1081680228e00022201e04002008611f300024480220eef08000e375bbc004008124090012cc8014713c8c0016080732b000378802408002810ad160808489242800320801885015a9c80d075975c001201ec900036319eb40080086148700026c8016080159106ba78807a080020907471c883ed9f398000808033b9001b28805819cd28000e03b23400044232dc002a08000df01617080080800a8b01ec2080281171b000721260b400b60808f53002000804c1c39c800622803dc00400395ac00200519f4000a08000650357908012080166f07c4948008083ddb1000104801e2c3da00030100001140a500801e0811a250005bc800c080060d00f80c801eaf3930001c080030114a40880320cc78400ea0800dd300a60080426052dc007c0dff2c00bc083f8530001cc860c08092d5000acc801e067ec80046,
  0x1652b000dc0802615023e388054081235b0003f0844a0817fcb0008048066080024b03477080140800f6b306fe880040809145001d40806808002ab0119f0804e0801b3b1240e4803c08025930c650c8004080086971def4800e08007bb01c9d8802a080fb2d00094c800c421a5c002e1559d000244887d8002649f484004c28d6ac00f00801d9508715c817c024dcc020e0f6b10002c04a6d800240c4c10000408b0d4300001881fa9c599c016e080002f067d68803a10b78c002008172a900265c800a1aa810003210b47c0076080015b080031301104100cc080963b00037880140800251c83e008120029cc0009a05c934009c08057b50003fc802c0979c4b00001c803a02cec8003c0819f03000390806e0914bbd000044800a1da4e0007e082ad4900059481760805bb1010b3882e00810523003378802a022614000ebdb0d8010c132cf000f8080102b2729008108,
  0x80952d00bb94805a0800977379178801c0787b00032080130d005a74801e08026c3067c30806a0f67ec003c0812c2f000594802c29e82c00c008011c500152c809a2a7f6801700802fdd004fe88010080467b0178c88072080235312d8b4800801a48c005a0223300054084bb030000988040c2a078003e08000710adf8480ae080085f9fe590831c080a0330036d8805a0a5e4c004e201c48000608487d9000084801a08003a1017098803a080095f0d49c4801875b90402a014d2f400bc080a0df001ec48048083f0fb000184803c08002b3080062f00690500ae16157801f808008510026788034825e70000608c959300003c8036039e58004e022f8c002004d2f4008a01d8e8006a0805341009a2c8036080292308c47880b4080521f03294080200803cf706268080420832ffb00035c801e0801a870017c080960800f5b000fdc807008092bf000ccc8062080438b030890819214ab0c004e,
  0x808b0700b8388068081ac35000278806a03698402760801c990053e8820008002410105e88042089e6e900001c800c08045e3003e4480161af0a0005c085b0f3000038803c0800529748a308030035690002e142c5c002a08001e7009060806241fd4c00480803b5900053c82e6062880000c080181d0015a880d808000fb39f82880b61d24a4003006bcec007c10c7c4005a0fe3400008080028d0198d0801214998400280800e57003b4c801e0f61800062080040f345b248162a292f80114080021d00ecb0805213f59c00123a42f800180800dd500490880560e54540070080e6f300083480180858bc7000114820601bc5000be7f9b5402d608b40fd00001880aa03df1c005208038c500cf30802c080044503c8c8802408043eb003110806421fa9800301734d8005c080067900c2b081420800c0b027edc80f2080006b0afad8815a0456b4008c,
  0xd28a0009213087c00e4082356100045481ba080035f0c1380812808005e700a2d0812a08004cf0cdb0c80ea08c4fed000048802a08026ad06f894816e0e788800502d8138004e3918ac0036b8bef00012080013301462c802a0828309000058810658f68c004208007c9115a58800c080260f002a90801208005cb04329c80140800443004f9c80120800eb1030620809c1812380040080464300220880140800223109c4080044860a800b006c1e800640801efd0154b084380800db70364e0809292e084021a08000c708002a104096901a4080337f00c180801e6cf9840042080480b0027c0801496b738002408006f1be1fb0800a32322c000e12dca000402ea520006243ce5c002a04dd580030083de070004d880780800a6f00750880540800577010c30803670a64400d60805449001008804e3e02ec00207022e4004c0a5e0eb00000c8050080a28b0011848016,
  0x8081af001f88802a08008537ae5a4801c081177d001fec800608019ab05688080f00859e0000e08331a500007c822c185cac02405c934c00b608000b501e0408024081af530000e8800a0802ce100386480180287c4049aaa61800018884330001c08008ef006af880480388680018080312705d768802c08001f703cd008034097b861000018806c2154c0000caaf598003211e6ac00100801271033c8480200852a400c62e59c8008a08005cb0090048022080680900120080020800f4d0239b4805a05fcd800640e238001b29cc1f4006613e4d004d8080085f0c7920800c3b6a48008004b4d80106080276d0095f481460804f7b0070f0801e080064d021d24807c05d48c001e451080003e0c1234003c0800b2d00abbc801208001d39724888016080045d166ddc80680c04ea50000048004080bb4300192c802a06a8300008b345000010,
  0xad79e4003008020c300201c80780811933001e3c80a2299790000c0cb568014404107000c8ccd7e000161792ec000863eb0c00163d0d880030080264b000b58805a080553d002d5480480c68f4000244891000463dc89c0050080235103bd648094080001d19d4e480aa0e82880016084dae300024c80a8080ba650004ec801808001a30436148068080d96f003c1c8070255954000e0801da5011b9080720800fa70874f480c4082d70700008485ba9bf870011a080753b0068b480ba08000bf06fe68800472de60003877d8b00088c43da0004e080041902577c806c3d60bc001408002ef080058100cd3d00d061c65c00360f64f800662bf62c0074080575f0081c4801c01c59c003608007c34b13e080260dfe940030057a64002e08031d5014d7880420bf004002a080bd17003000802005134000109128a00044,
  0x1189840010084d2eb0000848074cffcdc007c085920700026485960f7d98000408006b9314a30801220f5bc003011c91c001a0f0b78000ac4c4c4000608047890435a880260800ce502550480360800ef9062000803a15e334015209914801a405d26000420800f47079354803a080606b001368800c0800065080010d07785100720bff64000c080112d19cb8480500800ce30017fc800a08014e7007260803c0804ce703ed78808cd8bf300096099f92d0000148040036e640026080fc41000c888048080b569002708818a08010e7020424809c08023c5000a5c80240807aa1006144807a0801a170031c08028080162506a710808a080035f2c6d0c806c080a44d00126c80680800665002e9480342eb7d403ec080022325f96c81c8080315d000fc480460471d80018080029308002950248b900840943e0003c0324d8002c01b6b0002405ac08000c0800b930033d0800c0a6c297000008803a,
  0x8009ad010a548184063abc03442d0b2400ea752a700124080006b0800097123019003c0818c17000ff0800c53c7480038080a0bd00b85880dc0800ffb002f10801a57242c0010039abc000e080202d00e260804e080d981005b248016080014b01ea38803601c8e400920324080030081945700021880b20800b89020c4c801417a0ac02d00800a6102793481d4caddbc000406068400b608001af010ca081140557a802140800a7b201e10804e1769ac00300801c4f01238480065221080024080018d09588080680901d71000010800a080041904803c80120e4df8005618be940006080076d004640803a1dbe6c003010000117b753c80360cee80002c0822283000cc880245b92e0005a0c37e21000004800a0800251af63f8808c0800257051d008010026160010e0800827005f64802008004b119a614804e733778007602804400ce1bc7a0004e,
  0x801ff30290208070080061f00a50080a8aa2bf000245cad6800182ccf28001e3c27b40024080005308002230d03d50042080006503c2d0800c0800283080066500ac99004208309110001d480ae0803b110010f8806e08029ed001f64801c8ce1dc0054080254f10199480960800b7b08ac9080b00e33500252027944012a02200800500801a0500dbe8801008023a70caf98803c080d7150015c08066080003d08000890a9ac5002002d4b4038a08001f700b620802e0695040018080085d7e9f54803e0800aab031c188004066ab00024080266f0029b8805c463a9000fc023ae800760801c1900bafc80063e6460002a03d4dc001208002a15e05188036080229d00d5548002023db80036080ab0b0004cc800c0ea57401060800f530379688078050ce800240800059053eb0806661d7e4002608007552f7c28803608001bb043834802e080122b00ec70804a081d5b7000c148184086f08f0000b48140,
  0x875e7d000034800467028400a202101800745f0b900030081a9bf00017080900838bf7000530814a080e449001bdc834e36e080005e0802e0100bcf4802a21f09000a8b4f6600014081037f0007788294084f5050003108118080e4190002a080120804d330003fc8018080c66500039c80541547dc007a36d7b0001c51d0980078100001394dcb8802a0801fd301424480860607780004080289702be60800c08017630093a88014c04ae0007c0dcd580006080013708c8d4804a075748004663dbe400180801aab10266c8042080045d033d0880681804a8001620f10c003204706801da0800d8d1976ec83ba080020b42de80802235bb9c001a07691800220800e71002244800608005db227688804849c75800500801fb50014c8809a0801ad503a044802c023abc00160cf7b0009e080dded007a2c80066acdf8002208034570739d48032,
  0x8aed01000060844a0800347005e74807860291c00363262b00038067840001e080035900481c801c080c6cb0003e48006080017b0104408078080139306aa7080082cd340004e08034c9002a1c80c0080134903a8dc804825987c002e08009430170e8803207f274004e080232f0569d8809667dd64000a587508000232ae7400580361740050080059520f4bc803c0803d430209e480480dba9c009a0e3e38045e080026b08002ab025245001e1d8270002838dae0001a08000d30189a48042080050300c84880040dc0200050080059f11dac08082299f340006080067f312e708038080009708000b31d95c14078080006b159370830408003a92ff748800c0801b37041610800e01b3a4006608002a1080037300c5a9004803b2e80042080953900c26c803c08000950b6434802e080300d000f608006b942f4000826444c003c0b76dc000a212aa8005c0802f51004100804e,
  0x8001b11beb28801e0800355005aec807c08006fd0033fc8002080158f001450808a08821d700002c803408009ef3da00480440eceac001e080238f0054d080280802225002040800608014e70352a4803c7800e400a808003e500dd9480c008030fd0006b48056080007f01e8c08294080028700bab880d201fff402ca0800c73005420802808085db0005d08006080030121a584802a08002e724f93080300830f8b0000f0800c080b1050022c88020045488005e027f84004230ae78001e894e4c00060806e75009ab080141e386801b602f48c0048167c2c003a08007c9002e088032025c7c002821a53c005413fe240080158984004e080019954c2e0800a8520fc00ba319c38003c0802113009ea08042080026b14076c80fc91f644002a080872f00063080789ff36000ea0800eb700ca8c80320b34c1300000880360862d5b00005c80f6143db000460801459038ed48072,
  0x9917b4028c08011d100327c81d003bf5c003c05840c00344573ec02100802593001c2c800c080005303fad480500801b6b000f64801c78b364001807593c00b4080715100879c805c1aa3ac00300e26cc0052080009d07ecd8805009d7887000008804603488400c2cb60f80018c46df800600d1dc800be0801669025f1480c801c03c039a080871f000348804a99d5dc002808020c502ddbc802c08004ff02590c8096305f0000ba8f5694002402560c0072080050900ed20801e080155f02428c839c08009e30f5c8c805e03b910004e08082c70070bc80180800bf500de5480180805e7301cf74800c115f44002c0800b23034a5c801c02b44c001e2aabf0004806d14000120809c7f00132c80f8080010f02aea480fa021048015c2f1f0000b008006ad0912208262080015d01a10c8074019e4c000a392a60002c,
  0x8005db0030d0809614d134002a2d4b50000c5e7c6800420c2224001008025e106231c801208014a1012a5080fc6b30580024080079f4308f08044087d63900005880ae083350f0003dc806c08007bb133c9c8054087f2d900001c80360806e93012c8080b410241800700800df300bbf8808610ea34004e0819097000bb0801c039eb8000c08002330b6dc0804802bad0003c2bbbb8002c096a0b9000020800c080026500a8e880366577cc01fe08015f709572083641e4248000828610800720497cc031e3b4668003a0813e370000b480020820b9f0000b0800a2ce89c001a029bd80010091fa2f000048803241dd3c00220bd660002a08068030095c4802a08002390398e8c0440801b4f14587080040827c9b0004f8802429cca00030416d00005a083e5c007e07df7000067a40540020db002c00b20807861008160812e,
  0x8015c1057c60809095fdc002840823bf70004e880a02655a8014a033ec40006147e5800082c82f80034080051b0085e0800e080121d19090c803608024bb0348f880160471cc000e0b93f000a0100001d45d11080380293e0003675c53c002e0893bbd0000a88042049df400e4080139109c89483d408094970018d480340f4a4c0020080004f41474c802e2c81a0003e083327d00035c801e080116f0011f88012740ad40070080085f43f74c801e08002570db85880e00802b7b000518842408002c503ed60803c08964b700004880180198d8002c197360000a04023c0008392e840004079b3c00080639f400340800107080025f0c018d007e08002e701a40080020d9424000c0800e75001bac809a71fa30003e02fef4001c026d8400420800ce5002538818c08000ad820aa080320800529007594843c461fdc002408011d70e5fec8026,
  0x1e80001000b5e0000780e187000fe080188f163acc811208bca3d000030814c0c08c801fc06e52000061466040012080526d00d17080801315f0013e08001a5ab07cc801e0801f7b1690e8804608652df000114800e08f1d000960806fd30179d480460bdbb800b408017bf136c50821008002650ba270801808008f900702080620473d4001e2d45e00030421300015408000251d6a78800208089b900029c801c0800ffd0170ac800202fe7800522643e400600801f75051b94803e8d5e58003c0a8bc000480801ad7081770822e0800047074d14800a080023b131040801a0801a3f0354ac804624060000140b2118006ad0b3240038b2438c027615c9f801ec08099cd00c5b080d803b3e0003c080277700068880420803a5b0011b4801c080abbb0050ac803c0800287085734803ca9ebf40030086f5ad00003c801208062ff000a38800c,
  0x247060003c083b48002801c84800480802665001338804e03b334000e0f1f10005208000e908f184807e267c30001825d4c00018337470006608055e7000e4c8032080021d00e7e081800738a0004cc1eaf8000eca4fd4003c0802ea509b9e4806c0ccb82f000004807e0ae16005b808020770e09b0801608030c7003384803844749c003601a9d8001c0801e3d003690805a59880c002405310c005a073080007e08000b3026ed4801a080025f012d90801c0800b5d0655f880364633bc000601bae0000c06d6c800c6080118d1c064480a40c0553f000004801008099850024b480540258fc008408040b100057c802c0803d6f000fbc8180175fe40034080001d0bf124805608033c10485f8805e0a571400060800ae50a34d0806205716c002208314e10006a880080800dcd52154880707e6f180044081876f0003708018,
  0x800bc313acc8808e1707cc00e6080509f00eb108178080040701de208032031a24003c08001d30f60f4802808000c102ab348002a908b0005808000130f000080da1fb104004c15ea240024100006d2bdcac804808005e706761480802b22e400d20935a801680805f990013d8819e03c5ec027c0839ca900024480040b703c003c05f1e4003802083c00280358a4000c080055104292480120801d3f001608800c0822a5d000c60800808212cf00019080222e5d5c0140084cb9b000034803c0776fc001c1d3fdc011408000b50e6d6c805608005d100f8a8822c28d6100012080008903ccfc80500a6294004608009350128a08038047b90000a0804a6b000da480741ff4b4002a080031d00a3a080a00877005000060806e07d54c02feaf2798001a0453c4001023e1dc00440800d691ac144801037e68402cc0818053000104808a,
  0x807f5b00051c8026085fb4b00023080d608031670708848054dad6fc000cd15614006c01a2a400020800db70d743880544b0b8000a8080023b04bfd0810e08149db002aa484360e38c8001e08002870a1e14803e08001510128b080100800e3b00237080060800ec300bb14806c08003f50424a48002086fab50000b8801cb679f000320b7ff4006064132c0004b2a274004494582c003c081546f000b2c80820800b03b1dc80806802c890010c08000b308cb9880660801f1b03881482e8084b8dd00023480420832e310000d8801a08009f704e19c81020817fb300044080368dcb14006058a9a4003c0803c6b003bcc807008038c902f4cc82dc1c5abc01e00a2da4001a0800611007330807e0800c5b016384801201f390004e096c951000014806420c5ec003c080033b50a294800841b3ac002208000ef0516c08002501574004e080065307f460803a02c31c007a,
  0x8002a1019e0080060bccdc000c1bbc4c000c044de4002408002775a099c800811021c00100b3a3c00240804c0f02781c8066080089f057138806c01c020004e04a97c006e080017f010d18800ad07e8c00ec080103d0ad314802e0800f950041a0801e080063d0651e480320800b5716a30081c608044c900aecc805005a074007802e36c006a64d25001340800119016928814e3ecff4042e080008920d89080480a77e000120802263002ccc802421395c001606e98800480800ffd1694e880061254b4009202d128001c14bbf000480800c5f0b280080545073180074080bb430063d08064086a1801140800083080031d035e8100802d6280002413a438000608356c30003ac80281114bc001210a14801265b5abc00c80faeac001205afc80058080332f045ac88002080c811000f148052080051701fda080d2,
  0x9e6ee0003c08000b502b158802608000c705c9b4801c08000d30fecf4803c0807f3d00378c8002b91a580034080642700264080360800233aad8c48006080041b1d90588012080129716565480320d06c0002a08001fd00cf74801003069c005c08000e305cb0480480804a57003ca48040218a6c0054d8ea0c002008056150169b4802e08002ab13a4c0801e3ccd8c004e050d78000298353c000408137990001bc800e042940004008011450024c08014083db6b0000f8807008116dd0000d88012060f84006c0836be90000b480540808209001a34802450a0b4002c081522d001034806a080e48f0005a0807a0835ca70007cc81aa05cc48058e0aa834021c04bd84002809038c500003c806825ad5c003008000b3080076d01f60d000a89a3300006080267b02589c801a4713b0006a1df754002c08013ff00205c80040975fc004830e5bc002c08ba8f500001c800a,
  0xa2dd7400700801a93054aec805a08000830202b08018081e9110002a080121bfaec002a0481c800624f35dc00460b86080002a2ed34003c0800a9fc9b76480be086d8d7000120809c0245b800fc03c51000120230dc0054153654039c08022f700390c81280c023c028608083cb0013b0810808002d71fdac080b008000c515aae0803c0839f590002a8800a089370f00003c8014a6048c000c02a8bc003c0800061211ce4800698809000243a6138000408189c10002408050052a20004202528c000a08012b5000fa8801a0804bf702858c80280894bc500003c805c0819247000194803008e06c00188a1c6c00a62690d0002a08008330096e48012080005313e138801208009c700b19c803e115648001e08006fb2d1d2480046f771c001a08097d9000460801e0800f0b00f53c80720803fd30007c0838a0820d6700008c808a14add804fc,
  0x80193102818880a211c24401d60ffcc8005a08072cb003bb4809a4764f0019e380b5c0062a4e570002a08024f500f1e4815a0277c802c6080402100b74c800c100001d59895480186a6c840024080093500a384800406111c006e08005db003748803a08522400c63f4a580014080012504baa0809401d5f8008623fa5c007606054000140800355058a4880a0100003b0800047252949001e0804613001dc480200800e1d0018bc80ac03c1bc002c08002a10414448004bba8a4004421226c00340811c5d0040a4805020255c03280800c5b22106481220807e35004880837e76b58400ea0901e91000010802218806400240814d0b000e94802008002e3249f14801c0800ab508720480ce0804f6702abb080640810d9300400880b0d0b3f800040800977005520806c0f2cb8001a080683f00a4cc80483049f400048e113c0024080d7bd0075e48008,
  0x157db4002e08006cd0089d08030080acbd0062d080c0047130002c1a47280042085c7f500008c8064080064d005c1c8036080bbed007e00800e0804bb501c7fc803408de59f00003c80020808cab0093e8804e0e89f4001208000e9816098801608306c1000474801e24c5700054081c43b0013988042080007f0534e480da0e1e90011ed91d3c001a0800c9d092900866c084b803000068804c0476d0000c087aae500004880200270f8003c10e040009402c7a8000c080cf6d002880804eae7134002a08000fb08002a506867100bc223b28000ac3ea6c00320800c771b55608046080003d08004a9068f050030104a3c0012395550003e08000f108003fb03fdcd003408003cb0a4184801e49c83000c6080387d0516e480260805d7901cf78802a080006b0ba284808a080006d080021d06edb10010080266903de908024c6bcb8006808005cb1b2a98808a073aec002e08042b50005e8802a080220f00120c8066,
  0x5ab880060336e580044269cc0000c1618280012080094f0024348010082d74b0000848096080021d080026b055f99002a084679500003c80980802e850004dc8012080167510c6108034637c38000247f1a4007e0801ff301f6a8808e0800101080015106366d0308078ae4000a2654b8002005d3b8007c0802405000ab084220804bdf00b4a480a00800ae703bf64801a0802969000718804608000710383dc801a05c458005e080095f001c2c80328eb838002408002a1031cd08010080128f0134708084080014b012768800c1d8590001a0805e450009c4801e0810651002da080543629f800784d0798000408000251773008174080125f01132880322d01f4005e03a878002c08026530437e0801608005cfa9a2a4811c0803b2100f89c8036080293f04265080ac084f32d000078802a080758b0022bc834a080062f0f5890801809b7a0004c01f90803084563e8001c0811881000d80801a,
  0x8027190056bc806657c4580030080bdbb0009e8835a080023300cae48004080c4a500314480303377c40020080080f002c14801e07fac00018bd3e30003c08090c1003a58804808004e100b338802a0813c7b0002fc802a08ddab5000020801008010f30092408012333a8c00180b5b0c00960800de5022d40801a080123104a504809a08000533b5f68835a08da79500003c814404d07c012201e698029e08390d300005480ae0801af30087c0804220040c0026023b70003a0803b7b0132cc80620806b23000508809036bc48001e03fa2400a20801d390c282880605c721800540801229148370801e01cb7c001008025f900648c8020bceb2c000a08005e7462f00807a022004001e07b8300028071580005402cc880090081ad13001188811608018490b2cb4800401c7940030080031325a694817c081d5810001c480c60800acf0064a08070080006d048840809c,
  0x8015250020b8800608018c715cda4806c04c614004ad05b300012b0e3fc007604d88000360802ba900692480980807eeb007cac800a0800bf507d1308008081f7450007c080de563e3c02ca0a10f001e60800e9546636c815c638b4c015c043d3c0072092290001c0801069007608800c080058108790080120f95ac001440b9dc001610078800ec4a1cd0003a0804b3b00f1d4808408011474f016480180a370400860804a0300efc88046b6bcec007e08205ed00027080120238a4005614006000ac081ed190017e880206bf7c8012a08019cf018b64807208024fb000c90808a0d47b4000c08003712f39f4803208001677676c08012082f0ed0005fc803abc00e8004a0826293000d4c83880801d7b002e148054ba0564003840a3240004080460300a7ac80140800ffd05a16480d008045af00038480ea438798000e08295ff0001348054,
  0x8001c10474c0803808003a1030d90808208027c1001f2c8044c902cc002a081f1bf00109080d20800757010ff4804014466c006e0800985005dd081c22b8df40424022c14002608000c572d898803c01d5a0000a02bb6c007e28347002361d215401aa080002b08008590660d10030080092509d1908040047af000420a82ac00062ffe20000630a764003609a5cff000018804e093b4bd00000c80500801ec500a13c8016080004f08000bf2e68c10068080db11002050803608007c3002dac80c00844ec30004b4802864056c00440802e370006dc811a213418020e08019a9055884806657ca50003c083ac430000a8800c163680006008072710003c0804e08001af010b0c8006927bb80006080082700e22c800e0ad2d000ee08001190336fc8080071e6c02745e9a64029a0800a3d540bb880260800329057f7c8016080002b0800047274081000e080594d000914800a08021c7018f308024,
  0x7e373800309ad418002a0801e9504011c80b645fef8002e08012df1209e4805c6d68dc004208698e700008083ac425e68021c0261f00150beb9900026081fb7f00056c804802faf400240800a750985e480be0802159001d108140080730d0027b080b2055be4000602fc4000500803f590098e0800a0a6e24001a0800c2501e9388064080039757f030806e080052f011c7480400804f87000354801a0801763032780806c42f0f8001608024170cc7a480081de93c000c080048b15863c80520801faf0222f0805001b77000d277c60c078c080127d0126f4807c0843fc00a2080070902aa08800808025930dd7b88060432f980006771d840004080a7b1005454803008008210023948014029c8c00460dabe0000c0673f80008089b2e100005880b2423bdc0030080adf30015e48084020094000208052730002d8800a08000f12c36f4802a,
  0x8007c900def08174a04628028808002bd0883f881140801d09197cd0817608ded4001005883c034e08147d10001688026b8898c00280804879005034802a1da1c80014d453f000040800c07024ca88054080135d01848080146d5d8800340800053252e70809808d34000300801f99002da0801808076db0002508024080017b01dd5880483d15b80028ac0ab800146801e001380804f7501b8b08166080628d004734800c0812c1d000324803808015f700148c8022080068505b308801a08008bf0028dc805208043a505400080e4745c9801a60812f8f000ea484f212c32800ae082b8470000bc8046080001d080015b3ea1e100020807771001a74807c080f11b00036c802a2591d0001e0800233080042701235500308ebeac0020080095900f80c803a080227500e580801a30752c000a08042f10019088038080110b09bcf8810804c82800c408062410011d08062080114703fbfc808208000c701ff388018,
  0x6d2cc00140e0114003c351434003c0841c950000648028028974003c08016d900927c8008d4c2ac00726326b000240c4078009c72cbb0004c02e60800544a6a30004208003051b37bc8050080024101654480040801381364bb48042080006108000e902e681003c0800071080033d0dc759004a0801163002794801c08232c700006c8186098190001a08441f500032c86060800355055cd0800c02e1680052082eaff00014480080c8f9c000601c71800d6022d64003298bdf801980803a13009268804e083e04500004c807008011d102b9bc80260345700040080017f0800419031171001e2cbc5c00122654d000200800ae50186d08024080183b00c1288036080013d06643c80060804327001370801e12b8ac0028080220900089480420908a0001201f974003e08039af029d8080100800f4f012a2080080868fed0000b08028080035f023d00804208006d301aed48036,
  0x801fb50738f4807202dd7800220360cc00de0e317803960805b25001d6481343724f401f208006f70024208024086f48001808135cd0000e880ba15ab6400f408023f90351cc814a080071f026988802c1717a0002e02262c00067ac11800120628ec005603b888001e0801b311a41fc80520800b51027858800e080064d00308c80940800c910c624c802a080079d0177308012082b5170001d480022833d800306ccd18008208328690002f4847a0807e43000270828a08004250420dc801007fd4c003808009e3006be4802208bbe1100001880240802363002580806e06d54c00360800f0700c9f8804202281c000c08023ef0066dc8066726e90003c08001a500d618806c080f13700038080a029dcc000f20210dc0010b651ac001e04ec0000de2ee8c4008aad6010017a0800fa73a1dfc826c080007102c69c822c081a68100009c8024,
  0x80011900cb9c80bad5b2d8025e0e1fec000408002778f18dc80c008cd840080081618300041c8144080be21006254801c08000ad10737c80660804b4900fa3880023de31c00400800a396ba1a480020804025003520800a08017bf004254803208002a57a31b880a00461b8001e08006bb01d394803e0805e2d0216d0801c2800003999878806c080065b016920814a16a2d401140569c4019e0807be900b1d8809c08020fb007e30803801978000fac39984000e08011a100421080d60800599002ff4845c1edf8c0044080b7050044bc802e0808e25012378805c0491b0001208032a7000524800c080121d00355c801e0800f171d61b8800a081415b00012c80185260140014100d0c00040b15640038078bb40054c20e54002a2063180048082753f000478801008019cf003648804a0805d5500cbe4811a0800239025a60805a0853c6500002c8018080007f0480ec80100800ab57c50b48050,
  0x81f6ff001054800a0637e00032582f8c001e166fc000b4080015d0f606880520800a3103d32c80020855b001a8080cdd30048608096080017546d52c80f00801b9100944481b0080013d0800607016ddd008c08055970002bc8096080069d006590804e081a96b00064c80ca0815dd9002d0080c80800053080010f03575102561ac7cc000608128cf0003d880c608021f1009aa480380800745044b64800608009e337cc30801808047fb0077808006611c54003a080001130ba00809e108cf4001608009f704870880440dceb000dc0425b80356084c2eb00022480ee7d2c500042024a74001e08054e900cb10800e080485901d444803409ffb4001aa397d800400453780012098621100000c80140804b770004dc806402334c0326080f44500027880ac0807a0f0001e080180866ee900009080144297e8004e080017f25dbfc808e0813f1900015080748961380022038184004a080041b0328f08072,
  0x802c3900cda480ae036798007e1ad324003802ea84028608001cd3475b080da0816c4f0017a4821c080af0900302c802e09610bd00001880960800d2100474c812008004c700eb44814c7e1f7c005e38842800740916f4100004080180763d000840806f1f0004d8801c08008f5025a1080060800eb9005934800608018070d00988014b5abd0001614c7cc00480805a5b01596c80680383fc004808001a506f11c805e0808a41000c48802c0804be3006a60800a080374f015ec4802a8d1b480050101968009a0a563c0006080002b0522d88192084891f00027c82ea02b9a0015a08027af07fb24802c086c8c004631c1280002388b1400ea8b66d001f8125cc001c80803d190039b0809a4790f4000608080650006f0803808022e500730080040329b8008008035ef002848800a023e8c00a8080260b002c4c802608055790003388022029eec0008,
  0x8069830010f8804210ef9c010826c70c001a12ffd000040c2328004209813c00ba090b7690000308038080064d32cf80800408001370800161023179000608092d7001194807a0800b57015c388030080014b2396788316050dfc012c1510440134081d50f0004ac805e08005fb007dd08030080443f016ad080180842c190002a0804a066a840054080086910ada48088cb349c002c07605402c8097d1c001e4a991000541080a8005004a3d8000c080011504b5f080a808040db0136c0804c0800b2d11ca18814a08b5d7700002480420818cc50000f0808a2433cc0014081abe1000d1c80fc823444023408002e701c24c81860677f800c603d064002a08037610030588018d0484800400804d4100f5e88056033f1c0024080017f07a2dc8010081db7f000dd4800c0803cb50010bc802a08028510861488068057cc800342ba8e000200804c93009da0802e,
  0x1ab16c003c083749f000724801c02162400840800ab5004b54806698cfb8000608001e709b514800e0c95200018aa7d9000c0d853b0001c842b38006806d438024c0801c27067b10826e035acc00bc08046030015a480b2080169f004278805a080067f002c6480320805b970281808022081d305000da480920800a3900249880f40806a370005d0802a0880f87000024802c075ff40040a0e06c00480802b6f01ef248006080368f03f6d8804401b860013c08010a31e6858803c08002ef00747080320808c89000394801208015c50179c8802a31f12c0058080004907a124808a08002694698308080081531d000d10804008006cd00ff30821808001df03fb2080f62500ac04b00f486400f62158b8000408037a90008a080601f6260005c3ee8b80030c4a1f8000c0822549000070801c08004430cad28802601b7f4001e11e210006a5acec40012,
  0x80055100e8608130080024b0800443009a8103245f97d80002080022d6c2c2c809008070ff015794804608011591203a8803e0ff80c0012080385f00a62880180801b31000b78801621b64c009e06aab001ae080061100b994800808002591ca35480a0215cdc005008006c5002c74817a08209b7000470804008000e3d65cf080aa081432300073c800a080149f0b99288032080512301f30c801c033b1c0032080138b000c0880c0081a0a10000e8800609080a900002c80243009ac0088034bfc0122080004908cf00803c0ded780046080024b1ac12480301b89dc001a080020b080026b00c779040014b0c800060807669000e948006aefc90011a1f4a0c006e089444d0000408016068a840032065c50003a081ac350005948014357d1c007009c6b400600911ce500003c80bc48678401ec0af3840126080628d018398804c0801da705d0c08054087a15900010880240875a150000f08002,
  0x8311170000d080240800aab003008800a06fa5c01765cdf98011808004b100ac38826c02ca4000460806ee3000abc806008000c708000e91bb3dd009c02da5c000e287860004c0dd6b8005608111d3000dac810c0a3efc01e6032f8800326d8f3400f4080b57900042c80aace4c980042080254f013f048030080273505554c800c0f3b8c004608180e50003f08012438144001e077730001a1693340310019f74002a14a7380006080bee50035ac806c084f0b7000354801408015830038b4805408004c70c75348048b2d33c01960372a800f2b691a4003a080153d000f0080123941dc005008ab2770000348004040bfc007a0800a810041c0802208c9ac01b2409e380166080683f021ffc802a138228002603875c001caa163c004a03a1e00028080877f000990801e0749940026080042d0270388054,
  0x7c130004009acb000140ab3d9300000880062d811c00708b734c00080ed0f4000613fa80007c1c6ab8003c08000e905cf108014407758003c022a900024021d28004e33fd34000c01fe2c001e093218009a08037c9000714810e08212d5000b588074080a0df000800829e294f6c00cc080092f00228c800629e9e0014047cf6001120404940240108cfc00e6080246b002330810cd6fe780014080142f002890803008002b30289108046080003d1bb5d48032043ee00046087fb2900003c801e1850880014080044300d750800c0800199015c588024124910006408000490484f880180803d0300055880ba79f2cc0054080096b018cb4801a08002390072f880480a7d2803e2221bbc0054080015d08700c800e0805db900c7f0803c03cd28001c0800e2f1bd1408026081213f000134805e0563b80014,
  0x900a1100003080843440e80102080050301ad0c8014080022d03421c80160800089080026909b971002c08000ad0305188016080002b0800067469b3d0192032718000808000e52943e8804803ff38001202c61400040808617000a44804213a808002c02e16000ee080014b6c9a2c80b004325c01ec0800a8155085c835a118838002808034910006488038082e4e700006880d6080291103920481763bbfc0000c0947449000038804608485ab000054805608035bf0005f08004026388001224ecdc000208007d30712408006080eabb0003ac8054080006b08001330e2c1d0028080032b0546fc80c20801b37002b188004695250002408019a303fc18810e0800be90018e4823434110c024c03ef9402b205f7a8000e0809cd900ba4c801e252a7000541fca18001e0809a4f00ddec80181204b4001008432d70000e48074081f5e3000acc80b80800a9f001b2480420801549012600801a0805da3012df4804e,
  0xc338401b208036cd00e890815a0b02d4057808010932a853c801c08017d5090054800662deb8001808080ab0001f8804202265c0050037c340094048f2400140807fc3000944803c0226f40006080019108002690448c1002842d9b0000608112cf0043d4801a080ab11000190807240c3dc001c0802e97011de4804208020690048f0804808005650061808008080052f00adf080820959afd00000c803603c600008408041b702ad98806208e0e6d00005c80de1f7bb800100801c8b0008e880780800281157ea880980815b0b0024c882c401f13000164fbcfc062a08004b102d4b0802a0808c270002ac802a0938bc900001880180801c4f000978803208029d50023fc802a0803bb7003020803c08003cb0cdd9880343c1bc0000c08001390e0d18803608014e3003e7c8056c6bd10008a0f0bb40012080023b38c048803047e838008208005d50037d4800e08003e50800985003b19001e081960f0007848046,
  0x111bd400ae08036ad000a60831c0800cc727f4f88006059f4c003e080166d000e208024080018500ef48807e41cbe4003c05984c00540befc4000674b3100058080001d08d600805a080052700b40c803208010c1001ad8801c080058f00357080200b49d0004c080514900a008807a97fff40238022584000e10b178011ed47f3c00ba0803d3f0048788272c99104005207d9a000062652fc003608001cd080021d089ef900500809247001778800a0800e5d632db480080689fc005458c1e400d802bf0c01fe0800d870027b080b808000c101db2080142b02b8005a9056fc00280919f990000248018080aac90004d480060801acf010f38803002a2e800066c9a74000601df400008080aa47005290805a03dcc4004618b7f0004202acfc002c0800be900258480d235f53001500870117000070802801bd800066,
  0x80e42b0001f8801e08009c7003c848072080582b000288804249155c00aaab9e20009006394000d8080db6b00029082f2080014b019d0480d8089578500006c808c082b6f9000164806602f558001c08005cb0ee260800603e07c003c0fa7dc0044096ee4003c18985c007e082ec2b0002608018106f70008816caa00038a4485001ea0800e35003aa4809e080001f115fa08088081855f00033080b6135ac400120804d59003800808e8e0ddc01b0030414010a0e2b5003e86c59a0002008027c1016760806408102f5000708802c0810f790001c080040801d39001ff880920265e400040800445006564802c024ac4006c6d7edc0048080011908001b700cb55005a3a8488003408017ff000c90803c2950380006080036d9a48a4803202ba48004608003f1034a94814a94c5780002258c74008a08016e50ba130808405a1e80066,
  0x8b147900001c8130080111502a144801e081cc03000138859608008590370248060081e3b900065c80d6915e70005c0823ecf0004b880104cd808000e08149f3000dc4801e080021d046700800493d098003808007610020c8804c08004c7ac19d0804a08006a337b5bc80c415525c003e080da050014a8800c08006f7147740804008012d1007140800c08003d75b411881880a65ab90000088076080169713520480260430600028043650007810c0e0002c0c0d18005260c48c00180825fd90002f4807a04970000d608f118d00005484e0081cd4100177c801287357000080803109005a208042080472f0367e4801c4a4f6c000601a8f8014c107c000094081ed73000468807418f410005a1ce854008a080bb27004478802a080b7130001348018080078b069394808421c26c003a0807fc90005588032021b84003608009891901f8806657b26c00460800b150054008054,
  0x31dd000020392840034080099b05c0f48068022454000a68f0a00002080da7d0004c4805e08000e908002391435e1000e080871d0001dc808408000ad02847480e80830aeb0002f4803c9eb3ec01160808e1500e6788250c4dd18001a082e9ab0002cc801e863f3800ca0800d3d0a2d14807802556c00080887aa30000c4801805006c00a20e59f00018449b00002208003d705301c802a08197830011288032066f14009607aee803dc080035bcd806080081094b000768a9aa400600806179006114801836e81400020acf30005202c2bc010ed6c83000f68a34d4002c080060d0a2d248010080a98700063c80e0080004f08000ad177b5d00060228400022676a34006e486be0001e0801dc501960c800c0ccf44000408065c500039c80960800fd90ad5688024a10010006e30ab7c003607b39800ac0800e09571a708026,
  0x80035f01c00080060801fb5018c2c800a0805e21018ba08026080067f01995480286a5da4002410e9fc00440312d400160826cef0000d8801e90d9ec000e1055f0005208073c001e08001eb56559080780800df327786080181992300042080185501d754800808007bb013dfc805e08002950245a080247f903800420484d4001206b6d00024d856b800de4bde6c002a08001858a9678845e04487c0004080109d00389480960800a81011598801208003731c623c80060804c2d000b5880240853c2f000030800e11179400360800107280dd88024996da0004c0800bdd0032b8804a0835c1d00014c807e0e1088002e5e2c0c0048d0f59c00380827e090005e481ce08006a30b270081360749640090075f54012210a23000220801a03019f448024080263b05afe48036020538006e30f314002a08005e76cfb3882ca08086a70001b482c2,
  0x80062b1b8d44800a080038b00579080aa8df7cc000409e3ac004a0803ba70030a080063e2cc40024080011b00f7c48006bf48c000221311fc00620807bb3002f98804c0838195000060801e080137b008b14815024357c0086541eb800fa0800d2b005c648036230178001e08029d50aca3480a8852c6c000e04a630003001ff10006c01af1801d40800b1508daf081da08caec009c0818c970010fc81440808261001474828880e864000a0807c670009d88030080026b6b1558801808008ef01c7e8809e5ac47c001c043f5c00a20800515366c30809811df400012080010f03f034805208000a30800167023b9900d208000710800269045b4d0006425b68003c082946700021080500aa390002e43dacc001e0800f4d00934880d208001fd0856d4800608035e700598880320801bef008cb480520804ac30004e0806c08026cb0eb0c8804a080183b0a8404851c080007f047b7c80de,
  0x812a5b001f3c80220472c800140b4b2000482d09b0000c08064090027c8800c0801511000ce080360dbba400060804121003628800a1c33a40044082eb310001348030082692f00024480128558c8001e0800ddb004594807c1815540026087759d00002880b408015d70186a0807251586c00ae0b462003ae08002f916176482ca158210000408d259f000018805426f7c0001433a9b8008e03ce34001a080008b32bf1880360929293000044803c08052a501fa84800a08646af00003080c60834e8f0003b4803012a0d40018081389500059480740800f4d0583f4801608002f9016f2080080831c2d00005080702e9b30002acd686c00140801549024e2480220862083000030800c0bfdd800360800107cb4ce480ba01d0880036112b0c000e2417f000c459c2f800b00831fcd0004d88294080079d00212083e208009592fd3b481500bce44002c,
  0x97454700000c804e08006c5c2f370802408004e1005178806e08008c300674c8016106f8000020807f330019fc80584f707c002a228f18002a087b59500009c8218033eb4042c04a5f40078080463d00980c8052080002f08000b3bd6e890200081434b000608808428f700002407b0e8001608006170c42548012083386b000168800808061e1002a6880820812a0100039c801e092e6dd000018800cbeb900003c080044f054678801808000df0800859014629003c068b20004208008efd153bc802a08453470001f880440802353030980803a0807a4b0006e4800608005994ce6008006080855100201c802c0800283061b148042035458009a6d88ac0080108d54004c23f5a400fc08009a304025485ac0748bc025e03dbc0000c1df538003c0800a49032cd0800c08ca180002074ddc00060452180094198f6000924c9abc00060800751018a108016080078b00bc94805c,
  0xa72c2c0026081e835000100800c0800ffb001798801808006530230a8801cda3e80001a2d0cec02da06ac38013817428800080801c19002588803c0801d751b656080dc0801b47001cc8801405aa40006a1c1004006201d8780094080006b028500815e0805dad0005b480ae080d3fd001898803607792c00220800373098c2882180819211000cb88004763800000672849c004208c7af3000030807808019fd006780805a08004279b01fc803c08021130b436c8008109f0c00240802b33000f44801e08005ad03b840800cb745f800c0080033b8f27d88052080473501b00c84d60871480010080195b02d4c8800e5cd10c004ec3c80000520802923013c14817084880c018408bf32100009c801e709728001a20361400280821b570001448086105cc8000a0800e9b01380c804a08002cf004f00804808103450016908042072b1400120800265017d08802e,
  0xd1814001e080dc510002b880120801df900345c801a0806c8f01c5b080eaa5e1ac022208018f5001c58802eb4c27c008a08015050260288002082a90b0000c480580800d8b014de480800803b210049fc80820803923001ef08032080dd87002d1481c2b8e9f802ee9aad94000403723c000608006a311c53880d2089f59b00003c80480802135000abc802a08006831aa8d08014cc2078000a0801525180dec80620822585000310802808339a900006080203261a0000408030bf01cba8812e08000c7080061701930d01fc70ae1401bc0805d1902bddc8080093318d00001480720801e7100b458805a08000ef0800125011aad001e0acf81b0000088064083a56500015080261bc64c00ac080017b00e6ac8090080842300108c800e08381cd0000b0802a33bac40046081dbfd000810800653dd7400cc08019a914f19c81400807ead006b7481360800059089e20c0540c6fa800aa047ecc00420fd22000280826a5f0003f08042,
  0x8014a100243080500800ab5ab0c50803c01cfb800100861780030512f88000208013d50610e4801c4a79e400141bf68c000a08252110002a080743d221800ae08033c100e2fc80cc0801b4701858c853a0406f000b40667d80004080010106f660801e081d9c3000414800804767400420800481003650802a08000a30d0dcc801c080059f08006490066cd0092042620002e0840e8500003c803208005113d306080040984a8008a0806d61003f3c80e40800d817edca48026019e7000ba08020e3000bd4805809da34003c06bf7c003027b8d400cc37f0ec00e6080e14f00283083640804c8d0006d88488d88d98000614ee4c000a2da7e8004801df8800302fba8800020802d6500053c809402661c00200801a0500823c800a7f4928001805d8580032123eec00c6082d725000308800c020b1000240814ad30003988022,
  0x48373800300226c80054080006d080014b27b611003201a09c00ea4dea780174a1d79000dc4c5a6800c22d19fc007206ca30000408113bd00031880ce08405a700040c8084081972f00088480fc0804e05000d64805a18113803dc080067f0992a0804e080a1c30006e48006100003d6ca06880900801f490be2788014046610001001c590005608043c70003ac801619a478001e13731c0002081e3130019d8800a208d64001a02a0d00136ae7d4c00bc08003979092cc8022cc28c800804cbaa801da083c2590001ac80820805243008010801e089138b00002480380801147001a5480a81af9840112080024b1e3d508038026080004608005c901e5348024081d81f00009c803c54d5fc000808059d1000b5c800a080018d0a3290809c0820ab5000138811a041d84002608004c70168b88028080031d03b298812e0999811000014805208002410800265066889000c,
  0x1b62401100809c3500602c8028c957fc001e1dd73800980886a1300006880600801fe700ef18817208008a50cc3b484a00230fc00c44f29fc004a0800e2f0f35a8806c1170b0001c12fe280042080017b017c1c800e056558009a1932cc00da0801d95002d50807003f4500168080a0e5000540802008005e7237a00801808069c500ef508010248c70003c212e9800185bdf28002408000e9080031d012e410062081fac900019c809c08070ed00049480540808f590088b480120800a8b0085e8818a02cc34008608c2e800ae0804aef00ac6480cacdcde80206b92aec000a08d91f9000018805a01c4dc004e01b558003608065e30002648008080033b1391bc801c08000dfc0ae54803e081d5630000f883de0504d4000616d680004c080220900163880120829d8b0001d480b052f9b400220800b5d2e836080664157f4001408830c003a,
  0x87ce800640800a8b00b3d0811c41c498035408000d30800517019ff1005409f04db00000882d64ebd440070080122b0b448c8012026d180102055284002a1a70c0004a091d30500001c806c0803c1f00310c801608a4ef1000018803808222a3000cf8812c0801345008f208030080002f08000e912c701000a01e24c00602910fc001208016e1001998800c080081509a2f080740800551064c588004b28300000608004fd084e7c80123393f0000c0323e8001205ed04002a080007f0e574080da20908c0108080985100025c85ac966d9401fe08060d900074880068441e4000a080074b364ea880360dc6ec003cae8b8c00541dbf5c001e080325d02d6c080186a179000200808d8500199080760810c81000354806c080144d07b96c803e0800b1b080b3080f008014d500bad08010055b300024080933d00058880142043a000240d95f8000a3424d40030,
  0x1d6478001e08013bb02a3fc81f2060c1802123cea1c0066a76fa8003c22c7b0005e1b708c003619ca88001e08002870655d4803808023450333dc801008015f7012b1c803608001df00beb0806e068b4c01180802881084aa482a20802e6f0006a0812a08428a500012c803608004cd04992080300800b9900f9008032082a7e1000074804e080188f000a0080360801d23004abc8018084bb5f0000a480340b061c00121076b8005008015671f1b18811a0801c7300670c82f2028c20010a143cb40034080143b04755c802405fc34001a038de800100df908000801a6d800463a8924002015e6a4004e036bb000a62b748402a838aebc00062dff28005402d7c0001e295124004c080016f0099fc801e080009508a93080620cf7b4006a0801ef70a6f98802c0800b7b2528c0809a0835ae9000144802401de8c0056,
  0x1a76d400a6080207d038610802441f1180012084a2ff0000548018080690d000d2c80020801933001150802209e033100000c80681bed1c010c0800d4f1c668c801e080049d27b89880f00253c8009615fe64004e0233a0003805b390030608001c10ede448022045d2000420800e7506f534800c080217d10791c80a208005add62000801e1b10740050a30b44028828000058a6de4815c02017c00160802077007350802c0801fd304fd48800405c3d000600800101419850809e0804cfd007244800a4290c0001216478400c04b06b4006004aab400180812ae700036c802a080099b0fb2c88008053f6800240800047040480807008006d3006360804a5d0704000a08a6a0f000018801e08006cd00ef348054080696b0004448018080175d008184803c080058f0e7984800cbd42840080595e4c00dc0908c400080e9b4c002205cec80078,
  0x8e611f00002c800a08018d90849d8807408018d700133080400800c31141f3083804427b00130080346d01e150818608a86400a259574000080d1030005a080183b010db4802e080058f025c2080380801d530758f080120860e7700005c804c1201a4001208008cb00f7b0802408fb8d9000018802a08000830800251031255002c08002ab0285bc80360800ffb001190802a081a6d7001cac80c008002e700a98480e404f81c006609303eb00003880306f6a58000413f620007e16218c0014080619d015d4c867e277480010221e6fc000ab318e800ae23028c0014020e2400044b20340024087dbc00262a7e58002e080199700b79c8042065cb8004e38bd1c00305b647c002a0800b7b0b95f8803c27d6e000085267f0005a08006df01a3248022081d64d0000d880721a24f4001a08038d7009f8080040adcb8000608677ad00009c8068,
  0x800923af08f880b492d2c0019e08005ad00db1c838a2351b0003c082e15100006880cc0800eb1053120815a0d64c4005408090fd00b85c803c5e098c000c0801b9d00096c800e3c786800663f4d14000c08000a30800685034695001c0bcfac001e093300000c080065b03ab1880022614e400048e4a9c00387db92400a0092fde700000c80e40806d99000f0c818608562450000a8809808032990005f8811e259be403ba03fd3801e60800029080007108a35500080807091002fa4800404758c0026b9ac08001c0e5b90000256971c003c03d6e4001e3e0f08006c08045f7041680802a082674f00008c803a0886e8d000048803823316800580442f8001a74690c0018080089b5025c480d2080008b01b6d0c08ecdfc14016e080008902fd78800e17c85400780bbf68100000480120803e2f000d18800c0800e1d008ab08058ac8360001a,
  0x3bf0800241310c000060800d8d00107c8054034a0c00ee08003b952e0f0801a0806f1f00030484a236a2a8006c024de00006c918540060c370d4001808008ad00264c80682bc27c00100804f3f01698c80481e35ac003e09ad7800100800029074da8809201ee5c003605579800340803c1f060630801208015430ebaac8002053c780054080fb2d0002008004099cea7000018803c0800b6561bd808092080b8130003dc804c0827e8d000d5c809808015f700670480a808003e500427c8034080429700bbd481fe0af4a0003e02613400e205a5a0002645f24400a608002c5007578824e08001c1080025705baed01ae08000fb11e8f0804a080052f0619b4802e219360006808137530002f08046187a4c002a456ff0002c0800095105958801208002c502dd4c801008034f106c7bc8084080013d0139d4802008002cf02636c80940800eb7004fec80180897fc0086,
  0x8a40c002e08001070800407055009001816a988009608018f5037b24801e080205f001aa080184cb450002008002ab0666b0800a08003b91d0c4c801808003a1018bac8024080d51f00810c80360800eef066e58803889051800240314c0001608003773878ac8152d833d00034104568006c08020890c03f0804403abc800ba0f118c01545776d4027e08001c1055210802806da40001e0803d7b00138c8012080002f08003470b23e1002a02e2e4004201d958005c033b30002808008530339008078080014b00cd50800c0801bd10bcc888084080011900e4f08042be53fc01e223df8801140b1680002208007c90705fc80a2055308012c08113b7000420804a2e675c00160800cf100726080444f2a4800241895b0001e08011c51c00e4803a08000b515b52080500801807110d40801004caa0008408007f7380ec8801447f1d003ac0808ba30026e88008,
  0x1000011af77ec801e03a16000220812d610010ec803008002a10407c4805c080306700061c804c0842e2f00003c80320852a830002f880704070e8000224874400d8247624002a083f2000349df5780012083bb5100008481227b6f5001f00802383013110848e2b81dc002e0985f80054083783b000150801e080332b06a71c801e080025909adb88036059f340020080033d02a5bc800408030550045b4803c080082101380c801208027af01f848801408007e1916c60806a0800527418b3c801a080016702beb8804615fe04001e0c6090001a10a11c00700808699000dbc801e080392f000cc0811473f428001a08001cd008f4480900812ee7001a8480ea084370007608016ed0710348008059194004008043e700233480320800305010b5080c6c04cfc05f210386000020fc5cc0028080011bc4bec48134080010f02e6ac814a1b88f000249c5c68005a,
  0x639d9c00ea2345c0000c080aed1006368801008001af009ee880800806b9f000d5880fa02bf8c000c0aa9c4003c440a8400a4087db3900009480be080023311874080ec242f98030c08009fd0054b080546a55f802c4080160f270aa08060adcae0000a97349400b40800139072b94802c080051100ed74800608003fb1d5f00805a2a727400720801c73039d1880529f99b400120641a0001e080c3bf000b348006c1d0e80002080157f000e24807c07d2d400509defec0040652f2c001808004a364f50c8006080000b080015d420001001e0cb09400060823eeb0004f880540dc5300090080002b08000891c97d1003003e490000c0939780014080245f002d7080e8080094d638e8085f4084c945000048815e4c1cb400163cf4b000b6081ef2900089c80a20800d85017600805a04c3e40010084458d00012c800202786800300813fff0000c88096,
  0x5bf8c001a08ede5f0000288022046494009609856800f8a1cf0803dc08030a903de0080120801421005f7c80062bbbd00038b76a60007802cfb000dc0815adf000258809001c578004a081b0c0042080001f158180800a0974c4001207dcb8002a080023b5a51fc80360815e350008b88068d63598004c080ada1000360800214f744004e080501b00d280805e080051b633b6480480802c8700341480b0080048103f37c8058083f7f9000084801a0804c8d00c9b0809c1b8758055c0801997025e00808008000fb3d31008030092590500002080180801c19146230800c080116f003aa880102b29d8005a8ac5dc001e0800c912ba4a8804a107e4c0022020f10002a0c3ec4001e08130990010e0800c0801d87000858802a079bcc019e01bf780078ab61c8004a0800d0102c2dc800a08013d50197a0805a1960ec003e08005cb00fdd080ae,
  0x8048e50307bc803c08031ff029364801829abdc013a01d3d8010002b66802dc080017b00d110800808007cf01f1e0801008003970094808050080177b0026e0801e0ee98400d00800167053bd480324a266000760843c0900021c800c118d94009e02fda00076080f3410001d480689c100c00d208051e3001f0080a2080a5dd00def481320804a87005528819808000c1055c1880ac080259f005eb0802a080008b08000b50634a5001203f5e8002c080148d002e008040080230b127980820a0802bbd06048c81ec08072f50027fc80420804b13005bb0802408be075000048800e08348d10000bc802e0407d0000e08005bf006494802e1f41a80018080078b44eba8808c37c45000060800aed014374804e01dff800060807f870003148042080183510b9f882880801d890b3818801008016330023888096080281f00d1048038080a93100b34480040804ac300126c805c12fe6c001e1d6ff0001c080051708005db007ab90006,
  0x80015d08003a10305f502ba5ebf80002a04d414003008045410097e480343c6684007208007c912be8080500837e8b00016080ac3f8298005a08016bd0574a4806802956c00f658a8b8000a080023b03690c8008080bb5b000c7480720800c310607d0806005765000220800f67003fe482a8080069d05fffc811401a8f4012c080266f000a4c81ce0b4fa000300816739001e40801608001c908004d500efc5005c08007eb04645480820deb58001e0a9b0c00781e113400080a5ab400d608000f1080049301c3b1007e03a674002655e418000a080010f03141c802a080ed07003840805c07ef38004c080388f017d30802a07c07400c80800283014e24808208001b700eda8800804ad98000c306560008e2efd340048080001108000b322a43d01700800a31042e8480de0b3562d000008829a57d9c400ca0800233020970801a0b639c002a01e6b8000a084273d00003c8018,
  0x805d3d00b338802a080682d006314802a3962800042372184001e12dcc000480802d1f03d8708030080181d10f6d080400d14f0005a26e7ac00328de9f8005e49701c000c080159b00675c808c082fb8100008c8034b564640102080164f20efe08012080557902136c81400803f3d0043f4844e080125f0076208048186e7000500800257007870804e08c3f1700001480280800107080017b04d1fd006c14aef4001e0800827055170800c259e78002c0816bcb000100801eab8bcc0078080a0e5000a0c80e26e4150006e086bdef0000dc80a081879c0072ac317000a411e95800ac0801ddb06da108008080349d011560802e0870e40026102628002a0801d990007c4801822c8dc002e08000ef00ee3880c808013d5032cc880beb3009401b2083192b0000b882206613c80030081d92300007880120800509b6f844801a0800d1f004870805a0803e2300155c8064,
  0x20fd80088080eb9d00013880060801945006cfc805017f674001c082d3b300018c805c08005270ea40c805417009c003c0803a4b000c4c80040887815000054803c091e6c005c08026ef0a9e5c802a0803fdd002860803ca317380064b8cda004985439f00068080d8110006a080660800e5700437c82eccac6ec0008bb69e4002a0304d80012080309100364c8072080931f0002f08022080095f002bec808c8ed84c00f4073b2400301e0ec4009e1950b00004042198001a0827ed70001fc802a2dcb2000827bb7cc001801ccec001e080096b001fb080b40809bcb0005888312a3d784005c2677ac003a08003e59b6fb8800e08100b700450480422175c800040800509a8ed90801a0810da5000eec80ae145d8000cc08064010009f880700802285021e5880306e3178025202e79403300800097080013704035d000e08118810002688030,
  0x8000fb08002ab0b74e5001c0800469209bd4809c56814c0026028df8002881313800660800907001b3c80620801d7b02f278802808000fb0d64b8805a0801ebb05f9dc84705f41940262225c6000503c46400004086d18001a03a594001008571c00122b2540002a03e31c00240800445008afc804a144bb000a8080017508001cd05e1c10082038e44003801d53c009a3d93f800e605c88400709f57e40038080051500a94c80520802dd3009a9880020963c40030087638500002c802807d5ec0044080021d01999c800c0801105521dd4802815e7b401b60b371804326fd71c0240046884000c0604ec005c5d96bc003656d9380036080078d002eb480061c6f30005495dbf80088075bb8001e0b8284003808c6ec00060800f9538af4080ae33b7a4000a0800d69301110802c,
  0x8007cd00f58c8012085be97000080802a080015d9f2b94801e080c0f10023f08094084ed550001f88006342e04009006e0f400e60810a71000110833408436f1000108803c56bb90003cb677c800561eca24000a0807de9000228802c08009491f7fe08040080107900a620800c0687d800920804f8100bcfc801e080425b003ea8800a0dc26c00440803ad5000b3c8232080003539be0880f0080014b31d41882340800c318725e08008080788b000a1080120280dc00180ad5dc003684f130000c08002654b7cd8809608a297d0000dc80940800679376e6c801a1744100058348300002a0891a5d000024808a3bf7a8011408103910001b084580801091001f40800402dc1800060800025104b2c804e3c1bf00050080048b0037108018080017f02324081322153e4002408002930a555c8040080006d08000b3a1e6d500560801e2f054428800a0801fd30be25480380800d1f0048448040d1cf4c01a0,
  0x80061705fe34803608002e31751a8804679d78400cc6d2da400a2c60b40004a134f8c0028861f9c000208002e703b3088396085b6750001c480fc0808e730009c48102205390004c08007d300229880140343d000120197740094080098f30f17480841dc634004e0bb08000c2080025700824c80640800f4300414c808a080023900a0e0808408002bd08002ef0172390036a17dbc0050021cc40090035434009409504c00a40b89b4028009dd4cd00000c80ec,
]

theorem S0 : RSFrame.seg 52065348000000 52065348998030 0x410400000110510514000114514004555454514411154515400511514104151445105441514414504145555100511454515510055510500455451505545451411515545515454515455454551555555555554555515555555455451555515551515555554510555555515515515541555551514555555551551555551455410515555555451454555555555515555555545555551515555555555555555551544501555554415555555555555555545555454155551555555514555511455515555555555555515455555554155515551555515545514555455555515555515515555554555555515515555515555554555515555555455455555555550555555555515555154555555555455555555555555555554555555555555554551555555555555555555555555555554555555555555555555551555555555555555555555551555515555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065347991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52065348000000 52065349000000 52065348998030 0x410400000110510514000114514004555454514411154515400511514104151445105441514414504145555100511454515510055510500455451505545451411515545515454515455454551555555555554555515555555455451555515551515555554510555555515515515541555551514555555551551555551455410515555555451454555555555515555555545555551515555555555555555551544501555554415555555555555555545555454155551555555514555511455515555555555555515455555554155515551555515545514555455555515555515515555554555555515515555515555554555515555555455455555555550555555555515555154555555555455555555555555555554555555555555554551555555555555555555555555555554555555555555555555551555555555555555555555551555515555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065348 * 1000000 ≤ n → n < 52065349 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065348000000 52065347991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065348 <= b) (hhi : b < 52065349) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065348 52065349 RSData.cov b hb hlo hhi
